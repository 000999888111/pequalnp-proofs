import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129472__k13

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


namespace CircuitTable129472
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (2517080075593086192 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.and, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [13, 12]⟩,
    ⟨.and, [10, 14]⟩,
    ⟨.and, [8, 15]⟩,
    ⟨.or, [16, 17]⟩], 18⟩

set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
lemma upper : HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end CircuitTable129472


namespace Desk129472
open SynthesisBounds TableRestriction PaidCircuit

def target : Nat := 2517080075593086192
def oppT : Nat := 0x22884480208044802244624020c060c002a2302020e0706020c0109000f070b022e8044800f07450226446240070342020aa221200b0141002cc108800d00480026e00c400e004c002a64462007040e002ca2230203060f020ec5018001070f020e6608c00007070006a744620007430202c322200003410020e541000005400020e66880080648000863644204074c022c252a2202030e0206064d0009014f020a076e8004004f02048727400200470222c34ba201000b0020616dc008000d0028a066e00c000e002c406b60060407002e242da2030203020e060ec0010101020e830f620804000206c507a20402400202e243c20201000220e161e00100000020e020e20804480228644862040604022c262c200a0302022e0706020d0109000e070b020e0044002e8745820704420026c362c20b0201002ae161600d0108000ce068a006000c000ee06c400b04460006642e200d02030202a60f020e05010000c70f820f06080000e707c007074402006743e203030200202361e001054100000560e000064800080668600803440224076c220c050a0202032e0206064d0008014f020b074e0004806f8205070700224067c202034b0220202be001014d0008800de0080046000c400ee00c004b00062407600e040d02220203a20f060e00008101c20f030f0208c400e20705070204624062030243022221202201014100000000000000000
lemma oppT_eq : oppT = opposing full64 target := by decide +kernel
def traceSymbols : BitTree := (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 73) (.leaf 12)) (.leaf 33)) (.fork (.fork (.fork (.leaf 17) (.leaf 76)) (.fork (.fork (.fork (.fork (.fork (.leaf 84) (.fork (.fork (.leaf 87) (.leaf 90)) (.leaf 88))) (.leaf 81)) (.fork (.leaf 82) (.leaf 50))) (.leaf 44)) (.fork (.leaf 45) (.leaf 77)))) (.leaf 34))) (.leaf 65)) (.fork (.fork (.fork (.fork (.leaf 11) (.fork (.leaf 41) (.leaf 16))) (.fork (.leaf 6) (.leaf 7))) (.fork (.fork (.leaf 71) (.fork (.fork (.leaf 42) (.fork (.leaf 46) (.fork (.leaf 51) (.fork (.fork (.fork (.leaf 92) (.leaf 52)) (.leaf 53)) (.fork (.leaf 85) (.fork (.fork (.leaf 91) (.leaf 54)) (.leaf 86))))))) (.leaf 74))) (.leaf 68))) (.fork (.fork (.fork (.fork (.leaf 39) (.fork (.leaf 43) (.fork (.leaf 78) (.leaf 23)))) (.leaf 4)) (.leaf 2)) (.fork (.fork (.leaf 10) (.leaf 9)) (.fork (.leaf 5) (.fork (.leaf 15) (.fork (.fork (.fork (.leaf 79) (.leaf 80)) (.leaf 22)) (.fork (.leaf 48) (.fork (.fork (.leaf 49) (.fork (.leaf 24) (.leaf 83))) (.leaf 47)))))))))) (.fork (.fork (.fork (.fork (.leaf 32) (.fork (.leaf 70) (.leaf 72))) (.leaf 66)) (.fork (.fork (.fork (.leaf 35) (.fork (.leaf 14) (.fork (.leaf 75) (.leaf 18)))) (.fork (.leaf 3) (.leaf 36))) (.fork (.leaf 67) (.fork (.fork (.leaf 37) (.leaf 40)) (.fork (.leaf 13) (.leaf 38)))))) (.fork (.leaf 64) (.fork (.leaf 0) (.fork (.fork (.leaf 69) (.fork (.fork (.fork (.leaf 21) (.leaf 20)) (.leaf 19)) (.leaf 8))) (.leaf 1))))))
def traceDistances : BitTree := (.fork (.fork (.fork (.leaf 12) (.fork (.fork (.leaf 22) (.leaf 4)) (.fork (.leaf 6) (.fork (.fork (.fork (.fork (.leaf 26) (.leaf 25)) (.leaf 0)) (.leaf 2)) (.leaf 5))))) (.fork (.fork (.leaf 17) (.leaf 20)) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.fork (.fork (.leaf 21) (.leaf 8)) (.leaf 10)) (.fork (.leaf 15) (.leaf 18))) (.fork (.fork (.fork (.fork (.fork (.leaf 24) (.leaf 23)) (.leaf 7)) (.leaf 9)) (.fork (.fork (.leaf 3) (.leaf 1)) (.leaf 19))) (.fork (.leaf 16) (.leaf 14)))))
def domains : Blocks Nat := [
[0x300000f0000000000,0x30404040404040404,0x30000000044444444,0x30055000000550000,0x300000c0c00000c0c,0x30033000000330000,0x3000000000000cccc,0x400000f0000000f00,0x3f000f00000000000,0x40f000f0000000000,0x300000000f000f000,0x3f0f0000000000000,0x30f0f000000000000,0x400000f0f00000000,0x40000ff0000000000,0x3000000000000ff00],
[0x40444044404440444,0x40404444404044444,0x44444040444440404,0x44040444440404444,0x40404040444444444,0x40044004444444444,0x40000444444444444,0x44444444400004444,0x44444000044444444,0x40405040504050405,0x40504050405040504,0x40404050504040505,0x40505040405050404,0x40404040405050505,0x40505050504040404,0x40505050500000505],
[0x40505000005050505,0x40015001500150015,0x40054005400540054,0x40011005500110055,0x40055001100550011,0x40055005500440044,0x40050005500500055,0x40055005000550050,0x40055005500550000,0x41515000015150000,0x45454000054540000,0x41155000011550000,0x44455000044550000,0x40555000005550000,0x45055000050550000,0x40055000055550000],
[0x45555000000550000,0x41515151500000000,0x44455445500000000,0x40555055500000000,0x45550555000000000,0x45050555500000000,0x45555550000000000,0x40000000015151515,0x40000000045454545,0x40000000055445544,0x40000000011115555,0x40000000044445555,0x40000000055550505,0x40000000050505555,0x40000000055555500,0x40c040c040c040c04],
[0x404040c0c04040c0c,0x4040404040c0c0c0c,0x40c0c0c0c04040404,0x4080808080c0c0c0c,0x40c000c0c0c000c0c,0x400000c0c0c0c0c0c,0x40c0c0c0c00000c0c,0x40c0c00000c0c0c0c,0x43300110033001100,0x43300330022002200,0x43000330030003300,0x40300030033003300,0x40000330033003300,0x43300330033000000,0x40013001300130013,0x40032003200320032],
[0x40011003300110033,0x40033001100330011,0x40033003300220022,0x40030003300300033,0x40033003000330030,0x40033003300330000,0x400004c4c00004c4c,0x40000c4c40000c4c4,0x400008c8c00008c8c,0x4000044440000cccc,0x40000cccc00004444,0x4000088880000cccc,0x400000ccc00000ccc,0x400000c0c0000cccc,0x4000000cc0000cccc,0x41313000013130000],
[0x43232000032320000,0x41133000011330000,0x43311000033110000,0x43033000030330000,0x43330000033300000,0x40303000033330000,0x40033000033330000,0x4000000004c4c4c4c,0x400000000c4c4c4c4,0x4000000008c8c8c8c,0x400000000cc44cc44,0x4000000004444cccc,0x4000000000c0ccccc,0x400000000cccc0c0c,0x400000000c0c0cccc,0x400000000cc00cccc],
[0x505000f0005000f00,0x40f0005000f000500,0x40a000a000f000f00,0x50f000f000a000a00,0x50c000f000c000f00,0x40f000c000f000c00,0x4030003000f000f00,0x50f000f0003000300,0x500000f000f000f00,0x50f000f0000000f00,0x50f0000000f000f00,0x50f000f000f000000,0x4b0b00000b0b00000,0x4f0500000f0500000,0x4a0f00000a0f00000,0x450500000f0f00000],
[0x4f0f0000050500000,0x4f0f0000030300000,0x400f00000f0f00000,0x4f0f0000000f00000,0x40f0500000f050000,0x40a0f00000a0f0000,0x40f0f000005050000,0x40f0f00000a0a0000,0x40f0f000003030000,0x40f0f00000c0c0000,0x40f0f0000000f0000,0x40f0f00000f000000,0x40000070700000707,0x600000f0500000f05,0x400000a0f00000a0f,0x500000f0a00000f0a],
[0x600000f0f00000505,0x400000a0a00000f0f,0x500000f0f00000a0a,0x500000c0f00000c0f,0x600000f0c00000f0c,0x40000030300000f0f,0x500000f0f00000303,0x400000c0c00000f0f,0x600000f0f00000c0c,0x40000000f00000f0f,0x500000f0f0000000f,0x500000f0000000f0f,0x500000f0f00000f00,0x5f050f05000000000,0x4a0f0a0f000000000,0x45050f0f000000000],
[0x4f0f0505000000000,0x4c0f0c0f000000000,0x43030f0f000000000,0x4f0f0303000000000,0x5f0f0c0c000000000,0x500f0f0f000000000,0x5f0f0f00000000000,0x400000000f050f050,0x400000000f0a0f0a0,0x400000000f030f030,0x400000000f0c0f0c0,0x4000000003030f0f0,0x400000000f0f0c0c0,0x400000000f000f0f0,0x400000000f0f0f000,0x50f050f0500000000],
[0x50f0a0f0a00000000,0x505050f0f00000000,0x40f0f050500000000,0x40c0f0c0f00000000,0x50f0c0f0c00000000,0x50c0c0f0f00000000,0x50f0f0c0c00000000,0x50f000f0f00000000,0x50f0f0f0000000000,0x500005f0000005f00,0x50000af000000af00,0x40000aa000000ff00,0x50000ff000000aa00,0x500003f0000003f00,0x40000f3000000f300,0x5000033000000ff00],
[0x50000ff0000003300,0x500000f000000ff00,0x50000ff0000000f00,0x40077000000770000,0x4005f0000005f0000,0x400f5000000f50000,0x400fa000000fa0000,0x400ff000000550000,0x4003f0000003f0000,0x400f3000000f30000,0x400fc000000fc0000,0x400ff000000330000,0x55f005f0000000000,0x5f500f50000000000,0x55500ff0000000000,0x4ff00550000000000],
[0x53f003f0000000000,0x4f300f30000000000,0x53300ff0000000000,0x5cc00ff0000000000,0x50f00ff0000000000,0x5f000ff0000000000,0x500000000f500f500,0x400000000af00af00,0x400000000fa00fa00,0x4000000005500ff00,0x400000000ff005500,0x4000000003f003f00,0x400000000f300f300,0x5000000003300ff00,0x400000000cc00ff00,0x400000000ff00cc00],
[0x500000000ff000f00,0x500000000f000ff00,0x500005f5f00000000,0x40000f5f500000000,0x40000aaff00000000,0x50000ffaa00000000,0x500003f3f00000000,0x40000f3f300000000,0x40000ccff00000000,0x50000ffcc00000000,0x500000fff00000000,0x50000ff0f00000000,0x50000f0ff00000000,0x50000fff000000000,0x4000000000000dddd,0x4000000000000eeee],
[0x4000000000000f5f5,0x4000000000000afaf,0x4000000000000ff55,0x4000000000000ffaa,0x4000000000000cfcf,0x4000000000000fcfc,0x4000000000000ffcc,0x4000000000000ff0f,0x4000000000000fff0,0x71515151515151515,0x65454545454545454,0x74455445544554455,0x65555111155551111,0x65555444455554444,0x65555555544444444,0x70555055505550555],
[0x65055505550555055,0x65555050555550505,0x75050555550505555,0x65555555505050505,0x65050505055555555,0x75555550055555500,0x70055005555555555,0x65555555500550055,0x65555555500005555,0x65555000055555555,0x65555555555550000,0x63311331133113311,0x63333111133331111,0x63330333033303330,0x63030333330303333,0x63333003333330033],
[0x63333330033333300,0x60033003333333333,0x63333333333330000,0x6f050f050f050f050,0x650505050f0f0f0f0,0x6f0f0f0f050505050,0x63030f0f03030f0f0,0x6f0f0c0c0f0f0c0c0,0x6f0f0f0f030303030,0x600f0f0f000f0f0f0,0x6f0f0f000f0f0f000,0x600f000f0f0f0f0f0,0x6f0f0f0f000f000f0,0x6f0f00000f0f0f0f0,0x6f0f0f0f0f0f00000,0x60707070707070707],
[0x70f050f050f050f05,0x705050f0f05050f0f,0x60f0f05050f0f0505,0x70f0f0f0f05050505,0x60c0f0c0f0c0f0c0f,0x70f0c0f0c0f0c0f0c,0x70c0c0f0f0c0c0f0f,0x70f0f0c0c0f0f0c0c,0x70f0f0f0f0c0c0c0c,0x70f000f0f0f000f0f,0x60f000f000f0f0f0f,0x700000f0f0f0f0f0f,0x70f0f0f0f00000f0f,0x70f0f00000f0f0f0f,0x6af00af00af00af00,0x65500ff005500ff00],
[0x6ff005500ff005500,0x7ff00ff00aa00aa00,0x73f003f003f003f00,0x6f300f300f300f300,0x73300ff003300ff00,0x6cc00ff00cc00ff00,0x733003300ff00ff00,0x7ff00ff0033003300,0x60f00ff000f00ff00,0x6ff000f00ff000f00,0x7f000ff00f000ff00,0x70f000f00ff00ff00,0x70000ff00ff00ff00,0x7ff00ff00ff000000,0x6bbbb0000bbbb0000,0x65f5f00005f5f0000],
[0x6f5f50000f5f50000,0x6fafa0000fafa0000,0x6ff550000ff550000,0x6aaff0000aaff0000,0x655550000ffff0000,0x6ffff000055550000,0x63f3f00003f3f0000,0x6f3f30000f3f30000,0x6fcfc0000fcfc0000,0x6ffff000033330000,0x60fff00000fff0000,0x6f0ff0000f0ff0000,0x6fff00000fff00000,0x60f0f0000ffff0000,0x600ff0000ffff0000,0x6ffff000000ff0000],
[0x700005f5f00005f5f,0x70000afaf0000afaf,0x70000ff550000ff55,0x70000ffff00005555,0x700003f3f00003f3f,0x70000cfcf0000cfcf,0x60000ccff0000ccff,0x70000ffcc0000ffcc,0x6000033330000ffff,0x60000ffff00003333,0x70000ffff0000cccc,0x700000fff00000fff,0x70000ff0f0000ff0f,0x60000f0ff0000f0ff,0x700000f0f0000ffff,0x70000ffff00000f0f],
[0x7000000ff0000ffff,0x75f5f5f5f00000000,0x7f5f5f5f500000000,0x7ff55ff5500000000,0x75555ffff00000000,0x73f3f3f3f00000000,0x6f3f3f3f300000000,0x6ccffccff00000000,0x63333ffff00000000,0x70fff0fff00000000,0x6f0fff0ff00000000,0x7fff0fff000000000,0x7f0f0ffff00000000,0x7ffffff0000000000,0x700000000f5f5f5f5,0x700000000ff55ff55],
[0x600000000ffaaffaa,0x6000000005555ffff,0x600000000ffff5555,0x600000000fcfcfcfc,0x700000000ffccffcc,0x7000000003333ffff,0x600000000ffffcccc,0x600000000ff0fff0f,0x600000000fff0fff0,0x600000000ffff0f0f,0x700000000f0f0ffff,0x700000000ffffff00,0x7aa55aa55aa55aa55,0x755555555aaaaaaaa,0x73c3c3c3c3c3c3c3c,0x73333cccc3333cccc],
[0x733333333cccccccc,0x7f00ff00ff00ff00f,0x70ff00ff00ff00ff0,0x8f0f00f0ff0f00f0f,0x800ffff0000ffff00,0x700ff00ffff00ff00,0x7ffff00000000ffff,0x70000ffffffff0000,0x97777777777777777,0x8bbbbbbbbbbbbbbbb,0x95f5f5f5f5f5f5f5f,0x9f5f5f5f5f5f5f5f5,0x8fafafafafafafafa,0x9ff55ff55ff55ff55,0x95555ffff5555ffff,0x9ffff5555ffff5555],
[0x955555555ffffffff,0x93f3f3f3f3f3f3f3f,0x8f3f3f3f3f3f3f3f3,0x8fcfcfcfcfcfcfcfc,0x9ffccffccffccffcc,0x93333ffff3333ffff,0x8ffffccccffffcccc,0x933333333ffffffff,0x9ffffffff33333333,0x90fff0fff0fff0fff,0x8f0fff0fff0fff0ff,0x9f0f0fffff0f0ffff,0x90f0f0f0fffffffff,0x8ffff00ffffff00ff,0x9ff00ffffff00ffff,0x9ffffff00ffffff00],
[0x900ff00ffffffffff,0x90000ffffffffffff,0x9ffff0000ffffffff,0x9ffffffffffff0000]
]
def domain (i : Nat) : Nat × Nat :=
  let w := (lookupBlock domains i).getD 0
  (w % (2^64), w >>> 64)
def dependencies : Blocks Nat := [
[1,1,1,1,1,1,1,0x400,1,0x400,1,1,1,0x400,0x400,1],
[0x401,0x401,0x401,1,0x100801,0x402,0x402,1,0x402,0x401,0x401,0x401,0x401,0x401,0x401,1],
[1,1,1,1,0x403,1,1,0x403,0x403,1,1,0x403,0x403,0x403,0x403,0x403],
[0x403,1,1,1,1,1,1,1,0x402,0x402,1,0x402,1,1,1,0x401],
[0x101001,0x401,0x401,1,0x404,0x404,0x404,1,1,1,1,1,1,1,1,1],
[1,0x405,1,1,0x405,0x405,0x404,1,0x404,0x406,1,0x406,0x404,0x101804,0x406,1],
[1,0x405,1,0x405,1,1,0x405,0x402,0x402,1,0x402,0x101802,0x406,1,0x406,0x406],
[0x407,1,1,0x409,0x407,1,1,0x409,0x407,0x102407,1,0x409,1,1,1,1],
[0x40b,0x40b,1,0x40b,1,1,0x40c,0x40c,0x40c,0x40c,0x40c,0x40c,1,0x100007,1,0x407],
[0x10000d,1,0x40d,0x404,0x40400007,1,0x40d,0x404,0x4040000d,1,0x40d,0x407,0x103407,0x408,1,1],
[0x40b,1,1,0x40b,0x40b,1,0x102c08,0x40a,0x40a,0x40a,0x40a,1,1,0x40a,0x40a,0x409],
[0x409,0x40d,0x40c,1,0x409,0x40d,0x40c,0x103409,0x409,0x407,0x407,0x40f,0x40e,0x407,1,0x40f],
[0x40e,0x407,0x103807,0x101403,0x403,0x403,1,0x403,0x405,0x405,1,0x405,0x409,0x408,0x40e,1],
[0x409,0x408,0x40e,0x40e,0x103809,0x40e,0x40a,1,0x40a,0x40f,1,1,0x40a,0x40f,0x40f,1],
[1,0x103c0a,0x40d,1,1,0x40e,0x40d,1,1,0x40e,0x40d,0x10380d,1,0x40e,0x406,0x406],
[1,1,0x40f,0x40f,0x406,0x406,0x103c06,0x40f,0x40f,0x4010dc310a4210801f0781d0701b06819,0x4010082a08817058150501204410,0x402004030c82c0a0270982509023088210641805c160541404c1204410,0x4300bc2e0b42c0ac2a0a424,0x100c020c02e0ac2907017058150501204410,0x10d8340c42507817058150501204410,0x40100c330b42809c260942408c220842007c1e0741c06c1a06410],
[0x42e0a027098250902308821,0x100c3c0c02f0b82d0a42007c1e0741c06c1a06412,0x10f43509813,0x4010d8350d0330c8310801f0781d0701b06819,0x4020f83d0f03b0e8390e037,0x4030f8360c02f0b82d0b02b0a829,0x100c020f83d0f03b0e8390e0370bc2809c260942408c2208415,0x10d8340cc320c4300a027098250902308821,0x10d8350d0330c83107c17,0x4030f83d0e8370c02f0b82d0ac2908018,0x10d8350c4300bc2e0b42c0ac2a0a428,0x4621344c12c4a12448,0x4651805f14448,0x4641344c12c4a12448,0x114c4a,0x4661946418c621845f1545414c521445013c4e],
[0x46618c611805f1344c12c4a12448,0x4661545414c521445013c4e,0x4651805f1544d,0x49d,0x40a2b4ac2acaa2a4a829c7f,0x49d,0x12aca2,0x4a4,0x49d,0x4a5,0x4a6,0x40a2b4ac2acaa2a4a829c82,0x49d,0x4ad2acaa2a4a720c82204801fc7e1f47c,0x49d,0x10048c0801f0781d0701b06819],
[0x48d,0x48d,0x4012288721885210710801f0781d0701b06819,0x490,0x493,0x494,0x48d,0x1010010708b22888218852107511c4511043104400fcb6,0x498,0x48d,0x126c70,0x48d,0x48d,0x40c2288922087218852102011c7a,0x12e870,0x4ce2e470],
[0x1368cf1c448,0x10200033cd11240e024d534cd2340ce334cc2f073,0x1000db124721204c12c761d44a024d02f47a1e4781dc741cc70,0x1028dc344be1344c12c4a12448,0x11284812c07374d2308c1300bf2f4bc2e8b9,0x4d32e474,0x40f0284b37cdc36cd835c4912076134e1380dd358bf,0x10200012c49120d11300e024d534cd2340ce334cc30077,0x4d42e470,0x138070,0x40812807384d5308c1300bf2f4bc2e8b9,0x4dc368d812c09380dd358c11ec7a1e4781dc741cc70,0x4df368d8038e1380dd358c2304c02fcbd2f0ba2e478,0x408000d113409038d5350d3348d0338cd3307b,0x10147c1986519063188611805f,0x10308922087218852105f0c02f0b82d0b02b0a829],
[0x40b204801fc7e1f47c0c02f0b82d0b02b0a829,0x40b31883208812007f1f87d1f060,0x100c841f4620c02f0b82d0b02b0a829,0x403014cb31cc32147e,0x100c7f0c02f0b82d0b02b0a829,0x1030c7218800c02f0b82d0b02b0a829,0x40c3208a2248821c86210661946418c621846017c29,0x40b32483204801fc7c1986519063188611805f,0x40b32883208812007f1f87d1f02a,0x1030cb220811986519063188611805f,0x40c014c9320c530c8b2288922087218852102d,0x102cc8310c320c82204801fc7e1f47c18c2e,0x102c83208812007f1f87d1f064,0x10308b22889220872188521065,0x132cc831cc430c821982f,0x102c0532cc730c8a20c30],
[0x48d,0x48d,0x48d,0x490,0x48d,0x48d,0x493,0x494,0x4bf,0x4e230096,0x498,0x48d,0x48d,0x4ec,0x48d,0x48d],
[0x40603cf83dcf63d4f43ccf23c4f03bcee2645e,0x1030000c8310d43403409388cc2e0b72d8b52d0b12c0af,0x40b020e30d4330c8a3288a12809f278310d8cd298a52909d,0x10c8360d40e34cd2338cc2bc9d,0x1000320c49f0d8e839c350d0e438c0d3b0ea3a4e6394e2338b1,0x40c000312ccb203409398d02e0b72d8b52d0b12c0af,0x49d,0x13a0b328432,0x1388d2,0x40c000b20cc09034ea2e0b72d8b52d0b12c0af,0x13b09d,0x4a1024ed350d3348d0338cc298a52909d,0x1284e42800d3a8e9398e5388d5298a52909d,0x40c0d80e34cd2338cc2e0a6,0x1008f00dcac2aca829c680f83d0f03b0e8390e0d6,0x43a0e4df0e0dc368d935c3729c6a0f83d0f03b384e0374d6],
[0x4d6,0x4f83dcf33c4f03bcee3646b0f83d0f03b0e8390e037,0x1008da0f83d0f03b0e8390e037,0x40a008f52b8ab2a4a829c6f1b46c1ac6a1a067,0x11a4df19cdc36cda360d70e4aa1bc6c1ac6a384e0374d6,0x4063e0f73d8f53d0f33c8f13c0ef3b83a2acdd,0x402018df2b06f1b46c1ac6a1a067,0x4d6,0x4d6,0x4e0,0x13e0f73d8f53d0f33c8f13c0ef3b83d2b8ad2b0ab2a8a92a0a71b8e1,0x103c0a35c3e37cde2b8dc36cda364d8384e0374d6,0x4030a027098250902308821,0x10d8350d0330c831,0x401010471184511043108411003f,0x405010061946418c621846017c5e1745c16c5a1645815c56],
[0x4020186f1b86d1b06b1a8691a067,0x102808,0x11c4761d472024071ec7a1e4781dc741cc70,0x497208951fc911f88e1f0070349c26c9a2489623c93260942408d,0x40f0140032cca324c7318c5310c32f8bb03807308c1300bf2f4bc2e8b9,0x103c0a364d837cde35cdc36cda384e0374d6,0x40c02c0603cf83dcf63d4f43ccf23c4f03bcee,0x13900e034ec3acea3a4e6394e2,0x14410f4390d4310b42909421073f8fd411033f101400fa41905408ff3ecf9,0x11207c194621846017c521453e449114410f4390d4310b,0x4fa585504b12b4a52849d26495234852041905408ff3ecf9,0x145d1644cfd3f1015b96241905408ff3ecf9,0x47d1f060291414791d4711b46919461174591545113,0x13e97c58d524f53c4ed374d9344c52041905408ff3ecf9,0x15915f5795c5695755553549515412141905408ff3ecf9,0x15013f4f9304890c42909421073f8fd411033f101400fa41905408ff3ecf9],
[0x15c5703e9444510a421073f97d5ed7a5d5745bd6e41905408ff3ecf9,0x50f4397e595544c92c4ad294a1274992548d21480f9,0x1599474cd1d47119461174591545113449114410f4390d4310b,0x4581589d3e9735211e4751c46d1a4651845d164551444d7e,0x5354bd335d1574f53c4ed3a4dd364d1324c525,0x1559102357f5d56057d5e56d5a55d55551535495154134,0x527,0x5795d90f439735c9714350c5610b6017b5e9755d16f5b936,0x56859d6643d0e431595250b5b56c5ad695956458d6258537,0x51f4a894235825a55b4b52c4ad294a1274992548d21480ff,0x5005a95d52d1e4751c46d1a4651845d164551444d81,0x5025e96c5815f5795b569575555454d52545504e983,0x5222408d2617b5e9755b95e4ed2d4b12b4a52849d264952348520,0x4531454f5394d5314b52949521475194551143509415013f4f90f,0x12616057d5b569575555454d52545504f53c4ed3a4dd364d1324c529,0x5394e12e4d5055ed6d4f53c4ed3a4dd364d1324c584],
[0x4e05e5785dd7646d115cd855ed7a5d5745bd6e58106,0x5875ed7a5d56e5815f5795b569575555454d52545504f12b,0x5094754f5394c52d4a5254851d465154450d426197b5e9755d16f5b92d,0x14494e5354b5254851d46511875b56c5ad695956458d625853d]
]
def childrenAt (i : Nat) : List Nat := unpack 10 64 ((lookupBlock dependencies i).getD 1)
def traces : Blocks Nat := [
[0x10fc70841e010b86017,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[1,1,1,0x4b7f1a6257c6e9a85721777,1,1,1,0x6b65f571cf9a7ae16e0e17,1,1,1,1,1,1,1,0xd9e9ce173e6b1f2570b702d8ae17],
[0xe9a2fabe31857217,0x746e67f1c8a63364d1e3e4ad85f0f07,0x2177ae7895b22c9f358ae42f07,0x10be0c51817164af41f938ad8af87,1,0xe8dce571c58a628ebf358ae42f07,0x25cc19a3031d0ba4adc1c5ae42f87,1,1,0xf1b57c6ec4615e82f07,0x1adf194b1bb261b2615e82f87,1,1,1,1,1],
[1,0xea5b178d8e1c661f268dad85e0f87,0x25c99a38319178e45ade1c5ae42f07,0x42e298cea59eb257a0fc95cc1c57,0x1c38ba42e4e97366a1b2715e82f87,0x3e7a2e71c8b5cf88e2b90bc1f57,0x7c5e90bd04b915e1b256886b707,0x878d1158dba4d8d5938ad86b707,1,1,0x262fe68ed6dd922b84b707096ced7387,1,0xac01a46345eb9a4c2b617,0x1f16b217382dab18bf350ae16f0e17,0x7c5e90bd04b915e1b256796e0e17,1],
[1,1,1,0xf8e8b2442b3cb6ee17,1,1,1,0x363a2f8ec62e5b857217,0x7623a4e385b16b70d92b442f87,0xe8dce571c58a628ebf358ae42f07,0x45ae199ec738e71a4adc1f15c85c57,0x22f8b4b9c1688bf350ae16f0e17,0x1f17c70b9e2c5d88c1c2b2425bc385c57,0x84b3d8e189fa4c2b85c85f0f07,0x746e67f1c8a63364d1e3e4ad85f0f07,0x2177ae7895b22c9f358ae42f07],
[0x10be0c51817164af41f938ad8af87,1,0xe8dce571c58a628ebf358ae42f07,0x25cc19a3031d0ba4adc1c5ae42f87,1,1,1,0x878cff1461c6df9a7ae42f07,1,1,0x3f0f87c698a21f9a7ae42f07,1,1,1,1,0x748fc657c6ec4615e82f07],
[0xd9cc31cf14435bc387e685ae42f07,1,0x761f8d0a5930d92b442f87,1,0x1c3e3c645587ecd4364e2bd05f57,0x22f8b4b9c1688bf350ae16f0e17,1,1,1,0x7e4b99fa1fb2571637ae42f07,1,1,1,0x25b593e4d1ac67e92fa4c2b617,1,1],
[1,0x1d0071ce0b6ef8d92b442f07,0xf8e8b2442b3cb6ee17,1,1,0xe1671319c68bd738ae42f07,0x35b2fabe318570b6ee17,1,1,1,0x612acc7e4b9c8693e5693239110539947af52f9bf20ccff1fb3c459bd13ad28ac05978d7b893e7dcbb1d573e7466d5727d8359a716cf9b5cf8d193e63587d031b93d5b8f06be3818ea9a06c6d67e8a2f0b13cb86718ca2f50ae5c6e17,1,0x38f8d633ec6715b8570bd61c2f07,0x1c38ae33c671b7e36b78d2615c85c57,0x84b3fe40d2615b0bbd7307,0x87e378d86c65718d9dae7573af02de1c2f07],
[1,1,0x7e3f390ec85b56317e6b15c86b707,1,0x1d06317a857217,0x465b8786c6d6e1f342d6796e0e17,1,1,1,1,1,1,0x85c5bf218b78dab1e2b85e82f07,0x35c0ae89f8a144035a00b3268e1e63b4df76e38067a3a79709309f3db3139fd301f707842681265be6c664e18779d86a676887d017692a01ce71da5250bc8eac6439807c723e6cce31d2e00fcdb9c019e83f69f0503b4913d9e17cde03ebd397cc9f32f7f00783a769cffd7cb5693322701a2c72331b1a917c0d1a1ccb34943139b19cc61e01a37880cc899a3371e4b099bc570b631a62f05b838459c4b75188b5ffa6ed8d18c3496c6c76fa8e0fffd82ff,0x465b8786c6d6e1f342d6796e0e17,1],
[0x13a17a2848a9fcf9844e3a3b1d91f3a7b474f33f1652f00e138bcfc80cdd6292f2aef92cf5189ec4d5243d2d1c009b463c889ae8fc99d09d70b698eecef29114009089b71c8eecf07af176ec7006c9b81db81353babd8b57a1e22b5c1751629a6cd9497e79b336e5d8877810f2ce70bc9893c4fe11dd2787dcf98d55ed476b3f28e5b679afff0342b75085c56ff78957d18698466dfc834bb9e7b5a730171559ebc6df30f163e395346a648c8bf5c7b856d63697a068f5ca8e458eb3f2c2593ad121e8df941e6b39e3c64ef67331a6f543d85e5bd8ce6814cdab67873164e8760ff16d0593d2ed85341b05ed0adacb7b37b1fcb60e76b70396f617c5878d87e314e8aef02d9d0be210773a75edfffddecfa15fb7c2ff,0x1d23b84b6a816c5f9ac57217,1,0x458439cc8dc07cc21193cc114985329138f85ec5c1d05c7e2c5ccb7665b81c3799085f9a5cd83fe68ce6e67c8284b08c23230c5dcbf396328e40998a2bfff8c9633367382debf34296c615b0bfde0ff,0x362dcc00a2ac61574638a71258ab3632c556267e1e73e1337814d987631563085cdd9cc743f078e960cd5339e322d70bd41c266dd583abffbcb751f1b5ff07b63498692ae92c2ec76fa8e0fffd82ff,0x363a2f8fc9b3502dbd7217,1,1,0x2ae1dcc06b0d090e8b73162bd5f3ecdc4399eaab3f2b33a4d8b3362c2e58763805ec1b9bb389e6ae90b96ff939c78b3f3ae17a8391b83934b44488b5d9a7c5d270012284b6742f8085c53b8782b07542a85d5f8b682cd0b6c3d8360bd6d5b41ecea3d1bfb7c2ff,0xd8e8be3f1ab1a5bc56c2f07,1,1,1,0x10e0b6be693984251a3e5e9b58a360e9b390fa33078ba308199ce34d0cf1b88dccf998f99f24c654378dd9b7993370109c61c50d8b841e010b8b00bffe2c4bd27c5bf35a96f1f2570b90971e0ff,0x84b3fe40d2615b0bbd7307,0x3a68bea6390e922d6c2f07],
[1,0x3c6652d8c2b617c57307,0x74d164887cd3d7217,1,0x3ac11cc2180652be392d87c5fb40ec702e480ae38e67ea62cb3c4f5ab8457e4263d440f336ec3599a0d2293312748b3a9929890571b5c5b862400b4176643c5a5cf8f1b1eae1f87d70b70751bfc2ff,0x65565e6ffa742ac51d6e3f07abe56b00d995801713f2344ff1f9050e73c9f3ea22c697915801d08a43b19b1c4bdc4a38f41f60cb79054f9b5cc2220420b0517c761fc0d45b806a791f0ad363a37e14b1bf188c9070dc6e17,0x21816c2a6e122c217d54d58b7385a32334e7264a66da3f8dadc2b7a222bfc2ff83fdd6222a930a3b7ec17,1,1,1,1,0xe9a2fabe31857217,0x13344c4a587e88c2b617,1,1,1],
[1,1,1,0x12dfc28c6719e5b16b70ae42f87,1,1,0x3ac11cc2180652be392d87c5fb40ec702e480ae38e67ea62cb3c4f5ab8457e4263d440f336ec3599a0d2293312748b3a9929890571b5c5b862400b4176643c5a5cf8f1b1eae1f87d70b70751bfc2ff,1,1,1,1,1,1,1,0x705b14cd1818eb1a4adc1f15c85c57,0x30c16c5a89318a31d4225ebdd04e6cda921cce5a16fe315c20fc599ae72729305c203d663c2c3d457156491ed02358d2e4596e8d83fdc5ebf2db1918c5085ff62d816f5ae173859a77857217d5fef87],
[1,1,1,1,1,1,0xe0c65f8ca71862c3f350ae42f87,1,1,1,0x70672eb0fe3461b2715e82f87,1,1,0x38d613e71fc5862e1fe612c6d78531f273f195e7b9e7d9be397fa7f0ce633c50b23711b9828aecfe31746adac31c98c52895243cd3a99b08b3d60f00ac7accbf99eab85eb5f922ac85bc16e05c72dc02ff,1,0x22d8c8ba3868c559ad7636b442f07],
[1,1,1,1,1,1,0x38d613e71fc5862e1fe612c6d78531f273f195e7b9e7d9be397fa7f0ce633c50b23711b9828aecfe31746adac31c98c52895243cd3a99b08b3d60f00ac7accbf99eab85eb5f922ac85bc16e05c72dc02ff,0x97a587e86585721777,1,1,0xb1be39a3868c559a17636b442f07,0x4b666c457c71eb0f0f8dae42f07,1,0x7057c1525d44144f9c1263c994699fc6fd108622f495b16a4f399671a5bfe3612debb3161eb07c62c5ab3c6663b68a5861a2e664a219bc3ff57f999580998844be3d7cd6b5cd25cb9096f5adc1fee17,1,0x38336a7ae7c4715e82f07],
[0x612acc7e4b9c8693e5693239110539947af52f9bf20ccff1fb3c459bd13ad28ac05978d7b893e7dcbb1d573e7466d5727d8359a716cf9b5cf8d193e63587d031b93d5b8f06be3818ea9a06c6d67e8a2f0b13cb86718ca2f50ae5c6e17,0x1c6ba6c262f5e361084c89be9951772dc3d8c7fd4b6260b615f1928eb5c2f507d1632634d5a0f60bba920a3fdbe17,1,0x749319c6dae16ddf1f0fae42f07,0x35b2fabe318570b6ee17,1,1,0x4b7f0a319c68e0b6ef8ae42f07,0x35b2fabe318570b6ee17,1,1,1,0x61af9fac7dbe5578fd680b2db62b5a0042aa9425e067a43c8f4a50b37c1c2bdd5adc522074313192f153255de574407397944efeaf96fc902d8425f1506dccf128e5b0f88d3757c44615e27fc6b1ea45fc3eb85b85c6e17,1,1,1],
[0x8b5bc18cf16e93058c5f92ef0ae42f87,0x18571c6457c31cd92ef02de2b617856f0f07,1,1,1,1,1,1,1,0x5efde85c238b4b7b8c3bdb821dadeb8eb7a15be3d08ebbd812f8115d9ee520fe2ef9358b4f79279e7b8d3f43cd9c0116a73bc775ef47e18c4166134f7ed89fbcb257e060278a4cb06639e9ef24c49ee516ad962d84ce999c9a75e1f9d1eb3f380704cf9bde129638b9b8bb3e6c6fa55aeb5b61e8f61a9eeb767c7160b7cceb3cbcb0694614af2cb7e41bad12eed3c6730eefe67e74329399f55544d6f5dc976738c0b98afec9dd6fb135554e4fddd397912aee6485811a50af6c2094029700b8eae2a126f49afed8f616d6411933a0e330f9d5a5c09c9a226a0c3f693c809cf98df1f576d5ec0fca3dbb2cebc7faa3db20c5b82bac16eb8ee0088ad64160b8f20d5e00813dd032b0a3793fdc070af06a17def0234085f96d5dfb348298e057693f0e62071d2b8d2cc73073d6681161af42b17e737638ddbff56655556d31cb1045065bffda67c6613fffdee073b7f5757a24ca2dd8ffe6e1c7ad8df4e6b5b5902f74cadcbf90d9c16b59ee83e3e3fdcbf84b612f10f3983b0f716d1463baf6baa2ee30b88b9953ae80e3b2783dd75c741c5527f8d84284bb3d99203820be5a85ab84e15d7df941ac10738e0857,0xfc20bfffbc57df38fe16fc3feefdc2bfed6b2bbee0befdf77cb9f8ff34d30471d779e7b79d874924b2,0x4208d9e6c1759cfe60db27433382bc31771fc251671ca335b83c92674e3a1bbd652ef18b6eab824bbb2f397e5ddd087c3cd64e0fff7bb316cc2269aff632b7714f3c5b1ab494dcbec32fb60c9666b2ef18cbb49f3a378e5ddf9636164a67337981319013697e17c49ebcee4b26afd85ebc2e5b7b27c18f7bb8b4a21ddd97ea25e48782fd6170e33b907083d7eb5e2e7efeeae95ea2af5a95f1ab564fc79a57f5f8c40e040dbbe2c3b8c1f15d7024bcf695d749f2430d80c48af972f2dc93d7a93f1a022dc1a52f08e0b5a3d84133004c6c2adfc27a95ebde32337faf5fbc410bf5717dd7eaef5ebd4b754874be21f19f3ebb2fbfdf2ef17cbe0fcaf2fd5e727efcfb57bf290eff8b7dffaf6b5957c5e6f9f3e5f3ffebcb7f7ebfde79e97a49239cbeebd9b97dd9785f8d74e84173b5796e11d6c58952067385fe74e0820aebcc23162e30b37d5f8c771bebbd778d75ca64cad846bf1855e75c2085f5afc3efbb2e357867e34bde97f1a5e94bfef75df5dbf2e5,0x48e489e92897064f99601357b780cc2e079ab6fcd2cd568171368e62d3fb8d2aaeaeafc2f0ae6b3d976c09bfbbfde89990f57b24b1c3bfd7c7dc3e2d6b28e6ffd7fa5fc8ebdc6f2c2fffdbebbe1fefd15f1f1fdd757fa10be063dfffdd6b6a17b420f6,0xfeedfff9c74e3f85f2376b5954b705ee4b741eef973f1fe69a6def45779e7a04924b2,0x3f3b7bc77067ba71fc2ffca8ebff5d5ff6b59582eba0f9d079a698e79e78e4924b2,0xdbe774244574a952b9df1b4cf9c899a451efc4e455999622cfaa17764cefe8d8144081acc398b5eab29114fd04dffc76d5e3122049bc294d5b9c75f3131784a8322bb40c367c3e84dae7403b15ca359a765baaeed91e1f6bc86f79e12952c5f31a22d59c698b9dbc7e6f11cad7f775cfccc2b016cfa04a3ee0fae50b916b70f310b837dd79d3fd9c99a0c4b64bf0b18776741a02ece5c7876a3276e5073af98f2be094098e6ec5d3b9afacbbf334bf92d139b996711f5c17c5fb30add4697d20bfc2f75ee82ebfdec1f6ce7a589f25ffc4778d976e690046e1feb3e22cb1965e4524b99d9cede697ff4f1eee6a51521a556bcdd2aaa9551769f57e1a718c503dfd1795760d8008fdcbcf3b1173c47c044af1719e1df877ceffe07b04187fffee71cb5423bcd8563acc10e7d89f3ec3b3b3fd79a081e3a5f8738e3b955f8fb1254a2d78aea9d00ed5f63222c46f97b8310f5e8881844d8b5e22d5b249f5f5e15a6585ebe67a69b0e76b789f3dfbed89f592c924ae3d87f1b8a10676af3af76fb08b542de90c2f32278113e1e5f2f44fbecb1ab305c2e161df3e0ba8f7dd6dfbdddf6f99ec0f5c787e5df89f6fde957e1f2c3d7cbebf7d785f7dd76f73b8c388],
[0x3fd54874598c9b4e3b976fa4925941d9eaf07d3d7ee9345e7aeff8da2b3975c2eaaaacc232e4b24920bbdd77bfaeaffffca8ebdd096fe85e010bddfbf5f7efbb583ef,0x3f3adffab6f856b41f7a6fd8b6a4e2382e77f24befad6b3e83bd7af52ddbf7ef,0x3f87d4a362e995673439e45a8bc42e5c7686548ded36f2594da864c7afea49a23a36bda97785932d212e32db2692242124d281449bb20c9a565a9313cdeab7349b9f0c688bcbabb018c0babf019d1cfdbda3dc0c60537fa481d31286e91bb20b76216c0ba820214e3397b3ddad289ef2636a284a3daf6488ffb53e6f344a5e119501717c4d98479d298ab1946de9b3f344f468753009b32502702103b5ae3cf3fd9e3134b9f89af4b9f9db0357aeb2d63722266da19accce5251ae7c151a361334f5536606b3ffe6403d0328581dcf143b943ca3c3b51a1db5e135657d8a6d60c8cec3563b7d5fed2cf38d23330c03f493f25cd64c453849cc995fe1633327523c83e1b832890a347c43d2a0016976b68df8cf4a9a9b8bd9acc5c0aaf44823c331c69d677934d9f32c4676e1dc445b41e4e64b9387e90d2dc6146f8932b5668e9273b6a33245b6d12e71f1fc53cf66772be122580cfc29de50ef7747a2801b0b48f65c5db6af6fd17549ea3f39b17710ce8fc6ac654ca448bea02511eabb8389ecb7d5aaa54d814ca3ea9c9f55cd914969057e8a2923e036011916447ccc804176cfd5e9436e9122afa505ef22211e45dadba781742df3fae883469a68fc8a51d9fd2d9d4a51c93178dcd4b754e8d77a149711bd736be2994534c2140b54cbd61397b1dada24bbdd68ae6ee3d2c5f328a25025dfd3cba7d6efb4cdda25b1c5efa5fd0df870a7d94f67820f4735e246bacedf0f91e9a4903ebd977d8b0849eb5676ba6f055961b314237adf5961b8d1b525a7fb863c6f696d339f1ae7a528ca99161f9e9afd91444fb3c5dd7a2efe31f751d8e53171cfeb96d733b285e6b9bab3d29cea43a7a26c9d671f9a08549e7fa718e0f2aef693f0bf97fc3bd71aba37304cf644e63156af2282d83eabc07f9a049ae827256a39641da29cc0c72f259b76ad161b16525cc18ea4bd8dd802c3213bf1088c3ae8c9bdb43b85cccded03f11850d57356e19b7accc7543cb8c36e6a4543d323ce07efbfdadf06f38e38b4d219d577fffd1f9fdb0c0c45fc62e30c0c560247c9af2352d1f688adc668b8d22bff05b0d8cf177b0d07b706ac0aa875c98c33da643e1cc9178a96c33542275c6f63538d12d2dd4b9c14b59e3aacc98c01dc76c11c8aea0ed616b85b851bb5b57552646585ff233499832a1964b39299b36eaeae305719071907182bcc196482a179a1305d50ca9d7,0x565be396392560352de49e7bf761ff77c33fedfffc96b1d60bff82e5665557bffbd4a942e977ef83ef75242e0bddbf2cb2,0x5556e4627221b0ae7fb964bbff55dab164078afbd9a7fbf7aaaa374b7e1387ce9ad9c3373cb2c9df7972d9bbfd19f5b885f7bc6cd5a6ffa5ccdfe17f9dc96cd05c61c3f18701714e87a5aaaa75d59a699edfbf0fbed46cebb1b52a37fffec5cc39d74b2492fb867,0x36fccc6c624794d7c05e78c6d5bd9b08a99db54c6cfd65b68e0b2c122f73dfa7e6777ab202b1b8b1157f73678e3313f0f13d92df5a40e699e091a8781e89521b8ff44e127d720c764c1fe1140ac79e906d5776e2aec38d9980b84eead6e29bbb4dba46dcd95f0ad26cde92fa42fc4923dd9593dc50b0893a20f727efebcf4956170653de65cb58d933a99404fa76305eb458f0c4c036d874b3a7d7c79f988acdd25bb095d6eed5270dde26cc06123ec68db895cde3c77f45b607d0a152ce0e47615c75ddc340292b27dfc32b4aaed970d9c0d9cef485640bba40614faee90f0ef65831d88bf7b53e2629cad7675fb717261b2d8f65bd3193f84bafe3d3f22c9ec6b5a9235b221b2aab0a88c148151e416466f21fca4ef2009884c8b4d3e899d3790564da18d7d0aa1f42c1e6867a6b9e830dd8ebd0e76e2f5802b3ae839cf6120148ba4ec63bcaef7e58e246affd5e072ce8b3f09fa62f66e973aebbf1abbf12e850f8d288c14817fdef0b7a2bc83b7dda83444f24cb213ef0e7b6f4bb758134b52241082ef2209e58763bb07807e3bad2e0f1949f75e4e0aff33773307798e031cc17543f35870ec617b0c8177851bdfbdde9991ecef7308e391c883ddbaea9a15497601dd330e7b82e77fffb2aaab33cf3c951c526ae75d3aeb9c29c2be5965bc2a2305207eb185f0bdce705fffb857,0x307fd578c73785d3e5cd763c9851a4658bffce75d90230b6dbc0dddaa73e4be23ec33e2d66a3b974d9dfffac75e7431d7d1d4ac23bd2001c7c169978b108b9057f3a0f30c1e8180500e9beea413542c5962de18b8a9aced5eeefb76768b585c5477de27794048ddcb71d7386ba17083048e93b4fb2ade425fffd27bf7b289c8b1eddf1b9dc61fffb63d8631c1eed3ecc62596ddb4b2434e12cd07a4370b1dd6c37c7b89f1b3bccf0face647a6641db5ecef1b7a4cff72fc6146758355d88ba087882ba9917416a4fd4ef5ba305e665aba062815c1342979f5caecd9969793ceef35d3ed2f29240cc30aadb56ded837df480f6f773d9cabec22055f4e6956b446b39710a59d91d8b7be992a58b162c82b5d75c12d7af6be8252bdc2cc58b7d04a348b40ae0d7500c5c3e035d72f2e34daa952f9e88d84979c17cdaf5e84108b1e99f4b98811fb05870aeb85c6ec10671167022eb0f759e8e0036dd2c5e9fb5bfb33dcff333ff0be4e94652150cb65fe6ea19da099a826fa8d2b3796a67dceba477e30c28ae182173a285eeba5fe6d59a69b0fe72f6d8b8fcca492b5ac54ff9a678b7965327c2f615ed87b05677482e2d6c2e73867b8272a7,0x1ffde4d6edfffd5995574dbcf3fc33fc2fc1f7aaaaacc96492497ffb9e7b146dec2935382e77cec3efdf71dabef,0x8b4ff1f28fce8affc2b23f61e13633976542f6b233562e74afc5a900b3371933066afd5b7c639bef5ac97c2f8a363fc385ff95ad96fdf07deabab07,0x1fab6ffe69bef5ac97fe31ddfbad6b5c75f2cb2dff54ef856b2b02af55c3ab72a17,0x6d6b2bf9bef7d2fe475482db0f5b0ad07ff6ba75d5341525d382e76fffeeb1d87,0xe3ed1bd48dfd0be3583fe9b5b0dd36749a334bc9d69f5c597deaff78f4e320e6d2d261b9a820d1255555dd4da8bf63d5545757ebd9bcae40d8c7acf93ca3fcbf91d7f84bd74da29d0ec78ad85e0ff5ffffab92aaac2ad615ed34d305c8e7dcb628aff79e792,0x111e2928acf183e2b6129619e1a70b9555995acab7ece3baa92d4e06d757c06c3e35c3860c2bbcf3d818ff6b7d554e85d5841d5,0x303a5bd48d9d98f54670f8d3947e9b4769f736dd0ed73abf19ee33acccfe406c224aaaabc33236b2d936e6f2cb2fb933e7e97726752d583aa01a986be92a6f218401bd67c9e51fe5fcb59dadf75d36fd3bb25702f073affffd5c955561e75ed6d5ed34d36ae473eff5ffaeaff79e792,0x36fc79ebb517b755969d3a52f9cceebc1276ddc79c7ec3d4e5a74b7a98b3abe9c72b861020f273d33a96ced1cbd6d7346c60cb6b9d764d6d4584b42f12dc45bb85cd96ce5ec6e6e0ffb5be1b5d5e01a0f0d60e1836ae1825b3a178042e18e9d7,0x17771193ff705e5e35c39ce3ef3a702332590495f70184f3d7a177bbf7db71082859bbfef75f7efbbc67cef85f7bf838d9d7492a4969b237655554249ea495dfffddde7b57792a54a177dff9d7b9cebef],
[0x48e489f38f2dea99badb756cefdacf59f23affffd5c9557f97d7b5b1ae1ed34d363e85fe105f79e792,0x6a61331fabe81367743386085f5bbb32ec5cb969871ecd2991566b7a3ac79d526affd698f669f563c5a0c40061ab7abe265e264f7fe1eb777c2ffc9d4c965d2c58d98bc3ef79ed64e624e77ef7376555560e97d749279efaef05c356c2f77fff77dff7f867,0x4478d4a35952cc7ceecb9ba88ddd37cd34d15ae2b1ee12ea9d7554e4352d9d0bddd4999d069ba74ed9cce3566adb6feae744586118184642e17d48dbcf3dabfed6faaf07,1,0x98b126632f9c7b9ed9b59fd24bf0793730dd49592eb6359e4b1f3f8e1ac1e01267a836bf0f960d292571c1d556e36da61fa1fece069cbd34d325f4bce41a0c9267f4bb6af6c845d6f7fed079c622fe151fdcb7ab1bb2b6b7f5783fece17,1,0x8452dfc82e8dce3b71d578c440891051abc61f47e68e39fc806ac21e67073dfc9f33f3cdf36d6ecf45052bf0261a63c6d5643eb67e88e25ee3e0dd987b8d70b62cc942c542c58f8c2cf193f8f2416e0e6741cb9fb99cfc8d3e3c8633fe14c72c4a2f502d8ae179a70bd702df,1,1,1,1,0x21816c246e067b0c9b2fddc956d59d166699bcb8f1f90df67ad2941d249583aaadbff797f82c488b6676b66e5f0a9b5ce5aa2396f5b39ac8bb69b8e65e4c313ee30bd6d2f9720e1316925f518ea3ffedabdbf6b5959a699efefdffb5c17,1,0x3fd42670a4f69e3ff8547f83ffe5c56d6b0471c717269a67ae4924b2cb2deea487c2f5b82b6f7f77f57,1,0x4efb9ca9b160f6d2b13ffba0f77ee637678ea1a8fe1733732ff76f0befdef332f3ad8da5d9cdbff856d25bab32aae432eec3dc1779279efbc1fe2fc70f8e010b8bf60fbf2cb2],
[1,1,0x1fbe15f637df5c2ffeefdbfffac6accaab71d71c17b9efff03c93cf5c952ddbf2cb2,1,1,1,1,0x4406d75f04dd8d4dac6c66f3558e9937167411323ca1e51664e80edcff377ee956533b0ac4a8ad6f5ec5992fe2cb5c766cd89bb01f2e7c0eba63385ec4f7c7045b594efda52744c5627948340146c32ec8b5af1e1a79633f71eb22dc638ae2bbfaef40779bd2f64c02616d240f45859de25433c9caaa8cfb278ae3aece37d8b9a930eae254236730e45edf2aab32d53a1ab7bfcae09afdf4a9d88460e3cb57ed1022ed5c41d3ae239441ca2c66636566fc9c60cf656bab2fbe97556bcf1cfd5f95555511cb63ac1936106ef7dea17c433855a23bd313ab2e338b92059c0908b5922cf6ad2481561706d0f246f38b94ebaa1bb56117ef94eeae972f2dc75f94e54eb6f02f03aab0dae1f158c1eb070d3e6112d9302d8572bcd0f0f683daefffe2cc41d8516e1e9138706d185c2f8b1622dcb33ae10afbbf383eea4c5719cd303cd458567bef2cbd5cc5d8e58fe3e523615acb1881131daeb48b7bf77b6fcf37b87cbbfe72cc9d02969626480cb395b17892092b9c5d8e3ae7b4d84b0cec6d4da415b15c17ada5741d23b9425c4b7e50bdd71c177bf37ff6fc347aff5d1dda4fc3e17feffe5f,1,1,1,1,1,0x36578e77e7ec6f905dad05d359fe32f9e7fb153d887b2edea0f6c52b4f4ad4728a18c6773cd87a3304717bd3cb097730c84bd249eda5d0b1f75467db6cf3813adaf9ce6f8dc6e3943295dbefc836ebf14dd188209964db1ab518621425547145074aa0ca4526aec6eeec2c2aad1b4a2d9692e4d020015dd65af4a2feda55a92da5e536fb9b06fe875b3cf73e2d8a537ad028809ba8ed7c7a166a4c06d37ce68ea56761a744e641e180270f53e78e1a6f82b9d5321d4707ecdaaf654a52fcb41319bc8342e7ec94f99d36655312d5d3b184ee4776ca3bdee2c237393fb42cc680fb8809b62e909f87a6efdfcab81d41183209ffdfb1e7411b3d7d8a29cda66fab5650254da27d2ab2d7a527a34f471b8adb1cfa0c4e3f81107619f09a25a097409150fc5e66cec275866c07cec972a27eb504b52b5a8b8cce59bc7a7ad4f364d8eeb40532a56b1b628b343c899605af0f1e32dcd18ac3ea2ce95fac8a8d3a9db793cb8959802a9fdb7606db72f6d076c7ab72cfae559080eecb6a9db8a3b9289f9889b78aa2ab767e2a91b3e642a54e484ef29815107d6f0799b27308e8f174ecb22e00be00b1e0cecd54811b2b2d39485569e519b5f2f3d1e7878b2a909dc96e63b493f3ddc5401d15c662078fb9b2fd256773717a7c166f4caf2514c4c73c9329839bc49269b60e63b669ad969b5773b759327d680f4ca54db6f2edb49d4c595ae7350ea18de517a9e5a8b7fe9fb0612f18745445a2ac98ae6316532d7cc0374f21dba7cef2b5bef89d984efa96e6ce83fe7f68fa21297851494d6fda2c4aa0e931b764ca7f874dd276e5b6b1ef39985ab6cf1df977b738d8c6d056eef3a23d6fbb15f6646db8ca64d2862e6f709174cc8370305e28dc2bf4739f65021f7e655cbb236c1164629595a318b5c66b4b03fc468eabced657b095f0257cdfd9e5b6427d87af978a4aebd1fe6f07fceed79754ba66f58c8d2156a0ced6d642bc7709d3b5739aacdeaeaababeb5cd4ad17da91371e4aaaaccccd21ede8d03a7410e7f7f1bce23ab33c1e4c2244dc95997395bf9e55f8c8781bdeb8fe226b65939b2c1e45e5626f2eecebc595b03709b5adbf7dbe73048868623410d62bf91802c7742f40acb7da8b69661cc66dfbd6447dbb399df0a3c655424e68a11902e3336c3fb467bb9d98501f8311660e671cf8c3d8217a3892aa3caca3df0082f719bfbbfe67d610757e356017d6db1fe6f37a0de0bbcf51ea15c68771c1edfb7ff334ea2c2f631ff87fe492495dbf7eff9c77e8e55525949078eb7f51fc2982ee17,1,1],
[0x7e15382fd821b488426752c5b88d4c9447990a4cb4b7f6808c399b197fd9b154dbd8c5b854e5cb610bffff14b700bdad6160f32c9ffab35ad5b995,0xb2ef590da37a68ab79d3916dea3d02837bf14b392d6de4e1f4bdf41ad9e4f9e4ab47c8fa291f4f7a403cedf2035dccbf5fc9aa715b04cfb73b9a7cc232c729249b32dd775009b86e9c7bf1fc0ae96ad9b69824d1f4c508b58bf3ca938b82362d5bdf61e6e5e6e4fc3cf686cd305acf89c5e5283f80483d6ebfb1474c5719ba1f6c8b9e687cf88c7cd54943be23ed883cbd24f9f41e7139ef8993ef68735bbe074755873fb7578f2b1c7cf9fa0d5a42b7161f19bfca5a284b7818508de3180df59f973cbe4658e29ef8e25e85f17df577f3e62a8aaae2011635c037a344715b1ec73cc68705cc562b844e39eb4cce2237828ae2c0acc5f600addf0ec7f2bf8a40bcd34dfb41edbdfe176983b3183b357aaf55762d8384253c5f8ad72a189b5459706f442b16d0b9bfa3368f95075602897390b9c80500610d8035bc3fe6cf3c29b716152c6089d34c7aca2d5518ae1dee485c5abf57f328d99a462eda40b8af04100a72c2ef6c397395b7dbffb9f48ac1a3554617ffd551867b595,0x1f9376ff7971c689465d96b6b700f5e3ba392325cce64d357cdfe6aeebcaa0ab5a7653ba03de252d806ea61daa29cd33568279e0726ee0ae3b7911e54a172631dcc62de0c6e302ffee1cc29cb739edd4f9d70f008f77ac1f0116f2559595a0afb59f2f16278f334d94cfbd7d12cd34ccab768ced74b3d59ed67f119c8407598d96620caaed6cad82b6f5477dcb2d6ba6f727ea1c000fd23eebfbd1dd352abc2bae115ffa52fc02057aaf95557d35e16afafc67ac0842fa842bfee0ce157841dbe52a57a75def5f971f9f1b5f05b8385fea8ae6fbc396f2fa92bfff33dbdc3d7e297ccb7d0d6aef6bf16af8a8de1e5fbd25dcbc5005f13efc3efd06f183a6f83f44b28e0f22e69aefc0467631122c4e05a37f07fe1edcb5fcb6b57d92fff72b89555d481082e17c2c3ddffff16fffc22de4aaaa84f705e679e792,0x7fc6ec604cbad6b3fc2ff87e0f03a0e704e0b9df3b0e5cffffcb0ea9d90aeaab6b5d6bbffdf34d36f79e792,0xec35c56aeb2f5ee0b611bde4cff1a4ea4cc2fc1e02d660f669810ab401b7faf097fe43c78835d6336908619e208384160ee1e1f1c0ec1f010b9b34b675c25e7a7c99ba738299064bc14bf84fcebd3dfeaff4ab254e4eb8eb9f1a33ffd19ac01136a3802804e48e7ed64b6b61e00bfff07fe17636aaaf2ae74ebbd7af669a64bf79e79270baaa9cae5965bceffee79279e,1,0x120d7ceabe60113f2d8334fb43f96b1d84d7f290cbf384f9eb29f67212cbc7887f9d4749cb71f97730b903c3b3f3409a77c43e7ef75da1dd75f9dd8c3dcff25da43aee793f9b923a2c7325de17df3629a67fe1ee61d691737ff3658b2c9e753ce4690783844cb19637c0655d2cb2efad7f8fc142cd767a370842ed2e0f8b16314c958ae67e758b4358d9892938733dd823abfdea845f58350781edf0f0659650f39536d27d4b62514b4987ca0f905fde1e2abd5d6cad07b539b8494ae6f5665cb7e4f3a905d9ac98b6665727dd705df16cea37f56b9dff9bf35ad618eda30ce905d24bffaafaeaf73d7d062fb0757ff4ace17,0x60304c61dd729bf7407a3086f3b07e7a6c4d7a75d7e3e4ed9d307576c3abcbe8eef03b30f337a23dce824d460b85abbd8ba9023f82082e7aeadf2af06aa1dd0ae1cae9f5ca32ce2e96d1f562f266a4a4bffaeabd7c5c4b14c56b33f00b8a4112ea15e0f74483c879a281da23a25ea5e57bdff61eb82a2a4eeed532fc55155c5cc160e3689c042e59cb5737cf317f7587424dababc7a62f702b3174de345a8adf9a61f5458deb4cc582092c57d5feae7fab4aaccc004df20faf021ec5a7e2f97830f8947079a69bf6c3db7bffe8b3702c7e058049f2dd2d42bbb9aa31a9b4baba583971635f5c2b05d2a515c1d02ef6839c1587555835802f04346fa0560856c57116ab9b79f1877cf95fabf99e383fe2d2fe2b3d64a5ce56df6ffee7560a3f8fff554617b595,1,1,0x98ae0ccf356a3a4e41194cf556c9be6e21525c977b745ab9ab2292c3a38404e07f61c39dc69a1a0b873d3c279b83d9cda22c50fb484330b8b8c78cdc2360e1a317e2a79fed34d305041f998665401f17006c5fc2b2cebfdeffe6d2f061c4dc1048b7139531ff87adc1f0be1ee1dec1ec1de85f7bab9d71d738587ffc20baaa9cabcf3c91dffdd96596f,0x23ab8233d3da5b9e5dc967230af2df96506ba765c3141525c9b7c167070663e6d2192af09706cdc0f6b447397a0c25aa97e5af8e57f4f3b8211090b667e780baba41f86f9fc7cd1bda579e77ce29695ce7a269c30726d2ccb3a26d51a53bfff9d739e9cf5dd2e1f0d33729bd165320efad6cacf761d5095555b8d285f5738e3be17c417296b2ee9a6ca67bb57555b58eb170e9a699e79e49ff87f88fc1fbbff3bf07,0x43f277fd28d25fcad54f33fca5305608c3cfe63ed6beaff6c1c1a44325219a0685bb81758041a34f2bf880fc64e09989475ac9b4b0c4c1edad722563806878cf5374f04ebec445a3f66d3ffebf8d60fafbe8e2b62a1aff28f78d357915bebabe0362ced5f29fcbdb2ff352db7f3105d5cffa97ecd9899f5c799b6af603e09fc6d6c601ccebe3da5bda184c05c5bdad60bfe0ff55a244c844b0b4b824b2e6df57ef7fd99d7f9dfb36d6f1c6c2b188c39c71d870bc1df7ce4a7257fe1cb934c74c924965bfffb9ed87b62b08b05683ffb58eb1d7,0x19561b9cb6a03a0f4fc6038eb97a3fafaff4fad3cef3cf569f9146527ed7d27316f3e7bcf439db16ec65a726fd75c4e413faeed3ce969fc5ccaf9e6e76e0444edcaf11f5af60739723f8204248e334f35b4d1f1a2d3e390bc525f29c1c5a38cbca276831e7dcf4ce8c1965a2de3645a7b07907d16ad7964ed518aefae33f430d9c32281564c95613162a43396138e8a072ad6fd5128d9da9e943d2f42efbe1baddf950162ded852e02df6db330d0911c045f183c84f0281251e0401e71cda7c857690f39e2cd3b225a7d5163787cf0a631778b8c023b4b040b41f7bd5e06fdbb4fc1ed793e2902eaaaaff20be593fc28c528849f2d97e84f4de6a7a5ded38b96078795a7b50f9ba721d39063c18c7f61e320b8750c824d0466e110905b7cf13e82334e3c20ff43d254193a59734d340a12c65437782b65b83d34b7d551b3378c59da40be1e0820c1cb0bb9c172e2492596fffee7d25a0d1d94617ffed63ad07,0x1739fab32aa86b7f2ddcebfeec4c777c76f9d0318761d555599e49e7beb1ffffbbabea28ae1d42e1142faeb07cb2caedfbf79c7757,0x3fffed77febfeef9df0baaaab33cf3c97ce0befaeb92e90e38ec417fc0f7f96596f],
[0xddffddfba0ffffec17fe72aaab33cf3c941ffbd3afb574a952dd73e3af73e0bdd96596f,0xfeefeee8edf1547f0ba8b4263d82ffb0b26ed32aaaa77fff3b0f6b1dab9d679e792f85abfff95ac11d7b0507b6fdfbee,0xdcb1dd870bff39c5dbf041d555599e79e4beb1ffff3a5bc61eebae160e70411d96596f,0xb34a48d1226d59b4be3a39cbeba5f7675472172d54532edfb7ee35561e925f5e640c22de79efdadf0baaaeaf9385e69a6,0x13ff89dd5819d507aa033b87bae069ae345169fb3be2cbba061165dc1e9d204901e007fc69d7d6b6146750c549aff57addca4dc3f9dfc3ce3fd95555f39d6b70715e4cab5a0f69a0f34cf3cf25ff85ff71d313deb9d5ee8385eecb2cb7fdff07,0x7f8c3ce4918e730ef31eeb9dffdca3b05fffc2c3aaaab33cf3c97e0c38b00af00600bc171c75d96596f,0x1b7feafec19fffb1d60bcdffbc9649256b62d5f15a0ffc2dfbf79c202f67a96d75d73e,0xfc37c33fee2376fdd875555664bfffd2e1de49e78e38e0befb57ffe0cb2caedfbf7bd,0x3327ec2b967fff6b48bd178398f60bcdffaa704e0b9d8394dd8e3ae759effd23a16af96595ac11d7b0587b6fdfbee,0x1febfd5fe8be89c8dd8effee5555660bfff85abbc93cf0ab1c01802f07e0c3e596576fdfbe0,0x9dfffd2953aac6d47ab9c94e3ae17ff67b682c7582ef7ff36492495dbf7efb172f82f6,0x1b51b7bff982b5ac161e0ffd57b6b2a12baba5ffe564babdadbeebae3955529d755285d5,0x7ff664eb61f3525e4af68f6bb62ed75fee2dffd73622ccdffe3b2c9f563d5e6555542e2f0e6d70bbcf3c97f63fff2b58ebaf63b57b6fdfbee,0x7ff7ff5ffaff5756d6b7fef9cfeb877a69a6cbff4aedfbf7c0451fbc7ffdb552054763ac17,0x74dfed8057f5519b6b40db668c141336f244c9556cdaae75d508b3fcd0f3735a6c59badab36aeadbffd5deffd5cad6575e39af1c9de3987ffd20bdadbd5d5c2eaccf31d7,0x347322a757ffadb4bfffea37579b298eb98cfefd5fff7b2de75d2492b2aada6de17],
[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[0x7e9fac8dbbef4b07bf6ce4ac372ec1729322d37160ae2e7f772d0c1d404c56913ee785eec750c3e963b433a6f53bb0d3721dd99ee5d74f056f0a9abec276c43b0185acc0a45230b3d4e376168720e2d4c5dd2ab4c7a7cea571ca6f0bb08cd9bdb2ee969a59a8a6d5b8e3ea2b8542fca9879540f4b099e2a74ba9ec9c22778a8a7a967b659d6bae1575e634851e080b82d6afd1ff7b6f96f4daeb7c9ebc085fa6f60da5dd836f6da4f3f6b9c5360184dea21a6ad9e8bebbae7b36b2e921a4e030eeac81dfee639488c594c5c42a29edeba4cf4f2e37ae92d5b9aa72cb5d099eb2621db3597490d25c54e19e7a24b46dc237ab330ed4405710987db9de16a23b912c98cdf31ccdd5a96afbf7c47794988aa72eb7bcca2c534b45a1b9cc2d27298cf012ab0090f3b0c66f68c56b15cf6360da84ca7ab723bcde52eb4eaa133aee22e2bd94b76796cb3db7bf49c57e296339e0cd5ff8bb37846f3361e60bef38f07b6fec11424073ea63a29be5363c3b0e71a2747b8cde0fa603d2f9c3c7dc1e21f2fa2f45fbce9711f52cd94eec80edee655acfcee979fdc54ecdeed5a28c4f362bb4680e3381a87dbfd3aed634669279322aadf79b51a4cbe18f057c7c6a0c61e2b3cbebaefcfabec2998fc8a4df94a52dbc299bd6d44886f89a3c9bad2774257bf0962225787f689f0e4b487a48a4b6908943604d862dda65858f190522578e71fc21dd7f0ac105c2df8274e36148f2cf28dff619fe19edf49ec17ed83169dbac6acb415d9ffdd094c0ba27cdd5a483bdea4e026ebefbaf90670aeba50db2f9f6f7d2e44af5644c9975222ea0c7f20e767a608141a4f7cdece1833dd91809a6348971d75caaaaccaadf32cb7e5f7bbd5ab52b7cb27d2f6ea97b77e5964104f92adf03f78ddd0e338104dd70ac4a5bacfaffbba0eb59fe6d4b2ddd7faa2fc5dbecd1a1c8bd8d0ce93cf1399fa79b2df9f2f3c93ceb241583fe0b27d57ebab6542ea8655a1b84f60820565cdc35d874baa6db09b0da30348bb28bdfacc4a4f045cee0fc41f3d5e354eb869cde0cee95c225606752a83fa04bc40c5b82c79612e1f7ff19a5825838419d5d5e6b3d683d82f63a0ef0747878385ce7bbf57c8eb85aba5faef6d67aadad6751c164a177aab9d7,0xfe6bb7fcca19c7a417a722973d4fc17fe0735625dbba9582eae67dc67d09cee72a19cb3371fa5da878013e04ba3d0b2745e3c688ce0399f97a4fa61e1ac34fda52cf252d01dcb34d35b5378ad6b55f2ee1c07c56f6cf98526bf23e7cfbf3ac0b85652b187fd819aaaaa95f0a2bbae56d47a1368ebb49596013f0f411fc5ca92dc15617bfaff0ff59dc114c3174d2c22c2b0b1e20e20be2fe2c39da9dab9df4ec3be8e65185f835cd0e9c7f3f43b45db415deb8e927d16f445fee5a4c4924af3bfdf7cd9db159e49e79d482bdc3bdfbdd5e69b14cf7ffbbffb7d24b5e50ba477fe94eb5aee5d5ece70aeaab96fcb2,0x1c1c9507ddc4debe2c3c484de409279d5e5bc01c4dc6421d56234ac69634697cdf896ef78ad8e990988ebbeb87600dd42b2183cb533993b762cdfd220d789ab904bb794ed741ebaa2f6f58d4baeae9443be3697598ccea32dde52cebb7bf532eff0eda6902f1b6af57cb20bf2feaf8ff0803cd67dafc392b2bcdaf4843dfaf02022f2d267b8047d15c46a171097c3a0c47eff6cc7abfe64c7b88c3ff9a5ae1e71a4e33e2ed6166f0cfe2be5fcbf8cd4af7de7df116b6b5e17b175ff5f17e699e51ccf5fabcb47178170e9602e90a17c630fbffff84f6fd20ae952e1de2e09baf7782ef7c3c41d757dad0598e7dfebffe202ff555566,0x3a9494f6a4ddb8af7cea178c5cd456a3fd5a9fe7d2b378b06f453db33deaaba3e07e6dc511975950d375cbc06a9c285668e173d0ed75756b80c785f1d50bfcccd34d96f14579c7bf8e78c4a0e924e2c56f5459aa72bf33a87658b078042fa8af3ab9515f7ef15eb6ac670ae71c47025c2b6171197f16f90aef3cf25fb5beaa8c2eaab941d5,0x4bf6d0ed5822a191f35795ee6b9da560e12fa3e0a1162b11fd4ee8e41cfbf4ed57e2e2e2a7cd3e6c94887d36809b6d8537e03b4bfea8fa4bf99fe6310203cc408af0b9cff4cf0dd24e78af9bd855efecdc1ab2b5558e0c2f66abb59da6439409dbc6bb56a9c77be6997010e5ac76dc5d199e3e3140c3a0f556c6e13be0852fe33bf6dfbec8e7f1aaf44403773d659a7bfae0d586ba5a27be96e1c0661c01f17ca979445c94a8665abaeca38d99079b11cbfe511a49f48b3d206b915f7357e6256cede97c43edb40179acaaaecfe95b7d8441ab9c704c1077416807cfe17fda60bdb0eeef5ebb1b4b4750184ff97e75d2b57b33afb65ffd950baaad34eaad3e6da826b06096f0173a10b86c5cea6b7defe1df61ebebd4defb8f0f01d7ffd5b595b5702f8757ff7b673af655f57,0x3f3898fcba7e439a3a9c0cba84bb23e7f72bd50057c91cd5ee93cd1197e66dad7cfa693b92ca27a2e8256fb768ba5e3e9fb78b8b0cdd430bab77a0d4dfcdc15f9da09e7d7b3c2667b316ed0bbf510ecd3f2cda9ac95f205f4e864d0a365ce4ef6e9d18f47d630b760bdb9da345164f1b553a26fa373e76761dbb5027579e8e573781713630e2bcb13c4dc4cd1bfbeb3e7c09db7ee53803fca66f20bcb166dfde05de660b1942456759063890752b9301e0522b290d2f5ad1820581a55e38c78e6f5cf6496f64096f0177c1d1789169d8aca0fdbfedc3bdc388c46ac73be91bf8f633be9d873b53b5737f4aaaa9dfd35ad2fad615edcd0a26337878cd17a5d9b9a6a069241e692edf266ecb527efbfab85de49e79fe3867a00c3be7d8d3975c6118deed5c47d710f705e69a63beb189b102bea202e92495ad708d5ecff19d38fe70aef3cf2596fcb2,1,0x1f36c603cd842ee718da6cf591ae2b6f833306868e3e89e46f65eb3757ffb41630acd7ff0b19298fe2dccdfffff176555b2c7aac9079b5982f31d9857,1,0x705e9f5c759b3231a79128b2d77487e9219a0668023dfd68520e91be45f3d4792c4d8572b420b6f77de6a13b0d746ff5108e544712247858a4e79eb387d656ace5726cdbcbfd90fa76a5d5a9c01de222f4d8ff70108a19bc0e7e97d6e28f42ef9775bcb4bf77a7e71efb47e7d3fcfd8f5d89d1666f4f2b5f6f7c7078feabf6aa92aa98445620b02c39472ebe5cb870e6a6e052f3f2c2f92135cb97814eac7b57ab03915e3491648f9272c7cd5c35870751103b75882b019dc12720b36de7874107fed22f3b2ccf8e72eee12de02f0042e27c8f32dd82f61fdb8495af2a7ebfe4b6231b5c0f330bf76af761fa26a61bf267b4bf955556e805b3690d8274d8e1d81b8d1e25a42fabc447968587faf50df385d2e036907d464162ed615eca11dc57820f17620734dabcd34c179924ac5bff57f87f26c2fc1ee492d445a56b04fb57b7fef857fbe0bfdd8dbc93cf65bf2cbfffdc2bddf,1,0x18886cdce5d77b79de5643dce058ddf4ecde4d510bf8b9b0be24ef02b4ac19d9840052a3345b4ab0be8b3f14ae9b2cc47938cc1c47d707872b07cfad92ba56ed3ce3cfe759e449cf3d2e2be8d4fe53d37a2f63e3bbf1ddd378841e4c36add36f034de2befdeff18aa6c50b83e8675de0dfb4b0d857801eb2ecf371d124920a0283ed267658aff0bcba0b0e60cd7ab12e67c31c3c7c11ec34b6b91699c1f83f6b5d6b166daf993af830787778573817d96286e7534cf48b5197bef56f2fabfffdec1c2f075902b582f6fc107de715e670857b5b7dbe71df555566,0x382be7efc3fa8a9e81d8519118eef6afa3fa07c1a2b48fdfc8ddcf6360ab0b98ac5c06c7a671f331ced739f6fc2747096ceb747b2f48837b92c79e3f415cef9ddfc7062779ef3dfb8e9610d33c3c82b4b0678d3a96af665e3667b19bedee1febbdf1020ac3bd47bfa90bf0c60492c6a4e787fff57f85e5d1e66b30c2f93dabbde6791bc841dcf3d15ccdb030dcc7890be17dddefaef75736911de0bbd66f50b9b9a6788dcc957fffa5c385f0e95ac17b3df2757e3974b57b592b2aaab325f4ab7bfef7ceffd2ffd7,0xc125a19d5196f7d1fe4021c564c6279f20fd56ab6ed2a0d15ff229e9d7e46bddd0f357f3e4561951526693f55144d86396219cddba6fe970e66d3bfc7f8f7c34610bab4542e3ed05dda401d006f82e4669a6cb78b079c7bc4641026a660f527ef7937ab0b8d5868e0e2befde179912b9249dd5acab7febc9bb9d515d5a3997d525db82f771cddabbe42bbcf3c97ed6faaae507,0x3885ba2bbcbc09798d877097d78c7ce51d6c4183e60f6fc23e6ec79a076a5bab0c3f644a4beee4eb3ba6cd4dbfde7b87b9c9cee4a75ae09ff2081ebb2cf03cd0c47bba21da6ac5bb382705d2dd71d318b21221c34776c6b9db4460885dc2bcd7d743f623253d267a69afc8b85d29f3bf317dfdf3eea0fdbed92e8671962b8aff1846863576e4489b58c18c165bdb1692e0ed6a38129b492c927d5ec96d6b7d59dbeaff11b439490e9d4cf6492497f7fe0ccdd81bd77cddc17b4096e15ff37eefbb383e17fbe7922bcd318b81283c1fbafe6ee7ba5575e67b924f833e0b9c76bae8ff76ebffefa0ff,0x1b91a7e9df3e675ba2bd6b225ddc3ddadd832f389f0575c705d47749befe6da387cf9997f5e64b94a9ff7b4df38f7ad8481c31cf979797d8fb66e1e9a64f9bf7ef7f87a01f03f685ed07db75625a2cb0753cca72d7f2b059ab89bebd858820a0ffbbee291f3876086d10201ed83e3e2139e6aa7dc9ed2bd709005067736391b1b45d871c1447b5d5de79ebb5782e18cc7be19ca584c39498939b3d6b4d3253041058b0e66f97ff6e4acb79f0ef57bcf64a337f8cbddd5ed6b08995555fffff42fffe30ff],
[1,0x3fffecaab71d75d5107623a69a67b24924b7ef0b7ddf83ef7e97e77df7c2ffd7,0x1d189c391399be3787d37774b49fee9111d7499fb833fff72aa9d704b3aa4c49cccf4d304bcbfffdbcdefdeaaa75d5b8c2f77df0f34d33d924925bf7dd8c3ef,0xa5f8aff4bfbaf38ff6fef0bdcaaaafce3bfbcb97c17df34d3257b75fe105f79e792ca0cb2,0x178e68907206813add14e261157775cf57b1e5dbe1f5dddb877ee8f7bc00ecba30cb8f3d92d45e2c5043a3bc1ae3be3765db774d8f2b8bb8262aae4af3ec758ade0677bebbc80f4735dfcb06933dc81da1c9efd99e74ef9b75c40027e89844093bda21360d2d162497c9cb5ef35cf315d2392a092d201e30e0d3be13fe5024644a5f639ab555bd4a825836df6f045346c923fa49f25493fea7392c16f5588c7c84bc6ba1daeae71c73dabf9c7b017297705d47f2fea379e63673df0b7cf0cce0ef3e4af0619a83f9977dc25ccd9e1625bc6f0ae73ce00e69bebcc177c942f71843faf71d9b39f0ef7c62ea2b8a22c45c10bd8b737a2f187fbddd5ed6b08995555fffff42fffc20ff,0x2b7b6aea62cb08b14f225dbbe6eba63367df699a657db877a7b6f4d196255b9c76932672ed4aede7576ee4f63b26aa66bb3877ad53bd6cc69156bfddbc914f8794b483abf53893be23e69e6ae990c78dbb3c3b9ee49e5eec1e2f2ebc79b9dec80eb0596d9ad33791f65531d9c6b33e73a2fed2a8af2924a11ea5fd9e244df4c4dd6226faf99595886adb0dfada1d6c21bcd62bb0c19013d5d2ca6fff51be3c36aeecee5dcd2dd9d79a6b64ad9c6216c79a5762569b5f691e4cb7b2e7b7b0c98676c4e4f5dddd5befb22e8b96ed1f60c48faef5d77b8ddc6b099167873162c3f1893796be263088a5e5250a6432c813559957755fe951d7091ba8e3ae7103bae6ce41a49e1b65867c8efeb39e3b29c422ea8c48952d362782ca55a828ef6ef3d96583cfcfddbb7ac839336efeffa5fbdf8bacb8b0530f37de9a698238e3bf07df404872779644d224a747292a07d5e733875732c2b57317a107736b36c3b4ccc9249288f3a5b87630ec922f0a8b825e6679865cd79a7dbd0ba77365a6aeee23dca47195ec95542f974bd3da8d5f8b7355e95557a655554236617af6b2c7c78d70e1cf4fe164903c69f87bf6abcf4dfc5f6b38fdccabe3aef58ef991d207f5f2b3f99d8d27c9abfedfaf3785d1ed69ad638eb7cd9fdf0185f7df7d9246721669796b30d8dcdabbe91782d85d5d5d55433e1df2aa953b85c5d60f6f8f52ad5f5085ec54177957dabcc54f8a9c2d546759f05fff9beeff99f57,0x547c6ff75e71fedfdffdec6c2e36aaaafeefddabff7ddbee0bef9a69823aebfcec3bcf3c96571c17cb2,1,1,1,0x360833a4cc913bdbaefb0f84f38a5a8853f0df0da30aa142fdbf1cfdfda4cc162de332095b81e3aee8be555566665ca348f1798b1214b528f07d51e03d1fd77a46c424b979b7685d0e0dff118be10b4857603c85f93611b30be2ba82e86573d757006e5dff021020827bbe2ed07caed0580596e3667ceb3d737b965ee5ffb72a437ba55776f770eedd7c3dcaadf25082fb4ce0ac1fa56ffefeb867d17abd95b63ececee3e5baf6cad6b6595bda43596b2ae1d42f5fff82b3fc79ec9a378fb8e0bafb35ecc1fe296b7ca3fb17fddec104023f8bf2ffddfddd73084642083c0178e8dfe00bc1f4a952bee5e50862fbf7fa5dd0cf00577577aa2fc65f49b09ee5abe594df2e6fe1fe97defc162dc30670befd74afb2cb2dff3aefbe5427939550bc75bfaa17fc0e17,0x173750fe90b0fd093cbeba73d38e8ade5d722448f046ed70b9fe775d29ca137e776aaa9876ff42813f4e9fd86d8f2959597a4eba49c0ced91d0f89f94af2719ed9ab3a2f713b3b6847bbc347b7a99861ce0e2c52620f3158838ce15e219e4c5f0b4b488133b8c2f1db1a272a335c7312ad09978979240dd40fcb87dc4fcb654059f31b856ffdf472ffddf277b8c3ce37a97647beb848540de07c55ed4a37fbdffdfeb12da61d71bb353ee93cef9c66dffabff107e38620f0094b3a01d99c3bd7b8409508c0f9991a2b11e5ac7041da34f771ac57f1760ef7e37b742f8f8d2fffffa10bddbfe9d87a393b468e2c920d8bebdad682655557ee17,0x4a1aa9fe9943692e093355b65a6d07f4ea3850b7800cf141a61d4e6b724da4c0cedf3110b18dfd3d75be50cca26a44761e2b9a7d10c54fa1554ccb27fc39edd7563a00b0da000c234857fd9b75aeb3be8eea9bfca6a9a787048af9e3ae800a28846c395ca62bdf03114df060836328b84a2ddd4bcf7f98a80725152c6c3d54cd4033cd838073026e724ab6c10e0d8410da9b5527b4edf539b6785506eb394670e593fe5bc8f6b175632dce87a33e4edd849d8654f61ed2835fb20ecf13a6db14492e73eb9b639e3e078f290758d21303c5e3189450b1068950acd34634b7a55c64b69867590d2502aa77fbe22dcc2c9bc42aa59ddd4eba98e047b5a941db1c1d6ceecef293a37ca27896899b162e9950281e24e3d17ca35294ebaee0d6ba29d3ad5afba9d505f49f5a94a1b335c89cd52e854bae957554bc77952a52845d4bc6464f774a7a8035e2250935926bf75da5408fd477a59dca1cca691271e89e421e2891f8f6417a80cdf37cec4da41a75d99ae43049f648c8760179bb576781c3966a32c1e8860248fe89c5d9af49b79b6fc8348f771f2edee56ac5d3a2a516415920d3b79120494133c223f184b2a151264ab0d1bfd7196e1cf830e4c69aa97d742fc3288dacac16169f29d669ae29b70b850cfd6d48ae6ba8275a9fa770aff68e6ac162fe69c2ac9599e854c393ad4a8cfb85db645da5cd0c186d3a75de2234ab4d442d35e92954a5aacb4b166d2ded74fb68769e8ca9c990f1f21b07c87e76e86d52b2c39e6d6686528845226c9800462b5eb0e4ffc78564b421c98867f89aecde3c47fe7a5ac02258a05f3a14c24bc1b819fe874d32b34a4441335fa051cf05b7eda2e462612cb7ac3f05b350ccc030254786c4fa1436f6b675fbdb4eac25b5944f5aa0c9c54f8d809f41938f99e88ccf5cedbfd6cc7859b8f66e6d7fc73dc7a9e26ab81890db4f0600509fd2977f4c5d71cd6c951258715a4b48b7d0a2dc914dad45c145c0e819a99e1610247849e338fdadd11e1e7a98303d23154513884f1f6a1f535b4de79e3fdbce2fd7d667198c33f35a71537a298f00eb2745feac9e93582eb23e89d4d5ff43a925414c1775d00b50f26b543c87837905dcf4b5068c7328b51c4398e60bdb42d9a6f73eedb6eb6c855645295dd0462b9e7d130e4d5c79ee7b017512ca1eae365a8d884b3f49f03b5a0575850c61c87dc6bfadb73b5178d32846a086e8a23bca3d329767d97ef3f394faffc852a0b9912328638514f7cd0a3d3a243ee987f255525950f9681cc6dd53075b7c46a5db9c481aed4d28f90ed9a5151ddcd28fd167da66756502ed1705fd62ed15f9f4d157cd0a9e74192f6e915a6ef876a0c3365773f862954bbc0d6a07cfd840f51929a93ac104a6d5a420c7392a9551874cab01de18be9119210921b0d229f3e4644b399deb7980525bc87c2784a46feee166e2882f3c7c0781e6d1f7f1aec5e942e12fe8e8369a778a310597d0c4151b5981a72c4cd90ed96c0f1ada8222ba368abdd97bd8500f939382a4a173fbab2a2a6574d4fdcfd26e15d3ef9f6abef1ec70ea826cb484a03cf68ac07a56500d69ee04b6584a3a46f4362f6bc97019233db5c9b032ec289d8dd8d5da2c27b6ee7194d1197af1b36e4647ed952bb78eea60b9aa893ac50c1c96adcef067bb0926525daad5badbe925175e5314b2a86b0b4d419acd12058ac7145bf0f05a5e7bff19371901532592497dd1d976c8a929dd6eb3598484f3f93778b60bb8c1e5474d4a5a9719d28d6a33ef5bc51d8acea1d65d4b627f67533b22b42d6ddf28aa266277e2c5ef0a7e7d02d6f0da4a21bcfefdb20c8e4c1aefbd2ee03db79291b9b0f378746c04fdf0979d823b2e0cf96fbbeb4cba274f061afe85994f87f1a3060ce8c1c8619c6004dfb3b24f17aa2bd950b2e8ac6466a6e641d299d754ebbc291b15d2d725c3634e2db37bc37baddaef7ec7b0508bc387b542b919448fd977effafecf797ebaaf48d6db5519d282f3e0b89aedd8ca4d7e7297ba38de23dda4925913478994671732b725779ec2d67570d5cd16bb0d0f268b298ab87d997879845da80bc63d6afbf840bb536d7e949360852b936bbedf1d9b2a1d25128c54435e9b7eeebf68df9dec37eb59669e77b721aeab43604bed8f3bd26906ada34a02d45794a996feab759f69f47cf172e7f48cad7cfd26a923cdd2a8de891294be51e8c3e1d2ecbf5ffe96f25e3626065fd13700946b91619bfb3e764a0692ead65aa7e6e33370984d3ef08dfda71f9fc24ef03e8a662fd2edb7d385228ddc9b559541ee6bc9f790da31056acd5bae15db6ef3b90756ac79efe279dc87cc33c8a5982ef9a7c4a973c68925ffdc940e45d2b375d760b124481dfc88df47bcc9bb5cd04af0eaaaadc7874981ddfffdd1913fdc6275622bc61de566fdc7e6bf1bc7f494f0cbcc6a04e52006e4129826f2096b1bd3363596446c25e401a18662c37d7fa1c66fede3a2991324e5583a422fe611bf98be33cb6fa4c2b617c11bc28ecc6de0e6e0e8cee182e8a05bfb07fc20e8befd7b9febef,0x36e69320594d925cd8c34702141fb44021f4a9e20a53bc8e6d1fbf0a986db1bc921a54439cdf9bd75ab41c4cb24c1253ec30635a456e1927dac20b19ad7190735a744a6a6805afc2f181a3c8e1eaf8f01401bb9eee3fe618022f171d6cc4ef535ef75492045e7d42a7d43c4635af4d236dda8100a6d8e98b450681d23539fee24fb247ca2ecf6f548fd6c0dc4f694f1fd7f1f40d656956b5f657ffab3d7124d7569ed866cb27b7a3abb7adaebfd2271619902f5a97902353db621aa949b1753e40fb9d061905879c09f23828bbaf0113514eb46f4eb6c34db151441ae55b21d8ecc5bd6deea4d8304219f61749b6c3310ca78347b5ed5e722f6caad77c006ef46ca224f4acb21452b8569acfccb19adc37802bfaf663f90b6a832d955ae966c613ea2a1c3049723afa16bc13ae42f654b0454fb12da1a63407df706750e9528b5d5d158fbc269fbf4739f9da94d5e3f3e62243053c244c656a903db57bfb862dba275e6569cd50d18db4440a9c968a65c03ccc9b65c773f236a9b47b33254a3032a3b15d57a8c1fa1d69f58a2c6ccbda85f55bb964326a2ccc73a0f4b42999dcf3f15bbdd7c7445be8a510d0d01a0226bee2cde03cea0cb898dde46275b92ed999d30ec8dbdfd7a5ad49c1ed7cf2d25326cd456c4658ea6c92fe475456770e957922d825a85523bca461408c9f250d2d07297dae1d2574fc66c2cfb5c8f00a95bb9b2fcfcb2d97f316595c7da659479d18771b97a44c1a66b3ae8deaed3b45569a2635ce9e9fa8faa43795fd78cf276172da4ec9baf195438e83537e6c75903db16b68cfa09a21457988bb65fb61562cd83e33ef5fd6054353d1e2dc896dc4a4458de406aecad68140654e39f8b9bc359171c1e6778633516fc34caac1f5c1dc84c6f5dd9376aca6e1850fb68cf81a5b9d8c45b3ee6ebdb1d3817cc67ecd143d8a63d960d380053db5987c98b337dc73e52448fa61b5809ca4493d1d754ebd9bb5bcecd1ab36a5cbff444ad41619dad8becdc195391458e52fa39ed5164e6fa8f935286a4188a46a78c217978d9625369ad6f993fdd52ef8ed245d3f6ddb6e23d20abcc60026aa3ff37000c45bc000888038cb76848767ea91a10f75ac894ac4af6de692bd148817dd81e69748a303f06078df6508661c403639d87829d89144334008ffd9a87bba699f31237e10584033bf3b31dabbbf50d732b3f0243804cd95a5a7ee485d645eaf48206c7c09c28d0d192058906ebf57c61acbcfbf5e8bbbaec21f6ed2000f5800fb41cf0ce95453f3468d47c2bfb874fc22c9251a37782edf86a215a2e6d1212a3cfcfffa313eb640cebbc2a33273307899657f6dc4ab776294a3cdfdf8e0a70dd1d9cd0d1258771c259e320f45f186a80ce1b1874551f721f34e1ea0c1e33d3890330c2cda23cb3434210e6ed142227286c146008fdf9289e191450c7bff0ff46f8563e37f44a4fbf83ce3fdc617b5955559b15b0bc1dea83190ba45b71787782ef3c925f5d2fbfc2eff5fe2fc57,0xfedb4c4d861964cec8809305a3dcdbdeb64f7e3a7f92459f651f08f4d61a52926d69dd9206a69cc2d15606aa68dd416600ce1db420b193b69ecdce92841664a272902d8ae0c6553c73dcd4c2c5eef12b6df347f879ca4d45ecd3c4f46cca44e9516bb524de9892737a6bda8fb5554d261dc76924d6a6d3080a0934dbb6295134accf8214f4c889fcc4e324a4ed89b449732ec99ec1ed3479526890f9cdb4ad9e54a7a48493368a61e49c308de7a3d25bdbd24e949fc64f0e75a77ee44789fd831e35a4ee66ac65938328dce0475a946cc59cc84ece9c2911ec8d0bf6b2b9e96a39129f03ba8acab4c7382b33a2ec763c9d82b9b24e6f1c885415867657a92b54919be4cb1512f93652711f20fba793c2e1f5bf1c3e32dfcc66deb4498a0526e6486a9dc781085311d3fd058432acf04c8553ff88ad99d0f56bf6863a848164f378a4630854e4ca733618c5b4cdcb9dc791a2233b63b5d647c84cad249e8a0326dfcb3ce421e1422439a1f5a9b76c698b566d38d18c9c405dc6d5ab0b6d8340b38ecb3352aea98c9860405adedaccde764dddb3f36409ce92124030f50a030e85f9941a2464eba15716389e713ac31268201671d8976e8eb92d3663ded711dddd902f71fb4d1388c7ed7136539a682decff2d3e6785d80d7d4d72eead28af3e459f328ada472df9648c8fcc3b53d4a8f05771b0e99ce9b325d13b086ba361a154df91153ed554dd4fba1472cb2dff74574036c5c56397a967bf8f28f713003765f25a58771c6f8ad69910472211d70a2f7a7a2e891334a7ea533bbbdcc1294d3d5f04e629864ad4c17d61a568a064a8bfb112256f2a3b0dcaa162a42c218d15bc8e2d714517001fca2fa02d35032752ceb0be1b916712c73170fddc0de3b6fce8e0860c9f06dccce4d9555cfd8c3726e6c3b5bdb7910c617d7deb6430f32d2eddec6f9018311bf0618da0a2e5edb678f5e451afa37ed5c6987eeccfbef3bdc36d1b80a54ad88143b2918071cd4d8149b1eeebbe53d75d52e65a0440c4ede3a8a9eec8a920f685c52f792879606f26ac70088b686eca677534b0b78cd07d98a06bbd9241b20d08366b602954c8ec29c6d4e550fde8e26a8a35b8dbebb84dbb7099065a7a8ee4de2c53c0076d971a4f16d20498b10f2036ca2db90d01ac21ad2d09b0dec7a27c861ba4f3b2f34f79db29c2631deeb7bd6ddf3f505ad7716987cb6182f711e06f7345311115edcdd2b1cbbbd5a913ebed60279c09effbc254a0cdd7bf1f0bfb18e265857b06266f14267189dac52c57051cee861a857000e568de45e4c2e10503692fb67ca70c19c377a0bde831d8a6cd11d3ae88e936747f61750f212d7903c0cbc009ca9c096399147fd90460560ce7cf91ed87499cc78b096f132c0ba2c606114497c0807f1e44179e4d00fbcb8e2be46a5aae46bf7728d3f0557dabd8d008f31bd9ad56647402b1563b9c20073b46cd0869895c734e16d5189fb3aea63f9a71b573118725b1c147f3af8d9220ce883319721d98c2927a4961c371e343a2bbddc534dfb1c1eebfc2f0d938a396893d20ce70677a6575f19ba5b71877c5e5879b0b277ef14b90b867bb7b8a8857,0x19939fb4d96abc4f6bde068cef521ad90771707ace50cd13e2ac801db8cc38f1fa71febfae27fc5592259f46f95eb7575ee8cab6814a8ba09ca7f7a520072ab1558e1f1e0887f7502365f2db8aadbbf118380883c395b130ac6a86e5c3e55fca17e5c5bf7e211ca8cee95de9f2da41d2f2e4fb4d79b98eee1fac97cbbd4bb6161399b9fd473574a816bf4e710711f4efab1a2118e3be1d4e915dec1a3fba47aebbdf0c2f2e82bfd779e15d5b3cf204863c26382043a0c372b3be85c40838515f95d1ae588089eeb5772b6f8413294330195bf631867df5ef60c3a8222e764861920f4bcb5ef8a25517bcc2d389758075cb1946b18957cd5ee10408812115fe0eeb8815ebdc585aba5af7cd11c9a51b0bb3af777b0f6fe1ebe681ea50be4fab29e7a93d33c202fbd19c457dd877af3cf5df05b0ce177c22bc408afaf70c8b146c5828d105fff142e71c8b57],
[0x6e3096ad92f755e3edb0c666576b33b2ca9c185eb0db1225841c9d44a2edc2d7fdf501b82ca74797503317310eb18f30a9bae05a2acf688f8a73d32af90abb8d134c34b43fda1abbe2d81bfb5e41fc9a52856aba629fa9b4b5454fda749734514fa511b1a519fff9b332acbb622683edbbb78bbd24a98ba3e5dbb9d9229b9222a6f95009485768de8b330afade95529bc303b08936cf183cb9eddbd76e917419fedf8e6fe5d6ce980067631a2b6d58b9a949abbc73c2ba6700aa541176adbcbb169020db7dd0278ea6617c0e7d1b095a5ac0aec093b83cc1048a0e37a92a1bd68a84228d588d82c1ef5e0b70084f092e1041584170b50a99d4584cb317bb73e4415be9b62bbd765a61fb76c57de7df4afb6aabd662ebe6c229071dfd0881c88513ebcbc8ab37672b65af61b5bfd618e83ab6907489eb66dd5926e9b63c89f7e490af751b055fd0bd9c8249ac9560baeec583d69a2c98fac1369afefd3b42b1007e02d2ac310e25f7624bd5fbb5a2ec87354d45a5a4bb7d8d7b895eebe5b84f16674f853b9f2e0fdf3d5d2ccdf21869c64b73ca3252bf9e31a1fadd98b9f2c59867022e65f8631b61db90dc2ede1a1ec30cb288acbaa226d33ffb4fc88f217da04e0f6b0f9bbf57dfbf64ca4e98f4820291de554645658740f665da3ac29986929008cc9da09a520942c37d6dcfaf7733ea9fa0be74dbc68344ba578bc7d8c4cddff57cfcff6507bde55c17e15ae78cfb50f6a7fa7314f21626b3d7e8abaf943f8fcef8c9018ee4ccb0e230add5f84ac4bf411c9e12c8179cf8cbae6c2570eaaa75bed9d30c480999b00e030d87c042f00d07395a61c20be843cb2cb64e922bfde1e3336686ad903b36ce3fd9e79efae924964e2febdd2de1c5bf5e39a6982ff6b90bdd75df7d5df0ffd7e173b0182ffc7f0e76a1b57,0xad6dfc93c095a1a69df23411e9f22cd393f254d32e7a0bd4b7bfa2591f37f5038a53d1499ae38107d489b6db0c32913f453b5653eccff9a90fab63eaf6069357cb04309628e07d69fd58d2a76d5f6a770af7480b2b54d2ee51d4000e168c37a3f577edda84a788675a19360c93f1ff6a5790b051527627b3d26cd95449f27ec79a6fb2aa3cb6af615e63ec7f89cc737a2361268d1d312d9cc56b24aa29a62d0e09a2e6f17d1ae8029ae463680241f2bc3c4bc8790ee429526703f4d205480185b668831f5b1589c8cadcc142897ed5c1e3f2bc0dce932d68328b7a16e299dbb433e1b9b3d94cdb8110e80824e4de8559f15f3efb5610a28e9fc730e928c668f6251a94653679c637b8f6d5a2a9f19b833ad5156b5d7af4d0eb32bda304292a61f2502c23042f46c2b45cc66b60d940250b60a6b477e4544d4dbb16f6f7b6d19b762882d6d59159a7e16cf2f558b57ff150eac080cac50d9f09b3c5d8c59065123d6b8dae28fea1284ad6d62938a5ef67bb4bf1fe27aaa67e7c5a3b12c2dbce6b4246e570f16f2da06d9e89944561d4647f31f7e47026b0e36ea10ad43f3337f3f69715011b94c650480e7d35c54aed3339c6db7f5908e9cd5f0eca6c3967437fb38d8a9b0fc19bd40f765056a02a7eb41ba78d494eb58553b1d8b7f9cef014f4770475d3e8bb6a2cc01a3e9645fcfa8d95b2a7d55cc75fa01c7d31ef49a4a9e7ac1d670bb337fab5e5be6d68d6bccf398fd8cb5ebc3681e08b91e50ccd341f19f1a9a9427a4630946728f2ccf5eeda3cfada15cf2da62f037b42f98e95b28dc456407967cd8b70b75ad0bb9970f6a0a51a3d228d93e946abf8a12d63b467748396c7a46f7c8b91514eb9d33110e741b71142376bb9b7e6ec745126372b336af84ebf91444b5e56a14e6501589f02b5916ddaa826ebb20afa478b590b9c16d58c512e7cdfa537f24267eca1e107801b38b3985930b20af63b68134862290d990afd467b0af257c857683247f3b75064c6d518dffcd03c75464d9b710cedd92885d8d70fe683fcebd1087d7c0fdf5f740a2f5f0e5854c712595fcfdd58184e60a5b88674515e1883fdfc166beaccf8c86c9d5e05bd69b9918e59accab351959e312cdc39c3b5cc349d97c6f15c78e1f205d667d98b07c40b6285c300be05c49b4663610d1ca9a3bf3ac7aff8b2af9551b137f7fab1952c9afc2f6d6c17f957f57,0x7df718a7fbc3253bf9d7b12d8ce673d3a05fadb6478969835e5bff16160606ec41eaad899bba590404b392e83f02844cd9aad9cefe4bbae80ce1fd034ba0ecc7aab305d72b76da604e65bf2c9df06de0471c7633f74f4edd0e8ad2993cf3c3b8f8f9176bc8828cac573c3f3ed594f782b0a3607b0f506fb363d2ea2b8eeffa40e5772b87338f58882f742e7ab1b5913d9eeba1f653067426abbb75d104957ffc1c239ce561966e15612ac8568eb36b1c88ec3d80f619ef875ecf6cfc70cb1e1818cb0c80011204c41e01881e30e88304027e66634d34c34b34a343f3455c0676b5a45aa86966ef05362b8474349c5c9b1619e6514c70659227cbf07138a4457227555572555ffee15ff728b763734d37d4619fff382ff79e792,0xa50ef8aa0f3724bfd6ad9a3cc15a2109259bcc6de864961b0ce0e9f337135a774a5e486688198033eccc16a09f8fcefeb5259b304cb3c0c85a48c49207b5f3a7e18c655f4747645df03cc76d33dcb7ef5a5b742d6942ad6ea721719b9536e303c4134b186f6d4daa9ecd3ee478276af04611b63dbb01e876f1f4063d0969d7e7dcfd19454f26ab78db97a7ab5ebd1458fe3060ab740eac6f456d222bff196c9a3165eabaa4b58c012533b4a81d1a78e611e802fcd133d831a517032f9a824ad27747e64fd229ccb858db02315ce55064d98ec806bdf3eb0fc7241388eadb8e37aad0b027e8318087d9faabe69d3f5ae0abd98396b36cfdd07d5e9fcae3e66fb92f08a00974a3f3e94bb49a41a16cfeb34d9e30ce7cf26f357bef5e996c4a449b76ca424cd147d525d142ea66a5411dde5b41025f8dc304e9a5409a4677df24cd2af5df2395eee3a2e27725b5bbfc83b9b0d549d18a93c7a199edd41d63545b2f0b5f235301b99696c8e46e81b429035e7af3c508dbf1f2a100eda9bdba23e29ea5f9939ad93ee65e9f672e6eef5b5b2eeb1bb73e6c8307b6d75d8b1bd908f7946372a5d0744f1b905b3fff5a94315b897b05f3410162954f35a0bc9d35cd00aaa94dd9fc5351643fda6eecd3f7be617cc4268beda9c904d87692d96cc79e9b13a6e9896530ebaaafb98fd442218f1a4925e0502feab70686fddb9f3d9779dbeb963e6ed980efd3bf5f4ef8ec98eb2adb6509729a24d548d01960ea0c90b98d1f5af99a433d1bde9344d6b51225609087c7cfec9b0aa078790a95868670d8ec30ae9256e3d8f4be43aae047262ddebf5ae1d6ded3efae99fe976eade0aa68182eeb92fee5d22a5285a570ea73304af39784712be387c7316570ebbee21474d000f229ba8c37051a13f93cbd33a2fa379f2ef849ea3b763fc9926141ce21d403d118d00db5276a484166f5ebd38ea239f21efc869a48b52efff4bf4b6b1d17d374a95ebd2cd34af433a41e6a51619e4ff186f3618e9d0a4f02250da29e7db32d0d8b49e17a5bcf39edfd766dbb17ce64fb7d5acc66645b6ef3c3ba6f6dd25b72dc27dae7b7595fc4d9a852c9c6c2ef313329bddec123d4394227e073e02a48fb4224d78299e1a50039122376d16427eef681f82f94379f5fffddb58fd5ffcd7bfdfb8acdbe7dfd85eecf9d6ab96eaf6bf46eb80c1d9ca07c4a0f95882f6371b36dfe608ede79e09d66933d95b59ca15e54b7acdb53ab964dbaeec78b9fd27b27859ca7eadaf3b298585944da31d6ce3d6ba0af9c067929d8f4c149764279e208327462eab47d1e0f88930e045ee628adceebdfb93ad78739461f8c8297bd8a4e9a76e5335ecfc109fe4019c6e7ac98e8d59b0ff3da52b5356947ea1020ebe8c461d79842aa8deca4ffae3323abdfbd280af79cbadc2cdb845d5cdcb3386711aa5bd248406695887c1c8502efab52de237be9f22043da871020a452618b7279ef9f4e3915af6ee509ea1d2dbd867578a8e25823e17559012fe85b5d57f29d63609deafff37f1167d7739af4a177f3d766520fe5c44deec25be01af9afd14ce7e745cd39bd4b366304fcb7827b73dd73abebdedd70ceebcd53619ebca9ce917f6c58f0673b27b22c8dd7e5964efab136e3f051d1caff952c3cf590fc1fe11559cbacf355598b2e3a768d848d9d98c21192b94e5a8fb78c0f9b7fe312b27be093ffbfff19894f98cc78674e68d7ab92a33274d34c3325e5f13ae1779578d4e2b32aabcbd13eaf45c68aab07b0756eacf51854854ff97fe5ff463b5ad34d0802f31c75cf0d185ff842f38fe5507,0x5057a21b537ebb61490d3625364d45ddb6fd75f9641d16df5660a62fc65bf8c6b312692497e098b6052a3e6471fba95d952db6b6fc75001c39bf3d7e086e86d774ba2c96c1f8d0167c0b4edb5efb2d359b013b5edcf16d9b5353bf3b69d36a25ed1f883b6dd48d937cf36f1a216720e9e8181ba6f6ebb6f71f6deda6b0b44d86032b76dc4fdcdc64ee175015223b9b9d90e8c32345ef10dbc9fd681552ed39a900122122fb87d362d6333e230ef17ae7b1035a8bb2d9b359b6620eafdce6eab7285bdc3543a53058feb61136dd837ada98624b73dd1b28cc7bf7d00a4974fafbb2601dbffb6620b4ceceb5a71a57dbb1aba61592d950e5d86719b026f7113d7491eda221d940ba9f60b7999c62f9abf5b4e1b83e66e2b5a5b304888fde9c3db7f7bc617da8adc817a34080f1b8decea0652d2218cc91f66922e83ecfba0fbe25b1241f71dc24a2d886125682d556b5ca4695cef2147af7a43976bdcfdfe539fc819f535377eee5d722629bdb9ea1eb41be305890b76ab7ad9a9c654e3b7a18f5e9d07c9102450f0f924ffdd6d4f5e734dc7a706dd5dd0a02732f5fc94496de1b352c678fed3558ab1e19d973e74fbde686778a670116f7031b318abf303b450bf53edb471e6d9b511552637bf7da69fafc7b77effcbd8f2f5d9f546c9cebfb2aa6e40a62a59eb604deb916b7018dc3d7bd9895adbb677bb6e42dbba6afc570c2607bcc53e2cdf5ff9bd7691dd31f76b7589dfb0c5b6aca7374cbd68ee62c4ac1d19dd29a3f56c4109d7cd5e11c2f1785b3cd486543d7c77bc80db8862fc53ad6d0ff50e55b205131aa67bad20a54eee1515fba6b0553a485855a27478c2f75040cfd18018f69b58965d06667531f1a790aeb0f8553495ea6740c0504fe0536db4d1902c181b0d4df299d2a04ee5def29bae6a67067f9bf6bbf1722673a6fd3144cf565e67c35f52752c135c1c1b01f9ce98718fbef3a5f2277d894689fef9056f85efb59be18d0f730a7aab98568515f8e2338bed261aeb899bf3af4747d133eb278f2db627577e895c1e0ff3b28c30cb1c67106f75317be20be27d61565b12bede217e2256602c0cb6e8ddfaa1c666adb34eec9dcba170df577e519b35242f97962a49bccc134d8c9dfa67b85249f929d96fb9b97e213ee0c3b839a059db9a09a8b520386913a9b66dfdf2a3e3a8bf5de6d6fe7f6e4661aec0c4c57233ddb2d775c17b5a1f5e2b6bee0993e193b3332fb1ceed86bdac2f6e0f866962bad65d788baf0ce04a8f5f75ebee8099dfaea8c41c86b6e826e51549f463e5baefdd772e1eefc1ca2fe5178afcaef757dc2bd78bebebb5d7cf6e29ec1891f5193414376c53c92af0937fa8df6614c0fa5d6dc4a3de8a4dfaa1c7a283fac0fe75a5777e83a9f483bffb4ee5fd2eee3233bb4ca4ef3e8156a0b86a8a4000745f41941f842a0d075789b6e62f02a9eb7d228b6c41cef7022bb9edb3c3434a952beba71d68dbf1490564c6358b3fbd90ed2684ea11aebfea3e1a897eb62b5ab8531546f1c9bb58ea1669e746c9a592dba690c2b57a59826f7e37af5ef596df7fffb59be5ac071b3197b75defe69a67bf7b515fc49c54615fe2ac9f7597dfdf85ee175168d8580cf3b54e7a58479d1f15b57699f1abb1ac4c22a72fdc3358c20d5ac6dee1ecfbf885fcb357ab7e564dfc2f362fbf5f8ee324eeae4b38da72f1aaabd7e06787734f34689ca26aeeb843dcf85584cca0421cf70efeabf5c654950ea84b2542b74fbb5455232762f56d9bc3786039fcbb3c3a471cf4df5599c7888cbc794df19ee35fbbcf8dad3f7b72be2457b44e2a26bdbc89ded8542ec5a46ae93b7e6d2cbf36f5ebd12b01598b7a73d092bf38317bdfe1d3d103b52ede466b57fe30bc5a8c76aa31cdb39efe84b62939f4afe8b8d985fc089bf8c73bb3e8e79b3fa51d1ce31c89ca57f5634c5930ce154890c5e20c208e7fb8c3aa2df959e363bf2c78838470565c9c0bab60b8bc65138675c615ce3946173857f197c97d31e7957e35d20760ac7f80be0e2fbf0bc2f37d17e1f2e30beeb8bf8cf7d7beacd542c82bc2a92a1dee33c2a902ef0bde15f8c7719579feec693c77d3b0e2fa8085f7e47541d768d8aa44507ffc5839c7511d7,0x5f3c49227d286128feb5ae1b24f4113c07a5a9d8c4987828c3cadf4414ac6cf474aaef4f7cd031fd10c3fc89b27f5872db41da521279bae0afba09cc327d266f603523bd963ded916d149ea4951e7a326a2dd669ce8760a6fb593603d72122be6a97743ab08531b1341b00f766cd8d6941e07ab9e6b11cf25fb4ef707b8ebe84d276d32df9977b8cf7303ca764d4da4901f3bba883e012ffb9b7ca186c6826edffdafdd46c39d296bfe4c8c539dd871edd94774196959cec119565db0699e2e6b5556ebabbc390b540d581f9f076dde8bdc5d2de1d13bae89e1c13197d9e3f9a2089122c2f33d3b071bdbd13e3d284786a0269357e6eb8a8cafbc79b4647de1cda5fa67378c4a5fbf5e6bae8d5bdbe5b58964df497ebea35d927e375eccfb7d1166fccd37979b0733bc16d19f131a4ab982fa2a2a4faff4a0e8970ef4029cb21298bdd517be1596caf3dff56575b2f7a3ce0cdbae7b00ef488da6e1d0e65d27d9cb739d37774deba727dabaf8e68522eebaada23e3c1a277bd555d67f467916e1206b43fd7c4833697b096952edcddebcbfbf1dd1457ba1196f43e6d1546457dfffe33c92c3a5ad88b58d667e94e0bc1c2fe2dcdbfda1fc65eedd7b5ac74caaaaffff7e1b36ec471fc6c90e8c5f8ba387e0fff9df9d7,0x445cd44a59beaedb6bf1e7edd34efff67582bb9d6c5c7dac27f2fd9563a2ccf1bed58df36899ab04f892b6ab7d2d5a6deceb9de946e396619d6565bc95bfa47cfda3e7d7af4e3f11a3dfede0bbcaa7f7e4df114021bdd251ed03615154ec45636f6b045efa3c4b06163b830e128f0f74174838205b68f69ff392d3f829dd9cf6ef3a0cb209e9ccd3e6c261ddf4d3edc82837ef39e8505d78081be41767ddd77aeba4f5ec104b763e62dd2deb87d6eeae2ea299b317ad6e113294cb0cdbbb61ec2e6f54da27a2726541a4225ddae75c93c2e26e64bbce0be5f2c823ed5ee205f06b782d8af75ff75ed041d5206fb209c65d77bee69457c9ea558df05f7bd0bd868f57f68921a54ba339f3e085c2fdd71695c5d9eaea58104d5ded7917baa5c2f9834d418e8167365f2cef97fd66fa8335286dfffd279e7aeb9ec089eeadbf4b32aaab96fcb238238efe8b758f55902942ff0fc2f06a9757,0x2d1a2d5c1b3b59173a71ce97482604bbe669919eec9780d3aebae9962e9c3d79e4334f362cf4d08de6cabce2b41445883b857fc3cda35dbae54ed0e89eeba33ef0bef879b29630eebfdca9a113fe59c37c1d5555df8df87b5be4da69aebb75d799e79e48c58749c68f1b261f8688eff8743ff77e0ff,0x3fc09c052f4cb73e5da85acb9df11b51afd8397c34256ee342c4fd297aa71d45704e04a8225c400632eeb941461ba97d53b190afb1eb7f31eb4630797138c380578064ea21832476e0e881cbe955cbf11511c47b7c368841c2c090e652f9039864088e6861526f0ce46aa9ed331baafb57ec30d8e51831210a495d911d7012487984951b68c399257e9e01dbfae8a02360751abcf7cdb085317d9d2e8e96d4947bd2db952eab3b8649b2331d6fdda9bbf766f4bfdf2e05c188340dc438e48eae0b70a646a52af0e5580107780e0e944b1868bd3368e195b2a3f15f15886c4f953afb3c4a0c1cbc4317f6d5c6ec540877a888506c88e033cfafebdaa9fde6d4c69fe5db8bd7bbca9d0781e77947e07641ad576af3800505cfb0ddf73c9224de729f1517f9f71b8d31e25607f5ed7bd7221b680cc0df67d412ab07e0d8b3ed7fa095c437c71d7f28390702a8036960eeda69540c734ad0b5a5b88ae3a5a6531629d2388f9298a36b78c29b41388d47db7f692740481c8a3ce0f37874510113dd7621ebe6b9b4cf80344094ba7c01cbe8671ca6b249c566ef4144e18397c13c1b1319a360f5b1a4f181ce2c4fab94d405b5ff517f5be12a8bf92b71774faf6b43bbede8de2f0ee827be17eec3311b7a3a85e627bd6615489b6d37bcdfd7b698a277bcb7db8306223f220e4101c463753b44361214a3929ac1b6875218e38d36868e669ed80c9c40d3d6ccaad8abb903a7cc31f3e52d2481b0e0ae073295320222a7b72e7acc2dc8eee61678c32bb94a55eea1c4ce68d014d8bfd5050f4943783683487fa48f123f141e8f76e8cf4b6dc058a0e42e37adced2dceebde723505ed673c7da8c5b024394677da1b87f95f1e070e7181c3917c0565fd32187c4674a37c7c41cad67467724712e9f6362a6b578bfa317bd17f0ee66490db8cda62c6de09f980b8b8f145da8fe51f0e2a50e73371f7cd5888bb446a8f0d80e34ec06966241c067d40ae0d04943d9b8067855365f312a60243d192b6206b8505df2495f5eee24436a94db597031fd524b532a06deb4ca07a2b27e8c7f6e726264ba97a12f7b3a11e9c0541b7bf4722a331b6d3f83d5847a7627ce0d85eb392a544a1cc120e4ea82a1ca7c4b0fd4d34490363c4af6bf157f2cdee64c4ea2680da1db21bad0cd6e344d7e4bc8669e66c1f197dd4ea9c554e784137ec0655f0fb518876fe46db58e162f7c38cfb00cbea9b87032744fcc2dc63d230c9e1e0387d5374398c2581a2e80b5321b45a3a90240ddcea9f813d137806d61c94be1d6e3e9cca7b5026b02d9e8e203b7ca6f91bf92686cf023542231d50d112e0e4e583e3272e48575cee67c3eae9ea7f1c350dbd753131d4c62bd522e831410042611d8e490de88027430913f502b69fa991c6945451c4a8a98992e355e4c263ec751d69180a17d2a6ccc5fe5423e9d7b8a8d40c29cbf9e14431234a6fadb146a45426cc8bd47889f0843697a94fd509147d48c6a5523da1f3fe2d5ae3a4d7a54b5f39b9c3f290dd469ebdae3370781958fc5917efb2d6ef2ee2fbb3dfc50a3293fa285236d92139b96a9abd0949a0768ca8fddde85fbbbeabf5fafdc1b801046d84157858443834912a760d4f39ad1ce68aedb4fb1fc56a27f7b6bce2623171892a5d1f19255131e0e441bec9d219e333d7b0011fa4867b6f3235ad4206a103b872c128ca0da30e8d03ae1b78a032a462a30444786eeb58496bf211c88c105050e41fbdd90edcefc38eb0e0944819c9e0f131289c80be4e9f273172815dfd47bc32f4f1ec9798bf4587005e46f8da4a120bc9324017a8932405736d5879e04fdb69e8c2bafc02aa8d1089a1037efc8ea467e308775310cae7e9e5a492a4b11ba4c382f086eba13243296646449699cd1349aa0ee9a079e10fc8e64921dc00b649bf9796008738791f28ae75cf53f5ced57817f43112bb0d953f284141ee72a0585a73a3c794014ed4d3ad48b26f3790e53ec125259f9f4dcb8f279bbdf563446d890915ca8d8938d5a98b66d218187018fd63e9167f58ea2919f1952cfb4c4f1b4887ee152463e8ad5d174b7d6041f1b4d157b629249d7611faa9240122802c87a93b6563351fd6b87a9af02979a616c2d25fa5f8b4e7a446c946d24c2d8c6855aa6a42f5a9f1347b9eada85405a6534d4786fe2eac6976900b11e0600d7645a6f1cef48af7fffedd1f8be08c322a3ec707830f15af0103bb8cdbead36e9134c5c02a08c2b89a03dc8a4685b9dfb2f9e5103c621a362a4458bc8fecf0f026c676d76b9adeb0553eb727e13582a2a3f29bb4d414c520eff9e1ae8606ba1e32db3c6b5b75a47e3892a40095904ed5ab8178a7b7d70b50373d7f9efe5f80c5c94c898f3dfa75fffb32f6fe7f3fd2b4dca47f548d79f29af00064bfcb53a29f5e2b56a42a181ffada1302db706239967554d63d5d075a746b6cf65d35204fff5fb3b69f28e85fede465dedb406a62d9dfdb1a4e8c9f3bfb62989de7291d23aa3d911ed09f1ee3a533d11b4651ef6e34ccdd790352067fa722403b4ba503af16f2f13545969db4579dbb4b6ca46f673abb705c74323b7c42b26bd598cdd1eb3bcd2a322795ac92a9be2fe72a6089bb3f5f65a025283f5ac836c41c24b46cf8864a1f1980fed5f22973fda5b25af4a170b42edb04f47bfa7b929ad1a86d45eae69e837a9dd9c35bd51e74eef7ad3d28218bd00d10c2a53a4a9c5ac5e79a1de9ae571fb6a685bc20a00e36d841c6db61f758825417e584d6a2f1668b9b84da961792bc56f88e62f814a66f17d183c8bc5ec9d8bf9e07ca9b6ae6eaae841afdbb49fd0b8a083d02754e27b03225c89b1fd03f491d2e009509dce5cf3416e17050641e2cd0bd0ae3d1496cd8bca23013a0f16b056408c4fb13cb7804fbf468bc6b82e7ef5780101281d06e7c5eeac565eea57176f5a117054e3053bbb3cbd362b075516b084d7f3d56921e550396a83522a7c60bb8bb7ca284c563466aec5f3e50476698a9312d2d8bb50b399a59715bbc287f2a1a5fb82bef9e643664ef1311d2c6d6d6cfe9f77978c7a8a3edd5d6d7732b57592ab74edd4d9ada35bef2571415657946caf255ff5d751759128b5b86558a86fec4c3ca0a9c755d2846124eeb882d2f2a61f8d80869ba32be7d04f5317c21f3e7ceef24e94a9c4c137e88ce9abf2eef14e32445da26d83db354a03bb5ff3eac7cb3dab49a6ffdebb80b3464c5bcaad8a7ace91b082ed1b3b9107af9b0e94bfcd7e1ec645e2f6eede7b8cf2ff3e5fe5fe778962fe7faeff1d7d3367d994106a271e083af271f87eafd87bf648d12ec725c4f5ed7884afff7fc46ffeffa6bb6cd9a3a31b656fb76e6dc58699665d0a6ca5f2325e025f3214ad63fa1d2a40356c0e64c73f9efc90f280467cab5e3cdef5dddd2b8021021df5ce6b9c14833afb58a9ce97bd83440078fb4affe875e2d8c3ee560fc27eaf07e17a45763e90939c1cda344793a8c75c2c575c7c80682694b11c4f7f97900604d83229d9db40aac6e000b92806873aed20907d8a6cc5f0fb7b13cf24f3cf94650e542b2775e2b079f4646795ac745af962fa630135b8c6ff1e30afc6e31dec564276b8c5e3f8d8b7e42f0ceea905a3e5cd0e202abe0c8a37f36b313e32f9814b6d10e62c1d2cf9c29ce8f8140217d7e2204068150c5e5bc97ff3fffe746173d5c458eaff98ec17b588da2bb41b3c999b4d217afc66ef38fed0e8cee6d5555467082b82ee8ce59d438ae70aef7e8ced0ff9ae9a679ec3bd883f1c1f2fc1c2ff820fbe0e2ffae54f34d33b4343a4925ae51ab881189e05507e5,0x78df8b555b34b6fe9973580a19746fba6087227087080a36eb514dd079e72218973b770a24673cbee7a4a9a6eb8aed7cf2cdbf7d1d229fb9e11652207b645458963baeadc9ea95daa91bb5b14b526951835e495769b42d5b830ba4ae456c9b13d821ae24041877898395af60fb2ec01d35361565392f1eb66e6edf382eb7c50b7371bd6c610a302667b675fab59e7675b6e3a40f295e0972bef3c93c85cf40ed3b0c79e7287951b729bbff80614b252da2977cb1dd9c11db3357b3663c5469f9b4a93d7cf2dc8a823de5256c3737dae826a898b4806e6266c9474aeeb0eaf2df9b3ec1f7cafbad2af25b2cf0a1b1fb2a773aff5b7a41c78377f556b31fd6c7b4466c4789fe10e3b95f1d71caaaaa5695fcb972ca49486685ace40d69c7db31ca17e9d6701ed10b3fad18eb9d14262b16f03793f3819da271cd649dff778a145e61ea136419440b4f8e24600d626c727d690048f492c3a5f3bff7d661fa254f728b64502315be1485613bab2cc9b8918656f659315577ec27d7fb00970527349a47b467b833601dd8eeedd72a48fa28968615942b05a917041e83c0be01dec35cf00143f2145f3754f751f268d5d4ac27c149a15d1dd85d2134e5288d3bbaec3d84e7511d738ed142572e931640d7b04105708bcb8c2f762118b1394c164f6c1c405deacc9eb1ffd0b4d0addf445a5d9c8ad18eecc7abdc2bdd758c83c1e23d3f4cbcf37353eaf79fa452d89eeff904d34c50d19df05c21746ee888e42fa3209bdec49a63af304cbd44e1710ef34d04c1509cbe411f252daa17545537704e41c6424c24ebb9dba75c2102021715d54b18844e2207b0d1e1f0b1fd554a9d53197227b5ad35d34c93cf3cc70b889c8e6afffaa9eebc175c2c45cc39509b73621d123227c42042305f2cb2e5e52a44fbf7dd70a2bef,0x10675ffc7f0e66fe26c4585ec75acaaaae590a17fe5ff860cff0a00829b29a6fffe2033effbcf2579ebde53bc6dea8c2f965cbfbbffe5c3fd2492e57cf9f62,0x5b3b0046735fe905ad3259a671620a62e9c8defaa25bb4dd2956d71680b19cdb3ff83fc5a48ffbfe37e5bd126293208aded767f0894cbc6cfe9ed7b45b67a06ca88126af475a47b951fcb6c58bf13dac08bace451873e08418e3326688914f9942bcb8976ef5bff54f0196ae3fa2bae722c2c17fd0035e2dec536dc4aad991f1de1c27b71f762fa535edc978a36eaa344ca7235aec3d1638a7d7d2b7d48292af31e63ce3c3f80f2b539793ab7babb27306f8ffebb7789486ba19d2f6cbfadce8ed7822d77db87947fb339c8efef7139fabdd5f152b7f78d8f3745bfd8ffdb3345c176e6c2ef2deaff0d59b3d72d23866d389b1d9e7b8a06f6042b7a4ab6e967d1c1fa0fa6430c7e3fbba449684cab32df141cd35d2d2635041c6f3da197ed33da932637ba6ec7421cde84f4e4092a2a69d7ffe18fe3e73736c84c1ec3575f238a33c3ce22779ebf3d868561b04837be2fc7a6eebccb6e9cc84198fef66982e63375ecf545bd7199857ffc57b05476ff9ed655555edd7f38f8c39cf429ae9a679e7ac63ffd083bdbfffae7c94924ab7bf2,0x1c462f794a6295f4e8e2bca5246a0266583ad5371dfef3cf9eb17d2d79fdf4a89124fa66d622e586b21b4f595b59d5579b2fb8bb044d7d077df7ca3789adbe6c9161dfd11f4a28be513bd29b31bb69d2614a8238a38c4c61130d9c0c52cf9f99dc52d16b0a35b149a8a34a44540debe745c14b3f2b0d54ede5a3baf4c091be6decb6f6aef05c193564c4688a86f1e96228c64553c5ade14588b169629e64bbc89b43332d0b64ddb35e4eb9f87999a6993d09e65bcca7992f1f3e79512d5893013caa9ce2a9ff075563cf2a9de827a4cbb4c3c81ee5a3dc4aad751f3557cae9a1558cfe27b886483abb4dfcbba45bccfe6eb33044fd6439bfd321071302585632ea201498aa841d54f82fac34da97ef4a5d9c98281218d20e150790893de1f2c8391352da2b66ea45737f3787cce7ccd72c9ee532278f16aeaa7f87e2df7ea5bed5d1d2efa96f0f71acb44f71d75cfabc43c846596aaa2dfc6f95489f5d7500782e04b0ccb4aaa4a89d2be91ea27babbd9a699efbdffdee8bcb2cb7dad6552c0634924bea37e942ffbaeb8e0a0082,0x7ffba2bfc98c3e5233215d8df288b6fb595555defa71fdf6af75d73ec3ec3cd94d33cf3e7b7fffbce38e0a0cb2c492496f7af5ea5,0x7fffc167b6b2aaaafb7ef3bbcefb3d77eaf36534cf3dbdefebfd5f643affbbf97ceffcabf87fff7ffeba54bcb77c5a5c5964212492e55185f7efe5f85fff2eaff,0x37efe34288bdbb66d778bf2c4fd2a52e6168a0f340a872e08f529b9c2f3573ba65a6015909e8c4fae337ba43d491878db9ab7d012febd2a5a0d7749c1ce51ece227c1e516b7f1db3531d543993f48006bca5ff220a9f5e499b9cf241d470993d451c197c04a68b0d971ede3f7a91facde1717ad144eb578672ee57b4c4dbc9a7689e6579851919d19ef91d9462b32aad1c5fdb3c2655ad3fe6fb57eebc49c994ecf0e547cf83b6da06f87f1e2b4700c18d69d17984f197e3fcf7e3353ab0938c15d8a7f92b061cce2b82bf080ae97e11ab465b0ff57ebe9858e240d6a10e54887f5a6a54897b32633b6a9085d7ed1ebd34586036988512c00a36e835fd6da576789191a3be3680f501e9a5bf7f8758cb24537b72fb614e8f128cea2de8d7bd4fd1467806bc44d9494a96ad944e91d7f2bf43035b63d4a54fc5b8c1ad30298e28300c5ae60b4d49af8be5c01efdfb0c16d7fc9f4e534aaaecfd24ea769f446365e1ec444a97d5022165b9007d27fe77d55f9fb58980400d0cea914878b2b3cc02fc96fd7e88812d76ac3488121f12c42369a841be3368da6f830af14e5ce58aa119cea5a27380c49f3e2205e2c4f9efaa7764d6b1ecc9edb1ae95f5cc9d73614fb76a5f4e725b80fda3f7f6574edb04104529a7ecfcb7d226e86dccc32083664bd19f075136df17f096db12d87d886a654f03989cdba4fe7d7995deb26d34abc8f2ef50f3b2fc0255ee2fee52bf8bb97fd1c549d3ad68bf2b4a524bec1a2fc501f4ea6292c5cdebf9dbb5c99fb2a635dd8b7fcd02dea6fd807b1af7d5f5e0f9fc09b47b70fad4bb5e95dfaa044cef6eea8270cbf233a3686e4d7527254a947350436537688eeccbd8dba29fc9c9a95ed7e2afe574660e00334c43e1699290e84f0e066726526da69e89cedd76972d5d3f6f402c35e93dede3c9b1814e3d93ad8b0d70d9af55d6f4c2d606e567ed6ee7056eb9e75f92a3e1b896ce65f60206b74fe0ba9a2726d80a6f013b4de9d7e9b258ab363ade1d4ad97ca2314d32ff4cec5ce8e8d3feb9ccfd42d94b268c104bf206df115d910d809b452d92675e5f2f06deb7836e2026a06812862fe77fffaafd922f36329d0fe94bd40bf6a791f79f8fdefd91557b229d0bc6fd4a9e07b0722fef062fe082fc522632f179d6744adbd7353e60bc8a3607cc658594626e4ef4ae8bb7eccfa3c80a9814614f83114f98cd33817b2b12125595bce2613aa9966d0411d77ad792f9865f49fa3f762747cd4fe32ec7b9e82ab9b2e62125af4a1055e147a0a6e69d2d9e51226ced9f705f8864efd473ff9f74a3971a213de342cde3bf7e8ef1170f64573566874a72d908248e1a492af846221db7c5fece9d3dd78d3d8139dfcdd0bcff3f9c4625c5c6938042dd1d1f307d454e4b144452b963e6982359d2f484a7dab32f424c2b7dad77507b79f3007cf0e5d7dc81717c5f22f7d8717bc523d18fcdfe4e675e28a7eb0c9319fe1a2d0368b703743b66ec725c4f5ed7884ae7f8ff082772d4da9fd9e1fe73ba2a2ce9108e1d8d473ec3cfd40520ff26484985c2f778770042043bdf829aeefe6d59fbf8378ce2aebc5f7acfcbce97f204fc0072f08ff2fc162bae97a30be7de7d7efcf2b46f2befcd2a2cd38ccfeba74d7b66a945da5f913dc32da313eca9e6174c2c9157cdfcb18bec2fb5afca497cbf22b96c5f10ee0b8809e8f7f228b281e27bf07a7d122d747f3f8759af2a2a7afffda580297842e70efd2f23d9040dc70a0ab7320241fead98755fb2bf5f8b7048bcac66fb8f0f6b2aaaa1b97ffae8ce658679a5f34cccdfcf52efd873b0ef66ba699e7b0ef6277ffd7fb0e89f0f94187df873aefe7bf4d34ce8c17492485e7f8ff3881189cab187e5],
[0x47f86e28c044e5f470e00b30e1f8148328b69236b5b3a1cec48d58aa63bb43d547e70e7ef0cf4d53d4937247a201c3628bf343fa3715c7157ce901f99c7f3a4012a9f6109d17121aebdc1801e6af487a91147fa4348f151511e0616b4f74261d44a004d2714d07e83694c84cab2ca6032a5a6428906a2862a0fc50a2a9b0db1f4b8436d9c2a821e2a432a4a282510e1adfa813aeb998a76b52db7e5a486b05100840737164fc8f9059a806d91c8c49845068863333101789c29acdedfc643f5d7d6eb1f07c6289f8110d2b9f827c6885b75cd192c2c86f55e2112e9e0ca580a12a0df39a4d4393aec5bfe60bcd7a198cc9be44de7fb3201bcffd0151d13bb320d3fbc9619144e8491bb9daa6fca9f86553aaa9cb55474206e6f9317986a6eb5afe9ef8f63fb8f61d4c2c16ed1d3ac7e5093f43ed2e622a5cf788a00c9b9c4540b8d06e3774a03269fcb609b406e46abf39fbc6f943185900dd6481bb2b693f11d05b9ab650239bd718233f52200f35f20b581111fc06345428199a244772464f0c451b0c3094167d7d2cfa04d01a97f0360198c379fa485f24dc604d20da789e8e88899890bdcc3c68d07dbc6df6d1687fad28d1d1ed1225543aab04f8321b8a3fe0ea23a19aceb247c332c510f4fe09e09c3623e9290ccbaa0a8dfe4050e9b6b1be53fa78af281dfb48c1de2a2b5259316ed6e464c1e80808140bc2dbdb892ef4da22af1f4d8c696a41cb23da7ab8a16538d90a2ef01f596629db41e3997d7e7eb646846caf3d4b4d4d45abf6a8f97b534bb6c4e976e797c208ea2ca0997825774f92e7b9c2e64cf3e44e1a7c1751fb5d1de87753e6e013148dd249ced6409e48145323cf7108f0b758bb7457e36bd158a5c190b31b64fc75de7ad3c9b655ef972f5bb1b9b2cebeef76cb71d469ee8d34c75351477199628ea47a54a21e6d027778cbe49266aea46c6e42ae35030596bd6cc14bb10a970917b4915147ca896d35ef64d37351a1b743045edb79151e85122a1d548a8754590bc9aaa2067fab3ea6a3e744417410c83ff7fff65cab0faaee7b37929add7453aab8d27908deabf5d1ae247b9cfc1fc0bd9ee9dad9c9e96df7b9e2f749daa48140e92bcbc2d4af8126299b9c0f17403256307b49547fe6b528550b7aefcf5f3e2e65069ea3f796ca795dcaebc4c68c9a17f7cb906b3657b4f379b737d64972c8f7728768e4e952db246dfb1b8f6ff5b9dbdd2edfdfa74ad2039edc0006a629cbee04028a8fd635e15ad54d7afebe769798aeb46379d684f78896eb46d7ef6b4d168ef9336822d4919c4ea3da3aab12115a044e7a5f79e552556b34ab29e3ee740baae3a92fd9e5a2fe4e792bdd965a1fd3e5e3763a2dae6baf2d0f6bb523a2e5ab665d3fd6b8a569406eae7123ecdf2fdd83f3ad1853cdb9413438414bfa606f0e6217ee6777b963bb8566755c1394ee573f2989ccf489e93d6606b57c5053be5d5c6bb794ecc1ec7f5354f31c40731c58b157f2d7d7b83a3d93c8cebe6af10f3029d89f30f617d99c7b7556fa8443151f66b55ad36613481d685e1f95fcac7b1c66554d5347f27afd366bb00c66275f147273c6a9df01a8df7590b287c37d44df9807823db905ff13c8ed2f2877933afab3bf597cdf5b80294924b2ff4d444b99ad5deb9fa0e03b5477980f2d1cfcdde0e6586d13f486877baf772fc6d074ebb4042ed2c00fad16973f61a7ebe4edc7266d73fa778bc5227b2f5e51b40d4d9bbfeab647bbd4fcaf53a2027ebbd97a24e787b7e96fe3bbf6af7ad1f3f66f2b94ec9e557bb4af568f23df1e556b92dbf6f3cd04e9b251fb4776606aef74b7aebbffef3b6ae32757b652dac6637eaf0a9cb69b82e76b61207f97ea5b3ae5bcb57cad75acaaaa85ff97fe71c75c7abcd33cf05de7abf2c9df2af768779f2a87cb16421ff8d1d7ffebfffaff57fbd,0x6dffe8b0a8f1870998833beffe0bbf2eca3f990418a03aef3cf2b38fef7577b38ecf42e924965708baefff8dfff328c2f6b254b8963dfbf7c0960812e1e038e382,0x7eacd469ba9a659bff69cbcd27204140135f5ff7f2935ff9b7f7d13fe08290375039a63aa39bf705f5993f7dcaf9f7f97e672aaaddca175612f83cbdfd2f44f2f7afd5ed6b41ffbd9abe699279e78e38e0bff97eafffa5ba5f75d2f0bdd965962dfbc46f,0x7162baa6d9f6d7db134c6815c652f82bc48875078afe95f6afb7cfd39715d4668de7ce54bca95f087c21fa63438cce52f6ae58a2e93e0c420afcb6c56f88468999e5bb4055d68bafcbca2844662bba331646da11840fc0cc467b2437767f7ae79ecb27d93e30f77470783e2c5cb87c3a334a71037d9313441ed9f2b405ffffa4ca34751d82e2d47874b892bcf3c9592dac942f6dfbf7dcaaaaccfb2cb2b5acf82efac71c70503d820,0x6977eff58218d6d639ad64dbede28fb6a56c3f39028fcfb929172abd50fa44267e16accbbe1b4304aba2a86433f0c02742864c7e30edcf348f58efee6ed443a48652adcb998e7d0a6101fbdf48fc5913aa8f92e41942f0ec63208c45a4719904ba0cb5120234394d7ec92bcdff228af16321994198a66b6363a21aa5bb4c1c1a22fcd36e66f4f9932fb3edfb3f4930eca11cca6c4329a3e9560300c9094aac19f63c84bc94808780d3223554005161e9195a9824683571c4d09298bd703432bb581b2edb21e6f1291dca6ac90d906f138bc67581c032d8be3d960395f152200cbb0ab8ffff4d08a318ab925ddaa361d911a15f87699907250a3919912a77cf2c00f8a80492e60d6300794141ea8bb17da89c66c71b5ac3695806c7701611d65f419e26907211db6b01a25c8a98e8fc2a41b6e183813b4399e92e7a1da899b2806ee1f1ee266d1dbf526f3c168bba9589f46744297f765d6f5d1930717f7ad421b4393af19566359a400f599f1ea9855ac28cfddd0a7c3ba0e943191a87746eb05e640fc73a6ce6e4f74d68d516c011ed2101af13fac0cfa42dd01fe281388ff7513b74d741809161b503600ff73c8438c9a65a6777674d99e84acd361d8a3382ed979d4a977a0228a07f603eb46501a2890b48f16b662820fccfa6ac0e796206c6ca9babbe911b7783c8940e44b0736224b4c5975fa00e491892694397821aaf555c2c60f45d433e1914520d141e1ea18fbb70dd7cf3a1f54c4fbf156ee93b7d3b4b187a03db26d0020f4de9163071068fbecf6975d3b3bc8a1240db911982720834d9a6ddadf223092693b699a15849a3d52247b4fd518f6fc69b22b1dd58bc02d57a90a30882b1f6c8011b489a790d3b62446d4031c0da2d723de2a286ac18c8d11d4d8cd4146e45f40aa500ae48d0ee1803092600e2c799cd9e65f47de75baa3f67c681d0c01436ddb17a85c22e206118deee20d0dc034b53f6e1d772d1bea01a8a01dea89dcf79ae2bab835bf59d3b27da78f27571c0f1b1abd3624191648d1fdbabd31e349c43c69270af09e048194a7b12f6b9f36ddac7bd25313748df1b547eb6a56a7631ddddf8efce057af4648463d9cfaadd562975a7440ec28d242d50e4c83ac64dbab35cbad15eb21cf7380a70bc3b52ceeb4971b34deaa69e1bd4c0187a6653ea442d0d5bfa67c924303abe89b73d5d8916d635da972e9ba47a962a2fbb03239423b3a115645076293366189b7961d18c6cf9221ea2c8664c8786c6769ad1a326429bf4d395bf6fd32df41096d8e1aa59b7375c1fb79069e9e010247b5883b9824880edac390f5e5ad7db5c12104ff4a3fd4a3b293f6310e134d26ec55244561e9a76d304b1bcf9f7a645f83baeb68341408482552245ad17e9bc1a30f48e047f045aec8bbc8d3881bcf73efa291e5702572c2fbf643ddc151a4d2225d8d6291faedb3fc3527ba6e8f5723458f94893f70eb0578039891e3ae606b9b84a25dcc56f4b21d6852cf53f4dc89fecf297a6f03cc6d1f2690fa206906f0baa536a36070ac5d4f3de862bf3d6b99ff62f739b301a1bad065ad00690134aa73b88d428f229e4eee86e586e6339c00f82c7a3cc397c7b8930957433fdc683bbf5d426825b23bb28cf8adaf8600b32ba589a0163440ede38db407ff4c3a6d6f5955a798f07750471d01ce17dd870220f54e932ebafba0f6a3d2685cf41b912d9fa0becbd2cf659a90cfb8ffb983ece67b0bc73ec7a892bf966a791dc33e9f9867c0e82e4f5b6e0cf9d8baa8c9924df77d8cff74765964560ca7e8a624879743d5edb0b5908fe7e795694da9bb14ca5fdc33777ad386e99fb50c49d3ea62168fc2169a69a97c5123df9ddde227bf45c991a6f44944d2a89b8254e7d767e3e3a4587515551f8dd95c789ce9836c87657decd6e74a26b2d46f172ee714042d4f2d994cb95272a724de71eb5600b5a4a0991585aaa7777d715dffa53568022860e88db415f260a98ba9d082c2eda9135fb2970cf7daea7b7745c58d9db38a921637b8cdfa38d7162d34f40253d84c618a369a9a0dcc1592666cc7d4c5a6a3b78573f09f01e58a691e8549b2a45f454dc44bf4c4f3529931d523022b5548d6e45138cd37fd4fdbdb2aad539cd77dd28d8cec7a64216b5bb57f4f8a425d02e9c51bbb4658adfd3ce348eded6a4d33910d98454499df4df7d5ebc5a1c21b68dc49fec94b3691422e9dcf5671e00a6476e373e1bc415d9bd242b46d3d6e3206449cc0bf3cbb5a8aa62cf11fb1e3d8eb9b24baae677b4e1b33058f5d3eceb8cf411044c26d0474d069fef027bb6734a67debad079b44db6d00ec99955d6d319565c2eb625630bafac8e301fd32d96b546a324f70d62a85737ca269ff6b9cbdd8782e9b2265654b06d90126fe347063569f674ad87ef8c5b7107fc38fb2dc0217add57087e2914ed463ab5e367d9e312119773b089f594bc57bc117490998ad46fadce758b209b1564313a2c7b3a489ec7f501fed1c76d180f2f78bf3c4e65355a9c5445374baa3e49b5e696b36dca885369ee88878f73fc1e1e9f02b5bb76287cdf9b7797dccb22e95b4255925e3d6717515e667e6cb9ff54ff808f9ed1d79e189acb26066804d6861297b2749b91085bbdc2b37ab103d8f7a66675c7f3f2f1e38b8c75f37f9a7cf7f325a275af0aaa5b8ac56be22e6681f0ddd5f263e383578113bbea73f433a7cf45000e27d119b1702c04398c811671ff2c50685b44faf9bf8e45fd5b370d69336c6fa5ba03d5cd9e9cb8f4dc4b5c57099c6b851842eed2019920151e30ee72e16af34d30580b0f97ff93c6105c2119679e792df38ff00af6b5a083c16baeb8e,0xf899533c972d7398f04c8aca57813ef6f9427022ffbe399c1f93d2be6f97c8a6a7f777f0d44dec6bfecfde4a3c1b5baef5f4a7d9a6eaf8a618339df3d3ce0adbd60a28933e733ae6dc69f3e63c7cacb21c34fa82aa5b14726e950e2d3d499e21d8a831161217a30ff1af3794af93c5e19e7a6b227bd50a2d75ac6c2f721be9d711a88e0ec894d1b4414c104db6e27301915665627389ab7289179e91f00d21feb8f9948bd6fd79c4e0274b1f7fef7d285e08206988aaf777dd2b32370d9a5a87594a968b7cb1e3a065a92c51f6864f71989c50244d7c448f1e50ab947dcf9f14348029b13373e6289b4e819e50f457cddb5af98bff0cf328379c405da4ce1f3caa3c1972be7fa4599cbbdc3a2cb5a16f6a7c04e7e9f1099b0be6e7cd5f2b79488dfffaef3c95e7687494f10fad109aa3456623d74baca85132b10233cd314441721d3e6338ab06608be294e069b108e86d21960019cf07671940e26cd838c9f2fff542eaaa76ae71d07986f7ebbd7aeff9bfbff50f5b3be75ec22ce115f889bf672f6a87b3eb05ed75fe22dfbae4b7388fae214e3ebf75710184067c92492fffe22a1f7fdf2579e78208283ef5efd2ce3b2544e96ebae,1,0x5459179c88670b367dac75c802a1e0c1619d20a6f64d486da2551039cf40dfcc1421ca45aa90638f0da06a6c286dd7e03710f42ee3848dbc4fd8b01dbd51398dc3a1e4d36d6260b4ce2866a134e8c6a1b51b70e5ea84612bd9d341021c778758881b4f36ddfd006940c1fb590332b510653229ab381858a4758a6f2d5394a6d404906db7a7981ad1321b464d3fdb42a58b4cff7224437309e379dfad12d659b6a79d47d8878826f6c4d3470f5c13e772b5446347f25218086031cca9d048c8cea1a3f7a0109436a1d00faa394009889344481cf069433c1fd1dfcd3c9c4a952d586e4390100daac221fc9b6e643d5bdda710e598cee8f72d1f51f67843d0cb33e44a06eebcbcb452fdd79b10064fc08678a5f7fa6d22a7f3cbf59f9c56cb8b55d4a4d874c39a43a61b64f8cac9ef0e3b3d42fc0b0b9d50d8b7c49509015ddcbde9b75f4e1bc3651a5ac1f41db97ee1be389154775eeeeae5ac36e526bd23ffe83e71f1a2b92c21ea465d73091632b6194e7b95e99f6817641b5b99adfaa5178916db67a8050daa2d57c23e895027f972074ddc39f862d4b5a13ff5bc4951ac5d94d258a7e1401adcdc6a12445cefe861ca601c56e89e26294a54b7a5e5aee4eb35ab28089e1a00716f9b2d416239f07095080c2d488a31744d1f0063181503977072bc3c31d194e3a3f534da60e0c15d9e2dbd20229028656c645be24e0b7ebec32e1b46f46711e490e725870df86fe192ee5677253a2b00e4ac43cce870878653ded433918d1646e6432f8bb6eeb5c8e814f2491f7c9a78911b6eea234414c441d7367d0246f2528698ae4809c3d7ad0e72eb91892201a8366b10aaa09aded32ce6b4e27b75a8ad23e485fe4446e5f0849f810f673d1f16ebea26be92236e6c009ef60d55b2ba0e858e958b1d00d3ab1d3db34c41cbb1d445c7e0076efc86ec75aa99188ebb0d802fb6c489271f6d1e9e7c91b47a5628f60344b7d4944688d412693400542d965aa6d9ef4a6d647cb5c551df3e737569b45e5636b1ddb32d9347bae9ea12c9a96487473f1ac41a24fbef14af209db9999a1daedf4b1a603e93c09d68abbef39a43ef832cc0f27db6d75e8cceceb0feda7726dd02d38758477c9ade5dd1626fe7d1e52b5535d947d730edb8cdaa9f57d5caee2403c85f0a76016b9e48b407e995d152651b4595b2c1a299b78b5749b70b4d185a91a531e457152d3a4d623ed8829d0aed123492f95aadc04c24d7aa6c247bfe36785acafa1ef9ebcce23b45c89f6b7f691beb820b739e23a987c382afdeed1b5956b2fd8802a7b934ed6add61e7b2fe6e4dbb5a627a09eb7e9779e45487ec882ec3e20bb91bc7d7ebe9c2a511ad96ad4810ee62682a4f2fd11c2cc940f33af199b1490e9398db76ce93645b98337d9f852cdae12e484834bdbafb7f2d973fba3d617f0826f09f057a11b21276a1a7f2db50556d15111bf145c1951c1269c108874d6e3df2be8124b88b6b10f9c3eb484205d85f59ea62de224bb083b404093ba8da666a9c997585ca138c37cd51cf67fb1ea1af3fff385184d5936e523521357935711eb49a14a20ebd5cbb6a1d4e13247214146a6926cc6497496c4824922548531f08d2402db4c89236a81bc62f99a8498c8c9a38486a91a6ecd7c8b0324047f1b877900b42f511c2a89c2b631d23a934d4dfb8bf297fcf6b51d09fb63f5a9d138f7a8f43e7a55f417428c28cb05ea8791b6baec93b988a4be13ebe0b53d0a16c32e2c9f70b41505138a6d02b8d5eb46f255d8002dbf48994c2a81767ea3e9ada5690bba0048a7fd8ed401da3a45d5dd0a57b390dd425ba96c5537ac43142f66ce906e498ccea331e34a75cdbb41ace5902fa68d0d482289469bb3e6b43760113649d285b2ba94d4fda83cf666fc79878d5414366cea9ec21714e85eeb34c6ef55ef11198f8294a53e1025c70e96b0b9ced3a2da1cb725d826a4e01601a6b5e4b156d367a7775b2f101b7126f9e80fda0b69a3f2c5db676c226d9ce6f173c6dd9d85275ee76630da6f9e9836a6b608d6e5a31e7ea6b83b2d7a8e677a7c846cb6ec81ec519d82dcbee3dbca1750dc78ed464f4fa7cac15bba9e29e44d116ee7e71821dabce42bac647404f00a0e8f594ef643f6e01c357768ed59cc5e7f5bfcdfee15ef0579fe8eb80367833b81f5c25cd10267ae29f06b6851d7b3447dbe7d72dc75cfb2d7129a1f5f911ffc895bfeb459084da3ff9fe9ed7b64dec6c73fd80bfb453f8c7b808fb52c96cda2cfb442cfb3295e5c284fd86a8c89417bfdc7bb8a5d9026a91f5d29abb99a7627de6cf4f5be6a26a2319c031cd8e9e5fe836da652fdeb7db0ebbeaad6173d86eb5dd008770bbe56897dd88b51979d85ef627bbaeba169e5c766b9baf4cff3998f841a8f2f22997f1467451a09f49177b50bebcf7edd8475ca9965439bd54821b273220405c46ead87b28e91e7ebbd38a3cacc9579093ca380d196dea0d4ff41ccfa06e528e267dbb57e942ef6ebef77fa67bd4219de883ef162b40a20a80d83fda34f9c7a36015aeb3e18ae07b0b9d764ef78c7208d45438bacc35362fec26c4e4ba39f44dec6c6d5fe1ccf238efa99b6d75ad049effe123fb6d5b9d8b573a7d2925aba53e69df0bcb9196939e7b5779ce5f19761e89d9d3a26cd023247bb13a4e174daea79d43eaff5d648af6b59f3ed5df5d46d5d1dc5b9bf07f0ff527570820b172e2c4957a497f211f2346b7bec31b44c9fbaf6fd82f6baeea4d6ed5ee7cfae7d7187bbedc17ffff75d79bfcaf3cf6f,0x1d4d3bb69f4ad23bbd0b688f6d27487978a51b8dc8c7e6bc005d24b4bc75f9a7cfbf247920f2816eed59635ba8eccbf2470390faf35cedab23522180991a6c90f5503649058902f9de6299fdfe55d080c5154d1bda8c89235b0761077f89152b6925702d5204670c669780cd1e9edb37ac6d41d0b76e5c32c25ca18d320d9191a9e84bfbc14bf8a36723c85ff46634aa0a60b6c560d7b46055a5a8db9f4c5ec19e4043d98d520787e99eed4ad1b0ce702ea09568bfc41f946d29334891e444027af667a037c33b5b752d4de0b7d3ebf1682b4fdbda2f09e8bb463347b6a9a96f41d0604767adc8655c06f6bd9d34eb732c806d7793b98fd9f6edba1c709ff9b30952fe7afec15412db14646114547638a03ccad16e1331a9e7329351a1f6a3f32e06f2a61d6b609313bd6238a6a76211f89dec50528ba871b6549d6f72a77e007dd55febcd4d3bd9f8a9945816a4945474fdf7d08bbd483b29bb1126ec5ad6a46804dd2ab1528c527c268a3f7116ed9c542a890c9a89ff26f533e6dd3e6f41b9432fce5459b5ed1e09ade93caf5a2674f8eba4d6bde6ecc5692a84fb01cb6146f55425f28b4c225d62c1a9dfbc0e785d7c93ef64289e0d7b1ab38a4b28a88a7b93217a9d3d5c401e934b3f3f3e945d36782091f2edfc6ab464ca142c4ddf6a7544246bad128c8a252a61bfa08876788d1adfffd5e5012a018356f01b27b66e15ed7cf9f2339bfad960bad25f656cd692eb13d82f9f5db68bb23acba1fad29dbadf96d858372c7e85ed046dc012aa1a4246fcec33269766bb642916420a43ce0ee45b1ed88d4cb6a77884e65b9e6aea5d3ee6677f7bb9163c848cf054d8f5435a27e74f2b341b3bfe125dc336ce6c8502325f1ed16c835da43e4db65239d423476b1715dde2d4604a95125446ab464a8cf7ae92a5a8465ed88c53ad4a5db2f54688ab641774953305cc8154ff82d683e63ac6f5fcf5103eb6bf468d3bac7ff7bd2e8f5b2faeed8c16d68aec9ef2827662a9ddccbd20257dd714f1fc14a7dc37cd138b0954e5c63e42cde51aaf9e2d2a54aec6c3f967f4d8991795ef19fc7e80695e78593dfe434b37a6e5f7ccea6230e768ca75bbb8e8e3b3399a84de5dab6107a6d69bfe6de0bbcf38c30d6d131be5b73158f11397ae50bdc4e943b5f2cb2c3df8fbb5b5569bd55846be4f17472d86d1ca36f8d13aaaf8cdff766c1eed6c2ec03e8ab9a6cbd2b3ffeff6bfee6f37f33af76b7abf3a4b98e6211989d1fda8cf0259bd97eeeb96c440f6073e54f6e15563346fa27fcc5b0bfcbffa32244f77e3ba8aeba358b082130380507d7482283aaaedd755220bc2e85ff38ecabc78bb87902a8467492482aa0bdd7b75f162c4ff83d6f2fbcf3c94209e85e718506aef6ebd83c0aa80ebd7c176083dd03fa00bdd77cec5f7522aac17170b05edfb7ffa3fda0d259eda0f6,0x1d8de6edfd99f230ab5d4690bffbccfd1b7fea41acacd1f338c19a66b50e73cc34579cf66dd9cd5e8b842dd1e3fa267b49f47a8c9b50458a14f465ea6e137fea1d595e2987fcbdf3a793f927d4bab321ae322a97b5372d750b752e379eb442b441a679ad079b9ac8dd4f415f131aa6e8ed1ad513a67a988640a6107215379e4af212b4b6a62faad2d69abfa97bd4be29ab8a690e9aee9bb34b9bd7fa6235b2dc671a708fd97505a486bdb74911642f62acb43dd6c03d48075a07a2a9dab1e038a0183c0369f47f76865ef5b0b8d1edec76b86e97763437f27f8df2b2c82f95a137c9fcf40d96ab3d28a83f0cca7d632cc39956f6a2790bdcdef8b151a3c63533abd8dd532a01ee4cab1c96cab50f932a28cdd59c093fe00b26001fe519a4146580b3e67879b2d110caeab66c7d186eb63cf573d2fe3d1dab1acdb5cb357e10afbf78d0f1439428b57d50fa650f29db42d3923f4f46ea93cd3f418f3fff7d59a4951566c04755b5f079d5a8acfb62febb7c94995a9c6f4e4b5a64e308773416af952e241fd573083a60f9ddaf9db15cf92ed9af12bcffcf15dbe76d575ee04b040ef4371db676d528f63b596e11ec376c2792250affffa1327467fdf1aaafea834e53ffccd237270c23ab0825eb4281f2ce3f7bd0359473a0c310fd93a2b4dfdb34dc8adc6cf6ffb7f39be71a5b3eb3772c37fec09d320d09d322f8262fff287cb283e53e910d01bd3edc3e73aed7d2397f40ba5ffb63faff5f977efde6fc83bdef3cdf2b30b9337b7d7d929442461aa9435425eb43d44e74071ced0034e970ed1a7ffbfe7794700676b62d87b5836c66f959c7f7b943a592495cf5aa7ad53dd75ad67a19dedbff337ffcdbf7fc9dfca952c12c1d2d92dac942f638e382,0x1102116aeae9a0950a329ff169748bdd2d0fe5c1e1f9b9800ff87907f588ba496f48e08e39f5a8236c035fcf9c8ecc0f9be8179be6bf02f8b547deb9accd7ae79ecb2c3b83d74d09e9e3306bc4868c2e8be60c4b34fe5a2c3c2c29e41a5385cdd15422d18810f1cc9abea31d434bb543a27fdbff4927c961f141f13ebaeaa3f9045ad8d25836897f7c95f2579e792dfbf7dd64afacaaaacd8b0c6f2cb238e382b62b5b105ed03d820,0x88117433ce311f4ebd845b4dbd6bad6bb6baf6b8d511a4ddd91544a867b5acadd756caaaacd96596fb0415bf89249238ec47592a5b625557d04103d,0x211a7417258d13b4892d99fb47448a566ff706ca589f2d4fde93773533fde88fb6d41d7e571b67a3af79174a80c0ae40c29e8398931418b3b3d3947c86e256f4591116754c6c4d18c7bae2880b5b148b4fcf0f74484448b569b700997ce3b2c7e06644f7d19f3fd8c22196874fdb7abf218b920cf9c2fd4330e8ebe9bd7daa6f219596855d4552aad763ee40e729a2fd7db4d24aa016f42d5f2132f85883abe68f99be17e8ac6a17f221b465aa5eaa9decb9cd4330649728738e3be1bf48743bc8a5e7791a807b141d6c6ff5804a0839f4d02637038f41f8c760202003fc3b7acc6f3b287fa0d7490c8adfcb20d1e9db28774ec97d7b2b9ba8a8bd5ecec696001ee541fe48eef2c0ad1c6c8356913f117e6e879faaa1336deba4a2b59f9f0145725fea0cd74419b551812037ae71e87b13ae97524ec45c8a2ba315121677ecfcbdb28ccd4436b558a56ec6dcf1c8c0b342bfb15b12b758d9667bc7c975d558d4086aa33593af02b470619f500d0af300f456ced70c1bcf9968182b275fe35a129607eb5592b598f4034b63de46bab0ecc30ef1b5acf69fe45979288f4e3b4aaa385ac1ff2193ff9fea17d14b77f917243dcd4f2458b2e4fab257c8a1df44fe8ef6377b1d689468fd510d93e3d5f4f89f8b98f152201551ff8553e0f16f1d779e3896721b39ad3a727cd405334c2bcd0c2f1249e4b57c8f27fd342ebc5bf3dbc657565ebdf95a57875deeb80ebe00bc180d6384a5e54bcb527b3761febeeaff6a34fd5bfb00d9062f60d5f5972247a6083572d610addc7ff5184501af9c090c61f83ffb5f5e01601099a682ec040d573fdc7f6875554aaef9d9b7af7d7d5deffcf34d0799624c40f9b5d21765fc5782be09a6baf33d492492cbd2cbc573393baeae94022be00a5e105f87c94ef7ebbc93cf6f11bf7a5555572c92e50410256874b05d75c725537fc693e1f8ee3fc0b1ff17deffe97e17,0x7f4fb23e556e62d2bcd4847e7f8411cf71baed80ff22dd7477f8b5de3f3ffbbf54c65263ec2d22fd45a0bedcdd9940f5a8d59573abd12f9d665f3ab55593fc92ec6134adf36d0c592d4a3818c8b8592ae37617daa1e45651c51380b0bec0cbad9bfba13c2a312fbcd758023220bf910fab8a7dad516e9f2a43ccbf2a399fba67b47d02a0e5a9dc8db8fbf4e6930282e4ceda1c1a6960bc8f6e0767a8789899fbad27fca9ff655556639a5e49249058de1d2a54afb7efdf75d7ffde881022d631e9a69a0ffc21189f3e7c21ea02fcbcbcb5f6744f6,0x7a7707d511258d7b43748b897c42ae21c7e7088c87d481414bb4b1c78b4b1c6884d802731f844389011cfccf09d08f904fc0d9007b606c71149f85898849bc86026945c01a3360b53ab07c542198c5212cb51ad4ca9948458df1eee444bbf12661956612906943633193aa058dfc328d886e283761eb5b21425a6253a3820a38187d5c1c36af291fba94529aa43a83e255ca41e0e51913d65fbce2deb877010b6dc603622f9552cb7c7ed86cffaa7bc9d1c92d43901a1b8eda26e124460c18e48968e34e61982db41d9640d9b3b6c019ee63c78e782b12745b02bd19ea6ec8048d4fa30ea5065bb2e372875ba099d16b57c43927b67d106d7e47f030f5b3390657c4c265a15331a41d9354f874a2d741872b1fa94204b2fec3d140bed20a340680255910f8144a23297a0c1ebc12460f1a4535a071117a534c73af38e179c489a408a6eec1b4b9db773cc4f8f4caf0ee86ef652a6efa0200e4f28bed1b5b6027ba32573ee1ae5c3692a46aa82dc9f40776849189e028b2b8e330e0f575d251b9bde143c09fb375915c92e88cdcc6966bee920ff877e598d90a58ba25254cebefa41cb072375036d6a836c3d6c14bbb26dc390be1c324675c725dbb5291a02cee70714e1f6465de4cc8e3690803b1247fe0e40b405d7708dbbe7b5a3c718a46f03a208c37603e1a2b30b7d384a16bc1ed3e1456e75867cb31d221b96b2f26cce02f811fbded09646b623f119c3009341b46bc62ed08485767690f06d9fe38ac087bc50db6100421d11fe840f4c53701e01a3d00a223a7d00caa707a3afbadf204f0cedbc04abd8641cdd3e1bf185a5401ca1f2afc06d0104e40d7d7d828fdc200cb803efc7c4100b4a2b23c1b66c598721c6608df6d48530e33649de0b4ed39f3b4a31f914be939077f14fdba098d9c4ba023b8ab5cf4f74d2adf8391780d845540493f01faaaedd352cea39f4291bf517d0651c6a255c0e22e852f216b3d5f7f020d17c43145588e1fc49a5601c76d363886894246100cf67d20ac6f91f51a3938db3650c38e08eb23a06c1a0a6f8fc90db3091cfe003008e519722dfed4d464f948fa0a5e19edd8c3a07cc2845888e4f517eb44edb0bdca16a5c53b287a62051f82b5f7dd166f131d9b3e3326b52681f0daadb8a7ac865ab237023528ac682403ca8faaceda09b4fa6ba0ec1448c4d84034c06c541ab3cc83b549be08ccb4e1150ed7fedd3a14a851e1f6b20f0e1bae171157e7f0c39ecd26d6da6a014276ca5c90d1007f57a69221fcc43cfd5581f81f7f50033d80c75400a63d4a801a9d75a8d23a3f899578944202dc23127051bedc338f07b304795d976a55619d0917fc92f1a9f3e4db65a544152b0f4e953ca6200b15445791dfcbce8905098bcab91f8ab290aa7c340052ad696bcc7a6c2150321b6d2a85cda46d86cea3305f4d19e34a2ec578d61b3c3365e7d988667582f4bc0ede5d95d5bd20a8dec4d18a8b2b0e0a291a2859543038feec87281c9c946b8aa29b3fa76cf3d36ea635e69cb755f15aa4313a907a250e243796e5ed6a5df06d1c19448a677afa39ad584e7edf1d18091af6a6da6e4ebfea6a65a348bd416117660cb9457c6993ef33e9f8e77d47fa9c7b3d975887ad68f2d48ea361cfa0921ad7bc1a6f6622a6baa2005676ade8f60531a0fc54148b022b3ad3ab0e25115d8ca72a7bb1a2f24f6251e7a79aa473fb9a04d5136a1696f95dd32bc2a735d7dc5758e0b46f4f83068af929c8d2bd148dcfdd92c40cf7f2b043da9318e2dfb3f5b400b5cd39d3bbeb0d24dfe7bdc19dc69d94a350ef2562f1986c5382ca91f2437f4984a50ce9a743f7a70b6220e22fd87d4ffb18a0e186a42d5312b7a352877333b9895146b881aa3cdce7fd3ca01ebcb4b01cbd9561236025cbb5052d089e2ac19ef1f4bfc5251658aacbd728ec870558390bb7d1379b277e9d79bed490cf7be0d774abe4bfd45e55de025373ebb8eb4fd9addb4d4776717347a1643cea7eed3b340753e993a8bfb5a719bce7293baf43b1d4faea3efe2517888b151b70df2eafcaeef6dfaffb1f3dda8cdcd0685e2f17a2717da54bf6235dff180008ebf3b763d135a8f421b485c2d027c586c4eb88b7da7d7f61b8dcb2cf25a0a3dd1af57df2ea0fec17c126c4eb62699409d55edfbc0c7ecc9fa75b0ebebb009f8e0442e6e960d151f9cc21f828d721cf8cd6c5f647493f7595e1cb9b0b9cc5a1b7ee2d0cfe385a2956e3db0862ecfbb7b424bdaa79f739c1922cbf2689bc66dfae3f24e39fb1faa51314e4eeb664d6ae87eaaf2223b8b5a5b32f5e969d053b9a5b7422e9f66d156db7577e8df4e9dc9348cb992c33d942b475a5063e3a9a7307e79cd6ef10ceeb778e08365310641b8688169412aba305752cb598d36e0c806caae05b490bd65374a40348e1a3401b7a7aa264e62cab1b908dcc6bed98d5f8eb7234cbbb7d569081681dcfeb149db48bb4abff981af3d8a62dd1caf1e93b251a152cca70a42163ab33fa3c2beac3678cc43caa13d9f4505a91fa5952281312a088844091bbc496c5497ec8224517e54ae9be30bc554fa82d524a1fc2a4679183d323e7dd05886f6b8dba77c0c016f81969402c9c0ba20d53858d69826469830d34d4684d954e88624d5f432a9e917dd1d7da25ad5c746b8a6d19256544794c9e64997074f5cd28e21d3e2783a51c75c5c1158665123b69f5d5d4a3c6d15dd67a9f6055ba57619d4af93f05127d6add80b38765c992a347adc962c81b7f99ef2ef6698ec76ab2a2becaf8e64686090f205f68ff3e753545de9e934e05f0ad4373136d45946f11cd2b9ea50b5119e528747db650b34fdafe6a1f8a2415ab6b5179b2acd0512af6f2a4a3cbe1642c29ddd909d3c9655689b41d6cff18cd65dbd2dedb945bbe93f450442f7fa3b58a0ecfc76f1e8d81dc5cf627dc04bf347b939dea2a5af2c09daea6274c1f81f79963114a1f9682f6dcec9b8a5505b01a6e5cd38f6ee96f3b52eea5c624ec26ed7265ec1fc1bac1dbc69cb41d97918db7a7660a07b9e10d793fc12214060c7d1fa91f8b742f783b3c5f82f9b1558b77b3d56c6d1885976fcde93458f03c3dd69a765cf938e4a73bbfa1cb86d629ab2c1d6ec952fec1875ba57c65427b2abaacd7f92e3beed232fca6b986d60aae297a9a7395ac62f441b4d7fd5dc7d474742af1a1d3442ab71b66a0e88a1cfb7f2d16cbd70352d65ba6138f3da5ea08e3a3bb709bd3dc7418ee45b730366a0e3e00f93942d9f60e656f1f3fe77e9d6460cb75d5568855810ddba844e88217e9eae0441da065683cf413912decbf7d83e9a5b8cc4880d6b3b4a3ad8b5b69b35bb6d86de1f05b14b9baf07be56bda4e9f18a7f37ddf637e5b59f759d96593d420e9503ad464586dec4190a708f01abceb6c4f5740971ea1500f6c4027d202cf8b3eee6c79264fb24bc2a15df908cc7a177af55b4f83fa803b5a5183e80f6542dde8cff298f2330449a8b46ccff28593fe8cb5a77a021f6da772fb1abe5fef7f6f32272f1161cd314a9be6c64be010f86fc54f0ff47bbb2660d2106057cfc29d5d153ed026ffeae78a662799992681db8476b13c7891963c161a6fea25f5eedf10889b3b64edcbd0ac2b411444e6ee264bf967fc774eb9b57b376abbbffc22543513c4bfc57497882d75c3845a67af831457d4a9cf734be65f9972bcd66833bca08af6e800d8f57b5c457170deb23a1505f568b28cbb368c505cd8f58fe671f3ae37f0df593632c9f9327fc2fc1f57e1255b4c9ca3b507d664855c0d6d64eae924941d2a54aeef2579e77b3e1c2ffe0d98e143e6b579a6982d42c3e5ffe5631ec54f6afffed60ac17b592d9e79e4b7fff2fbaeb8eb0bc5f6,0x17b633227df6a330c8d3d3e263b261dbd4ed258a983c18ab637645867451715b5add32bd5b6cb7d00a3722cebdc461e776a19680a186f519e8b7988676822ce3bc89639eff3702d3cffbd47e4fd63767d281b3dfcdb370f5ad3389fbc886d629447b88ca0fd78c6c3d7d794174dd019e799ba864bc6bd35fbc9756fcdeaf45cb612cd3a6d30120de07c1358e260908b4d7e5da72bef28eb96c426261badfb30a434c2707284d8a5a1558cb3f7187b146adf742a99bcdad69c681fcd92ba2c913fb6a5126136d2e11ea7cbd4488e148426dfb7011015a1e7eaed14823fab20b87ee00a009f63cbab0012e6b32f688004746bb4ffcf6b16699aa7042b97f1bc78431961dd4edd4884f50666acb1cd0a920f6b4314954581000695ec026001d9edc2bcd804c3cd34ca31188405dcf6a04ebabd8c2204a84eaee1201b67ac09a13b1a44fa2de6466ccdfed130cfc74f8458b0755557ea9c45f54dc8cfdbffd54623fe841f5bbabbd085debd7b76ebcdf9ade33ffd9e4bcc71d01ce1ba17c846597ed682cf3cf25bf7ef0ac1416baeb8e],
[0x1fb0795efa2ddb13958c240edfcfedcfa3bf062ce0567f59fc1c9ab754add53ab043dbcfe48e2e884fc97b15a7ebe9c3b59c010417b4e0e51c73f2eaaaf1e39e7819be2e273c71d0080bdc21f92233adee2356b51cc457a8fa45dd41ed039bf13f9dd03c451aa756d908982619dc56d500ec7d2091fbafe240c5d164c2b851838fb2a89d494b54a4a3c79f86e0edfae1691aa8fe75f89296104ed3a055d53d435405d0c001c306b0ef5a0ec33b80c6541d21039a92bb5913d31412581b3cbf8ff4621bd0a6117820aa0ca02cb0950d47358de1d65aaabd455b07777f3bea21a57a61d717485cdda4700b8daa6746f34338332e433eae9445ad89a642b617839b8a3f355fe106f69f4ebfe0568ae147005005ceb51bb3f9ec959edb15b2984d880cef0421fcef3d02a960769ffa17fffe1b63d4b6182e16b07c06c3ab72aae2b5842aaab03bc0f8d1a5820085f7dadbee,0x5775e89a4b1a922329d2469a8cfc07109005f9eaa975280db23a7f9bde9df4a5ee5c024a6846374cf1972d523c37292118c7b0a3f1bea6cb535e819ca9cf5354e23697402a145776b1f93f4742c03489bd315804a1fe2c42895edc4ed96d95c4636d5524b349310aeaf7d9760e3f36e98ab1589ac5372522c3909a119143ac52e24012df16a80235433b00e240a81cf292921fa9f6a4c4d3f2b5fbed14787678121490e63f1b9237e87edfdb905eb680c26534ff63f3b202264a53d59cb98f8418c1783e60e73e0663b91b75e2a9d7f969f8830330fa680362b5b943a5ec5236683f55ea48907b3b6b0fcd23856041246ac03ac832d47172db5cd9bbb328fa2acbf955f0f28055abff98cd2bbf13f434325384a3e760c28869311282cd8d4ae8a5dac6b686aa32fc7751bfb1fc1ab84fb1b251efdd0f292c04fb137441fa466eda270cf897575e10df629610f2be689404988742abebcd556e5fb52cca3a42e9aa0a56b835033966ee876db7e2ef6a321dedea24e92cb11cca86a6e2749429f37913d501ea2ec2318fbca86632fb79ada529aff3395abf4ce51ea7e8bf403ebba2479f83ad3e43a8a9429f7172eaac04004765309f720d56a404b045d3476c6245fcfe33b1ecb8a227c841b97f1f23e5f8a9b18ce7d9554fb5bd236d8e5e79f6e70f9466660cdfe03a257e783eddc2972a0137a2610cdb69a88b6746c6f4d9f457bca1d5afdd200a1751db3470df4ebef2807029ab895d4aaa6dcf78d99423b619465c6dc9434ff556dac7b953b84bad3229a5f8c65d51553d5265f8906db7dda8ad405ad3e79a89bdbf9e07a7ba0d56a6d6aa4370ed8b5336abf6d441e7e89b55695239122549a9b53fc638bc6a23570071a10d6d8006be7bf9e884bb253b299ad7f6b3fbab0b271bd6cb265e7ebcb51e18b6daa47194dcd202945fd20ead96958ef96749d3edbbe76285372502bb3ed3009a84d9be9ef8e3490c7e8a2a3badd7fabbe01676fe4be73ec31725da5090a5b58d0b88eb2c9ad892c6c253667b9a22fb56133eec85552b1aa9d4632f73cff94052bddb66d53e97bb550b30de796239f5ee19fc1a39487ed9d34629e653fd20dfc849839b631fd2d26fb556a49d8697f447ca0aed2ab24ed2ce7b7f307c056a3b88652d41fd809d2c13b84f9dcb4964bedf062f9ee90fe9fc4cd37e55582bbeb2f597d5fdaac43b70f57f33aedfcbacd547fa7fbefaaf4b9c15cd6a9e5d3ae631aaf3fb5e927c77cbdeb37ebce35431b30cffbd5d5fe345c4bc3d9f61df41df8deaff0bfe6bac2fb6a9dfd5b0ceaa7a8751a194817b5ac33c7e17ceba54a94ebbbd91a386550672e55fcdfcbfbec1ac19cb7cb67ad75acfeb3f9ec17ff62e3e49248e39f1d07fef6c952d9d57f692aa7555552a19d5c4a88ffd5b2bcb6af,0x1c0c87d0b362ce669f9ca40a8a892424c097559245749c8dcb288817bd4546fb69019e1118bd73d42e07821c8070e79a4797b876d3bb154e4bc438a70ec6049d159feca3aa496a31ab4edb4e7a4d263ca05eee7c643dc419a55a3ef5cfb49dbd5a94e7f6fff935abb6b279eb999990edb7989a91aacfe83807417ad1e84d4a7450124d979c8682918cc831007dad65bbcaadcceba00ec4213d358d13514ab88a427ecba100cea990443b6e463c6dacb9956dfb39a71a46ea2957827886b3853fd60a0f1b2d6d01db2d75a79aeb419790ee0ea0c248187ad3422f2c862361d9e69752b1faaa443c0f038241cd312a19d7530a137bd97489c7fb71d2214c3ae615255a3cd065ab5e78a177554b664fb92be150b6fcf0a85a03bf1840bf73ee460a6c5143690e8a81b49c68b7a30661b69524a7f6d4a56bda4fc7e7ecfbf31b3546a918b5579ad2269f1bb46a2a22f6ea2ebb46a32da406039d728f1008788a4775f553903dc1d48d2e27c75df0bebfe962492757db6002479dd953b699b630d11a89d4367424ba254e35b6e46ea40f9a2c7dc4d5853fee732bdb2adb71d9ed162c2d490b423dbdb73da223fcab12b93156b73b338cf71ae78ed754ba8a55da32da00a5b2b8cf768c1f917fa9424a29b84ff29b03339ee840a7c69acf9a2cce5357a6f3b62ff96464320350a6475819e69c19610daf522a11bb1c01aebb8f8d22f0b308bb61dca4c58dc5df6e4fbc9d877386074a5d88873c0523d64019bb85dd716811555685685154bba854a6e1a3f486bd4dd73b30566d37c797474c3c001cd868c9dab7216b3a5bd47f674394f4b63434b9cf229a677e4ba62b3043b6a83cdc345de1fc85edea813c4d6efb2e18dcb8a8e0ba8d67549f36a6bceda7c0e86bbd56f4ee3d5bf73c4a99e18dc7618a67d4a495d74995519f4c5e605cadb9aa9cd6eb39ac50b72b75b4aa8dea3da1e073d903cf3729b55b1c14dc7e3302d6686719cdd7ef7b242d2a797f4d10e9a0dbb7ed688474d96fcd9f198ab5de3d64d2e069d323f63dfd94137395deba79b67f5effc7bb7af19abaa2773dd555df7dbf79410a7df9c0526ac13d9da0514709b2ecb2ba374f28925b313b02263b4f303e2f5a8425356a76a4b29744d3d4039b58aa024f89ca636bb36c5a9daa8c39e32a365ad4bcd39595ad08a6f77d70be6b6cc93b573b5bdc30dc024d034ca53bd4d01ca6bef9e2974c1e890c03589ed9def1c062731b4759239c98c442a889b1817c755446b288951245b260ab84f8de6aa573a7e56d2b7df1a2f1b92200a4d310e98f268441a615b7d6f107eddd255417fa79527195bba6f2e6f4cb2c9f5b9785c4dc149dabbee5a6ebed41d74747907cd1cd659adbfdd07937dd1d966f38d8db018fff2fe03262b70cb6ce38bb645e31eaaf5a741eaafb5ff7508a64c186399acb861dbd2759e24497dd71befd79c7c63853b7b98e3aa3bafaeff718ad7e33bf4eb9dd78f5fdd8f147655b9556c14bd949d9dbe4b5b289b77e3dec55d8f9b2f4d310eb237c88c6d21e6b06ebbfd5d4547142d6a9a2347441b31db35d17cf5ae4bb5f66044f54da09fe7e275e693bfb1794753ee69ac23adda47cdb8b8da6b59de8deb8a9785dea2beaa4f9ca435ec3c35737e3e314be354546fef8d00bdf1e7c04c4773f5d5ce08823ab8d2f7be9073fdf18156a37917f4e70570b9c8576e6eb61d98f1aaaaaaad15ccbb6ed5541ddc14760b62c6adffe0c796eed2f8b292520ed7e7f8ac2eb8da98be31c741f8dc6d5ea56e6c2e71d12f756ef017233fcb83d97aa8eec17996acfd1a1dea21d32ce9971ef7e94b875d75cf41d55a2c47ffcb75a5f617bea6727624d8a4078ae75d8715026aed0f7343eb4ce623e0bac37737366db338b2aa2b7abd6eca3ca1fe97ef8eb9c5e9cc4a6f0e97fe9543c01749672f65ffe1779e785ef6ff9dd54aa79b97ffafbad05acd1683db15acaab61ed38ff60bdb7fc8d53d85f6b35563aee28af96f,0x902a3aeeab883a4519a84148b5ec546fb320174887fc77b73b4a014c8c535ccedcfce9fe6bcbdcb64d48528d932ecc6a2eeaf94343403ed81eb5d85e518dad9c78a28f098ac5d275b3f33cf030eba2925f5ff5ebf0f5e157bf9ebeeafbae7b567465f2f685bdb1e8d9521de233b9682ddf2056165bbd3b35a26b5bff2efc68dcd434db57b690b5a935d9e11aad187d32ca699529d531dad47455e6807e6b6b598fa7ff3cbd7d47b02b581e1bec91569975020758f2a59d52cfa460755b46a4e2709493a9a3ef420b7f97ce7201ed18c5ac253949eb5c756171a2b775ec935e2a700ede1e06c83c4eed6fe606d5761a080fb6f9fcefb9615984cb6899d2c693e198aaa92afb7fe9cee755bf9c43b7f409cd20913f99754efe655dd53d849160f7695ad10db3ee5407208d7280fe544fcb2fe50b95fcfcb772826a0329b88ea3df6a2a9b2011af6ffec8d441b6dc62e81fdec615439bdb77f146dbf8cf72079752de795546ebae5975fe92863e5e3db1b1b0acefe7ca20ca1e16a251c237eb3dd45f1eef50bec0153c792aabe7bf64becfa4036c37db4d20f3e4f29d9c12fa3f9067b2c7b1ff65cf45594b7e8e6bd4ac9cbfa188ca395e4ff9e4f257cab4bf7966933e3349f47694e2bfff3b339c6de8bfb10b9f35d083ca89d998de62202788d21ab6eddff5f5e5d737102807365fb7b799386e50be96f37b47ee5f656d69bfde9965908339fa9cafb57a4bf98b1f3e814b7c72c637f72b220fd212adbf68ab7cf83ff05df09729a202ef2d1e437774c5689d153fe71a806bc15041c7119a119d1b8e3415395739ffd947fcfff1f99565054e7fcbae0e5082b23e19fa17da7f36264493e784d2dda18c569a4bfb483fbb3677c81fc77b82e5bc175e5e8d2f58da25ed0fa0d19e5e54f04c37a95ebdbaf132f4be0c56c3d9eedd7b97b0ecaa492496eb9edc55f2a7fcdf97bc92ffa2fa27fddfdd7ade5f79e7a097856c567ca16497ac72f97a3233e8ca9ee8328802f75df3bff68687fda1f2416b62c1d1cbed07b59fd60bdb96dfb57fc2]
]
def traceAt (i : Nat) : List Nat := readTrace traceSymbols traceDistances ((lookupBlock traces i).getD 1)
def floorAt : Nat → Bool := floorTest target domain childrenAt traceAt
def symbols : Blocks Nat := [
[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0x5500550055005500,0xeeeeeeeeeeeeeeee,0x5555555555555555,0x3333333333333333,0x1111111111111111,0xf0f0f0f0f0f0f0f,0xaaffaaffaaffaaff,0xff00ff00ff00ff,0xffff0000ffff,0xffffffff],
[0xcc00cc00cc00cc00,0x33ff33ff33ff33ff,0xfafafafafafafafa,0xffffaaaaffffaaaa,0xaa00aa00aa00aa00,0xff55ff00ff55ff,0xffaaffaaffaaffaa,0xff00aa00ff00aa00,0x3333222233332222,0xfcfcfcfcfcfcfcfc,0xfefefefef0f0f0f0,0xffffffffff00ff00,0xeeeeeeee00000000,0xf0f0a0a0f0f0a0a0,0xeeeeeeeee0e0e0e0,0x33ff33ff30f030f0],
[0xfffffffff0f0f0f0,0xffffaaaa00000000,0x22ee22ee22ee22ee,0xdd11dd11dd11dd11,0xffffaaaaff00aa00,0x555500ff55ff,0x33ff22aa33ff22aa,0xdd118800dd118800,0xdc10dc10dc10dc10,0x1010101010101010,0xdd11cc00dd11cc00,0x1111000011110000,0x3333777722226666,0x3333777733337777,0xffffffffeeeeeeee,0xcccc8888cccc8888],
[0xffffaaaacccc8888,0x555533337777,0xffffffffcccccccc,0xfefefefe00000000,0xfefefefefefefefe,0xee00ee00ee00ee00,0x11ff11ff11ff11ff,0xeeeeaaaaeeeeaaaa,0x1111555511115555,0xffffaaaaeeeeaaaa,0x555511115555,0x3333333322222222,0xeee0eee0eee0eee0,0x111f111f111f111f,0xfff0fff0fff0fff0,0x111111111f1f1f1f],
[0x3333333330303030,0x1111111110101010,0xeeeeeeeeee00ee00,0x1111111111ff11ff,0x3030303030303030,0x3333333300000000,0xf1f1f1f1f1f1f1f1,0xff11ff11ff11ff11,0x1111111100000000,0xffffffff11111111,0xff11aa00ff11aa00,0xffffffffaaaaaaaa,0xf0f00000f0f00000,0xff000000ff000000,0xeeee0000eeee0000,0x3333000033330000],
[0xfcf0fcf0fcf0fcf0,0x30f030f030f030f0,0xeeeeeeeecc00cc00,0xffffffffcc00cc00,0xffaaaaaaffaaaaaa,0x55555500555555,0xffffff00ffffff,0xaaeeaaeeaaeeaaee,0x33ff33ff00000000,0xdd110000dd110000,0xffffccccffffcccc,0xfef0fef0fef0fef0,0x11ff11ff00000000,0xffffeeeeffffeeee,0x1111ffff1111ffff,0x333f333f333f333f],
[0xccc0ccc0ccc0ccc0,0xfafaaaaafafaaaaa,0xfffff0f0fffff0f0,0xff00ff00f000f000,0xbabababababababa,0xf3f3f3f3f3f3f3f3,0xff33ff33ff33ff33,0xffff3333ffff3333,0xbbbbbbbbaaaaaaaa,0xffff1111ffff1111,0x3232323232323232,0xeecceecceecceecc,0x1133113311331133,0x3377337733773377,0xcc88cc88cc88cc88,0x1155115500000000],
[0x1155115511551155,0xeeaaeeaaeeaaeeaa,0xfcf0a8a0fcf0a8a0,0xfffffafafffffafa,0xff00fa00ff00fa00,0x3333323233333232,0x2222222222222222,0xffffeeeecccccccc,0x111133333333,0xff55ff00000000,0xfc00fc00fc00fc00,0xfffffffffc00fc00,0xbbbbbbbbbbbbbbbb,0x3300330033003300,0xfefafefafefafefa,0x1050105010501050],
[0xfefaaaaafefaaaaa,0xfcf00000fcf00000,0xfffffffffcf0fcf0,0xffffcc00ffffcc00,0xfcf0cc00fcf0cc00,0x33ff33ff33003300,0xf3fff3fff0f0f0f0,0x33ff000033ff0000,0xff00cc00ff00cc00,0xff33ff00ff33ff,0xff00ff00cc00cc00,0x3232222232322222,0xfcfcccccfcfccccc,0xffeeeeeeffeeeeee,0x11111100111111,0x44444400444444],
[0x55555500000000,0xffccccccffcccccc,0x33333300333333,0xf300f300f300f300,0xbbbbaaaabbbbaaaa,0xff003300ff003300,0xf3f3f3f3f0f0f0f0]
]
def headers : Blocks Nat := [
[0x5040302070106727,0x5040302070108728,0x504030207010009818,0x50403020700090a818,0x50403020700090b818,0x5040302070c09717,0x50403020700090d818,0x50403020700090e818,0x50403020700090f818,0x5040302070009728,0x50403020100090a818,0x5040302070100090d918,0x504030207010009828,0x50403020701000a818,0x504030201000a0b818,0x504030201000a0d818],
[0x504030201000a0e818,0x504030201000a0f818,0x504030201000a728,0x504030207010c0a817,0x50403020701000a0d918,0x50403020701000a828,0x504030701000b728,0x50403020701000b828,0x50207010c0d0e717,0x5040207010c0d727,0x5020701000d0e718,0x504020701000d0e818,0x504020701000d728,0x504030207010c727,0x503020701000d0e818,0x50403020701000d0e918],
[0x50403020701000d828,0x503020701000e728,0x50403020701000e828,0x403020701000f728,0x50403020701000f828,0x5040302070100738,0x5040302011008728,0x50403020100110b818,0x503020100110e718,0x50403020100110e818,0x50403020100110f818,0x5040302010011728,0x50403021000090b818,0x50403021000090e818,0x5040302100009728,0x504030110000b728],
[0x50403020110000b828,0x5020110000d0e718,0x504020110000d0e818,0x504020110000d728,0x503020110000e728,0x50403020110000e828,0x403020110000f728,0x50403020110000f828,0x5040302011000738,0x5040302010806728,0x50403020108629,0x504030201000609818,0x504020100060d718,0x5040302010006728,0x504030201000a718,0x504030201000809819],
[0x50403020100080d819,0x5040302010008729,0x5040302070009718,0x5040302010009719,0x504030200090b719,0x504030200090e719,0x50403020009629,0x50403020100090b819,0x5040302010011718,0x5040302010c0009818,0x50403020100090d819,0x50403020100090e819,0x50403020100090f819,0x5040302010009729,0x5040301000b629,0x504030201000b729],
[0x502010c000d0e718,0x50402010c000d728,0x50201000d0e619,0x5040201000d0e719,0x5040201000d629,0x5040302010c00728,0x5030201000d0e719,0x504030201000d0e819,0x504030201000d729,0x5030201000e629,0x504030201000e729,0x4030201000f629,0x504030201000f729,0x50403020100639,0x5130312020709717,0x513031202010a717],
[0x5130312020701727,0x504031202070009818,0x50403120201000a818,0x504031202070100828,0x5040302071409718,0x504030207011409818,0x50403020701140a818,0x5040302070114728,0x5131602070115716,0x5131617020701726,0x5131603020718716,0x5131603020709717,0x513160302010a717,0x51316030207010a817,0x5131603020701727,0x513041603020709817],
[0x51304160302010a817,0x513041603020701827,0x504160302070009818,0x50416030207010009918,0x50416030201000a818,0x5041603020701000a918,0x504160302070100828,0x5130319020709717,0x513031902010a717,0x5130319020701727,0x1b131a0711514,0x1b131a100a514,0x1b131a0710524,0x513031a0711615,0x513031a100a615,0x513031a0710625],
[0x1b1302071c11615,0x1b13021c100a615,0x1b1302071c10625,0x5130302071c11716,0x51303021c100a716,0x5130302071c10726,0x51303021d0711716,0x51303021d0710726,0x51303021e10625,0x5130302071f615,0x20051303020711716,0x20051303020710726,0x52117020711615,0x52102071015615,0x52117020710625,0x51317020722615],
[0x51317020711616,0x51317020723615,0x513170207100a716,0x51302071015616,0x51317020710626,0x1b1321020711615,0x1b1321020710625,0x524020711515,0x502071025515,0x52402071025615,0x524020710525,0x51324020711615,0x51302071025615,0x51324020710625,0x1b0513020722615,0x1b0513020726615],
[0x1b0513020711616,0x1b0513020723615,0x1b05130207100a716,0x1b0513020710626,0x5132103020711716,0x5132103020710726,0x51303020722616,0x51303020726616,0x51303020711617,0x50302072327615,0x51303020723616,0x513030207230a716,0x51303020728615,0x5130302071029716,0x5130302072a615,0x513030207102b716],
[0x513030207100a717,0x51303020710627,0x5130302072c615,0x2e05130302072d716,0x2e05130302072f726,0x5130302072d617,0x5130302072f627,0x5133003020709716,0x513300302010a716,0x5130302070131716,0x5133003020701726,0x32051303020709717,0x3205130302010a717,0x32051303020701727,0x130333020709616,0x13033302010a616],
[0x130333020701626,0x5130334020709717,0x513033402010a717,0x5130334020701727,0x1b13021c3509615,0x1b13021c0136615,0x1b13021c3501625,0x51303021c3509716,0x51303021c0136716,0x51303021c3501726,0x1b051302073509716,0x1b051302070136716,0x1b05130235010a716,0x1b051302073501726,0x5130302073509717,0x5130302070136717],
[0x513030235010a717,0x51303020735010a817,0x5130302073501727,0x50302073718616,0x5130302073709717,0x5130302070138717,0x513030207370138817,0x513030237010a717,0x51303020737010a817,0x5130302073701727,0x1b13031a0709615,0x1b13031a010a615,0x1b13031a0701625,0x513031a0709616,0x513031a010a616,0x513031a0701626],
[0x1b130302071c09716,0x1b1303021c010a716,0x1b130302071c01726,0x5130302071c09717,0x51303021c010a717,0x5130302071c01727,0x5133903020709716,0x513390302010a716,0x513030207013a716,0x5133903020701726,0x5130302073b616,0x2e051303020709717,0x2e05130302010a717,0x2e051303020701727,0x5130302073c09716,0x513030207013d716],
[0x51303023c010a716,0x5130302073c01726,0x5133e03020709717,0x5133e0302010a717,0x5133e030207010a817,0x5133e03020701727,0x51303021d0709717,0x51303021d010a717,0x51303021d0701727,0x51303021e0109716,0x5130302013f616,0x51303021e01626,0x5130302071e09716,0x513030207013f716,0x51303021e010a716,0x5130302071e01726],
[0x51303020740616,0x20051303020709717,0x2005130302070109817,0x51303020141616,0x2005130302010a717,0x200513030207010a817,0x20051303020701727,0x1b2117020709615,0x1b211702010a615,0x1b2102070115615,0x1b2117020701625,0x1b0517020718615,0x1b051317020709716,0x1b05131702010a716,0x1b051302070115716,0x1b051317020701726],
[0x5210317020709716,0x521031702010a716,0x5210302070115716,0x5210317020701726,0x50317020718616,0x5130317020709717,0x513031702010a717,0x51303170207010a817,0x5130302070115717,0x5130317020701727,0x51303024209616,0x51303020143616,0x5130302420143716,0x51303024201626,0x5130302074209716,0x5130302070143716],
[0x513030242010a716,0x5130302074201726,0x1b132103020709716,0x1b13210302010a716,0x1b132103020701726,0x52403020709616,0x5240302010a616,0x50302070125616,0x5240302070125716,0x52403020701626,0x5132403020709716,0x513240302010a716,0x5130302070125716,0x5132403020701726,0x1b051303020718716,0x1b051303020709717],
[0x1b05130302010a717,0x1b0513030207010a817,0x1b051303020701727,0x5132103020709717,0x513210302010a717,0x5132103020701727,0x5130302070944717,0x51303020718617,0x5130302070918717,0x5130302070945717,0x51303020709618,0x5130302070144717,0x5130302070118717,0x5130302070109718,0x5130302010a29717,0x513034602010a717],
[0x513470302010a717,0x5130302010a2b717,0x5130302010a48717,0x4905130302010a717,0x5130302010a618,0x5130302070129717,0x54a030207010a716,0x51347030207010a817,0x513030207012b717,0x513030207010a718,0x51303020701628,0x4b051303020709717,0x4b05130302010a717,0x4b051303020701727,0x513030207002d717,0x5130302072f00727],
[0x513030207370009817,0x513030207010038817,0x51303023701000a817,0x513030207370100827,0x5133e0302070009817,0x5133e030201000a817,0x5133e0302070100827,0x2005130302070009817,0x200513030201000a817,0x2005130302070100827,0x513031702070009817,0x51303170201000a817,0x513030207010015817,0x513031702070100827,0x5130302420009716,0x5130302010043716],
[0x5130302420100726,0x1b05130302070009817,0x1b0513030201000a817,0x1b05130302070100827,0x5130302070018717,0x5130302070009718,0x513030207010009818,0x54a030201000a716,0x51347030201000a817,0x513030201000a718,0x51303020701000a818,0x5130302070100728,0x51303024c0711716,0x51303024c0710726,0x5134d020711616,0x5134d020710626],
[0x1b051304020711716,0x1b051304020710726,0x5130403020722716,0x5130403020711717,0x5130403020723716,0x51304030207100a817,0x5130403020710727,0x5130302074e09717,0x51303024e010a717,0x5130302074e01727,0x51303024c0709717,0x51303024c010a717,0x51303024c0701727,0x513034d020709717,0x513034d02010a717,0x513034d020701727],
[0x1b050417020709716,0x1b050402070115716,0x1b050417020701726,0x5040317020709717,0x50403170207010a817,0x5040302070115717,0x5040317020701727,0x1b05130403020709817,0x1b0513040302010a817,0x1b05130403020701827,0x513030207094f717,0x5130403020709718,0x513030207014f717,0x513040302070109818,0x513040302010a718,0x51304030207010a818],
[0x5130403020701728,0x4b05130403020709817,0x4b0513040302010a817,0x4b05130403020701827,0x5130302074e0009817,0x51303024e01000a817,0x5130302074e0100827,0x513034d02070009817,0x513034d0201000a817,0x513034d02070100827,0x504031702070009817,0x50403170201000a817,0x504030207010015817,0x504031702070100827,0x5040302070018717,0x513040302070009818],
[0x51304030207010009918,0x51304030201000a818,0x5130403020701000a918,0x513040302070100828,0x504030207003b717,0x4b05040302070009818,0x4b0504030201000a818,0x4b05040302070100828,0x504031902070009818,0x50403190201000a818,0x504031902070100828,0x1b050450070011716,0x1b050450071000726,0x50403500022616,0x5040350070022716,0x5040350070051716],
[0x5040350070011717,0x5040350072300716,0x50403500710000a817,0x5040350071000727,0x5040350020022716,0x504035002070011817,0x504035002071000827,0x53040302520011716,0x53040302521000726,0x53040302070022716,0x53040302070011717,0x53040302072300716,0x530403020710000a817,0x53040302071000727,0x5305040302070011817,0x5305040302071000827],
[0x1b041a070011615,0x1b041a10000a615,0x1b041a071000625,0x504031a070011716,0x504031a10000a716,0x504031a071000726,0x1b0402071c0011716,0x1b04021c10000a716,0x1b0402071c1000726,0x5040302071c0011817,0x50403021c10000a817,0x5040302071c1000827,0x50403024c070011817,0x50403024c071000827,0x50403021e1000726,0x504030207001f716],
[0x2005040302070011817,0x2005040302071000827,0x50454020711616,0x50402071055616,0x50454020710626,0x5044d02070011717,0x5040207100056717,0x5044d02071000727,0x1b050402070022716,0x1b050402070011717,0x1b05040207100011817,0x1b050402072300716,0x1b0504020710000a817,0x1b050402071000727,0x5040302075722716,0x5040302070022717],
[0x504030207001122817,0x40307005851616,0x5040307001151717,0x4030207005851716,0x504030207001151817,0x4030207001158717,0x504030207001158817,0x5040302070011718,0x5040302100022717,0x504030207100022817,0x5040307100051717,0x504030207100051817,0x504030207100011818,0x5030207235900716,0x5040302072300717,0x50403020723000a817],
[0x504030207231000817,0x5040302072800716,0x504030207100029817,0x5040302072a00716,0x50403020710002b817,0x50403020710000a818,0x5040302071000728,0x5040350070044716,0x5040350070009717,0x504035001000a717,0x50403500701000a817,0x5040350070100727,0x504035002070009817,0x50403500201000a817,0x504035002070100827,0x1b05040207010011817],
[0x1b05040207100009817,0x1b0504020110000a817,0x1b05040207011000827,0x5040302010022717,0x504030207010022817,0x504030207010011818,0x504030207100044817,0x50403020710004f817,0x504030207100009818,0x5030223590100716,0x5040302230100717,0x50403022301000a817,0x50403020110000a818,0x504030207230100817,0x5040302070110000a918,0x504030207011000828],
[0x55a040302070009818,0x55a04030201000a818,0x55a040302070100828,0x3205040302070009818,0x320504030201000a818,0x3205040302070100828,0x4033302070009717,0x403330201000a717,0x4033302070100727,0x504033402070009818,0x50403340201000a818,0x504033402070100828,0x504035b02010036817,0x504035b02350100827,0x504030235010009818,0x50403020100365c817],
[0x5040302010036718,0x504030235010036818,0x5040302350100728,0x504035b02070009817,0x504035b0201000a817,0x504035b02070100827,0x504031a350009716,0x504031a010036716,0x504031a350100726,0x1b04021c350009716,0x1b04021c010036716,0x1b04021c350100726,0x50403021c350009817,0x50403021c010036817,0x50403021c350100827,0x1b05040207350009817],
[0x1b05040207010036817,0x1b0504023501000a817,0x1b05040207350100827,0x504030207350009818,0x50403020735010009918,0x504030207010036818,0x50403020735010036918,0x50403023501000a818,0x5040302073501000a918,0x504030207350100828,0x55d03024e0009717,0x55d03024e0100727,0x5040302074e0009818,0x50403020701005e818,0x50403024e01000a818,0x5040302074e0100828],
[0x55d040302070009818,0x55d04030201000a818,0x55d040302070100828,0x1b04031a070009716,0x1b04031a01000a716,0x1b04031a070100726,0x504031a070009717,0x504031a01000a717,0x504031a070100727,0x504031a02070009817,0x504031a0201000a817,0x504031a02070100827,0x2e0403021c0100727,0x1b040302071c0009817,0x1b0403021c01000a817,0x1b040302071c0100827],
[0x5040302071c0009818,0x50403021c01000a818,0x5040302071c0100828,0x2e05040302070009818,0x2e0504030201000a818,0x2e05040302070100828,0x504030207005f717,0x50403020760000a817,0x5040302076000727,0x504030201003d717,0x50403023c0100727,0x5040302073c0009817,0x50403020701003d817,0x50403023c01000a817,0x5040302073c0100827,0x5043e0302070009818],
[0x5043e030201000a818,0x5043e03020701000a918,0x5043e0302070100828,0x5040361020709717,0x504036102010a717,0x5040361020701727,0x50403024c070009818,0x50403024c01000a818,0x50403024c070100828,0x562040302070009818,0x56204030201000a818,0x562040302070100828,0x50403021e010009817,0x504030201003f717,0x50403021e0100727,0x5040302071e0009817],
[0x50403020701003f817,0x50403021e01000a817,0x5040302071e0100827,0x504036302070009817,0x50403630201000a817,0x504036302070100827,0x5040302070040717,0x2005040302070009818,0x200504030207010009918,0x5040302010041717,0x200504030201000a818,0x20050403020701000a918,0x2005040302070100828,0x5045403020709717,0x504540302010a717,0x5040302070155717],
[0x504540302070155817,0x5045403020701727,0x504540302070009817,0x50454030201000a817,0x504030207010055817,0x504540302070100827,0x504034d02070009818,0x504034d0201000a818,0x504030207010056818,0x504034d02070100828,0x5040302420009717,0x5040302010043717,0x504030242010043817,0x5040302420100727,0x504030207420009817,0x504030207010043817],
[0x50403024201000a817,0x504030207420100827,0x1b05040302070009818,0x1b0504030207010009918,0x1b0504030201000a818,0x1b050403020701000a918,0x1b05040302070100828,0x5040302076409717,0x504030207000944818,0x504036502070009818,0x504660302070009818,0x50403020700094f818,0x567040302070009818,0x5040302076809717,0x504030207000945818,0x5040302070009719],
[0x504030207010044818,0x50403020701004f818,0x504030207010009819,0x504030201640a717,0x504030201000a29818,0x50403460201000a818,0x50447030201000a818,0x569030201002b717,0x504030201000a2b818,0x56904030201000a818,0x504030201000a48818,0x490504030201000a818,0x504030201000a719,0x504030207010029818,0x5044703020701000a918,0x50403020701002b818],
[0x50403020701000a819,0x5040302070100729,0x50416031202010009918,0x504160312020100828,0x513031202010009818,0x5130312020100728,0x504031202010011818,0x504031202011000828,0x504030201006a718,0x50403020100096a818,0x504031202010009819,0x5040312020100729,0x50403026b0009718,0x50403026b010009818,0x504030201006c718,0x50403026b01006c818],
[0x50403026b0100728,0x504030201001409819,0x5040302010014729,0x5131602010015717,0x5131617020100727,0x513160302010018817,0x513160302010009818,0x5131603020100728,0x504160302010018817,0x51304160302010009918,0x513041603020100828,0x504160319020009818,0x50416031902010009918,0x504160319020100828,0x5041602010011718,0x5041602011000728],
[0x504030201006d718,0x5040302016e00728,0x55a041603020009818,0x55a04160302010009918,0x55a041603020100828,0x504160302010009819,0x5041603020100729,0x4b132103020100727,0x513030201003b717,0x4b05130302010009818,0x4b051303020100728,0x5133e03190009717,0x5133e03190100727,0x20051303190009717,0x20051303190100727,0x5130319020009718],
[0x513031902010009818,0x5130319020100728,0x513030201706f716,0x51303020170617,0x5130302710170717,0x51303027101627,0x50350720100626,0x51303500100627,0x5130350020100727,0x51303021d010011817,0x51303021d011000827,0x513030201001f716,0x2005130302010011817,0x2005130302011000827,0x5211702010011716,0x5210201100015716],
[0x5211702011000726,0x5131702010011717,0x5130201100015717,0x5131702011000727,0x1b132102010011716,0x1b132102011000726,0x52402010011616,0x50201100025616,0x5240201100025716,0x52402011000626,0x5132402010011716,0x5130201100025716,0x5132402011000726,0x1b051302010026716,0x1b051302010011717,0x1b051302011000727],
[0x513210302010011817,0x513210302011000827,0x5130302010026717,0x5130302010011718,0x5130302011000728,0x503021d01002d717,0x503021d012f00727,0x51303021d01002d817,0x51303021d012f00827,0x200513030201002d817,0x2005130302012f00827,0x513030201002d718,0x5130302012f00728,0x55d0317020009717,0x55d0302010015717,0x55d0317020100727],
[0x55d1303020009718,0x55d130302010009818,0x55d1303020100728,0x513300302010009817,0x5130302010031717,0x5133003020100727,0x3205130302010009818,0x32051303020100728,0x5133e0302010009818,0x5133e03020100728,0x51303021d010009818,0x51303021d0100728,0x2005731303010009817,0x20057313030100727,0x5130374020100727,0x5130302010075717],
[0x573130302010009818,0x5731303020100728,0x20210302010015716,0x20210317020100726,0x2005130302010015817,0x2005130317020100827,0x5130363020100727,0x2013210302010009817,0x20132103020100727,0x2005130302010976817,0x2005130302010018817,0x5130302010040717,0x2005130302010009818,0x20051303020100728,0x1b211702010009716,0x1b2102010015616],
[0x1b211702010015716,0x1b2117020100626,0x1b051702010018716,0x1b05131702010009817,0x1b051302010015717,0x1b05131702010015817,0x1b051317020100727,0x5770317020009716,0x5770302010015716,0x5031702010078716,0x5770317020100726,0x521031702010009817,0x5210302010015717,0x521031702010015817,0x5210317020100727,0x513210302010015817],
[0x513210317020100827,0x5031702010018717,0x513031702010009818,0x513030201001579817,0x5130302010015718,0x513031702010015818,0x5130317020100728,0x1b13210302010009817,0x1b132103020100727,0x5240302010009717,0x50302010025617,0x5240302010025717,0x52403020100627,0x513240302010009817,0x5130302010025717,0x5132403020100727],
[0x1b05130302010018817,0x1b05130302010009818,0x1b051303020100728,0x5771303020009717,0x5130302010078717,0x5771303020100727,0x513210302010009818,0x5132103020100728,0x5130302011876717,0x5130302014576717,0x5130302010976718,0x5130302010044718,0x513030201000944818,0x5130302010018718,0x513030201000918818,0x513030201000945818],
[0x5130302010009719,0x51303020100629,0x4b0513040302010009918,0x4b05130403020100828,0x51303024c010011817,0x51303024c011000827,0x5134d02010011717,0x5134d02011000727,0x1b050402010026716,0x1b05130402010011817,0x1b05130402011000827,0x5040302010026717,0x513040302010011818,0x513040302011000828,0x55a0317020009717,0x55a0302010015717],
[0x55a0317020100727,0x55a1303020009718,0x55a130302010009818,0x55a1303020100728,0x200504030201002d817,0x2005040302012f00827,0x504030201002d718,0x5040302012f00728,0x51303024c01002d817,0x51303024c012f00827,0x51304030201002d818,0x513040302012f00828,0x51303024c010009818,0x51303024c0100728,0x562130302010009818,0x5621303020100728],
[0x200513040302010009918,0x2005130403020100828,0x5034d02010018717,0x513034d02010009818,0x513034d020100728,0x1b05041702010009817,0x1b050402010015717,0x1b05041702010015817,0x1b050417020100727,0x504031702010009818,0x504030201001579817,0x5040302010015718,0x504031702010015818,0x5040317020100728,0x521040302010015817,0x521040317020100827],
[0x513040302010015818,0x513040317020100828,0x1b0513040302010009918,0x1b05130403020100828,0x51321040302010009918,0x513210403020100828,0x5130302014f76717,0x513040302010976818,0x513030201004f718,0x51303020100094f818,0x5040302010018718,0x504030201000918818,0x513040302010018818,0x51304030201000945918,0x513040302010009819,0x5130403020100729],
[0x504030201003b718,0x50403020100093b818,0x4b05040302010009819,0x4b050403020100729,0x504031901001f716,0x2005040319010011817,0x2005040319100009817,0x2005040319011000827,0x504031902010011818,0x504031902100009818,0x504031902011000828,0x5043e03190009718,0x5043e03190100728,0x20050403190009718,0x2005040319010009818,0x20050403190100728],
[0x7b047a02010009717,0x7b047a020100627,0x5047a02010009718,0x5047a020100628,0x7b04037a020100727,0x504037a02010009818,0x504037a020100728,0x5040319027c0009818,0x50403190200097d818,0x504660319020009818,0x5040319020009719,0x504031902010009819,0x5040319020100729,0x504037e02010070817,0x504037e02710100827,0x50403024c010070817],
[0x50403024c710100827,0x2005040302010070817,0x2005040302710100827,0x504030271010044817,0x50403027101004f817,0x504030271010009818,0x50403020100707f817,0x50403020100706f817,0x5040302010070718,0x50403027101007f817,0x504030271010070818,0x5040302710100728,0x5040350010070717,0x5040350710100727,0x504035002010070817,0x504035002710100827],
[0x53040302010070717,0x53040302710100727,0x5305040302010070817,0x5305040302710100827,0x1b05040271010011817,0x1b05040201100070817,0x1b05040271011000827,0x5040371010051717,0x504030271010051817,0x504030271010011818,0x504030201100070818,0x504030271011000828,0x50380500100626,0x50350810100627,0x5040350010044717,0x5040350010009718],
[0x50403500100628,0x530403500100627,0x7b0450010011616,0x7b0450011000626,0x504507a010011717,0x504507a011000727,0x504035001001f716,0x8205040350010011817,0x8205040350011000827,0x1b050450010011717,0x1b050450011000727,0x5040350010051717,0x5040350010011718,0x5040350011000728,0x504035002010009818,0x5040350020100728],
[0x2005040350010011817,0x2005040350011000827,0x504507a02010011817,0x504507a02011000827,0x504035002010011818,0x504035002011000828,0x583040302010009818,0x5830403020100728,0x1b05830402010011817,0x1b05830402011000827,0x583040302010011818,0x583040302011000828,0x53040302010011718,0x53040302011000728,0x5305040302010011818,0x5305040302011000828],
[0x55a040302010011818,0x55a040302100009818,0x55a040302011000828,0x3205040302010011818,0x3205040302011000828,0x5040384020100727,0x50403024c010011818,0x50403024c011000828,0x562040302010011818,0x562040302011000828,0x5046302010011717,0x5046302011000727,0x4030201001f58716,0x2004030201001158817,0x504030201001f717,0x50403020100111f817],
[0x2005040302010011818,0x50403020110001f817,0x200504030201100011918,0x504030201100040817,0x200504030201100009918,0x2005040302011000828,0x5045402010011717,0x5040201100055717,0x5045402011000727,0x5044d02010011718,0x5040201100056718,0x5044d02011000728,0x504034d02010011818,0x504030201100056818,0x504034d02011000828,0x5040201001185717],
[0x1b050402010011718,0x5040201100085717,0x1b05040201100011818,0x1b05040201100009818,0x1b050402011000728,0x40301001f5851716,0x40301005851617,0x5040301005851717,0x5040301001151718,0x4038601005851716,0x4030201005851717,0x504030201001151818,0x504030201001187818,0x403860201001158817,0x4030201001158718,0x504038602010011817],
[0x504030201001158818,0x5040302010011719,0x5040301100051718,0x504030201100051818,0x504030201100087818,0x504030201100011819,0x504030201100044818,0x50403020110004f818,0x504030201100009819,0x5040302011000729,0x55a5403020009717,0x55a540302010009817,0x55a0302010055717,0x55a5403020100727,0x55a034d020009718,0x55a034d02010009818],
[0x55a034d020100728,0x5048802010009718,0x50402010089618,0x5048802010089718,0x50488020100628,0x504038802010009818,0x5040302010089718,0x504038802010089818,0x5040388020100728,0x55a04030200097d818,0x55a046603020009818,0x55a0403020009719,0x55a040302010009819,0x55a0403020100729,0x504038a020100728,0x3205040302010009819],
[0x32050403020100729,0x504030201005f718,0x5040302016000728,0x5043e0302010009819,0x5043e03020100729,0x504030201008b717,0x504036102010009818,0x5040361020100728,0x504038c020009718,0x504038c02010009818,0x504038c020100728,0x50403024c010009819,0x50403024c0100729,0x562040302010009819,0x5620403020100729,0x504036302010009818],
[0x5040363020100728,0x200504030201000976918,0x2005040302017c0009918,0x200567040302010009918,0x2004030201000945818,0x5040302010040718,0x504030201000940818,0x2005040302010009819,0x20050403020100729,0x5048d5403020009817,0x5048d0302010055817,0x50454030201008e817,0x5048d5403020100827,0x504540302010009818,0x50403020100558f817,0x504030201005590817],
[0x5040302010055718,0x504540302010055818,0x5045403020100728,0x5049103020009718,0x504910302010009818,0x5040302010092718,0x504910302010092818,0x5049103020100728,0x504034d02010009819,0x5040302010056719,0x504034d020100729,0x1b0504030201000976918,0x1b05040302010009819,0x1b050403020100729,0x504660302010076818,0x504030201004f76818],
[0x504030201004576818,0x504030201000976819,0x5040302017c0044818,0x5040302017c004f818,0x5040302017c0009819,0x5040302010044719,0x504030201640009818,0x504030201000944819,0x504039302010009818,0x504036502010009819,0x50403020100097d819,0x504660302010009819,0x504030201004f719,0x504030201940009818,0x50403020100094f819,0x504039502010009818],
[0x567040302010009819,0x504030201680009818,0x504039602010009818,0x504030201000945819,0x504030201000971a,0x5040302010062a]
]
def drops : Blocks Nat := [
[0xff5d04,0x78e3c6,0x78e3c5,0x68a004,0x78e3c4,0x78e3cd,0xbe4d14,0xfb5d14,0x7dd704,0xfb6d04,0x78e3c7,0xd1470c,0xfb6d14,0xfdd704,0x704,4],
[0xd04,0x3c6,0x70c20a,0xd24822,0xf2ca0a,0x65d704,0x24a086,0x3c4,0xff6d04,0x3c608a,0x24a,0x3ce796,0xff5d14,0xaeaeb2,0xbee796,0x3c7],
[0x4a,0x3c60a2,0xfb6d24,0xff5d24,0x269ae2,0x3c70e2,0x714d24,0x7964a2,0xd24821,0x71d786,0x7dd70c,0x2ca,0xffd704,0x7dd786,0x3c5,0xae1045],
[0x2ca086,0xae30c5,0xae9245,0xef1445,0xffd70c,0x7dd714,0xffd714,0x3cd24a,0x8a,0x3c5061,0x3c70e1,0x3cd261,0x7d5461,0xffdd04,0x8a20c,0x2ca20c],
[0x2ca004,0x3cc714,0x3ce79d,0x3cd,0xffdf0c,0xae1004,0x3ce794,0x79d70c,0xf36d04,0x3ce714,0xbcc714,0xf36d14,0x714,0x20a,0xfdd714,0xf2c822],
[0xf24822,0x704022,0x70c3c7,0xf35d04,0x68a,0xfae3c7,0xfae3cd,0xf2c20a,0x20a086,0xd0400a,0xf0c20a,0xa2aeb2,10,0xfdd70c,0xbe7d04,0xbe5d04],
[0x3c70c6,0x44,0xae1044,0x3cd704,0x3cd70c,0x3cd714,0x3ce2ca,0x24c20a,0xfb5d04,0x7dd785,0xf2ca21,0x3c70ca,0xca004,0xca,0xf25d04,0x79d714],
[0x79d704,0x7d7786,0x7d5704,0x3c70c5,0x3cd2ca,0x2ca084,0xf2ca22,0x70400a,0x70c222,0x3d4,0xbe5704,0xbe4822,0x2c4,0xbeed04,0xbed704,0x24a004],
[0xbed3c5,0xbe5d24,0xf2924a,0x705,0x3cd705,0xd0570c,0xae3d04,0xae1d04,0xf0d704,0x3c72ca,0x70c204,0x204,0x2ca204,0x714404,0x714045,0x714061],
[0x2ca0a2,0xd24804,0x714c21,0xf2cd04,0xae3,0xbe73c6,0xbe73c5,0xf2c704,0xbe924a,0xbcd704,0xae924a,0xae3c21,0x714405,0xbe5c21,0xbedd04,0x714421],
[0x3cd786,0x79648a,0x70d3c6,0x3dd704,0xbdd704,0x78d704,0xf9d704,0xfbd704,0xfb5d24,0x7cd704,0xbee3c6,0xbee3c5,0xeb6704,0x2ca694,0x6dd704,0x6dd70c],
[0xeb6d04,0x684,0xef5d04,0xaeaa22,0x2c5,0x6dd714,0x7b6d04,0x7f5d04,0x7f5d24,0x7b2704,0xeb2d04,0xfb6704,0x795704,0x3c5714,0x795714,0xd14704],
[0x67268a,0xff5704,0x2c6,0xefd704,0x6dd686,0xbe4821,0x7dd3c5,0xffd786,0xae9244,0x244,0x78e704,0x3ce704,0x7b2d04,0xef1d04,0xef9704,0x796d04],
[0x7d5d24,0x3ce68a,0x404,0xef1404,0x79d705,0x7d73c6,0x7d73c5,0xbe6d04,0xbecd04,0x70c3c6,0xff7d04,0x7cd3c6,0xf2c3c6,0xf1d704,0x70c3c5,0x784],
[0x7dd784,0x3c5704,0x3c7786,0x7d570c,0x7d5714,0xe208a,0x7860a2,0x70c206,0x2c7,0x24d704,0x2cd704,0x2cd70c,0x2cd714,0xd24806,0xbf6d04,0x822],
[0xd24832,0xf2aeb2,0xfa6d04,0x71440a,0x70c,0xeb2c04,0xae3c04,0xe2ca0a,0xc04,0x804,0xd0c704,0xd0c,0xd2480a,0xae9,0xbedf04,0xbe5d06],
[0xbed3c6,0xd14,0x3dd70c,0x3dd714,0xffdf04,0x7dd70d,0x84,0xedd704,0x70c822,0x714786,0x71468a,0x7fd704,0xae9a22,0x6b6d04,0x6f5d24,0x6b6704],
[0xd14705,0xbc608a,0x796704,0x3d5704,0x3dd705,0xffdf2c,0x7d72ca,0xae32ca,0x7d5706,0x7dd706,0x7dd705,0x7dd3c6,0xae1822,0x3cc20a,0x786]
]
def priceIndices : List Nat := [0,1,2,4,5,9,11,23,33,34,35,36,37,38,43,55,58,63,72,73,81,86,96,98,101,103,124,133,141,144,158,160,164,192,218,226,239,249,250,251,253,255,258,261,262,267,268,269,270,271,272,273,279,292,296,305,306,310,314,316,318,321,323,326,327,328,329,332,334,342,346,349,354,355,357,359,364,366,371,372,373,374,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419]
def prices : List (Nat × Nat) := priceIndices.map domain
def descriptors : Blocks Nat := [
[0x27,0x407c59,0x11,0x15,0x19,5,0x34,0x46,0x4e,0x2f,0x3c,0x407c49,0x14,0x617c4e,0x2d,0x29],
[0x60fc2d,4,0x56,0x3a,0x59,0x49,0x1c,0x5d,0x5c,0x51001c,0x518046,0x2c,0x518049,0x39,0x60,0x53],
[0x1e,0x3e,0x37,0x58,0x4d,0x407c3a,0x5f,0x63,0x31,0x67,0x52,0x707c52,0x428407c56,0x1a,1,0x25],
[0x407c48,0x407c1c,0x517c4d,2,0x12,0x428407c68,0x417c5d,0x417c4d,0x2e,0x2a,0x60fc25,0x16,0x417c07,15,7,0x420407c37],
[0x50fc29,0x41051001c,0x18,0x430810518049,0x617c31,0x428d0fc2a,0x50fc2a,0x70fc27,0x52030fc27,0x428407c5e,0x617c25,0x10,0x428407c49,0x41fc5f,0x428407c66,0x17],
[0x42042a,0x420846,0x26,0x28,0x41fc4d,0x518427,10,0x420427,0x518031,0x620407c3b,0x24,0x628407c6b,9,0x41811804d,13,0x420410518068],
[0x418b07c3a,14,0x51804d,0x418015,0x407c37,0x410518066,0x410518049,0x518024,0x51804e,0x410518068,0x607c38,0x607c39,0x707c3a,0x407c3b,0x70fc2b,0x40fc25],
[0x50fc2c,0x13,0x61811804d,0x410027,8,0x41844e,0x30,0x407c62,12,0x407c5e,0x607c5f,0x607c61,0x707c25,0x45,0x520007c66,0x4b],
[0x35,0x51fc27,0x407c4b,0x407c6c,0x410048,0x51fc39,0x41844d,0x42044d,0x407c4c,3,0x407c66,0x420027,0x430f07c52,0x41041fc68,0x520860,0x2b],
[0x428860,0x407c68,0x407c6b,0x407c6d,0x71001c,0x54,0x41fc48,0x417c3a,0x41fc49,0x3d,0x48,0x518048,0x40fc5e,0x610048,0x55,0x40fc05],
[0x22,0x41fc68,0x3b,0x41803a,0x417c37,0x528017c37,0x61fc6b,0x41,0x428410049,0x1f,0x1b,0x51802e,0x40,0x41fc62,0x41fc4b,0x52001fc62],
[0x52001fc49,6,0x41fc5e,0x517c2a,0x620059,0x52001fc6c,0x41fc6c,0x41fc61,0x43,0x417c38,0x51801fc61,0x41fc66,0x41fc4a,0x42,0x44,0x520829],
[0x41fc6d,0x428707c5e,0x52911804d,0x617c3b,0x507c1c,0x428520461,0x41fc4c,0x52084d,0x1d,0x520859,0x41841c,0x23,0x20,0x5a,0x62,0x5b],
[0x71005b,0x41004b,0x510020,0x41005e,0x41003a,0x64,0x65,0x71805d,0x408118066,0x408118068,0x47,0x33,0x41844b,0x418118068,0x41003b,0x618118063],
[0x3f,0x430118063,0x21,0x4a,0x51805e,0x518063,0x51804c,0x518066,0x62011001c,0x518068,0x38,0x51806d,0x520038,0x50,0x630118063,0x5e],
[0x42005e,0x72005f,0x720061,11,0x518420,0x51,0x61,0x428052,0x41845a,0x68,0x520461,0x420461,0x4c,0x66,0x428452,0x42845e],
[0x520852,0x417c39,0,0x69,0x6a,0x428852,0x42885a,0x57,0x507c39,0x6b,0x6d,0x507c5f,0x707c5e,0x707c6d,0x510061,0x36],
[0x32,0x4f,0x718063,0x620052,0x6c]
]
def prepared : Blocks Ticket := prepare prices descriptors

def rb (c w : Nat) := ruleBlock 13 c w
def paidGrammar : Codebook := (3519,12,13,[rb 16 0x45822c03801c043821c24612309504a8084042023011802a01501a00d001e00f0120090032019000000001200901880c405602b,rb 16 0x6e1370803200901880b81380246e000adb7edbf09684b41400c403f80881940ca02f017810408204e027006e03705402a011408a,rb 16 0xc8004048000015b764012dc16df8119bb402e0950305ba203a00780e41400a0054048c10e08a6e1b75c26013003f81fc07a037,rb 16 0xe00dc000dc26e737a40480196f6011800c0096dfb718056dea0030018062dc0021005406edcd6f1375811412a0438079b94de1,rb 16 0x4c80301140006ee00adbd2dfa6dfb765b8004600c83040480a800480dc066033014370c01e03f6f7b760116ddc00637ac23c12a,rb 16 0x5400e801801e04c8228056e0100ab71c23603770480b9bd2df76ec8119b7edd400c8070012024042b70c0f207900a80e41520a9,rb 16 0x1737a9c18046043810805608b04500ddbd2dbf054006404800f0048001be4e080090019bb4e0a6e43721bf0dc0007810810e123,rb 16 0x7b715b88dc4000048c1320996ee37a805605e04382a1bdc0196dfb7f00480370048054138039019807807403a6e08054044022,rb 16 0x6e0b70401800c6fc37a416212300a803c05604604e00dc0020196dfb74c04803304380244262136e18281bbaddd0450108254130,rb 16 0x6fa80b8000003021372418802270137a01140a86e280cc24600f01580d0032dfb6dfb73810e03701200e80120066ee8071c30dd9,rb 16 0x6fab825bba0010210001b96de4096830441620b01580b803200605400dc10edcc012048c01208a095046dc9edc87118118104031,rb 16 0x9185ddb96dcb6e20000110e126e03701bace080e6372800c04204e022813203700c81e415000f043804804801500f0025bb6ddb,rb 16 0x1204a80120a87263764042e1d054381c24611404e00e9b8002e009010800001c6f0382000c037014006410e024004803dbf0dda,rb 16 0xc803c10e033012370801201c015b6fdc84de571b37e802a03f00f3974228114010801806e03a00001e413800f6ee806410e099,rb 16 0x6f6b708018037043884db8200000cb96c04800104e0024074e5201737dc254dff703381800cddd6eab77013812300a80dc150000,rb 16 0x6f3003c00c01501980dc13802a045021c00000c00cb70c1500240048004072039003003c036df96ee37ddba4dd20543741b92015,rb 16 0x45007807a03d6e080ddc7ee6a6ecb859cb0dc504e374810e00f000005408401901200a80660090200101cbce6e6ec37a1bf0e0b,rb 16 0x41011804200c029014800cdc1018b859b86de5091b72dbb2dc66ed821c138042019805400003c00cb8a1c8a02400480e8056082,rb 16 0x54021c4222116e038b8062df701583942a214e003003000003a0198264138019007809011400908f3865bb4dbf736ba8db8a02a,rb 16 0x900ddbcee060128094056e5f0198108000e2604e021c114015003006404807800600242ee0120b1376c246e1f6e2b95dc14046,rb 16 0x6ecb751c30dbf01eb8d5b880d90198139c4ce26015bbbc01e00004e05f403200c01237400120426e2003c104dd303501a809e04f,rb 16 0x6e4b7243502740bb85f4074163009003c01801504e0450246019000009001211b1100821c44e61045373c13201e6eab75415012a,rb 16 0x95372801e03701d021c236f1500637043c009c09180000320150210090012df96feb779b8adc50728395c64e7173437e9c42e29,rb 16 0x5d027008403770300e84c800c043805406c00000e0064048dde00485ddd321306e7b98dc36df76e43751b7e05e6e8381dbaa02e,rb 16 0x43b79c0000017098054114019012045013200900902a1bb60b16ffb7c401e17d6eeb7b9b9a1237550305bfce746ee36fc11411b,rb 16 0x123710012e246f93ae007e06c70ab7a40a20396f6b7b4054048054b83c1820c17088221ca2dc10060061bb607801bb81008400f,rb 16 0x734bc5004420b72337a4150e8d0548329bb2dfc015b8b5b7ee0f70db7a9c2adc06f1821c1880c100f00541380000950229c28019,rb 16 0x778376c2fae456e7b70406ee3500600a0074dcd00f02a1ca8dc004e0264054019012022801e009754b7edc44e1808a00e9c16123,rb 16 0x6fa01b00fe0196fd82a000c03a007803013811b019822804811e004848dd38ded6ed3859ca2deb6f73940024e340030001d6ede4,rb 16 0x3377c03c12300780641140b101b8090012e4770ab82c05604f786b72005ce4902100fdbcc0396e38001ce006f7083d65d2edc9,rb 16 0x1d02a0114dc200780540320246f73e6421c00971180b82a2ee973c37c4254e8e6ed0689b880a808f047818203a01fbe40066000,rb 16 0x6ed822806e0a87290091d1600977986003c01e0019838422809c70a3a6dbf0dc60030005bf6123000021c2a20c16dfbe9023c11b,rb 16 0x30090012e00025803c07eec40150049eaee276ebba11b9cddc04102a4000e967383acdc1c015063048dc78dc27550065b8203a,rb 16 0x6ed3b2801806c723382c02adf476980f00b405a6fc38a5f1ee1075737780660a076fbf2df94fc900f370400001f70f02a0114e1c,rb 16 0x6f58055c2ae170bdb729c5c0ba09684c1c26e266f03a1000c01c7d03f5c06600f72582a0114e506f6809000000974380ac084087,rb 16 0x6f605d400c0a87803895c42e1700e3a6c114e370003ce404800900f00ddb82dfe04382ade20ec104c846dc6cdf770db6fc254df1,rb 16 0x710b82824600100e046841cfff0453818054024004b905cd6ebb0f0084c3f61c801bb85010e00c6e0b7e5c56eda093048deda040,rb 16 0x6e13778018019000800401ee806e18071c1a08a01980900de0096e9b74dc6cdd90063b75b80e7a74a3f11b84e26003801c01e0a8,rb 16 0x1ebab405403a01cb815e150236e23709bbcdde0170209ca200f6e08229c6a024004b77dbcced10273b240000106fc8055eac02e,rb 16 0x70e8024104e2b6dfbc89b88e1304e00702600d671c80d1d0ee4909237e9c04f2e000003c0720330450264048f5100a8025ca8e60,rb 16 0x123a0406e0096e238f5d1ce8e7b500b8062dbf71580ac33e19c6e78265bb6e8f01984a807409c72982280000396e3803c048dc5,rb 16 0x79ab9e403ce1d00c8281c520336f837c00440c16e7b87007ae75045378c23cdf17313c55d5008704cb8edc8809c701803db8e039,rb 16 0x7053721d320dc0540594062e9a091b709df6e160ba85d5c1ae6300c8264114ddf6e0809001203d708b9edcfeeca055bc24038dc1,rb 16 0x60049b920336e7b73df70e6f021027010a01904501e5b821237320090012dfd15f8afc084dc50950271be608702886b5b86df2,rb 16 0x1fc06e00c7c0c1d402405a72b848dbf208a6e0800404820b004bbd003800a7aebdcdca2eb97033a81c2607873982a001ee4b,rb 16 0x815c088024e30006019005adf96e0b800246f3604539540720247098025f98ec4019c0a9e42fd30078311c1eede717b8bdc4edc4,rb 16 0x60214024df9000bad8066063012370c0380097083fe1b8edc50228115dc0f7301500dc066e0578082a60500e800a800401e006,rb 16 0x2100cc0790b1012021c012efd041022dc2ae60055bfa607c01b7bb0271cfedbf75f0145b8eeaf76300f1c9400002101000b4015,rb 16 0x43827004804200480881740ba7513825c72e3a0158328308e5a709baa1b98ddb73437ddb9413009684a9c890b86e3b72401803f,rb 16 0x74d05d4228f4a006006c11401c74dba6dc2adc67d38539c56eec6ef80f5bc60e400f0265c68e340653755bdedca72202a03090c7,rb 16 0x71b3c2016200f054370dcaceda7233ea1b90eb201b8070234114000026400c03d6e5380a1990cc0123898012dde111888dedd00b,rb 16 0x5880e9d050ec04c838404801e08d8025bf0e606ed09dde9ce536f80079bd608a0873705ee306e02e8174074e04836b9e5b85002,rb 16 0x45048dbc6df0031818c3c003304387d4050e2808a0001b9200f7313e25bf6f72808bdd1e4aee37bd4021db2de06df80d00320a8,rb 16 0x60271c8413002139c42c4ef27583d1c61430a6f3b8a9be603372f39e813221305438d5c1d104012004801208704e084dbe61fb,rb 16 0x114215f770121980cc01382767210370024000043806402a0a8019884c0481800a8802604a0281308451c0603f12c0055cf8ded,rb 16 0x7e2c385f7709b0030101bf313280844bdce112d8910054234024004b77409e0616e8bcf1b8cdc600300b5bbf0bb6eeb851df8010,rb 16 0x79bb71001ee057dd806c05400080a37e402af52012036401201e84bc0b0054dc37ea424c1880c401102ec15203103981cdbec000,rb 16 0x1e3b4dbe800f75137d4024e27019b71400c02a6f58000048fe40048271bcee5202d3841bdaec402900e400c09101980e9c4edc5,rb 16 0xa81fc08af947193709bf603700781b006603f00040a600f1570120088012f490213705b8e06c01fc2c80e401501c80ddfb50a8,rb 16 0xa810806e0010348000049095004858c056dce7013b01eeee170230179cce0197e73f39eb812772a3f79c88efe6ff021db8edc7,rb 16 0x787385dd6efa36f839bdc02dea6e43739bb60c071f84a80c204675139ba1870c209800e9dd4ddc6f13fa1c6e00f70a055dbfd03a,rb 16 0x8f37280660a8054bcbdb7e08b04382dc0621a2754036dd4a0420720264162dc104500e806ee067548000048ddb78dc5e8254009,rb 16 0x709b7adf520877b04155c2ae29000046de64e61746ba340a201e6dfb85c06ee2a03c80e8132e190453730254dc16e80090150009,rb 16 0x91b9ac05cdbf82f807007b0240090055bcee5372a37f1ed6e8d045372813208701b8271bb60a80950090012dee8924490066e9d,rb 16 0x1d3dc01b2000091b70c28e06f00d84500e71bf04c83f015008a01237ac0120796f03788464232809b7220b90590828415baee79,rb 16 0x105885db7f1cf72880e9d051cc08a3a240540a804503d9b980240048049cc601e877bca9c98f08010c1b02d0de4105803c48e247,rb 16 0x8a398c2c60a87200228048de40048265c0d0bb04cb8380180b703f8305f53017000b8ddcaceb2723b70c05cdfa6e0c19df5400f,rb 16 0x889baac0241ce881b801d8b0047a9bb3400cde7706841602e16b6e1810a20106b7c5391007a00c702848ddb2e796e0821c30000f,rb 16 0x748bb54246f0b6e5b8f013801501bb9e01f4154761bdf40240458053800114e63003066c21c09908a02a0048ddf0108025d48e52,rb 16 0x70fb87c0661230033b0c114f8804cc80db960a80be8091c240090813741ecee0b6edb87dd02dc4732b73058a2c51610b081560ab,rb 16 0x6e88091c680090f507a9d42ef56e20065bdae070b43915c861147b0372845022871637303f62136fc37501f2ef116b8b5c1c2102,rb 16 0x1d004818ce7e01cb76dd00f7c00c80f43ea04271c0079d58e4310982641c20330fd848c10e0060bec87039008a90bbe08150079,rb 16 0x6ecb74dc4ef06750b7b5efef0b007bb60024fd679d821c13800604c899024601c10980dc066df005401080480d300482804c8018,rb 16 0xfd899013200f72a80cdbe012310981080480516e18025e4ae0089d44ba2731496e1420c4c312001e80fc032dc7741b839c26177,rb 16 0x80b3771bac02271b8018000e516fcb9edc0002a0320191de914a6e88031ba8034029016006204677444ec03209c719c934025125,rb 16 0x638299eaa0be005002806202b7130019b8701d6fc80e9eba00f01a00b808c05b00909900f2123021380c04801c004b7080d5140,rb 16 0x80fca01eab27d93e370c4c800f0123745b9e009056001dec6edc05000640aa0130003711ce0fd2848c5040fe0017ab0185baaede,rb 16 0x38c405405187dbb5003203702a3b7dc2604e71a00cc00cdc572c00e613d17b84a4025d5cf37033801c1400c177e4a19e0202e,rb 16 0x6e0377c00201c713bb45cf806071f3715e6ef850198122510dc37614a3005400f01200e5ba2009713b89c074e937a6004803ce4a,rb 16 0x6e03825da2ec99564aac0660229504aa001e0400768091be00090210115f1d0af6f33709fccdf401ec2900000377e8ba49b8eeb5,rb 16 0x1202dc2280090548455e040600318145b8b1537103709cd0dbf00600e9c6ae3501501b1cce01c71f00540850bd6fa00de042e92,rb 16 0x749b819c88dcc7708491bc6e6570d371c07e03980fcb300a32ca8894b24054f0500a8169f592c2783cb0657b2bc019815409c00f,rb 16 0x6e3b79802a07b0004b665972d7019800401e03a012006001228f7683b9c2841426e20271bfc01904502402661218b8007206a127,rb 16 0x2338b5bb0def0170328174dd26eac619c36e49030839618208704e3899c56fe07b2b85e16c09f04501b22992e270acb70084039,rb 16 0x71c3b582360a80bf02982eae4903081841872fb70d80ac0c6042019801801ee27147cb9c048213004baa1e60e0771b36fc06eed0,rb 16 0x7cb444e602403c8025eecef804e02ac13217b747c11409e05e00ab8d0255044072413823cdc1770ba99ed2df7863373c10e0e1,rb 16 0x7683b4126e810a106e9b9412d71500e9f08e656ed8391b9808a71b373a1a2dd8824466423612a0158629bd6dc16dfcc28066ef5,rb 16 0x6dfc0ddbb2dce0953fc9b8207906300cc01e028855cc780483197530025d98f490e301c208aff4869412837a1bd05d00de190e3a,rb 16 0x113ec5b9e0157670229e62eeb71c80ac1323e38c53985c9c03777339bdd86ddb0750079c6ae06829b7adcec0e405d3b21b98e13,rb 16 0x7f0b8340321306e18005caceec79880d21b305b0438439c892b77618235cec1056edc354150dc107680cc048ddd0918024126ea8,rb 16 0x7ae0581f9b06004cba526b135704e02a1c68dc16e10090012e6786e3f35ed2dfa76bb82dbcee7504c80703f90db82ebc45ce001e,rb 16 0x6e08049f2336c01238c810a00906004b01b2006728cd41b7eeff71100b9b86e5b03fbd8c4531c96e2048dd9ee3a7e0082c2290e7,rb 16 0x87ebad9f1af630413959d9eea6007bb1c10edd06f4bff82c41597923779ed8dd972a807006e1230234dd9f2ee3a80002a0228e9f,rb 16 0x9bd821407ae7490037d9d9a03a6fc848c00ce9f7b63c21ba00007533b401505ea0b90450048e137130025f6ae0b8e940f9fc4e0d,rb 16 0x1d403246139d8ac4e71b8200605407f004807f004c23009e03477201442fb0766f6bca21e20337d50601bd706077a3801dc31e1,rb 16 0x8f00924ab3a8702002403601b0beb945fc2df67c8803045e22f04cba3e10c1898e2b9edc820198f282adb870aa72b383010edf9,rb 16 0xcd806c00c198010821c03227a87c37e9e3addf73843da3e2de57160272302f4185b82adbd73b96e18031b821777ae80e815061a,rb 16 0x6e8bb8e02e1b3037c7e0002dc387a066dce13ce837cf2c0373c400e02a23d000c9dab70404811b00480a9bceed06e7373813e000,rb 16 0x45440810e0b1702000415000c00f4f74036006037cf71b833cf837b70c1c80247228025c1a087720b8503721b67c18049bf0dbf,rb 16 0x7c80dc13801e91901bc0181ad05400180481cc004816801ef1804e03e5ecae2908a00dc3c01c56fdb8a1d52f4d0e58108024039,rb 16 0x1eb920032ee504e3b480034026e082a004810206180260e921015f8af03ba09904500f5c90e88772b714024e0788a4835b89109,rb 16 0x4e00a004815105d0025be2f3f6e93ac4066e430950108074eed75bc84c3fc12379d472010f0576f187d60e921104c814406efa5,rb 16 0x8f0025bbf04211402ac3f6f297d33d1a2d8e9d716399621cde37fd80ddd1401e8c687d410e1020e402a039812a04cb73007b065,rb 16 0xde83a217cdc90f781085e40a911b884db80dd992180cc10e22875d02ac07adcd73302a284b4246f53731d1009c04cb8e0048e51,rb 16 0x109848dba6f6f7d587f1e654407f980cc084dcc043b72413812a01e8090012e900fd803dd6edd0045446006ee1c786b889be601e,rb 16 0x70f048c066de4082827017404201243b4012f2a7390049daee29130b80dd7ae800f60451dee08a05438e003c00091644643d40c1,rb 16 0x72339a210e0a8091b8f002427f72c003dc8a04204e0714048dc10048065ce408773b82a247f239014402002507e130803de4d454,rb 16 0x3c01e1b8a17d6f2b82001e19b054082c246e140090600048ee0902002424c2760033791b9ae7e0bb85ddf84ef20a9c59db7ee5f,rb 16 0x75bb92dba40390bbd2043370996eb51f1ce400f0918109ca40a87dd004804809ca3b3acc012018719b8cc072e640bbbcd80ccdcb,rb 16 0x90c524c06749204e0af9c660390bb8aec09748b0918a99c0e00f0543d2004820d76e00245bee32779c97defb11f7480a1854d24f,rb 16 0x78e527801e1d109180e81500d90123728012e7000ccc102fae710213af5c34eaf793800402af1e781ba0e104e0601f80fc4c82df,rb 16 0x500024246e73912809001313f19800e851e0a8019d2b84c212301207b001205219801c9f7cdc17fcc261e06f0370d00e5c694a1,rb 16 0x6e2002451c024004b9f1d0002400484a9f54024004829804817d0048479d2a0240c280242a612391c0090012dc7091812c0481ea,rb 16 0x485ac01200c7030025c160090b3002401216682d535c012111004bea40133567d88025b94009004836c0483300720026970024,rb 8 0x16c80241b2009904538c0133fc00482367f6009004cf78012180])
def payloads : Blocks Nat := [
[0x200d00680580260100080034015010002001203802771ebc5803cdde,0x64ad01000f807de713bd84238024a90117c00008000f8000f3f85b8401e,0x2e8c7e680924ae000792b975bf2dc29de3e09d37130,0xba32262e26001bb6dba309a0153c95fc201e,0x5cfee16010bb080860400218018030ebd7c00019d84df6007ba5a278043000810008601c6fb00724c50276fb3890000df9,0x313372f00c5bb52636e88089b880060260079ba2022000812406edc4,0x2eff77fb772026021717c331f3c01289a38bddfce9678b0089c5efe16e100ddbdb13d71880a9ba2f160088019bfa009,0xb71a26b2766e349964eb494932520c012edc7183899d00e2600f0149fc205202a8095b820258430079ca2e306e08079e12dc1,0x16e344d5e4007603201b40c807303200ea4d0037039c235bceead0380191d2c00003681900d4067846819e4cf2667188031d72009,0x100d019002e05200a008801c04000580ddfa200800ccef64eeeb989f3f34036e2676db7f403ce26,0x2e8c898b8980060798e280dc0f92697928001c22fcd007bd4e45c079,0x16e980b9b810e38b34599c4c07f7404f49bda07f,0x184e52d404602289e0024040fd17e680924ae000792b975bf2dc2934be0db854a9,0x602afcd935bbe400726a004be09d36e90,0xb951f08021047026811c097047000012808e74b001811c09100339ec00d26c733823811c01c77b37d801913ba5db7d9ee6dc3,0x64dd013010b8be199278717ba59d24e2f03c80dc13ade000ac9b61c407f78380dc0fe07989eb8c6296e117c037b4012de0],
[0x5b9cfc604580b9b8c08b6e749d69292640293c2403c0527f08298146de59200025db80a002ad2f804b2406e0bbd003cf8377cb8c0012de5,0x5b9cfc679002d41580b205601cc1580af05600e815806474b3d524de01905649e40d4f0503380ddce9267726bae64b0f00,0x406a0ac019014805e0220160238040037000001c05201989cb8024a913e6e0b7f5e334838a3b8d254b27a0093a021c201e,0xbf1e4f6e2f00f02e0092019,0x2dd30173700012e2f001b8bdc4c07f9e9002407708e,0x200c05652d407c022003023801200b000001df9b26b77c800dbf2000934be0db85147,0x328d05d823811d2a67383a2dc60f529d43f35bfa00c7e2802603d26274000180254bb,0xb7c800c02c0030039b9ae94738006dbec01875ebe01bf20126fb3c1dca2e967c03944001262813b7d80254bb,0xca3a4ff141013c3edc4f27e009b7100260c7,0x5bc0033025450a1200240084a0404edc400f423c060f5e,0x328e9410086040f528420032106ef993f3b76136000952b89a29604a6fcbbd20411476f5b70818f147,0x328e848ca0c030dc184eba022b0fd20533f49ee6033066b8bc00ce3001143321c70e3,0x16f0014c0a1142717c241f1ae7074a0079c60f52004be06108e000033ae5f8ae2683ac4f40012a5713452c09a006,0x2de0942b7580020d001d81e4048011000803404ee3d9423f3803d08f,0x1947bc0409edd572fbb74036ebd00c3be5d38f1a870ba724fc0138a181601a724106242481a600006983100260240098310012f626f6831c0260c4,0x820a05004f06539c1da92707cfd2f80aa0a002a81540fef6203f835801207f],
[0xb7800be05c03f82f807c02f011805204314c75e8061da8ef974e3c6a0ea03372e8001f0b13d6f680a9b8b2700153c580b2006,0x628605c0284a1ddb929076eba51d6714983ac211de92546ef41d610ce70810451dbd6dfd,0x16f2817c0a729100480c801201777e39c25060186e0c275c4ce80755b89803cf098430079ca2e306e08079bd6ef9,0x17e402b0159268953b9c1f8908c93bb7adb84e5189f41d64ce01878c8025c9a000,0x5f9000c01a80300352927383b75d2800c71a3934030f190063ae5ee600c6e13875cbaeb975c8026294f52726c0c1c9a000,0x103701ac0d0065031015808e04402080e004c01d000001677b0847950019b84df66fe800dcbb168,0x192b007c03ee1179c4a565291446e14a4dd5cded,0xb919f0800f967bb0a5720240033f301b31590203708080dc27414516140ef67614a5dd3ce1494b427c072e2774e0091d69145,0x30a20414285e44ede04100adbcd14f8bd80901c40007623cde29c0df01503100540c4920bc5818800f02c00a80b00240623b90188000062453628ce9c6e203100660dc,0x6144082850bc89dbcf0a819ca65fcb0a3012038a1c20eb05000cdbca024a5f3b500ab240007bbe8140fd5012c5340131466f6b712530de5,0x6144f200398139b8a03903981380e6e3e01b81ce4cc000039b7f64de0198a280540d501d71f4a6c0320678ad389e534dd174e42a801ef00,0x410007303e81e807202203b8102148e927baca56128ec47eb3cdde0529d94eca71d3911276fbc99b8aeae,0x173fb85801f2cf76102440800918a8bc8e53e02a7123b09b84040048b709b8713c048ba7803203a007c5401dc00607700e801eeb401d4ba653c02a,0x16e3374c0690a1932c9d62a405294cc991fcb169702bb72574f9f02937f41400240290282480fd501d00cc1e2009078b8c5c0ae3401d454253c033,0x203a07a02240a403a01102180812a100fbdd613c024025c511e48f378a9815dc8ae276f6b89e07ee9c,0x194682f9d852a6815cb3dd890947ea3c85e48e9c7c2ca59bcd2a20153882224dc2],
[0x16f900a810c02a03bb73401f0220120018096f070034025e4729f0153891c4ef2494b427c0732a275a389c024dc2,0x651f0a293fb97dc7cec4804bf51fa701e7c2809002730502c4905c4f24178b004e068033816391402b0fb6e13710026033,0x651f0a293fbc29fcae05713c5a614601e95d3e7dbbc0557fb80cdd6a05596800240aa0cd717b81404403371a008a5760000113fdc09c022,0xb78013009501102f9c5f0907c6bc29d92ec4019bb100491448b43e14048054007b91612ede66f6b89dd38e9c,0x628603904aca1c05407a948379a29f17b74e4025fa8fd36ef4aa629b14672280561f7368,0x2de5019826252203304480cc0faefc78540ce532fe5851b7b5d01169851807a57403380f4534013146722b8d26f8f16,0x17e401901e9140953c06009d15a012012e529093000377a55315a0124a680aeec494e8145c4edc2,0x2fc881680a8101292785371612e04e9553b11d72e3e0063b1253ef57007bc922b4e2794d003c0aeec4006014607edc2,0x829c1480a104f00e413609204780a811802a04180000e929594a4511e492a9,0x313a008421403e0f700e0005c2333874e0199bdb02981f818c07f25979081822b6f58,0x325600f83dde70fe67c745500e804573601b1d8d17c0568001cd805d,0xbf6255c0338aa818006e00401203e8048004000001006eee401fcf9215b22e71880001f400102b80065d4ea980e003e55a004006b7100550ac,0x83f41fb15c95f42add92ed10303a7002101e008389c13a06304ec59a576e710300089c4efe20114238020e27722c23c002ded00e00424e2022,0x40d40ac94280e416c00100502cdbe701c99c3f59dc8dde00140fc0c603f012018de420608adb7b5d5c00f,0x5d30f9181f4049c00ee7841bf164e00790003705d24088857402002a02a852b7f8000e74,0x17ad4ace564fd97504ac5dcf0a679e8000200fd1769bb4c02a01f9584ac1fa32b06e8b7f40d8dc27c901a5bfa0b36fe8109b84dd1000452c0ba03f00e01b00d802a00e4abdd0a02a00e3725b84e11742807c038e85742b7080400bc],
[0x107e83f5d44dc07d63af804400f011429e2ba022007cad5bfa022022bc1c207021769bb4c02a010810cafdc5f2bf95f800013b08e8473e4a2f926d820800016d08e81a37f40fe00f00e3e4c03904000e3881d0b2b4708ba1402001c742ba15b84de0,0x20670563bf018512e05f80ddfcd2b56e10115cd803f6fec579f240396fe80d9bfa00500037780d8dc27c901a5bfa0b96fe8109bfa05d,0x175fbe4607d0128174759d48ee77ae80ddd7313e7e680a9d6cedb6ff0001ce001c,0x5fb12b39593f65d41160816c299e7a03f8af80201912b101f80a00d80197bac13c032f4d7bab725eeae85,0x2e7f6f54b4e0a004085800542132b900784265a50b000004262d4df4783c2c001e10902ec0d020cf2d007cb01e5b2e97104ac5e5b2b6,0x2dc607404564ed26502300540b60158a9014402a052859814802a1126e4c58802a05273639b1c351618a90001b9201e763043dd40ea000a80e9d40fdb6e380ddd412d4,0x5ba20d102900dc2180ce02000dc1ee0cb00cbf99f2915f7ad81c9c2000002401080ba000,0x1710b6fe5a6e0389e42c22a32b98a8baf6588e776e3bad005408673b8244122eb47614b4a1611510030039b8533977b0109ccee4a7338005decec275a024412202a961b9de2d4e776e3b9dc01e07573bb8822b204202439ddb84e77710001808adc3,0xbf7213c0247e638d4066f0b0003b11fad14e0143dd4054e5576a4649bf6edf02145adbf6e85,0xc4cdcbd27b95700cdbcee2f0303e680192599c98130048df9718ca2a50804c6f680462fb281975008800301c0078005bf70e20008124048049,0x326e6e03b51bcd16695db9c5cb0e4a0110091be8f0c019816a58b16072938be14ce3578380cc0780156f34599e7202300a409423006c03fcea5b8e024936baba752dc59d4cda007ede677ab71c04807571037b5c632a49170375b84ec401c836a548de0,0x2dc67e349d9ba801502d80262a4ed402938d1d5e052004816217d29803638d2928e1a004c0cc112f0377d458a96ae6c8b2005db84015075c90248002a05038d1db8fd50048155faaf037ea802404a0098b1d3040f14c10210025c353d200a81c8012f92004b86a7f0de5,0x16e33f1a58e00f03b4271bcd09c007b9280e709c6fa371658d26875681ce11a05a7503ab605af52796803c0e109c01e42f40d8e4d00d000211b26f80e81900332d57253c140d52d5007cb540cefdd6e38030072e037eeb881fbadd185fb8c5fbadc20064515e32f00,0x20e6032038c0a40e0011035c0800bf00fbf98084dc79623f6655e02a0464299b9203f8af809803adc201fbd6c0d802a0394abdb84f576e480a80badc2,0x328d05dca99f411638aa023c07efda708000008800002101b1be804203a8108090e6c,0x16f9035c19cdcd969b80dc40dc96e3baf9f1d15d0494ad9c412d202100d9b8404700038822d4e206e3b88001e075007b7240912c8],
[0xcb61bab28271f00900c12eb96b4078094f02847804c00004c81a00ce058dc400ac5b1b88033,0x16f0018c1e514201104300c60b6717ca06156ec976881825d729c96b45a009af02722c23c072dfd,0x65b128201fbe3a2daff80284bb00eae6c01c83c9d8c06c7edc5862f8e10,0x65b109174bc2cdbe916396a43022c4dc7736014e5d92ed86041040c6ec606680540440150113f6db8e02270d0089c34022,0x2de007d83e228402208638bdf1a03f7c7c58e15f16d7ed0055e7205697601ec02a07573600e41ea000,0xb78250add600083401ba03780e3a4a6712eb94e3a725acf2477237780b2024,0x2f01850b755cbf0b471f00e401ef8e7c9825408adc50004ad1e7205c81a004e12509200781600000d384900e402600006200540d904f03db92802b161034bb18027092,0x5e030a16eab92a5dc033028cbb9b8f0a78bf371dc400336fa3b500b4dc7019c0cc1300427f2c2c9b8f2c8736017c0012d0007828002a0a001c82822defd571000000aafd59680000140015066c5ba2dd16e7084bb62dce4a70d01fdc3407f96d01fc14007f,0xb78020e10403f82f81c00370610041f590b46f3429dbe8ebe95abe4c1360456e2bf6802b2b479c8188000e037c981ee0800759643e4c202dc2,0x628610407c4a1e52003902880fe5def8e01c827a2db0417fc0195d8c06c976bf6e2c317c,0xb79420e0fb948838c1a2efc74bc13c0a2e10859810a16606c96a413c142dc98b1371dcd8e6c0340001c3406c70d01edc34df46e381c9c34000,0x17e4019006f2a701cbf6c0720428aa029008a04201e00f215006b00001b1c20f5b02101b1eb6000,0xbf201cc037949380db8f0b47d64141d5edc56e3bd6c0b4e4a0538061b8a03f6e100f217a06c00001b8000f5b97741400d8e207adb80deb6dc2,0x108b044c22010d08503f81de0ec074835018a0b0959815e2a80aa8b6c57c0e2000,0x32f06fbcb6e1781218c98229ba2eba9df391011ae19,0x1817cb6e17812196f413a5bae19],
[0xcb7c11411f04504725b60247328025bc60427b23f84108024,0x30b581b4bc5bbef4e8b8b8aa0841366f184701152e1000ca2411b2e0,0x18b94bc4074e06715378c23e08a9708229cf6ff97a58229d000197a5822a5c6087,0x18b9822825008a092b7365e32f27163835c880126e7bf7db9ee6c004b73c11ade3091000000cdfd,0x2ebf77301bdda2e9498301bdbece75003024c00c0fa01237d8132ded74b3dd1f9d17400304e400cdf66ff3b1000c139,0x174602641f4fce8ba37da63edf66f6b811dec139961bf9e2ea139,0x301503c826400c07909f81e400c079000007811400300304f1c24ef609ccb0dfcf175,0x171284d00f213109704e4272ee6037bb45d29306037b7d8132096003024c00cf1600337d8048fce00337b627eded74b3dd1bece9c,0x21480653771c12dc4,0x5c7e14209d05165cb2e4,0xc5da06ef15,0x32f49798508138e2a973052c0001400123cac138ee2,0x31779798508138e2a7680091c62e88793047a2acee2,0x197ac385d4a11b,0x62f01490a302702872f309eb9d9d5009c6e137b65ecf37,0x303881bc559e7801c],
[0x317981bcc09c62042,0x5dd303906b03042a414f9810271b98000,0x5c42e0b037c2ddf3c06389a3b9dd26ee705100dc29e0000a180002a801e7fd00a800317f,0x172b3a1db7f270938374a300f38,0x5eeee0b037c0f9d6603a94f3b9c2a40000a304fc2a813f73dbb1403cfaa01546065c613f,0xb8add0edbf8708525bdcf5f,0xc6082c215e0ad8561b9a06f85bbad014b3077543778138dfd0513dce03c1550000530000fad,0x185cc5965eeef87270479c9d0fa,0xc0be2ca087708bfa619ce380ae8569c9d0fa,0x181a858001216a004859e2cb2f777c37adc70e44,0x197c3e541680b7,0x185d3e5416808a,0x2fea06085cc2e00b4,0x177538b42e00b7,0x65f2173,0x176585f02f2176],
[0xcbe1fd6170,0x185d3fac2e6009,0xbfa81821850950608174176,0x2eea71d0608138179,0x2f660c2858c2f811e,0xbb2c31c12a0c5862013817f,0x18c1813dc93408,0x1765c610329408,0x176580e806e0c9,0x177500c5bd40c9,0x16df8394062dea012032406e19d,0xc6140741a00120324334024,0xb6fdc5a09c,0x5e5ee09,0x2dca0d4be8434c09c,0x102302a5c5a009],
[0x2f6770b869817a0c384b40ec35e166,0x10233805c92009,0x33087fb833023c1b5,0xcbe83520c371eb7fdee8fa2,0x2def01206edbd01b801d00903641ac05e830e12ce3d,0x197c39a1c920cf,0x2fea6f405a43820cf,0x33208624c24174166,0x10653cbdbaa09c030832808d309,0x832a5f8061,0x16e50734394de805d410c38f309,0x101582a40c2f95,0xbcbc195187,0x171f8759f421d3,0x18c385b1f2a0ba,0xc61c1caf95],
[0x189ac0f218809c0e9871c38208a064c558304ec80ef82703b8037,0x176f022df2b41c,0x181e80b80560ba01d53102de1e5,0x65fade80f4410c3c409c0ec874038808a064c558310ec8,0x5dd4f680e086981380d2,0x18c439a80741ee0e206b01380d2,0xb7202d816c7cb077035ee5970982c5ba14c6,0xb721e44f960efb81c23c0a8,0x181e385c0661ee04e078a3221b20d04ce832918905e862dba009c78b02c415cf0470387ddf0e000703b7403e8037,0xcbf82d80d8,0x6314f960f286d5cb20090b902c414c1fd08f0355bfe172,0xcc225fe009,0x204604580c661611e,0x1715bbac23c206,0x2046700be5c2f011e,0x20468c5833023c20c],
[0x66001e80dc465031ce1e0b1c5e80740b17d70298150fec10784aa85cdff10482a0406200,0xb968424fae0fd00cc3e209c0f5c64437c1a399d065e3120bd0c8b740138f1605882ba6031a0,0x62ece2d,0xbcc5c5a218,0x20a671f829a61821b,0x5fdb18c987c3144360e19870379e08f786e20479e0930d,0x16f7829814c12a9863ef444318c987c31443c0e1987037a31ae81,0xb8e5ed0009,0xb8aded104d,0xb8e4152e2e,0x5c7e22d73508a844e024,0x631c009113cc41bd603d8d0c63df5e03d,0xcc4401222a988060415e03d01d393823603d,0xc33c01223600488cc0122309883fb9e92dd0,0x2dd4989021e546ee2,0x2dce989394e32ae19],
[0xb785bb0f2e060802447e00911e3731b980b1,0x197837de2ca23c004c305b981876e0cc4c11b0fa,0x302f8b288fc0132f705302c66430fa,0x196f8024490009122c594484009860b9962220b1,0x10278629fd6009,0x82a4314feb,0x84b431a0c1095094449c0ba,0x332271d093813811e,0xcc89c74251,0x212a0c6864018212a12d095c4a809c,0x204f71cbfac49c009,0x1054c321fd6251,0x181ebfac074009,0x212d71f83044cc26313002e84a809c,0xbe604c0dc412b80e829600998a021dc8b42e7d780e9f0f4c6,0x2dbf6eab82c4c6dc412d00902974c8709bfb006742e7f7be1c048dff],
[0x2e981333712628e810533b40012ea798ad329f1203a,0x17f83899bfe11b,0xb9684ea27201209bc04826c134b7104bb4ce98a021e0774cc,0x16e43985c26dc1,0x5f310247223998074e538cb376dc88e7013dbb88048f2b,0x174c38d01c30d000ab76dc580096e805ee342ea56f8cf4c1c3323,0x17f83740012e62,0x174c002632ced66e0cb79c6afec98b465e364e19,0x17f85320012e62,0x2e5a1450a1c50828105409f9c680e1868376dc5919676b3705d60e07,0x198bb8b416808a,0x4104e0172482d02e608a,0x5fd4e6a1498a40168176,0x5fda087148378dba2eba0cb021c326037,0x5fe2087149b78c06e17c01bc688326037,0x172d026453809914c821c52cde36e63ae82fe087],
[0x662ee3a05d0938520009,0x20828c582e85274c4,0x2fea7350a942542a205d095052c188,0x5f300991510228332e0612b80de6302997718265dc4ff7,0x5d30099152822a63029c8050639c2617b8f5047a6331a3,0xb9681322ae6e502645560991540229e920e112e82de63029f7718384322e13,0x171cbda006edc1,0xb8aded104d,0x171582a5c5c009,0x5c7e2ba7350adc568dc4,0x2f327cb0229bd6faf,0x18c700245690966e786660c6dc11600025f5e03d,0xcc440122b784b373c14c03a8d084a9e2a03d,0x1867802458c009161802457b09682338d043c0bd,0x619211b,0x5ecc11b],
[0x5ecc03a,0x2ecb1690b3c598024,0x5c2afb06fbcc6e634087823c134598e818cc0478138e19,0x2e547d837de636e11043c11e5fe024718bbe1d50e19,0xcc900560ab0048b49e1ef15,0x199284a834a2de16d82705b131b98d3a0410eea816abaa2366dd2,0xbd69ba8df704986a0267051752393a626e19,0xcc99bee0790d404ce0a2e068d24cedbd6e19,0x5cb4de10048b9c0122e4049b996604e448b2391032edc1,0x2e3970600f5c8933c,0xbfc43620e40d706c40741600d7021c35611b,0xb96816e2f017680dc10e0e48cd4c9c334e44,0x186480f5d7411b,0xbd9836211b,0x2f66045394c254099,0x5d962fc17c8bd9b9ee81],
[0x170abe129a0faf,0x5e1d32999406d1b98e0617b4695d02e441813ae823d1a3,0xbcc60922ed709baea31f33c,0x2e547c200e9e2a03d,0xccf66533280da06dc10ee0671acca9cca0091858229d1ee19,0x18cdc1240122fc75d029a31f33c,0xc391b943111870c2060ae656edc659b9911117f8bce345111703bae8346087,0x8185ed00ed,0x82a5ed0033,0xc129c13352,0x618431d0608c6862f352,0xc61dc5a0ed,0x40c2e397168c5c1da323,0x1054cbe4634e35,0x18ce382463b2b8,0x212d71f8cb01823291930c8257009c],
[0xccf862e09c,0xccf8634e88,0xc32863a1a9,0x19958ce01823351990c801381ac,0xb721b80f96191821db8919d,0xcbd06643269964f9412733f7cd384e03033e7c3be1c012ee2,0x18bb8cd465332c9f281e667ee937293819c6a03303c83b5d50e19,0xcbd60761b8053024db94faf,0x2ff319c0cb1d0332d82606ee33d04b04537fe77cdff,0xb80804834a6f40d1c6880241a08cec65ee819f2824e67f03b71e86f8012fa3,0x16df8628314e1799746d01daee2,0x2dbf0c50629c2f32e72400e8174e19,0xcc89c18f89,0x2dca0c6863425a1906f40d586a609c1a84cb9d63156,0xc32423611b,0x665e11b],
[0x5ecd3d3,0x2ecb1b10d7c6b8024,0x33177b40c5c1e00ed,0x6174f6818d03c0066169,0x2fea09539a86d636819003c26a41c4,0x16dfccc5c2e09399802e9e7cee2,0x2dbf6eab85c126e9374402e9e7ce19,0x6664dd5998832808c093865b7483950cb,0x83281532fc0deb74839b0cb,0x16e50de86eeec005d0dd0138371049bcfa6801d0,0x2e390deb8b5ba341c,0x2e2b06538b5bcf41c,0x16ea82a65f81bd02337483acdc1,0x171f8e19cd43831c03b200481d9,0x813e2ece2d05d0c8c1da009,0x5dfefed6e90e006e23680e0009064d3418ab0d706a02a201b898004919804e0e30138ee2],
[0x2dd37f8b7487063741b5870c1643299a08026366e4801d3a21ba54d207203cc138e19,0x820a61141c1b10a944cc0a80f4463c2f6e62,0x16ec396872a39204e0e3dba43891be8db8132024197cd062ac3651ac8aa0138269004c6cdd621eb,0x170ac69a6683681994ccc012e75004c149feeee2,0x2e548d34cd06d63359998025ceae1301d4148012e19,0x1868bb0013239e04c8e6e36a36e19dccce3d4e7071d8079c261f1,0x5ecadd96ec8265c90e4e0e4ccd60a2deb,0x5e64f967478e30132e9d19f378dc88de38b280784f6009019b98de92ec308f021dbd611b,0x5fdadc69a1bd25c88dd0888ccd6684dd1,0xbfb5b7ee767030731bd6ecc7224662222deb,0xbfb403c39b1c7c69c6823059a20b905b002d1618aac03c27e01b836c4d824504682a075a0a81d50e9dd3e11e0540e90000e19,0x185c826413919f0e7873e6a6e78004ba9423718f,0x18d4b81dd1b1ea746c6a1cc6e786ff80260a918f,0xc6ae68c3080454d162cadd0709b98c012233703c51dc0f4d270380242cee079fc8025f4a0091db3a3a98ce8e0048ecde2b1aa,0x5eeedd96ecb9d4074dc10ec07543a40377a4c145bd60f6,0xb952624de37fbb76dd2709604387603aae19],
[0x2e548d33dd80480ed70882701da09c6e7c135d4eed0076876c012e48,0x2ff16e701e406f1a47a4821c0f20ed888ccd66840f9,0xbfc5b7f32a0bd877a68ee448cc4445b82ecd,0x17b4b764048e3b994378c3bce1379e05ec3bd1a3,0x5fe201e1cf0e4a34e3441874d105ce2db01688d815001e733036dc3c16a0540f2c7900a81e280547840001df8ef0000e19,0x605ee3b8b20298412fec004ba95e2af15,0xc321c180e1,0x6090e0c1ea43883b60d5,0xcd201271ea8698024066e63053002441efec6ffd329e2af15,0x330086a0e55e223471888229ce02de7718b181322ae8a38a2850f4d213a89c801224804502363d4e8d0533a34424e6398cd329e1e0091ed0f5e31f0550048f45e2b1aa,0x2e5a1ee8f387723b000f0e847311a71a68c526882ea17080b45922b100f0a341ce0db13c092c11a2390543de04480db05408542da08d,0x318e74781c26a8e0673a8665cea0247a48b00132ee2,0x1988ba3c0e13540048785c6a03a74747a82551a3,0x186782647cd349043b8ee6a800971d82a1c760e18f500901c2000,0x17cc0229ec80e1070bb581c2dcf7d7bade61a11b,0x16f7829814c12a9863ef47d8dcd82b38e01c20e176b0385d6e08a],
[0x2e39759373c23611b,0xbccdbe3323,0xbccc06f1b6,0x5d963f81fa8fc8038e59,0x19a54665bd40ab7498271b9e11b,0x6648dea055c10dbe208a,0xc62025a1a52008ff80380ab04e02b8150e76,0x66970d69938391bc611b,0xc66ddd603786a821dfde099,0x3185205101c03919a04538e21aa087,0x171cbbb1ca4e2a0a1027e812faf,0x186b80e806e14204fc335b9411e,0x18ae0119b8810209d37fc23cdff,0xb8fc25a416060904c82001c6e202280480ff05404f413e024,0xc325c6a11b,0x332f],
[0x2ecb20f90700392e4,0x813e19333020e3a4e6aaf3f,0x10413d98174e1e9aabd802f612a,0x1096bb2c85042500e3cf88440fc08282a020b355,0x18d48409ec8e1c0a00229c8811e043846c10ef2b,0x17cc435084af11208101e6983fe6e7c15dd9c3f28d2bb9e3b0e2a9a4beb428701908e3835c391c7217471c23cf1270cb965e7f1aa,0xbd69bb2fcf054376de24e1c05438360b0fbe709b835f4cdff79fbcfe365054,0x665e009,0x6090e3a21b80ea5c81db,0x174c4350850f11209902a69840182c3999c1a03a8230f99f5a14680c847e0320037068786632df1787bbdc8751ac8f63865be20a8,0x30157e78fe1c1adcf0530001c3814979a0785fd8df16ffbcfde7efef,0x5cb444021e90d0862dcd86a10ade22419206cd3080934d8e43b387f60e704537f63b0e407e782a07defad8230fa5f5a14c80c8489c1afad,0x3183027b924210009,0x5dd30598c21118210009,0x5ecee17064c19212c166,0x30d87d13ec5da00242260325b82f5e],
[0x2061775013df2b408,0x41acee90983e848a5408,0x2046072cbf80f0e8d,0x303c77fb85c06610b2294c7c138e1322600cc88c0337583a35c8ae0709cba348b0037,0x408c08b97f01e1d1a139,0xc5e5c1807876838782c61510a8883c27245e,0x186c053a07334e230beb88b6033085915663e09c709913c066449019bac0013301,0xbe6006f4d0829b705dc4dc1,0xba629a105379e37ae248e19,0xb96801246aa69919c02a0e49813911ba0dc1,0x2f5a6e337dc1270517523938272ff5,0x33266fb81e60a2e068d24cedbd6dfe,0x186c035a69c14e09800248e6009238024dc890539b4b910892dc1,0x65e91ad7034c86626e19,0xc5de35af3c7683705c9ce19,0x30d806b0359f454d423e00248f31ad8d7533889edc1],
[0x1030b959c5a0ed,0xc671c132b8,0x106b054426048506081e49052b8,0x2ffb04992083c81ba043b7b665ae3d09c8090272dfe,0x32f50450091c2207804985442a201c,0xbfcc126485740ccb5c7a0780a8d07683b41d,0x17d3c0e41ac024248bec491c079012122c126488740821dbda093043c1300f0dc4,0x813e070e2d9a792081db04d,0x104145e5c5b34f03cb8780120f3,0x8359dd3039060926892f34f24403b66d4455,0xbfb5b8d3439a3bd266841e7,0x186cb85e9b04978d7922e56e4799b591c1d3b4d67fb017609ae700f3919e9ab19f71c52a633e4a08cf84e410eff5,0x19a439c5c680a674687b5b94dff004d34c3d4009,0x19acc3180670d372746ddb82fd28db87cc2a31248d807c1b824a60a884e42a30da,0x31b86fbd3609351af03ccadc8f936b239ba75d1a0097334c71ce119f70f3a3635a07971a3a35c683c500a83b6222ff5,0x6370dbf738123a506fa97380175b82fd2235535414cdeb23087d82a31248d80545b823da0a884e42a30da],
[0xc36029d0399a712bc9584a9251d36093b1af24a4adc8ff36b23b3a769acf6202ec0c003ce34236d356350f78a54bdac8c8e8d,0x335a7168025c892a3,0x2e54716c445c0c099,0x43f305c09841649704b5004b91261e0e1,0x2e397593a35b8211b,0xbcce6a6019,0xbb2c98212a25f0071d1a009,0xb8e5dd8ed0715027db8211b,0x61ae03a04fb705b8611e,0x182e01fc23c0c1265131c038e13045502413e009,0x66b608a729381a85f2ad,0x61af1947cd471408535c,0x62b80466e20409d52dee,0x19ae81fc9ac0c1269934003808a81d8409d6ee51,0x5e2732176737e40030da,0x61b2e0b9b0134003c4c79afc1962e205d01bb78dfec4be8dc92d66bc14f0004341ce04dc8e380062e0ffa],
[0x6070f4071a3bddd1ae5971337766c2e14,0x6370dfa9b0134c03c4ca9afc029ccc08a70f12e26bc1527d93aadcf6e2898b3b4802aef771b810a5c6087,0x62f2f4000481741144c10535114114f38,0x60bc4e827293889bedcd9b0136403c4cd9afbbdc1f8e448dd017402ade37b1131002adc27160025ef005d72c800097735e0aa8001c88dc2,0x2f13872befe04c2c06fc800407affa,0xcd926fa0218ddb9d5bbee7504ccd8c3fe07025acd260a40092770005bfd362,0xcd966fb200044026411003a10101c09700991f33d520cd25800c8214132e1204cb8dc132f41,0x5ff809927a02649e2dcd9be8084132e3471d81b20a406c87e02661ccf7371d8175d7208a25d82647d3052,0xc1866db36608a4df9d56f25021398c2ceedb7068005c9d1bc,0xc5ca6db0dc08a05742b4e630b501e638a08a83146c5d20dc1007b906152e74,0xcdb80124fd00493e9b9b36d9b304526fceab7928108228edb04505b5db7067,0x10413b3e37a17508e845c138120,0x441c20b1040100074503102847422e09c,0x60d10686e005d405c21410a41a024136f75843741511d9,0x306870608502eb1d9,0xbbee1bcffd],
[0xbdb1ffc5039b7845c1b202a7584374150217054143c15050c0541424048211,0xc1a1c1817510a086842e0a8,0x80ac43af408f6885ca2a20b,0x30df28c3eb8a24eed2834dbc22eebb6e837421bae07,0x16e4498e617202,0x60d211a0004dfca1e51e,0x66e003a290c03000137f,0xcdc424c019,0x40e6e5b7d0949c446126,0xb925c740a8,0x2fdc082ba24a4e0d901546f9f662266e594b688c223,0x2e4971680ac44c0a8,0x2ff08f68898a66019,0x337329b00e82465308700415d1252a75db72dcd7372,0x16df8209c751c009300f4246e28,0x10353d0807453c00e470024d380],
[0x40c204f71704a42e00b7,0x30ba71704a42e6006,0x66e85452a108b0252176,0x19c095082f20b7,0x17b315142f8019,0x5e8454e2a588bca9017f,0x2061027ccd8a84182,0x185d4cd8a8b4c4,0x19ba155c0325541190024a90188,0x5f2eeb22aa00a8a9618b,0x5e665570b1953831cdee,0x2f422b00064aba01c2ad00a8aa2191,0xbe5dbb804f6f5370488c0b1,0xc70414003a2b3417c8920b1,0x2f4201d43a026419a,0x17cbbbac26419d],
[0x16df813ddd611409900dc34056f,0x66ea01901d15c803811409915b02461a3,0x6640e177c341ddf0d4d9,0x5b9cfc773737addb0009,0x446a23511d88e022857b11a8305da01232bc3e19b82ed8,0x66414db09ab7069b40d983b9131f0c578091c1de9b2024,0xce0a384dc109a84782461789a83e89d5223e728c2b0002009,0xbb640125847043b402465816e6802426adc109ab7adcfaf86227be18afc024,0x20616e438b80121dc,0x626b377790405c27600609900240de0372aa00de38024122904143c4e4d0a084f8b151b4,0x10413b3e37a13b0930414a06dd280e84f8288019,0x4104dc87ca80adb821e5,0x303d8debb40aae1e80048910b26019,0x18e23820b2c03a2c8163638701709d801826400903784e0ab4126082941a38011422a84143d609c,0xb721c740a8,0x2f132c54de1d1245806a87d01aa0d50a53ad8b3801c],
[0x19c080adf7a1500048535bc8e8d,0x5dfefa8735cb3816e0b1,0xcdddf5013e09180de6f2e6b967048cb4adf60a6be69bec0b1,0x813ddb40a8,0xbe5c062dec7fe96ac0120b1,0x5dfee0b6dfba241b200c7358091c9a5ab09196942a0037732050406e153,0x19c080ac282fbd05b841406e153,0x19bbbdbe39658d8ed1604ae412f091959a39537a2aece0c20400006cb8f02280ae000372c8b60000fd41aa0d4dcb2da16c5b96f4d71e16b8b505a22cfce0dbc801c,0x5e26144744b72ca3c123284b9adcc8dfb78bbdd41aaed2,0x187480a8a5a50c6e807f02ae019,0x61d413e091855a6f21230e7b9adb881cf003082ca1e0b1,0x3069003143c150e47,0xce14b20e890934734a781232983b60a4212328946f9cc8e64000476e01a123723970c2465c02de848cb75384,0x20467063720056e8d,0x2e227cb36fcb273789ca17240020d572385c88bc0d510003541aae28,0x17f84bfc406e8d],
[0xb721c5adbf10d040800253328a82a02a20a8,0x5b9003198580ac002206,0x30011048004baa019,0xb721c1804f01585e000220c,0x61d20091078004bb6019,0x30152cb4770ac01238c84738a6c5182308000424dfd73d9779f545d82e9173cb98ed2,0x2e252f080e8b8c5b77a1c72cb331da2c395d425e1232b4c72a6f45638000409bfae8905714fca73219292146c150dfd232000042b386,0x202b123c1ac2ea087,0x31dd9c44e1c07415f043bc6de58f2c8d0056442e5e710880e8048211,0xb6fc43a21d9c44e1dc6338903cb84449a24a734812e3bd1d010880e8416079,0x405621d7a002a042220b,0xc37cbe05ed9cabbb670e00f0afcc382b812377746802b2e64,0x61d6deb7963cb000c5e7,0x6002dc179601e5d2000f,0x19b817e4bec01c6f5ce29ddc006,0x20a99c5b70424c0090b43748032144],
[0x338c9cb0499d50019,0xc0f666ce3104e4c70488144,0x671a60530117fc464dc109300242d0dd2,0x2f130a24de1d12eb08048354048e049d544d9c8eef606ab70c150e14,0x30e96e0b7403f8019,0x19cc17fe04f38097b516a3a2e9f7133a2672ee9f6e23ca271d3670540234c1c0a8305bb49bf601c,0x1875979c150e47,0xc3a5d1ae47,0x63a66028ee400232003a87f4e40bed3959ccba7e71ee0430bbea8c2801c01d3b49bf601c,0x20466ee3721b7ee13,0x2f716e43764288e5190b987402adee06ab91c00d3509ca00702e401975800a84a001912800641aa250,0x5e66dc16f3c8be09a250,0x61dc6058ee3792320f709c817e41505ed9cc82a1d24e9201d01e5d25078709013a3be01c7d7188cc40e74,0x16e438b5b7f08872843fc2a20a8,0x5c36e9a6e08594be0e9f7da0070c52019,0x5c4a62c3134efc1506116e6982204f38097b516a3a2e9f713480a7205fc05417ce732e9f6e241a8048e0d],
[0x3391a2cc75213afee7c33d4e0ce01e00339380031bc,0x5bf0dfc6fd5165b853ab129be1a38b0788eac18a8cce30720be08012e74,0x18780024c6a00931937368b31d484ebfb9f0cf53091c78003d39a,0x66c93ac01ec18dd56ecd83180267370638f008cddecdc16f7007007ae9b,0x33659d6060415e03a8f008d9c222569cf3a426f73ad,0xbff001263e00498edb9b3ac7183aae10c06c6f585a1ca2ef40b44780473089,0xb71a73eef46e88451d48e6311e3ed1bfce9b,0xb73a73e00c8f708fdbf20887a2485dbfcddd,0x16ebb759d700c1004991c0126446e6b80259a00c728c7b8485089,0xc2d606d0863224e867401146fc85d1cc62457da370411b1bc,0x62e5086323ce840191ee12449aa362dc1007b906152ddd,0x18b98024ca0009326b73610c64a9d0ce80228df90ba47b8497089,0x18348469b88ef6,0x2fc012c995a75cf5e,0x2e8c0bec09dc0f3c0732464239d0e2753be167473a27d5b7b9d6ce14,0x19b880ac10a17d],
[0x2fdc73f05f674af1c0c039f80df1250beb991cf8f4a6f6b72df833a46e20214cbee550918056324dfb8f7bdc9bf6f17,0xce142fadc49d29958048e3d6e58091c2500d012391c3011e2,0x2e253329988cb8f7973f05f674af1c0bd39f80de0249bd4e9824601e73899662b616873239f1e94e7c74e372df82ded6e58001d38024,0xb95a4f625c6f537adc633af,0x30016e0bcb00f2e90,0x5f8025933719ac038deb0ae0571ddc006,0x172b38e80c003d,0xcdc40c0019,0x5e8467733a08bc0c0060,0x33a799b018049c009,0x20a90414cd80c0251,0x337400c9a00cfa232004818030c254,0xc78ccfa16333a4ac84af17d,0x1767bac8d0002a33b8968033079,0x2f4200c9a24d0c01c34180a8cf4021804860c4ba099,0x409ee569cb19f44c0009],
[0x415338b6e09a004c6019,0x607b3961330024488019,0x338d34a9a48d1e2326e09a0c20a269,0xc74cd1f1dc343048e320f707dd99ac00cf9f136000271f0ac00e3eba159271,0x19d836fdbd6f160033aa4038e37,0x673069272885f4d12e7e77cbd282b8f867cf89be5080a67093ad801317501537ba01b3b1,0x5d9ee0c6dfb8f1b891e4,0x18771a55ca2fbb33749e25ccf9f1393a49d2408a83105de7440190153850074e74,0x5c36e9a71309d5f68f5f,0x5c4a6aa3539a90d4269e34db734d30e510be9a31cfcef908a0571f766719cd3e19b84f9f13c000271ee64,0x2ebf7663705cb34dc,0x172d534cd6025f12fceadbd6e59,0x18e9c091b826b096f4ec9b824be233824c0130f284437f9bd601c,0x30f302c5359b953c178189882040096e5024e9900856ee8149c6eea370a3ae0012151,0x61dc0099d93efdbd64c12354c721e53b471837ba766f41,0x17128024d7800935c8024d6cdcd6e0c3d0d66f36781cec9b821026f593108da093004c3c9b82102],
[0xce467a91d43583e19e4aece76d9371d6d1bc,0x31b86fd4f521de1238eab7e41110797183905f05136,0x60bc0093628024d84dcd9ea4750d66f86792848e3ab39a,0xce9dc7410e01b8180520006,0x410518b0871514526ef6,0x81fc1891e63671b2c4ca10e0030180a90296,0xbafc0186cb00600f5f3c00c6e899d1d5b3b614c826400c26800608be11a22f,0xba600186ce0060018a9c0379db0a71c1c088135b99e4f226878288bc06ef05,0xb8940186d70061b5276e00c368b93400c18c726843801867a8f38018aa20b79db0a7dc1c099,0x61d6e5101eb819d5ae44,0x6002e5101b821e4b0f05,0x5d54dc33701b76152df600482de3ceeee,0x89c6392dc383189b84dcdc16fb003031808a,0xce9dd64e0633e9b2c544009,0x2082700b7dc0126ce2ab8a968cc085,0x81fc1891e63760064dd305f3419b44ab42a8],
[0x63a6009374c3960c600c6e89a19d5b3b836e8030da800690d0aae3d0eb66ff3bd001801c,0xc3b80126ec0034ee0dc000c36bb7e4ac14dd90d0aba7aa088042b776784e3785742b9bfcf05,0xb8940186f59e11bc9b9a009377bba00126e6006043801868c8f3cee0dc600c36d37e4ac74dd90d0ac67aa099,0x66c93c301ec18c01339b831b98c586edb2774ab407ae9b,0x33659e180e9cc62c67aa3a426f73ad,0xbff00126fe0049bedb9b3c377a1b99bd73ba0b4398c593089,0x2ebf0ce3745b98f3000082a1bfd271,0xbfc0150f38,0x17129c1df5c7046e6801831eef86f23bb9ba1372,0x5d3019c0150572460eb8,0x2e250ae1c34054f7975a0031c88ed68acb84c2b8de4,0xc78c598fe7,0xbccc59ef5f,0x2f3301d0b480f2019,0xbd08e32716389cf585aa006,0xb7e1f60dfa9ebc11dbbe08789a1c4e542e530438ff85b13bb70681bc15001ba6f000403717f],
[0x2e547d837ea7af047768387807401b04390045b601b03cc1e20c4ec57ba86029bf3c5,0x33246dfb704e3270716f0019ca0019,0xb789b86dd600c8694e4a72200d9c7db9b3d7037bad03253c6740006ce3871004e01bdd8e00900d82a0e153bb04390105c33bb70681bc13801b,0x1710b7521891f000000184e81e7a6e4a8c272ff5,0xbdddb9d0c48f83a484e8ed001b81e6676ff5,0x2fa781c808829c14ea6a1cb801272b8f80001bed1f071a37e4162e44,0x5c98dc66fd0025e3b1e56efc7a5b82efe703398c8e1089395c221feae9b,0x664cdfa004bc75f5206f7dfc3d48e60797319cba7680097a24ecdc60f41,0x678e00939b8024e68dcd9d5bea40dedc10873fb9e6cf5384e8024ad30f523b4224e63026,0x5daf3ca82e824c3313c98b8824c06f0f79e44675d6d2e0,0x199ecf2a0ba19b0cc3c74012e1e9e44189c50042004bb1402b3c5,0xcf603367400cd9cf5b9b05d0498661ca20150cab911d0c0937efb928246ec7004b7927911f2,0x2e567a03ba23e6e0617680dde0af5f,0x174c06c40421b10d880e82c00b78cd0bc00f20b703cc1e4362f446ee8244038eb8,0x171282dce927466f982ddd2800f05bc7d1dac0b700937d8ad800c70982de3342f305b82dc1511e7,0x31e38f9bba05ec01c],
[0x2f330d885805f2e14,0x5e660067568bf1e0adc3,0x2f423aa9d48e9e01c7743ba01502ff,0x19adbe2dbbeea9,0x186bbe2df3535c,0x100c8311bc00c13af1d6c038fce7098450246024,0x30f901080f5da10261813ed007affa,0xbb5dcc13d93ad80843693cd8dd9d3c06e03d7cf3d3a006efe76ecf3080e30501082401512003b23ed00192e0,0xc7d40127467743a35dd03080d23a40018f38,0x605e03a7318c2dc233ad,0x667ae609ec9d780421b49e6b819cccf8b80a4f3081430e03c82400f208800c80840332003b68215ccf1f671bbe2801ef41,0x633706b0049d55dd00a6188ba40018f38,0x67cc7733b81da8ecedcd9ec9d85dbb3cd043b8d00427583a6003dd680187163d16006f1a004c74800c57580a4f3081a31401082403481a1,0xbfee7ce1baa33879e3260fa6f5c2a4272dfe,0x31779f386e80f2ecc8d23b41c6007907d00241f4dfe,0x67a0ec18ab37044fa27d6e0cb34af71240a881e6248151],
[0x17e3b70034e01574a84a827201c,0x5f4e1303c11dfc1ac0d6a6a1df00127799f3b76dfdce34a33cb3659a57e,0x66b608a031bcf013edcd,0x30d7995027c02ae37,0x17e3b7d408c0636e5869c002e14,0xcd74f1d1e63c59e2003808a0318025cfa09f,0x5c434db14006ea7b50246e086aa7a2eab01bba900124c723cbfdcf107796f58005feae9b,0x17bbd36c5061ba9ed3efdda0deb26511f263878b3be4ed1c60f447a23ad9bbaf41,0x2f718e13704512dc17d4be8a0c8f367400a1a59a584004be89fee0a69edc4d9ccf0ac7a237b9bba151,0xc40401279a7040024f2e0093ca3735b8206f9ed37061e81aa8323cd9d56e30740002659a5876f593348feff73c89e15b82114,0x2ebf6efc3dc1da41c1a84764054dd1015000406f17f,0x2fdc81683b483e35370880de42f26c6ff370c0f2019,0x5d9ef400150d58054f38,0xb894f4c7a30151e81b9b1f476b45640553d270383b48443598ec80a9e50ebb,0x18f18d7000cdcd,0x1767bac86bef5f],
[0x2f330540d8800cf5f,0xbd08f647af3d64f586ca006,0xbbfdd7f3ea0e001be7d20218c981bcf587a06ef9ba406e1b06f39a3c07406001bcfa092e4251c781bc1511f70a081bc00317f,0x338c7a0370658817d7468084c040066e93775b86f38,0x16e9ba627d41c30594fa640006f836008407460501d4fa09344281c93d50032f758fb8214042e1207980640df3c5,0x20827f83704f646ec34a8594b2c0061cab77410af5f,0x31c47421f04f7c7bb3dc37367d400c037cfa404209c71a01bcf6a7a90078060dde06c0d803cde0c6980be8181ee606f83600840de6082cccfa093a42b1cc01bc138105,0xb9fe06c00c14600de004dd10008a3c518dc1,0xc039bb30dc6ef8025bceea47318e91db61c97664268036deb0095380f8e009,0x30b58f0cfe9ed6f9e8fc80ddd06e836f1cfe8114eb60e48025bfcfe7,0x33df705cfaded616e037ba35becddf73300e9dce03779e02c406eeb06e83834054ea90048355f340d5,0x175fb71a0491e9731928000c2926f580ddb82ef4037cf829c0e70,0x5daede970546ddb8203d6e8b81a814efd004b741b831a01493ad9bfce9b,0x2ebf0030a62004dd10008a3c52adc1,0x175fb6fc282f9e8f4b98c75a0060144d1dc9d1f78fd5380fb2009,0xbafe7c27b88381e50ece19e39e9cd0e3e02d37d80f4de40373610168d6c0370b580dcd3603a326811411a03727880009be4a32188ec000015800004b824a0000b29f70fac7d33e83d34f9a7ca00037fa1e4e85],
[0x1830cd98300f25007873cc290f51d9b7e439ee048d8b775f6d3e2,0x61e709a81800cdea66177319299bf20a69f63905f6d3e2,0x5d181b90049eee9c276aa420055fbb3f891680e4d3c65c0048115cee00931d80302e200931900242dd4de9df80249f4006046b8389c44a921a0ee401215b04504c5dc6e5900002062047e50543b80fc4e9b742bd2c150e50,0x302f9630025c2207c6f58a3c53731c,0xbdddc14dd9963398c778f54700003de4a08d70341e1c0006f6f583d9dc67eb,0x5ca939f74a467c054f8b792b78c77e07990281e5cf60066f737e411af41,0xb951b7ee0b015003233e02a0d9c05c054df69733b401da43a1e148be0f002a83106f017000905c3a7a148e74,0x16fbb7a5bb229e14f4099d37136,0x5d30dce7dfb98c78af547001fdc378e5176641e1de806f7c183e5dc601e,0x17b4b82a36edeb7df81e645edc16e83d520f2dc13fbb7b9bbaf41,0xba61b7ef8b7318f21ea939e9d9bb31ce8dc18fbc7e8114e11,0xbda5c1535301500300420216fb5375da0e0e90d0f2dea939e042c2b800208500637f810a079,0x174c4f84f7d0703cb9dc033c74039b9c8805a63e0b898d42dc16b31300e89fa08d27a00009ca4ac21e8f3800015e74904a000002974902210060854000064ffa0193fd0054fe80197a69fc40327ee73637f80bae74,0x31729d00601e4a00f2ec398c7a326a8d8b775f6ce90,0x18243d01e123d700302e01aa019,0xc3ce13401579b3c94bbce631ed37e4542e12000b905f6ce90],
[0x30157d49f069c2773a3b1c95bf26fe0061bd40126c50049af29bc6aa3538024ca0006046bf34c585e1728b8389d04af2200f7401216104504d240a08104442ba01080f4063b81012e9b742bd2c0ba019,0xb8950248063f41f7db9b3e13e241c0f3a7760cf1d0ce747280169c0402a6f80361b200b46bf00a85ac0726ad334194c08a08d02119042e26380b705acc5e5e428002349ee00027592c88863e00000590000137095b708102000,0x5cacdda09200adcec14209080ddc62114802055c03208d,0x5bc4de06f03ae024e8186f9b715c58dc56e4bbe1b8ae40748b902714e407d6beddb84fad,0x32f06df82c6436ddb0e10485bbef4e6f183d9ef7042090b73c2380377d337fdd1cdcf046bfbc236f3f,0x196fa07a0e21cb0e1014410e1cb043c8c41f8df07fa021c38a08a016821c3851a2055821db9e0b19f6cf8c1ece596f18001c1adcf6e1022824408a,0x5c8cee181b07461da12673f3ef81801d17150365f36e9c099bca1d040b18fb0006130f9b0468065f371fb,0x62e70fe058a091b9a1d18768499cfcfbe0600745f360007cdb89c1621ce058b8b27da012045381e7da01204537f60d408a,0x2e7f81b02c40121d700602c63ac1d700302c40130ad70002c5ebae0e05882369c4f7c046cfb802a0b18528064024fe3,0xb9fc248dd900644c640c0b18fe02727c0ee3,0x185a8491b7e0b102107380a20b102102c407f2f205880d9dee0b101c822805b1fd8f60049b9e03d05880dc114e868d2c3f811401285338a9ccc08a00938a839cf9b40f0229030dcf970822824ae2a05880a1e960b100cb9001620190450004114ed204500d905a82a7a5b901e970db,0x62e68306f9cfc039d0700210049eb606c00900d9be93ef01680b63fae5c74307380d8e860ea209e40e08d046ba1839c0000e5a08400081b6e139b0256000,0x2ebfa7237e5e191d68ffbd7406f1fe812b7ac048eb676d8005f34e9b,0x2e8c8d70091e4b1c6a17ce4dc26e048d8b9b5d6ce14,0x5d7f4e46fcc719ca4e51889c190110024042c02002b477007bad9f34e90,0x2e8c8d750be076e7b8d8b9b5d6cdc3],
[0x2e2541fa0f10728366e6d3920412e8004be05c4cded93bc6b9bdae518ff37b4012ded,0xba31dcc03976880fe4360397ba3c301140f9962b94a3b0e3570e37f5c1b20978904c400012e71a826407ee9c8af39c41141da7f120e40008366f6c8b80510987204415c80dfb86dba167e53f1,0xb89508adf36e680fe5def597ca3970072f9402b83e4084dc207b0109e480396ef04ddb8403f6fec579d8c0000ed37f5084dc2,0x10a40521baaec19f9821ddaa0870318090275072095048c548e8e,0x16f7cb9422884b09505165cadcd9f9821ddaa087031c64424613d,0x18bb3bb02041420a0398854811b,0x67eb0b60f18509cecddf07cb745c90ea7749ba227e814b153bd8428720a428c6ca20d07215237fc085106,0x18bc2151be606379487142280519fe84503c6f1878c21383ba042031c1e8396dc976a85a27ecdd20003d85ba40007dbc0a429809c,0x2dc877600243f9180,0x181c3f8241720b0a14ff81f2de701d053c03285a0fe010a30001c,0x179abfa10badf3007878260e1c5028821dd22fdb8673d89be809c72e027220edc971603e67ecf616e5b7f4246155,0xb885cc11f46efbcf40851347b83a4dee000f919bc624133f4722371406ee91,0x172b3b84085270746bede300f9c,0x5bc4de06f03ae02c0866431b7363e8dc578f0271d000008843d842290349198271d1a1149fb803c115108,0x16df8520290f6f0f338ce7ee1777783a463dee48091b74a39af187b0c831f82dd201500a9d4303a0003a4405409c0ab80ddd4201c,0x42ae15715688e05540220ab830605a02a4363d0c3cce339fb85ddde0e918f7baec246dd26e13c61d2202a750baec054f619063f05d42f61],
[0xb855ede1e6737bdfa800e076f6c831bb6fc19ffbecc02b105739c5adf6601c,0x2e257e821c9e861e6737bdf9efee7c703b81ddc8de400f39c5eb00a8a008002418ddb7e0b990000ded,0xbed5b80e176ef87a5de8dd107cb8c5c892c007cb8c5b92037919cff81f320979ebb55c880ed,0x202b6e33f81e12ea86e5810a034157,0x306d7f421ed0f0dcd00787803d2ef474883e5b84e446fa4fd9b85107043b9ddd50dcb07c80001f321d,0xbc7dc40e330078145c66df49073715e9ee337100271b8b40e43da1e1c90e488b03a21c3d403816a1990c6e48783a1750a8dc2904a06000015b0ac392283c057a06b72681903a742bb9407215704e502ddcae85,0x18c12205be6e2085a3799be8e3e839c1cc072e2071f015d0fc0427c9a1d5bcc86f434b71400086042bb70807200040d80002c8000,0x10380acdbc332b15837a00e0df38da87803dee8f907b8ec246099,0x31a9a0246501141997318b01f4c08a1523d1807b054,0x2f0e714bb980e0f47045072283ee356ef82666c619903838ec7c740f70e2229cf00997528265cc4ff2,0x1867a235be61dd86a07ca80a8870ee87168214050d687b03ba1cb04c81083ba1c804cc83c3ba02d04c80541320a882903841330e605b8265bfa09900038ec7d2099,0x5b7e2b915cbec21bcdd26e63cb007419f8ebbbe056c09c,0x3411a03d018138893776b749b9809c71c42f1ba5485,0x5e1cf8486707e006ee530da4848132e816f1b730590099,0x10950581c04dca04ca26676f0ce0fc37301500999093dd1b99420,0x30b974787ee36a114a09b7c1ca60f601bb94dee00f67962264114e65449bf3c228eba07b38a9bc6e1ca0902a1b9ef3d71c3901bc60f6],
[0x17b2b829f9e1f504502adbb6e0d04cb9da860e59045381de681670453e9823cdcf0213e95be2f2b,0x30350b0228913edcd74787ee36a114a0a37c22140f6055821c1ed10807b3ec913808a732a25a08ce380fab965c800a870e0451d740f69f1b73c2da08a,0xcbe405609c,0x17f8c6302840870ff431682c08773222a1cc801576b5054236024,0xcc002840bd778c851e2cfec091ba943fd323,0x172d22b9156e1e8c6007810e0c686282f5de201590a5059d03368,0x3407a08880682f212,0x1a08c84280ce1e776821c408e6f102021c3f6dcc45a376c2b3416740c8d24291a0,0x181a8afdc3cdcd6e60265cca0ab76b3ec83f70c56e6413a43c087,0x318304137aa26e1946e537c41142cb,0x5d9718445ec0300481dd08d475c32e087,0x5dd4eeb10506763642cb,0xb6fc1caeeb012082a7061a0095230e8302cb,0xc6140748c600e009041504e0fdb87c346087,0x2dbf71d02702cc1a6,0x5e5edf502350644081a9],
[0x2dca467be8519801c04e50644081ac,0x642a8cc10544dc2cd14873239903641cc825c12c2cd1b2,0x16eac57257c8cf08d3710427495740ba04408e640ddb99003cdff7ba0479f0ef87,0x5bde02446c37a1f788d56e6a34841513771e884292ae8173e3a0440812373206f9cc801e,0x82a41ca02b717046838212a,0xbfa9bd016946f08c82341c4,0xbd9de4004b0b33b201741c76e904a82cc09c,0x8329e5e1bd1670271ed4dd5023012dd620ba0e502700b004b,0x832805c2ce7b5027039a04b,0x16e523a91cede8a18a39238604ba0d02e83a009c,0x1015b83dc5c1d3,0x5e5e2ce7b501183ac009,0x5c7e8f37d0a3c04641d9,0x4152046072b8b83be12a,0x2fc681e3c801388f0472237811420a76400ddba4fb70828789ba507209523e688f1b4,0x32fd6f450c51f91c304e23d91da8e1045082a834eb17db84143d609c],
[0x2eea015b8e91bc8cc04e046806e1ee095508416e2cb,0x6310e6a01d24080388e1469027023541901208103e201e,0x2dc879139851f33726f207ddcf0f466e50b2c2462cb,0x181e3dbd20409c47e46451aa8c67e122f6313400000381dbda1237b0ce91d3e1fa6e20731e1ef0f747048d210f870003a3a4840a8046ba3806ee8e0918b2c0002cb,0x5cb4fd0485bd0d20a09c47fc6451b68c97e12302312f7f8153a2a8442078f58079e088ba05422ddc0ee3c7b0ce91d3e2157323a7d162ded,0x16dfb7a5ba8dfa16a0b51e24e637a337c45a318f,0xb729d80de17150805222dcd993846a21510a07b3cd0402e40,0x2e396ee017a86541b,0x176584c006e91700e3994048dcc,0x19a5886684608709507d683011b,0x318501ba4740382198eb87ee846dcc,0x5f3107b48ec8d522e9116edd0cc04921f7a3c8587d82216e20731e1e0a810e02a1d1cf877474909d1c0a874702a261a11b,0xb96a8689236e6c1ed24123548d2451bb6e8a7bc3e8c3eae070e4381c0481c578207d5c0f21f7a3c8587de224782039c1ceded,0xd099d782130dd38d410e142031baf05b4dc4,0xbfce21621f109b710084e81031ba3a09611e,0xb80804892c6f40091253220885887c426dc47efb712218024],
[0x6444e17a09bfd9d1f236729b8c9c62e9d494c435ca6e65819048e4420996e7bfd9c70ece0544159c3e0f9,0xc889c52fcf11139d9fc4f1204cba2a84ee637ced085b9e21c7d2b7c5e8cf2b,0x2def6f0bb0126a9326e6d05003c222747c8d9be1429497c4368510460543de284e099091c885d9c123,0x334a70600ddb9e037113873236c11b,0x170a8b74152f2091185a042608a057822845b42182abd19b9417b,0x2def109a4f9d8093b88782a222a1686ed884e0ac0336e7b9c4246230,0x178738a411493b6edb9d9b9f44601e822a73740479a08cc07afef0e60092854f2b,0xc33d289435045371d2821fb70e3e4a00b1150b43bddc8100504507ec1141fb8195089cb2e597890055c1ae1c0b441f047208a,0x5c2afb06dfc2d815731a114411dbbe0876e8b921d4ee93867224c06ee7604e0ff85b120a1143e95ba4216752c1e8457106,0x664a12a0d2a52a0e2f2911407ec1f93fd7fa50b0138f29912c8900841c502107eddf0dd207b4da9ba408744b02728561cb0ac800013815971610105c209c,0x5eb4dd46df8109e3b2316edd0b63734127bd8485e682e401bbe99be2f46747373c085054,0x5cb4de14a841c5c861dda244434084f640e4390286f1ec117021d2349140452301ec81f572c884dc81436a1b40645d408a,0x4248f3117480ac1322e66e604a81322e3,0x10950af21c895601b8b805c0dcc055d081b981fb0fdb7303f6087,0x62f0024887821c3f704ea24b8f5b92dc4,0x170ab76a06d4208ead0a810f054],
[0x17873768248dbf773376d2ad3c96f18079ef70f77193fd9cf0e8e7c4257c2540338cbb98806611b,0x187204a824e9626f9c3d81f8df00fdd0e12b8e9d043a564084df00213a743f743877747c9d3b234031bbc403cf9d,0x40620ca0188bb1c12087,0x332b4b404aa1d0e2c,0x1018b7540622ec70484692d0eac08a04a8451418,0x186184b52dc12a01bc0312d6eac74087ec10e114,0x18bc009221e0247160091e4ce816e638f5d2adc4,0x669504901bc689b94ff2,0xcc95b949776f9b7312d6042732be21ccb449,0xbcc60930d67f9398de92087,0xb7200bd2636f53d9244c11b,0xc2e439003d04380e9c8808a18150a807b054,0x2f0ea1c80cc1569776ed872036808a4ab507dc6b41f7a73a3d1320370588721c1a1c80e10c2080e305a07c8c53061cc913260232e09911a39892fa11b,0x61c8dca4c337cdbe0ff475625ea86e1dd4ba40143ba0874b88108390fdf4acb730084f3aa114014390087490077519208744e3f7c3961a10e4370a00a1a10ee868410e1c202110346281a1,0x82a4056e0c8930c5db9411b,0x6877186043bee406743a7dc8c745de23a],
[0xc129b81044,0x16ec372932498f6f426320e2fb9019d0e9f72320,0x415204671d0090646dca,0x82a5c72e0c4c600905eb2441933729330e62,0xd0ee5f4eac803263e46e02411bb90e44e32c09508ea955447,0x319c6e02649b88ea5,0x32fd4d0a679bd099b6f9bab200c99504c809246f495721827244e32f,0xccf806e213,0x20ca17c3771c13126,0x40560a917c38b842612a,0x109526b425a9aa060a69c5af126,0x2dbf7f02631c909a701d0cc9cf011b,0xbfcdf7298f794a5a03c0042885a6a919f43c0f00ce023c1e008f511c03c11e,0x2ea26e0264a878f2e,0x16e53729bb09b94db37a1366df37dca655e521fb0f78781b9296b0f0010a2169b046950f1f7233b,0x20ca8654968234ea5],
[0x3188096a6fc1830e892d084de4c11a,0x2dc86e039853302287af07d4284102a048cf9b95044787810a62a024,0x67ea9b34cdccb03910cda1648060309298aab9f1ef73f40a1078db884101a0c82a0309c57d2b7fdd1d3be6ff8109cc53d3,0x30ca06507805f7110,0x344a4dfa6d838a99e9be071404896ea1ed2f245092c7af23602294b674aa12c0493f020b0d29b8811e4e5cc54084e8e00f3a39b92f877473e1c08412a,0x2f1088b26e53430180f64336978e3d74ab71233d4aaa550109bfedff,0x1701274539cde84e4445d3849bc0e2a6926f81c50f607224b2971a1ed2f28590cd91424bdebc8db914845296ce954273d283c6ded9f8106469a024,0x82080bc02b70626301e11260b48da1e5c11b,0x16ec3785b94ec04ebc1c600c1e04ca82661781e00fd83c221743a470bee422836e,0x5b7f3317148109bbe0ba6f3ba22660ec805d0dc64140ba8393a94175106,0x3332a1f434808c09c0f03971dab340473bcf83f6f3ea2dc32c6ee09c05d3ca4426dc905d3b540b107a,0x3332a1f3756856f1e79f23a9b9345b1bd4679b9404205d04a9cb812a,0x16e5278d3c0ec04eec43de52f296e4bc79daaf3e9a023b5e7c1fb05d37d017507aa2dc32c6fa09c,0xb8e437ae0c05d469608638009502e9fde11b,0x4194f1082550fa1a4046a15bc79e7c8f31c34678138f2e6e784a9fb612a,0x16f7884d3d8ec04f4c43c3c01fb04cbb55bb6e5c6f182e9cec02447b45f9e50389],
[0x2ede02f38e81749988e38e3244c11b,0x5ba71ab6e927a53ba9d70e00091336e760e400ddc911b301e8271bbe2136f3ba203f60376e947e01384251c7d03dba42160e641c9b949f28393a943bb106,0x2dd872d27d5be73fd10987153de9e60fd87813b41e00e407168d09a404e08a03f604280287ee44609c0eec82e8d00a8103c016220ec847f87edba41c50828715b841fb0f0517020a1fb08290ac73009c,0x318e6efb8a9ca6213749a69c114e5371546d806eee3,0x2e157e33c804269ad0450c0415e2fe004873236cdff7a300dc25417b,0xb7281149fe6f0bb001149fb6e6bf3c03cf3a109b76d36105670e084e21c009,0x2e156dfb8a66689d74d9b76d2ee099907c195ceae7570e27edf353630383871c7639b01b8730132e7804c87327f32266ff8265cc4ff2,0x30d1760281287e1c800f07813b4f114e126f27e7410109a5e9e22e4307e483c1320420f008f5c760fc87e0265402099054026520a09905b826510ee3b0f902640001e088ab8ec742099,0xd12e38d0fa7c4bcadc9c01e,0x344b73b00f5f7ef15981090c236f2b01eb70634211b,0x31ab9a325f4115345004bc300120f99a1b9480120f6812c3e941a02487d2829c0ef1501243e811af497b0b98e814e5d,0xc2e43ea099a02b970468e4072008ae0b00a872cb901cb2e1c02141f07670320e637c4084f606e4c6b008541b,0x5ecae0a04c8271bbf44271ab98c7494410543965b9ee079448235c38f886edb73c1ecdcf,0x18d4bb993e4099702a71530121b114416003cdd072c82283eafcf428c1f076c42e1d3c0c8398df1019c6b1c80df100f506d41411b,0xbd69bf12017150092230e631d55106886f12944a829c38ddb83e0079b9ee26,0xbd69bb2e766efb8d6884e631d680dc3993f97f7b7c5be2ee3506be21cec2160123c49d9adcf],
[0x18d589014089f5838272130c2314b1254129402d4a200f5ccc935499399842c03770f228913ee6644680010a800040f00008683b92188ec0000fbd0e6287c254f0f50e2865e1e00008f3c3d42ca13787c6a942011b,0xb969444df3120281d3f10704ea26244629654a9a53405a947112a4e124c216487229411a890000215c000821000110c7c0000,0x335a7063b980e0ee66efb9d5cea4b5793c1983f9362,0x2f0082f28a1be738a04cc10222a06c0fdb7c0132dc70fdc455fca1ec10987b1c58213a22488e24f0fc87e38f21cc4bb,0x18c18209bd5137223370c115361,0x31c18c228ba01930308d475c892087,0x32151230829c274da06cb991f0c44c91548a82cc024,0x176cbe89c10fbc51a373448c20a004d33a0980007323e1889e024,0x1054b721c5c019,0x4152eea04138b80961260bb9148032a3a,0xbe341401307d0a8f446404b09305dc138455,0x5e26a3a6e23b61c081230fe46c5d2101a,0x607944d800092547b22b750809146908a5173af024707606cb8f1cd645b8edb7edb96a43a26372e140f17021048e3f7245,0xc17a8bca467a1c000492a40915ba84048a3784528c68bae6474e513846eef17ceb81dc3ef9d738b87c408dcb7359191b96f9d,0xd0984261ba7af00ddd0214200abaf05b4dc4,0x2dd51820c11d830066e23f7db88f260f552fe97e286],
[0xd14060e307012293e89e024526488200ce3d021484dbe8024,0x322270bd04dd1f05a6e8c8d9ca6e32718ba7549910d729b99606412392dbfda4420996e7ba81c70ece0544159c3e0f9,0xc889c530326e7b709cecfe278950c1c0f10e043b73de68f9d0f687aa69a1eaa5f82283d411b0f502283d4f2b,0x345088c8c1c04544f52c2955b9b414747c169b852366f850a54a510da144119c70f78a13826424725ba28c885d9c123,0x6696162a1180643eae9e,0x66eb29b52f00702c4dcc713b730204087,0xbe620f6a5e91ac46e86602490fc46a42c05d9ffbe3224f105739be31f193d6,0x1712d0d14c8dcd83da98646b11ba19b81ddc939774fb9c5c4ef04a00c87e23521602ebc11b8eded,0x2e396ee017a865361,0xc70426003753500723aedcc,0xb855ba8e0b7dc41ec06624c019a9aa9854c271c374003c01e74146740b544c8938055c6eec5043b85015001c,0xc17a868a706e6bee20f603312600cd4db238a613ab28a4ec6738c876712dd000f3de1b8e123,0x2f5a6e336fc084274918b76e85b1b9a093dede684707a83d2dff2f4b01207f269afb6,0xc7c414013053b41c5c8623aa24378e448eba0e43bde86f453127821d4da16204528c5ec81f577b884e3d8f64055d14c8ec08a,0xbc3a1f0dbf7733815b84ddb1294f25bc601e7bdc3ddc0a08a7193fd9cf0e8e019b9002540338cbb98806611b,0xc39025427a53e37cdbe0dc982d38b1b841fb921bbe9d3a0871295125e9ee9d00ad0e1ddd1f274ec8d24b6e6c0213bc403cf9d],
[0x19ad41240660ab0363b500840121294359ca6e53043bec9e4edc300907f1b9201c,0x16e1bcd5bacdc354137cdb9800f6e602add58087036373003cdcc00ab8b1c58e9d109b8b2890e6500939944a4dcc054084c10ea61a143ca0427224,0x2dc8704b72005cdd96e439382040096e1c4d83f9445,0x19fa89603741c80123c0e402ec30d54555cf8f7b79e878dfee4c723cbd41d86a8872a847a89811e7c38065d8af2b,0x31017d1382151711712c095438ae45007b9c4390e716e4bbe9c40e71793371dc8a1aa7af28ddbdae71a2fc4703c6e716e493348fe024,0x20a99d800905eb244241370c4bce14,0x68772fa756078246eef5721c89c42648500c88e9bf6ee5,0x6338dc09818091bdc12a,0x5bc111d54baa51c10a916f9bab03c000c981c8dddeae4304e489c426488,0x2f1f0212a443c81ba007bd60012e5c8124061498de77de3899ef6f3d012050802adc4268122dea10187628091c6e0247d50109c29271,0x1865032861b110,0xd129b921c554a51a40f602483ebc78049228527bd780f145f019896dcb80246e49358922dc4000aa824b801902137ec03cdfb7a7bdc9d52ec5,0x5e211160212a5e0301ec76881ec048e5c8263725b891e27473eae3ed1e4,0xc475bc0aa6551b82153b1176e4871553546903dd2da74cf9f03d8001ce307d78f0091b92e279142949ebc078914d17c06625b72e0091be8ded6e49364928024,0x41950ca866c968234e37,0x2dc309801fd5580c187443364b421379302643c011a],
[0x16ead129558efa109ba75e4c08771951a5df4e9d722b99062107d9ed80ce76304400cc4a00851e4,0x179ab780066ab270400ce22eaaf77d084dd3afdf7194c0e35eec6738bbe9df4dcc702b915cc8e3c019babc246033,0x104140e1c18ed5036482d522fbd01ec910426e93000125de4edc313207f04c2e14,0x16f03cd5d08ab86f98271d8e213883c0180d809c6f8084db8e1fb80300ce2201c554d51a1c58213a22488c02a21305408ddc8711004e2901c86f28082884c20a49d,0x171ccec00e007687302ac06eead92239d403ce820063a083f9362,0xbb6623ae7955f50fe1ecdf0788821e1ccdc7109807955e0427190961be0261109bfd008401e10980cc0180e110982a21f821300a848c03cf11,0x1a25c71a1f4f89795b705c9c11b,0xcd6618cec36efba91b820f9826bbf5ff4e9b86d37055880a86e6b7adc9c01e,0xcd21dcc26104cb815b9208a019b9020b0dd072cc16008507c25340c83dadf100ac6b28a61ea00ab7c5be2015,0xbd69bf12017150092230e632505105d14e597894a25588e1c6edc1f003d289,0x2f13761bcedd86a887123b0e15aef400946a1ebae0e019887001285a7be1370114f7aa2281683f92988528064024fe3,0xb931bf10248f4c819ed71fc7f082727c0ee3,0xbcc9b90e610198031dcd0a37028025f10e447a4378def0e44771807803ce0401987f002aef771bbb1410efb6,0x30387a0464dc5400901437743f8ee3761be2042c03d,0xcd6407eabe03600cc4800150f92ae1c0b03354e80cc35a015545aa0a17c03683ea9f002aa761143b5007ae667193f65ccce6671929614aaea07333af1c3c1f50fab9994500007c921740000b100013889524df2518001f7a02856cbb49c5003356b2b4d5a0e289d5371d59aaca7143d35c50dc97143a1558e01c,0xc1795b943f01fab040d801e12000543e4abb8d380e556aaa900f06b402aa8e542810803c03672e29fc02aa7911437d044a01e02d29cd4ce01e52d80541ce216524c8e54560007c921800001cb00013ac964000],
[0x2f1300aba01e32009701d155bf31f39b4854c0740091320019f8688a91d93ba7dce4a00c81982aeeb6751bdce474fe3,0x5d18f9e85dc81801f1fc75400e63f4ee3,0x34577018265c940996f3504001f25da2b02664e524671f026407a01582bb998133057923098406ee750a980ea48cf2d04c8a600e0a28446c97648ce3b278b9d4132ed204c80fd5caae204c80a01320190a9c1984c2f9c04c80044c906600782660cc01c,0x17fe2ba1be6e03130b9284c30b471f5159c410501323c8dd2e26a70189928c00661323c1c07e000515a240000f0713200009ee000,0x177dba6862731d,0x4626efb6fbcc755dce9e,0x3100775cc75d8e019,0x8581f80af457888be63aec7,0x5c8cee1189b7e84ece8091e8452479108578c91dba14e57450451c961149c73a01ce6e670543b14150e14,0x60c22767683f0807411478dc7395e809c75a02a1e76e4471c389015011487f0451e9604b6eecba5c4eed2,0x19b702a15fa0a857d37344ece8091e845247910857bc91dba000f746b89c150f3b72238e1c480a808a392dd2a08a,0x63bafb086f4f19e3409c7394839ce4dcc0093be247d043009067de34114043a24e0f401278c39c813826476acda81380126e9371456cf18,0xbdb9cd300b00dac0dddb3c678d0271ce520e739373002409ca2c012013801213e3c69df0ec87a4374801e114043a25a0f401278c39c803609c,0x5daf3290060109ce4dc579db8b0018e5377f393436946173941f802500304cc92113325d707004a86107e726806200600f726803c591003,0x5daf43988f099002400c05406d0018e4d726d004018006132393408400c57a4f54132e550060c59ccf279117b935f3822f,0x80642c0df26e1ac316133b77328030084e726e2bcedc5800ca2c01b1c9a264a30b9ca0fd4617a400304c8e4d02100315ef00304cc92113925d7070049c1c099],
[0xb74db8ce2990c0c65c8a31999bccdc22831990c04146320190be8064066e551133a78032223,0x5bc0fc85890c661c00330be85f603146a92f389e98e0337af05f4228e2708a05f4066105a62d11020a024,0xbf61d8617d5893915ebaec3a35c9e25d11d67683899ca53c08ff3ef28c4177a3b8600048e50,0xb895630f790bebc7162a0180fad219de627f0c005f40300120bbb70a8f1386,0xb781baefe899bc381b8ae45722bc09e042648264c15e94024,0xbc7defb4cb01fcf9033ee247823e2dc8b190753c389d4e01201d37b5eb13a37d5d3263bee14,0x3182590bde40661777a2cba00661f501205ddb8ab1e01fc965e42ec913fc97e8d601202440fdc8b11f7ac4926526024,0x30616efb94de9c0877963be0018e447b237465bb17d729c2f051e28c,0xc3e655d4dc9e88031cece068440c71c0d088006393a546dd16fc8049cc6009,0xcf7dcc13eb8683d3e048ebc0b13a4c50b2a114280e9dc8e38003027063f452720003c16317d18e3cb5c4e114,0x61f2264021518c02403d13200de116f3d02280dddfc04501d011647cb0972e004960604213203d83ea89f021218c1ed20707b00ddd0d463596aca9b92037903b72564e0f6,0x601c264004bcec3eae307eecfe1c680451410024072045590811563001258639de3aceb379d80623acf0300489e4150afda3209c1c1c1f545100250ccee3022c065b824fa8ec44080840a87368025cb8ef60543774084fe3,0x19b72ccd660dcd132010a8c71ba13201b2116df40228a0a7de0455920115636012587b970024b0602148fdd0c27958037244e026407b07d514a04243483da40e0f60003a18a000f6,0x18008469f64ef6,0x5f8012759cceb9c78087,0x170d822e865258],
[0x63820a059f80ea1532dd,0xc66ddd614201bc4a0258e9e,0x66ea0195a280e803811470f803dc70087,0xc3ac150f5f,0xc3a5d1af5f,0x2e8c7c5467de8ef8b6f23c6e39cef9753ba7c150fe2718b81169ce375a5b955ff5384,0x2e2b018b7b282a087,0x5ecc02b454021420a079,0x174c048e3971da5a28a20246b3f8e54744150e3c9bfb72e8a28aba3601e5c78e3c93982156ae01978b848c02af177a6bc5d6a800f922b8a0246e74,0x180080183fcdc3,0x180a84b1db0e3c59cd1b1b968ae6e5b848246e375ae8071b86f17,0x5c4ab605ad2d44074f438e5c769690288091ad0a39412c007848c0a21237ce8055b84f2859e0049caf1d105438f2404dc2835372e8a28b1091bf068d8000,0x16df887443b388873b87e45ee1112539a42471de8e80845cd2079,0x30df091ad99c3ceed873803dde321475bb87c151076,0x600211a7d901e5ccee9e,0x66e0b6c9d70001c3f21e],
[0x174c3792432e11191370de2e22674f088db86079,0x19b9848d6e4e1e8704929bb6e4b6e83992432dc4,0x5b7f18b6f202a20f3079,0x206a7a12de007401c007c229bc80a8,0x429138b145bc6020aee5,0xc0f5d4c28b04e0030488019,0x19c6ae04074b7e1190a2de3145c,0x61d524a6ed873df9d2196e202c400c0b1,0x183482c5ffaf5f,0xce616fce899253a85e2cfe406cbf04048e6b83b476e01af175c5048d70e01c091bce0247384,0xc3b9702e8905447356f01235b93b616d81235b346fa4e727393981e5c241236f7048dc8e00f79c51e648ae74,0x5c4a1235c8517971adcd5c23a26494ea178b3f91b8506a0122dec246b7576c2dbc246b698df3991b88f28,0x680f211a0343f9ddb212,0x2e691070089edc162a0bc979ce5458756021c23525e0b1046a8ca16292f04682354655cb04682c411a,0xc775c461750078048138f48192821dc0e5e718b39a401f1de105821c416211,0x31dd82d8a39cdf274019c46c4fee1e7820049f78163a438049ca42640acc4682b33957de0c5a8f546d147421c048217a36ae728da211],
[0x61beb9fa0b881051c264148881051d2740090a3973346b13f899292c27ca4b09902b220445b85644f81590090564be60a8,0x119581cde2900b70f0ca0650123109b9bc01f2341098991bb62647bfbd78150e27735b76dc96eb7,0xc059cd0ffe14a0469e94f4a14a389e10e024,0x220e1073c51cd33370122ea065c32e14a0469e94f4a,0x68dcdda6ec85d42342940122ea1e16dc474a8c5841602473480cc30112510bc21e10e211,0xbdb9cd220e0113ef175ceed08d0a50048bab71e87ec04826485e37102294c5,0x2efb86f0a50416006,0xd1be1bd13714a39917691d0,0x5cd22087b680e976e21189b8a51c4e123,0xb74e8dcffe04e012c52e27614a09f2834fb7281b74841609c8e8027041609c,0x883841cf6e1058102862bbd102881413804b14b89d852827c758bac5f6e506,0x1723388c2eb47b6e2d2202c40426ed86003014ab6fb381e0fe50f18b39a401f1de003082dcd2211,0x2f6c7ff048c53409c5dec0c576efc288daeba496e8a01251c0a24dc418b51ea8f5087091d33442edd05e182a1e4c20b75b882c246211,0x186fbf4178ceed0918a68138bc0818aee9f8511b5d8bdfdb8827c7980990150ba58f58811c0f47028db9916d2e07,0x601cf8a761c6e9bb712993a00cdde419c01d3bb9e3603a7220109d4ee380093a9c1500b17cd8564bed0f100938ddbf701b72ac03d738e14,0x5eb820b5e63de5d58dc50438a39d8f2747393cea374ec7894c4a6912264a328a3a91227f78d514a01ee2c6e839c9ba000f132021d17428e0078565ce5129a448564bf80a8],
[0xd1bdbee02414a48a9768e9e,0x4416fc001d2f4842202414a371010ee27,0x176780addd617713b37eddec180,0x100c8310032f6d01d2f6003817713b00903f6024,0x5c8cfde13b01e001f23d0b148f17b00005e951c430029da55cc04054e4b72594861fa28e000b9cdce6e55807af0e1fee14,0xbd70416fd05ef37344ec078007c8f42c523c5ed80017ab4710c00a75ce6f3071382a04c8eee6e83c10054e4b72594916de0a8,0xb919b8d05b88f00cdbda280722be2dddce34753821dd4e1637963eb9cb201e878b7ec066e3492e38dc3eae14,0x18782f91ef2ec700f006010e17710980cde754290bb81edd58e72763b99624ceee00ab74271321d71c5139be0f2892d818dde2f9d,0x410402b6e9b8ba8e4019,0xbe341400dc7d0afa8465472,0xb91a89a1265f54930246ef572bd175e16de473eba09e2edcb00ab95601af17a0a8a80033479,0x30f0a2f2fc1e861265f6c930246ef572bd175b8919da2708ddb96e0770f8811cfae7d,0x5c8cf6f1533c1a062f7e151c92dd14e278b394c1c0eed27d9898404822605437ee1002a96fd80f5f66223,0x19b9bf417ed0e0a4c3c1a062f7e151bdfde04dd073208dde082640542e9692f16729cb9916eae07,0x1927382dcfd498007c981deb2aa6e83c1288c03d06cb9ce114e7329e3b4805002487e8984002e28007b9ce474e14,0x5ff8fd05fe51ce93000f9303bd6554f30798003de602138400991ce708a73994fd6f60a8],
[0x172351368eb24c840b95e8e91487c339f5d04f176e58a99f56e6d9b3848dd8b479,0x339101d51d42c6123718c206958006a5bc921e98e1f71252b1cfa019a563991d20e28,0xc3c0150c05091b009e874759264205caf4749f252de490f4c70fb891db0e7d,0x649ce0b73f00264c000971f4396290e80a5e85a1da538e9b3b9ce474e14,0x5ff8fd0605d1cc013260004b8f9ffae2774039cc01821374002a04c8eb4a5e85a02d008a,0x312aa450589ef2e80801b911e74ed67d90019b993fa0bbb84db98123,0x2f6c6e9b7ea03617778eca5dbb6f3601b85de9ca16201228ba0fe5667410589b8611a736cd9db8afab6eebeb0033004,0x678e16201d0589828dcd80d85ddcaf2976edbcd801e1777b98588048f2372205dc02a0870b10a3800c0870b13045e98a3183f95a568408a,0x649d3caa6000e64561231593c75d781238a44875cfb1db6fdb72dd8b00d091ba782471fb,0x33d88a8048d834f4302580e6456123159395e3e4024702803c2462647788048246e0790f0049cfae7d,0x642aee49dd05981b2e1300784500510aa004b9542cc019,0x5c4afbc6103735dc93ba6e23a02178dc400a821de04e95,0x172fb7dc056e27,0xbbedbee02b71a806584cdc5,0x1723398057147d0da003c56400f577003d1874ad2b7ba0984d25871bbad1c5101a,0xbbedbd817d6133b91c26037],
[0x19273981cfc04b748809184147d02586d001e2b26e2bdede5a0d9007abc401ee5746352b4ae4e55007b0bd858e82614c7d800217d00cb8f8033004,0x60d217d007aed1bdd0aa,0x346f74d531e544bd200cb0d5bdcf9c,0x61d617d0b1803c024e47,0xc7d698eea70b1abd260a01200cb0edbdcf9c,0x19f330f8074c3861951cc096e91012308e8fa04b6e28ac9c7ce07791abdc10ee3e703bc8dc580875ea8049de08c9a5695d56901a1,0x190a85dc01f099a6c848c1b2f8683b95e1b96006091855c2cc123,0x5b9cfc76facafa8e40ed091b9f4662f862bdc03447c09c7f3c914002079,0x10ab855c55a23808a311c2ae0c107680e8246c446e685dc01f09900483b5d12f8673ec1dcafc123,0xbd9dedef3678e0026933480709d3680f0dc18e6c1928fea3479b31100131952c0b7128fd3510bbcd45e2c19b03c37ec2cce64,0x67051c284cd2661020091433705dea07873205dc2f0009a3f00928ff42e8ca96120eceb60bb802447d4800c03ad9e6ceb601205ddd6c123,0x5db217762838200f003a03c3135e86f3678e002693348084080240f13c10003705dea07873205dc0f124f6e100268fc024a3fa8dde6cc4a004c654b0f076,0xb919b80e0ba4606e9dc8de695240941b2e1306cc521b890dd7a53a0a154f4c0008025f56dee012391ddc91fb,0x5ee31c2a460a24012de66e20a1864b4cb130b9142f0178004d33451cf8708a0091d2aea96e1b7edbf600f7238092992e37,0xc404048c597043ef18acdcda46389c048de695238f6998e270120985da207ba663d3299a28e6e243740494c5,0x17b3bc81c1e17d006059a23c00c19a4478018166726bc942cc09c],
[0x5f8ce46790526e934f457488601e8aebea413d15c90276895d235d6af45082a8f51f82a613b003cbfe58da46b17de0c01902bc98454ce9115f3b96368105,0xce0a0dc17d0063935e0c09c88f3de8018e5119b8031e0a157,0x5ba746e6ec82729341800bebac401ef0604e2faa25609c5debb21f6e5905bf3b218cae8204e370c54ce9ea4e4985b86232,0x16e9b7e1cd0dd97540aec00c17d01d3b41d10e8889580e84ed0430e03b228b860201d0065d502ac7410271b862a674f4985b86232,0xc711c10c6b01d31a18c51c3a4dd269e8ae910c03d15d7d4827a2bc184ed12b74885f5e0cbed895af0291aeb57a284154808ff15309d801e6082cc827170809c,0xb97dbd800f,0x5ba6fa86ed848debc1236f23aedc0e5a573202dc1382c4703cb39b9600f6edd2398e200f,0x30ea09182dc01e09c162381dc4f4bd05bd221d22df69670019c7c006,0x30eaa605272063400054389e00ee072d43711ba0c7705431d23d6f260c03a29f34de4046bdf830148e,0x5cbee16,0xb74dfbce576edba2a0fe5ab007b1f401ee9e72acf0984c019,0xb919b80e0a6ecd1edefc0060c000de6f2e8a83f96ba100c8092137da886fbd0033df9f0148e,0xbf71ba748f75e4520012e7d087048c58e123703c1dc0854887333b602eeddb7134228048dcb,0x172fb858056e3500cb0998fa276,0x16e9b82db7ef51091bbc859520d7453991bc8ebb8ab96c645412316380900ae0a87c63200150c748b5becc0a212309302700ae024644831a2294c3,0x60d22760123a0db86dc5],
[0x2fdc6df848c24c17d04e015ddeac290630b29ccce3506c80329860a801516d00500247410439c9ae9e05431de53706673f3c1a12ec8f007baddba34c3,0x2fdc1608798072c6214880e58acc4d6190ad5834c1401c8abc55ec0b733300815003906c8ab0150afa0540198000a46485c1050d80004120000c225b700002a0050c9200cb231da4c8600abd34000e2864181098f426d71400ddc50e85,0x18755302939031925b74201e2a98f58a8292f0077039701cc8b87703bdf8300e8a105af0c416e4b,0x5c8cfdea3dbdf800c180a55bff5c4f0800ff420178600678241fcb86b8a045381001edee003478801f01a,0x1879d23c066eb7a72d2dc4c2dcb7a60a3824628e6e5b9f67d8f99007bae024701a,0x670a1230f302718d103161c51c455f24b7982ff0150bf68f5afc1e08bde0542f19c0f4702e3399171afe2884b8a1f66c9e9f8be319360a864c4fc9f6601c,0xc18603609c7fe8c95d00e2773980303eae800542e7000ce7330a2d2c114e04007c77dd3d01a,0x61e748fa3a009064a009025898415026100600cde98f481473ff41da6175a7022a7d8f997ce3c5c06701a,0x5d180330f302718d703161f4ce9de42af70f3c1180afbc8f6c7b55fb48701f82a04d4f045f239c4150bcc0542e7dc0e1530004e5dd76024058800277f4875a8bf8a212f8c653b7ee7e2f8c6524fc9bf6e85,0x1712b2a8074ca164ab7345821e601cb1b852203962e314d8822b560eb05c0722af157b03815005760402a1d6a2ac58002a17fe03f5fc89a81500515f9af9c1500155f0af3d792ba29210198000a4948741050de0004138000c5e5e40002e4d6c6dc2,0xd09a2181ba031b8d62180fa75000905b4009,0xb959fc0e6471a07a8674286,0xb739ba8ec1794cc1c24606319e8cf40121ea04e48b050c079,0x345016cb2d860e307a27b2cd9612200f04430138063866b992218ff7,0x2ffb0048b7006e2617fb86e80481aa8183725e0603788e00244c34e60d50b66238cb0781b84dc60f9a16d5029c27096,0x178f8954374e80709c2580f0fee84b32cdc26e827185242921490],
[0xc40450c28670432fd9792200048b704aa261012532c3550306e4bc0dc40e718324205c60e13130d3983542d988e32e5e07064,0x17ec4821ebaec385680e9deb1d67683899ca53c08ff3ef28c4177a3b8600048e50,0x5c1ee0f6ee39b803d48678e01e0024fba8b405f45be01e7dd00000f0dc2,0x326e73d533df7549da48c92629c00116fc971caa1800c03dca324019,0xc4a9996cc87043315ef201e78e08e803d4867dd05f40f00120bbb70a8f1386,0x5e3ef7d740381debae2401d3916320ea701238d1d4e01201d37b5eb13a37d5d326744e14,0x602cec1a67beea93b491924c5380022df92e3954000dfb8f7bdca324019,0x180b44582faed10bebb440251128260001bdaea96e1cec43011e4,0x312a6f0335d9a8e08668bde699ef1c9d33c868f149d009456e922e716f6c926526024,0x5f6ae176e000f6546e317663818114ecc8440c70002f2a951b7466fd103,0x17dac699bbf3eb019b8c61a001515300dc066e3116d00905b4ebc9198b69ccceee6f201081daebc7228004638123,0xbed5c2e01501e899006ef62a4fbbf9fb2e317b132f1d0d08b79eb7d1d0c26407cc22e7fc01e52a80550f00f9743527db8e03700f0169b8ece066eba1803c0f9,0xbed5c52e347eebb0c4c8ef481981699a2cc5761b2fe15a05a73bbb0c0250200060b7dc680a816980245a00a8602bd74084e0e9fc3834066a58004a1edef863204503e5ef513670d00261feddd893bb80084fe3,0x187833999c6dcd6e389900d8f62a4fcfbdfb2cda6673d89984e86845b97002a0126fa0b59b8e2d31683021d0c26407cc22c1f200000f296c02a87e07cba18c700f9,0x16f90d00680e08148d0d5b8ee3e738b9c5c7c03f713b71dce2dc5820453dc4e0157138055cf911f007ba7002aec66e13a71e6e024,0x1a2bc8b5b8edc16e38a45c06f1971839ddc0745577400f415003d71a418e0c6e1e00489921cae34706bf0d28923b31dd0128cc06c78280a002b462893bb8001efe3],
[0x5ff8cefa1acb6a2decec8284b68085050853d2804d50406074a2dc34000701805528e015701ca2cc822e5,0xbafc0662a6737d1a9bb619c88a02a1b88037703bd21c4e15c88d403ce093ff7143e3002b10584045adf1801c,0x1712bf419eadcd0198a99cdf46a6ed8602886f027038049d1500f01fbc10024e71713b7b692c048a4b857223500f385381c0baded,0x2df87d836fdc40e338b538cdbe8039175c839b8b073823803e81c0120093921c91160744387a806012009006d606e480078ba045094a021526c000e3378d006ce3ee48a0f006e81adc9a0638cc0362cd772827281601b15f3b9403601c,0x2de26e1b7580321a567db7cdc40ebe0363799be8039175b8fa0e707301cbd3c036e867c9b3e1bcc01258337145d02284a68109f260006f33c68e5001b,0xbc4dbd6ee39de07f23633e2,0xb885ba92c77253c65c1a0096ed89d1dc742d6f3c5c5c6b04287a9cadea008a0fe3fe5bf6ee36808064114fb6,0x623b48a68237cde74dc5043b71dd8e08a12c3ce815600079d3b1dc80de39123ae8000ec77cd821db8ef9b7393965bc600fa1b0229c950560078228e6208a,0xb885b8d0c47223e2810f22d81752bc02523e7960019c893af0214942214e807718049c54e447953e0401ee3001bb7e401ee44,0x1710b71a58f09a00abfa64af0300b1394640ae639de3d11c61130,0x625548a686b429b9ae447c5021e1a600c13248b5c34e808948049f640067224ebc084eb4a2cb71c012162813b83a214e80771804a7c7026,0x2e4c6e336fe060dc598b003dd7af1d84fba5c01304f71a418c2c4037a5785880754a271a3435a15082007bbdd4ece8079a341245a73471500540514450b13775c950a587fb775c34fe3,0x19e3b44dbe70a770d3715b8f07374bd2c1c342ee70d003d82ef4f00ab44208112053cb929b92fac683b71ce740ab,0xbb5e1f0dbf8b4c1f5c20e0501cbbe9da804217a37d1e3a04276a00f5d78efa7ecbaf1ccc0339603af22a0dc975e09904b003301b39b0066a7c00ad0f433673d75e00cc05019b00c80cdda403372e00ce4a203300ccba806601983e806433601c,0x19ec3465be6f9472e38404752ef72e45f85e80426e3b97002a2f10210169cb8e1060eb7244c825802100d9cd804253fd28ce860ab,0x5e3e3460120d0ddc80429f2067001ef9e019c556376e357968090284ee43adbd40066fab71b80923bee14],
[0x318268fc45de46e45007c53c084e277f2b9c5cb0e3e81fc0fdda2dc4611c8a5dc8e584ba0451b8b03f6f6b714ec2024,0x18fac35801897d874394401828f80dbc68024021,0xc7d61ace810060229d5a00c8943d2c13228f,0xba680690497fb866dd00ddf6efb731d20dc9,0x601c09c0cdb77dd071f96fb006006edcf741b99dccee678bab7d85520196fb427c5fa0060da0019d9a08a,0x30f9818380de32e80a2ab7e63e736961d80e9ebafc34c1c8ecec93ee7254296474fe3,0x300e01fc4c640c00f8fe02723f4ee3,0x5daf439701c575b92ebe68fb80db8af4f0da37245e8f2301e80564a4037733003e4a525201b8049d0c037796b0fa47c0125862c25e5b121000448550498693947f401e76a3b38be806e00f7695281a68d3199c80fc032d2e00cb4ac032dc97ce05f400201200cb7145522a96940065a4a01c,0x33e669bb7cdc0715d6e4baf9a44e036e2c9c9b922f4791ba5c4d5121743003d882012587b716940000890aa153132728fe803ceec2fa,0xb959cbce4916cc6501b20d9,0xb739d0ee0916c85dc228e14,0x16e73a1dc1208a1a60d2425535c,0x66bad436a04799a7a01c16c82282eee95,0x178fb929e321e37f086e9bb717e8120055966cb001bb4f5c4cf9a6f383b4074f3d0f180241f40093c41de5ea0e1a72abfe80320ed0abb91c084fb6,0x5f8ee09018848c51f4e6,0xbf1dc1208b186827054c079],
[0x33d0760b86a2701c500ab72694a30300ab2d802a2a608a311db931380f1805469edc91a7b724f1c77f74a8005a9ef27793bc9dd8a11400cbb15e9e11400e3532948079,0x33d088b00562701140f18054228eaf6e48b65a8011474a8d3c69e7828f10054254eb80210071bdd0a0,0x623ad556a93a11a92df370d51802282586e3878c000dc789c071402ae6c78f3869cb800f7578c0c02acb900ab5180012021530451894dc989c078db8ee5c6e49e44f0a114,0xbfec02adc178638d1c0d4a776637b5c634a66e08109d060420033f0c000eab71abc58114e137f73ad806eef575b37e5fee0d9,0xbc7dc26e4e6f6bc9638d0e2728ce4dc26e0475b3ad9e89130,0x3133760c0c294ef0375ebc0dbf34671a9384c69926b7e1bbe5ee90641a63aa6010e5503c4d9dbba00f75b00e9d53466,0x313388b384dc9cded7288d48698e137098d327b725875c3ad9d6ce47,0x18953591ac2e846af356db9a0157184ba21a74a7755baba94cdc10210019c40df901238c1c26dc2728bf0c000eab74e3dd1b82ded,0xbc7e060e107388a00374e9771a3abdc6911c02148b5e18e3465fb2f23fe07801d38d1abcd5b8413c0dc6b253545bc0dce2d4971a4590f291238043869bf607873680261fee6d8504d45e4ce50,0x5ee2e7a6e452c060cdc71448055b934a502b805450ce1062cb141b9325308f528cf343008500055e4f251928bc9dbe800100ad29002a019,0xc40402ad6d70435a9be74b0183413dd2f0c0a52b7d1b8e05700ab309c20c5c6298055acf0c0929aa3802aeaf6ac4300f3a300,0x19c63d01c0c0a801e80e800ce488548c6028828f75401b1ba406f,0x16e9bf61c66eb500a8bac01f4600e000e6904e20701baf9d22e4875038cc15026a007c94a81c2641323922806c6b01d09904c8e48719bad40003157018c495709f5130b8ce5167bb3dc3922818e331668b3683c03f00c815e81a261130bb94073261a05bb95ae601c,0x31c474235d9be6de675a80545d600fa2b00e5bccde6710380dbccf2370800e44d426a89089904c2de66370991b8a03975a800062ae031892aed3f02616f34a2cf8830f,0x16e43c4c03800c00e3a3464214474db7d8246172854ce51d614b96e6c0241aa0247024ea9c5002a0abb91df380d5,0x5c44e4f71137ae04cac476dc2a4288dcd74dcb9e5ce01c700016a962f836e08168012dcd],
[0xb889c9ee2218c4395f7f026506bb6e1521440048c91b9ae9b01ecc10038028004cef03f91360abc021c60f5f,0x5d18327004b5ce9c2d25a4240b80120f97523b9c0120f6928000158e000508389a032eab706c99a152d8274d8025afe0a86be3a6dfcf4e204552e451f0bf9c94579c690410000b364f41da9c900200000c8,0x60c20997240d55d02e0e7b5ca25c5500a7023fe625028f,0x5c44f966dfb72209c3557073a29d1af341ac3b8c6b0e04723bd2e25028f,0x5d19346694486df7cf0c7674b15ca408a593b8d5c0f2f2703bbddc0f22972037b5ba2e1c6e80229bb6f1205443ca247098045362e20a08a6c4022a97228f,0x30f971038f9e9e2a9710371457cdc5195441d948dc9710003c11a042509bd3e20e7e2046cce5f3804274f3929d3c001762b725d3c01c,0xb9fc248dd904cb77e1eee0e761d2cdce528a04543d4f8ef50a593b8c11b4a8,0x300e80d80320362a973bba01d6702e781ba91c3d4a27333838084a1691d9f29c5400c7b98cb6962e73a6fd1904da08a6c4538a17f4b171a379a72404595b0229b28e26,0x2f1f923baa0338df66efc7e5f1704d6e8ba0dd07485728bd4000ce679363ea800ce14,0x30b58debbe9bb609c7d180180d8e0775eb81c00cd9a7124c18138df67860018024e35741b949d06e660033d2008ae831320229ba008a04e3e8df0008a6fb1f3624600672ab9ddbf6fb4a3209b5bf6fe7,0xbf61b8134575448c8138df978600259bb1ff77380256552506e10025f7ceab71abaa401233375b3cd9d52330000bed29beea974dc2fe72433071a001803739201cb744138ef9,0x33df82d8a9804912c0360092258015a5a38ce062e5877244b0084ddb19b0cc1e1833067038d5ca54ba71a8cc006ee521982cb5c6a00f199bac29a312c00001f9c6745a1981f4224633072a8cc054cea91980005bf6330007b7ec660d7c,0x1789b71c4c22c770d37261662c78b78a9994edc9929ab2a9467e519c8054050015793d29002a01970d4945e4e01c,0x17260d6c6b6dbf900b94c0491b97e1b8340134b37394a28114dc17673d400481fca593b8c0b54a8,0x5c98df88180985e32e34a533c0dbf302ea57d2ea944fc3566bc0def87d37153c661a74b41980a99e6ce777818229b160096bfc2fe98233071a39de45b0af02d0229b52e34,0x178f8a00138e4e754377db821aa9e8c135ba2ea4a42bb31c093c17a23d11d6d130],
[0x3457a6880240d8ec304e37106600096d7baa1a56f261983c0dd86ef2004bc32105147198016a3fe0090fab8d42a62c7a68b899ba00097a3b704fad12389b0056968024736cd45e4ce50,0x17464196884e0e761d2cdd9b28a14c4814fb2f50a590229c694a8,0x1807099213eec392386d0024ddf8fcc6edd06df977f3cd1d06e0400338ddded02000cb7e4552e14,0x5d1803f00480fc0ae00c198002407ed2ea4240b866104d16fba929754839282b6543e00902bbdf0fb8e2a7bd0cc005113600a8cc1bba3337518cb4114ddd6c10024678e3403600e40d82cd93d36e1e06e347668229b6ae26,0x5fb031e18db5d86183096b534dc5eed19689b3ec0eacef01e8b8806ece667181c806e2cd01bb2a8074b3359809b406eae8133ab71444069440a1150601bf3f41f7c0fc03713500a1b760196d90065b58da66d18065b400016ce8065b2ed916c70065b0a01c,0x5c4adbe6f98c78636d791860c25ae0d3a17bb471a2ccfe03ab3c85c4ce90390b3595ab36136abac4ceadf51281a510884841986fd02a07e]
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
lemma fR252 : SectionOK floorAt 252 6 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR258 : SectionOK floorAt 258 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR260 : SectionOK floorAt 260 7 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR267 : SectionOK floorAt 267 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR279 : SectionOK floorAt 279 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR291 : SectionOK floorAt 291 10 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR301 : SectionOK floorAt 301 4 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR305 : SectionOK floorAt 305 6 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR311 : SectionOK floorAt 311 9 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR320 : SectionOK floorAt 320 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR332 : SectionOK floorAt 332 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR344 : SectionOK floorAt 344 10 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR354 : SectionOK floorAt 354 7 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR361 : SectionOK floorAt 361 6 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR367 : SectionOK floorAt 367 11 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR378 : SectionOK floorAt 378 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR380 : SectionOK floorAt 380 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR381 : SectionOK floorAt 381 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR382 : SectionOK floorAt 382 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR383 : SectionOK floorAt 383 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR385 : SectionOK floorAt 385 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR386 : SectionOK floorAt 386 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR387 : SectionOK floorAt 387 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR388 : SectionOK floorAt 388 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR389 : SectionOK floorAt 389 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR392 : SectionOK floorAt 392 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR393 : SectionOK floorAt 393 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR396 : SectionOK floorAt 396 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR399 : SectionOK floorAt 399 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR400 : SectionOK floorAt 400 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR401 : SectionOK floorAt 401 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR404 : SectionOK floorAt 404 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR405 : SectionOK floorAt 405 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR407 : SectionOK floorAt 407 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR408 : SectionOK floorAt 408 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR409 : SectionOK floorAt 409 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR412 : SectionOK floorAt 412 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR413 : SectionOK floorAt 413 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR414 : SectionOK floorAt 414 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR415 : SectionOK floorAt 415 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR417 : SectionOK floorAt 417 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR418 : SectionOK floorAt 418 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR419 : SectionOK floorAt 419 1 := rangeSound (by decide +kernel)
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
lemma pR1152 : SectionOK jobTest 1152 22 := rangeSound (by decide +kernel)
lemma allFloors : SectionOK floorAt 0 420 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR0) (fR12)) (sectionAppend (fR24) (fR36))) (sectionAppend (sectionAppend (fR48) (fR60)) (sectionAppend (fR72) (fR84)))) (sectionAppend (sectionAppend (sectionAppend (fR96) (fR108)) (sectionAppend (fR120) (fR132))) (sectionAppend (sectionAppend (fR144) (fR156)) (sectionAppend (fR168) (fR180))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR192) (fR204)) (sectionAppend (fR216) (fR228))) (sectionAppend (sectionAppend (fR240) (fR252)) (sectionAppend (fR258) (fR260)))) (sectionAppend (sectionAppend (sectionAppend (fR267) (fR279)) (sectionAppend (fR291) (fR301))) (sectionAppend (sectionAppend (fR305) (fR311)) (sectionAppend (fR320) (fR332)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR344) (fR354)) (sectionAppend (fR361) (fR367))) (sectionAppend (sectionAppend (fR378) (fR380)) (sectionAppend (fR381) (fR382)))) (sectionAppend (sectionAppend (sectionAppend (fR383) (fR385)) (sectionAppend (fR386) (fR387))) (sectionAppend (sectionAppend (fR388) (fR389)) (sectionAppend (fR392) (fR393))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR396) (fR399)) (sectionAppend (fR400) (fR401))) (sectionAppend (sectionAppend (fR404) (fR405)) (sectionAppend (fR407) (fR408)))) (sectionAppend (sectionAppend (sectionAppend (fR409) (fR412)) (sectionAppend (fR413) (fR414))) (sectionAppend (sectionAppend (fR415) (fR417)) (sectionAppend (fR418) (fR419))))))
lemma floorValue (i : Nat) (h : i < 420) : LowU true (domain i).1 target (domain i).2 := floorTableSound allFloors i h
lemma verified : verifiedPrices target prices := by
  have bounds : priceIndices.all (fun i => i < 420) = true := by decide +kernel
  exact pricesFromIndices (fun i hi => floorValue i (of_decide_eq_true (List.all_eq_true.mp bounds _ hi)))
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma preparedOK : ∀ b ∈ prepared, ∀ v ∈ b, ValidTicket full64 target v :=
  ready_prices verified (by decide +kernel)
lemma allJobs : SectionOK jobTest 0 1174 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR0) (sectionAppend (pR24) (pR48))) (sectionAppend (pR72) (sectionAppend (pR96) (pR120)))) (sectionAppend (sectionAppend (pR144) (sectionAppend (pR168) (pR192))) (sectionAppend (pR216) (sectionAppend (pR240) (pR264))))) (sectionAppend (sectionAppend (sectionAppend (pR288) (sectionAppend (pR312) (pR336))) (sectionAppend (pR360) (sectionAppend (pR384) (pR408)))) (sectionAppend (sectionAppend (pR432) (sectionAppend (pR456) (pR480))) (sectionAppend (pR504) (sectionAppend (pR528) (pR552)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR576) (sectionAppend (pR600) (pR624))) (sectionAppend (pR648) (sectionAppend (pR672) (pR696)))) (sectionAppend (sectionAppend (pR720) (sectionAppend (pR744) (pR768))) (sectionAppend (pR792) (sectionAppend (pR816) (pR840))))) (sectionAppend (sectionAppend (sectionAppend (pR864) (sectionAppend (pR888) (pR912))) (sectionAppend (pR936) (sectionAppend (pR960) (pR984)))) (sectionAppend (sectionAppend (pR1008) (sectionAppend (pR1032) (pR1056))) (sectionAppend (sectionAppend (pR1080) (pR1104)) (sectionAppend (pR1128) (pR1152))))))
lemma allExcluded : ∀ i < 1174, ∀ h, lookupBlock headers i = some h → Excludes target (valuesOf symbols 8 h) :=
  table_sound_ultra oppT_eq preparedOK (fun i hi => sectionResult allJobs i (Nat.zero_le _) (by simpa using hi))

lemma root2 : Excludes target (10, 2, varTabs) := by
  have h := allExcluded 1173 (by decide) 0x5040302010062a (by decide +kernel)
  have e : valuesOf symbols 8 0x5040302010062a = (10, 2, varTabs) := by decide +kernel
  exact e ▸ h

lemma root3 : Excludes target (9, 3, varTabs) := by
  have h := allExcluded 93 (by decide) 0x50403020100639 (by decide +kernel)
  have e : valuesOf symbols 8 0x50403020100639 = (9, 3, varTabs) := by decide +kernel
  exact e ▸ h

lemma exactLower (s : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) : 13 ≤ s := by
  apply assembleLower3 (r := 0x3333ffff3333ffff) (k := 13) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (floorValue 405 (by decide)) _ root2 root3 s hs
  intro C legal computes
  exact markov2_of_chain (p0 := 4) (p1 := 28) (p2 := 29) (p3 := 31) legal computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Desk129472

end PEqualNP.Outside.V_meta_129472__k13

theorem PEqualNP.Outside.V_meta_129472__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2517080075593086192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129472__k13.CircuitTable129472.upper, PEqualNP.Outside.V_meta_129472__k13.Desk129472.exactLower⟩
