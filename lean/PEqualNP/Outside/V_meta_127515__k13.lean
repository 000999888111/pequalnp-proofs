import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127515__k13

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


namespace CircuitTable127515
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (67497711693201408 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [3, 2]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 5]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 8]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.and, [13, 17]⟩], 18⟩

set_option maxRecDepth 16384 in set_option maxHeartbeats 0 in
lemma upper : HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end CircuitTable127515


namespace Desk127515
open SynthesisBounds TableRestriction PaidCircuit

def target : Nat := 67497711693201408
def oppT : Nat := 0x88088828a0000000c40ccc0080000000e2044608a0000000e100030020000000e8808980a0000000ec40cc8000000000ee004620a0000000ef000320000000006f88098820000000afc40c8800000000cfc0062000000000efc0032000000000e7c8818880000000ebcc408880000000edcc002020000000eecc002020000000ef4c880880000000ef8cc40880000000efccc20020000000efccc10020000000efc4c88080000000efc8cc0080000000efccce2020000000efcccf0020000000efcc4f8800000000efcc8f8000000000efcccfa000000000efcccfa000000000efccc7a880000000efcccba8000000006fcccda820000000afcccea8000000004fcccf2880000000afcccfa880000000c7cccf88a0000000ebcccfa8a000000065cccfa0a0000000aacccfa8a00000004d4ccfa8a0000000ae8ccfa8a0000000474ccfa8200000002b8ccfa8a000000005c4cfa8800000000ac8cfa8a00000000544cfa8a00000008288cfa8a0000000c14c4fa8a0000000608c8fa8a000000020444fa8a000000088088fa8a0000000cc04c7a8a00000006608cba8a0000000230445a8a000000089808aa8a0000000ccc04d28a000000066408ea8a000000023004708a000000009880ba8a00000000ccc0580a000000006440aa8a000000003000520a0000000818882a8a000000040ccc10820000000204440a8a000000000000000000000
lemma oppT_eq : oppT = opposing full64 target := by decide +kernel
def traceSymbols : BitTree := (.fork (.fork (.fork (.fork (.leaf 67) (.fork (.leaf 69) (.leaf 34))) (.fork (.fork (.leaf 33) (.fork (.leaf 12) (.leaf 73))) (.fork (.leaf 2) (.fork (.fork (.fork (.leaf 21) (.leaf 41)) (.fork (.leaf 77) (.fork (.leaf 79) (.fork (.leaf 24) (.fork (.leaf 85) (.leaf 47)))))) (.leaf 71))))) (.fork (.leaf 65) (.fork (.fork (.fork (.leaf 7) (.fork (.leaf 16) (.leaf 39))) (.fork (.leaf 6) (.leaf 9))) (.fork (.fork (.fork (.leaf 40) (.leaf 17)) (.fork (.leaf 38) (.fork (.leaf 19) (.leaf 20)))) (.fork (.leaf 37) (.leaf 70)))))) (.fork (.fork (.fork (.fork (.leaf 68) (.leaf 32)) (.fork (.fork (.fork (.fork (.fork (.leaf 42) (.leaf 80)) (.fork (.fork (.leaf 22) (.fork (.fork (.leaf 43) (.leaf 45)) (.leaf 83))) (.fork (.leaf 81) (.fork (.leaf 82) (.leaf 84))))) (.leaf 15)) (.leaf 4)) (.fork (.fork (.leaf 74) (.fork (.leaf 18) (.leaf 75))) (.leaf 35)))) (.fork (.leaf 66) (.fork (.leaf 1) (.fork (.leaf 3) (.leaf 72))))) (.fork (.leaf 64) (.fork (.leaf 0) (.fork (.fork (.fork (.leaf 13) (.leaf 14)) (.fork (.leaf 36) (.leaf 8))) (.fork (.fork (.leaf 11) (.fork (.fork (.leaf 78) (.fork (.leaf 23) (.fork (.fork (.fork (.leaf 88) (.leaf 86)) (.fork (.leaf 87) (.fork (.fork (.leaf 46) (.leaf 89)) (.fork (.leaf 90) (.leaf 91))))) (.leaf 44)))) (.leaf 76))) (.fork (.leaf 10) (.leaf 5))))))))
def traceDistances : BitTree := (.fork (.fork (.fork (.leaf 12) (.fork (.fork (.leaf 4) (.leaf 6)) (.leaf 20))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 26) (.leaf 0)) (.leaf 25)) (.leaf 2)) (.leaf 5)) (.leaf 21)) (.leaf 17)) (.fork (.leaf 11) (.leaf 13)))) (.fork (.fork (.fork (.leaf 15) (.fork (.leaf 22) (.fork (.leaf 1) (.leaf 3)))) (.fork (.leaf 10) (.leaf 18))) (.fork (.fork (.fork (.leaf 9) (.fork (.fork (.leaf 24) (.leaf 23)) (.leaf 7))) (.leaf 14)) (.fork (.fork (.leaf 8) (.leaf 19)) (.leaf 16)))))
def domains : Blocks Nat := [
[0x38000800080008000,0x30800080008000800,0x30808000008080000,0x48080808080808080,0x40808080808080808,0x30022002200220022,0x48888000088880000,0x32222000022220000,0x4a000a000a000a000,0x40a000a000a000a00,0x40a0a00000a0a0000,0x3a0a0a0a000000000,0x4c000c000c000c000,0x40c000c000c000c00,0x3c0c00000c0c00000,0x40c0c00000c0c0000],
[0x30033000000330000,0x60888088808880888,0x58088808880888088,0x58888080888880808,0x68888808088888080,0x50808080888888888,0x68080808088888888,0x58888008888880088,0x68888880088888800,0x48888888800880088,0x58800880088888888,0x48888888888008800,0x58888000088888888,0x58888888888880000,0x40222022202220222,0x42202220222022202],
[0x52022202220222022,0x42020222220202222,0x42222202022222020,0x40022222200222222,0x52222002222220022,0x52200222222002222,0x42222222200220022,0x42222222222002200,0x40000222222222222,0x42222000022222222,0x52222222222220000,0x5a020a020a020a020,0x580a080a080a080a0,0x5a080a080a080a080,0x42020a0a02020a0a0,0x58080a0a08080a0a0],
[0x4a0a0a0a020202020,0x5a0a0a0a080808080,0x4a0a000a0a0a000a0,0x5a0a0a000a0a0a000,0x4a0a0a0a000a000a0,0x5a0a0a0a0a000a000,0x4a0a0a0a00000a0a0,0x4a0a0a0a0a0a00000,0x60a020a020a020a02,0x608080a0a08080a0a,0x50a0a08080a0a0808,0x4020202020a0a0a0a,0x5080808080a0a0a0a,0x50a0a0a0a08080808,0x50a000a0a0a000a0a,0x60a0a0a000a0a0a00],
[0x50a000a000a0a0a0a,0x50a0a0a0a0a000a00,0x400000a0a0a0a0a0a,0x50a0a00000a0a0a0a,0x50a0a0a0a0a0a0000,0x62a002a002a002a00,0x5a200a200a200a200,0x42200aa002200aa00,0x48800aa008800aa00,0x5aa008800aa008800,0x4aa00aa0022002200,0x588008800aa00aa00,0x4aa00aa0088008800,0x6aa00a000aa00a000,0x50a000a00aa00aa00,0x6a000a000aa00aa00],
[0x40000aa00aa00aa00,0x400a200a200a200a2,0x4002200aa002200aa,0x4008800aa008800aa,0x400aa00aa00220022,0x400aa00aa00880088,0x400aa00a000aa00a0,0x4000000aa00aa00aa,0x400aa00aa00aa0000,0x52a2a00002a2a0000,0x58a8a00008a8a0000,0x5aa880000aa880000,0x522220000aaaa0000,0x588880000aaaa0000,0x50aaa00000aaa0000,0x5aa0a0000aa0a0000],
[0x50a0a0000aaaa0000,0x4a0a00000aaaa0000,0x42a2a2a2a00000000,0x4a2a2a2a200000000,0x4aa22aa2200000000,0x488aa88aa00000000,0x48888aaaa00000000,0x40aaa0aaa00000000,0x4a0aaa0aa00000000,0x4a0a0aaaa00000000,0x45151515100000000,0x44444555500000000,0x40555055500000000,0x45555050500000000,0x45050555500000000,0x45555550000000000],
[0x440c040c040c040c0,0x5c040c040c040c040,0x580c080c080c080c0,0x5c0c08080c0c08080,0x440404040c0c0c0c0,0x580808080c0c0c0c0,0x5c0c0c000c0c0c000,0x5c0c0c0c0c000c000,0x4c0c0c0c0c0c00000,0x50c040c040c040c04,0x4040404040c0c0c0c,0x50c000c000c0c0c0c,0x40032003200320032,0x40033002200330022,0x40011001100330033,0x40022002200330033],
[0x40000003300330033,0x40033000000330033,0x58c8c00008c8c0000,0x5c8c80000c8c80000,0x588cc000088cc0000,0x5cc880000cc880000,0x444440000cccc0000,0x588880000cccc0000,0x50ccc00000ccc0000,0x50c0c0000cccc0000,0x5c0c00000cccc0000,0x43131000031310000,0x53311000033110000,0x52233000022330000,0x41111000033330000,0x53333000022220000],
[0x43303000033030000,0x53033000030330000,0x43333000000330000,0x43333000033000000,0x57000700070007000,0x5d000d000d000d000,0x5b000b000b000b000,0x5e000e000e000e000,0x4f0005000f0005000,0x5f000a000f000a000,0x450005000f000f000,0x5a000a000f000f000,0x5c000f000c000f000,0x5f000f000c000c000,0x40f0005000f000500,0x4050005000f000f00],
[0x47070000070700000,0x4d0d00000d0d00000,0x4f0500000f0500000,0x4a0f00000a0f00000,0x430f0000030f00000,0x4c0f00000c0f00000,0x4f0f00000c0c00000,0x4f0f00000f0000000,0x50e0e00000e0e0000,0x40f0500000f050000,0x50f0a00000f0a0000,0x4050500000f0f0000,0x50a0a00000f0f0000,0x40f0300000f030000,0x50f0c00000f0c0000,0x4030300000f0f0000],
[0x50c0c00000f0f0000,0x47070707000000000,0x4b0b0b0b000000000,0x450f050f000000000,0x4a0f0a0f000000000,0x4f0f0a0a000000000,0x4f030f03000000000,0x4c0f0c0f000000000,0x4f0f0f00000000000,0x40077000000770000,0x400dd000000dd0000,0x400fa000000fa0000,0x40055000000ff0000,0x400ff000000aa0000,0x400f3000000f30000,0x400ff000000330000],
[0x400ff000000cc0000,0x82a2a2a2a2a2a2a2a,0x8aa22aa22aa22aa22,0x888aa88aa88aa88aa,0x72222aaaa2222aaaa,0x88888aaaa8888aaaa,0x722222222aaaaaaaa,0x7aaaaaaaa22222222,0x8aaaaaaaa88888888,0x80aaa0aaa0aaa0aaa,0x8aa0aaa0aaa0aaa0a,0x7a0a0aaaaa0a0aaaa,0x8aaaaa0a0aaaaa0a0,0x80a0a0a0aaaaaaaaa,0x8aaaaaaaa0a0a0a0a,0x7a0a0a0a0aaaaaaaa],
[0x6aaaaaaaaa0a0a0a0,0x8aaaaaa00aaaaaa00,0x600aa00aaaaaaaaaa,0x7aaaaaaaa00aa00aa,0x70000aaaaaaaaaaaa,0x78c8c8c8c8c8c8c8c,0x7c8c8c8c8c8c8c8c8,0x788cc88cc88cc88cc,0x7cc88cc88cc88cc88,0x7cccc8888cccc8888,0x644444444cccccccc,0x788888888cccccccc,0x70ccc0ccc0ccc0ccc,0x6c0ccc0ccc0ccc0cc,0x7ccccc0c0ccccc0c0,0x60c0c0c0ccccccccc],
[0x7c0c0c0c0cccccccc,0x7cccccc00cccccc00,0x6cc00cc00cccccccc,0x63300333333003333,0x67070707070707070,0x6d0d0d0d0d0d0d0d0,0x6b0b0b0b0b0b0b0b0,0x6e0e0e0e0e0e0e0e0,0x6f050f050f050f050,0x6a0f0a0f0a0f0a0f0,0x6f0f0a0a0f0f0a0a0,0x6a0a0a0a0f0f0f0f0,0x6f0f0f0f0a0a0a0a0,0x6f030f030f030f030,0x6c0f0c0f0c0f0c0f0,0x6f0c0f0c0f0c0f0c0],
[0x6c0c0f0f0c0c0f0f0,0x6f0f0c0c0f0f0c0c0,0x6f0f0f0f0c0c0c0c0,0x6f0f0f000f0f0f000,0x6f0f0f0f0f000f000,0x6f0f0f0f0f0f00000,0x6050505050f0f0f0f,0x70f030f030f030f03,0x70c0c0f0f0c0c0f0f,0x67700770077007700,0x6ff005500ff005500,0x655005500ff00ff00,0x7f000f000ff00ff00,0x67777000077770000,0x7dddd0000dddd0000,0x7bbbb0000bbbb0000],
[0x6eeee0000eeee0000,0x75f5f00005f5f0000,0x7fafa0000fafa0000,0x6ff550000ff550000,0x7aaff0000aaff0000,0x655550000ffff0000,0x7ffff0000aaaa0000,0x73f3f00003f3f0000,0x6f3f30000f3f30000,0x6cfcf0000cfcf0000,0x6fcfc0000fcfc0000,0x633ff000033ff0000,0x6ff330000ff330000,0x7ccff0000ccff0000,0x6ffcc0000ffcc0000,0x733330000ffff0000],
[0x6ffff000033330000,0x7ffff0000cccc0000,0x70fff00000fff0000,0x6fff00000fff00000,0x7ffff00000f0f0000,0x7f0f00000ffff0000,0x600ff0000ffff0000,0x6ffff0000ff000000,0x67777777700000000,0x6f5f5f5f500000000,0x655ff55ff00000000,0x6f3f3f3f300000000,0x60fff0fff00000000,0x6f0f0ffff00000000,0x8ffff0000ffff0000,0x89999999999999999],
[0x7a5a5a5a5a5a5a5a5,0x755aa55aa55aa55aa,0x755555555aaaaaaaa,0x7f0f0f0f00f0f0f0f,0x9dddddddddddddddd,0x8f5f5f5f5f5f5f5f5,0x855ff55ff55ff55ff,0x955555555ffffffff,0x9ccffccffccffccff,0x8ffffffff33333333,0x9ffffffffcccccccc,0x90fff0fff0fff0fff,0x9f0f0f0f0ffffffff,0x8fffffffff0f0f0f0,0x8ffffffff00ff00ff]
]
def domain (i : Nat) : Nat × Nat :=
  let w := (lookupBlock domains i).getD 0
  (w % (2^64), w >>> 64)
def dependencies : Blocks Nat := [
[1,1,1,0x400,0x100801,1,0x402,1,0x400,0x401,0x402,1,0x400,0x401,1,0x402],
[1,0x40100804,0x403,0x101804,0x10080001803,0x404,0x100003,0x406,0x10000200406,1,0x400,0x400,0x406,0x406,0x405,1],
[0x405,1,0x407,0x405,0x101c05,1,0x405,1,1,0x407,0x407,0x408,0x403,0x102003,1,0x403],
[0x40b,0x403,1,0x408,0x40b,0x408,0x40b,0x40b,0x100409,0x40100804,0x102804,1,0x404,0x404,0x409,0x10080102809],
[0x409,0x409,1,0x40a,0x40a,0x100409,0x408,1,0x400,0x400,1,0x400,0x400,0x100008,0x409,0x100008],
[1,0x405,0x405,1,0x405,1,1,1,1,0x40a,0x102806,0x406,0x407,0x406,0x40a,0x40a],
[0x40a,1,1,0x40b,1,1,1,1,0x40b,0x40b,1,1,1,1,1,1],
[1,0x40c,0x403,0x403,1,0x403,0x40c,0x40c,0x40e,0x40d,1,0x40d,0x405,0x104005,1,0x405],
[1,0x410,0x103c06,0x406,0x406,0x406,1,0x406,0x40f,0x40f,0x40e,1,1,0x104007,1,0x407],
[1,0x410,0x410,1,1,0x40c,0x408,0x103008,1,0x408,1,0x408,0x40c,0x40c,1,1],
[1,0x40e,1,1,1,0x40e,0x40e,1,0x103c0a,1,0x40a,1,0x40a,1,0x40f,1],
[0x40f,1,0x40b,1,0x40b,0x40b,1,1,1,0x410,1,1,1,1,0x410,0x410],
[1,0x1010590a84410c3d0f03a090201143f0e438,0x44a120230882a0944b124240802b13c4d11438,0x115c561545414c521441906c06010030b01d0701a0481704c150601605011,0x101407148470b8210a42809c260781f08c220a82509020,0x4020006614c4806c190182f0741c0681205c390601605011,0x10143b0842809c2607c5c0a82509020,0x11a06719865190631885412830084290a0270981e07c220a82509020,0x46519063188551301b064030183d0c41d0701a0481704c150601605011,0x1150521443b078091784410c411003e0fc390e011,0x10280817c3d0f04b1183a1104313c4d1143f0e438,0x102c690dc360d0320843000c080d4330c42f0b02b,0x4560286017c5e1705b164350cc310bc2c13414,0x1008011083b028601384410c411003e0f43c0543f0e438,0x46819c661946418c621083b028090104410c411003e0f43c0e83f0e438,0x113c16],
[0x42b,0x1028601785c16c590cc4f134450fc18,0x40516057158551505314851,0x102c691a06719865190631885815c561545414c521443409819,0x115c5010828,0x411,0x411,0x411,0x411,0x411,0x4861e874,0x411,0x411,0x11c412,0x414,0x4891e415],
[0x416,0x418,0x11ec1a,0x425,0x494,0x125471,0x12582b,0x4971c42b,0x125071,0x11c82b,0x4991cc2b,0x49b1d42b,0x42b,0x12502b,0x11c42c,0x4941c42d],
[0x49c1c42f,0x471,0x49d1c431,0x4941d833,0x4941dc35,0x4b82c4a7298a4288a01e037,0x4ab27c7a,0x438,0x439,0x494,0x127898,0x127c9a,0x44f,0x48c,0x4ba2848603c0622889220872148420c82,0x122c8e028062448f2348c1805f1785d1705b16859],
[0x4a820859,0x1008a92bcab2b40a03cb02b8ac2a8a8,0x4bb29ca4288a0028831805f1785d1705b16859,0x48c,0x4bd2f0bb2e40a234841805f1785d1705b16859,0x12f0ab23886,0x12f4060288f1805f1785d1705b16859,0x4932488b03cb02b8ac2a09123c8d23059,0x48c,0x4a82085a,0x482,0x48c,0x48c,0x410300bf2f8bc2e4a503c0622889220872148420c82,0x4ae2085b,0x1040af24c9222c902389123c8d2305c],
[0x48c,0x1300a603c0622889220872148420c82,0x4bf2f8bc2ecb92acb02b8ac2a8a82205e,0x40e29ca6294a428ca2284a0,0x4a92bcab2b40a03cb02b8ac2a8a8,0x129ca6290a3288a01848a,0x410300bf2f8bd2f0bb2e8b9,0x129c93,0x4b11bc6e1b46c1ac6a,0x4b72d8b52d0b32c8b11bc6e1b46c1ac6a,0x4b31bc6e1b46c1ac6a,0x12e0b72d8b11a863,0x11b067,0x12e0b72d8b11b869,0x5103f50e40d0c42d0a4250840115451124450f4350741904409013fcfe,0x4000080106c19010030181d0701a05c150601605011],
[0x40b0dc360c0340c82e00c080d4330c42f0b02b,0x40516057158551505314851,0x11bc6e1b46c1ac6a,0x40b2e0b72d8b52d0b32c8b1,0x4e5388dd368df0601605011354fe384e0378dc36cd9360d73591f,0x10ac9d391193d4f43ccf23c4f03b8ed3b0eb3a8e93a0e639520,0x4811fc7e1f47c1c06f1b86d1b06b1a8571585346921,0x11b86d1b06b1a8bc2ac9f2688e2187e1e8741bcda414fb3d922,0x4c3,0x4c7,0x4c8,0x4c9,0x4e439d23454fc380cf,0x146919460f53d0f33c8f13c0ef3b8ed3b0eb3a8e93a0e5390d0,0x4d3]
]
def childrenAt (i : Nat) : List Nat := unpack 10 64 ((lookupBlock dependencies i).getD 1)
def traces : Blocks Nat := [
[0x18e264211c918bc4917,0x18e264211c918bc4917,0x18e264211c918bc4917,1,1,1,1,1,1,1,1,1,1,1,1,1],
[1,0xb5d6afc662abd988f593359e1a881b166eb5ad758eb08ec68c8d191dd75d5fcbe797748c3187635c8ed6f3176b18c5e236122ec,1,1,0x1074d6b098e9d663b6d34b5d75de446ee22eeb18c5e236462ec,1,0x16325d070d74394ded2c16ae27b65a191ea1a809d37eaa8b3dfc2bc3cfd2c3d9850adf481e0a1a0bbd797685514d5b4ecbd5233628fdce184c5960d49f46e602d4a5b3da0ff17906b500e360dbd2a203de806198b3b5e2320e11b5a387ac879dde52a79713e74a69612105cac37a0f14eda327a822d0dad7d05d3c2fc202dd1091c96e2b4ac068a8e2c0137db668aeb3d85704e5bd1e703d0acfcf6b71dac31b5a907ed63f60b710bd8480108852212302c12e1ba81c28e8d7bb1ec7041b75770d41e1eb0f42e2a8adab82616b9ab9a16d180d9d43c4ad423e563dcbb28193be36bf97e63e6d791d5928d63d01403167506b1e77acdd90a815faa73028b0ee423c80c436ec11f2e47613b6b62fc99a78c5e248bb5da47,1,0x1651b775d274f4b69db1a4784e96319c88d98c3b1ad6f2236c62ed,0x7958f30f32291a3e71048c862f87,1,1,1,1,1,0x34e0fe73388240919717],
[0x2d6919076087092582d255cc26e4b056778a76ce8e554e080919c81470be2a3881b8baabc4996bd95277ca78bb5ad5fe61c7987047262785f87c462e45f17,0x48e68235e5e3d179ae5e19717232f0e47,1,1,0x16f2e6ade76c8d4369246ca9abcd7e2556b08e4883bc61f06cc9823b70e4e123a3786d7f3b7c3c794f176b5bc91d8c5f876462ec,0xdf69a3e2afc671942d758063e337adf7e15c0417e230745a6640f44741452f23d421b41b079a2d50d0846d0063e63e950a3fe711f757e8c201563ca259df670c75211c920717d675cbd232b17723c4917,1,0x931039fd910d149cbe59717,0x26af9c3a05d95cae19472c8f17,1,0x57c4dcc9c6e3cb245c015abf104960ee64a00a30e5eaf614caae66aabf0d123aab1aae2b0a4b60aaf64450cb8466ce0bde17d876f2d5430ec988566af9c2fd1f2ca91f3cbc3289191daf17,1,1,1,0x48e68235e5e3d179ae5e19717232f0e47,1],
[1,1,0x3cac11fc4270f3226591f96562f87,1,1,1,1,1,0xb58d460a42d05fdb23a3ba048ebce9ab4d258f46be036ebb587277a0f92864e77cb36b158a654e6b940ebf7f3bfa27d256d96f3d65625a2c175b4062b5b5aac28e642858cbccf040f071de82b20b7d10ca1e5cd61dfca51f5b9491254b0a2a8c2807976a32755892ba9f308d3513265e89ecd88d0d31917c5471a8d8478bb1b89b4589b5ddb1723bc7117,0x1758ec12395569aa636a39604507606606b79466d758eb08ce97af67fb967075d211dd68dd633923b2317635c8ed,1,0xc81e4df2620bb2b17,1,1,1,0x696b5d6f1b758c7586adad66246ef3b75de8dd6b5b8c3b5bd1b58c6108ec6462ec],
[1,1,0x1903cfde81e5e32032e2e47,1,1,0x16b6c7be07158560e528d6a45e0828d0a3a2283485b068a7d5fb4236754757089ca21b314efe1761702f3640f714bea8b730d80b63f5f95818e2ee1933233ba700044db957a0fdb3e88c54a0119ea4208ffef9f5cc5ec1f026c30199c2b74c0c201e40c3fac676018007c86044ef13df57cf1856f14b50698b51007860eb35a77352709b617351f2c1b20f9154ab7365c38b61c4695e2808f15b3a0041c00a8183d8764a8a95e32676d9122ad407c4b8a88e7766dad239b610cd48ec776322f17c3bc7117,1,0xb9a7e56277d958b2c8f17,1,1,0x3883223cc3105de322919717,1,1,0x16c4e846fa3506728f2a76d69e3683b4e0dfcf43cfb145fd057e25ff8d57916c0c51f3fb43da0cb55c5f3a97955419c246898fb91501b00740500d3960d621bc297c1cd0140b235bf8ed2b3b02de96f9c5718a9232e07c7e7056a7a8850cec01f36f0fa83fe957d12310f456fb05a047c94097070b68aa95c176d7eb5880d517be570781b39f3cb3839e09f684b595027f99b4d265c75e60842b1e996258aa8edd55aa91efcdcdcb83921094240a2ad99417a43ab54ca35c6dcdb1bf36aaa95b1dd80e0c877502c2746c6e26d8947176bb91f9778f317,1,0x212811014eaa8ac61280c5e5320efe47ea1fc287da16d9d94285a42ad29d35a0b03e70f9a1b83daa6a56728f9695056acc510924f0dc2a453da818b5d29807fad6fa8e1096dcb898af41281a151662a9712f7689bf9a784a30afa66f64e7cb5d024527b6b02760fceca1c335ad96cfcd8fdb96d282b9698fd685ee27d8ad6c0410c0a1d15a5b372754a5a2d58b3f667e5e54eacc103b9009d8c7cd62f6de18834f26ff91ab8721f2619ba744ef8df3cbf31e8f98babe60e57d128058d60d4951c3264287d539a0851bbab9004647608f978bb09db447c99a7211c918bb5db17],
[0x3cef90e8b9091f3d133f459647,1,1,0x1f368cae7cc4e2cbc32a47,1,0x71897123e717dcb4588246562f87,0x7046bc918346bfcd62523c34646562f87,0x929c3cb2b90e8f49cbc32b17,0x3ce16572ddf04e188246572f0f17,1,1,1,0x15f1e5e0dcf8d630c6c478e0dd6b014a28f1b22fe03450f0daf261be51d910df270e9caf08dc8f60450b058612f311932c36c1f2f12aa860d51571881142bde126f38619c3cb29a3e5e3229197177723b5da47,1,1,1],
[1,0xf3b68b95c720d1f388246572f0f17,0x24e30e7523f2ce1d1f2ca68de6562f87,1,0x24150e7472abd964e8b9786562e47,0xf2dcc2eca93ee206562e47,0x1e77c8745c848f9e899472c8f17,0x7964604e1c798712048cac5f97,1,1,0xe240f3472abd964c486562f87,0x1e77c8745c848f9e899472c8f17,0x795234746bfcd1cbe59646562f87,0x70fcb3b5f88247e5cd72af32f0c862f87,0x1c73870c6f1cae246bdf99148cae5bcf17,0x13551e7e8b2b8e557b3f45c8f87],
[0x91b681e594d1f2cae4662e47,1,1,1,0x246511a6573f61e2d0397cb2e2e47,1,1,1,1,1,0x1913bc7919272f9c41c32b17,1,1,1,0xc81e4df2620bb2b17,1],
[0x1903cfde817c41232b17,1,1,1,1,1,0x1e705ef1e8b9091f3d133f459647,1,1,1,0x92230bd1d9b231b8c59df80382faab37cc7d9956f4a1755e09cbe5a193d5f387072e2857db002fd8d5407838d544c110f855ca8c91fc4cc4709b79d69d627191796593a2915d971723b5da47,0x32363479af24eba291e31265c5f0e47,0x3102fe387a5e04709b6177365441f0a1f11d571e98cbf5ccb568f345e5d0081e03bc167ac8af7d6744a84597179aa0ec1e68d828972a48f8610aa1677b8ea4239240e2433a31265720227723c4917,0x1672e6ace76d8d4361246ca98bcd7e2556348e4883bc61f06cc9823b30e4e123a3786d7f3b7c3c794f176319c91dad5f876c62ed,0x26af9c3a05d95cae19472c8f17,0x223874bca1416c92e0f82b796acad255c56fca186be290c847c457cc806880195a76d152ab5fa38faac3f318bc291d7e9b05d405552b7e5e22fcc80dc08dad017bc790e1e2efcb93047],
[0xb9a7e56277d958b2c8f17,0x16b48acf79904d2079e1ae7466ec3eb350c9a476987d47510772071bc558c855424f4c15f4c15e0ad7d3848b1068dc8abde3ca78bb5ad5e4726278c61f118b93047,1,0x31e665cfee5e32032e2e47,0x492221903dfdabe4b602da8f07a2e791b69cd31f9b0bac10f011a31b026d2af990d0dc0be4d1f3793b037bee5f1aa8431fda87aedf0a841d65422367513507356572de45b36cb076ee478e264211c918bc4917,1,1,1,0x68db29a2bd3af34ca396478b2f0f17,1,0x9194d172df90e8f49cbc32b17,1,1,1,0xc5a7922c5d1958b2c8f17,0xc81e66713d232b17],
[0x26ad978f3f88cea473719170cb8bf2e47,1,0x68db29a2bd3af34ca396478b2f0f17,0x3cac11fc4270f3226591f96562f87,0x18be09fe239ae5f2c8638970cb5ef87,1,1,0x9aa8f29cc19523e797867e8b91f97,1,0x322768122c5d1958b2c8f17,1,0x1903cfde817c41232b17,1,0xb9a7e56277d958b2c8f17,1,0x1903cfde817c41232b17],
[1,0x32363479af24eba291e31265c5f0e47,1,0x18be09fe2729a26431c4b865f2f87,1,1,0x1231fcfce1d024c49958b2f0f17,0x3cac11fc4270f3226591f96562f87,0xd1be30f2cae19d329a29397cb2e2f87,1,0x3191620270f3065e195c862e47,0x382742ad7f9f8cbc3c71048cac5f97,0x929c3cb2b90e8f49cbc32b17,0x1c6257a35c34fb88246562f87,1,1],
[0x3cbc4f1e6b129197ce2f88c862f87,0xb417847cf85667dcf9fc85f73e24ffc6864bd9b958d697bb7e0de93b86d853d4406161ffdea0ff7b0f4d3352dcb0548042949045ceaf4d0b57ae5dd03420021a7a0abe005115e0aa7a27d587a6dfdb4a2b295b7fc09c2b067cbcf1eff67efddca20bdfcf2f671841d4350863b630e5d39d36c99060a93378a9d75674414614f10515aff4923f0a1b5635af2ff0aa943fd3e0b3df856de1cd81678dfd886b2c1fe2e4cff9b31bf8ffe47ffff67ffdc1cd72e070347a1a1ec6c7baed340dd880be2e37c7bd4ae5536cdffb37b6ffef08e9e797a49aa9f8f8bff6b696b48edf34b9c55f9841d72ea6dbd4a79723d2fe2ed6c5d463194c5e2f48f3efcbbf318b9f,0x1c37b3903aeb74d0b9efc7bab08bb30f224b8dab8c5a4ed096aa4d0010eef21d2bcf598c97ddd0ab23be17e1cf8e3d3936d97c4aad7ea5c96542b0e4be15faa546aa41ad7526417ef665ef860c4e638c0a5f59618149eceac62b693b6c95a40d7871a4b917c62d2fb78826d41e64371ba64dea64054bd13e0fbd61f7a8781ff8d89d8782cefc12d5939d91641b7cac86609bb833687316838b3edfa810936a905589389ef80b37415c07bd519d42e7239b755d24d476af97d4849066483f0e4cf77a19931fbb5912ef52915b50aba01fa9dcffecd5aad81fd7bc40a4ad0713afabe2ff5f55c5fd7d4f0317dbf4eab63a3c7f903c645efdbc0e358fcc2ee1df12c051b3cbfb1f3273a3ebb5dea27c949d2526c9d284a25e2da0b9ab95c2b6943a4b8ca3d87fcb64bd51c86fed7cf973d6e76b0c3156838257011a3c1e3132afa744ab4de89963557a081fddd6adc60fc4be3d0118621e0511b6189dbdd879946e580c32c304787c93a9333d5468683d9bcd07a4a90c0e57a0df13281b47e29b34fec698efaea00f52ed98a965ed9aa9502f5f537636deabc92a29b2b13bc8682cda89e328da0c8c7acbe675931f5a009a6b63f3260b798157a8c1e84f7bd876181cdb0c89af94a27b992c518c43f37684fbdcaf41d7c2a46cec997f665fea79a2b47603402e2887845b746fff30b7c7d6c37f05783cb1d088f46e1057997a0afae2f73e8b76955a3ed24bbd14c980dfa6b48feb7f6f29aaed1f5b8e73ef135c6701925deb7eb04535ecce2a1995ecf8eefdcd35799f3786330267dcdf8f35fc7389b313c4daac8b81d0acd694a47845fffffeed1ff6a18835ee1e102d6cfdfe671866dd778a657f52ed996b5a816ff62bd523fb37efd1b64a9e7fabb92db1f0ad514b2a0f015ea5cd6bfbdde6abd941a8a9960b4fa5648f7acf4aa780fdb5974b6b765abfca3a55a5a9dbe34e977cda580b04fe36c1866039ff59201403b527ec58fadcfdacb21afdf526d3b2f5ff1b9f438e79354b6ceffa837445cbd3aef22d0d910c169ef460fa2f10e602d42c9e22a2e2eb3cd7c38db5ecad6375c69d99a5eb44e0f196750dd55f8fdaaf463bf6d0e72c7c60f834b4ef8fb37156622f3c96797eabe76f1ea0b17cb83a0222836a34f51b68588b7ad23597bc277980054f99bf1b6d969f0ef7adb6ce2a033319eaf54cabdc6b65d9793b5e06046a4b69afcfa5c607b4e587f7338d6d1376f0a06615a3793c07e2f8f07131173c6f2cfa5b2bd6c0bed966c772aca36b62eeac0db58d79c8eb35ac239f3fbdd6b5d60d1766c7cf91e96b69647a361f3f184dcfbaf775f18b9f,0xf3021b8952a994b061809fa6a244a735efa325f10d4da9f266104b411ab23e6e19cc60b04d9c824e464a90d82e5c44084449bb3ec8bf844d23b77b1bb873d74d61ae16edb2feb7feaa927b06a272541bbfd770e67207b34ec64bd5c10a630239ad9143f836c53f3eebc4bb0ab8300318d6aba1564a43d0a355b0fde05ac865fc336206a521f80f85294b186fc7c03eb0d5e5c017a22ba2eee1babf66fae00fa0b1ab13a55b6c891ca4bbcc7e939a979757e78e7ed526f50448aebb2e1c48534f248c0a1d693528ff1878f0da83eed50492c733f408fb1f771fd2fcb2f399b308e97b5959f4d69b7999c7f7e961544ba0de8cce629139e739788006211346573dc99f4c99270a51a524734044e202f94a0df974c5a60f96b386350623c600cd9e361dd5f69521e7d0da1d811d2973563b20578e3c3d53dd34ac5d7f976dd27c5259324711e4c911d58741069624a3084ac1c9405dd0be4aec241b92023d3f466f9fbaee116e4e6b25a39276126f8a64e48ed712a0374f83734e12b1b9f0383c8ac0af29fcca939d9e10936bf83bb5d7799db45c833cb6c18bd67663049836ac7d67fac662f306737370d90a1b39340a4109964bf673a07fdcb7ad19844641ced1387d0499c99acb76fd34992fddcc34e72f71933c6723caa6aab2a4e39c22ddf060273295552bb2dbdf6d9d2d9319b9badb56dc957600cc9b5fdbb8864493457c73abeafd338bb4429327edb89816763fb6cacc659599338e7392b70689f369cf1c86353e056551814ceba2b25481abb0c26216215b03b19490021034987241590342f81ee72c8d9a6f42ec8050630b78b5e913a91ff657dfda6751bac831afc8bb3f39ab08cfb6a5db51b53b6c8c9d900ecff013f9d264b16c5b73d92c45c337748e1e8634c1e865aefe00314c38832e16ced1e31c56831472ea52c028e280b8540f0281e42986b8d280e48a85071669a5c41b461f02a7ec77b393ace9dc7a431e4941c2574a306a88ea32dbb6d36c38b3b8cf9fcbb2c8e7c41f62e996203998c76ae9cf1926ee38a6181546e840fcccaec1bce2bc639e34fa67c9505dc3b82ed2eed1927b3ed6e13e7f7b18f9b2a1dd068718e2f6ddd040b55bd7cee9eacd3a0c70d1a010629eee94498b3adf9f56a40e2aaf870716546773d558da17a8fe0e4f9c761e2f42d21c31acf07248df7b5ac701fb87387e388d0d322137e88d7bf37993ff283ec1000b30f8b68870c6c30648945ca2edfcc7d3a5b9a7d11896b59af5aa183747870366e1e1c73d9e1c6cf6702cfdde713c5d916b5af388bde7842c56e9c77e8bfe75bbab63c555d9f767fbf08e0e4e462c703d8c1d01823846868483e3008e404e8ed5054d44089d3daa3891c4984170eeec42f1cd5d923887296a394ce2f5eefdb8fa829aa7a6e5d7b4e5949e72398898d593e32a733ffbb8dbccc8dd03e7cfb0b8402165b90b62262e3883d2fa4af8bfa67e0dcdc9877afa87708ada827378b0e5d62fba9df04e3ebdf618f9fe7e0dd75baad058564c02e59b5d92ba5bfd3919059039fb8cac29f3e3acae0b28c3e4b759ff338bd4ffe9cb75114dc531d2a83516c692839735a846ef7bdec429db4f358d6caa4255cd8efe5b74a5dc7704d3597655f06677d738dfaf3660b416ae1dd4477f8fcd1be77119c5cd99969cd6657d73ffef6ebbbeb60f533752d1cc867f5f82e767ed535340786d8ab22b002c3a18bf5817e189f0185b0523e1770ff2ad5ab16879967df6dba7c3068029b0c6f5553587f750b4873cc35372907f4b15d601559f4d239e9d05533cfb55694aba90ec3d9f53d748d73ef5cea4f6b4a28b9c31c50073baa185c77c1cdb76366ce9a698bd2f89b74e0e76ef05bef55984d3383e050e722e7271f9143b914dd8e74b5e1603d0dd39176e2adafe851f1c588b159f787282c2a5aaf28fb589315cdd9eeba4aa89f79bb8ee162a78e07683d61d9a8a8f7d2de3981ac4251dee71da79268b5779b4470a2d7062abcbcacf167eda08b472f33e3b506ee11b51dc9c266b97132173b5b9ae5bb84ee2f6e7c956c2de564e1daee4936dcf1c5d83335e231d128b4ac73b461ae7771dc1ceb293e7bf9efdf8329f262eb3546b519c80d0a71e5547b1839d8ee3f7eff68eb351ddad68ffffffb27b19fd4fffdf0d4e3ae79c056d6b18bdd94d2ee52ee3f6bf1ceec5dd776771dc5eed78bb5fbf771e388b9f,0x2d180146a8d738535282b39a90867443b7ef3f87bb2e32835c2dc9b10a42548750d7a69806e111ce9c80f17aafedd4130f844224cea1d4bd0e6748990d695a50679f26d755f17a1a8848d5791d2a3ea12f8445824ad5f326bd26d188fde3c17cb07af4593bf516f9fbf4cfc5beef6ef70d6905a47411005396faf56b2e3ef538285abc219b6af6a0ccf67e5bd7b8cadacf6ff9c9eb2141386d7087cbd4ab1d46a0e90e750f8e09d4a60fd21f4b4cf78e7f0424772940bd3cd999b9f825e35ad1b49e13f0479326780a59310b8d50193b198b191cee91b1b070dcc1b36d7f864ce9de99bf99725abddab3c0a7c3e703f539d75abfba1e91354e257d94f69be179750dd541df4725eb6fca91fb9ed4afc4d875873d2b42d962a7e2ad826d6695a689e6bc22e5e91795ab4f07cea6d078837a38d79e278f855beb1e5848d7e1c7fb1a1cf0d9f991fc845a4f174c253a3acdd68cd6c5d7a251a667c73be015003af27b137abd2e0b7f2cbf225cb98c00ead9b31b6f9ddd7c3827e27ce27cc62f3f123c38c10f541dc3baef9801a4daad133bcfb266e1dad1ed17fc3b18cf3f9ad683ae545f0f24a37f4d27e96bf2ed,0x1a55f545c2aa8dd432ebe43b81ba1958409fa679250e23ad56e677f3d5152ba862580af4676c7491db9703c4f657ba2894f3fa62d92b9897cea0064a08e82991e21d31037999c69ca936643ea94bc245d8dcd7ea6f069a7d2196d4058cf32b2f2ad289ca5cb149144928349e8a51ee4b2c953cdd10d4dc2a2efef9e225a0e7d353f86318524f151f5de28c53d3e7858a4e61b8fa38b9760f40b3325490a3ca3cebdb514cce351499e27138e0af9c8bae7b819f63d2bbdb634d68d0bd294f64fb867c11ca82773a6a0f0f4b89e43796d3f57ac5a43d9073972d41e3993e3575473a0793f45fa1fecfb70c5864eabcd62ddf2f052d9cf514da72cc1e8787179d8fd65dee79de4b5a507c5f078c66e03c7a924f43567b8ea6cf7e7988f5d547a9298ff2e20c44aa0aa8fd8c05556db47e3e516321b756ed676ab85d9bf48b6b5ab471f66ac8b7e5b7d6c0c6a56315bf845d224fff0c863db5589bb5140053f8bc5e3adbb9703705cfb2dac0931da37e0c62a47e4f5bdfefdee6686b62140be9bb72ebd9d31feec99f33717923ec7bfcc3e89d76c842c7686b7435aa5ab2a33cb397bb32c4dd48d262e23ed89ea7162e26e00aa8babcb391d5c272ca64d25d4e5e9754d9515fb547effe870176b310aa3548f4abde94f02f9744af5a7d08af154d5e90b3f7fbc7bf9db3f1ed7a5d3db9639aaa7d7fcbf419e584f55f82356ecec7ed35d2354d3533fe9816345cfb1aff77d415dac9080f751bd52eec4fabc5c20bc56efa07f0db83d7caee5f1157797ab2759ae7ef63fb6c8295b78d0a20b7c8fd0a534036b2b5a4edb38e1d1da327e1d3181f9ae70d0ac00cafb8941a3348b7511ea11337f721c385df52afe897f6ae113cd556d1bae54069a6de53b180bc03bc3ddaf6c0cb50a5c331d0e7903d0e419826bd9a5da51b1fb4051adef55f35866b52fcec74246f076aa73fffffb187f996d1fb14bbff837cf3ffffc57d7c0ffaa134e4b02a36873b94f7fffc99be1def17fea4637be63cbf4fcec552f2397b8a6ec34ec96e4c99b942be6fd30c14ac3d8042b00b2b1d17be8364dcd64dc107d8fe2d555a569d6e754b07aad569cb2caab7bf59d8542fe699ab264cb3b6b93ba64c4cf560501e99627e967fff9dbd6596da4acbf1eeef1e62e4e15e405ad07cb30ec89e63c8eb4f6cf456f0e786b40e1afa136e2e45fd0e63d9bebd877bbcb5b59591cbd6b6d5e84bbd35ba000f21d277ca39f2ec779155932ae2f8ada7dad7775d7673aebb8f204b9d64cb9e9a5353e6a2af78f6efda74e7ec6bbc7bf24b66b323da7733b99b5b38f0ea3a1d8e7633fb29a62f4ceb3579c8ebdccdeceff75ddf388f3b6da73f318bbf6bf2ed,0x7bc049be3cbe4c0b85df9dfa81e134b8186ad8f0b3969f0db808fffd5a9e83759bfbe405122963d2a76ccb0f5173def5a61a7e27619f6dcf50aaf3acceb7bf67e80548a0efdc42b502a0ef6b40b7e8ac1e729eff52b4afb63d0fec3f5fdca25fe3f237f0a23fa9c317ef3064a0f93a06d2fbdb9cd177670a6d8aa250789b03e23450e1e93efcb9fb562fdb257cb1350be7111ac160317ed34306db7070a30a20d39973ccaf732f2f72e882a630154cb3bd426dfede050f82aca3bcdfc609c5bc5285194435c51b6b9d2ab601c33654402a28a21051668b5a7b0779cd1535550021aae7c0d59addbfffffcb75d2ad9fe48d8d87dffde7fffdde979dc88ec8eb61ab5577fbaee2840da9abf4aa521d8ca3715613060c74ccdc94c88b919717c3bb4fa98356fff9f11ff53fe1d8c62fc4cfbd873f18baf797ba988bb5ad449df7d34ed4b5db87,0x9834644cf92452c3d50c0922ab84664d27c6dbc506faf6840ae557338ff6d765557cab5f2affbaecf883a4fafd7fa695f00a416e03cbffd5848e8087b43e56398107fd37ffeef4bf02eee8e28edb98da8d6b48fdcffb9fdcf61c5fc1f2f393db77802f3a8a3ce40fedf91f8deb53264d39bb6deb28c9fd34d25e7a40a7223388e2b871f78a5b1c586225ab35a3e42e1f211b7ce24f88dab1e988f3e7fc2e5438b0e4ff8fa8ce7e6264d4d1f80e50b31e99b9ad9e3d61878f58707e2a5ce7dfc5d4856ffddc3baeb83292f17df264a66b67496b565a3909b5bdca3d18bbc23ff271876318d4dcb8f1161345d34f7c3ed4d2fe9,0x121eb7c243fd74239252ad42372722a42e0831a29b87d9058ad2d51e67c097a8fa67cfc449cf5b52d4eed69295ce92951d92c3b5e62bebf1a6b384967bd3e19259f3dea0bb9f0c27df31a98cc149ecaab4ddf55a9a91d2dfe2711bb75d5df165485df54215c284a9c752bab55afc48581f036d5415e9e333d47083b285bb540ff575465f148045c351aa8fc7a447e29f1a979b1d0dba5d2af41a58045aefd3ad1e9ec85a450a5eeaebee186ddcbe6112cf825dfca818eb8d4dd235372edda632402a8c9482fa921bd5bbf52036f8f425ee71eb70cb5aa78c526920b49facf1b4cf96918ad468f32de7318f6e56fefa71b72862a588b1e8e902551f3dfcb0c2fe2560695d8c1b02c410984b4c2b3aa6d8f181b390335c79531ef1c5e51899f486c2b38b97e6e4b8951e4d65457db24b9cafb3a0767d064982565824a0371d259ff768a3ab5c8df263209f08534d665a8002af91f3b72cade70d25573c4c9492d2d55b549f18b5c559c791ce3abfb13199a2859bdb3928bc8cc3fb0de13656e74fc4a5ef4ef63e8e6bc6d4a88f5df924b61861966a1656b2faae2643e235a07a97b372f17291144bb7078964e3ee7835fe90314bd7dbb05b8275c36ac6dcdc47ed63e9805d9002ec9cfff500f426be084bea2fa4f4d10aaeff9f1fa97d005709df3d71c8e5f08d8bca075b1117f0825d3269e457d780bf7e8c10d4683aa4921412e14cd53b9df2f1d3251ec2b5a98fbd40535302335ea61f35eb9a9d7b95ed305a96989adbee4449eb28116a036fdaee75ceb9d093fd75e2bb6176c828d3670150e8b84f78264bb867a64cfe7766aeeba4c471a73afe6258c09725f0b6ab3f170e73fae3518d29cd3bdfd64c10dc82dd7b8781460b4c156a2e9c847483a0a9d6fa109f65aae71936ebfb412ddeb03027a975c60eeba162e0b9c731926984aeeab8196c6e08f6ec17c44513927a5054bee55858f953a49fb5c6575c7d6ff65ee2beb76c7f6d9e01374f7005549bfb1ed26c04db08ad6ee6033aea0db5410d6eb758dbd346ed5cd7755738cdcba818ab297dd932ce4badfd6701af079e90edae73f4d3708c7fcb5fd1fe8c4549b0a5c121170d5fb03d4228e873bbbba73760bd0a699cf39b25ef9674ab3cdbb1266b73b0b5ff773afc2221f75b9c71c7a3feb428e5e2c016735a05a1f2f3abb3ee6acc5dd41bcf721658c43739d5ce6b8356b2f02acc4774f1ef5e9cf31d3b6cc6773380a864f7bb53389e009b6d9fa69f3dfeb6b3a31699c9c91dff42044f62b6dbd457a3c51d78a09a3ba04d96aa86cc3eba869027dc38af912449135da57d64895957d655f1ed6c1b054b198e283f6b0b0f567ee7c4958ae1a9e1b4eba44d8b2b5ee5f709fb7bb0750443fba240189f7684890f3674d6672380b19f1f9825e921b9697373a613f3e42f0725d8f6a28d47efdfbc3b8d8d009aa3b558b50e37963d0f70cea4c05a33fa972be018f9fd931fee7e7da2ee23f74feef4bb75eb97f4a5e04300ba3594bb14ede21ca9f483aa535f7216f90ad637c654aca0401956fd5b420d7855bf7736f6f73cbbc4230d8d579e779ef0d06a9912dee904861a08bfac2bc77e6bdcda30ec39126d4a7b7dae075711fbba157d60f8541006f227e6b9113f903da3d9c2709214c2a5f58ad8faf0216acde586b3009198ef7ebc5c7f3dd356daf1af30fcb600d2d35ecb09ee794343d4a5ac1b6df2868eb1a81b973e80242747baea036f3705e72500e1ab790cb2fdfa798c2938547ebd62bf35dfdb489c4ccfab71c379ec73f6f6de40aa6b847b73c50e7734a28c29ab26bd8226fcc39f00aeacb4287ae7386fd47efc4b52db1a7cfd813ced66cb58bff4e0aebbf4e0963eea021a3590a63033f99ac357254cade7c713f303f3005bf36f9973e63a5a07b34b7a091dcb8248472d4251759db1b5a5ba9a5c70e720e8e0aeae76d5e1b6f51b2b1757e2ae73da7dad79eb9ccb7caab2073de76b183e7e004fb05ee75d7357560976bf6b5d57f62248993fffff1cfb11325e606caf9766ddd1751ddad6b07b19fd4fffdc550e7238e779dfb5fb18476534c5e9ee6b88c7a26ebbb2fc4d7908ebbbb977efe7f72f775f18b9f,0x133568b8ae95b5ea25f87e0a7e3c570b42dff32b74c0fb56415a036e04675f46b65e5dc63a3d95f01548953685243182a874ca563ed0b3f184bae35c4d65bd3bf5de33f5ad5156abd072ebdbfff15693dffb73e7f7a0bef7a0fc71fbfff9e4dad3cc9f8ad429404d008a06f20fb17c02bcdf6c36fcfa9f817327bfdb642ee795adad6be69d842b0218c869abeb3ce3394afc01cf73ff53999f9bdbf562b3d5fcc8c36fe5c6d9e9b5ec33ae2b9dd6f44f3f53c27b297875f41a1efc738752ba5b4354ffc292c6e61092d81eadb7d3df397db62b3ffecb2dbfdef9f3d5eed17ab36bcab685a7ec07403203b7bbe529e9fe60fa7612289c7fcdfe811bf4d0be03c36354ff36cf5784c11ed93785d80b035dfdfe3bfbfeff59ee81034f1998fb4bfe4265e3435d46b9da2a73094aebc2129562f0f4c1ad2d2df429f5da813266adb6db2d3f61846d60f0fafe47be12e8f8935645ad772f5000d27043d157e50a895a42b66cdb42af70abaa195eae1678bcc550f5e5f994d3c9cf6c23b163b48671ad64e3005a539648b369db7a0ea41f42db3f027d2404f8673c710737cbd2d02f4cfa69de36fdee40e6151b6a028f58068b99ea36baacf75ac9e229424050cd742b7c6221e6764f94d9e2e1c944e95ef756fd1664f3cced83565728d7eb64ce710051cd10f1173f9a21744cdec631c9cc9d3f75b4d3144e963f63f8375117d1d6fbf5ced6bdcbc396568f9c2b2673cbb222cb7bf6b18d6b21385738eeb7f99a5ceccc4e9b226adcbe1c66728eb7b5d8bb70f22fec8bc5d8ff67e5df98c5f6,0x16d32da8c634931b4d69a9bf732dd928db83e7b8b62e3670da2e70df5f5d998d7a5fbf51e86d9eaf24c45d8d0896a8be1556367d6a0a1817bfb5f2e3c0afef83a4a05a52b974f9f30f1a1f82d98f5f124b2cd1efe41fdfee8498fdde4ddb3028b01b2c7a4f73a16b110b58f54b52db847a2dfc1e8d7618c0a37dd0fa20c51fa1d907605fd56cfaaac4d2b2562051c13ade980bf5998b41c4bd5a544126967522bb9f41279705ccc9035e360d75e1ea49deb71edcb26fd2c6e0de4329044437937f34e6b8cad633b577237f5ec6c99bb5b840aeda5e7aa0b471ef7f58bbe865c01d4c2c3bdde378d1898e86c0ccfadc0caf1e9f1e42b63485bb766c4fbbb72e55d01e82d7cfb5610305f906be9f7d5b70fbbdc0a1b147da6ad14356ee69ea39d2ddc99845bd6375ac7b5af25e793492af24e661ef7cc3596c15c07ed07a0b948b6a7c03eedd52a4dcb43fe17371498145dd15eb4cc223ac3843b0e78d247ec61d8a790aebbe3b5ddc5fe464c0a8fb4e64f0ae7bc79ae37b7c7ee68d1f2369587060e0143f3fd3d37d43bfe8f3e7d6166cf1acca8872350d1485c1ea6442da5633d00e9db517da84fbfedbe46b23c7ce00d011093dd1900acd4338ba32177b7f2f83df3d5ff2b43d0c56b6f8742bfc0341474876b7dc0a9f2ad6f502c1bf7ef3fe6c17fdde4c6dc634fd909cbfef7f0f569cbef11695798332e0f6fdba491df93d86cdc96a45811a470f7b5d1637fe89413e4788e40ad41daf5a0296f6309241ce9a64879c9075245c9f2d799e81ee3eda6fdbd902ccc357d4406703cffffd02130720be5c55fa2a933440c3b6da4943fc8faa557442b0a5840470656bfde767aacf971fec6deb913dbd1860db10022ab793cdd116a5a188ed0b6af31006d2479f2807ff617973e815df998025865964803071667b4f211e7d3b9fac8213383366673d654affb5bfdd7699fcbba0e8c4c79df9ef39fe5ee59cca114f3cbd3116746c9dbce0ef99308ef2b3a5ade5630f1869ec631dd8cf3f0fb443d66b5627019909b22ed691e9e5e2f4cfdefcbbf318bef,0x2de0df80dfab9c8a763c1fa7eb7f3da4f327ec669eb2f7c154b2cf622bbe7bfb6fa32f2fd4769c8f7c9e08f637799de58a5ee377fa8e4dfd86dc07d79dfd403872a8bdc1b6e0a97ddc262f8695f696f52fc4a67d8dc62d2e75add368fc3ba5ffacd319595fae364ffd9b3b875de3f7ef71ce83a16f008981615ac30a8f0c250dfe670deee1780c5c9a48cddcceaa81ffbf7157407e72da4bedf1ba94666fcdf0bbde77eb9dfc4f07b5e0e5e8a9d531d3839f7b731ff76bf32ab557ee1b2050d40fdc073d57d37e1f8be6791c0993f5eaadc76d1a78c33b9f5ee80a3d73cf305dfc233c8feca329d6a39d0b57919ae90f7c6fc5f664dfc2c8bb1960b66e23db887ea47d8a3f5249cd9cdf11673765df06dbf7bf6b1b7f4d34bfaa9cf5487e0fcd09010e5dd1d5ea0c66f219a3dadc3b1b77374d2bd7b0e1fc1baf8bd68fb6e5b6faaef6b573b77bf4d99f67f25e7d9e8c065ec6c19a60604c0d17d73ba600725d5ef92bd550d24d5b1ad6bb1775dfffe2fff7af657bffff5effe7d34e1e95965eeb347c99ed6c96b88c7af93179ed75eed,0x16f3a53046aa5f3762ad3500f993f1379fa83716f69ceaadcb760dcf9ecbd0ab79636ad434efd675761fa9ea1a154d0ac6a6ac2715cbc3b319d53bacbaebfe967bb5a7891fb6ad185ad92f3d005817ca94f9f2a67ba0b7fae5c5760c8cf4f17c4f3705362ad0b6141b493555dbae67b4a8a18455b3ff6f415da836f37c5e3bcc62934c52e5ceb725bbe73135499b14640f6c1adbe3361dd943cb2b75d8c57536b17f56136b47f3a1ec63e6ad56f3cfa0cf7b9fa0d0fb64f1063c46d18f9f1119ceb1eea0039bb00b1bb13f0970c802a4f3a72ac20d42a46c2ad0833bb067ba917ea8b88d06a03fbdb99b70eebae9d69b758b3f5e99ce397b0e493be7372eeace37fd9fbe1b59b7e13edbc63cfb4febcbb03b6d0c2b0fc5e5f194f4af27a4b93d2ce3b3a05c575712ee86751454799a17ebcf0afcffdd558be2ae5533540590e91546add777bbbdde7ed60bbc1c155de98342f0a79ef03496b1b86fd6894ad98f6b9e717003be12c659b196886b625858eb42741b415acc15bd541db2f39fbedc99bd55cf92f877d9deb9de02e82b6b5fb47990177d2d62de6d73b7fbf6b446d63a90e7e1e7b88d99b15e355427bf7b5a0eda7d87ecd0bacc3e6179d8f3e3cdb5fbf68f1e3c47178bb37ef779dde8c5f7ef5d17,0x6989520898fa550ba5b3eba622484fa6e5a8912d9254e1b08bdc036ef3179bed9f02fc98f898f125d5c44fde0bc53e30ccbe35a99aa29001f698bb5e577e7ceca9eb65a94a4bb984e933c41bcb8aad0aed13d8c2b2635030c4956f1a6cf5816383ecbd07e2124b1a9ca7152f1c6b8cd73e8161507d53f494551171d1b10fd9ffde96f78f7cfd4e2f9ddeadd299c9423bc7f7c38c78321296637a218895d8b3ad7bac0934fdc99c5ea5a28564bb4aa286d516e9092f0253446aa4ce25d0a40164acc4884a75d9cb22d257e12643aa73c479dc7750fe2e8dd1c6b4a8381eef4235bc61be25ea94f64ba04fbae42fd3abc5f6cd027d37e718d4d3c0b2fc289dbb4cadce5fb2f5a465938b8d3271ea2b1b2715285df67dfce1e3d918a07245ec6ee45d025b2ebb4db67e4d767ccd146b1656faae6b1487bcc43d2caf98103ff6f9c24d5539beb8eb5f5e3b79557d274d1d9812662f001f28c7fe1ef09ba027a62cb1464eea4ccddd7828e102e0256aa7f67cd6ab5edd6b53af7ef7e9b78e313c31f99dffc6c9dfbcd6277eaf3c317189c439e31695af85e6ed836aa13a71e17b413265f7284590a57026623a037a1e8cf37d7b0fce7d5843e59d27d259fc93a3159b7166d99ba54c31a3f05d61c63685058270f02d722ed162eb89703f2f05adef6214bf507e87ba6a505b50607e0ee7b078e6bb5652c6c6a7aa31f22a766e6498d152429ffc15e5d8f4ff6b431905a30db82900a6ee00b64cb525cc2cffeead57459a9dca6677a2ffd352d5b0f32d9edd8c2f34c2486bbe12d9381b9bec8c0b8583f05afc1b191b6ff432f7f0fb16192633d9ca739cb5ef2a01581e5f9ee50ce57346d44fd7a853f5bb19cfa7cf9fdf116d6fcf876145b9550660b8b0a3e0ace9d69672ebd918e4ad78f44ab9dddd76d886b7175b4686821f5ce9dcbc1ae282e87c5a5324e5c2e0a91954b5d77ca723ac9b1c69dbf9c0ca23c2ab5ace70fdeb215c49976ee72edd35c8fa4c8fd5fecfea7b2ada65de321d8dd333a3a6c9ddc1335f196fa9ffa2d8b2a944f02fe96bf5d510c74f47aa48b191e36f07acaf93e33d97ee5ecd556417a802138a2e029e451a199f228fafee6537345d0a0acd1a09e0b329b1423f55467aeb2a5f4d1e02e79df0c56863fbf7b92a43c57ab495786e0cf9e5771092fbfbeedb1e7df8f1f43d67d16b3fab41eeadf9eead40feadf23d5be31ddb4fc431e3fdfa76c555d3b5181748f854d3ca690f3a40b74a56de157cd42f768e9420ef2cb7997cb2f2528d4ecd9df195be8385a0f6da661f39b955ff732afe8fbdff7e7187bed35be9de6fb7607297f6fe677ffdb97eb0fea37bded2bfe1f141805bdbfe5c69f6b5deccf29ae84534e95353243feccffde7b4d1fbbd12ad432d6fb2423a4995eab34e55a978e68be679c5648e88efe4ace2f94e1ba64b69a6d4aa29a64816d950e10440fddd019ecf0d275b970f8b67e7dedb676a0e59d87836f3a7f5e5dfc5f9726fbc6f99b77bf7a467fff79d1b8375e446e5bcb66d5fc3017ada3213e2da36f991f005f0088a2dd107df4c7c8b786f352ab71b2dc7025b4c7de318006b70eda6150f7eb3f7efe97efdfd90e74c386023e65e7cb3ac5dbcf7fe67a857c84fd33f1a62ca6c3011a651323b1ec63aeb30d1acab31ec8bb18228d171864c986e5dc7bceea61f17feb39b975968d6def3d1778cdecfdad6bf4cd7ef8c39f6bb797,0x1973135f036b1a831cf614afa96f4b25bd44a7883c0b21e44da644948d2f0512080e79c19397e8ded135f827aa22b368375b831fff10cea18d517d0cf2c2b039284f5896a8f2ad39a9fa2b240e44af5ab7c0357744a6993f44f5927fa77d2e204be6e2845dd3a41a055fc94e62fd37693c93fef8b7f25a1a73e872f174fa2bb6b698ce089f336a6f532b74deeb0221a68889d47d0bc0025af0242d56bb801a910942da899f3ac931a9a96c9aee15e4204ac164b0276a9952c921412c082b6c560674aba73e7069a00d79d7f2481b93ea648aff15d36dc1a5dcd6c7ed2a13156ab58a8bf557f27bee682a42df02450aa9f948525940afb5f61525f2ed9186a9608a533558bcd4b1ec9f8fa42a2bf57938e949530a9c54dbbbc784718f58d3d04f8abb2438da55344aef505aaa49c84fd5c27a512090050e76cccf7d16edb58bfb396cd2020e3deedded3f79a3e25b132af2f90aa67b733065c81521eac81994fddbd4bc145fd27e829e84a653f9375df4245e279d626b9fb746432ea83b4b7657fe93b894e0ad69eb87d9752b2bc1bbf94a46af803de464ebd244e21b18128e21f8e4f4de16ab1fd55dda830368a58bf8a06256c7fbf5455fc6b1b9f203c56f9dcbb99f5d8cfafa57cb5daa4c8afe6e3f59cb1d03ca55eb8b8a2f5fea03f4fb433d751418ae3a692441c9c3d09ff01d63719714898d6b35e53a6496d2e8ed62a428f9389421132c661740c64acb97dae0acb2dbe72c537405a6e37fbab508bd0f94a57d5f87bab06fa9b12e3cccf023484d44bbb4c2fb84bf886e12fe2d25912faab6fe73216e0b393923b3ea9205757546e091be2c964a8bde1d583ce62c96ffafeb8f20ac781087a8fd9207102ea8fdfffeef6aa2aecf26946e4df5db14f5ff13dd31f40e3a870f5530faf0d78e0ddd5cfc0fb18e517720c501e34c862901f848f1f6a5676a0ad800e9f6c856666e3e8acf4a983c903eb7f5e46064d918d15196b7274bcaaaa8fc02fc632262ea0b0b8a98fe5313af2102acb33bf90303035a546d4a19f8c3348928d444afa8c97fd9fcf8bbbe6c9d9e8599a7a0a654cbb8b49c52489f8e6b01d5db9cd8afed93fd958a19a4238fe48e13b1ee561fe4b8e0fe2aca7bc57fd8ade9ce887e1b6d73adf5cf9ddcb897de47eb0f5f04dbd6b1587d5ce50a60ca87da0c67ca0631e8e45c70709f585b3a72f539a98fc60b8f705bbb5004572a9b15d48ead790d173e2a2965efe0abdb7b47ce3ad42dd40d8a58b016252bb44dba599edbea5f5d6a77250b8e0628096841edf1d3abf416ec047265145ef7855f757bb1b47363c82e6e8d89a9ac6db67f3b63ebb387b39097375ce78377f5aa88a8f26ac80b5ded49fbaff6e886a4e2aa2d330b4cc52bf48723dccddeff36d6b373dcbdd84f5e6b378b48837f724a52b42af757c8bf9dd32ee2a7640fd506916ed957383b62af213a164b7e1bd1f849d8ffedc39bd3517f2ea0f3ed717a9474e90f42ba6f4dbb35ae3c88bd12dcad0873983a7c40188868aff6ef85942b96bc2d5d0100aae429cf81ae91ca47d672e125f99f779d7e8dfe956bef751efe9872daacc3a73e948975304f5bc6c14c61566af9fe2618fcc3ec52b831c5bf3701dd4904bbdc5fb5deabe47aaa17e2ff15b118e96b43bf61ae7e8f17fb5d316e7ad687d05db2eae7cf1ba1cb6b9f29affb739a9db81ca517c19af386f777f3a7cf64fbdbfd0cc46d294fe5bb667d3719ff88b9163f5de44ef9c4775136323bf09bb8baf7b457eefe6f1f2577f370b55fed6efd79e3c333b978f218cc7297dc37b78e0a8a26657bea3202dff9c7edc8a3cf20f7b9cc9cc67b28c44abe0093373facf2102208225640c9394ee9a98fca6b9db3aeeb55b9b9bb12b2d44e64f8fd765a93b69a35006ddd7e81f3fbe71fd9f9f44feb58c98fb91791ddb6e58290255db2c43d665649eadf7a3ac34aa1780c44874b768a94b669eaea778ab54ad7d88a62dacf60cf413f4b7fe5fef9977c10a9e335014327fbf932ad4f6d125b25ad52fb498854508e708542d82e6705b9ca28fd63c52bedc4c99515c8296d70d81b53ee2eafbb6e1f80e7b86a6980a54e795afdff03c3b599b7988fa59fb7d8caf1311c8177371b5fe6af879497b6d4291b565a0772f987023e3ad2afbfa6dace96c8b54c6cd20360dd1ceebf7efedb6ee699d9cebab5a45ec159df520445f2f73519ae4d50865c9b974c3d33de0a80f7ada4d3d7bbf4cdc86ebad596e1c5548d2c942e7b5a32fd8057ddfb9bf0dad235e6d31703bfeafeb9bb8439e332230a478d831f3c78f7fb036d8def57c8fb103255212b5ce34e18618761b4c9866ce6ace32b5aafb07443106d79c6238c345e9dadf0cfcfd97409bcf405880184b4e9dffb815889844ec44ef7fd1b5b176d33a74f7eb3f7eeee6dad7e32e74cb9d93d8c6bf4cfdd748eeceff3a2eb35f97de49c428bb3f7e99c918b9f,1],
[1,0x2da8237418cb5d6c6912bc393bdbd4418777b2308fa60be1b74dfb2f6195f2e3e9ff588ef6b730dbcf89f2ec63f26d09ba1d5ebd16a1ec2b6c397cfb6bf5b98798a343191cff66748f8d9a33bd6d45e12d79bbcabdc2e6a8f68dea585a344802bffd87cceab7b1d63ce8ed9563b646e0d736dbeab3da20740e32fd98041f606fa53c66c3bc721b5ee5d983c5813a0e3073c6577bc56bbd19af7cca43f14375075eb33daf8abde16ad5bcc26c18bcb3b061d80f61736aa97c0b318c19dd4639b618ec33db5c5555c5542c1b9e5c66acd58cb4b3ab441dad8751dc9de6f6344bc3d2dbcf7a8757e80199543346e5db4b194ba345c802fcc764679c57e7736677716ca335d635be6dafd8c7319b35fd8cfeee6f356edb34fb19cbbb17c3ba30cef3bbd8c38c33d87,0x76c097f5ecec39a2b0f137a270de68011760ed050983eaca0b0cb1364c6e2ee5efb9b95c133a60888b04cdb1069975f9acb324a9db87691dad6b18c7565b0eb79ae5f9b7bcd7fd34d317c32e2e30c36f6bb5e7,0xb552eb53ad3d2aadd22293dcbacbcc08535103a4feeaf41ab2f4f8555e78d26bc4af152a6f73a2d0b9c4176fa7d3bffaabddaed5a54e918a94b4a95dfb598cff8fe4da83e9a2798f08ffc1bc5e2dce77f5db85653cce17ad49ec405a8fd48ed0786ee9f9f16d7cba0d6ad858216eacf0b6e1bf588b5da42db535f6073db32ed3f6866808f81db467edfcbdd45fae78f6c333df95d9c5bab0d6aeafea75917633ba1817c22d7be16e93867da377d9314869af753ee31a3797dc83986d76cfb78063703fde1d66b58eb5a9b187dbbc601267e1f929ee46e6b38e1647392cbfa2a609f689ff631bb9fc5bff7be1bce9b0ec0b386a3ae6db9dd74c8eff0e46d1d3b8e95333eebaef96ddbd4a3ea9b73f6e7b3eab08e5e9c3a5f6ed2ea27b3aeed8545aca02ddd668fa2db362850fa55ea5bd88f34513c45dd10c82b33d338e668b6d61b584edfba5fbf7e7ddef84d6a8a35b3d922b5bbe76f591ea29b4f66f9f48be5cfbce3a66ba877e059efdf99215cd22ffb6c1ed63278d386594cc602281b183f2ccf3b5f030b755fa3bac13aea1f6a1b28b39d4ace324f21806ed9013ca0bbc55c820ed79a30673e96d247a5ea495bb48f98c36f59c08e73a28afffffadb6cf083da979e7a69a631d2dbf7ee0bbe78d3e44b3274e9cb28e05eec6b1479d8f2cbdd1764fcfce630f1cd17688c6608f7ba22ee5044ef0e9507b2e7c3a5a2ffe97ea67f39faca1bd1ec5193d8fd8f3f2eee9933745dbb6a36ff339f1ce3667df09947177ef9a317530a61df9f,0x580225e2dc2464e0e1f5536297eb014b925eb1ac22b388263014d2ae2d19b4dfe6754eb27a5ea5290ced63699fc25fd0634091273bc17b5035a8c318ba75f92d7a4ef7a22d3b66dd808ca0c9747ba9c965753408bd75fd52e4be6e9525a4c9aaa61d5a66b7a0dd15de568a50504dd6417098da940fd58162726e4925bee1f2569e60a7fda565b2523d8bf4bf6a12546ab1f87eff7b744454630390b4d27a2fa4dcf8a50df84bef5ef86e8624835407d52d086ec5fe5019b6f8feabda52bd7a19a027d77140693793b5c27943d7063017d031604e02a520fd93243a85b43905f9c7bccd163b1916edc1cd022d470efd98e35df8ad04012deeedbc29719a9e8cd572976d3705636e6a9c377d5fb505bc2227c5ae969935ea55887b8ac4c618bbe2582cef65fb00440bb033d204d86372bb784e97e8f0f46169787aca9b5aef700040cd1c371469aa815a2f336a8b06035ad0bd56700bd04de7843ab6fa2bfa219250e97c2107c9b4a137697dd9212ec4371046d688dac88fb5a642666c06cb1b2ec7f575b6d577e1ae33bc04296bc86e613892c15f461a397f79f866dd9a568e3752828530851762e1ed872cbfd1c57183056f6db74ecb0d0afd5aed5add6a1ade6465ce7193fed3a3af3651b8bed0d636543573b15064245c4331817f369de64ef5eac0cb474e8df43536c27fa11177b08cb7ca0267bd926fea7541bf9eaa1fa12f052b43969daeff2d7ae86118db32da86aa0f06feae93b180a66f66d75b299aba3b1fe18213fc51794816edc4996c16e213dfa190a2fd765d96eeb7dfd2e245cd7dae21bdfd77c907ab7f75c5863be4ab0232546134df383f045dc422fae038215a17968ea3ed46ee81968576151af4016d971eab811d33f543f78e548f9cf207bae065207bc5f4707d566aed9f86f86a6fc67b32e3aa9ff4f8f54f7af1ecad7d435a056aa2d1d0b95d6c2078191dbcd4ee9e5cba4ce815c7f0d940ed2f3d6a77a98e914f1274efb0d4d17acd83d7bfb75eade9d1865a9bbd18f9668bb79dae3ad6029e7a6b606de69eb96f07a513fec5cd7dd0d9a01ebbed066dc1466e77c17fccb72dec969761bb72fedf85fb15b399eb6987b6042c1d9757fd66d31f36260e8cdc83f39ac37f58c67fe417e22bcd107735f8ebcf2a12f03a8c8e7cf391c5ea284a25e6ed6eb064152e0995ce72c703a71c66fa3000c2461e93edec07d4d2eaee30e6d50ba4eddc61415cf30e40c1628732260e8803eb4221b2396f6aa1d7e22aa737bcb9194721c32846f424f17,1,1,1,1,1,0x5a3e75613b8da098dbc4f9211decdcd1aa6d6b209cbccaac86af312e1bcf59b73750b711de9b365f1978922b4866ebd1a7e5345e6c9c3128c84eb978bbad631af39113208b97762ee47,1,1,1,1,1],
[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
[1,1,1,1,1,0x49db5b4d2d67ffec6bad75743b758eaf766ce8e7473badded476d62ccdf8760c34e6f9c719ddf17,0x5ac700b0043828d928cdf25185bcbb942a611d922a779e52160adbb109036cef8db2b76bc006e001d50ac9a270092b764ea1a36e017b84ea030f91855599966ebbd9b28c55b5de6a3768db6464ee464ec9cedd6c89ac91304647762ef17,1,1,1,0xc49cb1be884405d185b83edf2b61fd5e5381d420dfdc0026da176d97864a7db298b84aff07be890667d7fc1e52aba1728372b39033fc46d832bc54db41474da5f585c73c840df46719c6fe87becb7d0110b058c3be48e48c4f17861c8face04ff42013b5e8bf1d0bcd9558fbcc82f3cbf24686429d58d16c1aa8f34c6ac6b1be6da22756593abb3fd8808f133451b58c6c5df978f317,0x2c6bcf2c3f858367006dd5f43b7c7dfd893fa4122aa7d2a8026851d74b50a221edd38fa346f7d5b9ff6c9b37c58c248b29efaf0c48780016b0f923937b5670d76d8e66e031bc2501a70e79b2959f3fdb85e79f576df4d7a72a6ca9c29e4c493a07368f93670967f3107bbc25d76e5c06d5427cd595d1347d3e27456b18d68828b978c26f17,1,1,0x1254e8342229af735bf4c6fc0e8fb5cc43270ea8488b1fb05a4f769297dcd1168baf6fde582c660d6e8f2dd5ded1e4e0f42a7aea117a0866d317f3fd9b1aaba81dda5f44da22df547dfa6aea97df2d745d7ba3dd76dfa8ab485af145c5dd07b5d0e818cd948d4b30170e5f867b67377ecb1317d0d18cf2e0bc36f0a6bfa1e1aaf1d74a0f0f5e443ad0139f2e87217aae9edd7a8b07d8a791ea15f26b8956a95ea923b7ad314402d76e2bfeda5b65a54caf1e25b8342ef68de5e7d416838d52f25f30d5754003fc3eba7d6f151b7de2c4b4b88b0d8c7adac13f7e3dfb546b5d13deff7e79517bda950cea1be84b0e85320ccb67c74afcb5f08bf33d1f216851ee97ba1ecdb0c5cc146b508690951b7c8848fc0fddb63fb3ed6c7b6f0a93356d46630dfbd5b4abd99a5f30aba583ed826f084f3b5eac7bbd60d509dd42501d28efbe590052c280bd87d5b5ae5c6a96e41f7958ce5d8ee36fde339b762df285bd2defc4f9b723cb64117319664252b2850e03081d578323e51cf9260b2de1ac33651674be2509ae604c6001643c9d8b02f77756fb102e7a698bd2d635afdd5af776975d691dad5965973ffe5ffff68f6b46186dee6c7b5ddb177eff97238f727247,0xfd6e550d6cf076b93e7bdccb2b8ebb4eaabcd0b26df17f4d15c44db573c1a45c7edb0f6bfe5daa1ab78710de8c47de55184aabcda684b6266eeffa2501bebcfcaf5e65fb2bd8c391dad6b1a99e76e1a165961a9a69fed3f25bbf7efe5d1d83b75dd9d6edb362e30c361de77c3d87],
[1,0x16d22140a8c5c1ab35d01f501eb59aa97576506915d8ac6a5436edc4776afccb64e911fa468086cac1e6b8446396f977112a0cec5c8304839a68dbfbb8c86a5f41727a669205fafd64f817653d62dfaf2c68373b65b8456e350ceb60f7d7c01a09a8d9e19e9910746b3c190a94351f35ec01ea09af8a19b185f5568203d5c12447e5e28eaddebbe746955ce856b9aaa64c1f9c785bfb59606495d6b791d61e6a6fc7a961b87549cf697a80ea8cddaa2d7e288c0c23504bf5c7aa2f1939fbe5683be236f486d636b9ebcc70176e27a5062ece0b1005daf660583b00b8339896a2da12d366ac05dbb2adbdaacf03ab053ea0942b563657b801f85828c0ba05f8601036d6f66a440ad506aa9abb659ae00cef0df524feb79e8f39552ba00ca10bb3547a8a6de798c2cb95e221ab89a1e272f50ceed96d6854514706d6a35897e5c5a1fedf34b4166e831d0f2d45418b87a5bec6733433b1d0bde34e1472ebd08c37bb24a7d0a5f1ec66016a17dcaefbe07a5d0bc5f3e3baa034371aef9aa8aa5c6e77574011f57646d0e0a7b2daefc0af09d58eb0dba23b27686816bc5fdb7d7b50bea7f966d75cf4b717d0cbaa572fd7cdd8797df5c54337c55d4efd57cc3cbbca34b6bc1ea8087215ec5432377cc7321ffee4f9988546d3ecfc890241530b21261e84e7c802bc0961783cf6f08e01e0b0b4ea9e1ca81a7221b2da753d3c7d87f97fc4bd37a515a7316b3e2bb7e91c0ee595747d32ba7fd28c0a168d5117061e0113fb33bd49188cf082a8dffa98a37c8c2d79ca2a8df03b6b9efb954717ba5a1cd4aa580105d8485802af2b3548daa2848e04cab437f9c5dde74b6f59643647260bc3a6567e5f44da840ec90c166e9dd02fef4336cb05e96544dddb0913be5d678d5ad17a613a4966de71861b6fe47fffde76b48eebae91fa368c67763191723bc4917,0x459c8df8790d6c98bf47cd0f36638712f78fdf9326a8a432b5af3ced89805b51ec7f668f6e4fe1cfc93f173efdf976ec7db876b5ac6a924cd8f75659619aa6676baed2ecf1861a7b733c5db4d34ffdfbf7cf92f8c089e8bc9938c3cf,1,0x89633228c8cfb5ea570bf4150d9f267cfd561e41f3ef73ccd1d76975eb04b9cdbec6c39edf5f841e044ba2caf10cace34b2cb0db35fb47c26d79e9a69ffbf7efe5f0ea28ebafdd8b8c30cd1cf9ed51f0bb0ed6b671e79ed,0x79be7374c79da3dcef1ceaf73abb1254ebdcbc5b95ec7ac5fe37b8e371779d97ea5d46715345cce7f34f1ac6362eebb17888e977a69c426f17,0xa27b2a2a205f9e3f1a3d3100fbe65a1d9fa2e41dab9ad936a4ce1bf967fdc09f9fdb63f18567fd35fc337eb9ca25ca416c0d7f9a1b6f0a61d7432d85ed320f3b5f9e26e43f7ef733e9905572fc276a28a3fc3d68590403a5c0e973ae77965a5d7bdc9e766f27cb0227b016299825f66b46f3b6155e75215050e943cbe29593a1b1535ad6370ed6b1a5965866a8d6d34d3ff7efdf178ba8a35ddd776762e30c361d47c3d87,0xe28655b257a432b56ac80b64c14de683d705e6cdc5d810f604618179772122ea34fad0ed684fd5eaa3ec7efd90931ad6bbbbd150d358c6ff5bfff66fdec51b48cd8bacb72ecdb6611c8ea3f24238f,1,1,1,1,1,0xbb7d7fca98cd8fec37fe0b79f5fc0b38edd9a30f2b5fb62fbdf4507382867a56d34976e26b7d5f8e0f58c5eec189db4fcf68cbdf7ef77905bf1dae26fadce61f2a041e044b88aadfcf19ece3a8d51973dae0c7bb061d4529a47d3177efd7bb4525aa3e1761db25ad6b1ad76975d59659fc99c8773a721d13a1d672e7ffb0e5effff8c30dbe4e30f264c95dcb75eed,1,0x48d956b488d0f45be6b0be6b87ed8de56dee04375adbf0b5623aa6acea4f3d035d3bff915d6f6def98154e96952a8eccb5a571dee90ad543e0c2fd3f13f0cfb31fabf4dcff4ac58d513f85f1f7b05dfa20ba043fe7e77a879c9fbf34acd94dad842181e0c3364036ae6dfd8431cd60e88b3ab74d44726ded6e7345dcdfb63473a31b6aa9bbde22fc98569bf33f8acc14fbf2e7f5587fb7c6f96242fbe711f702c38bf6b2bd63d9df764762bcb32bcccbcbdcba20a98b053f9dee6194f02704d7fbf8c13cb78e56c699956c2f97aa2bbf98a0e199f6180511442222acb67d817f8c05ae1ab38c1b4b566b76b5fe30b9bc4ad8b67f9457b61dfbb8ab405fde77263b16048647188d033d266a0b7daa94037b28dde0c89951918ea99b93991aa8b919717c3bb77b4fe1dad6a26eb7f9f530ffffb6959abf133ef61cfc62ebde5eea622ec631ddfb1d987],
[1,0x640ed43fe1142b5caffa47fc0ebd9724cc9c3c5ccd414e4d114cbb035efc1606dd5c169f88c8166a050c5a09ef63e0bd407abfde7f996c2d1e6798d37fedb73f4c845616cb0c711699d7c0cd3ca7af7068585a11b228477afc831ea8bda1f647f2e56c7cdfff1cace1d2999d41ceae5db93fef6864fdfa8fda7dad744f7bfdfb0a3dbdb3582ae058216efe37da36a539a8a28fbe0f8063397634ffc31b5437ef747766c81282bc21731cf4f44f3bcef2cf7f47cc37dd73208b9172211e13cced064d1f2ed065e5d4060e606647264426622d34c5e96b1ad7ecade776975d691dad5965b33ffe5ffff6a8d68c30dbe2ea28d778bbf7fcb91d4727247,0x10550adbb4659319b72fc6a30d1ce55a4746ecc02d36980f9fdf177e5f15a8c77189f300f98c45b57762ed6b7372faa1adf6611cb9b222c0ac1eaa021e25573ca2bc61dacd9ada76a37b31aebf6b1d51999da7ffb583c6e8f6d9b49f6b161ece8f97277b3e39c48dde79775d8c5dd,0xb45c91b0f03aa1963e7cbb89f6cf5a3342b34d544f9e1f7d2ac4d73cf3ae8e1b78a16d856d3f81d75d85099a850e5b1bc31be5c6dfbce1a4434a60ef6bf2f9337bf7ae23451e1da47691ba573985b66d94e1e9a7ffffeb226d6ba38746d18c361c66bcf176c5dd73ef,0x2cedd9a4f5e8e95b79f55bdd30f6be9f1b61e1805887169b55a10a85d7ec8f84429828257eca7fabb12b8651c420aa3faeb1022d57ece777d76217eaaff6c53b3b8451608b144657f5a55afb05a17a95e2ef916f556de1d36ab2e654a06961ad4e8d55aa8e8fd1846d857ffeb65683a7fd63f7bc8fb7d5666627ac67a9d565d468888bc70cb7fface5724ff68e7becbf53ac67b5cab2ea5d57ef76695df46f046e1a19be2e3af0bcf4ab7da5ea2a9e9d6856f1093dff54fcdc03e84b5076bbc10028d1ade96889a5cdf8d8ad720dd054686e45ada8ad909bdf65dc2d561488bc71abdf55858cfaa8ab01a3c86e77ca8bd7416b3a3b55f8c3c5663fd3ec37a0d2ed80c657577428e6f33158550ed9de2a2e31881231792d5dcd946f21b0ae46fb3ca2eb3ceb437d1b61866f2c32b833b021a2ef38d22c3b5cdf2e6cab6f596606d666436443671660ace069e76d44ca8a96308eca6923d366e2eebceebbfde7fffdad690a244da23723bc4917,0x16bff107d76fd8495c79ae2def939ee91f370553b5d1b34ba20f8d9ffe97eed1d39d89cf329bb52e29f62ad0da1c3ff1a867c8219abd40d0c3b55e45f436abc69c3c03b8b08b73769abfeea2fa198b465e3035e8a6830cd6287181811225c5f93daebf5f2873ddbe55e5d5bf7e22093a83342a6cf87bf0d58be3a0477601aab3d72fbc5354b8318ab9ae96e37e95a349d74697d2a59fd8c8a2beff97f6eae5273a5b5ae9918b69a85ba3ccdf4fd2b65c1e1bb7f96a9ef61c15f5eae77dd02ed570b3ababdff05bee1a65921aebf57baef0da8273544fa734177cfa2596b7cffd8834c626a24e34bf377ad2105d88283a59b8a11c8ea835e8f828be1bab7d5fd965e4b85cdf0c3e0b888a2f98a3eb652ed34c4ea95e8396882eda757012ca42eab5d3454cc7a54eee14a3417523853a765e9aba09eeb6125db18d66f7ce6f4ddbc4cf547aa952c79f6c75215765d20412fff9eeb3505efca5e71dda28e9adf3a6e0e3222b5bb023610b4a8fa714c47ccf9c368caaa86de8e9a1cf4f507867a42ee8076a793eb157c6ba156d1aea2ad23a6abd33b7df517cd05ea0b11cf1faf1ff90d5af0bcf5af07b055b5cf72e956215bcf3bd8c22a6be4eca978411233019a7585859df2f69bc29f2b1aeab3a499329b36cede16eb18c5ce4ed3ca8c873c426ae273c0a1515435a18593050d0aabaffae6b9c6589d3d1e3311db7d0feb2cf5a64196034874ca8d938182f5e1c51b6a20f759501638aab7f5989aec61d7462ecc5326cb2d792cb2d871547abc033e5fc97042e759044ef1d75d84f0ffffb568136c03776b32289d73ef60897744df3786f02279dc3baeb5d6ffa69a5ab2cd8bbcee6c9de09d61ecde197cb1a2eddfbe2fbdd7762ef87,0x13607b02cf6c676d013166789bd1ef37bfcc3b52caadf7bba283490427db34765d775945996b222eeeee01937d7a02795c1ab769b3c370f026d63aee1dd23acb2de68e5f9b79e9a69ffbc61868be197176bb5e7,0x2d1dbe5e64c8dab67d6bfc1cccce3be79899f3af2bd569da203af35fe439db90d81660165f2d7b8346ada22b7cd99f34208eda203d5f882de77de346f363aa34d1c23672108a3a037da148c32c17043e6cab65455b35ca8ab4360ec8eccaeda8e2f09586699c2bd9d5e67443b8d47176b797672e47645df97,0x16c615445c8419b9c3b6f24ee01a3b767299b29631c6a3706c668cb0c7720cd7f2be62e397e396c60cb272abd97cb3ab565bd9461081f33bfed8a2b7759c8ed9c8bb6d40132aad9c85786abddad6d346f965c5f0eb2c06dd75d19938ec635e71dbfe9a695969c8c5d6,0x71268d17e55adde33b0ed94b18e32f76b5bb35afc7a8a28ebae8c7dad3ec9c04ce3b19fe9a695969c8c5d6,0x119d1a131a23e5d45d96ddda5790a1546d055d1e5e301c62ebb16ab6cdcdbb2099492b1179532f15ae75eca30fafd12fb36cb19bd08f37c7f338119d5ab2dacd9585467fdb1256eeb11a6117a3784c1099b5791db876b5acb5578775d74662f73fb0eb322ec67fa69a565a2eb35e2ed,0x79412a1d675175cf1a56eeaf7a7f85571229d7fa69a695e2b7a30b58c6afc4c74e0e71d8c3af9cc3baeaee5a26eacb0e8c5d6,0x794a8845cd21c62c8b4f74c3bc78a585ab6f2381f2f146e31f35772b28d5f382ef5f318e6b7e95ea321cd5d944a15f66be6bd132da2030e5e197191bcf06ddd73b58c6f1cce6c61c8f11c9823e67b0f9a3cb5f172462f997af7,0x8ba66723cb5cace3179c5c6cb821b60ec874991ca8c3924739cb27aa1195cc543b8c1b5091d67657770eec5d8bbbcac4bfd34d20eb9766d703b336d631aca8be1d65a2eb3aeeae7,0x1c777e914dbf70847e13e885cf3984aee76dbcf7d4477e1c0c962a3e429ebb34f783483d7f02a88b2618fbe85b9526f93db9739c7a8359b5dce33903f58559ddbd06ab97a29825da9f991af97d10d6037eb82eed382eee679df412f708d87ba5871146fb2397a8285ae701c2435f20bcba42d065fc869b86f85370423579908e7b4d355bf382b1b704b0c7bb2976402130c4051ee06aa03c9a21fafb0abc6d1784d788139692b871bde177094d517dad251e94622f75793b4c8161bc9baf38592b458602dfe0496993764b2c8fca6486786924dad309c90aea8aa5eeee4de203ca7efc26ead7240ca5e96dc0971ce5460b8fba5b5862bcdc697c68805304ae184fe315cff2c2281bf207b3712ae54220b550ad0c9f6c5c519c62b68adcf38e2eeacb6ae26a8b2c9a309898a5b6807e4aaa6af429fd18420d6056b92bbcf0d34a0288ba37c4caee0c17692837c38b5bfff167e9af042c68aaf4899f591a6b39939c9c441217d154b62894c082a6f1d2354080c51c60426bed3b91caccb08769c126a243697f9198a8eea4a64c98c38f672e83a63d289e75247128ef679d3315cafe5d12c553db8ccd32e26019f0ffac48cf4d1a496ce790d0d99c6ae9be06fe0ccf09fab809498f72d195a11c1374c8b4a8fbb29db374a235f91d07b94b904b18e9720bf5ec9997d1731386f89693a26fd4a624474ad12da944cd912c1b3279f2a33aae19a55ab41565e0349618a465238d70c30b92ce1a5fb16dfa916a00967d8247b1e827661258929570db0d2f72ccfbfbcbb324da99bf0d595acbde6fea495fbfc3bf7d9d19c08ea1078e1d01779099f1e8ca465e465284649bf27d7554b8dc0bd0abde5cc7b8ca0c9564513f2c25574661991e24cd2ecb7be60c9df464a652127a4c240432041927448bb038944622fe32bdfd9ad600c3fe0eefc0236ba62a1bff12dd89cd259862fc5576ed1388d429787143d444b818e5bdb0f123df708305c6ae641306f69a62aec40fd6a1b3b8a87f11564ac233f1ea864eab4d0710929c38a6660731edbeb9e6ae89904b5c79c8df56dc3b10c6fd144a35f9e667124da10d4be8a16574683b7edafdd748dfccb7931203905075816cb8cdd0bfbd897f5e5b6261014f78d6ddf21b867754e3ed72bc1fea85cfdc6690f6d1774a787fef65cb1229cec49a73c24f599896cd7dee98c9b09b62e0a92c3ba5b4b38f9e9a2d1e1f0b9bbd81a980c9eb41f7d63bd3957c6bad925bf4f30b86a435fadc3a4fd77e302698af72a2ada83cbfcafbadbd21d4137c3ec2f28263be744dd301c1ebeb54d264c9df8f2fe79fea1905abe9c7eb1e8bbff5d7f41b41fef4460f1eb0f870f20853722ad6fa96eb0adfbbf59d7a68f7d827040f61969a5e7a7a52efde2087b8273436c7ca1b0e44527a38af70a7db138e4f539e63d3fbcfacf6d65dc7c3ed6ed3bd4b014a1f6984e9c3c9c3cee5f59ece3af5fee83f0ea0f8fc27c546abcbf38fdd388cc128df3cbdf466c1e6c7a233649cd191f985e6c460e644fb9e7df23363c7bce3fd50affaaa05d761b6e31385bf69735c32cb7b15ef38a93ca995ce5ffffc3ffdf09efc3cab7a541fbf79dfc5dd558d6b5d75da461869dffbbfffdeddbf79f3e7f96b45d6db6d9f8f514522f165e204dde77c3d87,0xa00220d8093b3e3e25a16c05e090641c44e7dfa13fc8f2489b41da831e9b564b1e83e77f25ee173433ad74dfad0518a2f5bf8bdfb4ef5c26018e631de08ea13c5aafce3413c7b91c7a0fc44b7fa33ab1c42d11b715c59d85f12fa0fb1b3af7673bef71f78ac2ef44193b1c05c2fb331d2d78010bca7dbd03146bdf264ec3f4529028c008028a16ebe673df9ad8c825f51e8ae9f37e8645d89a3e0d8f16baf031f99763d9530be5bef08690ae3c1dfadbac7e06bd7f81ae7bf7fbe1f5ece3c8eb4fc6d623634ceb0612c50d93f0e4f5f0c9a3d6ba07ae7f5e6b206bb453ab965133fe7dd19cfb323fc833a5ee43500bdfabaad1bdf45ddfa04efcf7baea27ae4c99d48fa695f79171b6186034d68975cdee77f7a4977ac973f5d6a9c97adb3ce46a161eb2d07fc8c5acb2c471eb0ea6d710fccbd030f8c5042f923eff74a130fd4c3e8265b467996d737bf6c2d95f5e11a7e0a16f37c80fe52dc7912284218aed59f9723eeeb49596d7d6aac77b93262f25dff2f4adea5f2d4de45e07e3a0a3ea0e4d36eeb6ca7bc774cec3c7cb9527f8ca227ebe487823b6819cf3fc5dc5a0bce5fb41e6cee7ac9652e8ab0282032419adb6c30fda4efdaa114a096a7f124ac9d35cf5a4ce6d311e811315eb01f6912bf1474734675bd04bb1b04de2f64b99030ce6a16a90edd2b49dfbdc5cf5c1cea518ab468177a038163b1ad889815ca14b3af31cec672ec779775d771ceb915bbb90e1d06dfd1b7ef3b58c51f91d94d317f17a7236e2f85c7eb895bdcc43a5fb13e484793cab3defda20e464a8e04e1368241da2e76f24e9d4ceba372e4237bdaf146d8ba64cc845c8eff67e5df98c5f6],
[0x5a629eaa12d03fe828d752ef23ff1c21155caac038a180738a667b66b95abdeb7962e3faa33ff30454faf787323d586d597d2b5eef1ea1ade7485bd3bdbdfbfb2bfed2af0d4c652d13a43ceb18a7be7e1df41fb7c1ae4679771685abf2e6500c1d81b86de79024615780a1b0e0b8d3b5cb9e246013fa76f5b662043e1f0a17bc7efde3e77e0eb6a32fced3e3fc89cc213e2a30dbda40bef5cbbf32274e6c5e23645d8c6fb303ea1fd2fa07d0b7c5617e079dfae767bd7bc979d4708520c55af5ff0d7af77f15ee0e7334f6f7c98453649ab93dda7745a7a66cb99df200d5bd67799c0399de7775cfbf7c85effe7d34e37de4e3e39be238e6478772aa881d687952a242a5ceddfb6fdf87a69a5e15319de1a8d17363347b5a89b5ae2a869ca8c6762eebad8baf76ffff17fe3e9a57bd2d5ed1b56597bad878b8f75f18bcf,0x28dae61365dd80040117f2062cbc241e9fb7ba517e974792232ebe5b1a12d873022b75dd4b852f8a384bced7b546ead5f12409fa053bde045abc24f0df8895868dfab709170dc083d225c0ad8c8503bb30f537ed0af85b097b21bf2f3ed345f6c6d17aa6479fee99d1621155cc52b416b3e5b83ef511e2415c8b95e2392ffb0ef8b080236d4e5c59be87be1c0a286d17d725a66511e9acbb38f1a6383ee7237f4932f163053aebd78a14e457c0bed48aa5df6a0311d69cb43d6d97cae6b623ced48939a0e12dd4d4bfff877aae778f00ac6b392ad92ceabcd680c6380bf24336ba596d5e721724af9f8bfcd6452eddd7a2e89d24eee6ba9095d4daeb70aebe351493d24d51483dd369e1b1ab11cf6b2d495abb73e3d5ab166cf2d17ccf78c4c46cc6fe93a374724661da6f6419c79f93f5f92407b166c4a5fb82c2b6295b6eaeb0788a9042823be00ec4374ac7bf8ee2a3a7606c5ad330f76c8834cbc800b7c8b5c2b782fc9fb50c0abeb2ce2eeec525b93f5b588d8b85365e7f9ac2bd103ffd02c9a29c9516bafaa55b1506ab99d6ec403d21b33e6207a3ad592196f4bdcd614ad927c41114cca5be67d6bd2d81d8c808b7bbbd5d9f3f9ed660bb596b67edf7297cdf4d58a7ba3eb63d12297e9eb374aa11795838a569f0077cd95411a7eb36bb1d4e717f8dafd2db7ec810892199cbe705a0a5ee5f99260c8195186e0a71df9972e8c593d22481832f3c3885aea937a42ddecbe4e937df37bbc1064bc534cfd6bfc3fd8d01781cde2d1adc28b8c9b46f4c5d57add0e2a05fa5d6a700ef9d336ff76ece86acfa7fc53db275f5bc3e84db87bd3d47493299dc3e55d39cb17941afc38e4c81af69f3ba568ade954d2294c6f872da9799dbf5bc8dce2fb2d8764b962797999c5a4bb0774ff85adf6f64da335b6cf282b65fc88f216c80ad9a91a5e80adb598aa4a1f61b5bbbb2b4b1134625b63c574e3157ab0ade020dbdac50affa6c0fabab77fd385c26fbb1fe4cf45fba6b7cf3bc5a9a2f91af721418c2fed57f50fa06c496860d541ba49ea1338b64bf4240cff52d62af4ec27fb479d09fe100f9d108ba3d9884e8f82f773bfcc2d53bdeb9efc50b5976bea1e31ca566bcdd205eab08915caec1780c7cbb9752e7a60581b4679d22ddc64d0b8f88caf93c3d03f5976c9db83336e650db10f28768945c6ffa3b12d5bf4732f2d0ee0471d4ed59add62dfaf66929d9632ddb5f398428b0b0f53df45f2a95d4c3987efe8e40282910b2b48ad753508bdfa9aeab663dd1ad6b570601630b4e747e52ca70bd973d56dbdeec29b7b4f852dea3c156750764275b666c1dad4db513da1a536f1bb5bf78cea93ec315ce186811f0a22783384cd217be3d5328a0260ab916c07bc60fc1a87e004917828596a2d7c144db814bfe1f0c3ede3d86a4d3186b6fb10da3737144e4158136e3fc9ae6e72f7a75659a113b79fcfee436ffa5ff4c7ab5dec61cbb7c47b87e8cbe0f7d365c5f286af3f2ead7e82b2ccdea3f49ce5b8074de39e9cdecd97cd18b91db1e556ac8f2abd5ce07962581e15b970ffcab19237cee4fbcde1bd9d771be7701ffffb7fd6f1d77590c79dbb7251797603b054c65b3aad847717e5e9a6987f18cc03b476eef21878b8c3224f87b0e36f,0x1ccec8ff8496f88e80e7a027ae82add016284bc962b5cc40cf8042b8579e802e32385e4f9fa0be008e9334bc218c24a6a81d147d90c003d99c6c1bdc92c7ef455cbcb7e36b7f7e3c1d7afdf05afc65d7648cb64cc0170e02a5172b58970fa205cef166dcd40f917614dacbd05acb43d0f100a4bc314c500423fc001eca920637b3c005365cba0b407015ec482a678f667ad563b531ebca9ed5e5ad38b16f81138b1d04d7ee5e3ec6e39505678afaff06bd507cbf940cf94f5a9617eb863985780e471bc033d5e4e6eb923fe66f447fc3c42068d7bd6fa780283f51b10e08479dfb1ef1beb843fb5708555062520541e70169fffdaa48098378064fd6c2baff38ef0b17334c5c15bc2bde915b40cbf9d7b4b5687cd916450f5eaa2ca6bd7aeb266cc4af347af1a874d2c11703b4659fa002a2ec65365ae656ea94bf4596a32bac4bdd2117ea5eb654aace39a31e1739ee91dd82b7e080f579d8e4c602613616daab9e9165bf244be8875f5dff7fa670e74e790b0fd9e0a82d3c531deca8db02a98b979d229ad71448333d7c9dbb5dac2e1915dd202fd5c221e80c3d6b322a9fce7bfbcadcb4317541817c1b72e5f16c41e852ad33743d6cea1bda30236b7a30a806aad3b439d6ec585a65daf07868bfecd7331aa35e5dde5f8144ebfe99182a915e7adc53d1ba8826978fed7063a6765789bfeb50a5a8ebaa190fb2fd4bb50924f5272b29630df841bfa402897175d9047a57f68412c073b68f8cdb2c003be4fc31fa2de124579990fe9d7c5f8c887dbffee230efa8db4cc25c5f004fe0e8ffb36f4bfb555cc1f052dbde578f8403c1cb8363815440302feb7fff09a029f1566000037edd299521eb3a72dc705da6e180dfd0fac0f1cdf3cc0a17c60168de2f09e6bce476b5b8e5bcf8775d741df5f73fb0eb322ec67fa69a565a2eb740b3a84b873372377a3176c5b17,0x163555e20c04632956c4a075780e9784bfa8ed6c04a3c5ef6342436514a4f7f19d8a86d54378824c9b25fa73e9079977e0053a680171f1b59e98d02718a1f8b17c4f3dedb5bfa00c7d88bb342e0f101530e04a6e6ff21b390dc373efcbecaa0a5b3e73e0708f34fc88bff61a00e9382d575da5c9477fd0bd4cb0fffe1380757a562241e70f219e8548dcb24fc8cfb6e70524739f901b2355b5759c9023260cbecf4bca76d1caa864eb7fbf38f73d20b6a7af6564061752103f73bd67006c3dbd1d9c99650674f06a63de9e3309979bbb4af5eddffe55c83dbfe75513c0d37e275d12e4abb838d0cc27ae6ee3fc03fbcab3e41ffb7e47fc779287bebbf65e7a0fa1c30a67132ccb400b482b2805b0c1e87d515643323e7d0085706277fae31af7066a08bbbc2fdc2c167ac692ab41454137fab570b7965da297f4d06c10f2dfeacaecdb23406566d48197dd0619bdf575214b0586eb8a4fcba3fef6613677b2422f42456bdd0aafefeb7f52eb5ec266064c42cdef9d0f54ca0ffae92559733a44a4d281f0ed6ae16b9b43069ee5c67b26f41a266bb9d2e7b835a18235420af86a1fee00ac5433fa8d57ff40009ac5244f586fcb6109d2dc317d66da6aa05836a816e34136205bc243bd6bedc20fb788f89055bfcfa4652bc3d0f8e5b46589f45b7f67d9f7a1faa786a9b5014676613b66eee98247e2baf6b58a5066327edfec26cedde9e696ea3444cfc2b88ff439a4eb1296b9eeb97df6a9f07651d26569900cdefebdd713815330e019b3712032fa9fbd02b344d4c246a13a297458d3a3d16b6cc8523484e28667a9c3477b31e4b7cffd41dbe1db8652ef587fef1bc424600bf14f6a6223a48eeec860068ad365977d9daa3abe17a305a18cb3245d94559b80796cfe659caecb96001d568cade8de8084084294f1d90855fbf3e1925e8e3a8d5717d05f90b0205ead9000d3eb441c60c2600ac50d317434b5919fa1e3faf72a60d6acef16474895b10f29c101e7f0b4ed37af3a7107b243f6c3fd00017e451000069890f61787b0fb26f322990c2c81cb2fcd3b64157f5e2ac23021223180b1f309e6437fffe643eb82def3ef0d5ae542d2d9b233d6e11d18200fbeb0f90d6fd96f4965fbebe0b97f73a658b9b8d1bc5bb44691e2102aa4179506c143fffb350664cd6596db995733aa764ec582c6e8c3bf7b1b63aebb48d17186ff09ff8bbdcb212a6c24869f7c2ec99b91b923176c5b17,0x2c492e36134c4feb6e645433d839e824595261b701812600fe22880941513f88b597d0d69711b5d11c4911604ac7b0ee296c8b68dd526f8f52608821c535e563a76dd2552941065f54e7bda204da4806ff0dd491976d47396ec3f7a5cc2b77a5a0f9825bc12d96f027ee42ee4fd96f22120bb2f949123a4bba93f568404ae94afae7d1a483f0c527726e84e84902d64994f26a4ed3fa3535c44c33589bc9fcb795a466851be8df46520d90134fce453330ef514b800b35e49b54d851a6fc9b35f14f4d082d36807fcd11212bfe9aa9fcf0cf2c6a604a0572bc7b816e8cb9a82f0eb5b213a9bf412e22bda4cc815c387f24dd657b32bd966af7be834472588a0ea85adc10cb5afbdca56d78766abd92923c3bbb17d5c1104fed4cda6a73597f6fb64db37fe8a7d1f1817f5d17fa2553fa091fd23fb6d0f4411359083f4024c9a167bbfaae3109c027efaceb58d4ae81215b82ebe75d2abfc114167a1dc8fa6b068989ad9b121a79e434fa490682b09887a35a0b0157f04f5deee492e8e006e130da2e59abf58ae6e379718e8b3752fa98741517a618d24d2354c28fd3196269fddd4987589f51a57248134980b282433d1caa909504e00634c2ff4dd0b3924566e991acc13fed6c2484b7bc44957e16a48b4efee9180d962f178e5e3424dd7a9f31048425edc11bfb545b5c39912f46781609a04aa052e12b6dbe37649ab542c4f7742b7f4fb24dfa095b9413d30405eeded8e411ca92a6df3eb5c56b3df9e5a3537c49e6faf995b125b1ead88252daaf29f14003cab3cfc9a9e66987424fa5b3512f577beaf9bf05988d57d814808baf4f50ed1ddd61579fa9e5da7a815eaa15d98dd0831142900f4823b970d75da35fe98504b4f87034b5cb2a083ab89b2ed9a0820f05461a595c6843b71e8a4e094c178fbd94ba35593194c92b6325ec7c950629bbbd2b3db00e4c5c6193ae0021db123283d64fadd926ae32ffae1d8e9522305e0e722104d29c005b22704125f84be402c75a2189d786cc04a079417cf8eb579331ebac1a75974113d04f582414cb03d6852f4f0578768254dc9a03f84352ee547ef4694bb209ec9890d564b8abe1c6e57f7709020421f47dc5cb901fdc118ef5eea8975c8012f4fee0e5c06c9a14a4d58d286bcca3fc42c569edbb37c4893751306fcd1341f58263bfc1c2dea4fb444904be44b07d7a2caca8a27f2ebf1d6566a9e9c4dd317743f9e429ab443cfb2a4e521c6ba2b52f1b63b87937d7f95fd34c07322a8e89b7ab04baf8e2622c814f749b4454aaa9ebfe4abde72f6a1d4fd208b6ec0a937bcc97c7c1fa9f5ed56b41f56d5b4c13f0423c706d184dd47a2c9822594d5bfc7a0c9aa305ab6381bd8e26c96a25719f53e93a891c57c057b5c69ae4f5a82ac589a1454a60f6244d4868c9cce571e92276fd5b261ceeb149cbe7fcc916948ef487d2a3f3c6ebfcbecb7e2efd0a7fddabfc5ebc99e364af9bff0ad4bf4400cd703ab709829ae4b860dd52a8a0f88a6bc4e0304cf395737ebf7412dfb29c5e6c942a4354644afaada8dc8ed543ce87758bb0c576d61cc694ce098025a21db065492c524a9f497641d79e6c98294268774fdefed928d2d2709718a34d139daf77d457910a9179215b4c8e126df595b7195aafcaebe9465d0fee64b9fa68f7e4dd02d16b4aca490534d2b7f317e61f43807a993ecd9b3a38345d64d76226fac937e7c355a96f0b5d6d46f7e04f7ed04ee8d852ed9bac0500a8c94ddf8e7aedb9f69f21920c73eb0ff9b87072f505714a3cc220136ae4dda0fd81371bb72acd0307365e1e00df31b29682c21343df51cf7d9e226bbe58e1d7db09437bdae077174067e5c3f0fe4dde9a584d72dc0afff242bae4da58ff8707301be14c2fcec1ecb4935996325ef6dd3a74ebfef6c39344cf1a4e1ee2e5a9a1cbe60c9fa7c99d5c36aee3e1ebb9d3309c5e65fd4a9fcc8a59b6d914fcc825c8dde939647a67e3d7624d8e0e826cbd8158a329a7989f7d3f6adfe3546f82a524299bfa5754ce069dd501237f4eff47ae095937892c2984f2a611e4e74be32578f22fb8482ff8f51bed7586fc7a39ce62832d6ba04ed402123df9ff35fa66f8d6baaa6a8a990a73340e324b611cb0c3733452558ea61bae9a9dc2632cfdf4694c7c37b76e278d3d6fd55ae274db13fad35ca6367d6a68a813e9769105f92012c92e1330b3b5df0cc95dbf97d066eb41793324cedf99d7277c5226849b68c58936cbdff1ef566a52964ddf25764a5ad3401e4f74f4f41455b63a1e3a9a323814059c72243aabad2e9e8c5d492f50b58fd7acda3534f9cf434d0f5d4be4ab860bab25a73e5ad0356b35e902a5497a4aac38b63a6005762ea6897549a6526b8ed3690a014ef975d010a7e126367b2ef5992f8224b03e7d40f81d246597cca6dc0552f7db5356d019a64257b1b83dcd0d7e6d578911a4d3ef4f7dc22613e627b20e97c429d32133ea57309fa88d3fba3262fa1d4c2fe8c9f86da6b010ad6327ba5d694f8ed7f616f9a544cf26c8e21b601f8e256417a3e904bc98d2e7f37be97abb806b5a15b1f60734cbab42dbe92fe8cb0295f9f6c0f0a4c038a7e5fcbfd688eae7853fce0633f5bfefd8f91b525b814dc8ebd2ad8fd67ca1a94ba291f9cc763c51d63c772c51e895fdd8e265d00225ae81cd58c92d5c138736ee71c2dd4387caf50e7305a1937d73beedf6bfae242fd32935b5fe5eee6fd423e3a738171bfd400d15ba0a8f9810ddcdf93cf1bd3ed26e1bfdea1dfe987806cc6eb275244cc993cbc92bef7bcfcb783fc4c7d9c31d31b650b1ff9a35caa946295494c70f153658bab102507f15d4108d6c9e297598fee1e3fa53d95d513edc326811ae635b325aa3c9d1cdd9f31533e0591e3c7bbda73e6fd058c9f5249eae1f71e978af5769d7dff981b703073f986fe1f65fad91c70a7bc2c1a86039f7483970508df65c1688dcb9b495be70a6a90142b7a1c4c84687692f7f97487bb494cb9e846a533b797d96bbf8945b86128bbb2122b814aad14cf80ee5b631b0a025e0082d9d2ba702857d975f63b55554959332030ebd66de920e9c04dc693e027baebd0a42885537e1677de30ebdfaf0a9059c0575230653cae3435987bd75185895fa8c6caf21d0b478f6eba91baff7bf55d73f5f0e8aa29175070668e765d0f5f65df16b56a711081461c18672106133aa895c4ea174173c2682e3f4e0f40799a43c5cb950fd72ce535631c1c7ed0be38fae206209ef5e90312f76b4017bbd92f3cd483cf19d33fe745f0945a65e7cbae2c4c8f5ca635e78b3ddf94990b5f5ee4f89efea9a47c66d262e966f0823e11580dffa3d5be3907ac9ec4f577f03e3bc7836967af45459f28e305939a523d66b9b4b07d5fc3a0e3ad8e196c745afaddd5b66d17a684300e2f7f304be02fd13ad0557ab90ae36a669302f02ae66f13aad521d57f54879f5adb9a5503e6a07d0b43c74aaaf71bd72e83eb19a6313dc923c992cae733e3a3c87bd802e92d542ea416af4c48bbd0d4dd80e459b0f3432f0b87f2fb87484d0e0f54e0f58edc47f80aadd7f345d2c67cfad6dedd5b43dd6d696ff8534f24da86e9ddddc30b6794ad37c70a7f880ab9dd3cdaa61d4537b6519b980f639d132f78d3d4ab1c1779873f0af83df767b4df7b777388f9518e721694fc41d784b16ae3821616cf2b0fddcb8b659fccf731402c584082dae5ab072c023bded87de6a137f9a84677cbbb9c1dce9db625d748eeb173b5d6e828dcab6159c0d03b786f63c6310dbbb08f0cefce2ece74d317a40c22ef0fcdf76aab58c518d01da5d74d406186fb8ffff8e7fec3eb9d9bf791f7bf7f177eb72eb2cce69db3623edb7745fbbb8ff2f4edddf9772724919f1dcb9f3f18b9f,0x5d630a375ac634e1e87d9d808b80ffa0811680165bbbb8d550c05cd19358d6e1e72e186c8bf2965810e8d3321e3e21bb073b17b01dd44b745e9a697fb6db33956e237dd811fb2ce71ceb1f50f9f63185122362f6373e7b7372f8bcf1b78c30f1f3b13b0e3d9398cc4d9264ce6e9cbde4a64d397ce8ba6,0xa8e3af2b63c717a641aba68d43f03b9db36ab2eb12c076c35c7b70e96aaa0eab2add86dac7ef6a1491ed0b62dad46ef6b4761fd2a45d577aacef5743f53e3e582305a5f65e954c15a500d0d32ff493755915fd4c7a24ce9541dcb6d4b7b7517e5b4ad01b46a83c7a8e8d6d3d31d9a80cb56f6731fbe7be1388737dc02e992c92f297bf6b0e7335f4cd4c523e27d46353a69da93f18b5a3ddb4ad592c5be7807f4b13b52bb4a288add51dcaa3f9eba56a8fdd75d1ad617a874dfb2debab63da31e3c3d3514fb9177fb482585bc82d4d333640bfb8f23905e1f7a8a42466a3ddaf854415062e60e1fabf4b48a1eca6d87d9afbdae751fbfdbee3d42f9f5e6aafa97f50c5956e2f878f3056d654ce0bbb4ef9d52c85d84cfb5ac582ef4ddbe6de3023049c3771173e60c751aa8eae7c0ec3e76941cbdf7efdea3a39eb6cab875a04a97f4a9eabf71d4c543da152b28b2c2a815d387e41d5a83dba62e30d55822c9f5b5b13f05bdd8744e5be959ae91615a558ffb9f71c619fedb52d3fce47ddfec5b9c9c739b39e388ece7ae8b3b680bdd9d287dc7265238b3538d83291534a1b7473ad3d7bed5164517770fcb9eea8eacca7766cf6b7f9c3711d2ee30eeb4faceb1b856f175968c5fa35f231ecc48d49170c8c8c73073b18eb30ec92c4cc9ccfec,0x250e096f14be7e8dbf78d61ad1912c82071d5c0e426dd62e9ba2c93aa5affd224ad02c6ecf757bb4a9fcbede2e9b26ed0a49e69f5634b4492a7324c6a97c47f05fd70a0e712c8a3e0cd419944e209bb82fc6c17e0e02d2e6b19bdd5b0b59a196d1e492bbd04e4b4bfbd9be0dc0c66eb56e0fc65c1fcc09cf2059d6e062450c2b42444a19c949e48fce3b57ca25659258f4017a899bcf3e9337e075bdf40b8ca387b7bd6084bbd650724d015d9f35eb19c42d89568f321526d7b807e358bbf7a1fc1d4bec7b10c7bf09831494cb1ea3a3042d9ca061e3c67ebf1dc44d4c0135e2704a308982f836b9357377412eba26bad89af8a9af9f04bf52565cf529284bcf3509a013c85e574d826309314e52685c4d01df9351da9874c13909447ee5926895d0e2734aef9b089cc9cf77fafc1339e6f8b95a93ad577cc964da4b7164826bd3c634a418d2590898c94f6a0aa691825db4f714930e07d06fabd221cf6fa9342f9c7a94a900122503397eff48d0255418cd542b0408cf57a0ab136effe5cfdc7fc79bdb41bf4effee4d2a2e0c1676e7d32b6e49852f8bf9bdb893f2cbe97ebdf53919a4f501e90649a030ac7dff76054333b3aee3c9efb71f1e5f5e2a2ec9a6ecc7df82c7426f6261368e09ff4afb6a9098d46e9fb8d5f249be93410fcd3829472c0aa3e89b971db77c9b0b5a54c32d36caf474ce90f91cdfedea83e9c526becf6923701c6afce94ed03929949f430213656289226e93cc4d6f3033053479a41c3d739960970b53550a4dc5f7c12d8c90bf7124427ba4adf92deccf6729b7f979e2563f59ca65ccf52866924dc0f79b26389ce52b55ff8f3f163a1ec1f1486a14e3ef7a5a283592129b10fa242ed2f684b1e4b4edae42cd13afc962a7065f343d8af9512e26a4c13fb1038a6dda678e14134f4e41483ce6b0ec6414fd7bd2b36eddcfc829ec8b426db20a554b8120a42bcdb2707a80b5c8297aa3c483e08321265ee48b1b23b712d2b7b15bb1596292156ecc53748715ff4f673022819c1261e5bfa909fc37923844192b0b112fd5212440286de9c64c36315eb561ebea42a1384bdc8e31f905d2e7131907621ef04b75ae70a36369ea6df605cb2a7a9b7c6fa81321905f28c92c4ac49ef1295705e53f2c69f8a02bf25f068c535d5aa65762ae0bc6f92371da4d84c0efdadba252de79e8c53a131aa55575c79c5c9b7dab71aa51a6b7651727b899692969a61d5ac5ea15fc208c34fcb2d4e265c65dae954b964953c84fa584957be2a5e2c27a3d52a4bd38493f934e40cefbcdf2b69f97b72621a6b4c298536a05357dd6cae7350338fec5bee05aa14352cd8a6d282ecd8a7327fd3407f4dbea26a7b25a3ca61fc7bf392d86d3d93d05d8b3d130a229b7b9d8b5c52848120b62665d14b7897a13e08317491789517e9b96a4c22fd399b14a3b67a89842fa6868bf4fecbe90a5a999a8622dc1308e78061327b909c52be269bb0184d9ee74e9fa8b4ea9e01541a15a3d8e9a8f290b1367099437d61c6a136cb08538c78635970d4d5bd3252f967147ff4a7eea7af35e5410937c843a811269b4d9e9430f6541e8659040a935e74466f90697b292e66937e41a7b70535217e07726ae1720d36057735aefb1ed6bee733d31729f254424dfa593f6884bc232397205654d3494c4d70944714c3fca7a4a816352d5c192fdfb9229bc4de2eaaaedb4a6e6757938df5a6afbd3fa744aad9260f7774c3616e65b3eec7d2dd627d939913998fdd4075784481213559aaad566db5a585b8facb756d3c90f2fac6d1a1eae852125a76cb3f6fd856f6384f1cd95a92127b39b886df77a0e2f8ac420c75dbfeced494662d40c695518f8c7ef17fd3733b629b7255c6ca25c1ece944ba1a4f79eeb3b2600c9ba75dc7d87f0ee8fe152ebfb7fff29c90cb57f9418fd4c2737622bbc9628b25fffee575f2c544921fc61d5e536310f4d516d1d20e9b86d72f3453b0b70c4ef31234fef2a2469fdeec4a8a9374d7f54d474674d92b4d1b814fbb564753fa8bdeee97b9a5f4ea7b137a3d2a51abb87b22580d4db0f7e2d302c9210476e279edaa047dffc500203e0cfd5b02df504a9f4ebe09530d324c12a6a8792012a633a5906d34d7814b6ebc16a94a03e9bb6bb5842774acea9f002eeffa7e28f3185e8760575a1ed8deb2d62ef9e4a146dd21edd2dd936dc4b0ea9b405e4241676b9aa99d2e4036799a9dc36cf9b65cbad3e9289efde5aa87ad968b6c1ba4c3ab5c9b1adba7ac7f175de4f4a3fa5a8145b5a4b4a56ece8ea6f114c9d25da0ea4ba1d4975fd866d8aed9b6e896c37baacbac628eb1e2aedd2efbb4a308fb524a927132400841b1d75db6e9f10c6dc9ee92c93846bb9239c698c555cdddab22e3b5e8bac4d7615de2d6f8b3975b3c710f798943dd2f5c53ecba78e22b4535879e9adb65744b84b8f27ddc24218b2b43469cb55c97d196cbea92eeeecb0d5feffb8dc405f00c4e724d459d0694a2fbf93ebd6fbddfc21e0848b69643cf7f5f2466b73af2f252ed591a4c9b925ddfc04b6c15aff3716e1be83565a7f25f29b0b354304984f1315d17d5e14c8d519bf3e7dfff3e7ffecc75198de69bfdb67ffffedfde9cde9c46c2521494692577c832dedb635dff92decc11eca6dce3bcd95f8ae22b40ef6e6f9e79a2b14318089a84abff16ad91956a7a2c9b8f4698b5148fdd8a8855e1fba2eb22ce8c220cf9c0d9d9fbd5580d8b080c381d3d7b2c3a1b7fb774a2a08c545c4a1bb8d150dcb55ebf464c9a4f88e5e0b328c0e5e8694b6eddebcbfeedea372ffa67d66ede044a43211a495f0534928326233e2f0fff1280b87c256e0141dafff292e8c3e68ba2c245099f8b50e6fbc944f705c4aa6634c569988b5ede2e84cf37fab2b2306f1bca400e84fa0c60717585310a7adaeed3cb8fc5fcbbc7e2d797798bae5de606a53ece20ae74d7f0755c33448bf5c19fb092feb414488e985dbab2a5f05df6e60ad27af34715adc22e31054d6bb1d1b94ce47edb9075a1ac90bee76cb3b11f8ea88fb6c9a76db4e7cd7dd25d92eec8ef316ee1bda1355577675d5b675ddbb2cf8774d1ae2b42fe8a640b5ceb776d1b5e82d6045a36a1ceb0e2e15244531682feb1c39f352b26a65d582a65ab535eab55f1782953ee6e79ed911bbd9d4a5b6dc1e6edb704824a0012097454b381c3ba921ba915dfb30857581ed60c4f3202f7325f6c9b7117db72629edd7133fbaad9902f2e4edd1b00c57996315d5cd3532c57fadcc57f1cde2af9f4d057ea9b021f320e2c4b81a75fdf3349d70beb281d87aa15ecfee334ac8693e268975c4d1aeab3ce9376b49a6c4a55cc253d6dc8137650f606da390715149d549add67dd1f4a4ca6bfeeca6bebf26fb4edf6a4c22d9fbd9e8475faf67a8ddf7d7c8b5b805fffd411ed87f1dd311c5f74ffee0e67d8a19b505fc9501f3e33ba80971f7809704b9aa227bd1bcffd4efc7bd0d4a9f1e0a7df8f7dcee34f9ed7882a504e01576611f213c3a9dd09e1e1309e9cd33cd60989ea42204c5e4d9a63e98271dffa492013872f6c913aed3800d5fdb014213d7c053d2bed150dc785f831d66f1811b467cf84f7fffe67acb5090e751696fc79d678156b0a519ea3b191ba7731ac6e3874cf1c821daa556c6b19a8a0d6652809a35165418573435348d4ab2522e50a086ef4a9cc199618d70e3111c83632516c518a0ca3ce5146b7318cd8cb2d14774cea6cdd2b53f5b586288663312b79e1fc14f6cf5a9a874b1f33cf59bc6046d1c9938c3baebcf3db9621b08e99326ff2797899f92f3ff770eb2b2b3d7dd119febf179d3bb9b9b9b965a4e2cdff5b02aecd66157b81558150fe223e22888982274452568bad4b69a69779a3113c62f4d23a2ed,1,1,1,1,0x5ac19ad556edaa758c75e7634a1d3998dd2c652f0a975da70dfab9c7bd5c63eaaf73eab1eab39eab8f55ccf7ab8d2b6b5bd1b5a6adac631611b3a363aebab08ddc45dda69a568bd34e30f4ff,0x95f46aa3feacdfd595ed0b5b7de15ac097ae2427f4b585ad352d5652b0a360b35a22035875c740221a355f1686e8b6343c1d0512aaa0aa1a9853e7dbf6ee0ab09fac7432eb5dc50375af05419af79299334f798af2ac2cc4c1a56a09ac42819b5f5ef6db94571d59acf07ba95b58dcd8345df9b0fd87bfad631adc3ff6bf5f8e70949c366e4132d2d5f202c2d5b952add23486bc6f5d5c336d2d6bf8bd34d3e6b2c8637322f0262ac12ecdb63fb2b2e34fdfb012e6bba96d2ff6db6875f3709c69dbb541ea28c5eebdd9264c9c3e1b5978af8bc96ef19b3e7ace2473d8c59c3a64d898e74d3a72c8e598bce,1]
]
def traceAt (i : Nat) : List Nat := readTrace traceSymbols traceDistances ((lookupBlock traces i).getD 1)
def floorAt : Nat → Bool := floorTest target domain childrenAt traceAt
def symbols : Blocks Nat := [
[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000,0x5555555555555555,0xff00ff0000000000,0xff00ffffffffff,0x3333333333333333,0xff00ff00ff00ff,0xf0f0f0f0f0f0f0f,0xffff0000ffff,0xffffffff,0x8888888888888888,0xa0a0a0a0a0a0a0a0],
[0xffffff00ffffff,0xaaaa0000aaaa0000,0xff000000ff000000,0xaa00aa00aa00aa00,0xffffff00000000,0x8888000088880000,0xffff000000000000,0x1111333311113333,0xfcf0fcf0fcf0fcf0,0xeeeecccceeeecccc,0xcc00cc00cc00cc00,0x11113333ffffffff,0xeeeecccc00000000,0xffff00ff00ff00ff,0xeeeecccc00ee00cc,0xffff000000ff0000],
[0xffffffff00ff00ff,0xffffffffaa000000,0xaa000000aa000000,0xcccc0000cccc0000,0xff00ff00000000,0x303030303030303,0xfff0fff0fff0fff0,0xfcfcfcfcfcfcfcfc,0xf000f000f000f,0xfff00000fff00000,0xfffff000fffff,0xcccccc00cccccc,0x30f030f030f030f,0xa8a00000a8a00000,0x30f030fffffffff,0xfcf00000fcf00000],
[0xfcf0fcf000000000,0x30fffff030fffff,0xabaf030fabaf030f,0xffff0000cc000000,0xffffffffcc00cc00,0xffccffccffccffcc,0xffffffffff000000,0x33003300330033,0xffccffcc00000000,0x330033ffffffff,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xaaa00000aaa00000,0xf0fff0fff0fff0,0xffffffffffffff,0xcccfcccfcccfcccf],
[0xff00000000000000,0xff0f000f000f000f,0xfff0fff000f0fff0,0xffffffff00ffffff,0xaaaa0000a0a00000,0xffffff0fffffff,0xff000000f0000000,0xff00ff00f000f000,0xff00ff0fff0fff,0xf0f0f000f0f0f0,0xffff0000f0f00000,0xffaa0000ffaa0000,0x55ffff0055ffff,0xfcf0f0f0fcf0f0f0,0xffffffffcc000000,0xcc000000cc000000],
[0xffccccccffcccccc,0x33333300333333,0xffffffff000000,0xcccccccccc000000,0xff00ffff000000,0xfff0fff000f0f0f0,0xf0fffffff0ffffff,0xaaffffffaaaa0000,0xccffffffcccccccc,0xf0fffffff0f0f0f0,0xf0fff0fff0fff0ff,0xffff0000ff000000,0xff00ffff00ff00,0xaaaa0000aa000000,0xf0faf0f0f0faf0f0,0xffffffff00aa0000],
[0xaa000000aa0000,0xa0aa0000a0aa0000,0xaaaa000000aa0000,0xaa00aa00aa00aa,0xcccccccc00000000,0xaaa0aaa0aaa0aaa0,0xfc00fcfcfcfcfc,0xf000f0fff0fff0,0xfff0000000000000,0xfffffffffffff,0xf0f00000f0f00000,0xaa00aaaaaaaaaa,0xcccccccc00cc00cc,0xa8a0a8a0a8a0a8a0,0x13133333575fffff,0xececcccca8a00000],
[0x30fffffffffffff,0xfcf0000000000000,0xf000f0fcf0fcf0,0xfff0fff0f0f0f0f0,0xf000f0f0f0f0f,0xcc00cccccccccc,0xf000f0f0f0f0f0,0x220022aaaaaaaa,0x300030f0f0f0f0,0xcccfcccf000f000f,0xccffccff00ff00ff,0xa000a0aaa0aaa0,0xffa0ff00aaa00000,0x5f00ff555fffff,0xf00000fff00000,0xff0fffff000fffff],
[0xccccccccc0c0c0c0,0xaaaaaa00aaaaaa,0xffffff55ffffff,0xffaa0000aaaa0000,0xff000000aa000000,0x55ffff5555ffff,0x55ffff00000000,0xffffffff5555ffff,0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0x33003333333333,0xff0fff0f0f0f0f0f,0xff0000ff000000,0xf0ff0000f0ff0000,0xf0fff0f0f0fff0f0,0xffffffff00ff0000],
[0xff000000ff0000]
]
def headers : Blocks Nat := [
[0x5040307020106728,0x5040302000908718,0x5040307020009728,0x504030201000908818,0x50407020100090a818,0x504030702010009828,0x5040301000b08718,0x504030701000b728,0x504030201000b08818,0x504070201000b0a818,0x503070201000b0c818,0x50403070201000b828,0x504020100080a718,0x50403020100080d818,0x5040302010008728,0x504070201000a0d818],
[0x504070201000a728,0x503070201000c728,0x403070201000d728,0x50403070201000d828,0x5040307020100738,0x50403020106629,0x50403020009629,0x50403020100090b819,0x504020100090a719,0x50403020100090a819,0x5040302010009729,0x5040301000b629,0x5040201000b0a719,0x504030201000b0a819,0x5030201000b0c719,0x504030201000b729],
[0x504070201000a718,0x504030201000a719,0x504020100080a0d818,0x5040201000a0d719,0x5040201000a629,0x5040302010008718,0x504030201000a0d819,0x504030201000a729,0x5030201000c629,0x4030201000d629,0x504030201000d729,0x50403020100639,0x50402010f0e0a718,0x5040302010f0e728,0x5030201110e10717,0x5120201110e0a717],
[0x503120201110e727,0x5040201110e0a718,0x504030201110e0a818,0x504030201110e728,0x504030201000e10818,0x504120201000e0a818,0x50403120201000e828,0x504030201000e08818,0x504070201000e0a818,0x50403070201000e828,0x5040201000e0a719,0x504030201000e0a819,0x504030201000e729,0x5040201130f08717,0x504070201130f727,0x5040201130f0a718],
[0x504030201130f728,0x504030201000f08818,0x504070201000f0a818,0x50403070201000f828,0x5040201000f0a719,0x504030201000f0a819,0x504030201000f729,0x5040201111308717,0x5040702011113727,0x504020111130a718,0x5040302011113728,0x5040201001308718,0x5040702010013728,0x504020100130a719,0x5040302010013729,0x5030201111514716],
[0x5030201111510717,0x512020111150a717,0x5031202011115727,0x516020111150a717,0x5160302011115727,0x504020111150a718,0x50403020111150a818,0x5040302011115728,0x50403181117616,0x5041819110a616,0x50403181911626,0x51603021a1117716,0x51602191a110a716,0x5160302191a11726,0x50403021a1117717,0x50402191a110a717],
[0x5040302191a11727,0x504030201111b717,0x504021c01110a717,0x50403021c01110a817,0x50403021c0111727,0x5071202011117716,0x5070219011110716,0x5120219011108716,0x5071202190111726,0x5031202011117717,0x5030219011114716,0x5030219011110717,0x503120219011110817,0x512021901110a717,0x5031202190111727,0x504030702011117817],
[0x504030219011108817,0x50407021901110a817,0x504030702190111827,0x5160302011117717,0x51d021901110a716,0x516021901110a717,0x51603021901110a817,0x5160302190111727,0x5040302011117718,0x504021e01110a716,0x51f021901110a716,0x200504021901110a817,0x504021901110a718,0x50403021901110a818,0x5040302190111728,0x21050302011110716],
[0x2105120201110a716,0x21050312020111726,0x21160201110a616,0x211603020111626,0x2105040201110a717,0x210504030201110a817,0x21050403020111727,0x502012311220a717,0x5030201231122727,0x5030201112214716,0x5030201112210717,0x512020111220a717,0x5031202011122727,0x5040201112208717,0x5040702011122727,0x516020111220a717],
[0x5160302011122727,0x5040201112224717,0x504020111220a718,0x50403020111220a818,0x5040302011122728,0x52612011125616,0x52627011110616,0x5261227011110716,0x51227011128616,0x52612270111626,0x52907011125615,0x52927011108615,0x5072701112a615,0x52907270111625,0x5042607011125716,0x5042627011108716],
[0x5040727011128716,0x5042607270111726,0x52903011125616,0x5292701110a616,0x5032701112a616,0x52903270111626,0x5162603011125716,0x516262701110a716,0x5160327011128716,0x5162603270111726,0x5042603011125717,0x504262701110a717,0x5040327011128717,0x5042603270111727,0x5071202011125716,0x5072702011110716],
[0x5122702011108716,0x5071227020111726,0x5031202011125717,0x503270211102b716,0x5032702011114716,0x5032702011110717,0x503122702011110817,0x512270201110a717,0x5031227020111727,0x504030702011125817,0x504032702011108817,0x50407270201110a817,0x504030727020111827,0x5160302011125717,0x51d270201110a716,0x516270201110a717],
[0x51603270201110a817,0x5160327020111727,0x5040302011125718,0x51f270201110a716,0x200504270201110a817,0x504270201110a718,0x50403270201110a818,0x5040327020111728,0x50403012d2c616,0x50418012d0a616,0x5040318012d626,0x5032f01112e615,0x5302f01110a615,0x503302f0111625,0x50718011131615,0x5072f01112c615],
[0x5182f011108615,0x507182f0111625,0x50318011131616,0x5032f0132515,0x5032f01112c616,0x5182f01110a616,0x503182f0111626,0x504031801112e716,0x504183001110a716,0x5040318300111726,0x50318011114615,0x50318011110616,0x5121801110a616,0x50312180111626,0x504071801112c716,0x50418011108616],
[0x50407180111626,0x51603180132615,0x516031801112c716,0x5161801110a616,0x51603180111626,0x50403180132616,0x504031801112c717,0x50418011124616,0x5041801110a617,0x504031801110a717,0x50403180111627,0x504070201112c716,0x5041802011108716,0x5040718020111726,0x516030201112c716,0x516180201110a716],
[0x5160318020111726,0x504030201112c717,0x504180201110a717,0x5040318020111727,0x5330201110a616,0x53303020111626,0x3405040201110a717,0x34050403020111727,0x50302011a1114716,0x50302011a1110717,0x51202011a110a717,0x5031202011a11727,0x50402011a1108717,0x5040702011a11727,0x51602011a1124716,0x51602011a110a717],
[0x5160302011a11727,0x50402011a1124717,0x50402011a110a718,0x5040302011a110a818,0x5040302011a11728,0x36053502011110716,0x36051202011137716,0x36053512020111726,0x53802011110616,0x51202011139616,0x53812020111626,0x5350201111014716,0x53502011110617,0x5351202011114716,0x5351202011110717,0x51202011137617],
[0x53512020111627,0x504380201110a717,0x5040302011139717,0x5043803020111727,0x516350201110a717,0x5160302011137717,0x5163503020111727,0x504350201110a718,0x5040302011137718,0x5043503020111728,0x5260201231108716,0x5070201231128716,0x5260702012311726,0x526020123110a717,0x5030201231128717,0x5260302012311727],
[0x3a05020123110a717,0x3a050302012311727,0x5030201231108717,0x507020123110a717,0x5030702012311727,0x3b05020123110a717,0x3b050302012311727,0x5020123110a24717,0x2005020123110a717,0x5020123110a618,0x5030201231124717,0x503020123110a718,0x50302012311628,0x50402013c08616,0x5040702013c626,0x51602013c0a616],
[0x5160302013c626,0x50402013c0a617,0x5040302013c627,0x5040201113c0a717,0x504030201113c727,0x5120201113d615,0x512023f113e605,0x5120201113e28706,0x526120201113e716,0x5264002011110716,0x51240023f11615,0x54112020111615,0x5124002011128716,0x5261240020111726,0x52602011114616,0x5260201111014716],
[0x54202011110615,0x43052602011110716,0x52602011110617,0x5261202011114716,0x5261202011110717,0x512023f11516,0x51202011128617,0x52612020111627,0x52902011108616,0x5070201112a616,0x52907020111626,0x5162602011108716,0x5160702011128716,0x5162607020111726,0x5042602011108717,0x5040702011128717],
[0x5042607020111727,0x5290201110a617,0x5030201112a617,0x52903020111627,0x516260201110a717,0x51603023f11616,0x5160302011128717,0x5162603020111727,0x504260201110a718,0x50403023f11617,0x5040302011128718,0x5042603020111728,0x5030201114410716,0x512020111440a716,0x5031202011144726,0x504020111440a717],
[0x50403020111440a817,0x5040302011144727,0x50302011145616,0x5460201110a616,0x50346020111626,0x3a050702011110716,0x3a051202011108716,0x3a050712020111726,0x54702011110616,0x51202011148616,0x54712020111626,0x3a050301111049716,0x3a050302011114716,0x3a050302011110717,0x3a05031202011110817,0x3a05120201110a717],
[0x3a050312020111727,0x54a0302011108716,0x54a070201110a716,0x54a0307020111726,0x3a05040302011108817,0x3a0504070201110a817,0x3a05040307020111827,0x5040302011148717,0x504470201110a717,0x5040347020111727,0x3a05160201110a717,0x3a0516030201110a817,0x3a051603020111727,0x54a0201110a617,0x54a030201110a717,0x54a03020111627],
[0x3a05040201110a718,0x3a0504030201110a818,0x3a050403020111728,0x54b0702011110716,0x54b1202011108716,0x507120201114c716,0x54b0712020111726,0x54b0302011110717,0x54b031202011110817,0x54b120201110a717,0x503120201114c717,0x54b0312020111727,0x5034d011114615,0x5034d011110616,0x5124d01110a616,0x503124d0111626],
[0x4e050302011110716,0x4e05120201110a716,0x4e050312020111726,0x50302014f1114716,0x50302014f1110717,0x51202014f1124716,0x51202014f110a717,0x5031202014f11727,0x5500302011114716,0x5500302011110717,0x550120201110a717,0x5031202011151717,0x5500312020111727,0x50302011152615,0x3605030201113e716,0x3605400201110a716],
[0x36050340020111726,0x503120201113e717,0x5034002011110717,0x512400201110a717,0x5031240020111727,0x50302531110616,0x5120253110a616,0x50312025311626,0x360702011110616,0x360712020111626,0x36050702011110716,0x51202011154615,0x36051202011108716,0x36050712020111726,0x36050302011110717,0x3605031202011110817],
[0x3605120201110a717,0x360503120201110a817,0x36050312020111727,0x55502011110615,0x5070201111049716,0x50702011110617,0x5071202011110717,0x51202011108617,0x50712020111627,0x5030702011110717,0x5031202011108717,0x507120201110a717,0x5030712020111727,0x503020111142b716,0x503020111102b717,0x5030201111449716],
[0x5030201111049717,0x5035602011114716,0x5035602011110717,0x5030201571114716,0x5030258011114716,0x5035902011114716,0x50302011114617,0x430302011114616,0x43050302011114716,0x5030201111014717,0x43050302011110717,0x50302011110618,0x503120201111049817,0x5031202011114717,0x503120201111014817,0x5031202011110718],
[0x5125a0201110a717,0x51202011124617,0x2005120201110a717,0x5120201110a618,0x503120201110a718,0x50312020111628,0x55b02011108616,0x55b07020111626,0x5040201115c616,0x3b050402011108717,0x3b050407020111727,0x5160302011108717,0x516070201110a717,0x5160307020111727,0x5040302011108718,0x504070201110a718],
[0x50403070201110a818,0x5040307020111728,0x5040201115d0a717,0x504030201115d727,0x3b05160201110a717,0x3b051603020111727,0x55b0201110a617,0x55b03020111627,0x3b05040201110a718,0x3b050403020111728,0x5165e0201110a716,0x5f160201110a616,0x5160201110a60717,0x5165a0201110a717,0x51d0201110a617,0x5160201110a24717],
[0x2005160201110a717,0x5160201110a618,0x51d030201110a717,0x5160302011124717,0x516030201110a718,0x51603020111628,0x5045e0201110a717,0x5f05040201110a717,0x5040201110a60718,0x504020111610a717,0x5045a0201110a718,0x5040201110a24718,0x504020111620a717,0x51f0201110a617,0x2005040201110a718,0x5040201110a619],
[0x504035a0201110a818,0x5040302011124718,0x51f030201110a717,0x200504030201110a818,0x504030201110a719,0x50403020111629,0x50402010011220a818,0x504030201001122828,0x3605030201001110817,0x360512020100110a817,0x3605031202010011827,0x5070201001110717,0x5120201001108717,0x5071202010011727,0x503020100111014817,0x5030201001110718],
[0x503120201001114817,0x503120201001110818,0x512020100110a718,0x5031202010011728,0x504030201001108818,0x50407020100110a818,0x504030702010011828,0x5040201110a63718,0x504020100110a719,0x50403020100110a819,0x5040302010011729,0x5042603640025717,0x504262764000a717,0x5040327640028717,0x5042603276400727,0x504030702640025817],
[0x504032702640008817,0x50407270264000a817,0x504030727026400827,0x5040302640025718,0x504270264000a718,0x50403270264000a818,0x5040327026400728,0x50407016525616,0x50401650866615,0x50427016508616,0x5040727016508716,0x50407270165626,0x50403016525617,0x5042701650a617,0x50403270165627,0x5042612010025717],
[0x5042627010010717,0x504261227010010817,0x5041227010028717,0x5042612270100727,0x52907013c25615,0x52927013c08615,0x50727013c2a615,0x5290727013c625,0x52907010025616,0x52901000866615,0x52927010008616,0x5290727010008716,0x5072701002a616,0x529072701002a716,0x52907270100626,0x5042907010025716],
[0x5042927010008716,0x504072701002a716,0x5042907270100726,0x5042607010025717,0x5042601000866716,0x5042701000867716,0x5042627010008717,0x504260727010008817,0x5040727010028717,0x5042607270100727,0x56803013c25615,0x56827013c0a615,0x50327013c69615,0x5680327013c625,0x52903013c25616,0x52927013c0a616],
[0x50327013c2a616,0x5290327013c626,0x5296803010025716,0x529682701000a716,0x5290327010069716,0x568032701002a716,0x5296803270100726,0x52903010025617,0x5292701000a617,0x5032701002a617,0x529032701002a717,0x52903270100627,0x5162903010025716,0x516292701000a716,0x516032701002a716,0x5162903270100726],
[0x5042903010025717,0x504292701000a717,0x504032701002a717,0x5042903270100727,0x504162603010025817,0x50416262701000a817,0x504160327010028817,0x504162603270100827,0x5042603010025718,0x504262701000a718,0x5040327010028718,0x5042603270100728,0x504036a010025718,0x504276a01000a718,0x50403276a0100728,0x504071202010025817],
[0x504072702010010817,0x504122702010008817,0x504071227020100827,0x504031202010025818,0x50403270200102b817,0x504032702010014817,0x504032702010010818,0x50403122702010010918,0x50412270201000a818,0x504031227020100828,0x504030702010025818,0x50403270201086b817,0x504030201000866817,0x504032702010008818,0x50403072702010008918,0x50407270201000a818],
[0x504030727020100828,0x504160302010025818,0x51d04270201000a817,0x50416270201000a818,0x5041603270201000a918,0x504160327020100828,0x5040302010025719,0x50427026c000a717,0x5041f270201000a817,0x200504270201000a818,0x504270201000a719,0x50403270201000a819,0x5040327020100729,0x50403646d2c616,0x50418646d0a616,0x5040318646d626],
[0x50403016d2e616,0x50430016d0a616,0x5040330016d626,0x50407016d2c616,0x50418016d08616,0x5040718016d08716,0x5040718016d626,0x5041603016d2c716,0x5041618016d0a716,0x504160318016d726,0x50403016d2c617,0x50418016d0a617,0x5040318016d627,0x503182f6e514,0x503186f31514,0x5032f6f2c514],
[0x5182f6f0a514,0x503182f6f524,0x50318642d31615,0x5032f642d2c615,0x5182f642d0a615,0x503182f642d625,0x50318640031616,0x503182f640031716,0x5032f64002c616,0x5182f64000a616,0x503182f6400626,0x504031864002c717,0x5041864000a617,0x504031864000a717,0x50403186400627,0x50318012d70615],
[0x50371012d2c615,0x51871012d0a615,0x5031871012d625,0x50330012d31615,0x5032f012d2e615,0x5302f012d0a615,0x503302f012d625,0x50718012d31615,0x5072f012d2c615,0x5182f012d08615,0x507182f012d625,0x50318012d31616,0x5032f01322d615,0x5032f012d2c616,0x5182f012d0a616,0x503182f012d626],
[0x503182f010070716,0x5031871010031716,0x5032f7101002c716,0x5182f7101000a716,0x503182f710100726,0x503302f010031716,0x5032f01002e616,0x5302f01000a616,0x503302f0100626,0x50718010031616,0x507182f010031716,0x5072f01002c616,0x5182f010008616,0x507182f010008716,0x507182f0100626,0x50318010031617],
[0x503182f010031717,0x5032f01002c617,0x5182f01000a617,0x503182f0100627,0x504032f01002e716,0x504302f01000a716,0x50403302f0100726,0x5040718010031716,0x504072f01002c716,0x504182f010008716,0x50407182f0100726,0x5160318010031716,0x516032f01002c716,0x516182f01000a716,0x51603182f0100726,0x5040318010031717],
[0x504032f01002c717,0x504182f01000a717,0x50403182f0100727,0x504031801002e717,0x504183001000a717,0x5040318300100727,0x5040318010014716,0x5040318010010717,0x504121801000a717,0x5040312180100727,0x504071801002c717,0x5041801086b616,0x5041801000872716,0x50418010008617,0x5040718010008717,0x50407180100627],
[0x5040318010008717,0x504071801000a717,0x5040307180100727,0x50416031801002c817,0x504161801000a717,0x5041603180100727,0x504031801002c718,0x50418010024617,0x5041801000a618,0x504031801000a718,0x50403180100628,0x50418011a0008717,0x5040718011a00727,0x50418011a000a718,0x5040318011a00728,0x504030264002c717],
[0x504180264000a717,0x5040318026400727,0x504070201002c717,0x5041802010008717,0x504071802010008817,0x5040718020100727,0x50416030201002c817,0x50416180201000a817,0x504160318020100827,0x504030201002c718,0x504180201000a718,0x5040318020100728,0x504330201000a717,0x5043303020100727,0x3405040201000a718,0x34050403020100728],
[0x50402641a0008717,0x5040702641a00727,0x50402641a0024717,0x50402641a000a718,0x5040302641a000a818,0x5040302641a00728,0x5040302011a0014817,0x5040302011a0010818,0x5041202011a000a818,0x504031202011a00828,0x50473011a0008717,0x50407011a0074717,0x5047307011a00727,0x50402011a086b717,0x504021a000875717,0x504011a000876717],
[0x50402011a0008718,0x5040702011a0008818,0x5040702011a00728,0x5040302011a0008818,0x5040702011a000a818,0x504030702011a00828,0x5041602011a0024817,0x5041602011a000a818,0x504160302011a00828,0x50402011a0024718,0x20050402011a000a818,0x50402011a000a719,0x5040302011a000a819,0x5040302011a00729,0x3605043502010010817,0x3605041202010037817],
[0x3605043512020100827,0x5043802010010717,0x5041202010039717,0x5043812020100727,0x504350201001014817,0x5043502010010718,0x504351202010014817,0x504351202010010818,0x5041202010037718,0x5043512020100728,0x504380201000a718,0x5040302013977717,0x5040301003978717,0x5040302010039718,0x504380302010039818,0x5043803020100728],
[0x50416350201000a818,0x504160302010037818,0x504163503020100828,0x504350201000a719,0x5040302010037719,0x5043503020100729,0x504260201230008817,0x504070201230028817,0x504260702012300827,0x50426020123000a818,0x504030201230028818,0x504260302012300828,0x54a020123000a717,0x54a0302012300727,0x3a0504020123000a818,0x3a05040302012300828],
[0x504020123005c716,0x3b05040201230008817,0x3b05040702012300827,0x504030201230008818,0x50407020123000a818,0x504030702012300828,0x3b0504020123000a818,0x3b05040302012300828,0x504020123000a24818,0x200504020123000a818,0x504020123000a719,0x504030201230024818,0x50403020123000a819,0x5040302012300729,0x504260201640008817,0x504070201640028817],
[0x504260702016400827,0x50426020164000a818,0x5040302790100717,0x504030201640028818,0x504260302016400828,0x3a0504020164000a818,0x3a05040302016400828,0x504030201640008818,0x50407020164000a818,0x504030702016400828,0x3b0504020164000a818,0x3b05040302016400828,0x504027a01000a718,0x504020164000a24818,0x200504020164000a818,0x504020164000a719],
[0x50403027a01000a818,0x504030201640024818,0x50403020164000a819,0x5040302016400729,0x5040201087b616,0x50401650876616,0x50402016508617,0x5040702016508717,0x50407020165627,0x504160201650a717,0x5041603020165727,0x5040201650a618,0x50403020165628,0x5126a01003d615,0x5126a3f003e605,0x5126a01003e28706],
[0x526126a01003e716,0x526406a010010716,0x512406a3f00615,0x541126a0100615,0x512406a010028716,0x52612406a0100726,0x5266a01001014716,0x5426a010010615,0x4305266a010010716,0x5266a010010617,0x526126a010014716,0x526126a010010717,0x5126a3f00516,0x5126a010028617,0x526126a0100627,0x504266a010008717],
[0x504076a010028717,0x50426076a0100727,0x504266a01000a718,0x504036a3f00617,0x504036a010028718,0x50426036a0100728,0x504120201003d716,0x50412023f003e706,0x504120201003e28807,0x50426120201003e817,0x504264002010010817,0x5041240023f00716,0x5044112020100716,0x504124002010028817,0x504261240020100827,0x5042602010014717],
[0x504260201001014817,0x5044202010010716,0x4305042602010010817,0x5042602010010718,0x504261202010014817,0x504261202010010818,0x50412023f00617,0x5041202010028718,0x5042612020100728,0x5297c020108615,0x5290702017d615,0x57c0702012a615,0x5297c070201625,0x529013c0876615,0x52902013c08616,0x5290702013c08716],
[0x50702013c2a616,0x5290702013c626,0x5290201086b616,0x52901000876616,0x529020100087e716,0x52902010008617,0x5290702010008717,0x57f070201002a716,0x5070201002a617,0x529070201002a717,0x52907020100627,0x5042902010008717,0x504070201002a717,0x5042907020100727,0x504162602010008817,0x504160702010028817],
[0x504162607020100827,0x504260201086b717,0x5042601000876717,0x504020108677b716,0x5040201000867717,0x5042602010008718,0x504260702010008818,0x5040702010028718,0x5042607020100728,0x56802013c0a616,0x50302013c69616,0x5680302013c626,0x52902013c0a617,0x50302013c2a617,0x5290302013c627,0x529680201000a717],
[0x5290302010069717,0x568030201002a717,0x5296803020100727,0x5290201000a618,0x5030201002a618,0x529030201002a718,0x52903020100628,0x516290201000a717,0x516030201002a717,0x5162903020100727,0x504290201000a718,0x504030201002a718,0x5042903020100728,0x50416260201000a818,0x5041603023f00717,0x504160302010028818],
[0x504162603020100828,0x504260201000a719,0x50403023f00618,0x5040302010028719,0x5042603020100729,0x50312026a01003e817,0x50340026a010010817,0x51240026a01000a817,0x5031240026a0100827,0x503026a530010716,0x512026a53000a716,0x50312026a5300726,0x3607026a010010716,0x360712026a0100726,0x360503026a010010817,0x360512026a01000a817],
[0x36050312026a0100827,0x507026a010010717,0x50712026a010010817,0x512026a010008717,0x50712026a0100727,0x4303026a010014716,0x503026a01001014817,0x430503026a010010817,0x503026a010010718,0x50312026a010014817,0x50312026a010010818,0x512026a01000a718,0x50312026a0100728,0x50403026a010008818,0x50407026a01000a818,0x5040307026a0100828],
[0x200504026a01000a818,0x504026a01000a719,0x50403026a01000a819,0x50403026a0100729,0x504020180000a718,0x5040302018000728,0x5040302010045717,0x504460201000a717,0x5040346020100727,0x54a0702010010716,0x54a1202010008716,0x54a0712020100726,0x3a05040702010010817,0x3a05041202010008817,0x3a05040712020100827,0x5044702010010717],
[0x5041202010048717,0x5044712020100727,0x54a0301001049716,0x54a0302010010717,0x54a031202010010817,0x54a120201000a717,0x54a0312020100727,0x3a05040301001049817,0x3a05040302010014817,0x3a05040302010010818,0x3a0504031202010010918,0x3a0504120201000a818,0x3a05040312020100828,0x5044a0302010008817,0x5044a070201000a817,0x5044a0307020100827],
[0x3a05040302010008818,0x3a0504030702010008918,0x3a0504070201000a818,0x3a05040307020100828,0x5040302010048718,0x504470201000a718,0x5040347020100728,0x3a051d040201000a817,0x3a0504160201000a818,0x3a050416030201000a918,0x3a05041603020100828,0x5044a0201000a718,0x5044a030201000a818,0x5044a03020100728,0x3a05040201000a719,0x3a0504030201000a819],
[0x3a050403020100729,0x2105040302010010817,0x210504120201000a817,0x2105040312020100827,0x504030201002214817,0x504030201002210818,0x50412020100220a818,0x504031202010022828,0x504034d010014716,0x504034d010010717,0x504124d01000a717,0x50403124d0100727,0x4e05040302010010817,0x4e0504120201000a817,0x4e05040312020100827,0x5040302014f0014817],
[0x5040302014f0010818,0x5041202014f0024817,0x5041202014f000a818,0x504031202014f00828,0x360504500201000a817,0x3605040302010051817,0x3605045003020100827,0x504500302010014817,0x504500302010010818,0x50450120201000a818,0x504031202010051818,0x504500312020100828,0x36040340020100727,0x5040302010052716,0x360504030201003e817,0x360504400201000a817],
[0x3605040340020100827,0x50403120201003e818,0x504034002010010818,0x50412400201000a818,0x504031240020100828,0x3605040201000a718,0x360504030201000a818,0x36050403020100728,0x5040302530010717,0x504120253000a717,0x5040312025300727,0x36040702010010717,0x36040712020100727,0x3605040702010010817,0x5041202010054716,0x3605041202010008817],
[0x3605040712020100827,0x3605040302010010818,0x360504031202010010918,0x360504120201000a818,0x36050403120201000a918,0x3605040312020100828,0x5045502010010716,0x504070201001049817,0x5040702010010718,0x504071202010010818,0x5041202010008718,0x5040712020100728,0x504030702010010818,0x504031202010008818,0x50407120201000a818,0x504030712020100828],
[0x504030201001481817,0x504030201001081818,0x50403020100142b817,0x50403020100102b818,0x504030201001449817,0x504030201001049818,0x504035602010014817,0x504035602010010818,0x504030258010014817,0x504035902010014817,0x5040302010014718,0x43040302010014717,0x4305040302010014817,0x504030201001014818,0x51f0302010010717,0x4305040302010010818],
[0x5040302010010719,0x50403120201001049918,0x504031202010014818,0x50403120201001014918,0x504031202010010819,0x504125a0201000a818,0x5041202010024718,0x51f120201000a717,0x200504120201000a818,0x504120201000a719,0x50403120201000a819,0x5040312020100729,0x58307020182616,0x58384020108616,0x50784020185616,0x5830784020185716],
[0x58307840201626,0x58303020108617,0x5830702010a617,0x5030702018586716,0x87050307020185716,0x50307020185617,0x5830307020186716,0x5830307020185717,0x58303070201627,0x5048803020108718,0x504880702010a718,0x5048803070201728,0x504890302010008818,0x50489070201000a818,0x50403070201008a818,0x504890307020100828],
[0x5047303010008718,0x504730701000a718,0x5048b03010074717,0x5040307010074718,0x504730307010074818,0x5047303070100728,0x504730302010008818,0x50473070201000a818,0x504030702010074818,0x504730307020100828,0x5045b02010008717,0x5045b07020100727,0x5040201005c8c716,0x5040201005c617,0x504020100085c717,0x3b050402010008718],
[0x504070201005c717,0x3b05040702010008818,0x3b050407020100728,0x504160302010008818,0x50416070201000a818,0x504160307020100828,0x504030201086b718,0x504030201000875818,0x5040301000876718,0x504030201000876818,0x5040302010008719,0x504030702010008819,0x504075a0201000a818,0x504070201000a719,0x50403070201000a819,0x5040307020100729],
[0x3b0504160201000a818,0x3b05041603020100828,0x5045b0201000a718,0x5045b03020100728,0x3b05040201000a719,0x3b050403020100729,0x504165a0201000a818,0x51d040201000a718,0x504160201000a24818,0x200504160201000a818,0x504160201000a719,0x51d04030201000a818,0x504160302010024818,0x50416030201000a819,0x5041603020100729,0x5040201000a63719],
[0x2005045a0201000a818,0x5048d0201000a718,0x5045a0201000a719,0x5048e0201000a718,0x8f05040201000a718,0x5040201000a90719,0x5040201000a24719,0x50402016c000a718,0x5041f0201000a718,0x2005040201000a719,0x5040201000a61a,0x504035a0201000a819,0x5040302010024719,0x5040302016c000a818,0x5041f030201000a818,0x200504030201000a819],
[0x504030201000a71a,0x5040302010062a]
]
def drops : Blocks Nat := [
[0xfa6920,0xd36597,0xfb6597,0xe30415,0xfb6515,0xd35961,0x5974db,0x1a6920,0xf75920,0xf5d65b,0xe71455,0xf75926,0x920a2a,0x65b2aa,0xd36eaa,0x65b2a2],
[0xf55,0x65b,0x920,0x515,0x455,0x45b,0x155,0x9671d7,0xf75961,0xeaa,0x4db,0x20,0xf5545b,0xfd74db,0xedb,0x975d30],
[0xf75d30,0xeaaa20,0xedb455,0x671455,0x415,0x55,0x4db65d,0xedb65d,0xa61055,0xeeba60,0xef34db,0x2db4d5,0x2db655,0xa61155,0x3e7155,0x115],
[0x4db2aa,0xfe6920,0xfae920,0x1e6920,0x3a6920,0x5a6920,0x1d74db,0xfb6d30,0xf75960,0xf75d20,0xeeba20,0xedb4d7,0xf75966,0xf75d26,0xa20,0xd30eaa],
[0xd32eaa,0x2aaa20,0xfdf79b,0x966920,0xfdf79d,0x49b,0xfa6115,0xeebeaa,0xb75920,0xd30a20,0xeb249b,0x3e6920,0x961920,0x69b,0xfdf39d,0xeb6595],
[0xea6920,0xef5920,0xb2aa20,0xed5,0x595,0xef5d30,0xfa6195,0x195,0xfb6595,0xf66920,0xff5f5d,0xfd7195,0xf6e920,0xfd74e2,0xfd7595,0xf5d660],
[0xedb660,0xedbeaa,0xb35920,0xea6115,0xedb655,0xea6922,0x655,0x4d5,0xedb4d5,0x95,0xeb6515,0xa2920,0x495,0xea2920,0xef5d20,0xe75d20],
[0xef34d5,0xe71a20,0xfa6922,0xfaeb2a,0xe71460,0xee6920,0x15,0xeaa920,0xe5b,0xfdff5d,0xb26920,0xff5f55,0xf57,0x7a6920,0xea2a20,0xea2],
[0xfd7,0xff7f5d,0xeaaa22,0xff7edb,0xfa6,0xfdfedb,0xfaeb1d,0xf5565b,0xea0,0xfd7460,0xeb0,0xf75,0xf5d,0x29b,0x120,0x65d],
[0xe55,0xfdf3aa,0x715,0xf5d715,0x620,0xedb6aa,0x7a6115,0xf5d620,0xedb620,0xff5920,0xeeaa20,0xfaaa20,0x915,0xfaeb20,0x220,0x460],
[0x9b,0xfdf4db,0x4f2eaa,0xd15,0xf5b,0xd5,0xeb2495,0xed7655,0xeb2d30,0x975d20,0xee2920,0xe75655,0xe71655,0xea2095,0xd30920,0xdb],
[0xfe7960,0xf5d355,0xe30a20,0xfa2920,0xedb2a2,0xe30420,0xfe7955,0xd30420,0xfefb5d,0xee7960,0xd30415,0xe95,0xe9b,0x961055,0x2a6920,0xeebb5d],
[0xef5f5d,0xe7145b,0xfdff55,0xe75920,0xedf3a6,0xef7e55,0xeaaa26,0xe75d30,0xfb6920,0xfe7920,0xfdf3dd,0xd26920,0xfd71d5,0xfdf3db,0xfa6960,0xef1455],
[0xfd5,0xedb155,0x1db,0xea6,0x15b,0x5b,0xd20,0xf1565b,0xe9b655,0xf15,0xb15,0xfe7155,0xfd7420,0xfd75a6,0x2db,0x25b],
[0x7b6515,0xfd70db,0xfaeeaa,0xfdf2db,0x3d74db,0xeeb2db,0xfdf3d7,0xedb630,0xf1d65b,0xf35920,0xe9b455,0xf974db,0xf1d115,0xe9b671,0x3a6115,0xfa7961],
[0xf35d30,0xe5d65b,0xed74db,0xe5d,0xfdf3a6,0xfef920,0x4db6aa,0xfefb55,0xff34db,0x955]
]
def priceIndices : List Nat := [0,1,2,6,10,16,20,22,36,63,66,77,79,80,85,88,106,107,108,110,111,128,136,140,142,145,147,167,178,179,182,185,186,187,188,193,194,196,197,198,201,202,203,204,205,206,209,210,211,212,227,247,248,249,250,251,255,257,260,262,269,271,273,275,277,278,279,281,282,283,284,285,286,292,293,294,295,296,297,298,299,300,301,302]
def prices : List (Nat × Nat) := priceIndices.map domain
def descriptors : Blocks Nat := [
[6,9,11,0x48,0x23,0x24,0x3d,0x2d,0x520848,0x518009,0x518006,0x52083d,0x520424,12,0x4c,0x52884c],
[0x520423,0x15,0x41,1,0x528850,0x4f,0x53,0x50,0x26,0x27,0x31,0x518507c48,0x1f,3,0x70fc15,0x518426],
[0x13,0x30,0x617c39,0x2f,0x39,0x520839,0x4b,0x517c48,0x52884b,0x61fc4b,0x607c39,0x707c3d,0x19,4,0x617c35,0x407c03],
[0x10,0x18,0x20,0x3c,0x51fc26,0x617c31,0x518417,0x17,0x520426,0x51840b,0x720426,0x508320426,0x2b,0x41840b,0x11,0x428117c48],
[0x2e,0x61fc4c,0x3b,0x71003d,0x410026,0x418918426,0x418807c31,0x1b,0x520c10026,0x410410031,0x418920426,0x528c10026,0x529010026,7,0x40,0x407c0b],
[0x510007,0x407c31,0x61840b,0x628118426,0x61840c,0x520826,0x518407,0x52082b,0x16,0x51840c,0x21,0x607c19,0x2a,0x25,0,0x520425],
[0x518419,0x620425,0x618419,5,0x528a1fc4c,2,0x620431,0x62083d,0x51fc4f,0x51fc50,0x418439,0x508218441,0x420e1fc4c,0x418448,0x42912921fc4c,0x72912911fc50],
[0x410031,0x618441,0x420e20839,0x620840,0x42922852084c,0x729128520850,0x51842e,0x53162841844c,0x420d20839,0x52083f,0x529018439,0x3f,0x520824,0x52082e,0x62841844c,0x2c],
[0x42002b,0x51000c,0x42043d,0x420031,0x14,0x50fc07,10,0x51fc52,0x52921fc4c,0x518423,0x1a,0x52911fc4f,0x52911fc50,0x51842c,0x52811842e,0x620848],
[0x42811842e,0x42,0x720841,0x52083b,0x53952911fc4f,0x528d1842c,0x718440,0x53952852084f,0x53152852884f,0x520d2042c,0x3a,14,0x51842d,0x720831,0x620838,0x62811842d],
[0x62083a,0x62811842c,0x620839,0x62083b,0x628118423,0x63812911fc4f,0x63812911fc50,0x62083c,0x418431,0x62811842e,0x72811842e,0x617c37,0x62852084c,0x52852084f,0x528520850,0x53121fc4c],
[0x53111fc4f,0x52042c,0x62852884c,0x52852884f,0x520823,0x53151fc4f,0x53151fc50,0x52082c,0x520829,13,0x61812082c,0x717c3b,0x29,0x620e1fc4c,0x720848,0x72042c],
[0x52032042c,0x718431,0x43812921fc4c,0x22,8,0x36,0x620836,0x520431,0x28,0x35,0x49,0x528049,0x420d28049,0x41891fc26,0x1c,0x32],
[0x530818449,0x528410026,0x52804d,0x531128049,0x528d1fc26,0x530928849,0x528520426,0x41051fc29,0x418449,0x407c24,0x420d20849,0x529018449,0x420d28849,0x528c07c24,0x1d,0x600418920426],
[0x410520424,0x531018449,0x517c32,0x531418449,0x407c2d,0x4d,0x51,0x520849,0x528d18426,0x520d20426,0x608118426,0x630120849,0x528849,0x52884d,0x528c49,0x618120826],
[0x407c29,0x728849,0x510328849,0x520320426,0x12,0x45,0x718447,0x418453,0x718453,0x4a,0x52804a,0x47,0x52884a,0x528c4a,0x60fc23,0x528e0fc23],
[0x420d2884d,0x618520423,0x50fc31,0x3e,0x520432,0x34,0x517c30,0x52804f,0x528050,0x51fc2c,0x72884d,0x51fc29,0x51fc30,0x61002f,0x43,0x41002d],
[0x70801002d,0x720d20850,0x71840c,0x1e,0x610120424,0x51000b,0x44,0x46,0x52,0x52084c,0x520850,0x4e,0x42083c,0x62083e,0x630120850,15],
[0x52884f,0x41012042d,0x528c50,0x610031,0x520830,0x33,0x720423,0x51032884d]
]
def prepared : Blocks Ticket := prepare prices descriptors
def qB : Blocks Ticket := [
[(0x8888808088888080,6,0,[0x808000008080000,0x88008000880080,0x808000008080,0x88888080]),(0xa0a0a000a0a0a00,6,0,[0x202020002020200,0xa0000000a0000,0xa0000000a00,0xa0a0a00]),(0xaa00a000aa00a000,6,0,[0x2200200022002000,0xa0000000a000000,0xa0000000a000,0xaa00a000]),(0xffff0000ffff0000,8,0,[0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]),(0x2a2a2a2a2a2a2a2a,8,0,[0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0xaa22aa22aa22aa22,8,0,[0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0x33330000ffff0000,7,0,[0x1111000055550000,0xcccc0000,0x30300000f0f0000,0x33000000ff0000,0xffff0000]),(0xaaaaaaaa0a0a0a0a,8,0,[0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a]),(0xffff0000ffff0000,8,1,[0xff0000ffff0000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]),(0xa0a0a000a0a0a00,6,1,[0xa00000a0a0a00,0x202020002020200,0xa0000000a0000,0xa0000000a00,0xa0a0a00]),(0x8888808088888080,6,1,[0x88008088888080,0x808000008080000,0x88008000880080,0x808000008080,0x88888080]),(0x33330000ffff0000,7,1,[0x330000ffff0000,0x1111000055550000,0xcccc0000,0x30300000f0f0000,0x33000000ff0000,0xffff0000]),(0xaa22aa22aa22aa22,8,1,[0x220022aa22aa22,0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0xa000a000aa00aa00,6,0,[0x2000200022002200,0xa000a00,0xa0000000aa00,0xaa00aa00]),(0x55555555ffffffff,9,0,[0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0x55555555ffffffff,9,1,[0x550055ffffffff,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff])],
[(0x2a2a2a2a2a2a2a2a,8,1,[0x2a002a2a2a2a2a,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0x3300330033,4,0,[0x1100110011,0x300030003,0x330000,0x330033]),(0xff0000ffff0000,6,0,[0x55000055550000,0x33000033330000,0xf00000f0f0000,0xff000000,0xffff0000]),(0x800080008000800,3,0,[0x80000000800,0x8000800]),(0xfff0fff0fff0fff,9,1,[0xff00ff0fff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xffffffffcccccccc,9,0,[0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xffffffff00ff00ff,8,0,[0x5555555500550055,0x3333333300330033,0xf0f0f0f000f000f,0xff00ff00ff00ff,0xffff000000ff,0xff00ff]),(0xfff0fff0fff0fff,9,0,[0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0x8888aaaa8888aaaa,8,0,[0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x22222222aaaaaaaa,7,0,[0x88888888,0x20202020a0a0a0a,0x22002200aa00aa,0x22220000aaaa,0xaaaaaaaa]),(0xaaaaaaaaaaaa,7,0,[0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xffff0000ffff0000,8,2,[0x5f5f00005f5f0000,0x7777000077770000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]),(0x77000000770000,4,0,[0x22000000220000,0x33000000330000,0x7000000070000,0x770000]),(0x8888000088880000,4,0,[0x808000008080000,0x88000000880000,0x88880000]),(0x3300330033,4,1,[0x220000,0x1100110011,0x300030003,0x330000,0x330033]),(0x8888aaaa8888aaaa,8,1,[0x88aaaa0088aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa])],
[(0x5050555500000000,4,0,[0x1010111100000000,0x50500000000,0x50005500000000,0x555500000000]),(0xaaaaaaaa00aa00aa,7,0,[0x2222222200220022,0xa0a0a0a000a000a,0xaa00aa00aa00aa,0xaaaa000000aa,0xaa00aa]),(0x5f5f00005f5f0000,7,1,[0xa0000000a000000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0xaa00aaaaaaaaaa,6,0,[0x22002222222222,0xa000a0a0a0a0a,0xaa00aa00,0xaa0000aaaa,0xaaaaaaaa]),(0x5f5f00005f5f0000,7,0,[0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0x5f5f00005f5f0000,7,1,[0x5f00005f5f0000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0x55ff55ff55ff55ff,8,0,[0xaa00aa00aa00aa,0x1133113311331133,0x50f050f050f050f,0xff00ff00ff00ff,0x55ff000055ff,0x55ff55ff]),(0xffff0000ffff0000,8,1,[0x55ff000055ff0000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]),(0x55ff55ff55ff55ff,8,1,[0xff00ff55ff55ff,0xaa00aa00aa00aa,0x1133113311331133,0x50f050f050f050f,0xff00ff00ff00ff,0x55ff000055ff,0x55ff55ff]),(0x55ff55ff55ff55ff,8,1,[0xaa000000aa0000,0xaa00aa00aa00aa,0x1133113311331133,0x50f050f050f050f,0xff00ff00ff00ff,0x55ff000055ff,0x55ff55ff]),(0x5f5f00005f5f0000,7,1,[0x808000008080000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0x33330000ffff0000,7,1,[0x88880000,0x1111000055550000,0xcccc0000,0x30300000f0f0000,0x33000000ff0000,0xffff0000]),(0x3033000030330000,5,0,[0x1011000010110000,0x3000000030000,0x33000000330000,0x30330000]),(0xa0a00000a0a0000,4,0,[0x202000002020000,0xa0000000a0000,0xa0a0000]),(0x7700770077007700,6,1,[0x2200000022000000,0x2200220022002200,0x3300330033003300,0x700070007000700,0x770000007700,0x77007700]),(0x8888000088880000,4,1,[0x8000000080000,0x808000008080000,0x88000000880000,0x88880000])],
[(0x5151515100000000,4,0,[0x1111111100000000,0x101010100000000,0x51005100000000,0x515100000000]),(0x1111000033330000,4,0,[0x22220000,0x101000003030000,0x11000000330000,0x33330000]),(0xdd000000dd0000,4,0,[0x55000000550000,0x11000000110000,0xd0000000d0000,0xdd0000]),(0xccff0000ccff0000,7,0,[0x4455000044550000,0x33000000330000,0xc0f00000c0f0000,0xff000000ff0000,0xccff0000]),(0x8888aaaa8888aaaa,8,1,[0x22228888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xaaaaaaaaaaaa,7,1,[0x222200002222,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0x3311000033110000,5,1,[0x11000033110000,0x1111000011110000,0x301000003010000,0x11000000110000,0x33110000]),(0x3311000033110000,5,0,[0x1111000011110000,0x301000003010000,0x11000000110000,0x33110000]),(0x8888aaaa8888aaaa,8,1,[0x8800aa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xaa00a000aa00a000,6,1,[0xa000aa00a000,0x2200200022002000,0xa0000000a000000,0xa0000000a000,0xaa00a000]),(0x8888aaaa8888aaaa,8,1,[0x8800aa00,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8888aaaa8888aaaa,8,2,[0x22228800aa22,0x8800aa00,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xaaaaa0a0aaaaa0a0,8,0,[0x2222202022222020,0xa0a00000a0a0000,0xaa00a000aa00a0,0xa0a00000a0a0,0xaaaaa0a0]),(0xaa00a000aa00a000,6,1,[0xa000,0x2200200022002000,0xa0000000a000000,0xa0000000a000,0xaa00a000]),(0x4444555500000000,4,0,[0x111100000000,0x404050500000000,0x44005500000000,0x555500000000]),(0xffff0000ffff0000,8,2,[0x55ff0000,0x55ff000055ff0000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000])],
[(0xaaaaaa00aaaaaa00,8,0,[0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0x55555555ffffffff,9,1,[0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xffff0000aaaa0000,7,0,[0x5555000000000000,0x3333000022220000,0xf0f00000a0a0000,0xff000000aa0000,0xaaaa0000]),(0x33330000ffff0000,7,1,[0x303000003030000,0x1111000055550000,0xcccc0000,0x30300000f0f0000,0x33000000ff0000,0xffff0000]),(0x8888aaaa8888aaaa,8,1,[0x8000a0008000a,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8888aaaa8888aaaa,8,2,[0x8000a0008000a,0x88aaaa0088aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xaaaaaaaaaaaa,7,2,[0xa000a000a,0x20202020202,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xf0f00000f0000000,4,0,[0x5050000050000000,0x3030000030000000,0xf0000000000000,0xf0000000]),(0x8888aaaa8888aaaa,8,2,[0x88aaaa0088aaaa,0x8000a0008000a,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xaaaaaaaaaaaa,7,2,[0x20202020202,0xa000a000a,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0x8888aaaa8888aaaa,8,2,[0x8000a0008000a,0x8800aa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8888aaaa8888aaaa,8,2,[0x8800aa8888aaaa,0x8000a0008000a,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8888aaaa8888aaaa,8,2,[0xaaaa8888aaaa,0x8000a0008000a,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8080808088888888,6,0,[0x8080808,0x80008000880088,0x808000008888,0x88888888]),(0xf0f00000ffff0000,7,0,[0x5050000055550000,0x3030000033330000,0xf0f0000,0xf0000000ff0000,0xffff0000]),(0xaa00a000aa00a000,6,1,[0x200000002000000,0x2200200022002000,0xa0000000a000000,0xa0000000a000,0xaa00a000])],
[(0x8080808088888888,6,1,[0x80808000888888,0x8080808,0x80008000880088,0x808000008888,0x88888888]),(0xaaaaaaaaaaaa,7,1,[0x20202020202,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xaa00a000aa00a000,6,1,[0xa00000000000,0x2200200022002000,0xa0000000a000000,0xa0000000a000,0xaa00a000]),(0x8888aaaa8888aaaa,8,2,[0x88aaaa00000000,0x88aaaa0088aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xa000a000aa00aa00,6,1,[0xa00000000000,0x2000200022002200,0xa000a00,0xa0000000aa00,0xaa00aa00]),(0x8888aaaa8888aaaa,8,1,[0xaaaa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8080808088888888,6,1,[0x808088888888,0x8080808,0x80008000880088,0x808000008888,0x88888888]),(0xaaaaa0a0aaaaa0a0,8,1,[0xa0a0aaaaa0a0,0x2222202022222020,0xa0a00000a0a0000,0xaa00a000aa00a0,0xa0a00000a0a0,0xaaaaa0a0]),(0xccc00000ccc0000,5,0,[0x444000004440000,0xc0000000c00000,0xcc000000cc0000,0xccc0000]),(0xa000a000aa00aa00,6,1,[0xa000aa00aa00,0x2000200022002200,0xa000a00,0xa0000000aa00,0xaa00aa00]),(0xfa000000fa0000,4,0,[0x50000000500000,0x32000000320000,0xa0000000a0000,0xfa0000]),(0x3033000030330000,5,1,[0x1010000010100000,0x1011000010110000,0x3000000030000,0x33000000330000,0x30330000]),(0xa0a0aaaaa0a0aaaa,7,0,[0x2020222220202222,0xa0a00000a0a,0xa000aa00a000aa,0xaaaa0000aaaa,0xa0a0aaaa]),(0x2222aaaa2222aaaa,7,0,[0x888800008888,0x2020a0a02020a0a,0x2200aa002200aa,0xaaaa0000aaaa,0x2222aaaa]),(0x8000800080008000,3,0,[0x800000008000,0x80008000]),(0x2222aaaa2222aaaa,7,1,[0x2200aa2222aaaa,0x888800008888,0x2020a0a02020a0a,0x2200aa002200aa,0xaaaa0000aaaa,0x2222aaaa])],
[(0x3033000030330000,5,1,[0x33000030330000,0x1011000010110000,0x3000000030000,0x33000000330000,0x30330000]),(0x2222aaaa2222aaaa,7,1,[0x2200aa00000000,0x888800008888,0x2020a0a02020a0a,0x2200aa002200aa,0xaaaa0000aaaa,0x2222aaaa]),(0x3033000030330000,5,1,[0x33000000000000,0x1011000010110000,0x3000000030000,0x33000000330000,0x30330000]),(0x33000000330000,3,0,[0x11000000110000,0x3000000030000,0x330000]),(0x55555555ffffffff,9,2,[0x111155553333ffff,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0x808000008080000,3,0,[0x8000000080000,0x8080000]),(0xaaaaaaaaaaaa,7,1,[0xaa00000000,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0x33330000ffff0000,7,1,[0x33000000000000,0x1111000055550000,0xcccc0000,0x30300000f0f0000,0x33000000ff0000,0xffff0000]),(0xffffffffcccccccc,9,1,[0x5555ffff4444cccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xfff0fff0fff0fff,9,1,[0x5550fff05550fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0x5f5f00005f5f0000,7,1,[0xf0000000f0000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0xff0000ffff0000,6,2,[0x5f0000555f0000,0xf0000000f0000,0x55000055550000,0x33000033330000,0xf00000f0f0000,0xff000000,0xffff0000]),(0x55555555ffffffff,9,2,[0x50005000f000f,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xffff0000ffff0000,8,1,[0xf0000000f0000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]),(0x55555555ffffffff,9,3,[0x50005000f000f,0x55555500ffffff,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xfff0fff0fff0fff,9,3,[0xf000f000f000f,0xff0fff00ff0fff,0x5550fff05550fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff])],
[(0xaaaaaaaaaaaa,7,1,[0xa000a000a,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xff0000ffff0000,6,1,[0xf0000000f0000,0x55000055550000,0x33000033330000,0xf00000f0f0000,0xff000000,0xffff0000]),(0x5f5f00005f5f0000,7,2,[0xf0000000f0000,0x5f000000000000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0xf0f00000ffff0000,7,1,[0xf0000000000000,0x5050000055550000,0x3030000033330000,0xf0f0000,0xf0000000ff0000,0xffff0000]),(0x55555555ffffffff,9,3,[0x50005000f000f,0xaaaa0000,0x55555500ffffff,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xfff0fff0fff0fff,9,3,[0xf000f000f000f,0x5550fff05550fff,0xff0fff00ff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xaaaaaa00aaaaaa00,8,1,[0xaaaa0000aaaa00,0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0x55555555ffffffff,9,3,[0x55555500ffffff,0xaaaa0000,0x50005000f000f,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0x5f5f00005f5f0000,7,2,[0xf0000000f0000,0x5f00005f5f0000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0xfff00000fff00000,6,1,[0xf00000fff00000,0x5550000055500000,0x3330000033300000,0xf0000000f000000,0xf0000000f00000,0xfff00000]),(0x5f5f00005f5f0000,7,2,[0x5f00005f5f0000,0xf0000000f0000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0xfff00000fff00000,6,0,[0x5550000055500000,0x3330000033300000,0xf0000000f000000,0xf0000000f00000,0xfff00000]),(0xaa22aa22aa22aa22,8,1,[0xaa22aa22aa22,0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0xaaaaaa00aaaaaa00,8,1,[0xaa00aaaaaa00,0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0x55555555ffffffff,9,2,[0xaaaa0000,0x50005000f000f,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xa0a0a0aaaaaaaaa,8,0,[0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa])],
[(0xaaaaa0a0aaaaa0a0,8,1,[0xa0a0000,0x2222202022222020,0xa0a00000a0a0000,0xaa00a000aa00a0,0xa0a00000a0a0,0xaaaaa0a0]),(0xa000a000aa00aa00,6,1,[0xa0000a00aa00,0x2000200022002200,0xa000a00,0xa0000000aa00,0xaa00aa00]),(0x33330000ffff0000,7,1,[0xf0f0000,0x1111000055550000,0xcccc0000,0x30300000f0f0000,0x33000000ff0000,0xffff0000]),(0xaaaaaaaaaaaa,7,1,[0xa0a0a0a,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0x5555550000000000,4,0,[0x1111110000000000,0x505050000000000,0x55000000000000,0x550000000000]),(0x8080808088888888,6,1,[0x808008088888,0x8080808,0x80008000880088,0x808000008888,0x88888888]),(0xa0a0a0a0a0a,4,0,[0x20202020202,0xa000a000a,0xa0a0000,0xa0a0a0a]),(0xfffffffff0f0f0f0,8,1,[0x5555ffff5050f0f0,0x5555555550505050,0x3333333330303030,0xf0f0f0f00000000,0xff00ff00f000f0,0xffff0000f0f0,0xf0f0f0f0]),(0x55555555ffffffff,9,2,[0x55555500ffffff,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0x2a2a2a2a2a2a2a2a,8,1,[0x2a2a2a002a2a2a,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0x3333000033000000,4,0,[0x1111000011000000,0x303000003000000,0x33000000000000,0x33000000]),(0xffffffffcccccccc,9,2,[0xffffff00cccccc,0x5555ffff4444cccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xfff0fff0fff0fff,9,2,[0xff0fff00ff0fff,0x5550fff05550fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xa0a0a0aaaaaaaaa,8,1,[0xa0a0a00aaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xaaaaaa00aaaaaa00,8,2,[0xaaaa00aaaaaa00,0xaaaa0000aaaa00,0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0xffff0000ffff0000,8,1,[0xff000000000000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000])],
[(0xaaaaaa00aaaaaa00,8,2,[0xaaaa00,0xaaaa0000aaaa00,0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0xffff0000ff000000,6,0,[0x5555000055000000,0x3333000033000000,0xf0f00000f000000,0xff000000000000,0xff000000]),(0xff0000ffff0000,6,1,[0xff0000,0x55000055550000,0x33000033330000,0xf00000f0f0000,0xff000000,0xffff0000]),(0xffff0000aaaa0000,7,1,[0xff0000aaaa0000,0x5555000000000000,0x3333000022220000,0xf0f00000a0a0000,0xff000000aa0000,0xaaaa0000]),(0xffffffffcccccccc,9,3,[0xff00ffcccccccc,0xffffff00cccccc,0x5555ffff4444cccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xa0a0a0aaaaaaaaa,8,2,[0xa000aaaaaaaaa,0xa0a0a00aaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xf0f00000ffff0000,7,1,[0xf0000000f00000,0x5050000055550000,0x3030000033330000,0xf0f0000,0xf0000000ff0000,0xffff0000]),(0xffffffffcccccccc,9,3,[0xff00ffcccccccc,0x5555ffff4444cccc,0xffffff00cccccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xffffffffcccccccc,9,3,[0xffffff00cccccc,0x5555ffff4444cccc,0xff00ffcccccccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xa0a0a0aaaaaaaaa,8,2,[0xa0a0a00aaaaaa,0xa000aaaaaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xaaff0000aaff0000,7,0,[0x55000000550000,0x2233000022330000,0xa0f00000a0f0000,0xff000000ff0000,0xaaff0000]),(0xaa00aa00880088,4,0,[0x22002200000000,0xa000a00080008,0xaa00000088,0x880088]),(0xaaaaaaaa0a0a0a0a,8,1,[0xaaaaaa000a0a0a,0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a]),(0xaaaaaaaaaaaa,7,1,[0xaaaa,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xbbbb0000bbbb0000,7,1,[0xbb000000000000,0x1111000011110000,0x3333000033330000,0xb0b00000b0b0000,0xbb000000bb0000,0xbbbb0000]),(0xaaaaaaaa0a0a0a0a,8,2,[0xaaaaaa00000000,0xaaaaaa000a0a0a,0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a])],
[(0xaaff0000aaff0000,7,1,[0xff000000000000,0x55000000550000,0x2233000022330000,0xa0f00000a0f0000,0xff000000ff0000,0xaaff0000]),(0xa0a0a0aaaaaaaaa,8,2,[0xa0a0a00000000,0xa0a0a00aaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0x5f5f00005f5f0000,7,1,[0x5f000000000000,0xa0a00000a0a0000,0x1313000013130000,0xf0f00000f0f0000,0x5f0000005f0000,0x5f5f0000]),(0xffff0000aaaa0000,7,1,[0xff000000000000,0x5555000000000000,0x3333000022220000,0xf0f00000a0a0000,0xff000000aa0000,0xaaaa0000]),(0x2a2a2a2a2a2a2a2a,8,2,[0x2a2a2a00000000,0x2a2a2a002a2a2a,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0xffffffffcccccccc,9,3,[0xffffff00000000,0xffffff00cccccc,0x5555ffff4444cccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xfff0fff0fff0fff,9,3,[0xff0fff00000000,0xff0fff00ff0fff,0x5550fff05550fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xccff0000ccff0000,7,1,[0xff000000000000,0x4455000044550000,0x33000000330000,0xc0f00000c0f0000,0xff000000ff0000,0xccff0000]),(0xaaaaaaaaaaaa,7,1,[0xaa0000,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xaaaaaa00aaaaaa00,8,2,[0xaaaa0000000000,0xaaaa0000aaaa00,0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0xaaaaaa00aaaaaa00,8,2,[0xaa000000,0xaaaa0000aaaa00,0x2222220022222200,0xa0a0a000a0a0a00,0xaa000000aa0000,0xaa000000aa00,0xaaaaaa00]),(0x55005500ff00ff00,6,1,[0xaa000000,0xaa00aa00,0x1100110033003300,0x50005000f000f00,0x55000000ff00,0xff00ff00]),(0x55555555ffffffff,9,2,[0xaaaa0000,0x55555500ffffff,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xffffffffcccccccc,9,2,[0x5555ffff4444cccc,0xffffff00cccccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xfff0fff0fff0fff,9,2,[0x5550fff05550fff,0xff0fff00ff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0x55555555ffffffff,9,2,[0x550055ffffffff,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff])],
[(0xffffffffcccccccc,9,2,[0xff00ffcccccccc,0x5555ffff4444cccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xa0a0a0aaaaaaaaa,8,1,[0xa000aaaaaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0x55555555ffffffff,9,2,[0xaaaa0000,0x550055ffffffff,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xffffffffcccccccc,9,2,[0x5555ffff4444cccc,0xff00ffcccccccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0x2a2a2a2a2a2a2a2a,8,1,[0x2a2a2a2a2a2a,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0xffffffffcccccccc,9,2,[0xffffcccccccc,0x5555ffff4444cccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xfff0fff0fff0fff,9,2,[0xfff0fff0fff,0x5550fff05550fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xa0a0a0aaaaaaaaa,8,1,[0xa0aaaaaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xaa0aaa0aaa0aaa0a,8,1,[0xaa0aaa0aaa0a,0x2202220222022202,0xa0a0a0a0a0a0a0a,0xa000a000a000a,0xaa0a0000aa0a,0xaa0aaa0a]),(0xaa00aa00aa00,4,0,[0x220022002200,0xa000a000a00,0xaa000000,0xaa00aa00]),(0xa0a0a0aaaaaaaaa,8,2,[0xa00aa00aa00,0xa0aaaaaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xffff0000aaaa0000,7,1,[0xaa000000aa0000,0x5555000000000000,0x3333000022220000,0xf0f00000a0a0000,0xff000000aa0000,0xaaaa0000]),(0xaa0aaa0aaa0aaa0a,8,0,[0x2202220222022202,0xa0a0a0a0a0a0a0a,0xa000a000a000a,0xaa0a0000aa0a,0xaa0aaa0a]),(0x55555555ffffffff,9,2,[0x50005000f000f00,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xffff0000ffff0000,8,1,[0xff000000,0x5555000055550000,0x3333000033330000,0xf0f00000f0f0000,0xff000000ff0000,0xffff0000]),(0xa0a0a0aaaaaaaaa,8,1,[0xaa00aa00,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa])],
[(0xa0a0a0aaaaaaaaa,8,2,[0xa0aaa00aaaa,0xaa00aa00,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xaaaaaaaaaaaa,7,1,[0xaa000000,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0x55555555ffffffff,9,3,[0xffffff,0x55555500ffffff,0xaaaa0000,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0x55000000ff0000,4,0,[0xaa0000,0x11000000330000,0x50000000f0000,0xff0000]),(0x2222002222220022,5,0,[0x202000202020002,0x22002200220022,0x2200000022,0x22220022]),(0xff005500ff005500,6,0,[0x5500550055005500,0x3300110033001100,0xf0005000f000500,0x550000005500,0xff005500]),(0xff005500ff005500,6,1,[0x550000000000,0x5500550055005500,0x3300110033001100,0xf0005000f000500,0x550000005500,0xff005500]),(0xaaaaaaaaaaaa,7,1,[0xaaaaaaaaaa,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xaaa0aaa0aaa0aaa,8,0,[0x222022202220222,0xa000a000a000a0,0xaa00aa00aa00aa,0xaaa00000aaa,0xaaa0aaa]),(0x7700770077007700,6,0,[0x2200220022002200,0x3300330033003300,0x700070007000700,0x770000007700,0x77007700]),(0xdddddddddddddddd,9,0,[0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xdddddddddddddddd,9,1,[0x11111111dddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xdddddddddddddddd,9,2,[0xd000d000d000d,0x11111111dddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0x8000a0008000a,0x22228888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xb0b0b0b000000000,4,0,[0x1010101000000000,0x3030303000000000,0xb000b000000000,0xb0b000000000]),(0x3300333333003333,6,0,[0x1100111111001111,0x300030303000303,0x3300000033,0x333300003333,0x33003333])],
[(0xdddddddddddddddd,9,2,[0x11111111dddddddd,0xd000d000d000d,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0x22228888aaaa,0x8000a0008000a,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xccffccffccffccff,9,1,[0x330033ccffccff,0x4455445544554455,0x33003300330033,0xc0f0c0f0c0f0c0f,0xff00ff00ff00ff,0xccff0000ccff,0xccffccff]),(0xdddddddddddddddd,9,2,[0xdd00dddddddddd,0x11111111dddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0x8800aa8888aaaa,0x22228888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xdddddddddddddddd,9,2,[0x11111111dddddddd,0xdd00dddddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0x22228888aaaa,0x8800aa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xaa0aaa0aaa0aaa0a,8,2,[0x202020202020202,0x22022202aa0aaa0a,0x2202220222022202,0xa0a0a0a0a0a0a0a,0xa000a000a000a,0xaa0a0000aa0a,0xaa0aaa0a]),(0xdddddddddddddddd,9,1,[0xd000d000d000d,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xaa22aa22aa22aa22,8,1,[0x202020202020202,0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0xdddddddddddddddd,9,2,[0xd000d000d000d,0xdddddd00dddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xdddddddddddddddd,9,2,[0xdddddd00dddddd,0xd000d000d000d,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xdddddddddddddddd,9,2,[0xd000d000d000d,0xdd00dddddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xaa22aa22aa22aa22,8,2,[0x220022aa22aa22,0x202020202020202,0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0x50f050f000000000,4,0,[0xa000a000000000,0x1030103000000000,0xf000f000000000,0x50f000000000]),(0x8888aaaa8888aaaa,8,3,[0x8000a08880aaa0,0x8000a0008000a,0x8800aa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa])],
[(0xaa22aa22aa22aa22,8,2,[0x202020202020202,0x220022aa22aa22,0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0xdddddddddddddddd,9,2,[0xdd00dddddddddd,0xd000d000d000d,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x3300333333003333,6,1,[0x1100333311003333,0x1100111111001111,0x300030303000303,0x3300000033,0x333300003333,0x33003333]),(0xdddddddddddddddd,9,2,[0xdddddddddddd,0xd000d000d000d,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xaaaaaaaa0a0a0a0a,8,1,[0x202020202020202,0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a]),(0xccffccffccffccff,9,0,[0x4455445544554455,0x33003300330033,0xc0f0c0f0c0f0c0f,0xff00ff00ff00ff,0xccff0000ccff,0xccffccff]),(0xf0f0f0f0ffffffff,9,0,[0x5050505055555555,0x3030303033333333,0xf0f0f0f,0xf000f000ff00ff,0xf0f00000ffff,0xffffffff]),(0xdddddddddddddddd,9,1,[0xdddddd00dddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0x8800aa8888aaaa,0x88aaaa0088aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8888aaaa8888aaaa,8,2,[0x88aaaa0088aaaa,0x8800aa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x8888aaaa8888aaaa,8,2,[0x88888800888888,0x88aaaa0088aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0xdddddddddddddddd,9,2,[0xdddddd00000000,0xdddddd00dddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xdddddddddddddddd,9,1,[0xdd00dddddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xccffccffccffccff,9,1,[0xff00ffccffccff,0x4455445544554455,0x33003300330033,0xc0f0c0f0c0f0c0f,0xff00ff00ff00ff,0xccff0000ccff,0xccffccff]),(0xdddddddddddddddd,9,1,[0xdddddddddddd,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0xaa008800aa00,0xaaaa8888aaaa,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa])],
[(0xaa0aaa0aaa0aaa0a,8,1,[0x202020202020202,0x2202220222022202,0xa0a0a0a0a0a0a0a,0xa000a000a000a,0xaa0a0000aa0a,0xaa0aaa0a]),(0xdddddddddddddddd,9,1,[0xdd00dd00,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0xdddddddddddddddd,9,2,[0x11111111dd11dd11,0xdd00dd00,0x5555555555555555,0x1111111111111111,0xd0d0d0d0d0d0d0d,0xdd00dd00dd00dd,0xdddd0000dddd,0xdddddddd]),(0x8888aaaa8888aaaa,8,2,[0xaaaa8800aaaa,0x8800aa00,0x222200002222,0x8080a0a08080a0a,0x8800aa008800aa,0xaaaa0000aaaa,0x8888aaaa]),(0x555055500000000,4,0,[0x111011100000000,0x50005000000000,0x55005500000000,0x55500000000]),(0xf3f3f3f300000000,6,0,[0x5151515100000000,0x3333333300000000,0x303030300000000,0xf300f300000000,0xf3f300000000]),(0xf0f0ffff00000000,6,1,[0xf000f000000000,0x5050555500000000,0x3030333300000000,0xf0f00000000,0xf000ff00000000,0xffff00000000]),(0xffffffff00ff00ff,8,1,[0xf000f000f000f,0x5555555500550055,0x3333333300330033,0xf0f0f0f000f000f,0xff00ff00ff00ff,0xffff000000ff,0xff00ff]),(0xffffffff00ff00ff,8,1,[0xf000f000f000f0,0x5555555500550055,0x3333333300330033,0xf0f0f0f000f000f,0xff00ff00ff00ff,0xffff000000ff,0xff00ff]),(0xf5f5f5f5f5f5f5f5,8,0,[0x5555555555555555,0x3131313131313131,0x505050505050505,0xf500f500f500f5,0xf5f50000f5f5,0xf5f5f5f5]),(0xf5f5f5f5f5f5f5f5,8,1,[0x31313131f5f5f5f5,0x5555555555555555,0x3131313131313131,0x505050505050505,0xf500f500f500f5,0xf5f50000f5f5,0xf5f5f5f5]),(0xf0f0ffff00000000,6,0,[0x5050555500000000,0x3030333300000000,0xf0f00000000,0xf000ff00000000,0xffff00000000]),(0xf5f5f5f5f5f5f5f5,8,1,[0xf500f5f5f5f5f5,0x5555555555555555,0x3131313131313131,0x505050505050505,0xf500f500f500f5,0xf5f50000f5f5,0xf5f5f5f5]),(0xf5f5f5f5f5f5f5f5,8,1,[0xf5f5f5f5f5f5,0x5555555555555555,0x3131313131313131,0x505050505050505,0xf500f500f500f5,0xf5f50000f5f5,0xf5f5f5f5]),(0x2a2a2a2a2a2a2a2a,8,1,[0x800080008000800,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0x2a2a2a2a2a2a2a2a,8,2,[0x2a002a2a2a2a2a,0x800080008000800,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a])],
[(0xccffccffccffccff,9,2,[0xf000f000f000f,0xff00ffccffccff,0x4455445544554455,0x33003300330033,0xc0f0c0f0c0f0c0f,0xff00ff00ff00ff,0xccff0000ccff,0xccffccff]),(0x2a2a2a2a2a2a2a2a,8,2,[0x800080008000800,0x2a002a2a2a2a2a,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0xaaaaaaaaaaaa,7,1,[0x22aa22aa22aa,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xffff0000cccc0000,7,0,[0x5555000044440000,0x3333000000000000,0xf0f00000c0c0000,0xff000000cc0000,0xcccc0000]),(0x3300333333003333,6,1,[0x3333003333,0x1100111111001111,0x300030303000303,0x3300000033,0x333300003333,0x33003333]),(0xc0c0f0f0c0c0f0f,7,0,[0x404050504040505,0x30300000303,0xc000f000c000f,0xf0f00000f0f,0xc0c0f0f]),(0xaaaaaaaa00aa00aa,7,1,[0x2222aaaa002200aa,0x2222222200220022,0xa0a0a0a000a000a,0xaa00aa00aa00aa,0xaaaa000000aa,0xaa00aa]),(0xffffffffcccccccc,9,1,[0x33333333cccccccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xfff0fff0fff0fff,9,1,[0x33303330fff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xa0a0a0aaaaaaaaa,8,1,[0x2020202aaaaaaaa,0x202020222222222,0xa0a0a0a0,0xa000a00aa00aa,0xa0a0000aaaa,0xaaaaaaaa]),(0xccffccffccffccff,9,1,[0xcc00cc00,0x4455445544554455,0x33003300330033,0xc0f0c0f0c0f0c0f,0xff00ff00ff00ff,0xccff0000ccff,0xccffccff]),(0xaa0aaa0aaa0aaa0a,8,1,[0x22022202aa0aaa0a,0x2202220222022202,0xa0a0a0a0a0a0a0a,0xa000a000a000a,0xaa0a0000aa0a,0xaa0aaa0a]),(0xaaaaaaaa00aa00aa,7,1,[0x2222222200aa00aa,0x2222222200220022,0xa0a0a0a000a000a,0xaa00aa00aa00aa,0xaaaa000000aa,0xaa00aa]),(0xaa00aaaaaaaaaa,6,1,[0xa000a000a000a,0x22002222222222,0xa000a0a0a0a0a,0xaa00aa00,0xaa0000aaaa,0xaaaaaaaa]),(0xf5f5f5f500000000,6,0,[0x5555555500000000,0x3131313100000000,0x505050500000000,0xf500f500000000,0xf5f500000000]),(0xaaaaaaaa0a0a0a0a,8,1,[0xa000a000a000a,0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a])],
[(0xaaaaaaaa0a0a0a0a,8,2,[0x2220222002000200,0xa000a000a000a,0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a]),(0xfff0fff0fff0fff,9,2,[0xf000f000f000f,0xff0fff00ff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xa000a000aa00aa00,6,1,[0xaa000000,0x2000200022002200,0xa000a00,0xa0000000aa00,0xaa00aa00]),(0xf030f03000000000,4,0,[0x5010501000000000,0x3030303000000000,0x30003000000000,0xf03000000000]),(0xaa22aa22aa22aa22,8,2,[0x200020a020a020,0x220022aa22aa22,0x2222222222222222,0xa020a020a020a02,0x22002200220022,0xaa220000aa22,0xaa22aa22]),(0xaa00a000aa00a000,6,1,[0xa00a0000a00a000,0x2200200022002000,0xa0000000a000000,0xa0000000a000,0xaa00a000]),(0x55ff55ff00000000,6,0,[0xaa00aa00000000,0x1133113300000000,0x50f050f00000000,0xff00ff00000000,0x55ff00000000]),(0xfff0fff00000000,6,0,[0x555055500000000,0x333033300000000,0xf000f000000000,0xff00ff00000000,0xfff00000000]),(0xfffffffff0f0f0f0,8,0,[0x5555555550505050,0x3333333330303030,0xf0f0f0f00000000,0xff00ff00f000f0,0xffff0000f0f0,0xf0f0f0f0]),(0x55555555ffffffff,9,1,[0x55555500ffffff,0xaaaaaaaa,0x1111111133333333,0x50505050f0f0f0f,0x55005500ff00ff,0x55550000ffff,0xffffffff]),(0xfff0fff0fff0fff,9,1,[0xff0fff00ff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xffffffff33333333,8,0,[0x5555555511111111,0x3333333333333333,0xf0f0f0f03030303,0xff00ff00330033,0xffff00003333,0x33333333]),(0xccff0000ccff0000,7,1,[0xff0000,0x4455000044550000,0x33000000330000,0xc0f00000c0f0000,0xff000000ff0000,0xccff0000]),(0xffff0000cccc0000,7,1,[0xff000000000000,0x5555000044440000,0x3333000000000000,0xf0f00000c0c0000,0xff000000cc0000,0xcccc0000]),(0xfff0fff0fff0fff,9,2,[0xff0fff00000000,0xff0fff00ff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xaa00aa00aa0000,4,0,[0x22002200220000,0xa000a000a0000,0xaa00000000,0xaa0000])],
[(0xffffffffcccccccc,9,1,[0xff00ffcccccccc,0x5555555544444444,0x3333333300000000,0xf0f0f0f0c0c0c0c,0xff00ff00cc00cc,0xffff0000cccc,0xcccccccc]),(0xaaaaaaaa0a0a0a0a,8,2,[0xa000a0a0a0a0a,0xaa00aa0a0a0a0a,0x2222222202020202,0xa0a0a0a0a0a0a0a,0xaa00aa000a000a,0xaaaa00000a0a,0xa0a0a0a]),(0xfff0fff0fff0fff,9,1,[0xfff0fff0fff,0x555055505550555,0x333033303330333,0xf000f000f000f0,0xff00ff00ff00ff,0xfff00000fff,0xfff0fff]),(0xaaaaaaaaaaaa,7,1,[0xa000a000a00,0x222222222222,0xa0a0a0a0a0a,0xaa00aa00aa,0xaaaa0000,0xaaaaaaaa]),(0xaaaaaaaa00aa00aa,7,1,[0xaaaa00aa00aa,0x2222222200220022,0xa0a0a0a000a000a,0xaa00aa00aa00aa,0xaaaa000000aa,0xaa00aa]),(0xf030f030f030f03,7,0,[0x501050105010501,0x303030303030303,0x3000300030003,0xf0300000f03,0xf030f03]),(0x2a2a2a2a2a2a2a2a,8,1,[0x2a002a00,0x808080808080808,0xa0a0a0a0a0a0a0a,0x2a002a002a002a,0x2a2a00002a2a,0x2a2a2a2a]),(0xccffccffccffccff,9,2,[0x330033cc33cc33,0xcc00cc00,0x4455445544554455,0x33003300330033,0xc0f0c0f0c0f0c0f,0xff00ff00ff00ff,0xccff0000ccff,0xccffccff])]
]
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma preparedLit_eq : qB = prepared := by decide +kernel
def rb (c w : Nat) := ruleBlock 13 c w
def paidGrammar : Codebook := (3747,12,13,[rb 16 0x84042006c036032019c02c061013809c06603300c80640ae057003001806203101b814800200102a01500b605b027813c072039,rb 16 0x2a00cc074eb7754016dd68eb401cba8c086043752ba9426613300c807009eea402a00040b603101b80dc072006751ba8c0c0060,rb 16 0x1b813dd46033760010c074031032000407a05b01c815023411a75781840c80647583ae9d72ea4020013c06e04301e80c400200d,rb 16 0x1b80e807a04f751815006805b01c800409c04e7578179d4cea600000001f40fa0420211d7ceb40033ad411ceb77543b15d88ea9,rb 16 0x766bb7c128001751bad006e03402d813c00c05401c80cc04eeb509b04d9d9c0977633b0403209475c3ae1d72043752bb34062ed3,rb 16 0x2bbaadd90ec3777bb8800cea3000bb2806e03102dba940a803601c8211dbcede029010c0ae0607563b0c074ea904700c409803d,rb 16 0x774bbc4210033018810dd4608401bbad800c00102dbbc80a8ea601cbad1d580f17603b91dc2ee809484a40740fa7773b8dd98ecc,rb 16 0x7883c407a03d7518421da005b000ba9c0ae05401c8001df8edf760013de00efd03204b5d74ec3001800007aea90788058176052,rb 16 0x7663a8c13200902b80180b60fa000bb71d6a05401c84200a403702601301b80d9135009c068ecf7543ad9d7eebf0473aa5e1213f,rb 16 0x752813c066eec7518018074f2f01b816c0a8084000834c0720577683bb9dc2ec611588ac0c20610323b79d7c00001980d8266ebb,rb 16 0x788191e2810076f80e80b6ecd772813c06600608402100a8094000805807200376a3b4809813300f807ddcaeb97583ab00c205e,rb 16 0x1c8191d6aeb57553aa834a1a57673b9c2100577823bd5d4c03678700e80b60430423a8c002eb802a00e402400901e80d04d4ea3,rb 16 0xc84fc0a812901980040720600090000086ebd0470239d520fa75cbb040c0087755baadd46ed601b0018074ed900c80040a8ea7,rb 16 0x13ba8c00c06002c0150002ede01cbaa9d4cecc758bab806c0640030001d8a05b75f0211d8eea47643cf1dc2040775ba8de18ec1,rb 16 0x78dbb05d7c00675180000a8ecc01b000407202775381900ae04e00b0059e3eee401982104d426a09b3ba8062ea97863b54012000,rb 16 0x75f3b59dd8eec0033aa82a61537613b30252033751800421005401c825dddceb67623b3de1c04f771bbd5d4eea716f80cc03800d,rb 16 0x13bcb1d8ef3901b3bedd78f3f77d3a8dd7c03300081901e205401c8469d88ef404802400b6ec102b8120128f4b78e3ad409e043,rb 16 0x77780ddd4eeb87703b31e1803a04a3b7800600378e3c71df6027764bc5c00200602a015c07226a0b88019d5ceb5043821de30f17,rb 16 0x42004800c00904b80040a8ebe77d00e5d8a04f0f807c1ea205e07503a80c0f6f0948211d6405711580040a800675300e5da8ef3,rb 16 0x75a0019ebc00102a3bb40720f17528239df8031751bafde8af070018055e3eecd785000006ceae026013de90ef311581380c0eb5,rb 16 0x2dbb900a4ed200085e00a806001cba9813af0b08d021de88ef67563cf1dbeec1029016dd4a0fa751bbfdf0005801ebae4108171,rb 16 0x19825dd4c00109b016c0a811a75a80e5d48eb779b3e69d7cebf0000031d46eaa14d8a6c4560337683ad9dfcf371148899df004f,rb 16 0x301bc10811a01b86ac0b6f3e75f015ddce00102a3ab407209005d024031a0527518191e3c09d04703e81280067663af9d70ee6,rb 16 0x751815c00cebe0d98005d8405478e00e5d60ef675abd25edaebd019bab404eebe02b80040a8eb104200e5d5ceae75b3c41d4a043,rb 16 0xc080c5d4cea304c80040a8f2900300e403ef2301b83e81760bb09b013dd4af33786bae1e10edf0303a8c00cea600c8150002039,rb 16 0xc0c0ec0a810808d00e5d4ef4376c89a9d4c22b01384682ea18177f0018002ee602a3a8de580390b8818006e13300c865825a18a,rb 16 0x76d004806203a7693bcc06c03300301b0234ea301ec1080a822b00c80e5d5aead7518161d4c03301a00e84c425f7b289a9e58006,rb 16 0x7a88401d4c084780ba9dd68ebf764bae9d70f9a79abcedd4a03a08d00cc30304c02a3bc4072eab7663b81dcaec780f003de38f49,rb 16 0x1cbac81e81600290131d80ebc7ab026421004e7523a9003e064756052012eef1751baac03203302a3be9d980397823c900a404f,rb 16 0x1c80d9dfe06081a3b0de8ef1901ebb1ddbcf9c0473bf5d78ec17d583c5d4af3f02d0211ed603a03204e429014275a80cc002054,rb 16 0x1c8161e84f0700088ac0c606002b8739d4ef6304383aa080129013bab834a0310b881381aa0d57598019e310800423af9e5c054,rb 16 0x7a5015007201f768bbb02e222b02dbde407af2778abb3c066ea307d010c234faa75c88383da1ed02b8030024f31094bdc40a8027,rb 16 0x76880d80a8eec01cbab5d70ede04a4161d8efe478d3d3df4604f75f0191e92f49001801807af217713bf5d460360e880cc41c20e,rb 16 0x78a84d9d5405479d80e5d460f17a23fa9ea8ef4754bd700ae0a57b2025de04eab75f3aa80c005a7613b81e96ede0090019e92003,rb 16 0x4c815014a03978502102fc03d7e141f1f62ed5754bbd40c0eb47603d09eb502c76f3d8803200d8153b3c2ae01f09e03e8266ee2,rb 16 0x2b80000c01080203b3c0c805401c804806e1db7533ab9d501a50438180332052032054c080ee301a3bd1d66f6f084001826cf6a,rb 16 0x13bb45d62f3475180900660007570019d84f2d018bb3c15800102a3e6c0c003976ebb75dd811a13500cc0e0f6d1088005f9c26d,rb 16 0x82ec2d5d70f637674091d98ea6785815ddaef250668328006eda789bc400c02df12481500660397b73e0dd92eac00b0179d7cf1e,rb 16 0x27009dd680007adbb300c005406a80e5d50f970033df9e10f507773adc002ebe013be35d98eb401981600c02f17d28150072eda,rb 16 0x78a83ea0ecef602604d9d80ea57f03b31d6805702a3c184d403900b040007b0297f93fa40380d304bbe680aeea3771bc90120ebe,rb 16 0x75406060b31290948421e2aef4024015c26cefc76c3ad02f005401380e407503200c8421d74f3c75e3b541080600b003c40a40bb,rb 16 0x1a06940b70d70a98181e58eb576f001827cefa099be15d7c10801b0150072ea779584cde36ed504c8211e1ceb67e402e9df4efa,rb 16 0x8093bb5f8805803006cdde6f1978d3e102521b9752bad82340e70d2c50804e15302d84cdf9e0547da80e404e0017afc04010e11a,rb 16 0x198139f12f50013bbb1d4c11a7ccbd644d4fb7789c269e3810875400ddda8f4784b816c09e1a501ec5280a8eb501c8251e66043,rb 16 0x7b13d88032ebe7aa00e804201279d3dce14900c7943a8c4d411a804bc41e380337803cf9e3e03d8abc5580a809001cbae1ddef5a,rb 16 0x1c84a40b6f507a4c37804e0037fd3e0e150f160003db800c09d79c80e9d48eb67d100d9e38f4d019807823405403200e406c02a,rb 16 0xcf00e5e3a0570303a980b10927b14409d84f567663b6dd4ef12764bbd9de0ebf0060031d7c00378e3a8deaa0060078001ffe054,rb 16 0x323a9c0baea30303bdc0a809917880e403205708300c4120ea377f0169e3af1d79700180c0fef7663ad40b0ede80eba9c0a8ee0,rb 16 0x83504fe000faf00fba8c11ced903002e80ae099753bb380a8ed101c8b7e04e08e76d821010ef3b76f3e680ae05a07e80c61a20a5,rb 16 0x788599fbcf2f048052dd88f050563eb0278ed902bbacc0a8f1d01c807006eecf079be340a4ea577e44b6184145799baec1e2fdf,rb 16 0x77fbacde1502e811ba9c210f2c01ebda8296f52056432000205778e81800a8eab02f00e410810880780f5e84fa7030027600ef37,rb 16 0x75f3bb5df6efb758bf29d70fb00323e4c098f27013864228c1717d981800a804205600e628203a06a85c5d48f960033b81fa6eb4,rb 16 0x8d3af84d40e778e3cede441000f83e1814aea3019bb3009cedd77d80180c015302a3b6007200901b06b418cedd0423ad1ef6f7b,rb 16 0xd886c5d5aed176a3ada0370e57763c45eac036136baf9d4626a7c347b80c600603003a80a809601cbef9f46ea4752bc140db03e,rb 16 0x7518b7de5c03914d8839eeaf6a0840001d8403603200ce2640437f80179da8fd675183a82520540300018072ffc033be4dd8411a,rb 16 0x4800e5ec001801680181aaf947be3eec613095124c05dd6cf737530745dd8ec208d0001d96f8d7688210536ff803008add8e043,rb 16 0x8793ad5d7ceff03200d819203980dbaf614e07079081b609eeb50030191d5a00075f3d0406803401b000c06601c763bba0086f27,rb 16 0x7eabc65e2c00c7aa8025da0fbf75a3c34002ef9902c7d9e92ea301b00e615200980f0031d46f4600abc59e380068bbbad0066024,rb 16 0x1c8521dfc0548023bb40c0fac04a3a8ddc0eb48573ae0074ffd7a23cf1fbcfdd7a4baf806cf8d01cbcd9daeebf75abe91de6f00,rb 16 0x33c45dd72f7502780dc0aeecc79dba8c0a807500780e5d7911479dc15c17603d02d021c000ea30303b300a8f2d75f3f3e159249,rb 16 0xa8c94825aea386183e9d76f0578484a9df4eb4776bbb5e4d26602b821c10805401c88ac00c09478602380c0f8105d02e9efeea7,rb 16 0x7a49fdd9808478180e40a90717f3c4881aa0f188fbebde26ed97d4402dd9d17400fbd89d7d02375a8004108090093815c072ebf,rb 16 0x77744c430e184094825c2f60677844499d98efa0423b800720487573b61dd2054753042009ef980324709ec40f17d5bc89e111c1,rb 16 0x438019efd1d386ac205d6aeaa78c449de98f4c0843dc4252f06025ca2c072fc705d3a8e0fced57544141d96057084046814aebe,rb 16 0x7c03e000b60347c93f8ddaceaa085842c10817476c3afa10cef77cf85402520240438005d6a0ea78780e5e1af0d013bbb4080ef4,rb 16 0x4380e5d4e09487083540060ea0c34230234ecb0c94044075089094ba98002f0d01a0239d6af3001c821dd710690d286adf54054,rb 16 0x75c40a034e00676fbb5436719f0e487242f112b055c371d6cf840de80ddd9c0547ff83a9e3603a765860c2340010c902662cd2bb,rb 16 0x1c88b1d90f9502180c5f620d002c08ae32419e75881384271ea01b3d5c3181b602a07620600997f94b41d96ecb0300468498039,rb 16 0x3001600720797e601c00a41f08fd46d5df00378698420108efa8f7c7222b0f3f8a984cc00605704cbff806ceb803006d8234027,rb 16 0x1b08ac0720197fb3d3df130797853afc062f050293cbc07403a8ae3a962b60487db81501d41087ad3bf5d680f10363ff9fda036,rb 16 0x1cbb6c4b8001000417201d2997a4433e0cef6484f00f5f86f977c4c1ee00ef4303000cc4d4f0f89a80e9f960547543a95f6efb7,rb 16 0x1c8275d5af2d86cbc40068f5f1878c3c456ea383f3b05e3cedc0300625e5c11a78243301cf0e37c83d25da20067fa80cc0a81d1,rb 16 0x8cf3ce1e50f0f012009006313c021813c4ee20e7f13df9d46fc90090ac9e9d20f7643bd9dd8ead0438625e920600750468066f9d,rb 16 0x16f8b7c1aa1b31350d1406f09d7f70019d7100286d810c416268764bee853cecf7fb85d1fcd333751846804e03300180e400cfb6,rb 16 0xf0001e6204e757405c00cf6677000d86ba2497818091ed81631460a300a82c20de810c06622b013bdf80ae0397a6c87025224c,rb 16 0x75f00f21e10b2916c29e09109200e0071e9aeaa01a010006601900c4d4c09c000115826406c26a7613ab804f09301c81761dc01b,rb 16 0x8c0479e0a905375f007c032f3591b45f61ed1848be0031f14f8a00b3ad406ceb4756007006602501c83241340167893e3a3911c8,rb 16 0x1cbc18006f167bd43ee488fa4021010802524001f80fc04ef1c7a4c07001eebe75a0025fa336e75680d80391ba01c852ddae027,rb 16 0x751c00dd4cee07893ae1e1606002a3b6e07101f79d3d3e05eed187e463207310082dba96494ea78123b9de92eda75f0025d92036,rb 16 0x7660091d7cf0b885c4280aeeed7693bf40d804e82f3e541a0ffd0638395f1af8d78f493dda8f2a004be91fb538575f80d8072211,rb 16 0x766009e174f8c032025de10ea50303c080a8ef7000bd8c19aeab785c665da4ec404a015dd8d39b7bf002402c0367db80e5d4c060,rb 16 0x1c8089f16f8b7813da013e08475d000420ceb7751bc7412d35401ebbbc0c0edb7b48151d56f3d02bba9806ceb10a980e40b404e,rb 16 0x540259e0405401cc149f0aed377bbacdd4c00679f3b11d7808e75a3aae180f0200cc69812cea7751816819a0570303c2c0a804e,rb 16 0x7624f6c25afae8130181f800397ef807c2960f488cbd9428a0fa09b49c007b26f7c33ba825b0bf043bbdc0c00bd0244302030057,rb 16 0x303acde9403977cc9e1daa108836c1b41201028df3a9c2730c77648004062ef401a04d81e0ea37673b780320d3046833026001f,rb 16 0x2bbcec072f027a94a15d4710e02d024238006405dbc164f2f127590121e40eb5789c2f01aa0e779dbcb01581088e64fc1f9c0cc,rb 16 0xc036514f2075e00e9eacf1d02a3ad1e7d12f0b4be9dd46060027bea40b53128e6d001e26fe775b3c15de73fc8394fe9e580c9,rb 16 0x82cd05c07215a75cca5c3260577d53eaa26811a7823aa4108f787933bb82520017bbbc1c11d03202d0420246ea382bd005e28039,rb 16 0x77802102520a809a80e5df4fce89f410de60eaa843c21c2a60010323d91d6e1997e9ba8c28202783f8182066084094bb61d68108,rb 16 0x56001a06c3928e385c5e0c08401cc4f5f820947d9bf8e3aeeb27573cb206c38f7a505c63d2006751854c25a1968428181e98108,rb 16 0x7c1510ddfc171042045c0720a8027bad9d4e05703181381d0eb775e3d41eeeee80c30469e3ceca7ab3a9804e44f000821c0c0f9b,rb 16 0x7e580e5f8a06f758bae1e160998a68169ea808e0d984a435a04e03387180381787c73b99e352cb02a3aba3bf039043800c003145,rb 16 0x7c73e39e72ed502c4bc9da50dd0f48805db6ee00cd831800c1620d04139d6d0647a500d9f40eb88f00151e3c178a2d516410925c,rb 16 0x780bcc4128f0d09c425418c0c3763bc1e8601ad848bcf5fa822b10f80480b0eaa00315d40c8eb801b3a9c0a811d0e4d190072ec2,rb 16 0x7ff4bd009c00175abd840af00e82540144921c07dc819001947f027bc1de58eaa77dbae013203602a3c3414403976fcb80492249,rb 16 0x7f9c481d460ac785033054cebe0b183e84d4f2c0e880040ae243124bbb5d7022b0e901502e203977c04d814aed78f8c0dc23426a,rb 16 0x27bb062970370840408192f2c7cd000415144f75f03c5f5e26a02bc7940a805801c8c3006e04c77c3a9608335484ccd9a3b10eb,rb 16 0x760404c0e0f6b0323a8c2961600fe08e00a423505dc0ac2054b079189a80aeedd02a08e807304a0263b881760fa7b5c7cdd932e2,rb 16 0x8af3d3dd7cf56178beddd494c90a581e417604313541000a94ad01c81cde211d57703df61610b07d5c1e803f0a177e3cfc252f41,rb 16 0x2a0b95df00bb135056a9774cc01cbdf1ec407c75740dde22eec76a3e5c49424a9164809ef309c756ba8e2cef5f75a067a07e033,rb 16 0x99ac4aa22cef1013bbe82660347760049f4cf5d0048121e9d31c84582a1ee120c0ed810c10efaa0304134234fce77800cde434d8,rb 16 0x7c905c5edef3875ac32e2b2f00013c5b1dac060874bd4e2d0f470000048210009019bec9fd00bb1353e35dd74de83100e407405b,rb 16 0x7773e4821709f79c42402d60607d985c400c0331353af80720a57fccd184daea31148281e513a47b3bed81e200d13b810c4faecf,rb 16 0x14dbb05dd826a79800e6288f5902a3b7834b2c3094bc4410e00984c48924740ea7693caa42029b809bc9dd92f93021cce401f25c,rb 16 0xd980ce298f59031bacde7521b0e00701f88099753093243011a0c48b7e02b1ab013bcca1093557f2c24a67951d877d47242a043,rb 16 0x1c875ee8eaa827001834efd1a9c54ddd5a0547600a6c53d522135054c0721390030d2dfa200980a3d71d98f0a6a60151fecfbf,rb 16 0xcdd4f81d40390db06d8672f6f923bf5c234efb7d53bb21db34f776bdf269cea301b015e0701290320afc5782b98283f0846a28c,rb 16 0xd688ac07211487b88ac42600601855620e20397a73c1c01204e9acbb740ae22b0034880234f3401b03c6a8d545aa20a324c3543,rb 16 0x7a480e407207601cbe084da03901cced007331701c861c07228b01cc3900720de84155980720d201c83a80732cf08b80e42e4039,rb 16 0x1cd0200732720f700e40c603901c8169dbc03901d00e5d9403901cc68411a03975580e4072f2504a00e407311001cbc74000039,rb 16 0x1cd4a80731408ed80e4072a047b800e5d8403977000e4072ece08400e407220ba50561c0720cc01cbd4ddfc03901cbb626e9582,rb 1 0x68a039])
def payloads : Blocks Nat := [
[0x17a5003401a010009804002000d005001c008ea7010806000d2218b780626b4fa0013c05400601e0108078030eaa0124d4a2de01e00d8019ec0f6091000a9ef4f60,0x2034913810e6b80348b83ad806803101b3d3404a02e7a6cd9e1dcf6601580cdec0f669b3baaa2ecf349b3bab403c0337550070051225758cd6c04b225913489a44aeaa01680aa44b0ef,0x33680234d7806c005011007c0380047b20084066f6001980622de0339ad3aa8067015019800e4420069aebb6a6bb1768bb3d35d5a0129a900c003ceaa,0x2fd58533b46140ebe0124296450f9176b806406d06700cbbc20ceeac77600aa0cf171,0x17a2bb85d82036756d5c26bc03375f4dd637536900e3bb1f430de76b81626be03975d015696f04a,0xbab1e8603900700cc0170a1024801c00d3767a680cdd5d17679a41240492299bb0079e68ead76d3d35d5a01e79a3ab400d01a00948a62ecf4d,0x66c122c02600dde4322b0353d0406cfa18783d8406cf4075f3dd0078f0a033bbb00cef7b019807e474067019807c0720679153dec07206701b009c06c027,0x8191d6007903b01cc06c0147a3019c014ece915c2ca1e2fa19b0bd8406cf678bbbaf9ee803c8413d25e68eb4,0x409805201b010dfac04c01a013007404c018c295dd6f9175a4da5dd736277800da706eec7bdc5c80f9230764bd8a104027,0x5e8aee8758809c0e60738413e340e74ca75f01ce6d2073751bbadf5b08275a01fdec407f9b101cdd92f91,0x19173af5e4803904582200f208501c82140f324703ccbc5d7c08203cbc280f203902f44aa39005e75f4d8e6c6eb103c81e5d4605e,0x670602001c807406c01a9e1019001b0a5758bbadf230827c6ce51d7eeeb9b13eb6104eb4,0x2f4e8bd45e609eeeb85045e1de009179a43c614a0037688049ff317379a00e41220337ff00f2462006,0x5d8b0507803ad81400168bd827674b36a00b48ce6caf66879be3a461364758bbb1d63232,0x20299d2817800c02600d00500160050030041f1d22b7d080d9dd6f4085043c22f0f4076bbcd1d62f4d01b3cd214a0037688049ff3173,0xbe8dd7317a75b028002ceb100b00e5fae03900b00ce1053657b33c71e1af8a89cbc35fa0eb175f43ca0e9139],
[0x1017ce9414603601300740e600e00e0018026f0d827c3c69eb22885945e1d6b23479a3b45d6af3481700f2462006,0x102f43d014605e02f00800f205e023029801a061000bad5f1af40a6f3eb66c323176b48d1d630748788019da2f7e,0x2f8a9b5c3d5f14ea777600da1e2eff8173df1f5b3617c880d9ecf234758c2c9d7d232,0x17a1801805e036014c3d5d4f04f76b4ed5dd6fd77688092104eb501b3aaa46aeb17763ac5d7d232,0x203b01c00d806a00601900d805802300b80440100060010084030006910c5bc03135a7d0405403600300f008403c01875500926a516f00f006e4420067b03b69d54f60,0x17a5003401a01000980340140070023a9e30a0029bbcdb400600c9b63de9e2ceda,0x33680234d7804401f00e0011ec91850044ddc01917e7bd000c07f17c7bd0030000eda,0x187d3bba0a2f5578500561430a1785007e7850de01c82e2784ebe0114f081640b291bcde26e0ebe05acf09ec4ebe00945c9d68f467b102c8164039057bd8a602f8d01cc7622e336f980808a0940a9a5b80640c936f,0x5e9cee1760bd5402b18601280026ea00001280e41831ba7de0025d7c01c01c809400003f9e848e1e38fbc0214379d680be8dd3af801ef1c,0x2fd901d0048066ebe0074e11ff73758f3c6ea374ebe9bc80726f0ed700e3af807eebe0093c2800cf35939c5c62e20197ec00e5d7401c01cc5c609536f,0x2eac7a1813409404700f812400ef5501c80463ce01578e3ad20a5103004cdc5f780097ec440c07f3d07d248e1e38fbc,0x103203100ce07903b01cde8c0670053b3a30a0170033e0e1ec00f7fd45f800ceda001c5fc012006022bfe8000003,0x5e9cee87aabf6a994000039cdca03c07391cd32a490fbd013c2cc013238829810a476045a653c28006eb5,0x10260149eb31817aabaf803b3847c6d5c6ae2ebe03b55c630effb03b4de1e140769b9be45f22ebe022c9cc0c91877b13af808af6203b01da15403903e3d8a2e4f91,0x19173c9007202000182225e2039042cbc61bcebe0414bc64900799240178006eeb01c817a03c05e80f017801201285981e65e30de85980e5e2c05e,0x819018800902e01640ac047011019001af5501c808e3cf3959bd437a3cef357a4c8e5e6b2487de809e1660097ff0116471053],
[0x5fb704f878d3d64510b28bc3ad6469106768bb7a20d02e02c3af812ef9c,0xc8fdeaaf7e0314e9a6f6f409b94151f4539691f3dfa47b23c,0xc2ae2f51790503e28122016019cd96474091048ced610400386f3ad62e60367c5024400c03c7553ac6464f7e,0x30ab8bd3ad80240a0004805802a0160018244000f1600b004a1ecf1604d003002d17e87d810802c006048c2d008af7a7bd001a6faeae7debb6a6f8eda8c401a004ceaa,0x40d6016004828c0ac07302500700180130328005eab23678b43da48317e87d810800d0b4022bde9ef4006,0x192148ac13af4101b3bade810a087845e1e80ed77b83e39ee00367b83d8806cf368014551e1af8e,0x1762c90c0240a0004cda9efc02f7c54e9804e0167c83d02ae4016009004a3cf05475f026800d36a9cb48f9f14eb57bf48f647937d751bd826fceae75a4df1d46f6001481c5d46ea7,0x81d002c00902f01640ec04d00e0018020f557bf00ca74d37b7a04dca0a8fa29cb3f88084f7e0093ff808b37f,0x40bd0f405181700f205e023029801a0617dc80d402b17d7b746124820009c00026168f5578b3db8018012,0x19b58310188eac7c53a9c00cf838bebe0e3092417c1ce0230a042013bc5807effa,0x17a181d00d70f5753cdf5d5403b01c3f4402a0159c0c2a00070529b6c3ee31117e7bd000e0a52407554df9d5cfbd76d4df1db5188,0x208003e80240f4077037017c0a6050022003008318501f4dde6db2410000025f07380,0x305501d013c1a0eb70288139dae04b7fdc3f1de004801c831dfb1245,0x1908821a314ea7028813a31204b87e8121fb9573,0xc94deac05a7853c2de3af0302741ce70d104,0x325302a0169d4ceb475303580a8f0376f3d8c129104],
[0x1851023c0a808c9c3bf100b4fee78543f9db6f03,0x615b24b02a3e2c02af3202b812e392ea37813af819af1daba0049f700d67dc55d0006f3b78e46edd980577bebc0de3a006,0x17844e2009d312047bb300973df066ba8dd4c0d687f3a9801f280857bae231724c,0x5dfc09804ac6500a8f8b87f824802b05679d812e392f327c5bb30000eb476d4f41f780489b8c079db4048,0x671905b7eece2e0ca08c01cce29e3b1640274e2601b24c,0x19c6416dfba0609c6ba8df8808f832ce29fdc05d7663b7a203104,0x61060a102a027a32938f7e7bb09e64fc4049441e71c057785bfb80baecc,0x5faaf5a78700c66450b1785ba8c194fee76d80920caeb87e0c37e72124c,0xbd15fc924b785be35f3d39101cce2aaea05875c3f95fa0ee6,0x184182a80a80a78ca4c49d98f8d8c6bb6e49aea676d8091f89110,0x17a73f92496f8b00abcedf2004b79dc17012aea304300e61f93d078e3e9a0a606379dbafc000eb5,0xbf667110b60553e3c142ee092a012e28ef0a7ab0261dc0f0a87e3b80024f8f0240151f21038007bb822c93928c73d2e2a90af,0x179702cc1611947c580e415a0390520055e77111025bcedfb0f3b04dbad01131039e8440c091371,0x19cbbf081a10a675f03880c0ef081082500c1576,0x179701a417305e000837dd86f8d75f01826e6f91,0xbb41e360d07d3818009d57703300e418f245003417e49d24e],
[0xc84417f05e78f00340c004e75182f1d7ef250333c29e4b02e,0x2f487953f081d0f0e018cc880def9175f01bdd460b901c8395f1b2507994e60072f12034800615cede,0x60ab3a77c5ce65e1406f75a4e69f1aecc9ccc51e32b18f7cd3b79fca039,0x64220c80348316738ea3037be2df2310877801bdd460bc9b9c942211147,0x2f459d3ce76668f16751ca6a30cfbd7a481b007339a751821a72af49829818de92f918c3ba8c08aeb5,0x2ed078d83a1d4b39d75f0321d7c06c75fbbfde4a06c78502fc07339a75a009de6af0a810800de1510991ebd8a40b1548fb45522a8ef9,0xbcb81a20ce9ce4e740720cb01c81b2668f167f34a69e6aea37debd240d8ea306100e5e2cea3044ce566f5053,0xbc9a48739e85bbdbc1c40d67f03df5d4d104,0x64a20d783046400b4fb87b7ce3a73eea6,0x674005476e8181e6404b02a3e99d46ef702bbafa2aaefb7dc035a4baf2d99a3c7401ef3b79681d64ab0257818251dc13a8,0xc0e81bb06002a3b75d980da7533e060ac0390258151f4cf3277bba8e322ebe8aabbedf70ecc03abcb6668f1d007bcede5a075,0xbf0de0139e7614959da2ec275f465c1aeea305cc6581c4f0b03c3cb67453a101c81a5d84f4b03001a5e971d9,0xbcb80d20e38303b0a74706575742c5f3cebe8cb8369d6af3205e465a1fe0787e2bc724ab3a2,0x647f10a03ac44a30d29a7d10375d460bf85c00a9efc07280e4152218ef004a3ff8128000,0xc6601d306003a8139d6a0e675acdedd6929a7853b581c0eb592b830a17002a7bf01ca039054,0xcea5e48ee7],
[0x32538f455e27573aa077c1ce70d104,0x64a6f3d7534d167573aa0454eb0129104,0x185103d40a80f29c3ba99db13b6755c1a21fd3aa,0x615a08e7feceb80c00eb7b44eba3413ad,0x63340fb9c3bfbde0406085cceba340ef7,0xc2b6496fb807dcee1e052697b43da00fc057066bc09e7b3b702a0229f70ea6043c6ee332006,0xbc2271005a9dc83d4108f3d755c6ec0733ab87f41840aeeb80453d5e31724c,0x2efe0820406328fb807f4f101f0f697dc021239208102a4f461731c903f42e67871bb03dbaac0a8003,0x17543b65fce03d07d3d95f50ea388983dc1e8039,0xcebc1faf2f048402dd47113,0xd3d021b0a101c84281e20ee7d43a8e337579,0x1795816df53222,0x2f2b7668102339222,0xbabc22c0670898070207222,0x5d50ea9752be5822609681155e8214eab751825e7614b7,0x675e04002d83f5d6e116049c03aaf410d755baf821e039],
[0x421957b08fbac007211c086007000210908c825807209388ed5e8220eab,0xc4364b2f1902d00e64b005782b8270126f68751c6767620878d10181ec8093,0x1856bba24b0fb8049813810e093013c96813957885cbda2ae8f3b,0x5fd13baabe4ece76405a049c301d4efd0,0x1753bcdc256128758024c24af1702d00e64b0fb80498139d98087049809e4b409c049d5e2172f68,0x5fe2fa980b025a0300a2,0x5d48f758ce3d600ae0a2,0x30639dd46723ee001,0x805826e13403384c4038103042419412c057,0x5d5125b098827dd693bb92f044a030f9a7bfc68e3594b7,0x2ed278ac6700b40a5,0x18563a95dbf3bd09a4f1a778ef09a2cf1428000178ed42e1a2ee7,0x10293d3c06810692fcf1c14a001,0xc2b1d4aedf9de827eafd19675f4eee1813c5abebf05df2094,0x67e21490a3050dd6003909ecef820613a04fcf1a7791967854eede7700e,0x81480632607cc04c677f3d279d806412efd0],
[0x5fe33ba8d204ddddb3d2000bba422a001,0x1930c69277e00676602a1e76097,0x2eaf0aa85480ce14f00e04242753bf776bb327a4f3b,0xbc9a0c809f781044dd5611888a844a7a719d85d46b00af19d,0x19303dd63380ab,0x30ad7634ef634b3c19354f01d460eb02b857a176057,0x5e56ecd01a041813e04e8d6845a272fd0,0x2efe0b20585d600570adcef820609f8d2cf0635b26a7810465ed1068,0xbaa2178eab0ad80e429ef3b09ec69e7954010243a8c2393c982bc088236eab811baae33b3c877cc919d5719d,0x175200f406e0408d2018c162039,0x19303dd6348063,0x20377523dd634817002a05b605c0ae,0x30ad76303f5d6eeab0b0c69e0d012801cbda0018f3b7a4d0527a8f6879dcf142e705788ebad5e770c0,0x33af76f83f42c80390aac300292ebe095bee1d6b3bc01c826601d28b75f047de76f3b066c061df31ac75c4459eff069,0x5dfc1790bb3ac00ae16a9df0425d5616701c8561e7614c8d3cf2825c0397b4003218009979dbd26828048751848a793414,0x1807c2f60c2036],
[0x1807c2f60c357f,0x5d4e1820bfc98a350063,0x2f997c20182378054,0x10908485e6e05a0c404840ce11e00e3cf232eef7,0xbe66230fef7554f543113e076c02e9dee1248cbbb327aa060,0x1807c5c2afcfee0c1021016f263,0xbe55e6e1910c73c05fdeeaa9ea862dedf3ad02a06167c0ed805d46f016e060,0x5d80ecd9e5c42a4c905705d00d9eb13c005d3d2e2a8057,0x2f4a02d065e17cea705d49900a925a05d00d9eb13c0,0x19e63b55d4c094,0x31a97eebf140af27401c85fe23c19d839bb9de96f4b,0x6352fdd785d48030511e786bd8df4af4b,0x1851068c0a81a07bb3a9e79b3b678ed48030b11e,0x1793490e73d1ae759bf82789104,0x32510d4c1823200ba7dc3ace1fceed,0x64d710a05d3aae7e418885bc9941560608de3d2c0c13a8],
[0x63341af7bb3a9e21e0ba755816a79c18b85bc9941571a0,0x5d6d3cf01d3bb9d531ae7b7be064cf005,0xce824ba1af9dc021e176fb80cbc9a9deeef7033472831cefb860800e76efc50dac975d4d26c04a0181ddb3a8,0x1885ba940b53b90d1bbb40b53b6a900645fc1164814462dd70fa5,0x177f06ec37106092e86ca21e1ac753069a770087776c2edf7019a8c8cf59e60eab030019a39419477dc3040073b7,0x5e671198d7834810813075f3c89fbf3d7,0x17604002796f2f787baf811a0cf01cc43810f066,0x102904d9fbcf5604b021c1e20f4,0x67b10c28de836c0733e10468362a72f32,0x34130e5071c3880390e0c9b81a4ee0936823419e039,0x42673d9,0x40a53da,0xbba9d890c4,0x21420eb074c3a0f72,0x5d773d90e80348120064,0xbcae7b41d306f459412c064],
[0x2f869f1036c1c2096,0x62341e20ef8771ee41d9069037a2ca096,0xbcce7b81d004246c003f271,0x176046c5df4f0a,0xcf621851bd0eb3d627ba039,0x307506ad6003d60390f446c83b326d,0xbaedd9a133803034812014e,0x5e561367ef03ea4ea0e4,0x5f0cec4862036c1c8151,0x311a0fd07dc3e8019095034a4ea0e4,0x18da4f703e8fce0f4077202c1c180b4f8e0160a57efcf7a3673d7,0xc47e3621f77e707ae7e6ea389602421a33e475f3d49d98064,0x19ec3baa36aed90fd078a02c1ca9f9cf867c958109cbb32367252,0x34f410300e44060391003c8c3fafce0f8879602c1cd9f9bc3e0cceb404843467c8039,0x40a4fd67d48210002eaa,0xbae6054ef477d025800c019],
[0x60c712001bbbd23ee001,0x100b084841e20c09ccf96502096,0x5e2725b10603ce7ce1c10768325d7d0c50aa49de7cced6753c1ade77276,0xc18e7d0ef402d821012d04a,0x2ed201884da7d20fc06a83e41ec019,0xbc6a36ced5107d5c1e3b3e70e248bc1ef11d8d08878002f1d7bf4c04436ee7,0x636f000047497c38e0ed01ccf1e454019,0x5e351b676ac6e20ca09907803b4192ea30ad44740baebe7bfbae1df2094,0x33f1113889044203910c41d9fd4215079d5c1e3b06504ccf9c39a0ed917bafc0af1a1,0x2052018813c098f9810603cc3b808402b82b1d92fb9,0x2ff189046e44240a802a077e78f3ea,0x183643181e60a8940815c12c064,0x2eaf11988c045b3eb10a83cc150f8f0f282100ae096,0xbc4e057064079cfb43e80c902bc3142bb0578e582b00af3ec835bc0820a001,0x409eed28153bd0216096,0xbddc26ceb99f783aa7dd3ed06484202b4f5d94c83fc0ae10811e0420156108],
[0x1795816e00008e07981382100990fb83fdd4eec9,0x177f090847e05711cc1d9fd40f302b83aa7831ad9f687f419326a755d0041feeab,0x19fc3ac8472039116bcb04313f779640dc400f20064c1c9d690c5755c15e7eceb2811baca7eb3f47e38420168ede,0x1027bb4a18ceb3,0x101bbae618c24b8498181df4060,0x5eef0d375908fe0e40eaa024fdde58f2ca01c1ca842108755bcb1d64fa6a0141c849d0729fcbc82044039,0xc1be25a03a12100e4467037113be3608328b79041b81ceebe101cd99d7c15a8113a8df4cf9c77cbf062e93fb,0x5dfc2541288420491121759091407223679d88aa0af5517b44f501333f779dc300413022064c15e30ef028603da225d25a,0x64f6ea57b581b5db327a75a3b2601600a,0xc9f24f4ed7,0x34f412e80e44b4f2393d3a8c120eb4,0x40a5405,0x18383b35e0a039,0x20f1133098c03ef72,0xbcadd89006,0xc1c237e10e],
[0x60e1406,0x201613909bc4d8f72,0xbaa24fd1af136007df5d1b093e852c03f55d,0x680e16383b8438222039,0x2f1393f3d944def460423d1a15414b83580e6af227b,0x64f826602d3d61d7e054,0x1a098a0407227e06a89e1e46275134d5f9e7aebf,0x1891d0144c73fd,0x17f400f409805b782899a0f1222,0x20f10800a2803e2877b909a60f0090,0x19e640180a80f4,0xca0e0ccf0a14803c5ead282,0x65070617533c2a508160,0xbc500a829602a0a4e14326e7be8211fdcf0a,0x102903e8099051137807e7fa10e,0x2f26779c3241202720484ff9f51312],
[0x1831015053e29c81682400a82758b2cff80a8fa8,0x312302d858c06208e,0x6246eb70473d1a7fa2a5,0x2f267a7c7060f0ed8048402df50054,0x183101685562a800fc9b812005483c3b62444fa8,0x193dbf9c0db077152843a7fe27b088baf9e45222,0xc9edd4b0771540a7246f01613f428610801f7a3402c4b4fdfac1d5e45620f1,0x175b03e9db31227b2c66c120f0a,0x178441e5e7a2ab01c8a29e7a281ac247a1e1f27a12e80e421afc415bbcf5d4d280,0x2f0882dd02452cee09463b8217e03983d3c8a50d124,0xc18857a2ba15a40b5e7a2ae7660a89d4c29901c8a35e7a284832bb623d0ecc787bea1d9900b13000e4220054,0x813c063287,0x17f88132373265,0x5d5e2c6161819218f265,0x1891d028158057,0x2ff1752bbd00c1125],
[0xbabc59e2cc0324f940c1125,0x67f02cc161c02de8cea300fbd602b4f467ce00e63b13ec00fbcda804001,0x619405b83d8b3df1af3dab0824251afe2a10baf80c011406abad1f1e039,0x358516c00e45ab18a1690b25d4602779ed585d9809082b0211fc4f0a03004501aaea3,0x615816902dcfbe196054,0x6b0a2de925042232eebe,0x17ccbfca81906616f0181e14f810b6502e0acea3,0x638603917240760cc2e10303b8021110f7783e05d7d0e9,0x1a068150520f64,0x328e83305bdd7cf8f149c51c5d50738120065dcc094,0xca39e7b0318d43b3052d14776f3d8ddcc094,0x61442f002a0bb617cea677d3d5a0631a87660a6681c054,0xbc99de6f97853016824005a0904711d4c11d163015053e0967c7ba99eaeea6,0x325117b3fac0b4ea60900169eac1209e204765102c902a0a8a3ee054,0xbada25f3fe,0x17933d3de8405b76a8211db006001b0169f602cf0420aadeba03908b3bdc5f8054087821021e108],
[0x63342ff85f016a3d00997a6018006c05a7d80b481082ae7ae80e4232ef7,0x5d6d3cf8660bf024cebe09300e682a2b77b780e6ac7563,0x5e111c579e8bfc234f3276c0151e992a61723bee1d4ed8ab20b601082ba02a3d7412711508fd03c108f56182bcf5efa10f796843c210f56,0x178450428122f0940c659d46edb08bbb3057a05479942bdd70ea7944825deaeef1,0x5dfc30b1843fade7a3027660be5d4c2f308d415ab080547a63ad42112a6173bbee1d4ed8ab20b6c1082c002a3d74126ecc88a848a81e084,0x204f79f42f4109078,0x18e305d5de9016,0x5fe0314188c988109078,0x619b28a751c9d20f0019,0x17543b4a19f0ce02d3ec9d46f6402d000403205a,0x5d4e05a18e816863528f893c1e2822eab,0xba91dc2ef4027816824c084,0x615aed57960c6804ef2079041a2532f2002d0c8c2100198e3bc80032ea3,0x20370c0d0280b4019,0x635205a188d059dfeeb275580046520190423d902f7412,0x2f1aa110c500b4eeb7903cb0308ea385cba8dd6507289441f5d6504a],
[0xbd2821032f1960c9a51f1277960c8062e05a013cfe5e4107283441c9e04f20,0xd0600b50419d9d045e593d179641cde58097,0x310d867bc640b4f2c0948c75f641870843a8e2513b1094c689ec9419,0x2ea779b84a467000619abc040b50419d9c10c640ecca08c10c2113d1,0x2f777f24fbc0b53ee084021df8ef2c02bca4238e097,0xd06a8441297594a44230ede08444a2174108000bb38210f64,0x177f042068205a19f3dd821005a9f744c010eeb204cbd75e58057,0xbdde39ceb219f41c866b4047d93c81e9303775941a20e4eab79004a60e51a68108421f35345,0x18990606524eb21a0c60a0e4006197beca847072751ca460d1057751baca046eb28944f20210ede9233ac8032ede,0x5dfc1081a5001868ef017590d120e433ba023ff9d640061993ec9e40f4989dc1c9d6a1088344a660aef20,0xc18c266eb677a3c18174064,0x5d4912f,0x100b0d4c6a012d756034de0c0ba,0x178d3bf224c039073846a836faea123a8c1740a575a0192010039,0xc026838f241a9846a84b13393bbcda2760018e7c72de76001,0x67e235c01c8d65e30eac7f500e41ce35608d3c3def0fae7e43eb8175293],
[0x17bbc1b1daa0ba0c83eaa83b294a0e815c174fec00184a4072ecb,0x178f005823436287abfaa3040baa0f507652913494a82e9fd8003,0xca5a26b07c05d02746a129b7b88476862eff00084a5f58129774ceb1de3419,0x1763ca5e8491829c14a7006d41f0c9d0c400d18f094816012ef63,0x17a504a46d61291b442f81740391ab50927053827b884765380367833aae862006,0x2f997a7c49a1a129889a00e4174ed7,0x600e0391b8c2f817543294c44d1d47298,0x1a103a9026a1329afbafe39f0c0,0x2eb6a1004a5d4743f89850fc25205793200180b0ecc,0x1a100d8825ef4c0094a7409cf4c02b84b00ae06c08444b821000c02b8de86ee084097d0ce26d0bb,0x5d6d41c7923afa86013201c84982472987bfbba63a0ef1,0x5d80ecd9e580e46e21291b5c1346b30370948049e58efa79004a409cf2c094845e8a010879d8169e761290cbc45625d0d402b84a604638076f481421000104cbdfc0aefbe,0x17a50e0c6fb0be1ba0db86ca12f1afbac9fa4f4c94e8139e981177a6015c2580570cd015c0d81088970420018057,0xbc9a84d00a8130288282060,0x177f0504713434a13c0280c0141,0x2f2689bc029f920ab],
[0x177f02ac71f29e03002ae0150e9,0x306f7f4818014a38fa14468e1a30d1759c74a53f1d1,0x181d0e563b40a51c93ad47192a18d1ca4e1a32a0,0x306f76fbd09d6e0608053ace1030867700181d55065,0xc0e8736f1875d3e5610d00a9503acdd991d4,0x62710d6,0x3429,0x175b863474810e,0x40a43a781ac35874342a,0x306379f4359eb142b,0x40a40401d23b1011cf58,0x17f8bb1011cea3,0xc18c74efa97ac0ecc76010e,0x805876c3ad1d504b622ef58,0x5d6cf8589e3c9285815006a855810e0d5,0xbb480b70d602d85641ab2a2],
[0xbae6546054,0x5d5004f02dc358784054,0x2f1a89bca9dd5cf0f7963ff83892b60ae00e685b43e1e28efc778eaa043baa9e1eea3,0x5dfb1489f485642a72a8,0x1837bb7c11c0ea06a8eb65480390afc351df41c7a1684f80023cb0033ed1eaefe1,0x10ccbfa21ae08e06a8ec1f6af207963a8e1733f6,0x1804c1901aa3b60a8451825b42f0e54ad82cafa0a1f443254542e1e8cadc2c4039,0x5e940061ea0f3879129e95383547721508a30535df513f7e7073656c14a01cbcc1ec143e,0xbaa1da507f094874e04d140,0x60d911401387582a704a,0x5e9416b1ee854c7b508501384a43b31e9,0x5fe213386b02400c0064,0x175cbea415607f,0x17578f987c743506982ac120060,0xbc99fad07f1f1d0dc7b51491a8001a5521df7c08e242d14367d6054e1b10d8,0x5d48ea98ea8f9a55514901386286a61e20a985b80fef0d03f8019f012a5],
[0xc0e87de1531f642147d34371f04aaa29312a1ab001a5521e57c08e302a6168,0x2f1a7c90182110fd39533b600721eb01ccaadd54ea3759bdf82111d1,0xbc6a228eb51eec32e10958086ac74a3ad2760303c3e09524e,0x34381fc00187eb1da8443ad47c12a180b4ab03e20399558019edf081,0x68351378fc42221112aea204ab43ef1a7a1c84f81560ab7d6021c108064,0x61b219f0cfc50411c0ab9573ac8338f3b,0x30090d1068a0c83e60a802ac2a12aea1287ea58413e00085c41581718df4aa28804018e585c42ee001,0x1a2890101563fe94f47e21110881f4854015615095749628812ad0fec69e88213e,0x18654ac07fcf7e075410df6c3f58edc4cc6b313fa31880e56c14479dbaa873639581744f655f0c876b3d89e80039,0xc365d5343b200bff9d640061e8d0e9e5913b8394f2a0af3f6,0xc026178fe32023ad47deeb57db0f523b6ea3819c4cc6b8ebe1034ad82f4f7ea1f3c35efd4428e6001a85c40d89f3cc0180ede,0xc0e882000620550f080ef7e075410df6c3fb75a8fc9d6a1470030f5e28c14775a800e26635f89f82126f220995b0511e76eaa1cf0e61efd43e,0xc18e5621a8844860df1b154,0xc18e5620e8844be362a8094,0x201620c90580c801c753860dd4712a,0x2f779d3bace014060063cfc80af0daa29021df68f56],
[0x18db80d01d01a520c860e4ac02776f0190128ef1,0xbbf884441f9ce01808380600c1c029d670da759c97e1b5452,0x186dc59811d08979ebe39d4d386,0x1866bb6c0732b2,0x185110ac0a84287bb4185e16039,0xc1b2546027,0x301002781321ac039,0x5e94434218819222e027,0x619aea6758bcedd4c019,0x61b71660474225f8943d,0x30a221e8150874f76785bac5f1e057,0x435c1ab027cae1d4b093,0x203176906c67d20d5,0xc511ddd13795990e88631dc845460a07805720b450dffeeaa2235110886ee7,0xcad1d4b2b87f040f2572064,0x6288eee89b801a2ea42b0c4c77211729520c800e2eaeeb8a2800e8a6094],
[0x5e3c016a22913089305e79e4acc88043700345d485c1898843aba11602794a90728a811a,0x2ff18ee860c002ece,0x306c8700151fd8058,0xbabc8b04558ef0150306fec,0x301076947748aa06021a009ddbcece,0xbb1e1c04580c4809c10e058,0x8005d5e46122f47788b606021b8625d5c087,0x30db7afcb0c0b519021ebcf6574f7f75c3f040c92b5,0x1a0c5059db642b80bbdc5d98f1d02c3ae2564fd0,0x192891a80a8467780816a3204400843b6c85cf3d80bbdc688cf1d,0x5eeeea47633b540c01b47a6061a0153ce75982ac31810b,0x32b479f4ae216e1890858004156fac,0x688e4732384179e790b70c4bda4216f4c0c3402a378eb3,0x34490304b11ed20ea7f601828912bc0c7821dd673d60438451ed2eb308d0354108ecb043860dd970da,0xbaa1ebf2c704c81808b011a0c901508560ea963021c2532bd01cc36a58a11a7abbe30234f12,0x2efe23e11e5f7406096201808b611a0c910b9ed20ea7f604683070daa244af1d9618f043bace7ac0877b48451ed2060],
[0x17bbba91dd12c00ca83a88f31f82384afc321454870846a24b2be1b1452c0071a020fbacc10e1807b4bacc1080277c0809e11903c001c0f004f0da,0x628805ba254b208f84737e9c5d48d4060230cafe88b1dc845000e3052e394a90880072d47abbbae8a602778f019004ef12,0xd11c90a4827dd4b0032a0ea23fc7e08ed20608d11b40c046495f914a57e003a2a3ab80070e108d449657c365013bb2c1ce0038d01095d660037b48601ed2060,0xbae407aec6018815c04e057,0x2ff17aa06dc062001,0x2ff17d4815c04f018,0x402c491247122c0ce01c000baac04e057,0x18653c328971a5245cd16322eb57663c09d7004e7bfc061ebd058,0x31b77aa03a1e3b2c1,0x18653c328971a5a26015dd6aee082bbee1d54f5776f015dd4efa5,0x2ea892d9246898eaa9e486e80ae1ba02b86ea39744d753bb79ebc054,0x17a5015c94000624e926892eec8753c694929402a26015defcee09a2bc09d4cf30,0x19e640180a80f4,0x1941bcf5e0d2bd2533eac0c9282,0x6506ea695d4b56508160,0x178a0150958054254846803f26e830c471d4d2d5],
[0xc7182d2ef475304a406c019,0x31c60b4bbd1ee2039,0xbfc096a4b2033cf95e16129,0x1a06815094c019,0xca39e7b130259460c952fb804b015dd704bb7abc401ec9058,0x681b2c5,0x651c19e79ebdc5eac4b58c192b237609678e9305eaf43d,0x30a2262015097d0be02a067a3d0f710843d58971183257c7263eef1d,0x20370c0d028252019,0x6194f849c13c800a8f0a02a3f00994019094bd91f36ee7,0x30ca7c24e0a4a8f8f76f42bc07343d,0x2ea875e5089e0cebe7533ad20baf7f8253d92592f64,0x67e24d301c93402524cd7bb4e09e40f717853a99d7d193,0xcb29f52019,0x406f2ca85ebdc49b2019,0x1a2742f4252063],
[0x5fe04df26e4989ee2063,0x2f2675b496619c05426e44ac7540ab88e015035404e02a06b6202eb886fc401dcef57,0x1a2b815075b4567b8c1b80a81aa02a3cc28aafe1,0x1a2b937c3812cc7b8bf121a404e7534e7e8b12c1,0xc2889d605427401509caf7602a13880a83b99664471f890d20d50139d4d39f,0x1813bb55f90f06052c080252ee7,0xc09ddab29b052c0802532c1,0x5fe012927a04a49e2f76a1fca6c14a0a5,0x5f32f847b8849c36c054,0xcb3a59a4faa3a070dee2054,0x344e85e83542521b6,0x6594fa9,0x203796542f4252503,0x5fe050628049881aa129,0x18a64b5aaca50002a13ea05d10ea2e13c4622f3002d06c036745b02a40801aaee7,0x601f45d78584a435aea7],
[0x314c96b137c380effa2e13d033cf300e0018c0a81b3796c0801ab2c1,0x300fa2ebfb82531d0,0x68ca515289143ca18f76ab294240a84fd2713f1407310ea2e13dc62e19e7980168360063,0xbae6546054,0x5d720400473bb838451b,0x619a4310dfd19838af067cd883e8bc036093bc760241347533ac5d4cf9b28f3dc4032fc5,0xc9aca0005427d517dd4cfca776842240f274245c77e11afe1,0x652d0ce28344ac8681cb7768721e0d475109517891d46109b81528cf001a3004a5e96eb1,0x34682939490a42f7628493f5d4d0d221b86fe3c0fe00de3c1a53947510ad179d62f1d24a5184274054,0x68af17b812bab9ee2f8f776c9d024f1e1000ba99eaeee7,0xbc99d6cef386745ec0a81787f04ae9ddb02e801be300a9390,0x341a7c24e3a274eae7c7ba9a11d486776bc35dccf12,0x185114cc0a853002a14b5eed02576dbd9a1b8f71a23409611cfc5,0x6752f240948730367301,0x18a73a95f901d17cd886de3a01929cc4a20941cc02a07320941d1094c1c9f8aee0,0x5da52b176a86cc1aa006],
[0x178d3c6c11cebc28f110e20e53f7960749eac1cf0ea478a044039,0x2ed2018bea40b00d5,0x5e352d6753009dd4cf9b7554a71dda0392a2c1ce930ee7,0x2ed278a87540620360f007743b41d7,0x176944bc33c1cc,0x17693e15de80d5,0x1a3486cdd624460f183d87781f20f784d41ec2ea10f07b03d2edd07b06741ec1e60a003bc366f8e2a8878ca9c13500c952c12804e,0x1754c191f001f8,0x1018bb49f52058,0x2eb67773e11d4afb01df8c8c0b41fb2ad0150aaeeb12a294fc3ea53902703d9d980360843bfc253345,0x5d6d14e7adbf1078b11c02a08043fc55a02a155e0e6ee7,0x629c00629694848932d11e4082840f0b41930bb444346c10251ae8d41430791580aba55496b9520a8409929e006400d005,0x636f2b802dc1043a4eaa,0xbada4b6fb00d9bec07960f60f90ca49944bb02d07ec09c19d753d1da040fe1,0x5e7d45d02dbc2e2741b3,0xc6a5dda52428794300a84e82264b4479c05486088283a2f061963dc499a05425f08902520c602d51ac0a849a24b81528d414680095b0ad2eb804cbd5cacd4770948065e96f0d],
[0xbc6a5acf7da36bbe65b12b5,0x1a3486cc06cf74a18130682b46e7d03a8c114f0d00341f5d6b576,0xbada29cf0b01b3c2dd992ba100baaa202094,0x629c512275813889f2d10d206840244d0262045c44f46c0cc12740181a382705241ea578a3c4b5cae4fb904cbee439d005,0x31a979694cca2b3c37c13bb4348eed8c13cb45e0ecc08bba8c18c05a796868e182eff800bad65a518e,0x17a515f8af656f2b1bdd800c53629514609dc04e2294b447ae1a400306903430b41990bcc9ac4c708b88aa8d8198a35869894600c0d341382980f8,0x329686704a678c060,0x63345847bb009c25205a,0x30dd9e7bbd635c18c,0x68deeb68a7cb90b093f295482e9d661b62c53a8e5b2060,0x31c30db1635e032e42c3cb900c00270304aa41752e4,0x310d779c33a38818c02a0f8c25205a0dcbe041572da753c93c06d364,0x2f77a38d21e02efca08444c006c1b9003507c3272f201b3f968e0fd0,0x319a2cb00d8b26f7685b863233efb01f480d9f94108094d05806c1b97c080da11c060,0x621b14f77d964c00c58d97994c0a4e45e96d8fb00a821984a0da240e2f6118453442ceed0d4c0482a4054a33d1625cb1e375c4a41e97472,0x1a0c3becb2d0ea96e1184426efb8f041044210941b5c4c1df62338a68835d6308e77dc0482aaea6a3cd222952063a54bbb6521486],
[0x17544531f7e05a9363a98a66f0b0274095d5d11c7c7c09611ceb8776c0a211af12,0x177f1688b3e0362ce3c05df6599003164000cf5b29b14aa1d52dc2324b6c7e50177e541044210941b7481c5f313077d88da29a20d77686b1d6308e77dc0482b0054,0xce8235cfc97983b8240d065,0x181d16a20c108605d4f824bf1d4,0x2f99965bda4210060956867817405786a82add661b3,0x63860ab2d73dda16e0ab7b484200c12ad0cf02ea378039,0xc53a2a0099a144b75eb12ab8e93df82111d1,0x303a2da3dda2a009975a961e5432dd8f24aadedf081,0x5f33118a4486ccb691502d74071fa73f9a31cb746e2ebe77b96a1d670817bf018255f1d1,0xc70c00c5ba780d2243665b78a816c400c59088640723a610875ad18e5ba3747853bdcb572a0,0x1752016c07b2a3,0x87780a4eb979c8755d6eef7,0x2fb10f0baf017541f055d02c31809402d3accb860600fc018211e5c087081801fe060,0x306c7a151c63f00840c904a5e992c277bbf943c805a,0xc5e409f471825826431822e825874612808411e04a431818c7dc063021c18c0af3a98156f80055bdc40a818c,0x619aea402d08ac3d3092115cb780b12de0303ce013222b07508ade98ef7],
[0x175b4335ed2f4c094cf3a5bc054,0xc3348e022576ed1ea3d623f10e031a3ca00c02704140d816107d9748b9e04e2e60138b9222804c85d039c5c6,0x64d6f38785cc0a23903d75c3f19f8d00d,0xbada8d20609814c080b422b17e07a5edf09078f0180002f12,0xc9ac4565ae02d1659fa8fd476e91cc44a04e79c0ff80b4222a3d013a8f633e02d0bfc48405a0630319fa800679c05dc0b41af05581b02c805a02d4240bb6fc62ec0005f8c05a848019206022b04b8738128fc6,0x177f1778baaf762d896663d6476112bb7480e222a3d47ac688302122887018d1e500601382ee1b208281b02ce0fe,0x18364244b812567b7c476090f32,0x5d6cfb10f53addfde0a58478294b86fc98c102e9dee1e77f7bcec0b0eb5,0x65beebc85d97180c125e052bcec14b022118818222aef795bbc280ae0947c0979dffc5e475ac10c090eb5,0x65befdd7e4831dfdef0a7cd8161d46fc4,0x60d947c2e4bcf6acd04179e8469e652077a64105f5c08711bbee00725ed77fc545e7aeb801c8791ddb065,0x68fcea48f3173dee947d1bbba8e8dceff04500180b0fa07ff0162170f7e86a4b981d4eb57963df80aeeb5,0x65beeb675bc6b9d66057a290160318fc4,0xc5e691504b04c818048104b030425010824b094bace75a10e03005c207af8002740f5ee2fef,0x5d6d47e875018c4745f9a5c1749e7a063001818047b4b8820bf200c10941bd093a40eef72fb3acdf021737e28161dda23a7533bb4252fef,0x1a3f3cc4baa4820bebcc690037d128d22c16806c0bb0404bf85f37988024be023404c803c39c5ea],
[0x60deef201d5024ae4f5676dbe6de5aea3818ba99df2f630ec4b60003069,0xbada1791e62edca7dd6a1ada3c3dd1dff47d1c03a8c60aea3a373ad436aeff0454a95df200676f481400cfbe,0x5e4cfbf115cee660511c81ed265eaf18b,0x5d6d10b78598200b4f5b0303f15db65788aaba9a536ea6100c9b205118b,0xc42de625de00316e8b4459f0033cc401257e2bd92142fafd1003102827613ba400e0c00c3471858c204a948b00303003761b882705e420860b7dc981606000995c980a9180997dc825c39d481,0x5dfc60e2ffd208bc25bd2d2bcc4b024880bebcc482613ba400e1869a30e12bd22c1801be05a01b02f8107,0x1813baf009eeb70303aae21e0d677bc6440660577703acddfeef78e53e962a8057,0x303a30a3b21d4ef958433aac0c140f77bc6461eef027703acddfe057,0x18e352100ae1d1969d20c09c094,0x31c6a424b4e91b57f,0xbfc0c3a61a033807289a1d1969892448c063,0xbb1deeaee575b80d9f6b49a8a903640af08208440903a2039,0x194b3bbde1c04377e85e03a2006a4d454a042ea77c73bec128036,0x1a3418983a262397087440aefd701c874400c249936454806d520,0xbb4807b48402d80d84921d1027094821150b,0x2f1a786404dd6eeb5311be09dfe24c79dbad1d54204a4800e65e808ca4d80e41b2f30a478744c5804e9e9bbfc49948e802893e2a8ea3],
[0x406eea578acb81d622490270676922ef1,0xc09e0261d130d0745d550c0126001a934ed67e2d1a9dda0d9798015dd54ede319472dd4ef5e82c5271de2ede,0x5e34f0c809badcc3a1d10273dd25a624c12642e0330eb506b0018347492047d26de610e2003523ddad3d383ebd9c0af24e,0xbd2800c63831a98be5c2eb531498803a31127b3ba8c02525e0e8845e1701987b0bd8434d492049526dd46f30798438800d48f,0x310d779bbbe26a03112ac711ecc62600302a004800687c0359dda06006bc5483731ec03001e23a8f9c01b4e6006cee98573e3a15cf8e,0x5eeef757523ff44aa10896e3f5e89e0397b343e01ad02e8e53d980deeed0dcbcd1d56fef7b33b800b1276a38025e5a4ede,0xc0e8c8203631f4b844ab0e97b318a42112dc0033f5e89e02401cbd9a1f0f2d030036a05d1ca7b301bddda1b98f601800f0036755bfbdeccee0,0xcb7dd790bb02701824bc0a579d82960442310304455def2b7785015e00af6f031bad40af0d49730961d6b13f7558018132eb5,0x1763bdd5d48ffda5c80565cf2e70093aae25c00384b00301871ad06b425800606c84b015c12b4aa8713ef61c4fa68fc815c18000612c0019e6108e003191e11ceaa,0x5e1003475e52e5efc64101cbcc001200631c009de76f408c03cee7a800f85c030dd6a0d675ac259efc0dda490262954ea3a1698500e50e288e896de1aeb580c3c35df320501cc015f7cf0d02bc014128ef9,0x5dfc64d3254b86972006322015c01263b00acb9e1512e70093aae25c00f02b800e12c00c061c6b4001096003038212c00303642580ae09ba553cc0c2e0728713ef61c4fa6,0x32e87aa00d1e66f6587189aa02c1307ac0295fbf3de07880e5ea50bf,0xbc7e000034974c38df9c267787bc3dd471ed1323a8dea5008,0xc7e807af860a2c0f8108fce139cf844e158109cc2fc2a3581,0x65d465901c9958072653791c38c4d40847e7099de1eeb47ac47b44c8039,0x101a010c0800347cc0469f0ef62],
[0x17f9cfa2372282019d24c4ff3ea,0xc2ac0810c613e3eaa236279,0x10008178cca66232fcfac4f80337d53e1c072279,0x1913bc426b8f9608448bccbf366a4a48bcca6f2c975c7c40721578f80326222f1c76d0005e5800083ec6e803e0000320001e38ede,0x5e9cec6976032620740300002729280c97a647c68431f0064ba8ddb42617c8440e93af9075f0a14192ebe,0x178fbb7c26d158abe199407322f9178271d7c2768f91959e1e11a0ad0325d68261751c98ddbd3fb,0x303f33899b800066b890842245e6689b3440e80600004e3a8c4ed4949179971e592eb8a5c170192eb476d0985f21103,0x18a9c6d23e609080407d807200a,0x1976851606a039,0x18acbc3828b02c7dbc44ccf4090,0x5df013301b8516154148,0xc1d43f21f934019f407267783507ce3f719b,0x3153814c7ce3da67775a0295d7e0a582fc9c4014039,0x5e3eebc0a2bcbc4d5495052bbc014af25,0x183a87e43f203934480e4d0d06a0f989aa3da6837fd8295d7f495,0x19744f72ace0840983f38382fdf01cbc89fbf3d7],
[0xbc7e3632a6067d0bc388ebe14749f5e41066,0x692d05b067bd5838e09607884201e20f4,0x19773b641b6fce06c04b685e1ca7518a46a72f32,0xd188d3069534900e4d1ef23ab3bf3819f28d9530735d7c28e,0x5d7726f,0x5e57270,0xc4e00630c4,0x21423521a84d3cf72,0x2f3303846d208869e97881903ecea3,0x1977bb8a06a039,0x315a0f83d1e192fb7350baf8d5a29a,0x1977c30e154148,0x21f07e64bc1d7a1f08ded6183f8039,0x189c4144d481ff,0xc1d4d726b63599ac00726aa8d947ecd4eea3,0x175dcf643a0090],
[0x1795cf683a6090,0x21360f804da7c41d6,0x10a10400d8a6c235fbdc83b2090,0x32e801ec6d1eca20535f80e4d540d21354f8c3b8ea333b80e44053de7a93d883ed0bf,0xd259dc503535699e9ec51f7,0xbbe218603709b0a7412d165,0x2ed48903d1e19203936100e4d61569ab4ba8c540f530efba8ccfaea314a3a8dea46d10321b380c829a,0xd25a1866b306f3d58d0003904b00e5d920f1,0x19773b641b603907080e41c31fb0f13af85472720a8bb32367252,0xd188db46d736a00e4d96f2301c9b200726bc06955a6ad2ea314bba8dea61e57519a0dd7c294,0xbaee29149e,0xbcadd4b0c4,0xc4e006f0c4,0x42846e63719b80032208,0x2ebb75dc0a5eca6e034f00e693f271,0x327c37180e454cf0a],
[0x2ea87f384cded71bd3520a99d460d50a44f743fe039,0x183a8354de403937780e4dd91b23749a9dd4749f,0x84cc0e01338a43c14dc014e,0x32ef01bc7d00726e3,0x65df03577103e8dcc14e,0x21f0978010e188039,0x10a11c04dfc6fb37c3dc80726e9,0x179981c205304437c3a8cd54eb4136bafcdd8ed703cbad025aeb4,0x5d801f002dd2acdf6ed7136bbc0ddef25,0x10f83f325e0ebd0f846f5d466b677809b5ff626a06abad03f8f0a,0xbaa1fce13383b89a8e026b975a47f221c6f292903542901480a4052c2900f40ff80e43fe148,0x30753881c3407270a01c9c1e36426a3823a8cd78ffb136bafcdeaed7,0x5d760708a43c1601614e,0x179587c23e900b,0x10f84bc00870c4,0x850820071c38c9c59ee500b],
[0xc6d223304438b09a8d7eebe7ac007df9c1e888747b403f271,0x188fc6c44d47191353de1d690160f5c43814af0a,0x32ee81f1c70d8aeb4a0d80e6b001510a454e67bb252,0x183a84002000d539400e4e4a03939146c84d471f1351b21de11e480b07c621d0d1,0x84cc08613376684cde0a716ab387d014a14e,0xcbb426d1f438c80e41c8eec0fb82945520f1,0x426c1f07754f881b60e401c87e8552151,0x311a0801cd0e6272e7b91c7eace0e477607f414a2a9,0x32e888cc110e5cf0a39100e4e0eea3365ba8cd1eea3329bad27c6ef01003ad0d0cf0a078cbd6142fdfa5600e425b2f5,0x2f1f8d889a8e62f0a39280e4e1558875a0a2dd466567ee080dd6868975a0a21dae0f17b13ad00c8eb4,0x32ee81f1cd1d466da7519a62b10ea3096baf8cb2ebf1033bc0510ebe0a8bad029153997ad2b1d7c148,0x1a311d0007273d01c9cea9747377851cac0727137519b75d4669bac43ad0516ef032e417c412eb43463bc0510ea3,0x19fc3ac9de02ac7780325dae01fa11bfee3b00ac80452864f0eb4,0x309875cc34dd65208ac4baf8558ebe064bf702110fd,0x183abcdc07274901c9d182901398350035d64ed70753afc558ef0064c17c210fdc,0x5df0fd67cc0421df426a10602b1f72211],
[0x18fac318570f0f107825800c019,0x1a5146e4576f56135084812c001,0xc3d0eaa7523a7cfac2102b894689a842a096,0x187d3af1f2c74f10b88504d40f308d3c28d1f4a47854316b1421893bd28e7cced68e841ae72756a,0x2ff39f43b3c0b62be77d086c12d04a,0x2fcd01884da1d80fc07c835443c2c100083d8434019,0x179d46d9d82752794be3694af207ffbc28d2522f07bc0dc442ebe15abb78ec2f7f0843d5defcfacac58064ebd00d,0x34a680000e80ba1088329a5608022404b3c7a454019,0x179d46d9d8226a8dc5295d7d06e8f95291d6815a81b889de142b57ce3be5d70ef9,0x19089da8ece76401c9d6e2427588fdc6e294af207e7c1b8234f0a34dd291daf58a1153c2856a039,0x187d3bb9e54f9601c8874e9e108079c7c8d9709901c997dd7d0c5116bbc20471d88df00e64f2ece89cc1ae72756a,0x34a275b00e815005414d0005d92096,0x2ff309b3b8a94e6ce01cbb25d4c096,0xbd20098f2a09b4bda6447557c6d32e0ca2c78f91b50cc542101c88c1d682c487989a9eae0643bb4fecee6001,0x34a277102a1f1e6d7820025a2733ea,0x182acbb23714cb75f47f6132faa01c9995d4615a01c88cddae2c48493b780b0ecc0323d880b14ae],
[0x642277f3be1de4072770890ba8ceb01088dc532e0ca2c775f47f63e46dd84c80e4cd0f0a11b3afc588039,0xc3ea056f5c11188800720f3a6f9cba95f0c57ae88e60ae0010844fd61d73f50563dfe34506b08408442110e4,0x1027bf3618d04b16680e4478096,0x182ac34dfe810897bbac81fe108768c1b69bf4af0ad00cdeba23f79dbf1c5940573c43bb0456108,0x2ef879f4002af80f307fc7f82347311210b29e3cec9,0x17fa9e38f161083c2c485d6403907984225eeeb207f8421da306d788d37ce6f4af04380cdeba24579dbf1c594057,0xc3e9eb81083c280e4ee00393add2c4e8c03939d3e40cd6f2c75a43163e0248888be4000315b05600027e80009c98000422ede,0x2f4e76304da12f4b27e702c5ea615a7d70b5a124f56,0x204f1073b4a18c2d982580e4496096,0x2eb67a2cbb0f35038a7b4be015c0390573ad1ea711b3cbd381d7c24e75f0b4e124f32,0x2f459761e2e2062b297c80000914b13a4bc70cdd0370ad00023e025180f3b684bcf907519e75e58f9075aba8c5a0eb4,0xbb4236c03a0841e39d7c77f75f1da9d7d0190244a2de6aebe157bea9dae73d75a19c5dae15a78509524e625e7784425efeef97b14919ec523c,0xbcb8f467a00001e522421083c880e4f040393b6c40c5652f9000012203c2afa589d300727437c819d1e58ebe78b47c04aef358818979f20ea3,0x32faa5a444e96600a,0x2ed0752cba6a19113,0x19751eb00727a9791be1dd69222],
[0xbc4e99af2aa5e01b696a0397c3c02dd474b3,0x17683ca9df806d797c576016f0a,0x65d47b51351ec9e1222f7dbcc0e016039,0x62b8f2aa5a444e96600a,0xce5e19311b7a9c66c5b8090,0x177c52da1540f1,0x2fcb3e09ef80727bb791bd4dea7222,0x34e175b81b41f4090,0xcbb63e8090,0x62341003e51f1dee4090,0xcbea9687c77519eedd687a975f8969ff60648043af845800a,0x5e3f4ab3e53a8cf6af0a3d63f704bb189,0xd188fa60393e852e8f9aea33e23ad0f70ebf3d7c17c4c0eb4,0x101d4bec11c232,0x1a5e88c811c232,0x1a5e88c8074232],
[0x1a5e88d4074232,0x20f13f11f7cfb87d9,0x197e00c600c7dc,0x197e4bf4fbe111,0x18db87b5e0a7e2,0x41e27ee3f59fa1ee47e5,0xc7fc11d03e11c3c2a97c039,0x197e4144fd14bf,0xd01e9830443f5c02299d4c0,0x34c2974d430fdcebe,0x179100e4ffa0393fd1fdcfe8f237c3bad0fe2039,0x197d41de236f4680b1fea14323704246c0f52fdfac188b25c40f1,0xc59e5d30e67dbbbe8ffaf9d77d3e220175847519eb1df4ead01cbe51f5aebe,0x18b3c560074fa175a426c252eb48d9bc8a50d124,0xc7bc0bc809403200e05a26a7a08b7ddd8fb777d2001d474c377d3e220160398961ebddf4033,0x179582ec06f006],
[0xd3dc06349e,0xbfa1e7d006,0x402c815409203c03212a,0x1a7b80c693c0d5,0xc1c2056f05,0xc1c23e8039,0x20f1410a079036f72,0x179583e8063006,0x183803ea5fa10e,0x60e1406,0x2016416a0a904ef72,0x330476cbdae35e82740d80e4fd0ebe93e852c1ab55d,0x197e00c5db2039,0x1789ba95db2f6b7b2a0a90240393f5c2a8296f6201ca0d807227b,0x327c410a054fdced7,0x682683c01ca0e41aa833791a0c104803940c00e4fe2eb4],
[0x5e574cd77103e901e14b,0x175e81c1d7b006,0x5fd007005dcbf502414b,0x20527acbcf9e0a815,0x8059096848422a109ee4818,0x69ef0517c3a06c1ab4bf,0x2f1379502ec0e14bc01d52d5f6ef8740f4020297174,0x5d50f2a02d81c298826a7c3bedd042eb4,0x179100e50ae26a42a2144470f23981be1df6e824,0xc7fe35e2387dbbad297c039,0x2f2b07d414504f4bf,0x5e26f2a07d53060880394153d8a99d4c0,0x5d50f2a762c325f0eebe416ba8c5c429a,0x3070021bb8a1540f1,0xbc510d286601ca18d0c085d791c575d68830,0x63ff1af751a175d462387851fd248a26a06abafa97cf0a],
[0x330476cc1dd0c08517dba115d467f777844390660f106abc882960840a583c6abb124,0x1a03d305ecaea343189a9090eb43fd3f71072ef0a605339ec4f0a,0xd30a988ea342b89a9096ea33fecbf9079189,0xd04d0f003943aa1c90def23751a1b1d4685a75f09a909ceb440055dd07eea3,0x1891d0144c71c0,0xbfa0098ecd78281504cd222,0x20f108022050fc01f7b901504d2090,0x1976c6fc4d8160,0x40a40fa02646fc4df1c0,0x2f2b02650184e4090,0xc46911a88a443bdc84ea090,0x17b681c0087006,0x624605b0384bf601614b,0x2f2b7ac816de0b00b,0x623489944b224dee500b,0x1754426a4fd044449a21e46ef7878540584f0fdf93e80e5e4414b00f83c6abb124],
[0x193dc9fa08889644547ee98b08400fbf384fc01f887096a6e93747b1052e0d6ea3,0x60df4ab44ca204416fb77c43b5e02c2819ff8975d68f56,0xd3d114a039451035513f4ba44e2241d4688481c439a502ed780b0a127fe260,0xbc4e99af2a92cd2f00754b5ac321f807285488d8a1dd467b2751c735e4426a0324a144580f1,0x18b3bcaa988ea344080e50aeec27a989a9df428a7519ed5e14f56,0x65d48ae85089a9156f23ac3221007285a7cf3d4c4d4efa146ba8cf70ea3,0x2f798df81505200f4,0x65ff38bac60a4dfbe8b4a633f7e5040f1,0x197f89aa71b3df14b3cc9f57284,0x330545d015116e039816bc2c4d4fcf7cf4f7c533065,0x18ae3caa0ee0397a32228072863850bd4de8c29c850ba8cf760f1ac188b25c40f1,0x5f8730614d3ab61fe090,0xbbe296d4a717100cc5b900b,0x5f870c97614be111a8667760b7dd85212805c59453eea33df4011e168c6174407c1208c3,0xbf0deb4ea6434bd585caec2a39bf105400543e0bb31fbef2286fca182c107a,0x2fcb466232518102d7613a9a5f089043600e45cb0b116fbb09e642df805c59454403914bc0e0f88ecc],
[0x6400ef386480e4476f0b751be79e06ee0078bc880a8f5202a4a182c107a,0xcc020f2ea67993e79fdcee07efbb31fbef2202a3d4a385124,0x330546a81511a4039816c631d470317cf3c0dfdd58c,0xd385d6e03a44b00e5e8c2a83e3852e39a22c,0x198041e447c22644cd31e4ea2ab7761f285bef56,0xc188200100019a3791b702d1353e791394c793a8ab9dd87cd,0x65f5077135236dd468c078553140728a201ca1d5d7d1b0401bafde8ceb415a4dc1d7c7d0a563af82973747efbd89fbf1727efcb8a5c4fdf,0xbada1340fa89141105beebf16fc9cc56f2fe,0xbf660f208446f00e515c039452a1e1df48067d70a2ead756b15d3a8cfa721201ca39c108ed7,0xbf660b70b646abe3d17524d7e7a02628eef07ab0af5dc0f0a75303c5dc14c67b101501e20390b301502c0fdf,0xbf2d1da8ea47240b41088e101ca36119e03945e80e516203945421edef080c9368a2ead756b1603ad0facea3,0x5f873068163bb1d4623ba36bfba0f4f0b,0xcc151e70a17563c8e8e6fcf7533b6e1feee0,0x2fd97d7c2d9d692697783cf5f1f28c9368151f814c8120bb80483065,0x1a3123e6142eac791be791ed39175f0151e1ef5675fbcf5f1f28c77d441e326039,0x644ef109ae3e5848826a7a33a8c03f4e000f821003ef9c89c80720d6f9c],
[0x2f1f0203a9612efa77e70bc62baebea703eb85dced7,0xc0fc07290201ca3fe31426a7e70bc6606f0a983ba8c5dcebe,0xd33c4d4f467db807c488039122007c5870a101c81fddbc07f02c007c488f7f,0xc825e552f601cc6785e226a7663edde8142101c8b19d462f475a0ba1eac29a,0xbfce96d4d0ac68bd2b16ece,0x5e5c90e48580e521118a01cc67a9a0ecc97c09a9e80ebe164baf85e8ea3,0x1a70ca1c4d401f16602b21d6211,0x2ef87693a95d9e2f1a90bbb059e2f7,0x5d9491748a019218e2f1a90bbb05a42f7,0x61f4f5c1352451d4690875f410298af0a8d823fddae15a00fbad05ab37078544263b13f47ce4e4e726ede,0x2f3a02dc1ec4d491775f40642295617d53de1d6890276bc0842b4f0a16c3c285d70fd,0x321149000e523b18a1352469d4691178540642295617850469ef0ebf482c9ce05cebf16dbb5c5d6ef0,0x19c650304533087d6ca985bd4d1,0xbfd407292680ebacdd5aecc7d6ca985c2ea3,0x34d2a063af924d0f997f3bfc5be16c82f8b91e14f25,0x198480e525901d75f24a61f2fd89093a8de4aeff16fc9145ceef0],
[0x5f86f0e020429a0b4f6f7764399f28eb5094c805efeead,0x34d34993ac0032eac02abb0c2350497b7c2c1e390e67ca3ad5f3aead,0x3014771c330066faa751891c33d212a6a3a8eac7563,0x1a6a816c080fa77ce846a03cf9d9560b7c2d8f4180b2408108806787c1d00732d376c3de0066f0f87ba4e0066fad087baf821f257,0x1a6ac605f42f0aa6b05b213680975f04a5d69263774be69efeef1,0x607e93e49dbac0033368761d30d26b0e778e3af9f3af0f019cab05befa180b241410880c787c1d00732d376c4340066f0f,0x69ae05445a0ba8032ea7,0xcc2a71616f9d0bc0d16efc4176c5912893897b23d8dd70ef1,0xcc2833d38d7705321f8906176622e9f882f0781bb7a202ee6,0xc20d2940544a3bfade1619e7e7bb09f1eee0a643f120c2ecc45ebf105e6f03,0xcc2ddc40370d8bab44d409d02a09aa9c4f7d7a90151f574c6,0x66c14e3761094c4a026a126bc2c234edb033bea80ce054,0xbc504ac05e08d254c0a8950a6cd3641e213f8063d584d4ea6135538a2beedb,0xcc2deb4ead8e2015053405446180e6006f0b,0x2fc37694299d6c09d7e23a9812f193,0x69b4ee279f3bce1eefed7f73b6e0ca300],
[0x66170a6901bb31da29327613a8c6071aa7f6847407290b479a325ead0f80120bd9d7cf8f0124e8407295f75c00cd2b8eb802a0b7e626959,0x6616ee278584692a118d163bb085befed021015121c0544663f10048f7d76f3e300a928904bbf05de2eb8,0x2f2e4b2a589fd6ec28afbb31f54956858a4d6b1a2c77990bf63550ff08ec765e38f56488a3d919ef5687c00905f20390123f3df1e024,0x3200779cc19dfa0397f680e603eeb57518275fdaecc4693a99e071647e0c37e512fd07b1bae1de2eb8,0xcc0238af0b77d407ddc0fc076dd5d51aaf0b7704591d98ede7e0ca25fa1058,0x610696e02a25adfd718c7f73bea03ef2d7703f01db757546c3f11d4cfc0,0x5d8a03784e43dc5be2fc,0x19804715fe91608583e5021120177da45c0668de7c40c185feeec02b80cd2e8f5608780cc21e033,0x33144bbbfac108f9e8b000e6092f940844805df691a019a385f103061813bb00ae033,0x6028ee386606792e8ef049c3f70246ebe473bc2860b05f0b93af82e4ebe,0x5d6cfd98e2bc2dfdcefa87bbf11eb6f037be8b7defaf03087815021e054,0x5fb31c504225dc234f1c787a4edf5c2fa01ca4b1fa403989b55912408f947555ca4b800f1843f6007200f4c000e52fb1e4087bff821f257,0x5fb341085b25b9f1e94a770495127c0547f13c280a80127c7845dd7c8ed7e7bd5861724d8c9c592724f6282ebe6a15f0b5,0x17972619306feb04225e80729714b400e529a11a78e3ad010894177d3ad64ae2fa01ca4bdfa403989b55912468fc47855ca4b800f1873b5eae600f,0x204f7bcc276034311,0x661817576780cc628039],
[0x641498f4c64812034317,0xbf6de5316076c3c800ae31a7568005dd8019,0x661cf19019c3c9eba31d751cc35ee0033,0x69a6998019a65651ef177613ab62c0ed8768bd74640033,0x1855bb85d9e04f0198c8c33c033,0x2f458e7536d32a03906e53e22770a09878c9a9c899e76f3bb0032084019bb44032f3b,0x5d8a18194380cc652019,0x18b080cc1b898c019c10dda2f5d1963bb00029a47bfcc342f7412,0x320b9493c4531f4f87a03b45f421849878cbddd8eb487bbc44032eec89441f4210ea3,0x5e5c1084d5269d34328f78bd36d336039788a64a9f113b75abb45f421089878cc9f5aeb4,0x2fdb788baca2c54dc80abad1e82ed19880cd5f790ef75a00cdda2ede7a6bf61f34ea3,0x330e8b1bbb225418784d89640020977c600ce344129,0x2f488b4433ddd956c8c13b440c8ec9a6ec8300c8ebe,0xcc39e32f118502662874f0a7a0ba8c30f31019c49ce6b74197cd3dc1ee0f624db3cdab1c25c0000005366001,0x19873c01e22fa199abab9f5a187991c5a5d7d3b1019c68a622f70,0x181fa6f13720064d83c05e22eb28b14281337315a6e4055de0f417688001e8131019dbef21deef0],
[0x60ab1ce7fa3c442114d67568139f652017ae8cfa3fc001019be69d5a097,0x320b75b4a49fe8f418b03b46522f5d1a0bbb00021087b24c35dbc0977b83b38067311,0xcc5138a0334e13c04210eb201984229acead0273d05f65201756bd746891fe,0x2f458e704213851034d84be5f6531678e3cb20b83477de3f89e591a60033cd5f34ea3,0x1905ca482109c57b0a6a9f651117963a8e52305c1a53bc00000018adcf20000ede92355cc4b8ede,0x2f2e000273800c9cb78084213911034dfcbe5ec29ad7d94c59e6b13f9880d35f78ef0,0x5fe613375b3b3c6190b01350d40144fac,0x30ab84e3edc6a6001,0xc3d13ae9d4096bab001a30c85809a86ac0a2,0x179d3bf20f756d08d3de208af787dbc791f10efaa728d65d7c0a575a3eb2010ea3,0x316a98c275e022ebea1282e04cafb7a0dd3946b9277a51bcda2760018e7bdfc42356a,0x1908a7800729dd78c3ab1ded56d4ed40461a10d07dbc791f10f78a728d7dd7d293,0x182a883a9655510c341142354e61343b2c0c0ecb,0x198ca79a1eaef60753ea830d099a73524dd96060,0xc84deeeec194a03a93cc30f0c84cd9f1018682284680c0eb208d3e2263426a765ccda6483627b7c3ddd96039,0xcc6c2349ec87abbda5280ea4f4bbb061eea384cbe2030d4e70303ac8234f8898d3ea84d4ecb99b4c906caf6f],
[0xd3a21380ba,0x1027d3a007aeb6767bab41749f2,0x200104e81793ea0677560035d5a0ba,0x5fab30677ea7d413b0f74ea00cc4c4eec7ca51cc23b4ea1b400cde64ea7019ba9e9d2ee99d63dc1de2f70,0x2f4598e04204522297a0bb61dd90457763e51d5a108906d3a86d603379dc7b232a058883025dd71139,0xbcb80669fe019a7edfd69f88ff3c440729da019bb61dd80547d0be528e611d756842241b4ea1b73ab5e771ec,0x34d283dbbb286419e822bad1f1121475a46486e2ebf,0xcc26b1efeb77627e1dae0840cf3bc1f1121477846486e8ea3,0x34eb75200e426b04516fcc7435a0391bbc122090ef00843c2a39ef0a,0x2eb6a75cc8dd7cead04200ce08aec20843ab624a0337a98c482520ba1bd3b300b1065,0xd3ae9f29ec187842263cf4c009042208b433184821009d20e042000e9db4ec1be815c61ef5d9073e9941aa0a08409b410830fa19c4d800d0bb,0x301498c3a8c35aea309a89884cb1aa98e867a82a1ad01c8e021e6ede774c741dbcef1,0x2fd9a083c46b1e0334ff00e5e2200908d3cb1d7c9dd79653b80730457963be9e403098b13c82a1a117a284839d7c04879dd3b07070c002453904b758e509bdc1df32057b840c1df31f6,0xbcb942ca107f5d3e540ea01a7ca7bc61e10898f278dd64fd2084026400129d0840c2410804e86a514241c084001d3b69d83867d353b641cfa6,0x17f9d3be3722f182d4574144f62,0x615709c08d3e1c07207f],
[0x400205e50fa87286b0c7178c16a2bb485,0xbce9df931f7d3d5b609a16c8423d60cad12c7c43bea9e0ebea4abeb2010ebe,0x1990507007407f80880e44dd0239f609b8002fae0a88545d7c0017ac08444d7023,0x18b54c6143f01101cc0cc0722478421965db0f78a783bc20474a379b3cd40030165143dfc42356a,0x607e03951580e544af1875d3bdaadaa22808c341ef0ebe32e44b1f10f78a783af814aef0,0x321375c8101ed41080c306185bef6f8b481802d81868b58b7e64d16b7c13b2c30d2d4992c3de5aa039,0x5f2af4308d28c60bcef6084061830d0e716fbea80c1169874d1222d62df9933eaa2d6f82765861a5a9325,0x17eac58ddfa2df873a8705bf3274991989d84eec776d3c9f3b321751bc7a9d2ee98013d5e9e2f70,0xbd1641ef1182d3b623550b08b49995d85229906d3c9f3af1c80d3cb632a0588834009fcaede,0x1a69a8e8066a379940b7e3fc11a51100cddb11aa993a4d40671693343b09dd8eed914c8369e4129756bc72034f2d,0x69a531f7d3c2c1de10160b646481aa22b7d5009e9a905f,0x2f957a180e54813288580b7ddaef580cf3a8c1aa22b75f4b8e9a8f0a,0xbd3807af5f027bb1a9e6271901bc0c00c31e00043a84daf3d7d6c2d9dd901687c0048024ee0a85c3462a30017c780e421ef56,0x6652ea484d85b026b082115bea9f04135785016209135f7903f61f78f0a,0x2eb6994cc8df540338b48182a42ec28733e086481299908161dd8f56,0xcca5fa4a3118dc5f062a16c0000211edc66e76c44d809d32a9950211e2c04ba7d3db8096eda025cdb1fa4a4c52482104da08419080004ecfd25230211ef40a5],
[0x69ab1817663f11f88edb01b40e1efafee77cba9ddbd069,0x602931884d84d5d7c24709aba8d271082115bc28234f8209abbc1e3cede9f3025deff4f1,0x5fb331f02d80e9f3a03952000cd474efa019804823518651280e463003918a85b29dd01e49f0211276039338c608133162751c2d00660127e94b8c025019025c37802501e025bad00970de83a096eb1ca557b83be648c276000be69ee0a52000be69f351f6,0x303f52c293e650fd2521a8f5fa4a3418dd3e945c3180000c55db40847b7021128200033a3b6226c04e85a3f4a65532a0423c580974fa7b7012c00004b76d012e6d8fd2,0x31598b1c66c5b8060,0xbb529f62dc75181f05b8039,0xbb5284c32aa7e0ca807348533eccac712ed70b58506236a6101c8289edea5e,0x69fe18c193d3f81446800a0d3f61e6064193bc4864e001,0x2f2e533a99286832a0c60c9c0c13a48b6521690b485341ccac719500,0x2ff67c93fd1ea622b052d0e6a02039,0x17fa88ad4dafb37b48caa4d0f531158296882f6f,0xbb42a04a6d7ba43461a26897b38e56658ed7,0xc6614e750e5383ad54d4eb5775bad2346ebe3463d9c730ef0,0x81484ef223,0x3429,0xbadc4f4a7c],
[0x102929fc4ef22353c83c40320f1,0x1996d412a06f58,0x40a428053e01c20a2f58,0x2f2b10701c20a2039,0x102908394fe0708763d61516a88,0x805951ca8554109d1f26f58,0x665a043a8189dc2b2087,0x1851810c500ecf,0x2037996810ea06a97,0x113b89de65b50413b89f44eeec19043ad1e4aa9a54a3a8c10eef0,0x2efda8243b02b2087,0x6985181075035550afdc078aa80072fb4000bc88033124,0x8665fd028001881c1f0a03a06aaa21d7cf25,0x89e9fd020e01881c1f0aef506aaa3a1fa087a50bad154ceb4,0x3413554aa8d53a0f113a3aeaa0b20806aaa45fb8f25,0x315a13bbf5a06af197dbbaf82a6eb47a9054e366153],
[0x17523aa63aa192a9d062a86cebe03f80e5f00ea3,0x83c6af6ab20a9aabc1e212d81a5414072192a9d3ad02a6ebe,0xbb004eeeee9584822b12ebe196d5dc2e3189078bd8a5eaeb4,0xc365d5343ba1180e554c0391983c94210ed7,0x89e80a50bc7f1ba8d564ea3a4baaa407232d75f40ce3121717fdc760159008a50bad1576eb4,0x20f1abdaaf8072ab807884b5d755057f1c821de0ab5751d25d558039196c3f42e2fdc,0x2ef881abc9d4f23a1,0x153e0e90333429,0xa9fc74e18d75b8634506ac7,0x2ef856540d5e4ea821d5000558942a,0x17f9bcf9e4ea8580b0eb4072fc6,0x2ef80202b1dd8803a5444058760039,0xbbe275203a0562a2c0723b3,0x5fe6aca7cc2a3a02c3b601c82b15acad3,0x61e8ad95682b3425af93548c058772039,0x180a3e16278ef5115c21e8580f606a83d87780d507b51101aa064],
[0x2fcd02dbc9c0b615954a0efc1ab2a2,0x31f58702a5c0a83c2,0x2ea8997016de4e22b57281515343c5,0x5e752b095380e41b8eaaac82a76266f2c7ff1a4aa0c3c87f33bfd5d0ae256fbb79efc0877553d89df4eb5,0x2ec5018c5221d8159115aa807972a8,0x5e3f44a075037000c0d5568009e92eaa377680e46670d477d1a55f6c3ce88600055dcf7f0033ed1eaefe1,0xcc828760d5569d0ea06eaa677fc73de5930f1e8bcee044ea3,0x62d4f5c7f183555b2150ac82aa605d033899bf38d315061ea3ad5fcd10ca2102b1d6b2a2a172bd1e80039,0xc6615eeaf1575d0f254f48906aab702a159055640b8666f0f77d44fdf9c69ba830f5decefe6,0x205277153bc518f62,0x203a04700ea5f628c,0x205204740d451e28c,0x8059606b0057e8a2450c039,0x10293bbc075148,0x179350981446a18130631612060,0x6271046a13abf5dbcece],
[0xbc9a65ef240139a900c0b030300005dce039,0xbd282d6b12587ac328694270511a9c0c0b06,0x31598b18a69d47140,0x5da94fb584ba8e5853b4,0x189c4119d6c060,0x5da907f882d3f233c30c01c9ac2656b0c76b854d63d11b58dd2a1edeb18,0x1a7f85ac2a74fe0a99acd61f4fd879c361e2542b,0x810dd8a070021bbd066c039,0x31ff79243a62d919e9da1ad9d46fd3865c41564e1538130c31d6a060,0x5e4d32f01d44142d6153a7b52a0d72039a87ac49e1a2f178f3d7800cef1,0x5e94b2d5952c9164308588285ae2813a48b6467861956e35e4cad62b500,0xc4360ff105030457695003336156447b550f1c4d0d9f3ef9f,0xd33e20af9fa7b52a0d8b5911ee80180ff02303f8160032f0d,0xbbf82d6b360a9acce10b1058f4be7e236f28a5400ccd915911f0543c718006,0x2ef876904cde4f4d00198f8c654f8c,0x63eaf9811589a87cc07f],
[0x5d94b3f59e50d401b19e115c3987d232a,0x32097a3c58e86eb188a4801a46629a7ce43621b13b00a9be054bc327,0x3209a7dd5b9636ea319e054dd46a61751821dd92153a6ec3600c950c,0x2ef8a77d29c0742dc,0x1a7fbad9fad149368854ddfe1d87cf80e42a753a0198181696a5e,0x1904c1fc4d4b3c75a89a9d6ab330032c86a0eaaf01ca8700729d47a04cc00726d47b38fb1ff2a647a03c29f3f48c5a709a9ec4b488ba0ce5d6ab45,0xc825e8ef00003054c00cb247cfc52404e26a775c8cc07215336b854dd54a67957baf9f181537674361e2542b,0x699e26a59fcaaaa0eab279400e431403950f80e53af56e36d3d9c7def7e7f309a80fef7e89f01fe05c05876b3b79d6aede,0xc6616aeb545a8c2144d4b4275a89a9d6ab390032cc255550755abca1d7ca2201ca769e81330ab71b75ece3f27fca9a9efcfe6,0x5e4d13790a1b8df9222b,0x5e4c0bb099c3380c06e6759bf18456ee7,0x5e9422b5b008ad6bb29e90a4850dd30e9,0x1837bfa40c01715aed0a054c0390b8c344dde039759c74a53f1d1,0x3304997bc91d6ab12865d27cde403986ac74a3ad2768130356095576,0x34385b480196cd1da0b8ad8dd6ab159508a980721719499bd40732a0,0x5fecf92a8408ae6626fb81b2d76a02039],
[0x320005d84cde320600500bc4dfd0365b00355f8c06078f0190456fe1,0x19174395e493329989c05ede2921158a480c0fc6,0x6870b75115adc8456b6f8ed035666533138240d96c6f6f,0xbb42a04b6f7ba55beade70a7b3ad9a658ed7,0x18ffbc91d6ab2a013bad23f870d7a03bc05e21717bf3a8c4daf7e,0x660932f01d47582e2b7575aacb6a14f0aa8489b63f871099bada5de0171000c759dbd2a592309b691d481,0x5e94b815bf00196f750e5bc3ad5660eb5775bad2adf1fc389bd9d6d8ef0,0x2f267acbe4aa1131d115882e60e7197b7d0e5e70039,0x19174395e493329839c71ede2921158a4a1d2fc6,0x34515c508ad70f1da06acc744573329839c7dedf441,0x30ca95805c570e0d516fc22268cff97bc3c3ea12ed801c9c9666e3f57a03ed872aeb4957bd00210ebf,0x2ea87883d71fc61715c53ad566d50a8683c3e3f872899b8fe1de0171000c75a0fb2a5923021291d481,0x68a2b930032e428781715c683545bf08875aace5ff350a7fcc341e1f5099561cae66e3fb7a03ed8730ef0,0x5fed5127fa08ae5ef09f5c388adda2fd4a88ccc4211338398c27c7fd26802bbce14db5107bf8191fee064,0x1990067c33f1d71118a542112680858420456f2881bbf1c803057,0x316a0d10689eb822314c2cfe92ef380a85445e50039819bbe8e6909f20200e6a200ac115c3ac15822b0563dfc0c8fc60198420456b9c00088444570e4],
[0x5fea22b5cf88ad732fb313502104572f784fae34456ed17ea2d0a92ef380a85445e50eec043bbe821133839bc27c80f26802bbce14e022b,0x2f3aa812e65efc2b291aae4000cb7b8a32ae0072a2501ca775f4951339ebd9c814f1c7bf29cdfcd10c8643b59ec4eb4,0xcc823ae1085ce3d855e94dc55dbcd5e58fd879d9036222ea3,0xc5a9eb81715cfbad56aeeb557bc51957cea381980e54560394f03af8e80f672083ad1dfef0d7bf510a39800689f48d5750ede9c98018422ede,0x6330bab0032e96a1cba27bf0aca46ab960032e11d6ab5a75aabea28cac175accd145c0394f1be9001f3793a1bd9c826f1c7bf29d9d68eff,0x17958a6c1772235413f19d9cf64,0x6420ff8a8a2a15d96ea3,0x10290839e7d22308d08ac234f9c,0x20165dbaed1763515548846845704d,0x1029404e672084,0x814aa2c060,0x21785e02ef6a2b125,0x8839e7d223,0x43921785e34b380382a1,0x114d80dea2c0875e300e41aabbd,0x40b6037a8b3dbd780039],
[0x5fe0bcf5e6545410ebc901c83540c0bc3,0x441d0a3851c28c08620e1400839d8356806cbc2806c10815200e4549301,0x2f2b7acc11978d08c19f8019f1cece,0x62b420e7953b15e3217801c8cfc54eed67853a9ddf2036,0x1a342f6d7b0bd599d2f2410f56819fc209ec2f0a,0x10188839e210ec,0xd45ea2829b01b2a517c358a,0x80dea2f51491d2a68072be1,0x642a20ea918a6ea76ea35eabbc153aeb406cc3f57cebe476f4b08554ebe1553ad0032ea3,0x179f0a6de210ec01b2a801ecfac,0xc1bc0871815ec2f31768ebe5518cfc07233f01c8365ec2ebf000afb6888f8c7b13a9e27300d,0x17600839df804302dbfa579ebb775a0cfc4d0eb476b3f71e4a0017ce3afa213109,0x33f15f9afc17d533a751af797a4bba7782ab1d4633f939bb59ff6f25,0x62b429ba8c3c380690a699148e97b7589153ba8d55e2df8f13c2806cf0a78f3e3a2e8ece7b1c4e60d2f8e,0x3098a24842247533ba8cc6aaad00549ca3bc00b0f9c8c780e5fcb4ae,0xd6157f80365fcccea14a0395ef042006d00455ad4663551e2a8cbd5a728ed7],
[0x2eb6a8d0420474f0a99dc199d7d0e975f88ea0914d1,0x6a3551b001c2ce676fda8c000e663c0393a4cc5a472f3591db00a16718701c8115d6aeb4,0xd4f00b744aa8dbaf97f938401cafcdd6933b75f2ae1d7c0157854084006eb479280265fd1097bfbbe5ec524677cbbe5f351f6,0x5dfcc08602cceaa360395ffc79d7ec0038598266668ac17a480566f50de01ccc79d7c74c98b48e5fb123b,0xcca5f3b08b99b3d04108faa975800ea48ed80138212033040896021242cf4175a046a1ceeb4,0x33196074ca2986eec845bad0234f410423c3df552eb001d490108ed176c009c1090198203b62865216,0x352579ebffc850001a2c51de04900d,0x2fdb7f709a806d0318af90add992b2,0x308360b8151828f017f749a44d4036818c57c85cecc,0x441c0438518a01d9e11a,0x177c083a3ba039,0x61e8c2060ec779ede11a,0x1752010dd490e060e809c862058,0xc04265d1dd6103acc868039,0x5e9405e614b09a3bcc23759809c0c0437,0x17ed81501b82ad7663ac676443a02c41ce564f64],
[0x1a92c9584d4ea601390f6a3d003,0x1841b0c80a8c2f780bc2e3201087663ac40a826a7f7009c880054,0x8a6c08620e14f53cc53611a,0x1a91c84242b53b60ebca6aa32c695e8ac0554ede0438aa9870f64,0x694d04601c860c234f8c,0x333c02d8839f254e60753ea84d12bd96a3dfe5512c5,0x6632c4161f30edf74c2308d3dbe09b551963524e5aa060,0x435c1ab9974119d4ac3802a110c0c8027,0x80c5f9a1b1876035488c064,0xd47ea252c861dcacd85ec26794c771f1aeae77640f1f1a0ea0139125eae11a7550005894f7f043beb188efe1,0x6568043752c11987cfe081e1131f72f8c,0x1a8fd44a590c410303aaa2eac1798d4771f5516b76880e642e0eaa22bdbc0a8eeb013bdfc007453,0x198d809d8a6c50626beea590c44959b0d58580877b7baaa2eac1a98d3e0a11411a8b5bb46255217075009c8a4f6f,0x40a429b76947758400390c19155e3cece,0x409e20e75cc38010eecc08d116010e058,0xbb298b8c598ef308e56cecc0c184688b6087],
[0xbc38356ec5a8c3c640a8c590303cb6388c298843ca21cf21722f0181e153981a2bc48684001,0x18084cb80990460034229f38ece,0x642722402a317264d1087943b46081217230809e64b52676f51c004efd0,0x331b013b1a18cac627dd01518be060796c3a585932688409a9d5cf28768bb2c073217232018004f325,0x6a4aec27c6bc2d86552875742c5f3d527233bb320330019c90211d70f62013ccf5e97145,0x2fdb76145fdfc0f9b60b809e0cb52985b549c8d4ee080cba980b0fee83981624d20587c6bd5812f51e,0x5e5c02763884698dcf017613e35e16c358bfbf81f36c1aa943ab80a95297cf4a32a4e46d9d93b82032054,0xba91f9b0e082580e431822b,0x3213912042032550816f86d2236f110c356480ae18907501808e0f6f9a3b1dc072345,0xcad0086f3e8233fdc07218908591ce120f8c,0x688ef3763eb1e9f741080c93da5fef592043c46c216f110c356480ae18907501808ecf6f,0x351a0438b7c3240d5001cb11fd80ea04389a2286027a73caf93cd04095e063df681147da03a822847996106482280877da04685befec9920356022faa043860dd97143,0x353c7afcb1c5bf0e762e4230234c4182686480a8c1707509a22552c68a1c39dd9732423e3eaa2860019628469e3cf6301cbe30234f12,0x17fab219906fba0438b7c3240d5001cb10234c5f846311208019260d3fb01d40877f64b8e9ce1838a1caf93d304095e3b2c31efb408a3ed01d411423fcb08324114043bfb1f6811a,0xc84dd72ee890c0d219062df63d3f6832011a001d4ad81c11a51884693d914b9c0846802afda7ed1208006fbd765810804e00616f809c1d503c001c0f22fe027,0x351f963d4ad90c2df63e80e5dd703c013b1c4072eae6343d2404ec537c6864209b08a91dbb2e83cf8da0f3af9d5d399242bd25f1aeb48a2809e046eeb013c08dd5d23d7b1009dff91f6],
[0x6636c8f6463eea4303486448b7d90002700304698e8027635800d8acfda0018468006eae001d4ad82211a51a04693de027765839e70211a00abf69fb4488001c5fdf7a11a,0x613d09d82385fc003476,0x613d09d030411c30557f,0x2ea702f326192b2049d1c11c30a063,0x5ef2ec4760815033af4b,0x18b0bf7605f0747e286800a806664abf822c8c9e81cbd79eaefa5,0x62c2fdd887bcb667c1a38aa819993111e8143d8de96f4b,0x1841b2900a8ca18304e3deaceaa7614cf834cea675a819993711e,0x2f798df815094c0f4,0x197fc0bc234084756bffc95211a078b2a9f56fab7a903c65040f1,0x197f8181ffe26a8c6846a2be4ac7663b2df57284,0x3305658015195a11a816ce3dffe0841354031eac11a8af92bdd9811a,0x198605a5d9f0472590005f1c019,0x330c0b4bb3e21e1c001982e896a039,0x320a65cb2d80cf0c79d1c11c1744b8,0x34d702a32a8976f64],
[0xcc2a05eefa756b2da306cada9612fa2c8cbf9c48065eaeef1,0x1a6bbea8982001,0x661419e8333b0a0dccb98c1b2c2a584c4781b316072fc1,0x30836640151984feb7858679eaced880641b9979183659d4b098ef03,0x1027bde613b327,0x330c0babb3dd5af7f,0x6414cd16674810073049,0xbb143032870199328002f64,0x5da0efc027bdcddd900c794bc800a8f0a8f640dc99afee000b35e04730d7b83b39d7100d,0x17683bf009ef7390cb3380674e483740dc9a105677cc2bc072fc1,0xc82dd791310198370566cd1019bc2806728004cc0dc9a6ea375c00e6174f7f8253d92593311,0xc8459c003966e80cd9b4f017764031d68f9b66a00cddaf0f7a96c0dc9ad056,0x659c2b615b54b82f0178a3a0a8608eedb,0x334801bbe609b2019,0x80de69133f76113719d342a,0x1027bb1667f30805d137c0c61c0],
[0x320a677b3b2408fef01982e89c4063,0xc801d6d25978cc0bd9d92cd5d8ab3415700c90d13944560540d6c405ec6f6386fc401dcef57,0x352f817aed15a145676141ba4344e88aad155ec6fe1,0x1a97b3bea5cbb79663b0aa5b21a27588add4ceb577dbd5ddccea7,0x308367d81519f005467abc05e16cf202a3399774adc9664032a5b21a27708add4cf2d,0x18af3dce580f8116f870240c26a7b7be1c1ab0e90cf0b7c10835103006781aa19e1350679f935300e003562a026a03054c02113427b78b7e6853419a00d5033d08f,0xd4c5f7ef560e040985bf19f87cc7666820067dbd64df2835105bc64a91a1b3847bd5c5beea37ab8b7de3cf12,0x34657a1b411a02f019603e045be1b3874cd0813209987c8b7c08534190309a9edef8706acd021d219e16f82106a20600cf035433c0b70cf09a833cfc9a98018c1ab15084789a80c108f,0x5f12fe9019bca577a08480d4d0c9e20018103dc1ee0fe1,0xbe25fd33085e009aa034ead9a193d04980338103dc0066ea7,0x5fe0f43019b434066d0a780cc8e610bc304209a9d5b0499a193dc498033,0x2eee7acc86c1b2bc680f87449f40540db0150392eb8,0x32ce15b0ada59ad13a3a0a85d4cbc980f87449fa054,0x1027bb1667e0d501994000021b6,0x19a400ddf30503,0x406f34899f80cca0cd1c],
[0x1905347da332040300354066509,0x1a98c46201956568c8151a26f298172f3221d53268526300734830d99868a181b3a2dbd5e0400b70008354002fe1,0xc27a2e0f0b019943c35af1e,0xd4c6230ec20e033bea5d02e5e7cd00073532686b33a32548d0d99874a2508f02a06cde5b02005b80041aaea7,0x184f45c1fdc1b30e000cca2b263,0xd195e86d2e695b4a1a4af018065595a4405468b4d059e405467340b97a40d59a000e6a64d104c933523254830d99880a3108f,0x18fac381d9851b,0x31f502000e9ddc0390e11478072d34,0x2fdb80fbca40a8c260dfbbed7ab4668b6be6cea5344311948400c036a30c0940b1460776be01f3605869bbb0a04949c,0xd4cde52d1902a344de170d25ec0151f94eed756c868a48fc58efbd5e11afe1,0x3242761347c5bf12b614872ddf6bdb860c5b68ea7559a21898a4eeed1a1454a8cf488a445180067017,0x5e5c0366a034f5a74f0180f8422274d2216fb459eb609986930b037eefb5ef519a18316d084407c23a7589a218a4a5400601b3f80685152,0x6a5f17b02a0365d4c0d906cc5561b918d9e694b604aeb5a2abd8dec6fe1,0xc801d6d14f0033fb45bf2cd796801a31b3cd2983bb5e0708d880bd8e1bf390,0x17fb3bb9ee6ea68690b7e3b345f8883aba23d33e299c9562c8eed0034235dccf12,0xc20ea68d4902a3519e02eed76dc3485bf1d9a2fbd6dd6b0dc7e2bb09f1f33e29b4095e5aecc],
[0x17e6bd528961d11290250366ede,0x5e74f0c0743af03a2f2995b829400c24f75c3549eff0187670931f4a1d1052d039f8aee0,0x17e6bb11dea03329c8730367301,0x316e75280cde52efa0e8d4f4ebd34329e0150032d58751c19e0941cc02a073003224c85246adf371d4,0x17e6cac5d8253f0e906cc1ab22a,0xbcea58eebc69bbca588eeb481c4b08a84f626af0191e414980e945d039e0640ea54d5ddaeb4,0x5f9a0317cc01601aa545,0xbcea23102f849bf12510ecc75500cdd84fc52a45219ac8f5702a52603a5412,0x2fcd84e0678a9c1cc,0x5f9af857678354aa21d2,0x353601b3b743673b50d6b1283c71e607b2b7c6b435709ac7981ec9443b087b23d6036027516caa8edd8743e3a9230207c735b40021e303235a800213500c8138129491,0x5f0a0437ae3a99f000d95f08746626557,0x20317e6be600b055a,0x175b3d65ddcf73752bcd1df6f295f22b8933c2490d698b0abad7602a35cc1ec0f6758b591abc1f56ac0139aa519301b4351da350b,0x3523a8b80f453753b81780e5fee22b1580150560ee6,0x5d6d16e75335f1eb702f7ab2f9d5d100c989cc4cac0d7602a35ce072fe1],
[0xc5b9e620066a334e800cf29004b136a7ebea0032bac69d21d003268528e764aa918bcac6fa0036001813cd7f000b5e5ae0f0d0034b5dace0016b08192060d5b00cc99daaa001,0x34a6823016dd9856603204203a4f7e,0xc051d78f9679a3bec1b82140d9bec17daaee07b0d69348cd765f892435a6322b4813993cf95a3b06cdd4efe1,0x2f798b8016dd4c56c02a03da2741b3,0xc585d84eed69ec0bda50d2502a33e18a01a702a00257e0006578815218234e8b6a69dd84cda02a3308ecef4d87c00240126352b7bbb6182ca1aa04005b16d889690265eaed85a3bcd6de9749c,0x2f3a88c09a9efafc49444e45e5a0397be80e4ae4feeabec2365b12b5,0x1a9b47983662df01b5505d4747d01cb314246fa20d6d1e1efd23e75abee60faebe,0xbb500b620e7b988a4381031115c12deaef63,0xbada2dcf0b6cbca21eb710f16fc0c44d50477f73bb400c5787660019dccf63,0xc5b9e62d2b680b3ec09cc53a9fafcdd5434eaa13374000cc808b9daaaa46382bdbde9948072aa00285b340066ca40c1d552d76c8bee6060fa0,0x3161876d4d1dacd2e68201522252501a74305da30ed4a53b8022f1e27e88018afcf2d8ea4086002eb57733b7a5a518e,0x5e5cda06ceb639b05482003353da8600604c8019a62d0767f01398ad53f5fb00195f434e7550d3aa840064d6a5359c6000665845cedb55231d9605f4000065381caa800a4,0x2eb9047554c0ae1277663ab80722c275c4d266922bc,0x18ad023aaa806392a80e5dccee6,0x10473db1ed934b7b64d280c62c87533c761dcecc069815058af62,0x5fe203d1463aac04eea7],
[0x5e94daf6d60151b520546d35555e3a06387f3b321dcecc,0x18ad023aaa934d75a8275f1eda97ba3bb630534c7853ae25b52e57b13dedd71290,0xbae411d5539a6d521df74f5aa3c15806cee01613b81dbd3497768b09d98f9a,0x10474d2c11c28c04703f009cee0,0x80dc11d34b0470a30072336,0x208e7b63db2696f6c9a53ad4596f82aa5551e7455496df36edd6aefb0273ee1dfe129,0x101b823a4c003d9a5015c1f8f1e,0x175408d689c28c01ecd2a69b17b01cb6bc0a8dac02bd521f60ed67ebbb800480397c73712572ea702751363582bc,0xbd29b8edc100336e006cdb5aaacd35d6aee06d95521df6f74aa5551e699549,0x5da8ee2aaa552db6aeb5979bb3000c027883bbb643334c7853b99e1b2da972bd89ef733d,0x5e9c03aaa9d52db70fb87ddc011ef91ab7cf4d39dc02c2751c006a3d3497768b09d98f9a,0xbd285a205e1670b3800cdd001b3736aab54b6e53ffa220eed02bbeee20f54a8d5bb0a699549,0x69b4ef397b48666440337700109f5afc416384a6008ea704b80cdfa0f708ba3b3a56af70,0x30558e74865e22ed1aa63f1006c129883c6540a911602c00e5f00fd0,0x6416f9989880e443a033a6dd5300a8187ab655b2ad8129785408e1754ae88b0006593311,0xc845bb80396ec80cdbad01d90cbb45dc0042788beb6a98fc4163c7f4253535],
[0x17e1bb49e000370d8cd59df6eae7f6bf5dffe033901d4f52a13508455159f7713a83d478c0a80f189d03c406616602a0582aad556,0x5e9cfe476353cc36335677dc7860b5203756d535d5c0547be4879d4c2d7758ba99f562d701381505ae027761059a1260f1,0x19168131de74e37c6bbec07206a01b3b805caebe01b3af80ce067033bac003e26a033807c0ce064,0x66c14e39ab01a9eb71e182d40300a8953019d5366a135590f01506c60277ddd38806c0676f4019e0b4eae,0x44f40520d8810c5b404f79506c640403a7573bec4d424d9abcd420b4ecb758c229faf5560138539ea40f11353d4823406408d03c44580f1,0xbc504ac05e6f737ac04ede501b37884942d407884fe6acfbb7573d6dd5cf5b77dc16a40753d4ab00cea9b350845424e43c054,0xce5ea30f199524d5c13b357796bab9f76f28858bb2de6803980aba8df1958b1353d5e461364,0x5dcb44995200d9ef8efb8febbb21055577c6d53a32b5261353f9404efd0,0xc5a834a04f7953e584d42dd01b4879e50efb79447f6080036aab809ea9d023875bb384d4fac01ccb25dbd0e4,0xcc65bf40276fb80d9be8fba9524d5e10426a796c879e50fc401b3bb2080036aab80e5d5d54e,0x3242759bedc0661b60301612137049,0xcc51c00f01759bab5f6eead0db0180b0eead,0xd3a1d88ef5,0x186ebc41f2d0f9a7e0b7c0729f275f3f24b14ef00db3819ea754f,0x186ebb1629eed20db3a8eaa111b1a2d64ea9e3421a13b461cc060,0x1a37bb1629eeb570043e5d6af6f7dbbe466611aa01ca7d5fc4f6f7b79635d68eaa7063825d7d55088dd64ea9e342],
[0xc375e20eb67cb4b669fd550a7ec741dbcfd0,0x1a37bb1648603396c801804e26a775c8cc0721b600306d9dad2060db384a1e60641a2bc48684001,0x1984b855c1ef0175ab80e1f32d975abdbe748f287c8ccc23540394fc00e436cfe27b7bdbcb21500,0x69b514f01b08985be09d990c4a96790b001b0954b270b07fbba9c06708d89cd3a5e24f70,0x60aaf077fa042045222980d5435f76eec7e53d066ec2552cb42c1f171067b8549a20cfd0,0x331470f00cdc36f0189d3e52642f1104cc06aa1afbb01cad08066fca87bc12406c2552cccc9df16033,0xbf562c6ec20030d0a5e634296dad140a916d02a2564ee735d801cb963c733d755405ddda06301381a43a2054,0x2fd597b3ad867209d0198ce40670474ae3e75d4601904b825e00520c9d8015012e2e004bc009d46ec2a398b7c234ee0,0x2f488b43bceb1a345979bbb1f3c95f01cc871d9806980243aa1bf230858c37c0f91e31a2bcc969140e,0x5e90f2a8b43caa6440361a2c011690fcf01b3c282113830ec4b629ba0647bd809e4a0eb4,0x648403670d8019c1e09d7b33525a80c62aafafe400cb5101e0d8146e0364fd80192d69623bcd578c7c59c755038c00c0c5003029df414720210004084f8e7168191c540647c7389c12f2670348005c48001,0x2fd57803b0800ce1504ebd6e3c2c6596dad5202edf46f13bee2da0544b280cdbacefb3be4d11dda0699a7b7363d4069776bd820072da8f1ccf5e97472,0x2ee57524245e170658d43df5df4f567e240c62a2fe502c0005f001e4a54825c0b0001,0x2fdb01b387806d48702731a2abebfc6fbb7945642b29130d814740364ff37640000360091dfeabc6412cf8019ba0ffa8b98018190006055010a8f203678681080b004271b016000c2c7003025dd54001,0x1a99bb09d6af2d776d4d21a51127993bb4079529876a5b9dc00128f10018b44f2d76b3cb60430017b0c00e05118e,0x179738f1c72e337183c0406ce210033861d54d4f6a180da90e04e635d57d7fe0065ad00f1bfadf11590aca44c36051e80d94020064b8a5a1bbe00001b0048f0555e3221695d540e6003374dff5173003032c00c0ad],
[0x62bd21b78888a438022b043d276671560aac86cc0c05aea8080cde70039,0xc70de6e22b7213c05e2206090f80e5e70087a4ecce2ac15590d98180b62f6f,0x62dd21f90f8266a8322890b3e883660062da4c55d6803383a3b44210ebf,0x5fea0067243c0643f21f04cbbb1c06ed198ad505e14f4190b3c29dac1b300316de62aef0,0x18af3dcdefce4816fb90a038f740003ad6a26a40ac7bcd69205ba7853d81efced7,0xcc2400ce4e780bdf9c962df7228019c30ed680e3bae222eb5a89a90c072a077ec5240b7aef0,0xbb95d490917fa00cc1d4f88019bcf613626a768bab41083692e4c2c06d2058839c63c3c8033,0x62f30ab783bf166b101f7cd81098ee22e79e88add9823a85242c4108ec23c44d1c492f567ea4f0c47404e2e651ee07a058800c12e03e22b,0x17edba904522e38b049a2ac45cf934016268f2de8c7bce0211358019bce013309b07508ade23559,0x175b3f6e68eff4019821c4d54c71b608e80c05d27760160066f56,0x5fb60997fa31e844b351159013aa8555a3c58871dba099027556cbab55a8743975cb535172b813800ce5411402642e8edd,0xbc99eb2fbf825c0f5e16036785c9a1d4cead81ec12cbb022ba4cbc79f8d00d,0xc051d6cf5c1730701fef562852c4a9fef2684ba5588bb6039a88088dd4e22b753c4e5f8cf12,0x353304cbfd0456e42019b87a6b0033004c58a0e91eb63e8895e63112ab02e6406636618480cc132ead77601380669c2019a5dcf1c0337ea3f52ab65de115bbb009cfd48b151edd5b0907333dc1f8cf707318005ee0ede7b808ac0c8f7080100cc128fc6,0x17fab9a5cc148204cb915c433510033b759002259a88ac809c0035d10d9a43b55a4e425e8f2221c76e826409d55b2f0cd661d10e8,0x17a73ce41a0ebc052c44a30d1a385c3ad4c8f32c7780251d540637bf4b984b1244],
[0x175b3b961231a87534a028db2808a8bae05d2054,0x184c51f1e7aeb402a09a2a6b19376bc1980a8ef08a8d119e073df,0x1772c244108e5404201080722b27bd00e5cea11a75abc3ddf501e1b7baf84b003912c17c203c25875a39ca124084abe879000ceb4,0x1772d1f1e7aee07cdd344416fc076bc1980a8ef08a8bc2de073df,0x2eb675c8bb29150ea02101505be22679ed02e500fc801cc251dc0f6f0033dbdfde23a75f3a99ddaed67ab01621ff280,0x613004f8bd3af1e62f74ab789b5f440099963ee60faf9173f3ff9cf737f,0xd571d481ad72d3dd14920395053e88be6fe2a3cbff80b12317554b9856537f,0x5e9cf757afd2c9f3b08b9093d0602c79777d001aa48ed880ccb4e25808490b00ce12403375a0dd69dceb4,0x184c3ada91405411488adf8b35816f8902970f3d115c6aa128f567e41e6825222b87c018c4740632fcbd58456063115818c45703d7c008e9d4c04e7c788adee304b,0x5d6d55c16f8264084e8a16fb9745bf37e0018b7c47a0066010b7c0000427438b7d49823a5069e746e4f7a02147e63f20632fe001a3f31f902c0018474006739001863cfa0,0xd570012e6064605f4168c0501fa93c012a103d0462005400c32517fc0180ce00602c1d1ae84004ba05cf0234157803c018e6f,0x18b0c2d9c6cf8f6c8c24ddc000002a3cc800724d776c951f1eed77ab1809f80ef0800ba8ddcc0390ec00e43b1102,0x35360d6b99a53eeb56ca3dd1dfea5501ca84dd4697d7d11815e8123e77c8019dbd23c,0x17eccc7c0b603a7d0beb651aebe7613afa41aea3094d63215f1ac75c025deaf4f1,0xd4f1d6cfbf114bb08456edb6cbbf11eb6f56115c11c25303d3040151e714997abc235ec6f12,0xbada47e0548693a7203e0420030189d6af2d0213f81b340547c154a1dda345858ba65dd90ed4c03b81efcf2d003182de5b02102a3d8600718e],
[0x647e0097348019c9ce3c71c8018180da06ceb23c2fa006604001974a04502280fd4b000950b00193969864c19e8c0180060150018c9a60e003003000c0e9003034400c0b374fbee5d2c00995cba4e9182af7dc825e4cef0d,0x5e5cea27483c04012e6c728b8fc180da364905f4168c0b5d7011407ea5b004a8653a29893d3462005400c32818440180ec00603500180b6]
]
def jobTest : Nat → Bool :=
  tableTestUltra target oppT symbols headers drops 8 qB (tapeAt paidGrammar payloads)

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
lemma fR192 : SectionOK floorAt 192 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR194 : SectionOK floorAt 194 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR195 : SectionOK floorAt 195 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR196 : SectionOK floorAt 196 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR197 : SectionOK floorAt 197 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR198 : SectionOK floorAt 198 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR200 : SectionOK floorAt 200 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR201 : SectionOK floorAt 201 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR202 : SectionOK floorAt 202 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR203 : SectionOK floorAt 203 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR205 : SectionOK floorAt 205 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR206 : SectionOK floorAt 206 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR207 : SectionOK floorAt 207 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR212 : SectionOK floorAt 212 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR213 : SectionOK floorAt 213 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR225 : SectionOK floorAt 225 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR237 : SectionOK floorAt 237 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR249 : SectionOK floorAt 249 8 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR257 : SectionOK floorAt 257 5 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR262 : SectionOK floorAt 262 12 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR274 : SectionOK floorAt 274 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR277 : SectionOK floorAt 277 6 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR283 : SectionOK floorAt 283 3 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR286 : SectionOK floorAt 286 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR287 : SectionOK floorAt 287 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR289 : SectionOK floorAt 289 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR290 : SectionOK floorAt 290 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR291 : SectionOK floorAt 291 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR292 : SectionOK floorAt 292 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR293 : SectionOK floorAt 293 2 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR295 : SectionOK floorAt 295 1 := rangeSound (by decide +kernel)
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma fR296 : SectionOK floorAt 296 7 := rangeSound (by decide +kernel)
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
lemma pR1248 : SectionOK jobTest 1248 2 := rangeSound (by decide +kernel)
lemma allFloors : SectionOK floorAt 0 303 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR0) (sectionAppend (fR12) (fR24))) (sectionAppend (fR36) (sectionAppend (fR48) (fR60)))) (sectionAppend (sectionAppend (fR72) (sectionAppend (fR84) (fR96))) (sectionAppend (fR108) (sectionAppend (fR120) (fR132))))) (sectionAppend (sectionAppend (sectionAppend (fR144) (sectionAppend (fR156) (fR168))) (sectionAppend (fR180) (sectionAppend (fR192) (fR194)))) (sectionAppend (sectionAppend (fR195) (sectionAppend (fR196) (fR197))) (sectionAppend (fR198) (sectionAppend (fR200) (fR201)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (fR202) (sectionAppend (fR203) (fR205))) (sectionAppend (fR206) (sectionAppend (fR207) (fR212)))) (sectionAppend (sectionAppend (fR213) (sectionAppend (fR225) (fR237))) (sectionAppend (fR249) (sectionAppend (fR257) (fR262))))) (sectionAppend (sectionAppend (sectionAppend (fR274) (sectionAppend (fR277) (fR283))) (sectionAppend (fR286) (sectionAppend (fR287) (fR289)))) (sectionAppend (sectionAppend (fR290) (sectionAppend (fR291) (fR292))) (sectionAppend (fR293) (sectionAppend (fR295) (fR296))))))
lemma floorValue (i : Nat) (h : i < 303) : LowU true (domain i).1 target (domain i).2 := floorTableSound allFloors i h
lemma verified : verifiedPrices target prices := by
  have bounds : priceIndices.all (fun i => i < 303) = true := by decide +kernel
  exact pricesFromIndices (fun i hi => floorValue i (of_decide_eq_true (List.all_eq_true.mp bounds _ hi)))
set_option maxRecDepth 50000 in set_option maxHeartbeats 0 in
lemma preparedOK : ∀ b ∈ prepared, ∀ v ∈ b, ValidTicket full64 target v :=
  ready_prices verified (by decide +kernel)
lemma allJobs : SectionOK jobTest 0 1250 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR0) (sectionAppend (pR24) (pR48))) (sectionAppend (pR72) (sectionAppend (pR96) (pR120)))) (sectionAppend (sectionAppend (pR144) (sectionAppend (pR168) (pR192))) (sectionAppend (sectionAppend (pR216) (pR240)) (sectionAppend (pR264) (pR288))))) (sectionAppend (sectionAppend (sectionAppend (pR312) (sectionAppend (pR336) (pR360))) (sectionAppend (pR384) (sectionAppend (pR408) (pR432)))) (sectionAppend (sectionAppend (pR456) (sectionAppend (pR480) (pR504))) (sectionAppend (sectionAppend (pR528) (pR552)) (sectionAppend (pR576) (pR600)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (pR624) (sectionAppend (pR648) (pR672))) (sectionAppend (pR696) (sectionAppend (pR720) (pR744)))) (sectionAppend (sectionAppend (pR768) (sectionAppend (pR792) (pR816))) (sectionAppend (sectionAppend (pR840) (pR864)) (sectionAppend (pR888) (pR912))))) (sectionAppend (sectionAppend (sectionAppend (pR936) (sectionAppend (pR960) (pR984))) (sectionAppend (sectionAppend (pR1008) (pR1032)) (sectionAppend (pR1056) (pR1080)))) (sectionAppend (sectionAppend (pR1104) (sectionAppend (pR1128) (pR1152))) (sectionAppend (sectionAppend (pR1176) (pR1200)) (sectionAppend (pR1224) (pR1248))))))
lemma allExcluded : ∀ i < 1250, ∀ h, lookupBlock headers i = some h → Excludes target (valuesOf symbols 8 h) :=
  table_sound_ultra oppT_eq (preparedLit_eq ▸ preparedOK) (fun i hi => sectionResult allJobs i (Nat.zero_le _) (by simpa using hi))

lemma root2 : Excludes target (10, 2, varTabs) := by
  have h := allExcluded 1249 (by decide) 0x5040302010062a (by decide +kernel)
  have e : valuesOf symbols 8 0x5040302010062a = (10, 2, varTabs) := by decide +kernel
  exact e ▸ h

lemma root3 : Excludes target (9, 3, varTabs) := by
  have h := allExcluded 43 (by decide) 0x50403020100639 (by decide +kernel)
  have e : valuesOf symbols 8 0x50403020100639 = (9, 3, varTabs) := by decide +kernel
  exact e ▸ h

lemma exactLower (s : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) : 13 ≤ s := by
  apply assembleLower3 (r := 0xfff0fff0fff0fff) (k := 13) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (floorValue 299 (by decide)) _ root2 root3 s hs
  intro C legal computes
  exact markov2_of_chain (p0 := 32) (p1 := 36) (p2 := 38) (p3 := 62) legal computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end Desk127515

end PEqualNP.Outside.V_meta_127515__k13

theorem PEqualNP.Outside.V_meta_127515__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67497711693201408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127515__k13.CircuitTable127515.upper, PEqualNP.Outside.V_meta_127515__k13.Desk127515.exactLower⟩
