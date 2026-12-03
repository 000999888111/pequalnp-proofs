import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127281__k14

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

def nextBin (t bins negs : Nat) (xs : List Nat) : List BudgetState :=
  xs.flatMap fun a => xs.flatMap fun b =>
    if a < b then (List.range 2).flatMap fun d =>
      let c := gate d a b
      if !trivW false full64 c && !xs.contains c then
        kpList.filterMap fun keep =>
          let s := applyStep xs a b c keep.1 keep.2
          if within t bins s then some (bins,negs,s) else none
      else []
    else []

def nextInv (t bins negs : Nat) (xs : List Nat) : List BudgetState :=
  xs.flatMap fun a =>
    let c := inv a
    if !trivW false full64 c && !xs.contains c then
      [false,true].filterMap fun keep =>
        let s := applyStep xs a a c keep keep
        if within t bins s then some (bins,negs,s) else none
    else []

lemma bin_member {t bins negs a b d : Nat} {D : Finset Nat} {xs : List Nat}
    (ordered : xs.Pairwise (· < ·)) (before : xs.toFinset = insert a (insert b (D.erase (gate d a b))))
    (lt : a < b) (op : d<2) (used : gate d a b ∈ D) (fa : gate d a b ≠ a) (fb : gate d a b ≠ b)
    (prop : trivW false full64 (gate d a b) = false)
    {k n : Nat} (live : Live t D k n) (budget : k≤bins) :
    ∃ s, (bins,negs,s) ∈ nextBin t bins negs xs ∧ s.toFinset = D ∧ s.Pairwise (· < ·) := by
  have ha : a ∈ xs := by rw [← List.mem_toFinset,before]; simp
  have hb : b ∈ xs := by rw [← List.mem_toFinset,before]; simp
  have fresh : gate d a b ∉ xs := by rw [← List.mem_toFinset,before]; simp [fa,fb]
  let ka := decide (a ∈ D)
  let kb := decide (b ∈ D)
  let s := applyStep xs a b (gate d a b) ka kb
  have hs : s.toFinset = D := next_set before used
  have sorted : s.Pairwise (· < ·) := pairwise_applyStep ordered
  have keep : (ka,kb) ∈ kpList := by cases ka <;> cases kb <;> decide
  have yes := within_live (nodup_of_pairwise sorted) (hs.symm ▸ live) budget
  refine ⟨s,?_,hs,sorted⟩
  simp only [nextBin,List.mem_flatMap]
  refine ⟨a,ha,b,hb,?_⟩
  simp only [lt,ite_true,List.mem_flatMap]
  refine ⟨d,List.mem_range.mpr op,?_⟩
  simp only [prop,show xs.contains (gate d a b) = false by simpa using fresh,
    Bool.not_false,Bool.and_self,ite_true,List.mem_filterMap]
  exact ⟨(ka,kb),keep,by simp only [s,yes,ite_true]⟩

lemma inv_member {t bins negs a : Nat} {D : Finset Nat} {xs : List Nat}
    (ordered : xs.Pairwise (· < ·)) (before : xs.toFinset = insert a (D.erase (inv a)))
    (used : inv a ∈ D) (fa : inv a ≠ a) (prop : trivW false full64 (inv a) = false)
    {k n : Nat} (live : Live t D k n) (budget : k≤bins) :
    ∃ s, (bins,negs,s) ∈ nextInv t bins negs xs ∧ s.toFinset = D ∧ s.Pairwise (· < ·) := by
  have ha : a ∈ xs := by rw [← List.mem_toFinset,before]; simp
  have fresh : inv a ∉ xs := by rw [← List.mem_toFinset,before]; simp [fa]
  let keep := decide (a ∈ D)
  let s := applyStep xs a a (inv a) keep keep
  have b : xs.toFinset = insert a (insert a (D.erase (inv a))) := by simpa only [Finset.insert_idem] using before
  have hs : s.toFinset = D := next_set b used
  have sorted : s.Pairwise (· < ·) := pairwise_applyStep ordered
  have yes := within_live (nodup_of_pairwise sorted) (hs.symm ▸ live) budget
  have mode : keep ∈ [false,true] := by cases keep <;> decide
  refine ⟨s,List.mem_flatMap.mpr ⟨a,ha,?_⟩,hs,sorted⟩
  simp only [prop,show xs.contains (inv a) = false by simpa using fresh,Bool.not_false,Bool.and_self,ite_true,
    List.mem_filterMap]
  exact ⟨keep,mode,by simp only [s,yes,ite_true]⟩

end PaidCircuit

namespace PaidCircuit
open SynthesisBounds TableRestriction

def Excludes (t : Nat) (p : BudgetState) : Prop :=
  ∀ k n, k ≤ p.1 → n ≤ p.2.1 → ¬ Live t p.2.2.toFinset k n

def successors (t : Nat) (p : BudgetState) : List BudgetState :=
  (match p.1 with | 0 => [] | b+1 => nextBin t b p.2.1 p.2.2) ++
  (match p.2.1 with | 0 => [] | n+1 => nextInv t p.1 n p.2.2)

lemma complete {t : Nat} {p : BudgetState} (sorted : p.2.2.Pairwise (· < ·))
    (missing : t ∉ p.2.2) (allNext : ∀ q ∈ successors t p, Excludes t q) : Excludes t p := by
  rcases p with ⟨bins,ns,xs⟩
  intro k n hk hn run
  change k ≤ bins at hk
  change n ≤ ns at hn
  change t ∉ xs at missing
  change xs.Pairwise (· < ·) at sorted
  generalize before : xs.toFinset = S at run
  cases run with
  | done =>
    apply missing
    rw [← List.mem_toFinset,before]
    simp
  | @binary D j i a b d op ab used fa fb prop rest =>
    cases bins with
    | zero => omega
    | succ budget =>
      have cap : j ≤ budget := by omega
      have goal : ∃ s, (budget,ns,s) ∈ nextBin t budget ns xs ∧ s.toFinset = D ∧ s.Pairwise (· < ·) := by
        rcases Nat.lt_or_gt_of_ne ab with lt | gt
        · exact bin_member sorted before lt op used fa fb prop rest cap
        · have comm := gate_comm (a := a) (b := b) op
          have rev : xs.toFinset = insert b (insert a (D.erase (gate d b a))) := by
            rw [← comm,Finset.insert_comm b a,before]
          exact bin_member sorted rev gt op (comm ▸ used) (comm ▸ fb) (comm ▸ fa) (comm ▸ prop) rest cap
      obtain ⟨s,hm,he,_⟩ := goal
      exact allNext _ (List.mem_append_left _ hm) _ _ cap hn (he.symm ▸ rest)
  | @invert D j i a used fa prop rest =>
    cases ns with
    | zero => omega
    | succ negs =>
      obtain ⟨s,hm,he,_⟩ := inv_member (negs := negs) sorted before used fa prop rest hk
      exact allNext _ (List.mem_append_right _ hm) _ _ hk (show i ≤ negs by omega) (he.symm ▸ rest)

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

def payLeaf (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index code : Nat) (p : BudgetState) : Bool :=
  let i := code/3
  if code % 3 = 0 then
    match lookupBlock tickets i with
    | some v => decide p.2.2.Nodup && tally v.1 v.2.2.2 (p.1 + v.2.2.1) v.2.1 p.2.2 0
    | none => false
  else if code % 3 = 1 then
    match lookupBlock drops i with
    | some rows => dropCheck t p rows
    | none => false
  else
    match lookupBlock headers i with
    | some word => decide (i < index) && (valuesOf symbols width word == p)
    | none => false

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

def nodeCheck (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (index header : Nat) (tags : List Nat) : Bool :=
  let p := valuesOf symbols width header
  decide (p.2.2.Pairwise (· < ·)) && !p.2.2.contains t &&
    dualAll (payLeaf t symbols headers drops width tickets index) tags (successors t p)

lemma node_sound {t width index head : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {tags : List Nat} (ready : ∀ b ∈ tickets, ∀ v ∈ b, ValidTicket full64 t v)
    (previous : ∀ j < index, ∀ h, lookupBlock headers j = some h → Excludes t (valuesOf symbols width h))
    (ok : nodeCheck t symbols headers drops width tickets index head tags = true) :
    Excludes t (valuesOf symbols width head) := by
  simp only [nodeCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  apply complete ok.1.1 (by simpa using ok.1.2)
  intro p hp
  obtain ⟨code,h⟩ := dualAll_mem ok.2 hp
  unfold payLeaf at h
  dsimp only at h
  split at h
  · next isTicket =>
      cases hi : lookupBlock tickets (code / 3) with
      | none => simp [hi] at h
      | some v =>
        rw [hi] at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        obtain ⟨b,hb,hv⟩ := fromBlock hi
        exact excludes_ticket h.1 (ready _ hb _ hv) h.2
  · split at h
    · cases hi : lookupBlock drops (code/3) with
      | none => simp [hi] at h
      | some w => exact drop_sound (by simpa [hi] using h)
    · cases hi : lookupBlock headers (code/3) with
      | none => simp [hi] at h
      | some w =>
        simp only [hi,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
        exact h.2 ▸ previous _ h.1 _ hi

def tableTest (t : Nat) (symbols headers drops : Blocks Nat) (width : Nat)
    (tickets : Blocks Ticket) (getTags : Nat → List Nat) (i : Nat) : Bool :=
  match lookupBlock headers i with
  | none => false
  | some head => nodeCheck t symbols headers drops width tickets i head (getTags i)

lemma table_sound {t width size : Nat} {symbols headers drops : Blocks Nat} {tickets : Blocks Ticket}
    {getTags : Nat → List Nat} (ready : ∀ b ∈ tickets, ∀ v ∈ b, ValidTicket full64 t v)
    (checked : ∀ i < size, tableTest t symbols headers drops width tickets getTags i = true) :
    ∀ i < size, ∀ h, lookupBlock headers i = some h → Excludes t (valuesOf symbols width h) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi h hx
    have ok := checked i hi
    rw [tableTest,hx] at ok
    exact node_sound ready (fun j hj => ih j hj (hj.trans hi)) ok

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

lemma assembleLower {t r : Nat} (mask : wire t = t) (proper : trivW false full64 t = false)
    (start : allInputs t = true) (rz : r ≤ full64) (useful : constant r t = false)
    (floor : LowU true r t 10) (drop : ∀ (C : PEqualNP.CircuitLowerBounds.Circuit),
      FanInTwo C → (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf t x) → 2 ≤ C.gates.countP isNotG)
    (two : Excludes t (11,2,varTabs)) (three : Excludes t (10,3,varTabs))
    (s : Nat) (hs : HasCircuitSize 6 (fOf t) s) : 14 ≤ s := by
  obtain ⟨C,legal,size,computes⟩ := hs
  obtain ⟨S,k,n,sub,hk,hn,live⟩ := circuit_live legal computes mask proper
  have essential := uniqueStart start live sub
  have binaries := binaryFloor rz useful floor sub live
  have negs := drop C legal computes
  have parts := countP_split C.gates
  change C.gates.length ≤ s at size
  rw [essential] at live
  by_contra! tooSmall
  by_cases h2 : C.gates.countP isNotG ≤ 2
  · exact two k n (show k ≤ 11 by omega) (show n ≤ 2 by omega) live
  · exact three k n (show k ≤ 10 by omega) (show n ≤ 3 by omega) live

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

namespace CircuitTable127281

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def target (x : Fin 6 → Bool) : Bool :=
  (15872053248632290544 : ℕ).testBit (tableIndex x)

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [9, 3]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.and, [13, 2]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [12, 8]⟩,
    ⟨.or, [17, 3]⟩,
    ⟨.and, [18, 16]⟩], 19⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma upper : HasCircuitSize 6 target 14 := by
  refine ⟨witness, by simp [FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end CircuitTable127281

namespace Desk127281
open SynthesisBounds TableRestriction PaidCircuit

def target : Nat := 15872053248632290544

def traceSymbols : BitTree := (.fork (.fork (.fork (.leaf 66) (.leaf 65)) (.fork (.fork (.leaf 68) (.fork (.leaf 36) (.leaf 70))) (.fork (.fork (.leaf 35) (.leaf 72)) (.fork (.fork (.fork (.fork (.leaf 6) (.leaf 78)) (.fork (.fork (.leaf 81) (.leaf 79)) (.leaf 41))) (.leaf 38)) (.leaf 3))))) (.fork (.fork (.fork (.fork (.leaf 2) (.fork (.leaf 37) (.fork (.leaf 75) (.leaf 5)))) (.leaf 0)) (.fork (.fork (.leaf 1) (.fork (.fork (.leaf 76) (.leaf 40)) (.leaf 73))) (.leaf 67))) (.fork (.fork (.fork (.leaf 69) (.leaf 34)) (.fork (.leaf 33) (.fork (.leaf 4) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 50) (.leaf 88)) (.leaf 85)) (.leaf 86)) (.fork (.leaf 43) (.leaf 44))) (.leaf 46)) (.leaf 80)) (.leaf 77)) (.fork (.leaf 7) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 47) (.leaf 49)) (.leaf 52)) (.leaf 45)) (.leaf 84)) (.fork (.fork (.fork (.leaf 87) (.leaf 89)) (.leaf 83)) (.leaf 82))) (.leaf 9))))))) (.fork (.leaf 64) (.fork (.leaf 32) (.fork (.leaf 71) (.fork (.leaf 74) (.fork (.fork (.leaf 42) (.leaf 8)) (.leaf 39)))))))))

def traceDistances : BitTree := (.fork (.fork (.fork (.fork (.leaf 11) (.leaf 22)) (.fork (.leaf 19) (.fork (.leaf 23) (.leaf 4)))) (.fork (.fork (.leaf 10) (.leaf 13)) (.fork (.fork (.fork (.leaf 5) (.fork (.leaf 25) (.fork (.leaf 2) (.fork (.leaf 26) (.leaf 0))))) (.leaf 9)) (.leaf 17)))) (.fork (.fork (.fork (.leaf 15) (.leaf 20)) (.fork (.leaf 12) (.fork (.leaf 8) (.fork (.leaf 24) (.fork (.leaf 1) (.leaf 3)))))) (.fork (.fork (.leaf 14) (.leaf 18)) (.fork (.leaf 16) (.fork (.leaf 21) (.fork (.leaf 7) (.leaf 6)))))))

def domains : Blocks Nat := [
  [0x30000000000110011,0x30001000100010001,0x60031003100310031,0x30000000011110000,0x60101010111111111,0x31111111100000000,0x61111111101010101,0x42121000021210000,0x63131000031310000,0x83131313131313131,0x4a0a00000a0a00000,0x400000000a5a50000,0x400a5000000a50000,0x7a5a50000a5a50000,0x4f0f0000000000000,0x8f5f50000f5f50000],
  [0x40000000000555500,0x60000000000555555,0x70000000055555555,0x30000050500000505,0x60005050500050505,0xaf5f5f5f5f5f5f5f5,0x80055555500555555,0x42211000022110000,0x63311000033110000,0x30000000000220022,0x83333003333330033,0xa7777777777777777,0x40000111100004444,0x40011001100440044,0x40101010104040404,0x71111111144444444],
  [0x5000f000f000c000c,0x5fff0000000000000,0x40000030300000c0c,0x300000033000000cc,0x6000033330000cccc,0x5f0f0303000000000,0x9ffffffffcccccccc,0x43030030300000000,0x45050050500000000,0x300000f0f00000000,0x7f0f00f0f00000000,0x7f0f0ffff00000000,0x60000ffcc0000ffcc,0x5a0a000a0a0a000a0,0x63030333330303333,0x5f0f0000000f00000],
  [0x9f0f0fffff0f0ffff,0x40003000300030003,0x83333333300330033,0x61111111100110011,0x40000000000550055,0x85555555500550055,0x40005000500050005,0x30000000005050505,0x85555555505050505,0x60000000055550055,0x61111001111110011,0x85555005555550055,0x40000000055550000,0x53f3f000000000000,0x8ffff000055550000,0x83311331133113311],
  [0x60101050501010505,0x60005000505050505,0x40101010101010101,0x3000c000c000c000c,0x80d0d0d0d0d0d0d0d,0x60003000300330033,0x30000000022220000,0x80303030333333333,0x60000111111111111,0x30000003300000033,0x60000003300330033,0x80000333333333333,0x81111555511115555,0x60033003300220022,0x81133113311331133,0x60101010105050505],
  [0x30a0a00000a0a0000,0x80f0f05050f0f0505,0x83333030333330303,0x300000a0500000a05,0x60a050a050a050a05,0x3000000000a0a0a0a,0x80a0f0a0f0a0f0a0f,0x85555050555550505,0x83333111133331111,0x81515151515151515,0x8ffff000033330000,0x40000000000aa00aa,0x8a0aaa0aaa0aaa0aa,0x400000000aaaa0000,0x7a0a00000aaaa0000,0x7a2a20000a2a20000],
  [0x40000000000aaaa00,0x60000000000aaaaaa,0x700000000aaaaaaaa,0x40000000055aa0000,0x300000000050a050a,0x70000000055aa55aa,0x5f3f3000000000000,0x5f0f0505000000000,0x40000f3f300000000,0x7f3f3f3f300000000,0x50055000500550005,0x50033000300330003,0x50005000f0005000f,0x500f0000f00f0000f,0x700ff000f00ff000f,0x4000f000000ff0000],
  [0x700ff000000ff00ff,0x43303000033030000,0x73303330333033303,0x40022220000222200,0x400a0a00000a0a000,0x3000a0a00000a0a00,0x700aaaa0000aaaa00,0x43033000030330000,0x400ff000000ff0000,0x7f0ff0000f0ff0000,0x40f0f030300000000,0x40f0f050500000000,0x70f0f0f0f0c0c0c0c,0x40000000028282828,0x40028002800280028,0x42828000028280000],
  [0x30000282800002828,0x72828282828282828,0x400050005000a000a,0x40101010102020202,0x30000050500000a0a,0x6050505050a0a0a0a,0x4000f000f000a000a,0x70f0f0f0f0a0a0a0a,0x400dd000000dd0000,0x43333000000330000,0x7ffff000000ff0000,0x4000f00000f0f0000,0x700ff0000ffff0000,0x60011003300110033,0x60022003300220033,0x60000000005550555],
  [0x40000a0a0a0a00000,0x3000000f000f00000,0x30000303030300000,0x20000c0c0c0c00000,0x60000f0f0f0f00000,0x40a0a0000a0a00000,0x60a0a0000aaaa0000,0x62a2a00002a2a0000,0x6003c003c003c003c,0x300000000003300cc,0x30000000003030c0c,0x6000000003333cccc,0x600ffffff00000000,0x6ff0fff0f00000000,0x6dddddddd00000000,0x60c0c0f0f0c0c0f0f],
  [0x400f0f00000000000,0x4ffcc000000000000,0x40000ffcc00000000,0x4dddd000000000000]]

def domain (i : Nat) : Nat × Nat :=
  let w := (lookupBlock domains i).getD 0
  (w % (2^64),w >>> 64)

def dependencies : Blocks Nat := [
  [1,1,0x10100,1,0x10003,1,0x10501,1,0x10703,0x108060402,1,1,1,0x1070c0b0a,1,0x10e030d08],
  [1,0x11000,0x1000311,1,0x11301,0x114120f09,0x1001114,1,0x11703,1,0x1011918,0x114121a16,1,1,1,0x1051e1d1c],
  [1,1,1,1,0x1231c22,1,0x1252421201f,1,1,1,0x12928270e,0x12a,1,1,1,1],
  [0x12f2e2d2c2b,1,0x131011900,0x10100,1,0x1340133,1,1,0x105133736011406,0x10003,0x10100,0x10100033a39,1,1,0x13d3c0e03,0x101001804],
  [0x11301,0x13701,1,1,0x1133743423601411440,0x10119,1,0x10119460445,0x10003,1,0x1491900,0x1464a48,0x1000340,0x119,0x1034d06,0x13701],
  [1,0x1501337360141144f40,0x1014603,1,0x15301,1,0x150552054363101,0x1010341,0x101004633,0x1000314,0x10e460318,1,0x10a5b19,1,0x10a5d46,0x10a46],
  [1,0x16019,0x1194661,1,1,0x164635b19,1,1,1,0x168056766,1,1,1,1,0x16d6c6b6a,1],
  [0x16f3419,1,0x17101,1,1,1,0x175747360,1,1,0x178770e,1,1,0x1227b7a432920,1,1,1],
  [1,0x1807f7e7d,1,1,1,0x184558382,1,0x18650552985,1,1,0x189880e,1,0x18b6f3c46,0x10100,0x14919,1],
  [1,1,1,1,0x193929190,1,0x1955046,0x17f5046,1,1,1,0x19a9946,1,1,1,1],
  [1,1,1,1]]

def childrenAt (i : Nat) : List Nat := unpack 8 64 ((lookupBlock dependencies i).getD 1)

def traces : Blocks Nat := [
  [0x2f8ceb5ae56f7cbd6f9,0x2f8ceb5ae56f7cbd6f9,0x7fdc0b14e40a2c5399b39b4a2d59e56e3bffe04333691ae10cf19d99ca12afc7595f252ccb39,0x2b7fd75be5ef7cad6b9,0x3005e432b03e69938435e01fd86b15b4c222b8eaad7284cf6d935b6bcdf3be033ee1084c63f77be4b39c94b2b9,0x1,0x1368e6a587fc37feaa72562de21aca2cef2e9399f2b52e5665cbd4feeb5273fd000fb2852983fffb18757eb07f797b0458572a95293ff27f80de3aa567effef30ce5285f3e3cadef90bc2f9,0x1df0bdf25ef9fafc7bd12f7be572b9,0x42ad0c2ce459398efe19f11c586861e907a68eef8fac70e266b1832f6bb551e51b5416011b1b9265b5d5e859776bab38e0495115a52185004ed87d4721191422503a1550d9c150cd12041eb20796815d0ccf5c6b0ca3881a5605d9ef7c866a416ece196865691af365a0be57225167f25ebbe4b5c59e56b702dc1dfc7f7ffdbc7795f252ccab9,0x62af8511a2936b6de6a1c04904dcc1c254641670616684550b0216ab97ffc0a9a072cc89d12be7fcbfdbff508df9453724ee3ffe6bb61978681aab90843e2954b9f3397fcde3b7fef96db7be5b,0x136fac631a5efed12b7be305ad72f33e5eb7caccb9,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x26319b5ddb4d3df79cf7f67bf17337fd733e5ef7cccd39,0x26b6eeba791ef569764012ed4f0e370d8a29251148fcfb9ae2ee2bf0d48639d5277d89ee71479ec5a578afaa570b2a89f22be25dfb31f4171dd238b864b9ea716f0b9dfa076a37be2b260be993c2ff1e46dfa712063e7ce20095ff34af41085be8e033861b64e982b1bd21024911ae8caf038a37abd4d5db6de774fc1684e7f1c378fbd78ff68ee7b0c6f049e86fafa37513bf8aa1f66457f75dc8927259782ff6789c3cdced9402fdae89c42713ad84b0daea90319c8024640a4901b90efd2a3c950743772b24e18dd0078c01005047f49d020e3bcdfc14c59dcca368aac7497cf2cfee2f02525be715cc9d39847b9f0854d37dcafb3087cb71b2a038fb4fe7d02f01f87bbcf81bb2e2eb743debcae3cf0f749ca5d3caa73d67caf1c8da8315ebefadfa7be9403ece7a28258c3320e972b8c944a250cadcd6bc9c221b66eea1849d281c89f618da8df0f8b4fe2b14f25b24e5aa176cbd8c820ba8d955db0945bcdc622e7ee754d874f74cbc5988e0f0070993f13f44f7295ebf00d71f7d2e37d9666db261d6ee552a1370bcf4ea9866f558f0c2ac312ae57b83b915852aaad31c9ae8b029662c1121ec2a528bebd421c23659bf87181c0f66d1b147844cfad3d06e9f79710a00ac5ab64ddbaaecd64fbfa7dc3c4fbf892da138dafc7300db669f37e0f9685b0f99a2a4c1db7c883f3307d09ecf410b203f70686bbf75fde33aa656bfa1f374ffbc13b30f2e4a19f75cfced79c97c5296721287c12cbdf255ae43e9b9469,0xbb47c677afe8dfd5ef92d7268ceb32e56f7c98c69,0x946768be2c01604173da18efb32de554446a40c80909b600e00ede90e15f2b25a22d54bbe7ac7dfce4d4bc7a2d0568acb2b8b6aeb5dd8bcb1b16fa7702ae40c8db49c5fb19762781f005ce4aaf6bb8f994bdf1861c3c8cc5b58c90d701725439d6d29e21d0b4c3ce6360e31ad726527521add9ae2f5c5d559e5bfdb8ba37cb1d622d7f159ff8e901e660e897216e46d031825cc78836e81dc5fe474ee7c575f77fc2577aeb064e6b00866855328d1955ed7d475533188c2adc26f241a59dd5f08412d31ba10c805cf1e0a9e80bd41b80f32c76e60804ef401e6fcdcd5ab39a9aad2a71739a3ab9a7086acdfeb7e670b564e42cd1e3f26afaaee6ed576e67e4ee0ef44dfc86922e85b0856a38ac54955d53e5a91c699b9c7bac3790ca78a896bc006e7340e84eb57b67aa8a13fe06e7396db7eb3fbdeba643637738ef7cf99cad9a7d7368ff9b695dff74faabfc336f9f1bcf96eab6a9],
  [0xefdfcefad3ef2b7fd75be5ef7cad6b9,0x7fdfc4ef94c68e821197aba4ade4fa9d6c26b0b6b264d1f65c3bf97aaf11d2d93e85b5a7d28dc75ace79da74a9dec0bee3b5e2372ebc7b14355d5a06a63a599c53bfc0fef9e6579890cf559cbf7936b6adb438449ece6240d3e60ea1850ebb35db4c0065c9a69afe0e02992dd5ec21d64c81d887851ba029dae65ae5f050d2f22819e339a57f75b6065f2f5be43259c94ab2be4a1,0x1508f501e49a638e78c95d72835b6bf84a8db6fddf0d0419a11b7240bc5794dae1575857716521f6f3ee89bca20adb1e5cd68ddfc3ebf455e1ec273859f8e5a15e9e9ef3b5bfcb10631397710b557c28f073d1cbee42dde571ec8f355be3193406ca787f4b5b32b66a8ed722c6af193cfef26f579db91f64e07e93c0587cf1393c8e4684cf9c79bfef936793ae6ab7c60c916f277373a989ddec068d52bb91be370eb121a314c044e631fe0dcf4f3860c83414b8782d83850d06e19d94e7ba1c7d5cdc8453c7f1665d87b2957e2711acc898954a195a65e9927bf1c9f1185613c6d6d142277dc9a21742fb39bf834ba31e119921138d6b174c18d88f2e3aa0bcc2f358de623792075237f064d26f7d734dd7e7c9a73fb15b60084ef1c34ea0f3fa15fddea8581433d0f9667986bc8d64bdef80869294be3cdffe0cbe2864d81f04fd3bf737a61affefef0421ae13781e17c843e0ae64339,0x1,0x913cd754e058021cddf050f8e154f98148b26ccf3ec2720ea60dde6a275be5439bd16cd0af7a8b208ff0adaf45ae075b16158350aef7229fa4ef7c84a552fc7a1ea13ebeb07914997fd54843daee3be4a695c9432a52bc729a7252ad725,0x1aabee4e1a8daa24ce725c80cdb4861922363de379f836fc0f6391a8525ab0a17705df84f7fca7e332f8372b0cfcbe0ef6236e641c0f77e54f3f0f3e690c21ae8c9c337c2720233240ae7ecdb2dbb413c692838b4e8f9091f020fb41b2d5efc51ede02a2ed5758a8eca924eed67fad65ab4ebaa567916dde65a9dae3d646c893cffb9a5f5b705545346274eb76b6035b3ac40ba0cce37194fc511197175b93ef379d1df14bebcb7b9590276951dbea45bf1fd32868e2a7cd7cddaed9485ce7d7f6be20585ce4d9494fb5bc0e143a7f3f4d1d652b088556afb62390aa947097b19ef49b64c984f8447d585ff0ba75e1b0fe71ddfad2b3704e77bd3606bd6e63ad08427f71dcaf5d2c66edc26fd9db268b1d781dc771a4d36dd0191ade7dbbd88bed14310ed5ef35c0eaddd80e9b01bf15cddc47d98ae0668c771f6df06ed3f535ea1fc2b3071467b3941cb781f6d6bed79e608b9fb917116035c06db06a83ff9c2cf440b78017f8c1541360cf435c3530c1be978587a5fc46f9fd323d54463faefc5d55563377faefe064ced4b8e7f3fc940a4d97c79f675be950d6f0ba34268517e7aed619c65861002d1b5d01db42c1ae1b5297bb6229c33d29fdf2c88cd15263b5c09deb0945ef4cceb39210c549a663796de641e39559850f75652e9246056343ab0cf083b83cbe2ef9e92a3c61fd1ea4d39b9154a70b8ea1021379294ef98dcbe14dcaa10e213f6c6d7da97190ceb8ca3ccb573450c84e6e3c7da93884538e65cd849bdc731a7ccedbdf29ae7ff1900a42b90b619f8e0d3436cf3397cbf1dbff177aef1dfff3d9de9c8421f3e7c1,0x3796b695acb1e47cfb23b88b5415bc75d2c725d2d0118b0fd3f7f26953dbcf2fdaf2c1748ddd36c3edf96ff0a68c3beffb6a9c19f12cc50189d3536efd42bb9abe948348b7c9bf362708d48177f69c72f0e350493778bb5a1454d6ed96329bff6b771c02297ee2cdf189b5e1c0eda95dc61f7a473bd6d6badd8b308ae975806c91c1397ccfa527c49fad1555be1175db907bb1e9c772895d6b2d6790eb9ec0339a4ad7d11ae2153493b9114d10814e0c29c8db8a844db5baa1e6969e571806b78e1b1496a3ffbd2e4a062f4dac498cb96d66d8e86782b7668b58c4708eb74d51f60b22e53bc9e669c9fdec39dab0e071c6638f49c13a8f537795492a35779546dd727804c59113644669c2f10568b9c5c33bf604b6a27c1228fc77a3be854329b8a026350724d419188c28b142975e9cc633ae82309cade022ef7505c62b797c4feac89accdb74b0ae43a502a9077c7442698dd99ec202a4574cb92c00700e7516d940c166ef678ab992be6c7f70058d9dd8ada7b38139142cca850ae03cec4634f91b07f3fd9e45a3fb95ef93279a100867d739d5f3ef7973ef3397c3f03e47c690c867210bc2f9,0x1df0bdf25ef9fafc7bd12f7be572b9,0x255686167c2ed7f0cf9a8fa163e4528e70f628568ddc4cd7306660194e527a44f418a85cc0441e59cc3d0c29daba35042eb5757ea7cc4571029ab0d2e9e703661483426b19386186d12ec1eb7d8433288d1a12a0401a7b601767bdf33620159b3865a195a46bcb140b9058fe9567f25ebbe4b5c59e56b702dc1dfc7f7ffdbc7795f252ccab9,0x2f8ceb5ae56f7cbd6f9,0x6aaeb71fff35df7784ffa0735c85f54ff26acabcf718a51633fc619dfb85e8d748f520e863a5cabfa781cf7be18204e18918e2efdffee68ca7c8355c9213c131a851e70b46673c7d0df0df4bf8b1ed5945d1f7ff829735431756a37c5fb994655d22c99b8f7095d6e02aab4d270fd1eba4026d638f3b68a9097ce3bec9ca12dd2132bbfc127fafef78ead02151947a13ffb97d2bab3f27371eab8fe9ae428d5578e5b9f25285f25,0x12844d036789d8fe789dc418dd90aceee9266c42b34c7a2ba231aa6e588562d5b3362158b7477d939fcc710b4d39d6ab42dac4af2b240bb30850f7c2847acddc0c3b6350b66f03c17c203f6758ebcd7d847062d08f03640f19a793e285f95fabc7e2c591545bdae722de5a743e7b79357a959efda71b705035c3ed496aa99d86abb567103f2ad891f89c1c418a299624bc05bd23b037a051a46caf938c7d0f089a1f51c0ff05d78a3f9d45db1b3aba788f7b8077b55d9a72d4c931a84ed6d629737f599316adfafecaf2eb4127afa28f3f92de9bead164df37dceff01e7c82c8db74eef09165dc46e3c5cd94df0eb05df720540925e328124576b4c0d14fa8307f9c22c0442d83fd4e36ee46cd9c710cfd3661f8ecbf2ef87db7e7ce90ef0fb8ee5ecf2e5a0a3d16c8f48a7d74d5c7377cac140c7298b9ecda1d13bf678ac5dc4cf37da42152cb88fc74aace3cabbf45256adeacb55a28bf6f8fb2f2b35cf737c551724bc8ed54f1daa8ceefde1f739d843ff8386bb7eabb476f56b4d5ae470f7bc1bdfc97a847dab3b1ce82b58ee63b944da670fa6715ef320e06fe54469646d42f08303ef332abcf86580f0ab6fffb76b3c9bba0d3201eea271a30af87793a2e577dbe9feb64a7de3283d62aeb2a22f5f298e3ef32ca6bbee840a1f23ed0bc66733203d93944313a4de4c771d9277703fa99c0f8a81a6cca1228e0259a95b01e9f611f05f6a57b58ee3b954252bec446dae71f77f0394765d861237fcdd863bff4e86e5ac1678fc8c3bfbc832ac978b2daeabed7f15abef4b2ad5aef30e92af248be79ec7b93cf8c4a7be350db87b197ac772ad3fc78f445bf08ed38384ff5675e857e04b0bad4466da7f874965f8edaed643e551523745c6e0e676344070db41b6a508808b14e56e2474cc8a13153303ea90a8a4df0d465fe2a3149be6ca8c3a1967569ca7f29fc375b7d4d93adc56867d65c5dfa4acbd71debf1f3cc72fd248d9397574e6dc48112c0491164a976961c0b7d5a77bf75fc0674d0664586c3f891f2839f6ca92e0892aafb3e53fc9d701f1521edeccf6c0b39970b37194fbded79db44ec5194512768576e8ded606987b069f154bebd71ffd430ee6ca2fb49ddbd444827e180771f23ab0140aa90bd25d1f74031e48b03c3c5c6beea2e2b498d84705cf3d22bd7719888f4aa36d5a9f5b9674dc716598575cf9b569f63f89a5ff2e577c9684543ec7dce7393f83ca3701fab86832636e701c5f6b886f6cd7fed9eadb6d20e00ea3ee3ee5c3e8d4366368386bf10ebcf1f732e8c8557777a4773e6049ee445f40efceef557e2efc1e5806d42375a94a13a2954900651158e36dffa3289b54d4ad97227307749ec8c9b3ae82a8653f9feb667229db096cff6d88585700af07fc813fd7bbf53803621cb2cdf70a2600c6123eee5672d9ffffff3dae630b432887da22cf70b3d84099f3ace8c843fd03e73e4ade55ffe57c4be5b3676d0067f767945147fe07de670fa72571d7252f8ff25f79bff07ff677fea3efc6f1dfe7cfbd1df919,0xefdfcefad3ef2b7fd75be5ef7cad6b9,0xefdfcdef66fece572b7fd75be5ef7cad6b9,0x67da4fb42d198c6931694cbdfda256f8dab5fd733e5eb7caccb9,0x15547b8ceb8103e1d33031c805a534f90650e98b4bcd1a60fcc74aed2f2ecb863ed23073221e05a050a0df37c976682444e6b3704f1fa34044ad6c903e73b208bf78f4f8df243a5163c1fdf7c5c46867a50daf18030195207f00ad9a27cf91675d7037a028102c2fd2a7e19205a3e290228e2cdf0c20d21a0cc1eb8a36d822078f31ce47ecc766776f078f0d5e9a3937875f69f5c6bdf14e49537778f50a6b57405b7a4128c6dcee56f1ea09ad96bd6c0c819c341504dac184adc5e4d34f0bc78c5f0ea2e1fac5b938a56fe29f52f05b5483bd299f3302123d6ffb40b5975c0ed80bc602c6e0627ece6053251a46133fc23610f802c187cb7bb96065a563e722665da020b5393ba22795c90f442e19e10359e11afccbf0232d0ab76abf682b0d3ef1afaeb5109bebe212ed10f4adee85f62c6bcc6c72c0458679146fa267424c90b79c40f86432b254fb172d9c880016f84a62de050917e5343e12d5e42fc32075825a95faeddac5e099814e2d2c09e0b5af0b454e8b177a5a46b208b5f20a28097cf3a71fa9f129030ccc1820fc518dbcd948af5983d890f2f45fc6ed6bd30637e58f0bc4e3a16ee7b3635690db5d5bbc9195d2f120f78d6dd3c17b565c9c56634ef4db024c4411a99e2cbbe47ecbedbbda8c4cc4b7f92ba5cec6af0b584ad0f312a31ef952606b07f2f9139a9234e2c42e7882144f0c880ead5cd715c30e5cf41018857a0be864b90b1bc36ef1073a8428420b9536a76e163e4bf4d97e72f94852460dbd42d5d26f377fd648b081ef899eff2a1fb8a3fe9ffdead3425778a9bf664b9baea8f91875ef85f7be773e6d5d613b135ecdf301a0e17adf62c3ecd2ec7978bf2e2625b3a4ceb82c4fd8d0daf71485726ed586d233a937d7bd0f36e683085ee68d43f971cd32ac692d1bd04ce9b4f7ccb3252c96b2457f4ada17064f1f81b3be06cbfe07d24535dac783f3a564205f3a76836e69bb468f38350dbe0dcf61229e7bb54edbb0960655b414da06d3b6095c710a50e3a38b1b4d8ff04989585d8d032370bb10fb1388ce8296a8fa9498aa4d62d2249f5885372c94bb64ac92357d9379ebb371ccd376645c8209c2f4df16a38ce031cfa0cf99b27ccd880f3ee8625658cc7f86785e825ab49d9b494bad7815f5b8ee37f422cdf7b327d9c62dbd282a62f4453b058a2e2a4b13a519971c1bccd9bb9f720cbe40d39c2a3880af6512da534ea850db167830371887bd15b7f9e0fcbe58eaa3df0d773d39d8b1e3ec722b6db7da4799026234ebc832c6402ef722e6ae3fb7104c1305cbf5d4f9546195390a0db83786900d2c006ddf518e855fbfd2b6e785805fe8800767603238161b70fd77d09ef2d61b59bac6347eb10be52cb85363b3c0b15c43790b196d70fd3af9bdfe3e1c28275c60d6fdef28c81663b2fa51ad87a04cf513e1832831144b0dda69ce1fb5750c19a0c5ce6333ced47ad78bed1b07aa47abf81f58485735092702783680c98c034586bf44384f6b106dad6849cbca143a758df13821b8a81270f18dccff278cfe32919d4f7922f40efeea6d6a9e3dc937ba9dffee1faeb353c13996b553fc70de18ca1596b55d6b7e8a4f4b5cdc2fe5480865ae9581be00e118f78d2a90a77b8f7efbf1ca0d25f79bff729ab5d53dc51e4d06d75c8434e45752c0843607c16db5d52170799e28b971f4a7d797a1b62efe160a06677ddf2f9cd010b7e3967252865c8171db2b6f92cce6b9],
  [0x15f75c5f8841941a09e7e39c6d4d30550f9903a90095ea0f58f401157eff75439e8d42c34a56bd43a71228da80532289fb2c1d6a5fe4a4d13bf0c1262435bfe94bf189f4d298fbbd13df75af94f80cf60692b99ff78ce69ce4cf7cae6b9,0x3334f43535087a258692c13586131768c5722737dd5826b2ccba77ae9a34705a93683fa18f403c7abfabe618f275f797023382d30ad0163f7f4c6dfd31a517d6bc6733cd9d6ba22ed1ff133e4ba227bbf4718a6bf3e92debbe4d3339,0x1761fe3eeae7b63d8f95cd72f8cf39ce66f7cbe6f9,0x1,0x2ccf95088cc017603b105220955218fabbfdb57b9037f6d5eefafe7e0048de4c64e357b29358a526c5d2d8bb3f1ee9d2c600b92f6b8842cc944af44d76b1ee457847e6b84ab9f0426f6d4789655b394d257bfc0d75670d70f8364c367833210cfc729552f9f4a9539,0x15ae7e75c196d573af16b32e0c8866e45e2228ea331e177cb4332d4ce3af8833ddfbbf0ede6885c734d3e6fab57f220c3ee8c6248ee2e6da8437adfc545a6b3ed3246884e08604113cddfc7551ed7ac549d84e33cdb777f5fbe4fff79e6ba2bef37ca28a3250cacec45f43fe834cd8b5362d7fd29fd9be272b7f745e87cafcc24cb9,0x39895bd9fe3ec5c657887b7ebc2703bbcaaad5832253a40f1e1bb6f0261bc0daf09cb370f6e76e84e00b7e6017a7d122b4b33a91e2630fa21fd4e588adedb598fbbc8f6c43c64a46ccadb85f1d683e6d682c12008bf80a84c28d671359607343cc2fb23626481d5af477f4459dc6780049b33a7f608533291cf2c4d42df16a3531d295dfbeb519829c40fc6f9a0c58dec80d8321aec794b4b6edd945f598e6378bb27101e5cbf04721eae91371645f33ba91c6e8796005ea5b826fa8559feeb4839fb74bf71ec81181041a820261dad5e1524a0e4a949f60078def6c7e6040288277b50e4d91da0b073b13071b158dfd56f11d6fd59853b1855a1782863a069c772779f24fe10afd3d3cbc87661b77404c108b62a1adba8387d329880a75b9cbf1efd97bc907091a94ac73d33295977c83b24101eaeeed69e41756b565efaa0f891c903c9d3e5e595f5bb92e07b8e9bd9668e6f8806b3de1757dd14e3d3599e88e7362d8f9e212f5e6f42173b77fb2b1cc4abe372e490da91faf514ecb1187752810ec3755e46e29b1ce714ace100de3f78a6dc10f79f302ffea7fe49fb788a263889a057d718a37b03a176a9fca39ade63dce994dfab75a7129988738352a323a0d24a72a30b364a9a8d67d47ddd57c03b07ba8552b890577495577eeba6e57ac5b32e0b1c9806aec7b7cef0ef35ab776272d1bd06067028ae20fe79c4e2048e83467beaea3dc1a746efff1fe710e8fc94b616b1fb4f7a4def0a941bf8dbec7a5cce96f7e3d76f4107e08459450ac65e28ea5f546dedd8b34afabce6b797a7ddad9f5d545cf66fdaaa517afeb250fbbcedbb83e7e52d25ad564ac44acea5b5549f541f6c652c46e8961139fbcd851b052dc37626cb709b6b6f65e41c11885f93c2d2d8e56394e30fa2d0b5c53a20ce03be9b6313b5494fb3a8d9e6672430bad71faefa70df842d58f1e9789b0f8be71132994e0f9f860b3946176bb759cbedaea851aee71c755d396c2e818dc47a93bbc40797fade219bdc198ff5b39c76e2af31bf29a887ab90c8338b022cfb1916aa2488cd7a575df9567c99c690be772225b7bfcceeabb79cdbe4ea25fe0e9f651ea1cb27395d178a30845441ad0514c6d653271d122cf16737f1f5e7a0f80e692ab50c0ea32a809b3c29ccae5f3dc7f4fc75cae7da797252b7e69edf77aff10b612bfc294a1ba4becf877216fce490dafd69c7dc53678c1a4b8f18333842e3f9bef79f3c67c69f77b938b8edbdf3e43be269,0xefdfcefad3ef2b7fd75be5ef7cad6b9,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x1,0x84d4fc6b813ec9051f08180b130dd1aaea4b24bdd8796890ce283267b229ad4cc2aaa7f5251224a19facd9c94d7b31030cc645c1c5f582fb04a9d99a9e07b2a7047a921cbdf1a40e97e95eb60a7db45c1a2928e92fa1850656d49f41ef23628970a9e8709c6a206fd1c659112f748cec171d6a6a79f5412ede2a28998e96d2b06b4abeb58780aca5faf917edaf90389bca752f7aa3e9b825b7d7d0b79fc8f344705de9d913aba34817b5879c8f1fe198b5609f21febc868cc5fb4f346a63f41f1ca431c9fa3577ac519e3437c68a86696731ebac026a213705c5711a02d675197aaece19a4647b20177f6858e9bcb808c42fcfe288696b3a3b3d15fcbf88cb93c4a21707117d1647d9d6cbe5de21eb76a8b7b1792ff90283664986ccbf0aefa7707ed178e605935e603026b442d30ca34a3d7a433d4f6bfedacc41fccb48f197f2484fd7ed3a20989ef88065046f68d270398a11ba3a308868b90057c6c2823c601f98edaf658fd87c685b8e4627fefb031ce5e6c5f98c56de5e9af5cba54f5c0f825c60a92c60ac6a5ebadac0cf4909277da034680f81cc158dfb0097e2b726fb17d0512348e659d8bc3687ed58801b4c7d0fdd7112baefc390f80eda0e33aefb166c5767919c7dfba82b6ad347ae6835e5e474ac82793fd8c4621de4b3ef0d73a579034a4c748fc8e473aac4a4ae230dc10647942ab57fb46443093ab2c48d219d298d8a948c030a1f003f4cd45ece9ab056982b339c1004214da8d30e3433e45cd0dec534a1858eb69698bf34088ebc6a835441f714e0873ed5dff410983592e7b211debe06ed61bdb0e16e4a72e9db3da6b805710b700218c90e93ba94705f4e3cd066df7fe2d09ad783e36107b58aef8249d2b12df2b6239bf9d482502892ed837ca87979bace37e5c6a5a53275063394a7a8138547864988f638da2a6222467858316a7ae9fa5cd64c979b2674aa1928406df6a5de6349e37248ad7bb6862beca6a4242af4ef89d47cec37eda59e4012cee451332846dd4936975ac97813bf813f5cf4afdc968aed12e34b92f422f1d8c6d0326cb956e0c794b4a76ea8043f431287fe3706ac2f32c96f9c0c8426af9605f85633f2a825d2827a49d63c29924f4ec0de1d2b65a6d7d007063028b8471aec76b43470955afea8db82a51328981104435cd33c1342e4993e1c9230f85cdf43f0859fa2a6d4e109d58c8334e87d7683f2e6f45ad7dd9ade7ac3f4d0a60d900e802718c0f26321d98aa80a169eaa9684362e5c908092704af3d6d152c917ed2fc231c37bd8aaf6fd56346fd786c50bfaba4b59df074e9146697a737be2d735b1882431037b7cabb874c90e920721230797c925c2e3dc2c9badd78cfa1b7716f94dbd7b9d6fe086877cdf9753d1fd6c279205b4af00b83048a277a3e4dfb6903aed8b4f1fd513db0353ea0be00b0aab0185e5bea2ba125d7da8d9e82d0804b485d026a059efbc3d68c7e8dc4b99787a98ac6eda4286106ef425bb0865dda3771ed8c38ef2a3ff671cdfc38fcfc48e7ed064c29c6ce8dbde59ec81247a5fb0dcb0c4adcfde0327d1007a451ac614b7191a70c6b4638da07068ef9bf2379bccdf3c89e0218028d89e7f09f0ce286da610bf63eff657c23c1de0748cf2f381285b10b126d1c73fd7d6db479bbce5bc3ce682f05dc7c8c19d1f28c513f0aaf320d0ef3d24e64f59ed46fff1e212738f202fc1a8e9420602550458f08f39257dcc19b287bde0f8339a28a4fb9cf49af3845144b10f45e51b8c6ed1b9a7c37fa879e626e1dfc93982c95711dfc82d3873228e1060baa85ff734bfb46eb55a58add18bd8f82b94213494a175129ab152d906fbfbca251c797fdc3f5d6d570c55d680fe7683efe34b7f6703cf8087809d171dd9db6670fdd7cae5b094b04e12cb7ff267fd745f3e7efba339328d219be42a7c9a6b97ba6ca8cb6597bdf2544a69,0x1,0x98ca2a6ec0ca37b6a3ec48ee3b3aac579ce305de72a837d5d5596e9102eb6e97ffa00b3c23299b541aea4b0aad7193a235d501370e7b31cca7e579bd62f846555a53ff157da180fd84a3b5dbb7c2b7c75a27e48c15373d819e728ccb6ba972f9b93dd39ab39c608efcbb7f51b95355ff5d4f97bdf3554a9,0xa339e86ce7a016698346dfd07d425218ec624cb7d645144d174cf4cf9d0529324df5aac5a0cbee8f9a42b5335a47acaeb1a52152faec60f5d4107c0937efecd89d15c98c40e8ffb99f2644fddf7ee20378549f1897188c7f0b60107be671b51f1f7af393469e3ae665f3339,0xa37166f54937b8937aaaeabfd7ceea967383dc22a867143adff61edd7057467b17f4b487694b1a03798370fffdf83df677183a849ee92753e30f4b62bfa7eab4b528f2d70d506ef77c1d86a540917ba556ee912332a7d3f6851d45cfe1efe577b4307cb5e7ecbabdd2a327ab18b3a36bfbdd187fccdecfaea97ccdd18195f5ee5cad4b935c6947b67fbe3047fd195c67baadd373df2baab9,0x2b32d5e7d9c7efa8ce7d9ece7d9c5573a079c72cd640b91224f907eb3d9cf4fe027ca6fde7a45ec16588129dc7d68a1da106eb5737d1bfa6df231a51ad889a4cbee8a28a949983bdefe2621a01ac8ef8356e6a5d5fd82e49f72dfa0cfee8fb6a5ff5e6fa2ebf41a8357ddf3fa78fbcadecff065f6b3f5cdf44e5ef5d73269],
  [0x42a81ce5d01631b85b1c9d40a617fa79e3ff8ae993a574098d8342a0c7ffd67ea0cba5543ec12dcbfdb05b6119b717eb59f1200985e3b34dbbb0fa7316fde00f675ffa1d31fc46f6a42e7fc87ff687f53204cefff112bfba3fc24d8efe72fcadf6c28ec825582effa83fd09fed1ad77db0efdeec7e3b40c072562fb99ccf7bd9c6c7061fafb1dbfffc6e66ffe5e89281b4825f96b1c11fded353091c87a3758b9ae16530fc4ad4f7ba28132c760e8fd553a7711f056123e0b7ee733f6e8e52770a583b97b3aca316f066ef1877ace039accf353b238e435f2bb323f7fcaa8a3330159a6c76080d5c947acdd9c91d7628f1cf94828dbc784d7b2cec90d269920dbb84d62d37908c7988fec15a805325e4778f0011d2790df5bb4be92b21f311ef2e939dd1dec4d88455aaed797940a88f6020bb484819c8cd9ecd8b610ecedf884743621a0039aa9eb07c96817efaeca6717dc3df21f881ee2757ea2303f3f5cfaecaafe98c1f17b324661fb07b525f73cf2f7bccdbd49e7107d9af743dac6abf23896d93fba81c77e133afb20d311c1136e49a006587cc9e39aa9b7104b081c2c7481b43d0d527ee4aaa74afb8c0efef41b8e2909149a9b817ad73c8bf30fd02afe8f8436f6b9b5621bd39411dfb3c627436f559991d3ec6e2204f8119e952fe7ccc51feb51b1be5af09034a8dd5c8574112137e36c3a5e29b3a3fcaac7fc739eb6bb24fb8f29d4765263221dda732b81b17addb6113600e8e243b93ea061f98a9f50d1d9ec6a4049927e8e93ade21e2df408e3fdd3ea1a0ffe5ba23c79d3c55b6007722e92b43da027cff89185c2c96c4f0c977ce05281bf7030b0fcbd24c6d82ff1b58f7305038be6eba9089e5030ee3bc3b9c3bf5491d9fe4b902f7d4ef0fb84e19adcfb614503e38773bb6fc598f1c69388b4d83b540c3af1b6cce05c41dc103f4a5e69390169b1277cfc009b249d320a72632ab96611a983de024183598466c0d1d1c23bc4664101522ce86eb56dcddcf493fc337ff9bb3a49f7533aa12275e44b7e05c11124fd0de58e88e7a9faa51d2c137edc6979fa2ebc60a7adf843fb08d7891fa93c77549e5f87bf33a23a45ddefef26c78daa3e6840243c82d99e4e4ee1fdea3aa4a42946622a686e0a323bdb17f3bc0b9ed8eaf47eb6a1cbca167fdf61d9fe9e620895e9284c8ef53b6571ca0fbbaeebb8a77a1bb78a047705e2c24048b6bdefb70f8bc31c1795e9df2498a23b52b8242aac1e10f8278cf11e28ef9bb5f68524a9c61f984ed07051dde83890416748cdc66b9490f9378baae444e2ab03af8ac9388658496b20f0b617bfb4f5baf4056401e48004eae27589daeb5eb46747045896bd540769af8d8043f86db9bb1ae0fa284d0c66db13c7356537ea1005343c2621d4788de7a004f45488dbec13452953103224df174918906cc38b30f5cea21049d67878e1c9b094a0fb2f70bebc7584347bed3de20fb96c2532df6b65eae37dba57ee777f13dd8f5cb4333b1227672f3ebbc45fa8572352b05503096037df60fe237eab2a1e4f2f8be715acf28dde7d83f9fcdef82884d78c777218f1629fa3a4aed9d2fd5d3608b1e1c535552dfda4b7d34fbf43bc1c0b70320d47c97eea783b9b123ee0b15e73fe95c57e13fa5b6b61acf8729bc82604b394d59c1dcf26fded6e2a3f2940e4015de5786f190969915e15e2e268993aaac55036626a0543dd4fb55fc4fb057cbd54d0d304add5536359ca34d477f1c68c4d45424e3e1a0861fa499cbcdb4af4d38cc8ee3b34c8f5f20ce45386d4d6887a2cfbb59518e42d33f51cd318625df17d5922ba384e47c5fdf1386dc3de3ca9803a2da7ede1ae395ee70d587b3020e5386db8ee5037d0ee6601ea2609b803ee437561c8d84cbba46b7d99a3f5565ec1faf420a0789dd89d8c3c2820b5ba026b8022b9e6aef27955ab23b6a8e5c37a86620749c60bbaaa072a1c1e53888a05fb135f9f6a5cc9c861eaa83770e0fc1a2e451f24ef5df6a7d6facc389661e384a2ff8b1c476500f5f37b03a03f11c64a3041f543c708e0812b3950b9e5319c8ce6308754aafff24021562dbc3fa633f4f1df8e1a23d9c54dce01d53a39dc42e13ea88ecc19ea3d7ba6ba06038b9e3dbbc67c667de7fce2ae2ba8fe2f1bceafa7e23c25f443efaa1272675f7f40ebe9bf087dafdc2bacdf86e01dc3b94faea3d752b9c8a7cb7d180d3896eb79c75724dea32e241bcc837cd821beab31dba702d1937396d7b85e3bc443681bdd39bbca8d3bfbe7a8ea26fcf7d40d93157a08174de688bf462f4f1dcf16dbe374f1c53e77d76d46a91dc779af567c87761b7bc7ffaf56e97237ef5d37067927bf7fb0216c339908f5d8ceda952ddd7487884434fea0e00f3c50ee7ccfe17bb5f8fa7fe1bf2bc7579f3ef4fd39f078e114ce7c9cffdba9f81bff11d967db3fc712dde387c1ef1ca5795f25,0x1761fe3eeae7b63d8f95cd72f8cf39ce66f7cbe6f9,0x1085b8b223f86f55115d455583acbc7ec8bd65245e397f985ada9d781842f6bcd0351c2e8c200072ebad91739ff736772aeead9d863c245618c58d9066d421f2ea783836e19c3bb86a6edc4f499970284e0b7b678892c689b34310fc6580af3f1893ac68e83f83855d7d37c10f65bf2f047365feb9c0b84151a0bc7961bb22279e64eef64ef757fce575d1fc4f25d559821de3392df0d82b270579475df17db38d14ee442ee15386ea7f940a066d538fdc0fdf4da642d152a2e2db2fd3b703dd7d8cd062d8adf1b0d141f8dae9e314e703677e75590ff58811da0f84f02c0051074b8ee863e20bdfe7ee21cbd8ad580e95ae417ce45eb18a55b7881984fa2ba329daa827733eea9fdb9c791d3b79795f3a2d69f98402342d7b959f7695a5c5078e129717c09b83b77bc3fa777da6ac8b76cb792be003abb4ce31a417f7b0ba3fe9a67d7a6713b305a973009efd4aa73827b14b6589eb83b8c416cef4a358cc643d4e274a39acbd43578b17efb1de8088d3d1555fab9bdf35b31c388cae28c9884dbe78864cebeb8ecc158087e552e922a7deec78bbf7455251f4d3c563d3b1d98ca95b49f2ce31dbc75176cb1462ea11d056a87f82f22a764f4a2929a6c9ff497e546889dd237f125af1787a1e2064ead67bf38fed0425bfdb86ff2428547e97ad9dbb906bbaea0b2d44bdc1502a149b33611ed5bfe6c2d69d425a8f4fb22c914b9a54df5d397d043b25225cb86acbde1bb69ad823f3ad86506c0b6a590370b9879cb6fe254688c1d9d2f6ee7c3fdfa57b85e7ffc2babc37ff9cf67a849bb98fca69594b15bbd9e73c9bfa9e7669500b89adf4a2a741dd664bb93b280b7c5f68f777e1ddf8eb4d03721d39076fbce2e5e5a15b06ddbb5f207d5afe75f33b4584b1fbc418f7a610b4c5fc1967d0869b1b8b6e3a5b81bcff4065f258915fa24d9d30cd22b8908fa91b92b7f39f18f4e216577d36418a9f9cb63ba7fea38b093223c5be41a658684734debbbcdeaa0c015a1c9cf6bce00a085f6470f4bae83172beed3beab4e355a722ae12fabe12ec72af50b7212eff03aca723f0977e60fc25a57d6a1c25ed30ab1f0107df59a67b35f602edd81dff5a736b55d78e6eb24c2cf11a67b425ecdab3c5bc25827475ecff7a7c25dcfb3ab75a9e396f81cbe930ed29d60820a8ccecaa95d1e7fddf471b88d1b88a14aa8d9d1f059bb853777f2f34fe66ee07826e3becbe8e8317d6afff9547fcc287bc59e054c703acba233449b54b665c8c1f38e08365a86a68f56b220ba1aff02b24a7bce460c055c439e9286602ec090a3b29352f564fb5cd34597055d5fa009ec5ed0db3ffb66f97fbdfb508c67f467f3df28ce73e69f416c3f8db3cffaf9f0e12ca95799673325200f5eb5ee9286ba25a1b46a027ba67e7dd3f85094a17cce5f2b71ca595cccd539,0x1f24e7da19c77be7cce15bc5a4e7e15154b3394255495fdfc7995f252acab9,0x77efd73be52f95cd7337fd79be5ef7cce739,0x1b2dbe4ba0b59923e9bb8ad300f5111320175ae126a8cbbb052c3bb1a4c1bc8a389da8db0558a83d99af4a3cc6e4449d8f0b4121e94add2684acd2bcbe3ced7657ef6298939eaa36354c728d9ff463b0a1f523e7f743a7f5bb5117b212086b151c2d1009cbb9d517d8b777aa11fb5250575c359ed40819de868d43bf2ca5eef9267419d060d0287c843a5338d8042f5831ba3c136381388aa811b15507d786cbbb0870540ddd1f4745d0c1aaa3925e28bd82cbef1cfd9e67238214ae674ad55f9d959034840779009155266256fa7360c2b1413adf619f75077939f36f5bead97b02cad902226d95f4944a99b3e27028797b8e0883d54a0a6fdb54b029fc27cd3261c34ee49cb7645a1887c7507b3bc360160bd1c809da5b4da5b2a2d7ca49afdc251565151c0e8434e4082d4b89758b3be3492ebe348325a81d12158cd4529fac296aa20bb58c8288ddd801f29b437ae93ad1b8ab35f73bff002685dd12081896d3fedda20a3b82f299460eed8991f51d3bb25c787f4cb2861a96b1b18948231290b0b274cd9616dfc18b971b29cb82344ed3e14e1e6f901f9fe2031ed3a43e759b15ad9b0680105ac0df43b7d4373828253c89b1c3b48325cdfcfbd09d64666f427545198df9f59a3f186764d62d6ca5432f9f02ceda86174640b3f50f85030a3098e83f64218a28c5829080a82468d274193444af93518e475ac9179ab1b49ca06f7d266dda9cf4e62bf78ff4fd02633cefb1b9f01680d7302fd0797d9a5015429fa2855ae80ca65fc752899a1b8a2a73ff03222006e44914c54bed0b60c0f5c20f06cf93840ac14e953d6ca41bbc81a7d2329503edc7b89b50cc61cb9d87db6a31e2ac1727754e9669d1f084a137da098b2c58369dacc6d820989fba197c26c8b177fb99af82335f1a2f8380975b04c76352e3470968f017ea0af170ae0674a57a35d7edd7e8c2f174c20dd8192a7622802bb4c36173d9dc5256fef7e3c40c03eacec7eb0bd7f7eb34929d5d7b417afeec76d675fddf9b45eeda49bec4a6c716c06eb782eb02987e5f5295eb0a155dbebb50eb5ae588d131af1eb029f627d9b2d570f1f8dfb258d6b4a40dd1e3eff40f5b5ef0957fd8f29da435d91e52c04577357bebfc588dd035517864fc0345a1a21a9d03f07133bedcf14bbfc7237b7ca15c0702e38606ae743df5ca641ba42cf7eaa3b19df826facdd34420a865b2dd2cc48c1b20fc9acee750a05590d1e1d5a9b35720d18ace5b3fa473dea9cfd7d8230ebd0ac72f51e91749ed2c4af6e1d1db8f5001b3e63fc610af5700803aa9b124c7d3d9672510785d45392f17b31d1ebedecb52456bbee080fb4db026178e441187d7462fa0e79c6548da4e8a6c79435e0277df1d23af7183c82fb30d0054bd974ba514881f6c93c8d7c913e6adfafb18b6b0b98ab03aa48744321cf643c28dc7d0a97401bc6c9ec37d0de4c5653b414b53e379b1e4f608de6fc0af950906f2150ad61a56c0e5df841ff0835454d5ccdad197a3796b21a5e06e6e1af863797f5f2cc7b423796a059d1878370fa446a5fdb036a4adf24d78de75e53e7d4e13d54a36caec7dddfc384f57fd05fdd32ca6a59d9f6a2e4756eedb047d006b7dae52c72b98ede051940c08e765b1c6efd37d2a86c150c4175a13c50b2f5d2a72b981fcf1b8f439682443ce01709bed82ef2937df9802948ef5ff8f11afa9fd2fb29c79e7939f72d93bae022f54b8b07022b049f4c30f5f7ca77af53b7cd6cfa36ec1c095d36cada4c0bbf371c2609f538ce4fb1bd52b2f6e317f6c1e1c5216200d64748229a1fae16a3162acaa797da0b5491beae0f6995c7c777bcc700e743e99453b96656c20197010d9e6603be0ad1e8375f05c1d6233a9c90db8f43c98c83ac6d1e45d6f4fe927d4ab8e70b889cce2675dc701fa9c24c1b0175bc15064f6cff012800e00798b4d40f51f2aadf15137fac2c802d4264ef320b92cd0b1b6236c415f229a0a1633a319c336277be519ac6efee3a72fb4a0d61687d6ffebd4bec9cdfbf10c210bdec1538549e7f42bdf7f2fd3eeaf4e667ca05e2959878d266d7ad7cc84e8ccc35cdf767c79f252adec3f79cae7de97cca9539,0x77efd73be52f95cd7337fd79be5ef7cce739,0x1,0x18ec8ca56f1d3b17d214083cadeff9ce092dc0a8868b0c4e562c63b08e563eba30bce4b3bb2f0ef56f58d03b8518fa924db669265e1a8ced0959ab399952329b61575a0cebfddf5bfddd7b23ae220cc25d30f6125f8773269a980951d6a521cd76209d42229a0df95457482c9920ab51a6248563112a104899ff3105e63b8eca4bf08f8ec647ccd3aa6635118ed390d23a85f2d63d52f362b4745afa3ba9a4e74601d8cd9d89bba0a908d3b4e704ea435edddd07e18edee7f418760e926227cba1b30f2d699662573f23c7bca733a5aa13743f6753c9ddf68a778e63d8b4f6772f1006b7a766b6e9fa16cd38e4a4bbad3b113a1c3237d4dbef60ceacdd91bdbb3a736eeca16b51674a59614e53ac455d1d45d29cfcf01f4c76176d5d9683c40de8e909e1fded5ae3c653f12ff9763a51a29fa3ab6afcbe674e20625ed143d4237b5b11e70c2ede08460de47335447306963ea6cc318067e56abcfecec82253debb95bd39c1f312ba3a604a8d46a079775169d831877c54ceeeaadb21508826c06a9acd2f9e0810846bd2b3a806219ec13108f4b61e8431f2123dcb7173d98e4eb84a06adfaa61cec0ebb391e7929d3b98676ee99b29821af8c1bddfbda85fbddf40a017b5198cebc4eb520f580debb8d2264df631335ec4f6ba3a8570fbf1d243162f192587e652d6e358e72cbb3f9fc3b53abdf7235dce15b1600e3bc75560dd18c06b0a1fb3a0bcc6031dcaac9300f307720380c75f91aec10ce97b43bffcc14a404a595dcc3b2f907012b63fa5e1e2398c07499083f27eeecc9fbad5a08ea5b7b74ab4513bdf7df045af597f35f5838050d24e4ebf62c0dca7cec7d035443a16e3ad39743a4b761ed683a4a67c984bc4b11512b281181b5cb8f3adfddfaa66028e5aeb9626c1369965c294a38dfca0d8b27cb5e313a283ac6bc001b5253a0efb211218e40e5eec77e887bfe9a79b4d7155d4c91d62e481e1770fb00c7ea173f44bd01042b1c18c80ba1591c179f413f18da8f5e0edc635dc7b7bca942d45c8546fcfec93b8b1a64901937a82995529fae18f275086262a9280f78dd49eadebc0c1b0f5a0cae63646370455a4a1e164da3c629c68912064287df0227d7704cfcd83fd99b315c82a00fe180f932e081e3713d0e1d92285f822ba8c81cadcbf5808d0e7d61f06f1a841760a25c3693117f299172f82f9937b9ea9f3bbbeaedcc1f41c86bc5f7261ecf9a59c37e83249064d46ef867d9186129441e7fa335c6d19f1ef5ecbb85da4a9bfdd18b7ea18e51fba3b023869a1b9594c62dac1571381ed521d7f21f03bdcaa3411947795833fd35455bcfff47d15a00e23de43704de10f8fa6d9e8dac71e37a85efb22a2baa42e6bd454f3c2704c408aeb10ac857c171c4e4679c7b19eb62df199938f8641d79eefa38a795c78f346382327e6722defef414429c6a28fc33cc7dc83113bf78acd0e182d9a18985a63c6f10bc687c3b8c54c906818ab471e3221c5defb94e2e3462fd506060f1097e9f265ca35e30578e2d238913852ebd9d1400c5bc6fdf9f34b594257f946356c3508cc7ab7bef81015eda73fc5bf0d4df9f7363a82e2f24dc38f4ab59c4ef2be1513f9cfc5d2bc7a3acae8efff028eac07ffe8e3b14bf38ef1e0e2ee24d7388858e37977eca8b20e75b487ffce4fde4208a6fd09c868be183a1917eaabc252fd838251aceaf6b448d321bd7ebdd2d1073b8a33f53d45402434b8a0009300507d00143418cebd8967883756b0f73e463d99e41be55d56714d232cfdaf171660be9b663c85d9f363ce6853ce54e6ecc7aeba4aab4b9a41ae56d6ed7b5192607354fa9ccbd81f1b8c556e457c7ba74d2e30177abf3cb31f1cb47e776445d01493d95e456a599dd809b5c3bbd1916c1c5c207d54dfa6268dee92ef332ffb667e6619911eee3754c772277ee281e467730bf67985e16617e87129564ce57c078088979f52f49137931ec1cf39f7731eae1a6416f308c14d7e5dfa13c6a17e591dc4d38e045bd803e741084a80276abbdea48e26a723cbfe9faf2d29324d11249aa2d214cea8eaf82998a14cec0031c49fa9b5f72c4fc89c7ecb19ea75edefcf044c5d47caa74e279a8f6e89425bbdc43b1d6fed7bfea49db63d438493bc6a1d4447a23a7e6b9089fd05389e6d978e721f76ce71e386e093cde843267698e843a219d8d100e90b13ff5b743bcc4ab2112febc76e59dd0ef29ac5db7cd75718d324336bff3c20776efc3ab44ea8c738783f9de85d39950f1ef9f3d2d979ff1ed1d3a7fd42ddd312378849fbd9b4935fae9203c7b89c8dd86d870668160d1490ab423d440e5bc52461c1d1595adb80fbd9dc669e4e8a200e7b90eb74d7b0e50b77a2d398ebee4d5d98612de9a91f53147f945e55a9349c920ef46b589f1cceae6d6b8a1391e81c15281f70649710875b239c210750e8e9b872a407fa7e0ad9427d8ffb28c02c6ff20fe81ebe900c2f396581dda4163c35bf14cf5b871237ae03a48743774bb0aa77211a4e231d6c441ca9affdfd0e2d98786c4ef7c683e28d55c382f72c9df8a0e7ef477bdf273a8ed3b2e2a4155ae213850ef852f6fa9b7d27cfe45f37b5973dec2331dfa74471afbc9ed94af27fc1759dedf0aa0b90733deace1156ef76e4b964f96d43397159b86dbc38ab5be158e3ef17e236faa36ee65bd7ea2c5d6f6c65bc38f15fcd553c78fb59c7e30ed606d463c8cb37788ddebc5bd788bd7817f70dd89ac19ba78f59158d9c49eeb57b42b320147e70cd0622bc11710cf5a3e823ddfd0b83ddc538a21a3cba811840ef259c579a93c6e9e2f677a15ee7ba1e4ef724efe2d9db2d09926fe5c99469378d2b56e9c3a6b58632d5d938132906c0a4fc57fbf6bc13877a7de919e9cbdce6ba37d0e3277895cc692f118e15ed6a03a6e4f71445d1f540ee2f9005d43d3461b3486027bea353815b444335b8843e0ef7a4083dd8434abf4d51ff79fe828aa576fbabf41641cf668719993aa5d9cb4ef62a70e465ef8036b5d180901b680ead1ec2bfaf3ed04ae52a333fae8a94094b74affddf28ffbbfc729572f7f79cfbdee33210857333e97279ed72f7c43a514519,0x1294cfff135b8e9ba5f01826bf798661affee1094a55c967e0795f25284ab9,0x7c7d2770d4ddad1857453e87bc09c2b722929afde4d251f70ffc0d79084a52cfc7315f252acab9,0x64745649bb08a71e39b8f09be7f937f8682486e09334c1bbe6b674f676b2a6b55dbfe4ab28c332d4e6afaf8af3fd8877b189ed1dea110b6b1061538c9fb8d2f0f0f669a77aeff6210267619c977b68f86ab379084b2d42e3932010c98a15d459c9b516094ede07b6a6a6b10dd29712c77d20ec4d6d693efa878266c6f4ddb7687399ba0e7036403b5fc2b83906a496a4cd127971e1f7c128fef77fcb9d635b18b8803891f44a1533c3651df550b9fb77d7a9e761b23402e81fb8287fdcab2cb7f931c1ee67be5d6c880946c0b78cc92cb35e2a36e35173929f42a518ddf509aeb36a38dd466ad327b9e67969c40b3885dce2ff85d917145c92df3d6ce7f6f940a6bf3e13fb6ed6dc5be9d052c39e174dcf3e67d5a29c265cb0478fe59b107944b8d3776d75193a8c6fd0a0c1a03e8bc789a0b1cae488f2a5763cf355d8af800f07631225df85eedd1fc6efac87e97cdedbb243c1f5e6e47e803fac7cf96333cfbaf210fe0d88be745e7c5f2e66da0b9299b4f33f7dac7ec6febd3c96ef1f8b2203c51b5121c9b80f34d9b686eb1037ce0c63019a8d95b35cb14027f712abb6d878cd4715c8673f28634e6be1f718d7e2bef5afc671afc78bdf2dfbde7679369e9cf1f3e7dc7de67f67338f5afe670b6b96676f8b660cedbdbff92547c7795f252a8b39,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x98d5ae1ea69fa53e857cc63a8799fdcea27aada4a3429286949f98b45085a1557cc4595bb243f20b7ae5a39c9fbccc1aff74cf40b38fbbfc77cae4d3339318d267fd75be66f7c996b9,0x17869ac40b8abea5358ac5b8d3b254ee9312b6d4c6043a7e9f958b92c42a82f6dae5ccad17c2563a81b8e4c4283136c7a78d7045369a43a32e2352f5cfc2de959e81bf5b7e954bb2a54536c52eda7b905ccdd6ae855ee9767ad3a65f70490f2e8d06a3658042c782ecc8d1a9207c5ef61e35d466245adb499f3335026b82c5634acb4ad2dfb5038bf09485d1fbdbfdba66969d2d647ac3f920e29ef9e93982179737916bbb50a4d157b0130f833ba904e97ca42c4ed8a83d3a743f4cb7ea0b66cd678c4f3b43875541eaa8a41e3d4daf8eeac19184cf14d28754d6335de36261b6bc7ec638c98a42a26e9f6935d6ad15dd125b99a840746d931e6397d331df99dd1026b02a6207c7340dbc834fd5261fa544dee71e974b2d8eb409dda91b8db2af3f9e0ee97e779fe3b4db0d04cf9e2fbf94519d3655519d33f496fe09eb14dfa1fd30d68d6f86b1bad608a63f59da68b7611c5e30efb0ebd51d9ae697349d19ff3a59ba6dad197e3440f62075513a65853d3311b2c9be953b15d6d443077179e538ddd058533ebc94a4b2f6360ae07529a6d6c0a403de48a92ba487da7de3942d9ceab1f54b2c06334d32621de35e88ecb4758db4a0fdb8f5822d46a80741104c0fc202136bb071791c41270e8deadf4a28984554c155ec7328420efb3e23f85df26ee9b0c6a5016e94f9e5057cbd669eb7f4e109c55480d4fea1f79c11b2124aa8223feb8972ba411ddbf0845e9d5f5f07db3fe6e45a919dc9935f89e567e0d1d3942494a95554c115594ea60ae6c53735b2a9b8ebf21f16c8cb836b615c4fb1cc8da0ba7ec740f380064682e674eeabe1859dd704d23c7b69941c68db7e13ba247ff6c0954cbe2a15078d714d32d3f044fb0479922aaa756bf253f710e8b050bea8f0304a98216c04d4695723ba65bcee96a9aa459727439c1a31612bf92ae8cfecc9d5ecc8d5e6a334a68f9b217eb0d566fb3b3ccec7f7ed9830c4e5bbb1ee58e6909acef8bab3c4dd606a669cff5305753ea0e7537c1737bbed0d27eb8e9d7dad0f9176d6a2d139cac9113bbe1c2da3ebb5035a49f297f56819b371faf6e58d61f2f2d8d81833a77b2ceb2a8e1b1d8a759354e6a48eeec8cb49217418aa129e4c31546bb99bf1548aeca684491f36a98267d032eeb1781d5adbd6371953fe371ac468ecd69538411e2b2c7efddc4148eb4f60cc0ba59c851444f71714b6d98ef16a347f16d5cdbbb0c6117aa6b253371da7a9ca37c3994c0ae24ad60ea95f4cf910c2120218d8776690a0ebbafc43f61d0659c3ec131f4d1d0c676de976f5d96dd914c1f5df9dc9db519bd0c3d6a26073a79830ce26a28fdc26e9518ca396d25d22cf9dba47638c29eb474bc7ffeef5df31feaed8a8dc72ccfe1c43bbb505acdd1df59ce8ecc4f4f818c707c674a4263905e55d77ebc9d60b6a44597488438b0636dd03f78cbd48b0726a73a5edd2fe4169ddfae34376cd535a8082c9a1aba27fffff547effffcad731df20fffd0bee26fab8281ab828ea97b7380bbafbe466f4819d63a6f0dbeb21f375917f30f99474db92faaed9eb5c9d164dcb7bed9b4b13a1fd0aaa75fb3f476c426c9b05a817974d0d193b7faf7a1c41df65355daca65b939724c60b2bd919496b117e7f1761aac3747d9bef128c03ba47fd3e2c74b63557b86a7f9cdda2c0347621ec19542c96832d5cdd7ef88760908b0878ec4ef3fa8aac0acebaa6915170e18466bf473a9f7587558aa826685378059c0e7924010a38d95bc28acd5108fbc9130172918351a8d9d34dee9d10d19e0309ba2b765a6ec2b84a0bb5c250f861083fce9f0fb334ac9987ebfc06ebc1267774a8157a8658c7a125405373b314297f35096ecd984c910e2fa53b0e102c37ea4cf58dc54290a81a4446eed21e958f97b1a867e62d6f8b356699435b241bd6d4f1ca6fa98c636354cecdb0f6ec4ca363432342844a1929c6744bb184197ef99f9124ad32304c42b933c83d8c1fb03b7f9ab1b34ab03f1e06174274d5f9656d849f7b544c66d656340fd3990bdd0a2c0a6ba96195c71492c50b48f76d64923dfcb195ad60a424790b3556f4e7127df5579826a9b07d49b47b64763e5cdbcacd5949851668f960cfe1977e10f19dd9435753bafdb76d76b29b47f304bd3bc6cb63b996d6fbbe7d30146f7b75b9bd64640148894e944e83a3a77f08f58c5af5b17f88beb8c6ae11d0c352b7fe9371808b6078f92e14a3e859c37b56e1b74060d4d187658da611bcc1e399b005c7301aab03d6fb41c88a5f89f285bff7a6bd8b64c3f75fd0622a7efff0f94e2ddc9c0ef97b43f2ff3638df3c436e783fefb6a7aeb342251eba942c056d8f385d689360156b3859559c752abcdc21336e1d487d54f4657ed34cf2fa5d92fe74ba66ad8bbff34e56744f618866cd4c138791e35b5c8f0fd591e12b56478eab9d51c1a4769903eac9770d9787697c1cf22bdb41e555678e606a313ebb86ba38538c1714e00f93b01dd5e381871008bb821efa889e39335ac3d109598e02087db15e0193f39df52bdcef7bf565228e04bd72662db1b208ab829a10dcc2fd16d1a0979f95e2b2750d4681be64fdaa89f76b991854e0435e8ceaa837a509d841b93078b9cb35087a8d891072585e34ecfb95ef2c3d7bdb208f564116554caaafb6af4595d75bb7ee2a155918b99d8a82bbee72d719fc913a19bc2985369508218200e32d826a9c51fc3be6bdfa1b7c633c83579d1a9ff9d365125b4919f491db1a91e72452dc2eb0627dff29e39ef9bdc7d57ebb3d51e29a86f9188c406eb3c577d629fe57dcfc8cc08a6046a7b2ca89d20fdfab6a055e10c57af7eae396d6569044b1fab054d10c6377ff3ec57ffdead7db8c66f44667240c607100797d7d7007e545efd401efa83b50627e19e4b7d2b52a5d18f25cff73a0456e6aefa60ffe9809a61b393d8de76c8ea2b84e3dc2a969e3b8f7c44a773a0079422b88de843838e9458e2f3acdc68561bcbb783c41a4c4ba592e5d6f7ea3a4494a9299253a4d14da6ae67a5f22c21ca2b9d46aa6857ac81569b186538f11074914bda4ea594bd2f120f211c5563f9ff990bb06b01bd404f476774ed4569278bde9382a9e1bdaec7f3d56b68baca897327436f3aae46b019b8681ad5dc903d1fcdeb7a37addff67d2b710b087319c519db6538215625f22f4593c61195eb2f9041a0eaf258534b52d1fdcbcedb6dfc6efb710ec2c37547164f30b1bf34ee49e019d261bab288eddaf8544d63f8e0917cfe48be789206815612b5ff37da3dda18db759e6f988ed58fffefb518eed3fe57199792b00b0b7abe0594dff55831e1ee0c7a36368994317148585062cd914fe690ab194cf6cf094efbc0cbfc02c2ccb00cce3fadc7538fe3fd6be779e7d8f17b1f78b93740c4633a2f7bd71334b25e844d69287eb41191089d6b2ba1579e245c0ff39d64e69d4c3ab703d21402e07f464be1e2db17ce990636f9528cbb5e9384fd7ae23b5943faa33c961a4ff9a17a4fe807220547f72c40031e85bd7a84639f59acacf350b56980c3cf5b7503a7f23ab42fbc4793de9ce156640425d5cf1811699ba31a4baa1beef2d96511a2475003eac5271ed5b1ad515f49e55d3f9fcda28c4570996fb1154e40ff3eef7db45f8e69f0f5db0f80b42f92e7364aa4a50d70ad7e3b8f3e4297c70f9a1085f2d9642a9,0x324e6fa3fc533e049e0ce82f89b6ffe2e5be37d38c3815878ab5c552074d2f4606a988858e96703f7e5672c84b0746f7bbba21b32d643a683a9620e95f4e1ea19db1d96091b8176294c8213aec18c41ca1a2f73b3c14928f6de55e36f2ce07c7da86fc1779ead0617971ccf9f33b745e7b71df4d01e5c079c20d7157b527e39ab8abc20f0d6a716efa8c2d208760b60ba9586155ebadb1496d6d887577530d96bb8134249ca1ab1af1abff2fc8a573d0d404a03e13999a6001ab532c42ba95cf4e6015e54f8de3393ab0c9cc142bbdcda076dc7ba43e0f988be46dbf7a635df0664a52d5ab25f214f794a3277a13d6b84b33aab9f734dc7b9c76cc69f4ee9f8e1b9f210f9f21],
  [0x489ccbab7f7dc301a0b38fef8a93f1cdb56f62754e66f227ad3d16bd4a193cc8367e5933a28f49f410a85ac0eb02939bb3af35cda3d7ddff5cd2ff26fee10f6c5cffbaa47dc32b9afc72a9f252bdf25,0x886329bab0351ea979ae85b2c73059db3d1438c29e6ce1782b4eb152659157cd2b353a94a71cdb4ce4ad01ae628145956550240cb90d94538ec53cd986734877c2687bd79afe94339098d9df252966b934675a972b7be4ca9c964b39,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x1,0xeb3877977763305fab9c64dadf03a0e01a318c08ce6b5fd145826047ae60c1909b8c48bd4ad6596b2f5dd9b23b98368e1e4c15c80ac8276fcada9d3651cc2b08b03b02a9e1d2d9098065c7a2744e7ba0c0b22d848b3e399f4511d46dc685818b07d63fe217788f6c26e66395a8e3a73bf340d8cf6863a63d8d0b6d50d83f7b960d9d4c7188c3009c4965e5d4ae8c4ef6d3158db2587311c371d7ded7d365280906987cfb66d54fb63e384e6d29690db9b46b9cc3ab4730b6ac7ec7c000cf4075077a32c7f7616e52316c1a0a9adfcd184dd3211713bfc59b1eeb98fcde56fa228815be0e8c1daf56f47735f4700c75f404affa1a0ff7f57b33a3c783774a29bf813356d45357a79f8461f38336ad4ead3fddd8c2fe86f3bed593a9ab6262ff5aee8d099097dce88cbfaba230bbea19b151f0bd5b0fdb7b7bb842617b8c31fdd5bd4e936b67eef5efb73a1b701c6777d8feff756eb861d26fd66aef778379285f558d775fc8f57f730ef1d7883e360c73bf0a3070753bb84a155f47c7233edb12d031c941fb91b89f74936bff3b7753f1a16d0d4cd00f1bfbf80f740c695abc0b2f19635ab4bafbbce06e3716a5d42698002743f974fee4658bdb66794e8c5bd9222feafdacbfabf6b1f6b48fdf83fabf6302b54e260ffb63f56c75abf1475e949a8eeae99aec64dd6ffd6c4274efecc155780d8989e5f7efe5ba38372e00e60d8fde35216943f54885053770001c0dfa1a8282cffd1279409e324bdceae3ec05f1722166728c8dcbd74485cbfdca59db1fd8c974c6313b196e4571a60774838df1dea18930e4f2f7e3237b234b55f6215ebafde86b3d36b948d44018d35a618425fba10f3a94789f89b67b90747bb7eba400d7111c994cfaf23c214078930d183ba0cce966237bd046f63d97ffe13bb01379718447b7c9946bfc09c2fefb9d0df6f776dfd19e1ffb33b8859c79ac457980ab8ca70ff655ddbd23f63e3230305db4b7e8f6bbb8478e29bbd6f3edfb7bd82f3ec61eff22740265fbcf7efd9dd930dfcd366eeea493c46f770e537dd952e30c92238795d55e3edcb8cc03b5423a0720f3845b188f1d30f3bad9510815721037e89ad740c7e6008d8309bb3fea536e3eeeb26bc8fa268672e1d633617ebbd6ffe198a6802c3bd4a161d17058742367546261ae7e8faf861a0148b4aeb5ba556e5a476c6fe3885ecf691d597e88f848c9dd7ec4971d30c7a5fdb9bf5be22e2b4386bd5ecd7bbb3403bb5f3ddad894fabd83e6ede3988a24f28ec06f2627b94492a23b57beca0bfcc53b06a446b353052219c946b019f69e56269b5e945f10b029afe72ea4183bae451e8add7a69ed76f97fc6dfb00393a21399f86bab24e8af3f0defc13a0d16309b2b9a045cd02ffce92edb7ae4303da8478d07c9b4b5b13602cb6d48a53f45d136528ae6eed3eb41deb4c70ffb2c2f641ffb4a77f6028f2f6bf32446c8f18e5b25779d99e87ee1bf321e2acec1a85ec696f382c76e421fb8de92497efea9ad7f54cc7cd9c681f5054e8f760a3c8c1983ff1fdec577e573a365663d1508d45c8fdc5d4e4098b474d1c69cafe4491271dd285e74319d3effd163a77d8572ae6e8dbdacbe155d2f6598b4be20aefc550e98c037fc7723c051a09d6e38fcda22a5b1b79c6dcb226a6c8857f674639ca479039a64bfff99576342655b06181b46df3dfdf5090fa047abfe8973744cf760c71472b852fefffe4bac45f8dc6582a3ba43d7592fe41db0287f592fd002bff9e858ad67a6541f8d83989d661890bcc43f68e7f929b2832e3679151dea1c929c60e4e93e8039c3601c9de418954d80b32fcd68de259a1397932ec25f7febe9780171b08831e1717205b04562fa546dd514bc19bd6f03305993684836d17378b67a88969ea8fa3a21a7aaf80c10874aaf14b6a0d51ee17494d91c1ba325b2479a89eded4602712d6eafb3b6529cfa689132b6fbd2308e3234c9b2b79c81ed24929b7f7f46ada96db31eaabe91c8a34589e4bc16dfdea76303282d2caf22f27cfa88f0b741af0f77f164ce3606b986ccb4a6ec940c89d9e274514713bab8dc25cd3953ed2b7e8bc9eb977f48ff3448e99faf33da945becbd9de8e155849036fa39fac3d237ef2ecf5dfecc78e3bf663c57765e2bf05ba4176add228e208e9fff9d562ee71472fd6c6ff1aa133ced4ca308443a427b4221dea896235612c463a45118eac8b72cd118ef5aa231d59e23ddeb507d776db072cc6efb4e185d9f6902d7a54f6fe8d7d100282ed5ae7987b2784a8dd8ead07aa26a2c4aa8ea6578f71dc5818e6e23d64532d6b8bc781e4577a9eb22bb57eb8cfdba318f76f50ed2dd6fee8bf5c31685585dd15c305e9909358fd80e072f69c4d7f4fb6fd144f2bfa2857ef4cab7fa622c4608bf60e573961adf22868ebecefdca1bbc8cc72160c4d109483f63a7f5bf9510b7dd4a8fd419ddeeda52b4440c96bd97049236fb22a6353ae426eb159615f0bf655474eed2260e19530fb7e8bf8432a1a71d70616f0bbe966cbfc61066c2563ef0c4b2631d386724762645d8197b9b293e3f737cce412ee19522fd215e8651243d275b7b57b77bb84b7b3f447bcebc9eb083a2b6a1bffeff66254a3b7de087ea0f01efd1773737fdb611366f27c671fb454d6a490e90fd07ac783a4dafe5fdea5eb4d9a462dec750fa9d7293f1ec80af10f582057d2bd2bbe3a2182706766d599d8926c6f8a8480fdbf75b62cbbf2ebf7c50b5f405da3e210a0bd3fed038e0c6576b4f1e92e7c82245dd29c58232948e253a59d767479cb84f8155444dcb7eda2e8806768aea5bb7dbae164398898756b377719fd5ecadb7c67e54c39c66dcd8e3da38ed035bf8475c44d7a31db310cbf6250c7018607fb2d002b5650fc51be8adbab7feb806f249dfdaca464f573a295a88d05deb3e38830516fd98251d2bad09013c18b73f9c2881dc8236c6ae76caf2b01ba24fd4e892bfa9c367ec94e5bf65fbbb8de857fa5ce1646ba247d83c902f44f9c1fff3367e55f8bde78dd88720e77fa4c9102ba290bb8d4c6712211cd585d63c6952bfa9c3edfe4a6ffff852ecf93539e5c5fa596e859a97a58ea0371c4bf6be34139107796d63cf4728232867913874c0f7f5acf177f2dbdfde39007af2aef4397a07ce40aa57705b17fff1adffedf8a8f61c0965ea0fd7fe5b208ea666a65fff7b9bc3a0fd8a609397ff696c68fdd03ed662146aaffd54f3769428d3f6658deb4e85139bfa6a3cf23dfd68f795aa00fe126806c8187b858c84ebff7e7fefe8fbfef012faae64abe5f04b7e27fd85017bf9b09fff8131ef68b9388038a7ba316beb5e1d5fefedf571a6c28e4e64d8b24d8f7dac2d46a3bc192f6353ab785711c507ab2967458b7153ab2deaef0044e911e485ace9b31b799c5eb147c157711657b22de8c9f6c673b7f0d3feee63c1effe4c656b616c6dece0ef6250769b006310cdffededb3075c1ece9f9077f6db9cfb7f47337bff8c21663bf803947b7ee6a82e248faa48fb20a31d550509239497673c40e5fe81cb41e4a16d8e2c974ded7c56a7d869c3fd9a416e50611f2b22c98022225a646fdcf4ea449ec6fdae31f7537ecf77aff819c7eb9be37e2a95997e5d2b8a381fabc1b73852edfdb146a26e3f756fff5ee0d7bfa0dbdd3f83729c90b0317b402fea563ab6385592e2feaf638d7ff8cffbffff9fdace931a23ede226f96fe52b7fb6db95ae80636dc1cabb0542adc2afcc6defa6185d14481115d548ad20318d848c0060707747d401ab338501a2a0fa4e7f2fa81cb67f2fb3fcb93df97d7cca8797df6efad4bf1d321a884d14ab4b3936c4aaa9fc86d59ff900853fbfa147643347ffe57a0c5bfbfaef3858c6d7c1cfdbd714c0167ec2a52b9d3f06edad73fe4cd389a7ec720a98569160dbfd81d18d06d1dfde2f9e2b9f0ff173013ca3e4ce0f74b839167fcadc1d35d1934bdffcd276fd9e7e5fb95ec2109a6ac94b32d76defdef1a5e3e1b996db34adebbe654a9bffee7fffd19,0x258d035cc9c35cde3a8aaf1e659c95cd2f8e50cfc81785f212942b9,0x2b7fd75be5ef7cad6b9,0xdd598987a9f8e6ba890f01eb03195b7db8eeac74badf57b4b5c7cb5854a038911d3045a6ffaf179bb8a48dcc3c40d507f33b55cc4070af9cb821714cb7b10ccaadc45758abccebd7b797af6ac071fe5557c1b5af2a883fc7728ee50ce3c543ea4b3c2a0808f130478065e037abd8f0f50f3c68778bf89c5be20c2dee0d0c6c76aa5c7c73ba822ead32f07e2bc75606a3a3eabca23bc90fa97f8638aa35a2074e1deab8771216c30ba99d2caba50e159655eaef1b8eb852a9ebbe92bc4ce14711fe881c3610b65aae8142aefa34e69ef8fe988d7ba3b86c5e6d8ef8f71e2a31fc0e90c3c5cb3cabb5d24c82b1c28e1c1ed40d882812f31af311798d721e0e0077ed956af68f4e433be2a0b172a00302f7938ac89f8854aeba72f9bfafc9c96cbef0184bc5f2d38d84900162bf99c355171d5e5349f0a295601e55759574eab717dfac05d8eb26abc09c259259190855356fdfc74d8f4d79cf9a7b8aefdc21f2a4a5b8fdeaccd552a7de7be7d2b9,0x429aef9096bb03e1305fde61980398d2108666cef7c907ccfb00ffbb6c5f8eff1e7dcaf9667284aa9294b39,0x1,0x1328e0ed52fc3142aada1560458553a732f9be7d3bf7101a13f03cf832aa4ab98d8f9f1e6734d77f9f252fd8bf11721bd39f04a50ae33aa73953df2b9ae4b269,0xf06f8b7b9c557a4e0512aecd16555a2e5568b2efde4a9396988225d8bc0373b8d973e81139f2faff04ea7e1c789def8261978ab4e15493bb9e2965bdf1df0f8d739fe621d787a8db045acd1d5b841d4d5804fc734a70febc7362ac4d8536f34fd0aa53afe4304ea8f65717d958ca13c726a9fea9a77e45aab00ddc8be807e556afdc67f38b239549b9661ed05a2b762379bdd8a95eb30dd72567f19485da5e9a4886704a479dea024a7b582bb298e0dd02c0295c658abcbb4b3a27229f90e3bae89c1439df8562330f7243bf71271ebd8c878ae6e99fb436c04a6bdff21df52cc10672bae43cff7c8795f6f0bb25795a98540a7472aba4e7f7353d3346f92289cf58fdfd72ba7e175c39df8563e40b12aeb5d1058332e821ede75da6cc38604185dcc3fed7c0e2f559047e0dcbcac55938d796a704eee57e2af45792cf1eaca2e0a861f004153fec9eaa4a4a83ca80b846f272812ad59f1f733b44fb8b8fbe55e01c2803efd141b3c2a4152d5592be68e077caed3cf6c7a9cb4c88b5c35689e780afdf3b8029efb65bb77d9c4b009d4a52f8f3b07ce74fa0a1526ce851ef7f976e09012ea03d58ff32ba0579f7d852a13a83312bdc17fb457b6a3e3a3ac3ff5b659ffdc7ff7f339435fcbf27aaafbf9c75c843e67f3e6519,0x2bd6fd5a35729526b1d4740838800692a1e9ff3d41107e1350a86c11ff5f58c2ba2b1ceca386e96b01b6b210322f446fda4a49a1b1135d0c628e3c2189b637f5e105c696eb89b2b5d771ade6a1a8d9ff9f6cb21b3b8c747af6412c2eebc4d1e9ad6439faef7e52f6ec475beb95ab4a5b475e5299386b286e5d08f41671bd1e7694488f837a2ce8f523bc7ed265befba2b309407d8b3ee465318992d778eed31bed5e201ac4d0377ce94f69e24f6760aca2a98803be0465db84fc9f68216b019246b232a180ef123de8f4f3070ea28c87937c381c32630de07cab593737a53751378bb0dcc15bf918339d6a10e6404e4248f94dc8f7619024136b0246076b3c7ad1ef2391fdf7208302b2d3ae6ef444189a74069ce45f6bdfc9d10a54ba8ca57be56b02671e739f794ff90cca69796aff5285f252b8f9b03ef6d0ceb4f3397c84f9af7f1c734f8722e7de5f813f794673efe725c2d3cfef75c69f77f8b457215cdf217a2f9,0x7fe31698034679af01742b99631c605e3a8a609e8db601d4d28c0cb525f87b6a040fcc8a188069450e2d6f189f0604df936da7adad1b687894c6b62fc160abadef2d2ff7cd2530697832ce675b1733916059f299ad797ac35feb96ef9a795f252acab9,0x18fcb287232d856cd5ff07c1b8f41045a5f4c77e8bfba114c7abab1a8e4863ce5de75384ecc6333cf92e938fcce1c38452ad7007fc04308615f2275210e59de37e4f51900e002a9ac4601c7f97497fcca5c850255103df7e0999a296103a26e8cad98629d7e429a4aa50dc01e67880b3cda83fd9c74f77147a6d5d30679ae886cb1b419b76f7ff8e9afe707086fdfeb8b4f7ae90caefdeef1fcbf3e4a51f7f1a7cce1b91928425f19ee4b9c75bdf3e35c69,0x2218cabd681501afbf109a8694137f4ce4ea56fc0ae67e1d429fe0d5fb6055acf3b58b53fbeb708ae43781e502d561ace16d7723c2f90cc3392aeb5ca57ffbad72f8cef5be4d37c964af9],
  [0x1,0x649e7e39a8fc10026467d6898493eb14c3098e933e4c459e4b597ae915f3987134fa71e2a579cede04c2b41eb6c0935571cebfef17882e26869a313e219d921f5ec2935a1765ff7c88467e894fd7a412119e35a8f2e80f9cc4e0368cee54718dea8eec1ac01b78c246684761fefdeb3c5883bd1ecc7e1f80047dfa114db7f01bd05f6ab42dfb9dd0d12b532ad397593e8d3bc7b645fc1a64c320aa18da0421de2316a41469efeb64e077bab801eeeb6a98b17890f908cf8477bbc5c9707eedb5a4bf36621077507bba2cd32c6462ba85129178a651bb49bff3117c7f85559990086a6df63c9fbdfaec18416e1413071ca9831f15995d0e00077f5e471a1f6f40996cce15bbcba16e4ccce621cce4b34614cf88e3f2fec00ba41b1ddbd0501df5c5cb353a21da6dbfc9744b4addff0db1b15ce261a073f452866d15b53efb3451d7f8997197faaee97100865effdb816925cfe80f6ef8beeb9fdfc7d88257cfa9afdf0d322b5483a6dfd8c9fb3324dbfbb5b9d6b051ec59541b36747b1ac0663f0cd505eb7eff756eaae3fe4453a1ee87e01279b757cecf2d8bf6b022a7460b011c160917cd4613661606ab930eec465eaff7f0c5eff39c4ac782b88932c5acbb7ed1de7c81c4b6fd456bd69b26dc6621110494c0bd61fe090d59f265ae36cb5abe38260766aed9edb7434da0b260d0b04abe096bf5b84e1abdc743066b24747746b78aade265c4e26640e03b56eea1e09983ad5f7bb6e4f8469096fde0635f19d6b5e35ef0b15d8d807761202c39c8c131538de877d76c5f61add0507bca5bd0476bb803c9ec88f2fdad89d83bbbe19dfdf177e98232f63d7cf7e348fed7507bfee91271c0593772d7f6ffa3f7fb62eff66d2c0ecd36855bfae7f5193f7332d8fb88cde2d36faec02f8276a3d893e47557334ad46455b7d1dbba30cf59ca2493b29dcd67e39c17a76297a47b71af1c3bb45e7ee9344f68b9215ba41d30942d25e40045a92205834778c5108a1b08f01dd5b05f5e58f3d0c79158c59dcd0e2b2bb1ffbf48d16c6fc7d3b12bd512bee39595aea4c76ac0562e6e9c0131753177266f1493f0f131a413c5d37d9a3bf7b1c499dfaacfaf6b235dd08a0923b53ebfadaa2ab96b7f0331082ecdfdafe6e9265f5d904c7d0316a78b8a387f0eac21dd7ee9bdb47793388203a35d97daf8ebec77d8ac9af31d98eedfcb563af1c5b0fc35b085faf7d07edb33bb4ddf155fc6cdb7bc41647a977a808756bf4acfdcce89abca6ef1d6324fe8c26a2076a9a1361a9643d9fbdfb0bdfed3f48bd7430ecfd394c748d125972743da4a7649b62f6b7591e276d9e8c6fdd5f157daa3f25a752eea6795a952ee1208f27b88be2b4046d526cc96554a287fb2c9f860ca0b9d1f55eba6b372144daddef0ccdf4c4ec73bd4eee36759f2e889b8e8798b6c9c7a9be0544b0de498404c6df5dfc2b121d62c8c1ed5b19bd687453bd0c8f5ada8b5fddab81d2c2776f1877ae0c84eb8f2bb09d29de651cda66a1cfbfe2f6047e25c15b60eec053a05be90060779378e977b04bc2b601b5c48ab77816e35c63123ddab0f33918c726729545484ce5fa04d7b88486978e68d24f73390269ada18269349c1e38641656c8f63f98f7379bfe1a1fe279dd88998c77b7d3de1ef6b2972ca2022137ed9e39eff7295fab1fb97de72f0bbaaeb1a4c320ee7146c7e33b7837f854689723b1581ea9d16e3f549fba3b7a252a81717e896b31f5f24be057eddfde4ae5adb00bbc9e399c9dffa273e880089e4e80117f77c7a6d11a1a4412c1ab0257eb466546187d2b2af64cf18472b4cd1d2e8fdd5ac1e09639ab7e80b18eeec8ee4a55a383f474b78d66f6a560ba03e4565fbf10f1d69d84e8d9ba5e8792bb5875b26bc4530e023dea91b8fe8580e3ad00b571243dfe78d571c0ea49bffcb605769bb413318a2e3fd917c91f74c4566f932c3ea86f96fe9991d736f966ff133079097b85702f216faefa2d7f95e98f55e8787c4cead3ce10f392e471521471aae6877120f1ad0a755655b45e4ed2ab8caac5c645be063f740e5b6f818b9e181ac3d03362df44f9c4b0f81e0fb71179be97fc7d0c668555272fbf5eff7a27650f1748c8c6c544223d582b1ef29c9cd6fa05222b0d9634a4cc9cd296f33673290e3a4ea082e67b8a710c1c2fe670728f542305891425c4bc5ff20aafe3a3505c43761f6cc2d60b83117e8382de2659c70f54c61c3914705d7f3f1c0c254aeffc544459524e4469fa3d9da095ffd0057e2c577cdcf434e64947b864ceec971ccc719926f79bc52377e240f7f91a471cb3121e797d655df91911ca1f136343a14665ceff7199d156a5cbbe1235b16152d3ed2edb200c8b1e8fab8080540fabc6cf41712ec8c58faeefe2c7d77a9e0f1fa514054c51439d98a28ca907d515b14a38239701c352350686392ab3c76a82c18a79e471f4b5c0ceb59b3814572c1dc086bc4c6f0fc26bc789c5cfdb31e0f2c42305dfee1188ae69e6c812488ff7791c29be57bf0c8c488afef037f72dd06859eebb920d0faa8b4876e9d04c0d5aa3b0ffce6635ec81905a59ddebcf1bdd79e15653dffab20ee1fb9573fd88457749f165da27aca19959ebda329dc3be8136a54194aa961d2c1da5f7b3b4e83bb9c550618c416b0e0915744d2e71c112af77aa440991993dfd1a0960fa5a6c7fc22fd716a477bd79a721488d8fd83911f87b428e96116296e664212d38c27f1f5267eae9f63eb6264f0f6b0972ab87f6389d04e3f4de773403898adfff603917f5dca5f3a48eaa37d44e925dd577eaa966ff4a2d9af5b59ef10a7bc14b2b69a678f178acf2bf723dedc16266498f0a5f1b3c914ce27c84909ecacf5bf7e787e8ce8fb5c085ffc4e5edb717f94e1b5c78e0c6caffefbaf147633ae6b9c78925ccccb5b23fdb83ce5211ec20c30c3b406f4030a084f5625a5022640bfe471239cd84a6bd353e8d6ffba6b7dbb949eef1bdbf8f20aebd786e99e5858b2b31a948f3103dcfb8c7da7cbffef9f9e9f22c93186e5fcd303912fbb7505107ee46f5a19f784671f45555d6077ec3bf6564c9552340b576bc62f609b93d8b027bbff93392f8dfc41dec9bbf192f2724e61dd0323970dbfa825db17d5d0aaf737476e5fbbff1fdb8dcb1d1eb9f8970f6f61f872386778fff2a9b5b81ba929ac4e4770d48918b0ac5582c5d7b31220aba815d3ce3af5ec78cfd394823bffba118847afa19f6df76d42eb7627e4e3df19ccdf7b6ef32bf937dbf917955ccec7df35dbfdcdfe7209bba9c2f6b900f629c93317ffdfbf7335077ee631b9ad5586d11dbfd9db8b5c1148951e3b6f715cbd7f6fda57bbf9c6fc38690b8974a739d72e3daf5186f1d5356882d4aeb67f0eedbffb58c003d7528e89fe20bd6dba5cee72e06b8b81ad83dfdedad5d20f48bc9edebd87e97f844fd52f6ab2fcaf1e2e04725ee6e161ef7c8c6dd97f6a5d7217f55b2de5bf70a59e71fc068d4033f0bff1e2a8eca44ba311dc555ec676d9ad98c0a64e5c4bdd5dd389e891caa6da41bffb63ab1879b3c9b0373446e1df5e6fa70e6d3cd725a46fa5bfce9eaa3d188acfddb3f1fdb33874e5ab0e318032ae683dc69df05744caf7fbae9bfbdbe4b391ebf661ebe4d450d3c48a16e3d7b22c4292e46af7f22ba328a2fdcfc382ce7aeb04ffedcb465a08428804401dcdaf39ff92c6712bbdbd5adffd9d735796db6efffbba50861cf90e5cab3fbf0fdcb7014fb1fe2fc7cfeca5fdbfebae78f1e2f733ef797333c65c9c7f6b9fdbddfe6ebae9,0x16db138b8a7222fbac40e22b99540aad24bc895a46b4733dbcc7669dda8e7d6f7590f034382af167decde2cbddd976b8567c415dff8ad34a934c15e39ef085cb48e088ec2e4a9ee27f6713b7b0b9f8fda294b3d8fc400b196dadad973550d7417bdf0c7d7661cbb21fa22a7de2338b26a6ccd914c1d726e895dcea6d636b22ca9befb4c30bcfbb83431e8ac54dc025971f8ab16ad6980758219c35f49c2b5e41eb10b940983a95c217cdffe042a285e3f08dc331968ea505b8fcf825467dc743a6ddcead7b9ef96aae3d67c3ec198f0c1ee284b4a38df3036e69918e03af4ab8765e2a978657de71bf929569afa598f3fe03759156e25e9bdc937ce06fc52739fd2b31d08c0908a8536e947450ad300fc1bff3e80213e556c07ed12aa4a316bd8a9d84b29c43d9f93b6bae84aa4a16af9f9392bc277b685724d60a3bffb06754904f22e6c95df563ab50546491d428e024cfbad4b3d0d13d1fae88f51551e8c5d432b69f75354589cc5ad8aeac127fb30246d028811822e34313dfc2a87dc89e7dae529833b8f3567284a50fb7dfdef4c35ca58d9ff3d2654e7ddfe294a92a9ef92bd4f9,0x1,0xb839f067f9fe1fffae40f6e9a7651fffab529c5189e760f86c0f839caa33ae51d2dbc23dc88bd09def5ec9c49dcd0d6c9f937c2a5190867e05c94a697c86514519,0x1,0x2b01dd9fc24c3d3580ee97fdfe066f40fb28268f5609a1d4a5f3f32cd1ef109c60de968ea68ab111aab3c5bba29ae61d3a748e0fd19e774cd95d18a87ff562c439afcb5f136998fd4dbd6caace53e066840c39a03ba994f208aa12eb267c0ba6d3fc9889481d9be2db06ecebc286dd30db6259b50d35fb07232608e2c4ef89c59ff139b8d5e17e4db552fc9a2a8a8e6db8bca621d4d5dc5cb61ba354a52756478ec78d8e7cb89e6053044ce98638decb9cb7c3e51936f6ec6a554cbf757c534b9ca5f7b53c8ffc738fa1342e573177f7750ddccb26f57b0aaecac74a69d712a6e90ad4c4a390ab6a4c555472f9b43986a396ad2988bcea3ad738ea3a360a359ca40b0d435b8933af871fe936eec3d73cd65761d1cdb963c3f5cdc7273504da339d0d78fdff2c17136c75b362cf1fea4c56a4475e24ee04895f723c9b2264652bcf93ab6e74f64a40dedeeae96c8f284ce7bdb3a13ba39e0243ad6722b3733dc20992b75754cb67495d934fbee24353baa4bb0a9fa62244736545ed60ee8f4b731d091536aca2fd6e5e9c37dd6dcdf80041a4e876a5ea01bb2b98dbfe66f2baaebf4f7b56c0edb818fa4dc75b90378f14c3d819ddfc9e3d699153a64a9d90d4397b2b377cf2ffbc650cd4ff12957b8bb7d63dfb37b112c989b2ca0126cbdbe52602381823f3da7bbda9b738339ec7c548ba55e53a11cfebb1e0940b759e2fd9bba67cfe5e7edd2de7acf7ee92d60eef55edd8bedaa7a1ba23825b8eec9207b5bf22af022434b0342d77a2eaae6f3d1e7ab70be6dfd5ef6163bba754ef95239feaf7809df619c34dab2d334e70e9965629b4f723136ac2c0be4eec6a23bb68a0665ddd6a61ac67030e9874c7063cc659cd4c17304cfc2274212c87d60be346ddb531a76f2cea4e53160e75c4ff193fa0b39f3c5b22bac3077e747d2c974c6e8140c39bda61ccc35271fcc31f05f9c83aef09dde29d15e975774483a6509b272dec21029261942c7178c3a776163a389c11b701c4da4083c749a7e4af54456d78fa37f554ba0913687382c8adad8d7520a2f43d7a6dcbae62d8495b8e4ecd8d9a62bbbc8bf9ae77e8bec79936dcbd97c9d2f81745cc48fabba27bd325c6575be34609144b5ba122616d454fb3dcfc3dee26b32b39c851a769314e044125928de34720cbacd61a6dd98ee8003bb38445446bba77c437b2fd99a96fe356b2e459f6bb1b48d3dc1f4d97558507cb56abfc3fd59efb9e16b07785b9ddaf74b9b8df1853bc95842283c7e22aa7c2557c87f8d7a56ca9809c1d77c91b5d5ddb825a6b1a0b3faa6431694fb037d5bbb743e71167add840777d663581d23fdfd98cefec650ddd5ddf270534c45a4ee8edac2b56dacffd3ba7fc1efc39627935ff2276ff72df1dbc147a8d378748a911d1feb0f70d5f38c1820cb7d66839cd0e428ebe89fc4510a47594ec02698a66f66ef181de89ee397ecf93e548bee27bfbb03ad1f46fdd0277ad32ceccb65c635a361f96d9c70a7aed7208dd59efbee658cd0e67465f0d4dd60d503bd5662b3719ba160e9278a1e89cdb1d128c6b757761bba62f86eef59cf4775ac295ba957ba56ed77237b5bf74fe77237b2e835d83c348f133a35798ced92277743a8359f27d7f576fa498d3d3bbf79b1dd4977f197f393a3939c429224b4ceb083b7fe740acd66a4ffdb4d1438db81248cdbd1e8770663e34d643030e1b4d41dece892e1a47ebdb71233bcf07d901c8a2ab4ba7d846813f3a7bbfbc4b511bab33400986962ad66a0ec228ddca1cbb8e4072ea2d69840208511ff60acb0a5708ca867775ed5e8d693f473eb8cd1031287193687eb3e31fce1ee5451acb0e45bc1791bf86010743f8d427e0120ee3499f609d2976d57e893da05acbe0583ba060d6422caadee7467ce3e19ada31a9231ce60fac61fbd7dd18b1bd11183a4bb903b855c3783178aded570383e0fe3efdfb99a3bb075e8bbb22e26ae3a971d1de3a7b2cf666e9e32cffa665766c5d6c286e6560c8d565ff38cfd3071243ab0a62e65d33824802d9119b24e6d78f9d914b032877fed14dfa40c6a81fafef4839dab990f8f6b603c5cf78678e4efce935ed7d517691ea8fc78d348084999344af01d9d76911b21c87c05d07da84ec7a92aa7840f7481d0eea83035e8645d4efb8a673de260fd2271c3e2af66e7fd50b05f9c6dcda7cea2754c85b9063b8b22a18e7d492ccb8137c38bd07ee0780edae337635ce70d83aee485055643d2c82c05f07a522dd4587f7c8ebf5e0f2abfefa2e3b770455858c17368cece576346340f59016b1dbef1931697469d5adf2ac31e0f67b82131e416a75ce0ea5ad31f0e734a21968752f1b5419b603bd6080292dc93407a7e345303c06f1b071031a2ae26b615c4c6b33b075b025b8d52185f37e9c0f78d7ecee99410c7519efa4d162f8b36b199de3c6dd19d62a3660ddaa1104daa3013b3aa015b28f390935ea38ef1bdd50dd84f666c68384b8957706583f90b0bf7ac02c6dc046d54da06fc568e2cd2f10b5e66480c01c8a6a4594e8d9722e649ae0bb0c67b1bddc3899612a117ad94d3d872cd581645c1c92e6ce36288d07453041d378813ea736c4b616977d6cb29ae97bf46407846f0c0f178dcfdb3ac0ffcd51cd810597fdcd475087bcf6c842a34aa698dfc07c3f0d612f57b81c5c2c489e4f69995877d6e2b0f175924bb6372ce2674ffb95f9ab310e9bb6b1078c586c5efb19fa5dbbf57d82b94688ce85dbd9d164ccc563efdcfa356d241070123568a24cc664da3e757ef27015aa612a9cd014133bfa49f29ab79bc3da49fa734b17b81bc5c35ea1c2534f3910bbea317dbc38a085da88ea3cc55135f178fef4544dbe93df59e4f73163e94b4f6d90bea5b7cc5c85d1dbe1df9dd59001d015574d9cf16024045e31930408dce1021e620444c40a64652c1485b03473cf1b47b9bd3d3cc301442554931526903e1d5328a26df5145f4fd8a38deb2fbac2ad093c494a43ea60b51e8f7661346cd88fe7e17956614135f4c9d506fc4d9380bd772b5009ed1ccae763f2ae01a7017cad05472fb5e78ded7f4989b9d530b883ce057599cc1af6735647cbf3d6ed0dec45fd5e40b3dac7dbf6c67195f8373bdd338d02fa3f22b3f91bf11bda944382ca662ee6e2feafeac3b6fcdb52fe1e625fcbd6fb168a78754b3b2af01d8c3c5e217671e8a1ddb07cfd9b4f0a57f76e97d4aa57be5005d4cf2b94cf5803d2cb2ed126b9fc823f225b2ff3799d2aa75748e3b764e2c567bfd983ce4ffb3c363c22ee0c139e7ec8905283f6345c487cb9351c1bbace175d7022454383e6af03a54f73a4d03bf8e9188a34840de2451e769787fe0e32d0ef41b8d755b9a5d8bcecaeed0edfda817b21d61dd8ac672d58c1d0c0a5ab74b9cd6aa2b6454b038e0d5a4cc7cfe0642c92847413ba0420ee00ee0e05df4359c018921d018d43b316c107499e9f39737d7039fb3d3a23313ecb43e3e55acf6b9336232137af5ebd1fe687059c22f39962eab26fba4c2ef1ce3c337f2cc118e22efd97af615977f23071a5910c51baeb941ac9a220eb28bbbec225a7428f66084fd7d16d45b5c09f8805341d9d1a84b88190265c44faf7736d7395d058589992bd6940be93a3972d725b662e40d42fbd6e3c9b25c77497d390e305b00dedaddf30dd6976eb23bdbeeb6d80e95b7530693bb547ca072671e77b55dc2d2e070caab83cf8563d85f03246827c2f877a6fdc0a926162e90786b27db7ff96d6af5689fc2e1ee48aac571a3e059ea7b7d972f62ae59706e6b6f2f8739e2ccfa4f50c6464a89b7290fed7b52fb9995a5527de92bc5330241ee0a36e4445156cfa5e3e085eca45f421e973a42182de0680dc2463cb86b8b8f4d4b3dbfc23ec1fc19ddfbeee38567947ff35dc1a876c9c075316a82183063060453af28a4bdc6809441607069f9c2983873431539bef7402b1fce300e9574f0a72a2603b0ae20e888cb0572bdb9aff3cf7e7b6deec3818681eb35f3a436f12875aa16aa32f6fa77b7bbb022e4038f7252c36b5f3636cda7e6b86c0e727172c7cd65d2f69574433a33c7ec9ce13dcccff9f2dbe56f5dc0f90d7fae1df5f8b8ef90e295ec3ae971e43839ee5eee995dcb9,0x1024195c7c6f2939e86fa8164cda6b7093bcfc0a89bdc21b81d851a98a6c6629bd6adeea5bffec870f83c26bed7ad7cdb6a29f5b4f8965d1e294a0d7eabd1d86c75fc5c9af196179229050fe3fd4e161d602a58c4bd84dda7a6e0b4dcb4fe4aa6e1e278ca7f0b7305d4a20f09c1ed39af74632e0b7c63df1d5eb0b2dbd796dbf35b378b569c99c22b5d23f1b9358f54fd06db1729797070f6a6d93ffc016de5ae0c464bbe2e9b7cb4e7ab2df3ed79613af6be6551f5aea20c23b16315430a805b2a2dc6b9880cde70ce7de6e445f49e8568d66133dab54c3011d484d6a54ad0dcf608e2e3f3c2d22308c87c9543604c6d297673c3d2c87017ef0b25d0e1b429a7e19cd20011c90ce19ea13db3bfea0cba818d6ccc3863d4f4fb5fc85a2f655cb2a13e54fa7e9cce7a1a857fb3ddc4f7193bd4f94cdd35dc2683ff804e54f7a6b71cc6d3b5c23d02a560ae699c1764bd4db60b83ce161425349bfde7ffbdb02ad61db0f7972b9327f06e96d8b93494aa7f70be67b466bcca339f77b92e71def7c86ebae9,0x264f59ea9074c511361affb6ec5c148a149c8384e6c837f8356e1c5aa2e052aa9612e73bf2fb915cc8f14f77be52876b8df713859c3efda99ebcb69454bfe36c338ce9373d159cbf38d62f14f3d28a5fa6ee3599e30d32957c8a230c538963679c9b76cea6caf129567bdc2583a16bf0397d769cfad80e758c8a1ab45df98667de22ba8d8d7d6e239ebb4a3d5664362940b41220640ae3f6ba14b8e3790c2c15abc55d663155c9398e36dd62e2a979cf222a79bb750427ad18698fcdf0c6e241efa26d4a3c0e42d3790ae70b039d558a5552bb567a7e5cfbca4cdfce0084b5fc17f908b74352f505ce36d5fda37554ae6d3ebe1071e73e6fd5aff5db0bdb5dc7ba43e0942a2d08f6b8427f3d3edd0bc4a4e42dca35572144339294a19f9c9738f779f219dd39,0xd2a794bb82fd059e8bfb09056b5795cad5fdb66459719c79903aee7d871f01da87c5a0a2d0fca5281518f147e32f34a87ca1394283d918f5a1d4519f77f8b456a9bcd83888b6b064447e010d40266d2f50d5a01f2fa3209bc905019768e47fded1a8703358befbe4bdf9751b8e61279f921df77a38a81801e5d82ce6cd825d8526e3bdf252d86607f29724f379f80f83ff3ef3397d39f0e45cfbce40d6cf785a7821f1a6519cfbf9c9738eff3e4375c69,0x251ab9a60bedacd71e5171e1ae29bb6904d8f103addd8bcbbb56ccc5e4d8beae3d8f836951465c3d98e89d39ae545f5218752525430237043d8f7aeb4d01a1a104733059e485c055ddef695d10dfa7358d2adc2c71f749b3ec08e805e10f646103cd6726f367209fe5ff78ce78c406787176291fcff3e6d61945263de08aa952adce7ca7c982411e999e35ccf44e6fe7fcbffdf044510a2bb341f12609a5b02e25ef02c9cd43772ed298dcaf86ad584c94b53b63df0096155385d0b6e3c69ecf188b0572855ee54a94c678aeb6d72643fdc5826cf3e087c11276f7dfc5297b5eeba42152a42db6dcdc76dfe0df81085196cb2b6d1d56dd559c84cff1edbe42f0be5b33739,0x77efd73be52f95cd7337fd79be5ef7cce739,0x25ce7f965d0d83aa9d9d28efef155973869088ac457d7fe77f95a4bb33193dd899df55b29a71ddf76b3bb1cd51a3bbd4003cb7d6796fc5b0333ae742f65a378ce67bd22dbe7f992c97ac9f6ead63574ffa6b253a42bcfce2f0c0c5f9ea16b7b1fb15c1220f23ad63700160aaca1061897ebad66647e6d996be000b87ecbdbe89869f2963764df317d9c4e4bcbd7ebcdbb6659eb14955192579f18d105ee76eb433d2ce6dac5c251ffa69b9c798ea92558f39bbc351e7a94916d1d2b429d68a71191af368be08af50d23451823ea35ea046856337252cdc16ee4ac15c09c6bc06825ec59decc1688c5dcd31a139b894979c653279c49e46733be952a6a5592625f62eb803d7647391fafb222ce1d02ce58f627cace9e09300dac6b5c725fbe6bc7d483f6d3db35c78db827199f3b395f3fa5f874ec4378223f78f0e6ef60126310919ce17a8ab1faf3d628b9941ea5c605e99d5f6f8b5fb1b338b2fd78c8f252d5ebe622a7661b7b55924e3f477918997c063d1e1e9d7c007640f6b2b5dee10b39ef97ecd1afb169b3f7c3c2b1f9d6bbe3cdc1bb02d7854231ea9f816dd068521c793ff726768a67fe2a4ce9acdefaa654aef84c7e967d3aadf881bb51ff2a7844c1f8688e87a67a5ff9115bb111bd0434055bfff4b43db1b8a95c38253a5a43b7d83f2591c3e5e968f295551e565744affaba3f0e9a44d5a451fa3eb1f72ac7753abd813775363f8003fcb833831d0f62f3ddf8d06705a7733f4e2f77179c95389da625ff1e7b71b0c505a4c4973a4d147e29dcc8d4c72f97a7aa93d23f587abf5e83f4c8a7f187ee24d90c7725fd58b90bd2dd60c3f29a0ccfd48f0e2771d1fafe70b9768e26eb52f04e5b16c7b470c15b7fffd9767aca56e173bbba3d4d3d0320d65584663305f7c15175c19882c33aa67594c81d5ff352effa976f379eb59c7d2711aed0b94b39974ffb6e1c3cba437ced85e35d59ca80181efb3a5ca416c94a2d2ca20b0bbaddfe4b20e3f95b25918d8afc131fd45036c0da907a11c455feab51bea5ea7d87a89bf97ebff3dafbe08ba8ccb89c267f298c4da913ea61556daf392ab4dd356268cce8216c3388a07799c440a38468018ca35d49b0973d782bcb33a02eb7b159e784e3a70c55f3a6ef2196f8f71ce0e4e4a61c2fb438bee3586599dda9f1baaa38f3f797c8a63cba1fe9a3396a100a7e05494233e1c1a5417fd4a518168a085bbfdd59f391722c003c002bca78e5ae1294abf1d5ff0af28102aa4be9cd8fe3539bef38e52f9f32a9,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x7cda18e9e188e6569a67923b4befd64d00176f0ed5931af49e39d4dedcb242fd4ac3fadbf1648cf10ac1a9948fe192feff5f3690dea49b8cf3929eef3371331e0c2ab1adfa952b27e83f6d642b5efbaecfbad05f4fb9b2032091ef223bc6c0b22b379aca7a025d1efb004faf115440b92455c112418acd7760bd606c0df97b17e28fd7a83149ca5f5dc9176e78b34c6b4d1de98c1c813b47daff28e619a70debccec72669ab1fb859c90fc3681bd2466df67e8a0f818435a5ce8be98fee210307e30458ece47319199a76c4f69d31c052e2ff30d3f6737580bac3c84eadde4b55060bd3b2e6f308cb34d84b64a13c9848cf7ac5c6232ae5631d242db9dc625723b3faa70696b8ed9f5148dc94947fb87370a77273893055047526c4acfb4107ed17900390216c07794b5a74979d3709e040788eaf12f4f281b50ac9d79be47951037d5f09f4dcd7eddbb1a7e4f78d605a584ae58e1b8c7acfe0982f1b4f6a6c0fdd2be3df402383a2cbe52dd6006a03f95cfd83fe0bcc47e9467fd2ad3d5e3c8cca0ac1b723d081323f0ace030d11070caa67bd579162f51e4e7c83dfdcfad7938fd97239a3236c9c5a687e81b3bd9dd5c5dacebd560165b9f526cbef58afef178352148b96f5cddbd8f68b3347005c5b637089393a2f892c555e25ff7cf74e5eb3c4268350602c22f4608b4aac22e57da61e37dced51da6bc0d4a35e167aeafdefdbd94966fe15c8b8064eefd969151b2226be5fa570f67ce9e3299c4f20e200681d5f570c66ea9dd5fed2f016b42db4e23a34dbc98956fa3a02cbd561a098558e31a628b5b33aca4e3f7cd308f4f7485bb8ab7de540fb19d95da55ab13d5e3296772360145616d0eaa8ef1b3831e4349e4612837cfa8af6914165e3dc0abeffc7ee561cb0f8e3cbc93b38d0c4f2306deb4ebcfd9549939fcf34c27de9495715fdcffca9f27e67aa2572b2580b2a76a8963cf07bff5d8f83f1fc2e86d3c09aec5461958591c645563589594d893b99f68a0bc51f02c64db25167d4ac5cce1a9e756658f177ea7cfaba854e7d5c40cdb89f523930f3e6c2176be92c57e6e856d63f25ef42791577e5a1a55beb79a9ac76902c7de9f1922a467aac22f70089daeeefd8590d76a55d136bd87a6667b0c6a84f3c55c707904a5bc9c18297c13cd42a90aa4656bbd9be43b9f731fceb1b63747b9beee9ebc932b8750439beb483db0d86a001da7d5de8c29726ee13123a64002fecc7e5c77c34b398c4371eca47191b8fd4a5724c94a79a20781c8166fbaa69604ed41f6b00f06fade2cc2a36efb7171eedd6785762d5a630ae43399b9c96e91be49d67c03fa1bda0f3506db754f352e3d75093ba9dd11e7f261c32da7131d59ce5a1bcb427c80b38afad63a20136a55a14ed03203907381ffc7f1f6aba5428f2a858fce502c94170af94ad093da1d56ee26455d1fce891f6aae7cbe9993a991bf7440077ed8b93e8fef0716d023c968fada3562f93e045285b06c85e7a23bfe31d75938f0c555ff06ca5081da73961273e8d7f4af1e7f482bb61dfaab43d8ad9c943193efe30751142220a288aab8a9eb7659f20e78037000598ce1b7fe33fcaeb7d47b105f10e40b56a24b0d8a362d70516be4ff01be8a2965ab96734df26f36ff5da79f252ae4af95dfc934ae6b99f27a7e5cf8b339,0x1f34807b55dc8d4d2e3793524b71d362406591b28d1abc701e86cbbe579c903333a6790ec134509dabfa2a904e79aa6c3a90107ac219d2e007b17968d8ef58b16fd04c68c718d85b1e4d433f7a6d23432d032d6d6e6df0dd84bd626419490ae2f1cdc87352c6b0150212c408d5f9d7da594ea72c4b7a13fe0737541f8d04028b3e6a97a5883571832b85c245f27d8b4a69e14d34afeb4d81cece135d35355bdc31620f7ce951ef42f10e4c1dfa964808f1870f02da857e49f1354201de2b6c69d469a3326af51520d101102072fb882e6442d6e3a22c109a4a74b57a5a6a602aff221f82312c0b0b3dccd84c2d1bbe14546ae0b6482dda07267f82fc174e2f9bc2a6d2076a81029a99b4af378a6dbc0cde4f4de50268c2fd27de465aa163001fba8ba95616cc360dbebb46a69f8b856ca1c124e6347ac0001285d9e09390c19d58fa137a6cba0786e19e8ab12b7418ebb110e40cad81e03a585b106bf2718105bd78c943c18d0024828d64587ca782e2eb85875489d9ed72df26032afda906b1b9d856dafd08711b99da8b6e2a14cf93a3521660423aed53616d0f96e25455664dfa2ceb610156474debefea6b3246d35befabd7b1f52474178e5a90b6ef458fcaaf3f690282f348d622994e809d029237e0077d8e182bce2e208bbf6d972dbd0a0defd1e48cdbc0c2937a65636098ccf1a67186d82d2265e4062905126e5a42802e141e3eae202752a9e0c91a51d236642915c12d43fd58b939aa2358f362de1cfeb913b33920678c50b4d6b0b989a8c2ad2688ed43b483fd2e82c83f7b792f2a9b9d5d2bfdc93a5e7998bddadf5e86dea77527e65e827890b7683f7eaf2b14b2bc3502e76f23f254bf2d3de9e1dc685baf60c75e8fed6f2400f62b11de8d64cf6ade7be19e27ad569010c5d52f9426f86633f6126a9c9f6a90dfbf48d69a959437a075efda4fd43f32db9b03c7a2746ed9dcb39d5fc37abb9f32ddbefbfda0e48c71d2e9f58c2b0420c01d5d495ed89b22627297d5a29a1c9b4ccfe23b6e527872eda10e41a6e5aaee1973937f32ecbdba8fe4d3dea54c80e727ff5e39e59e04366cc2abe2d929d5595b15e60153b72a0d2f253f7b31e84bc9d7f20ca159b5ea375a62122c1937b62ca3a26a661ff5370891d09a4ae8c81eb5e2278a026fb7b6e852ed04eb85195f88e25cc51dcadbd781eeab40beee7b94ec502a57a2d9150ac071b8ce4d97f45543a7d6138ab17565641f9f716baa81553ea62d89aac072ba2dc058ac9c3d4ccb769c31173b681ce1bf8d6fe26bab30e498b7740e8ea4a3a517189c76d095a4d6a42c8a1bf1a1471a3d439a86166c66dc835b81dccbac036b2c06c6d1ea822e7aa275c4fb65454230d30be405dfa16b9befbd67cabe0b6eb3739fca2343eee7045c067237b636c6705f2250371ac6325f0d5780c9abec82b4c55e32a05eae10ee7b5a637277cc2b13d035362bc1dd819419880562ad9cc9d83de2850460bec04a3161621f364dd14e29b8a2f7da8306a16e1857fbd29f5430d8c50af55f5cb3bb176bbfc56b02ceda729c408205708fcdae9a5c7ca1570cbdf219a94336854b68e785bfe1fbfbe3eb3cfcfa267ee5ff8b7b033ae4a597cccd539],
  [0xefdfcefad3ef2b7fd75be5ef7cad6b9,0x7fdfc4ef94c68e821197aba4ade4fa9d6c26b0b6b264d1f65c3bf97aaf11d2d93e85b5a7d28dc75ace79da74a9dec0bee3b5e2372ebc7b14355d5a06a63a599c53bfc0fef9e6579890cf559cbf7936b6adb438449ece6240d3e60ea1850ebb35db4c0065c9a69afe0e02992dd5ec21d64c81d887851ba029dae65ae5f050d2f22819e339a57f75b6065f2f5be43259c94ab2be4a1,0x1508f501e49a638e78c95d72835b6bf84a8db6fddf0d0419a11b7240bc5794dae1575857716521f6f3ee89bca20adb1e5cd68ddfc3ebf455e1ec273859f8e5a15e9e9ef3b5bfcb10631397710b557c28f073d1cbee42dde571ec8f355be3193406ca787f4b5b32b66a8ed722c6af193cfef26f579db91f64e07e93c0587cf1393c8e4684cf9c79bfef936793ae6ab7c60c916f277373a989ddec068d52bb91be370eb121a314c044e631fe0dcf4f3860c83414b8782d83850d06e19d94e7ba1c7d5cdc8453c7f1665d87b2957e2711acc898954a195a65e9927bf1c9f1185613c6d6d142277dc9a21742fb39bf834ba31e119921138d6b174c18d88f2e3aa0bcc2f358de623792075237f064d26f7d734dd7e7c9a73fb15b60084ef1c34ea0f3fa15fddea8581433d0f9667986bc8d64bdef80869294be3cdffe0cbe2864d81f04fd3bf737a61affefef0421ae13781e17c843e0ae64339,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x1,0x320bba1e456f31d0206362c11f5ecea93becfa13f299fff926f11244e8edf7ab40bd206b72757d87d1624baeff9b295a74cd34d393be29db77f03c28b8676e09702e49e0703c3a4f3701a491acd166d426c70fd7e41e29d70b3c6c17612bcc9bc0f5b344883a10ed924e9cd0afebcda2db394e18923d8837de01389ce37cd339350e4d449826e272ef5277e58a0bd263cb53997a13e3f95407a26d31265bd0a3c4006db8a5c799ef61ec73593d673f9a65ca5f53d31b45bd333c51b00e787bf59415ec98a0772baf4adc067aba20bab23549dabf90bd7ada11ba76982a2c70f093a5a77dc586340a57f23776df38bbe1f3dc26983ddd8d0187a1a8a372862a68321526f4e2262673c06c4c19c9bcfb8321788f71f308e8ef68f73be5d54283a8d4ebb1dc9dec93076b689db7d30923868dc1ef0bf3ea511521176f85b3a6f90d99a06f13852e23e3c907ee36b6db381faf379b70e0dbacdbfbe7609d9c6681991e0f437f89b2a1f45386cb40f2c4c6edb7337cf2786371e9d3da79a563c66ab769d1af136e05b1c7430b3f6fde668a9df438938a73e7cddc870850590fb2307e653654762526dab66495763e5bb6a59edc319415f3b0d98f9baefc4bebad956bbe6f3e273d396bd4ab08786ed65eb1ac5be25d38b3f13c0142d3879cbd4010f12e63ec27a057d3174d34a5a2158c20bdb7dd3d0aec4f1ebf7ebe71aeacaf0dc00703187321151e72702512d384d7e7b213fb56f962fdbbbd33b9fba916967779e14e6736abb862a7ba88cad8c6f412aa121081e1801f35acd483c67edc578e53838e516ead15b9568802903a60abbdedb3da5e8704929bfa651fbfe5688341547aed94b36dbdaedfab4f641ef5ccba7799e2520be432c4c1d4be15902d7008ec5e95f24d1e3f0434be433db0429e0276e65b933e7de56be21adc04cca66bafc2094be09f80c59b8f19e7dfc6f279fe7cf8a5f2e67d39,0x3a1d7c0ffa7826d4d5d65bb9dcc6a0a762b5cec561989b0844fcf919ecc4f4588cabd4f1e9cb6253b727e6314ed8c443084ddfd123e4fe1f6dbfe7eb7f11aef5f35e5d83e33bd7f46feaf7c96b9346759972b7be4c634ccad6b9,0xfe709ce0c46e7eb0219d6a73168da1623a2d4c59acc58628f7733446076a8d4eb0df7da6b7f83369195b61cc823aecdf65d4a4c6336bbb69a7bef39efecf7e6b39687bf899a7050e3b139dc9a314fc0bff29cae65e87f99e5ef9,0xffbfd79bf92e552f8c0d1b5eba2f5df2b9,0x7d63859deeecf3ba56a3926635c7cf2b262163d769c1491fa3192bdf0661fc45d63d0ae7ad7cea138c64821fa4b197d6b328bfb9738ffc91f985a2d3fe65cff8827455646f7be7cd741c00c8c82fb21b0a9e9b88642e0a32a4c7160b6a70816b05f3ecc521a77252b69c61cfd471c297730e5629be09a6dccfd3399f632507bf682c075ad92924485005c80f2424de206f622f5116fb706defeaa3e14681021da714dfd6e82b0da773f25c179bb6ab6ef6fddeea3e39e15031b6a0f668fa806f63a4b029db7c2d713172b538611ef7ee5b04217e9930d2cc6d8b0923f2eb192792a2ecae5f2fbd1fcf6a983d720017e74d2f436e9afb741a86b0eedc9bd2008d71415240c6640dabc66f42bac99768f6b4d31c51039a63734a367ac6269af324401c6f6c8f546845c436d4d546093819603a9c65385d5f318613540c827c2ede2b5ce22bae254d7326c6f867828adbb673bdf3871b7074eeeef1f4905679f5662152ef3b57c7405d07c862a518cc4a3d22b1603a3ee952ab726c741af518ebde6c26753e37defb206faf5c20829bd154862a081f6567ecc679ec62ec7f8bf37d3774b030fa79ca36f178ff7be6d03df4d70d586c02f3f14346738cfe080a7223b9a532cbd18caabd15db845e007a215daca99415b93493a93af76b6da52a93ce80451bbff39ddcd8986dabbeb6b7e8cc6f032a7b5b3da5185daba1e0da28b17f4cce0b49c4681e05d270fd4ba691dff527e9e9112ef894321929e31941b103a1d2acb4d75a85bd9f0e9430c0a332601b5cb7e9c45ff5cdbeefdf73593dcfa745e51bbe5145180733e0b63106bd73155c88771fefa81a6410fd6062f181a741e7522af49bcea82337613915dbf79bc2df1981e5fdf6b03e7c9d5fd74f95e3ae6e0279a08f8d815783e8ca84901dd205f76729b273c53c19e6c6f7dfde3497de47d9fc50be435e5b9cb7e0cef5c2dbe4259f1ca5795f25,0x3395791034c6b2e266405e369d74b8cc2daab1697a23307e63e5588a21aceba9c5758a6aa62234a635cd518f5d5996b51b16bca324f4d7e26764f18bc0c57e677a919ec7fd935f3fd0d9044fe46997b2343f1371f7cc573be52f95cd7332d932dd9ce733267fd733e5ef7c98c69,0x15cef1d2f0a3d2d56a2637f2b4cc90063a7d6c193d4888fd6acb51753b612fad4c345fb06294cca4388e36cf24cb33d0031f2ad61a95ce6f9610dc16fd45d4e2296d116c05a9422fa27ff658a732daedbfe3eeae7b63d8f95cd65b7f332f8cf39ce66f7cbe6f9,0xade8de3696f71afcd0d8b1b8c8346da0545193b27a84f45b1478ea808d9a5308fafad69ed8e8088cf8d0ea3aa9463ad2db218903c4bb7b129dbd8a62ab60ada9d09f6aea00d0b6a29c04f44f7ca7f6703aa709e47f5ebaf7f4b53deb9a5ea7b1f2652e5f19e739ccdeff24ccbe6f9,0x77c1b7c8cf4cc3e349ae7af8c336d7d752f8d0153bccb531adfbdeb233f38d04b6d84fd91af1b4dfe4af04debbe667ed37f55be4aff78cf39ce66f7cae6b9,0x2128b77cbef7b8b1cc2f3a1d8d025492c76ce6a1910a3bc624d34436b994b4507aac32f5443d0cc650d5c44061551500649c6710ce5a9574b7a772d527e0e268d62eab769a07d579aa5c4a7f9b82683f8bd9ea5c7966235a6e4106386a785e6393c097ba7b5868dd1b9003be67cea89ade0530838c013a14e3332acef936539ce234316ffd1da6fa5b059fb83cdf95500457dd505954caeccfdba969aaae9b7df22d0f682e4f57aadf148e996bb1015d542b6297ca5730427d8eee647f2be167fa94427f07dd06d16a1bc1105d4a8ddf4e103f73c0143760591cedb6b291db73063cb8cfffc79fff7dd772f8ac055354437e78bb1cefce1748b7f14132e79679c62478dd1120cfe171fee9f06d2afc1b2909a965df975b52f5bc6f1b5c82cc756c55e53b54b14286c21df9f83863d7f67b2c20d6f081ce19a78ae2759f95e5cb5f74382ce7fe345cb62072ab86634882f68903d62fa5fd3f51831e72019e274f465d75c68a56342ac16606fafa3974fa0a4886bf53c99ac005a41d4b2acf9e38acf6ac8abfad37aae0fa436ee92c4368bbf4340688670401eb001974425ff258fe1bf3847fe3b73df2110f5e10caabe87a1436d736a78d8598654208ab34653d68f66cff77c9bfdd72d9715b017e59f1ee9465c27ab44814ffe3e5b22d09947e13a33a1a1976010d7762aaeda52aa541aea0d8f1672956bee10ce7def367f173e71e6e997dcf9,0x7b4667b3eea71896f43e672a9],
  [0x369c649c761f6bb871aec7a8f8e611b5c6b203781ff53e7f3cdead15cfea97d57fd7df411bd39aa7f978342a39b8a11e9e28046b3a9fc5777f4afc06cf078079f84ad0abdfbaa4af707045ccab3bfbcbdfad259dcb1ff4ff2651a16293bd8a94642a90dce178b9c642e4289f1e5460fa11b6173a6342fe9fe6bf2ac69554635ca7fba7def673df25085c75c94be7b90ffe7cf8b2f9,0x4cf44dff4adf25f8537a1f269,0x25605dceaf73ae9032423b8dda40a2f02e02286931fe5ff2274cc2260b3f4f6e9cdc1a7baedcddb5fda106575d3ea8ba797f691563ffc7fc949d048d3c8327fa8ad47d6c30ab34bd6ccf445d50350c3ea6baa93fe15e3b86ddbee195dcb9127e65afed2ef2280ab33f227c6799fb9ada368294b326723dc019c374bffc3fc77cae4a53f8b995cd7210dd39,0xef85ef92fb751b4b7bd12f7be572b9,0x26319b5ddb4d3df79cf7f67bf17337fd733e5ef7cccd39,0x1,0x59bb99c77618c937fc84ffadce3b71bc98e04d2630382c97263d61d1c64b23bb26d611c2b7753d5e12dac87074c99d55e8b2226c2b3a4c056cda9726c9327eb100de313c2ba88aad9556b46f26feb829b8b98f7aa10b3e269b2b6f1cb22f5e82f3a3573f7946b7bdc44db86df71ecbc87aa0b3982c282d02c6bc5c4d7b71c414d6f2871621ef29e8c8130b35b5b638e62a2ff2f13ca6c4b717843fe35e1134d07bddf9d921186e7d2f07f0744d43c44f13ef216681860beb1c812e84b478839501bc14dbda3ddfbe2d421593af821856fe1c4d1480691412c4c4ac48305b7f975659a4400fab9a2258e0416297b48816c52044d717992ef0927f1b7d893710eaf7aca2794126e553ade4dfb32bb35b508a66a56fd6d5f1382e0dacd0f70660bf98d33e370585f9ac6964e78cc75fafd780104d957d80e1524faf8db6c8b740f6f977d3c2ac310cdec4bfcb6c701f6561228d818103086aa2297769d84c143fcb12eb6285bf49d56c78197af7c8c23240363528d04d835fe0bf0cd389da391f86960df3313b4c1b98eda108ef86163c8e1ce300337c6d66f9aeb36c0e68d90da0f58e2e8501e98248e8d6ef383c9011b2042c97a789d101207ccd0f183b2f23765efaa6e2cfe676e22ff0b81b99d15b2866c77b539d74ca14ddf570161fc7ebb8f0e3ac791917644893aea56f2ea74acdc0da60ae42e1711ff0ceaf517cebdfbde23ae6371b7875e782336f7eb844771b7dc7cb9ba4fd5f246c96ee9ac66a97d733abb046aacf4d6f6124da070d7350735a580400286fd9da37fd43ff90b7ff0fb07564181a350f0fd75d4665c699f4aa301bd053c5dd8972495c05176c9e49c6508a7b13a9eec5bf3b95a04f976e59222137256714c724c72ceb9a47825dde22218d7ac526144b40d64d42cf2847fe0e79d36db14eddf1ad0409d3a91ba9de37ddd71c9e43f7ea8088d6bc026fd33277cfa93ecf1d1e135aeae203fafdde47c7c01e06fbbaed4eeabadac28e74213ab08494d486824b8a1bbfc9167dbe0fd24fa1ceff72405c3305733aa30ac91d00b8d34e1e6a756cfdf4547aa6f9c7c3cfcf4a162e71629cb48bce32b77e8f5296be81b244c92209961744165da4e438f1dc07c7efbc9238ce826f5033a7f6ef08fe5263e833148dbcf18514f5a7c4613a49a700a9fc3878387a39f3aee46947257434802dd7726c0f104011e023dd200a759adad2ed1079c48c53a8e51cf5aa69b416e298cb123ed6b3acc74920a7a5fdb4aa0e1f172aec1973de3744035c3339016d74f2c7a36db6db98f38794d699a1b8dbd39d6db0ace5cfc62b26ad5935b24c36c573c48c32ce9e4541d3724757a3b984541c5d823a1d81d03c0850c368c4b87a920bccb52452a259dfbbf5812c8f78a524816e65fd732f36dc4ae0083db1a8a63648fae4d9f22c6674a44505f96dd99e0b491e91e1a8ff69f5ae7e4d63124caeba695f2e3f02c3d26ee796573eed4edd90bcdd517c64544c2a75df337d8ee4d09e82aa1ce0ed2f452c8213d1cb8b89be485d96d67a2f96dca24618f6943a3155bca2a90b780c5e020ed007c184434d096dea588893e07b4c9f5b63eef998213a2c82dd461ce89561b00636fddc403a7d3f118da8c18d95b93b9451bd4f2331fbeb9f7d2ee07af64cae0a8649639f4e5c626e258bec061b843db73aede5cd653c5b3ed45b31ce2344f397756cb405c1a3fbda2bf6bb0dbb30ff7bc165d63e506fc165d7b0f5cf7d30385d6ebee422ee00eeb2895f3766383074b4537f4276cdd5df5a344796440030b10cbcf59e9f786f51ecd895d19eee2e30bfc542a192a041ef3b9def7d2b13b97817d3fd7f66209371cf236367d086e0eee60d55c517c5b4bc7378070bdfe054dd7a729b12fbed74a8e900d02241d4a3beeb5c284a9fb6bff3616fd35815814c2cf6bf6c21f3e4213076dbf14219f00ac9e65b7afaa066608cb7e6fc650003c5297cff0c159f4365f2fb97d2b5cf8c692c112bec5f744b48df767dcd3e45f1debbfeb9a56e394b2b9935c69,0x4cf44dff4adf25f8537a1f269,0x28bd0adfd5dbfb3d75f826f43e519,0x856174e2e089ee53f526dc08a7a1b6d595ad7ed5c96de5cd13f28c9c9016e3c5dc2275843c80c9745098ee633b5fce4305d35decd02ab447f993b85e90dc0184ff0acdfc8c8109b5761c46063deb8f7fe5440b4a97dff313b93c5cb32ffabff40f5ae0b9f43ecc3a137b85c811bea114f2cee995574f4abf7d7aa1afe0d7aab95cde422947eab259bb9bef33913d6c4d7a092690944aeaa012a90906ef999dcc262ac26591e96132209903077f1650e515e54afffeba8b5ffd4aea5c8549d605d4d888a10ab6a348a30faef7c86721f1e73e34f8212c6d5bd0f99f139ffbb93feb64dfc314d284e4415e00f82af83de47f1cdc8f9294aa9,0xfd7df5a7e12dfc97337a1f269,0x5199d6b9a312a4cffa9f816f43e519,0xf952643f2361cf22732744ca1e2facf26ce850e38c5bae71381d567431e47c5bba010a607b79eafc7e388ce447f8df893b6c0f09cd07e35646192baab90fb7ddb0dc154fbd739022fb6a9a9eb3187486facb5c71ea0738314a0bb22eff14fe191a9f719e423c2f40d693d93a261ba41660dd9a8efb2d3cbd19ce55e3613fa7e790d2020009cc162a838518ce1c8c873e552f3f0692abc859c95f2f4b8bd76c252d59f1e640a05721c52ffbf99ca134fbbdc8db8e1cf7c86ab669,0xef89df0f64af7df0d75ccbfebadf2f7be656b9,0xef85ef92fb751b4b7bd12f7be572b9,0xefc318d267fb099bdfbfafdf9399ce72f33e5f37ccccb9],
  [0x1,0x6ba644ce5187997a464dc50fd7c96ef9826a030fd19e34c3c635cac6342163f3b6b14c0803dc6478b21d1446408085c5129bf2470b1124e835bba450364bb91ecfd92c77ca6fe6e3316364acc3a176b78c4f844b019497ab8b859f6a71e2c96046c941d8d1b2d5d077054e1b4614f1e33b2704a867f0d3b60e752b2fc46b8f07b1cf679fa1ec1f8933f64fa02c6f97aff882ffe30b20e78bf7be11b3573d71f62d8388db575b4f669b65236cb7c38456321b60e63a97c8a0fe363d151972fd14397e6c68122261335b245c532e4d7292c2a503c1a1deb9c23985647a175a80ec243778f51d58b1bb8acadc4793db50016f12ec3f067b80f0cd7832e38ccbdb0c6c3286a6df638ef84b00cbc20984122e416cc61dc821ee0b1ef27bb940ecee6160dd5e5c34c0b0484506e733095d582c0d5ede6e5b873ee37af5b10236392258ee4ef12b546e08f9c646c1f05ee80da430415f5102d95d8e6248d31c3ede1fe0b9e9c3546c2c45a95cc69aa2cbc221b6a334149ddbeff85432721e3283de8f20cb71425c4c1ffc5ee590f5b7adf79173ed2708ec873bc76cd6db6808316155801560f4bc7b9e8873be1916e583d6fca2c4b49c7a6209901531beaf0df6608492e5e3b2a06588ed731d2f869a09781f9548159721f10e900228d6219ca67771c6805383e48caae6917d9efce70f1c94aef43abb7cd2cec63f5f2cde98ef5087eeeed916f7fe4bfe7f5317890d7b46585ea735c5ce8c62ab75f71ac4b9912355eb4f17569e5722236e85657190adedac755ade574e8cae96afd7ef35ea43df445e0548d472097f49deaba1f13d3c4e49c63818d03a705efb06dfaf660bd9d38f0cc95f49246c196358c711daeeba3b1bed1453f2e6553ebe92b51fb5e230113604f4792f67ecb83eceb0dacd591b05be685147f70a698cd1112be11e44609f9d98101b66f8ff6c8d14aeb3d130249dea4e8dfc9d5bce7f6ef5f7062634d8b8133b0e8415046599d2bf3a9ae6b7ef8d6f2f477839bf55ee9313d65b864b12080261983cc89314d57e83b7c46113ba38625b99d8f29d432fd105182c94943a88c628ecf18353e0ea7655b4ef4fc688c07a7bc63c504478377b9279da4a8d79f8a1aed31416af97b5b67b9ec4bd64d5907d33a1cbb20d688cd31f934b3683ba5132aaf408d224703dfebd4dd702dc799721fb11f6eb0be9d97d1124d62fddbfb6f4f5eeb5071ad7bbe79dffc3b72f7290474f4ec579d27242a7a849a93fa0ceb6099dbf4045a6f2ad3444be5246d3b80d759956a06f4d92780c99a37feca133b4be20f5235b94b3a625f084e5df51ced1db80b5e3790c5a21c06e27b258af4805b71b644b722a6245c69839c2427386e905f5e6d4d9e579f373dec63c9d39a0fe127ca684732e4190756f3b96237a49dd2bbe378fa2f037503b65704ccabf69143d796ff971e9c17cb98b73572e523a83eb59153f39c2811cc769de7ceb3d88ff6a019e6cba41ec30475bcf9781ebf067c7ef5fcd8434509f8fc1ac368aadc46ebbb26ec7633bdbe3f96bad98a35c72215c62e3cf1f958e99c385eb2442aa78cebba22b9db88bf1bbbe4bf49ac4af0571741589c1b99be1079db4e9a788e21be9424113adcc9ff433fd46cf3bd0c1cf56bc5fd118146381e0d48e19d9e9913c526b863523174642a5a16db6e5118608197c6f77f6b497b3fdd3bbb661eaf09f7e333b1058b6a95fb38d9e7d57d0fa0e16580a8740be062c1de61cf50c27a044fb6377d5ef13b86eebbe3e95c0b0a4526f63271aa32ceb606f371db350df72c48b736b955c424cd66a703642a655e364956a4000786ef6df2d98fddb0b799bb66996d6e4ef14dcafa08e940a2b98b9137f342a9c866d0d3e125772e42aef7abf006d7cd752734fa51b95e39bfc91f1c2250a89553e7f80ca59e0afeb84320fe5679c281ba5e6faf19cc634bde450c55c966183924a12ccbbefe5cf821f1fc52f9f3269,0x77efd73be52f95cd7337fd79be5ef7cce739,0xbb0ff1f767b763098cef8ceb5ae56f7cbd6f9,0x1,0x599c6b1c76fb74ce46fb74c459e7f83f93b93d21209e73e45fddb6d17db47c94255cb7db1b16010b8e52aa7dfd39084d2b9294d3e6e514519,0x338c0c6d3b42deb57cafebce5f2f9,0x66ae098f5b753fc83fce01e7909d71073c28c6b92178305ef89f4ba6e9ff7561a7dc56bfe219ed382cddeff9c0adc01c23738640ed291df7e2b8bde8170d4fc0dce384446f5edf55edc78d170fb2587db8a64a9066fc45c8af2932e28d2e085c4dc041cd1d307d5d59c66baa4278d1aad7411c726c4a3476388fc064d3fb7dce226c563a637bc7ec56c6fc571b5300b13980bdf04d3955465825e55a5da58cc0925936c6f694379f518db8ae6a237161b88fed6fa38dc53b837c7576be9f0549e1f14733c6df2e004944f3d4677ec3748824dd17fa32c8178c7d86d93dffe2fff0db7e9e2a41193c7cedaaa277729d2a3c6e5738e779f9f0886d47b83bec3cb5c6f5ae8160d5bb15c7ba9bdf79379bdc3e255302ca6e3173d45b287c56379fa7bb9fca4fdddeaa8cb66da8dae9e33cc7bbe9671e3c5b1546d7d9bbb3ed7772e30bbf9ec4eafaf19ee40dd7bce2517daaa010114126f0eba9869c6f4ef72c5e67b3c0f3c91dfdca796fb9ad5e075a614d7d1b55f406aaf21b0901e3fbc69d5158dcc6334e3f42427150798fa9221568ba9566febcdc740f5beac6db4758bde679217eed1eb6b9e2dcdb32cce446ef5f0b7215bd472fee17f79f7515679122978abb67e09a538c93bf8fd77995f8815def9294ad856ff2619c878857a0f1a7bc6faeaf6d6cbe296678f999f8be7d5433fbec5cbe6b637213497c1ab21f3d26c2154cf97216d4b9,0x7c77f1af94e56fef37b3e92e5f339,0x3da397b3eea71896f43e672f9,0x7d07879fe18e3cf99051bc5e11202d43c1076c94ce72759fc421ffc9d5a4e00c46aa32885ec1dd7dfabef8cd1b9a5882e062c2d53ce6e532cdd5ef895b78952ac059c3b8c2af28a886955b85126e50c944fe8c8510a8b3bd869d5a13f87ed08dd611c464c2de006e7f5013bfcf5598b7d18e7e13fc0106d10550113d845a0d7f2a6fe8ba63aed05707335d4a1bcb7770076546a4aaaa88a559ee70b618a69167cd0af21ab5fc73723d818a92afd79e978b00b1b63860b89874c6043cf56a5089978a957c0860f2598939b40bdfe6742a79153d0588585aabf3380b025aaaa9ea2bb5750ae12995f5cfe4575115cfe6954e73e8cfe9be54e42bd41d35c215c629bd0ff02e42f90d59f3395ebfd737d9e3be4b3392964af9,0x7b4667b3eea71896f43e672a9,0x1a0c7398e63208468b8b7f80de836bf81ba219c5bab62662ca0aaf35955d6ca5d2eaa7027917a15210075385e2e7490900dcbe6f7077f76db0ac7f8d9d364868b5fd6d7de58468f4e35fdfee46fd3ee5084a57be4a52867f7bd9d39c966e9,0x43da3363fc9c49f086fe535c85ef90842b9686cd8bfaf31a26b84b42cafff799672171d725295f21,0x2159b40ae4cad0b1513339cdc7e276281986bc9a495041e573c275780d440330ce42f0be54bfaf19ccb5ca9ef8d1cfebc95e5ba5f80255f8f32cdcd3dc869294ab9,0xae771c5f2ae1aaf48c67219d931eeca12958a3f625b5a5ff3a65d641b58dd80f34c92875a324e0afa4b1b6db41362bcacfb8fd4834e153b95182b8d60a9abcc6774c4c8d896fea6f8664755fb2fa980a65484827a89049dff77e8c431dfb6398d58ccedf0741a2d8e9ecbb746df18f51d4e4fda9f0ebf0cdf67b59b85ed4dbbb53c5cecbf7ad33d6b03bf518556a47819fad3adaaea36b379180deb54662057d77a567ee4fe86cb0fbc60f78e89f239fadd1262f2bbca673ab4949a14e8b94aa6aa7302d145a555a9caf47a0cbeacc7ad477ead644924d3553f7487d0c082833b534426a57f9ec5495a7d9919b77dc6f18497de90967a25c766c4f52b3f515972b6b2e76fab565aacd12c7137eb50a9187560ce08b4dbb3a6a8fffedc5d659b3e548524961590fddda57aaccb264dfaee5abca2c3d7116959233ebf818eb64458fe2e1d5bb8a8572b6375d4ad5988e3d383509f76a6569d2e33ad3308b06e6b27bf5ee2c4bb76a1bf75d9d1d26cbf61df9a8c54a5a47b6b6e97fb8e9c18a78da6ee58c651690bd38df5507678f4c784ee773ef5bf97257fc8dbbb4fb45637574af969405c775d696cfa7f9db7738bf2adb16efe61235825851363a7e84cc51eaddbe991129cf4ebdd11563d5a2e5eca57a3326fca80f217d6a034a94dea40b3139b670ec43a1bb0df31f7f00b5d4c3f044e4d7d5bf567e631e422af18cc15a9eefab254246047d3786ea2568d1bf15dd6d329b6be2506886ffc389cfbb36d2afaa5122abf6d18cffbce02cac0d498c6e01fd13fba51c23fba044b8d0abf2933dea9b535d6c5cbbbd27c48a43595d2d8b56998256309728a4467a535f27c60bff9f5e6fe17f5dc7934cbccf9],
  [0x136fac631a5efed12b7be305ad72f33e5eb7caccb9,0x1,0x1,0x1,0x37ee67278349670bb2284c12c76a3c2c49561f64b283bb615c386b22e4787b7dcdbefe7ece7df8ea7551385f0883467c500bd11736ee1b2b4373546269f6f4bb26cf7a66830159f5dbf283be00bebabf943790d9b92d45072d3bdc8a4cdfcf3f0ea0ec1bf1fcdf8d9aa9c9c5a3d76ca5cd0e33b6592bb7ef17d5a9fd6df2dfa4ca9ce6ace525403843bda2e38ece5ae199c28f486f2d3c1fd492bfb47af52f8f6a8ad270ce5280d5aeea3dc860547be8a01656bec4b0735ca19b1434a82ca529399e689db429421ae69284a57afbe309664bf7552f90ca8d39,0x136fac631a5efed12b7be305ad72f33e5eb7caccb9,0x145696fe370101be09e283fbee04b2d9ecfe7cefcd441287d3d185a93988a1fbffcd297fc0b149db02ca6c2aad3ed057915f0abb6b8177c1b1fde57658f9f7edd82f91f82cfecd6a5094be992ce4be05f0b95c87c50c8672947dfc797bdf2158573e,0x641fde2cd8b3d7a8c1c9ad6303ec6ef3d6c9e819ee43069e021f89f7f78d3957a25b89c0b49a136d4f04d3b2d286aa3420b3ffb8426960859e6c98ce131a42f7cf82051f23f273269f116f8950fc0fb119ff4b707e0795f25298b39,0xa2b9ac1ec455b4bb5365a671ae2f7de7a4863d8c1f2dabbb8c77c2fcb2dbb8e711a2297ed78be64c0ccbc60a7b55bda75df7d9f776d27bff096ab96c9f9a5bbeea0a7b8daca6abe85ad7c2e02e46d3b595aa59d7380642b78ee2f7c373a5a2ded53af251275a7c40ca1c4e2f928ab92fa9a325c68a6eee49129ededb5f63707f4d2b2816dacd6afc06397c7ebf2e9f05925a4db55e5a2c6b03daa36c9b185bca65a3791bc665048aa83bbe4c8324c928fc75497d55aec6eff5422e57d57e78231d975bcb23764dbd9edf7c2bee408ef1c3df576f88fa55d58da13fb86f2b2fef18caa91921b0025699d7a8ee6c633f67ac7d92d65df39d87e315ee6e765ad4aac025e5a761a8d84a85607da94514d49fe34ac9fca8b5ee8ceaaee5e56b3f7adfb8d177993cf53bbdfde784ffeb5cff3fd645d16ba0476a3151b4b556de04a8cb28bbb55714fe7197a588a694e9ba9aba6ae3874b153bca89254973579c7d6c93aaaed5d949d4bec94536164382e2ddd86fafef6ea69286761987a3a2d3494e9dff6b4d070bb49ea2c2241ea4ded0448bc7a9df5830b036379adca747f35bcd5f576fa2dea7c177b0562afc7bacbb2e24ba9ae3c8c735dced4ef69ae572fd92af5f632e9c81be65f6b659724117b00bec05d8376a6809160fb28e138f77a1dfd6e8d52a61155f6bcdb6a62b2c2bf52296b3e8a22334752b448bb5c452b901597cad23adb1a15e03003ab7f26f15d7a15bad4d7f4f12753d130cd690d3ff5d19a94caa4fdf6b34ac321986c5bbda1fda537a4fad733695cf646734ccabe94e5f2b9932269,0x2f8cf39ce66f7cbe6f9,0x2f8cf39ce66f7cbe6f9,0x122cd4f17a9dfad1dfb84b5c6b7f2553ff3460bddd63625afabeadf225ebc5c3dc8b3019a1aabffcf2017f53fd1db3c1d72f6d2fd6aa70535fec954aeb9c7aa38b6574a55f06fe38224557904a5392853db328464dd430bd7f2b0d0857d17439a05734611332cbac99a9b4f259e5cde2b0305135677a6b9435caa98f215c7dd4c120ab5fbccde5ada2b8564cbc40553c52b17482016067257a3c9e664e5afe9ce77dcb3954be654a167de642a90fa73e667f042597278a1a4a9fe04af9085ef92a8b39,0x5fee2969a76ef1629bb62faf70aed7df6d88ba75dddfdaf9b8724848f6ac66fee1b8c5fe9f5bb84ee010a64a4622eaada752beee629572247cf3a32ba9b9eca124ea716315c0338a71bb8460ef4617bbc73fdd5fd8c6298573a30cdafeeba909b23a6c9ca54a1449d85bedbeb99ebaee13198477f3a59ee7a675d8edec66332156b74d11cf2afcf2a537f73567bf01c34cde0bba372bd9cb3d45ffeea167ce9f75713e723356eaaef3a31724a9272bba11bfacacab545bbe94e998d5a845cf9aae4dddce5b429f4ae952495721349b545834ae2eb38cb358b39cba791779313554add986352f5852c8a6955d53ef3d75df245c37c85cf5d4e1aa5b6c117bbe4b4fff571b12a5ef423374cf816f67d79cbe6519,0x130d62d635d5be475a9d46afd059110c89b576fd6aab8ccbf9f6a854cdad1ab52453731180dc10d01bdfbcb2fcd2ecbea54c5ddfbeeaa53beb5d4e4e8bde73bb3a26cf304f51297ea7b4b29418adea30f15b7b134ed92e4eedd3ee15e8423556459158c488c4ba923c9dc9f57bc6edd1945ff577694892e2afa96e57663bd1811b1ffb07d4888c42fcf329c9589d733b01bd22b9be8ae7a7fcb1aea47f70d4ae5384496b9ea86a69f8a5145736ee931917d5514e2bff85f67f5ea826f376d096fdd3aa5411dfaec2038d4ab57357f21473e74118cf7c0fd7e03f225c66fbe6531bc06ff5ffd728ad63ad104ae9123ec48fb12f409e604610d8c353df13f5d15f0bed0bfa1ef44fe853d27f85395fd92b99ffff9,0x72a474c0bb559e2255ff43e353812bbf2853cadfe3e135af339a7b65d18982e71d8ef2e46a2eb0142331cc206c74e81b1451a4df01cc89a3bea9f46a8c0873a17de1b967e75bf75067b8e7c2734d6a17154a9a2a4fdabe7d64fc569e15587e4d99d7ec67709fcc4b698d6908fa917459e16c9efac0f63ccdfd0d91be8ca1623f88c3f87fbf7b3b0ae8d38d8a9ebed5769bea40cd89f8e772d19b0f1bea7a1d7aa462d6dda86ed6ffca6f827c75b2cb6d6c98b57a63d4f37ec8a4c69467f5fff41e6daffe67ac56609c55ed5dfaf986a5ff5d5e4ef7ae205daa309e8129fc19fe5b0596ea7f422ffaf5e6f75b5d7331891fae699cbe654a9,0x23506f5695ae8156a7e48b03eacf0fc1d76cbac8ae7f73ff07d667d1fd345377b29ac241aef74ad8dd38e33dffc2ecbcb4e5373b59b5a4fe7f946efaffea4f7293fff26f57c341aea0b6b569c75b098785e1c96b6bf9fb53b5df762ba2307f907d2adfcae264094b1ea6ad5954c02f4253f551725316ace6b187319fd5b076f8c9ef1f4742624f7780c1f68ff608b8ff155b517a32e22787cfcecf2c7f67d7f9a0b65cb2d1f6e9493bae80f343384635d49e65390dfd8f4bdf9f5174625f68e5e91ca4236b3359fec88b60a28eb2bd81ff00710850141fe8a3a02ff08dfff5226e2ce958ac60afbbdba20ff95fa67a1ab773182e673ad7a1e7593527893e6c9be4fe151a9d822edafe57696f8ead27b9485599f9a4ddf4bfe3119e898fbbfc754ce5f33ff3357d7aaf97a9f33ab39],
  [0xefc318d267fb099bdfbfafdf9399ce72f33e5f37ccccb9,0x66eda5efc7a27f42bc137a1f2b9,0x66eda5efc7a27f42bc137a1f2b9,0x2afae6df7fe89cae34f35ebbe57339]]

def traceAt (i : Nat) : List Nat := readTrace traceSymbols traceDistances ((lookupBlock traces i).getD 1)

def floorAt : Nat → Bool := floorTest target domain childrenAt traceAt

def symbols_0 : List (Nat) := [0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xaaaaaaaa00000000,0x55555555ffffffff,0xfffffffff0f0f0f0,0xfff0fff0fff0fff0,0xffffff00ffffff00,0xffccffccffccffcc,0xfcfcfcfcfcfcfcfc,0x33003300330033,0xffffffffff00ff00,0xff00ff00ff00ff]
def symbols_1 : List (Nat) := [0x3333333333333333,0xffffffff,0xff000000ff0000,0xf000f000f000f000,0x5555555555555555,0xf0f0f0f0f0f0f0f,0xffff0000ffff,0xffff0000f0f00000,0xccffccffccffccff,0xccffccccccffcccc,0x55555555f0f0f0f0,0xfffffffffff0fff0,0xff00ffffff00ffff,0xffffaaaaffff0000,0xfafafafaf0f0f0f0,0xffffffffcccccccc]
def symbols_2 : List (Nat) := [0xffffffffffff0000,0xfcccfcccfcccfccc,0xfc00fc00fc00fc00,0xf0f00000f0f00000,0xcc00cc00cc00cc00,0x3300330033003300,0xf0fff0f0f0fff0f0,0xfffff0f0fffff0f0,0x55550000ffff0000,0x333033303330333,0x33000000330000,0xffaaffaaff00ff00,0x3333000033330000,0x50505050f0f0f0f0,0xfffcfffcfffcfffc,0xff000000ff000000]
def symbols_3 : List (Nat) := [0xff000000ff,0xf000f000f000f,0x55005500ff00ff,0xfcf0fcf0fcf0fcf0,0xffffccccffffcccc,0xff55ff55fff0fff0,0xff00ff00f000f0,0xff00ff,0xaaaaaaaaa0a0a0a0,0xeeeeeeeecccccccc,0xccccffffccccffff,0xcccccc00cccccc00,0xff00ff0000000000,0x55445544ffccffcc,0xffffffff00ff0000,0x303030303030303]
def symbols_4 : List (Nat) := [0x5555555500000000,0x5555555555ff55ff,0xfefefefefcfcfcfc,0xffcc0000ffcc0000,0xfff0ff00fff0ff00,0xfffafffafff0fff0,0xffff0000ff000000,0xaaaaaaaaaa00aa00,0xff00ff00f000f000,0xfff00000fff00000,0xfcfcf0f0fcfcf0f0,0xfcfcfcfcf0f0f0f0,0xffff000000000000,0x54545454fcfcfcfc,0xaabbaabb00330033,0xf0f0f0f]
def symbols_5 : List (Nat) := [0xaaaaaaaa88888888,0xfffffffff0f00000,0x1111111133333333,0xf0f0f0f0f000f000,0xfcfcccccfcfccccc,0xffccffffffccffff,0xffffffff0000ffff,0xffffffffcc00cc00,0xa0a0a0a0a0a0a0a0,0xeeeeeeeeeeeeeeee,0xfafafafafafafafa,0xffaaffaaffaaffaa,0xffffaaaaffffaaaa,0xcccc0000cccc0000,0xf0f0f0f000000000,0xff55ff00fff0ff00]
def symbols_6 : List (Nat) := [0xaabbaaaa00330000,0x55550000f0f00000,0xccccccffcccfccff,0xf0f3f0f3f0f0f0f0,0x3300ff003300ff,0xdcdcdcdcfcfcfcfc,0xff50ff50fff0fff0,0x5555555577777777,0xffeeffeeffccffcc,0xff00ff00ffffff00,0xf0f0f0f0f000f00,0x3330333033303330,0xf0f0f000f0f0f000,0xff00cc00ff00cc00,0xff00ff00ff000000,0xffccccccffcccccc]
def symbols_7 : List (Nat) := [0xffccff00ffccff00,0xfffffff0fffffff0,0xfff0fff000000000,0xffffcc00ffffcc00,0xffffccccffff0000,0xffffff00ffff0000,0xfffcfff0fffcfff0,0xfffcfffcfff0fff0,0xfffffffff000f000,0xfff0f0f0fff0f0f0,0xfff0fff0f0f0f0f0,0xffeeffeeffeeffee,0xffffffccffffffcc,0xffffffffffccffcc,0xffff0000,0xaaaaaaaaffffffff]
def symbols_8 : List (Nat) := [0xaa00aa00aa00aa00,0xaaaa0000aaaa0000,0xcccccccc00000000,0xfcfc0000fcfc0000,0xff00fffff000f0f0,0xff000f00ff,0x3003300030033,0x300ff000300ff,0x11001100330033,0x33003300330000,0xf0f3f0f0f0f3f0f0,0xffffffff00300030,0xffffffff00330000,0xff30ff30ff30ff30,0xccfcccfcccfcccfc,0xccffccffcccccccc]
def symbols_9 : List (Nat) := [0x330033003f003f,0x33003303330333,0x3300330f3f0f3f,0xaaffaaff00ff00ff,0x1155115533ff33ff,0x55505550fff0fff0,0xddccddccffccffcc,0xf4f4f4f4fcfcfcfc,0xf5f0f5f0fff0fff0,0xff44ff44ffccffcc,0xccccccc0ccccccc0,0xccccccccccc0ccc0,0xcccfcccfcccfcccf,0xf0f0f0f0f0fff0ff,0xff00ff00ff0fff0f,0xffffffffff00ffff]
def symbols_10 : List (Nat) := [0xffccffccf0c0f0c0,0xffccffccfcccfccc,0xffccffccffc0ffc0,0xfff0ccc0fff0ccc0,0xfff0fff0fff00000,0xffffccc0ffffccc0,0xfffcccccfffccccc,0xfffcff00fffcff00,0xfffcffccfffcffcc,0xffffccccfcfccccc,0xfffff0f0ff00f000,0xffffff00fff0ff00,0xfffffff0fff0fff0,0xeeaaeeaacc00cc00,0xff00ff00ff,0xffffffffff]
def symbols_11 : List (Nat) := [0x30003000300030,0x33003300000000,0x33003300ff00ff,0x33003333333333,0x44444444cccccccc,0x55005500ff00ff00,0xaaa0aaa0aaa0aaa0,0xaaaaaaaaaaaa0000,0xccc0ccc0ccc0ccc0,0xccccccccc0c0c0c0,0xecececececececec,0xfa00fa00fa00fa00,0xff00f000ff00f000,0xff00ff00cc00cc00,0xffa0ffa0ffa0ffa0,0xffc0ffc0ffc0ffc0]
def symbols_12 : List (Nat) := [0xffccffcccccccccc,0xffccffccff00ff00,0xfff0fff0ff00ff00,0xfffff0f0f0f0f0f0,0xffffff00ff00ff00,0xffffffffc0c0c0c0,0xffffffffcccc0000,0xffffffffff000000,0xffffaa00ffffaa00,0xffffc0c0ffffc0c0,0xfffff000fffff000,0xffffff0000000000,0xeeaaeeaaeeaaeeaa,0xc0c0c0c0c0c0c0c0,0xffffffffaaaaaaaa]
def symbols : Blocks (Nat) := [symbols_0,symbols_1,symbols_2,symbols_3,symbols_4,symbols_5,symbols_6,symbols_7,symbols_8,symbols_9,symbols_10,symbols_11,symbols_12]

def headers_0 : List (Nat) := [0x8041700010629716,0x2045f0003011a716,0x8045f0003011a716,0x417350003011a716,0x20a350003011a716,0x80a350003011a716,0x8041700210107716,0x20400031860616,0x802261901050f726,0x8041700210106726,0x8020026190105726,0x204000318062a717,0x204000319060d717,0x227000319050d717,0x2002000319050d717,0x204000301600d717]
def headers_1 : List (Nat) := [0x80400010629617,0x802041700010529817,0x21d0003014d617,0x21d040003013d717,0x21d0003013d617,0x2040003011a61717,0x8040003011a61717,0x204350003011a717,0x804350003011a717,0x2040b0003011a717,0x8040b0003011a717,0x4170003011a617,0x20a0003011a617,0x80a0003011a617,0x8041700130107717,0x1b0400130107617]
def headers_2 : List (Nat) := [0x80a00130107617,0x1b0a00030107617,0x80400220107617,0x80400210107617,0x80a000c0107617,0x2040003620105717,0x20400036205617,0x21d040003014e717,0x21d0003014e617,0x20301050f3612727,0x2000301053612727,0x802031901050f12827,0x20c2601050f12727,0x802000319010512827,0x2000c26010512727,0x226031901050f727]
def headers_3 : List (Nat) := [0x3e02031901050f727,0x8041700130106727,0x1b0400130106627,0x80a00130106627,0x1b0a00030106627,0x80400220106627,0x80400210106627,0x80a000c0106627,0x2002603190105727,0x3e020003190105727,0x21c8400030105727,0x802041700210105827,0x2000301053037718,0x20a0003011437718,0x204000301050d4f818,0xe000301053011718]
def headers_4 : List (Nat) := [0x8040b0003011411818,0xe0a0003011411718,0x2040003010585718,0x2040003010586718,0x2040003010587718,0x2040003010731718,0x2040003010688718,0x204000301060d2a818,0x227000301050d2a818,0x2002000301050d2a818,0x204000318052a718,0x2040003010589718,0x80204000105150d818,0x204000301070d718,0x204000301060d718,0x80204000301060d818]
def headers_5 : List (Nat) := [0x804000301060d718,0xe04000301060d718,0x21d000301060d718,0x20a000301060d718,0x204001e01060d718,0x204000318060d718,0x204000301500d718,0x80204000301380d818,0x204008a0301050d818,0x20400630301050d818,0x20020409000301050d918,0x8b0204000301050d818,0x8c0204000301050d818,0x510204000301050d818,0x80204000301050d818,0x1b0204000301050d818]
def headers_6 : List (Nat) := [0x8020a000301050d818,0x2048d0301050d718,0x204006301050d718,0x80204000c01050d818,0x20400038e050d718,0x204000319050d718,0x20400038f050d718,0x80204000318050d818,0x802040003010590818,0x802040003010591818,0x802040003010592818,0x802040003010564818,0x2040003019332718,0x2040003390132718,0x204090c05100f718,0x204031801070f718]
def headers_7 : List (Nat) := [0x2040c0301070f718,0x2040b0301070f718,0x204090301070f718,0x204000301073f718,0x2040003010629718,0x2002040003010529818,0x8020400010529718,0x204000c010715718,0x2042b00030152718,0x20400030194618,0x2040003071025718,0x2040003010725718,0x204000318052c718,0x204000c030710718,0x2040b00030710718,0x2040900030710718]
def headers_8 : List (Nat) := [0x2040003180610718,0x802040003180510818,0x204006501072d718,0x204000c01072d718,0x204660001072d718,0x2040b0001072d718,0x204090001072d718,0x204000301074d718,0x204000301064d718,0x204000301073d718,0x204000301063d718,0x2040003010795718,0x204000c03010728818,0x2000c03010728718,0x2040b0003010728818,0x20b0003010728718]
def headers_9 : List (Nat) := [0x204090003010728818,0x2090003010728718,0x40b0003010740718,0x2040900030141718,0xe020a00030141718,0x2040b00030167718,0x2040003011a618,0x8040003011a618,0x2040003180107718,0x2040003650107718,0x2040003960107718,0xe040003130107718,0x20a0003130107718,0x2040900130107718,0x80400130107618,0xe040003230107718]
def headers_10 : List (Nat) := [0xe040003530107718,0x2040097030107718,0x2040098030107718,0x2040022030107718,0x2040021030107718,0x2040033030107718,0x2040054030107718,0x204000c030107718,0x804000c030107718,0xe04000c030107718,0x21d000c030107718,0x20a000c030107718,0x2040042030107718,0x2049900030107718,0x2046600030107718,0x2044300030107718]
def headers_11 : List (Nat) := [0x2040b00030107718,0x802040b00030107818,0x8040b00030107718,0xe040b00030107718,0x21d0b00030107718,0x20a0b00030107718,0x2046800030107718,0x2044400030107718,0x2040900030107718,0x8040900030107718,0xe040900030107718,0x1b040900030107718,0x21d0900030107718,0x20a0900030107718,0x2044500030107718,0x2042e00030107718]
def headers_12 : List (Nat) := [0x2041700030107718,0x8041700030107718,0xe044600030107718,0x1b0400030107618,0x1f020a00030107718,0x8020a00030107718,0xe020a00030107718,0x80a00030107618,0xe0a00030107618,0x204000c1e0107718,0x20400421e0107718,0x2040b001e0107718,0x20409001e0107718,0x20445001e0107718,0x20400330107618,0x20409000c0107718]
def headers_13 : List (Nat) := [0x804000c0107618,0x2040003014e06718,0x20a0003010537728,0x2040b000301054f828,0x4000c03010611728,0x40b0003010611728,0x4090003010611728,0x4690003010511728,0x8040b0003010511828,0xa090003010511728,0xe0a0003010511728,0x409000c010511728,0x2090003010530728,0xe020003010530728,0x2000c03010616728,0x20b0003010616728]
def headers_14 : List (Nat) := [0x2090003010616728,0x20900033a010516828,0x2091c0003010516828,0xe021c0003010516828,0x8020b0003010516828,0x2550003010516728,0x209000c010516728,0x2040003010631728,0x20a0003010531728,0x204000c010531728,0x204000301052a728,0x204000301060d728,0x80204000301050d828,0x204031901050f12828,0x2031901050f12728,0x2260301050f12728]
def headers_15 : List (Nat) := [0x20c0301050f12728,0x802000301050f12828,0x204090301050f12828,0x2090301050f12728,0xe02040301050f12828,0x3e020301050f12728,0x8020301050f12728,0xe020301050f12728,0x204000319010512828,0x2000319010512728,0x2002603010512728,0x2000c03010512728,0x204090003010512828,0x2090003010512728,0xe02040003010512828,0x3e020003010512728]
def headers_16 : List (Nat) := [0x8020003010512728,0xe020003010512728,0x204000301050f36828,0x2040301050f36728,0x2040003010536728,0x204031801060f728,0x2040c0301060f728,0x2040b0301060f728,0x204090301060f728,0x204031901050f728,0x80204031801050f828,0x802040b0301050f828,0x20a090301050f728,0xe020a0301050f728,0x204090c01050f728,0x204000301063f728]
def headers_17 : List (Nat) := [0x204090001053f728,0x204000105156a728,0x204000301056a728,0x204000c010615728,0x2040b00010615728,0x2040900010615728,0x802040b00010515828,0x20a0900010515728,0xe020a00010515728,0x2040003052c25728,0x2040003061025728,0x802040003051025828,0x2040003010625728,0x802040003010525828,0x204000305106b728,0x204000301056b728]
def headers_18 : List (Nat) := [0x20409000305102c828,0x20409000301052c828,0x204000c030610728,0x2040b00030610728,0x2040900030610728,0x802040b00030510828,0x20a0900030510728,0xe020a00030510728,0x20409000c0510728,0x802040b00030114828,0x20a0900030114728,0xe020a00030114728,0x20409000c0114728,0x204000c030107728,0x2040b00030107728,0x2040900030107728]
def headers_19 : List (Nat) := [0x2040b00032406728,0x2040003180106728,0xe040003130106728,0x20a0003130106728,0x2040900130106728,0x80400130106628,0xe040003230106728,0xe040003530106728,0x2040022030106728,0x2040021030106728,0x2040033030106728,0x2040054030106728,0x804000c030106728,0xe04000c030106728,0x21d000c030106728,0x20a000c030106728]
def headers_20 : List (Nat) := [0x2040042030106728,0x2044300030106728,0x802040b00030106828,0x8040b00030106728,0xe040b00030106728,0x21d0b00030106728,0x20a0b00030106728,0x2046800030106728,0x2044400030106728,0x8040900030106728,0xe040900030106728,0x1b040900030106728,0x21d0900030106728,0x20a0900030106728,0x2044500030106728,0x2042e00030106728]
def headers_21 : List (Nat) := [0x2041700030106728,0x8041700030106728,0xe044600030106728,0x1b0400030106628,0x1f020a00030106728,0x8020a00030106728,0xe020a00030106728,0x80a00030106628,0xe0a00030106628,0x204000c1e0106728,0x20400421e0106728,0x2040b001e0106728,0x20409001e0106728,0x20445001e0106728,0x20400330106628,0x20409000c0106728]
def headers_22 : List (Nat) := [0x804000c0106628,0x2040b00030150728,0x802040b00030138828,0x2041700030138728,0x8020a00030138728,0x2040900030147728,0xe020a00030147728,0x80204170003012405928,0x802040b00032405828,0x204090b032405728,0x2040900033b05728,0x20a0900033b05728,0xe020a00033b05728,0x2040900039a05728,0x2040900039b05728,0x21c00033a0105728]
def headers_23 : List (Nat) := [0x2040900033a0105828,0x20400039c0105728,0x2040003190105728,0x802040003180105828,0x1b02040900130105828,0x802041700130105828,0x1b020400130105728,0x8020a00130105728,0x20a09006c0105728,0x204009d030105728,0x802040022030105828,0x2002040021030105828,0x21c000c030105728,0x204096d030105728,0x204170048030105828,0x8020a0048030105828]
def headers_24 : List (Nat) := [0x204096e030105728,0x2049e00030105728,0x2046900030105728,0x2551c00030105728,0x204091c00030105828,0x2091c00030105728,0xe02041c00030105828,0x56021c00030105728,0x8021c00030105728,0xe021c00030105728,0x9f021c00030105728,0x802044300030105828,0x802046f00030105828,0x802047000030105828,0x80204a000030105828,0x80204a100030105828]
def headers_25 : List (Nat) := [0x80204a200030105828,0x200204090b00030105928,0x5102040b00030105828,0x1b02040b00030105828,0x8020a0b00030105828,0x2045500030105728,0x20a4900030105728,0x2714900030105728,0x204a300030105728,0x20a4400030105728,0x1b047200030105728,0x204a400030105728,0x57040900030105728,0x2730900030105728,0x2a50900030105728,0x2740900030105728]
def headers_26 : List (Nat) := [0x2750900030105728,0x204a600030105728,0x204a700030105728,0x204a800030105728,0x2047600030105728,0x2047700030105728,0x20a2e00030105728,0x2a90400030105728,0x2aa0400030105728,0x2ab0400030105728,0x2ac0400030105728,0x78020a00030105728,0x1b020a00030105728,0xe1f0a00030105728,0x80204000c220105828,0x204090c220105728]
def headers_27 : List (Nat) := [0x8020400220105728,0x8020400210105728,0x20409004a0105728,0x20476004a0105728,0x20409004b0105728,0x20477004b0105728,0x80204002f0c0105828,0x802040b000c0105828,0x20479000c0105728,0x2047a000c0105728,0x20a09000c0105728,0x8020a000c0105728,0x2040003ad01628,0x2042b00033901728,0x2040003011437719,0x2000301053011719]
def headers_28 : List (Nat) := [0x204000301050d11819,0x40003014011619,0x204000c03011411819,0x2040b0003011411819,0x204090003011411819,0x8040003011411719,0xe040003011411719,0x20a0003011411719,0x20400030105ae719,0x20a00030105af719,0x204000301050d16819,0x204000301050db0819,0x204000301050d2a819,0x204000301050db1819,0x20400030105150d819,0x20400030105140d819]
def headers_29 : List (Nat) := [0x20400030105580d819,0x20400030105060d819,0x2040b000301060d819,0x204000301060d719,0x20400035901050d819,0x20400032301050d819,0x204005a0301050d819,0x204000c0301050d819,0x2045b000301050d819,0x227040b000301050d919,0x802040b000301050d919,0x2002040b000301050d919,0x2047b000301050d819,0x20409000301050d819,0x2042e000301050d819,0x25c04000301050d819]
def headers_30 : List (Nat) := [0x23404000301050d819,0x22704000301050d819,0x20a04000301050d819,0x27c04000301050d819,0x204000301050d719,0x1f0204000301050d819,0x80204000301050d819,0xe0204000301050d819,0x7d0204000301050d819,0x200204000301050d819,0x20a000301050d719,0x204000318050d719,0x20400030105b2719,0x20400030105b3719,0x2040003010564719,0x2042b0003010632819]
def headers_31 : List (Nat) := [0x2040003010632719,0x2042b0003010532819,0x2040003010532719,0x204000301052c0f819,0x20400030106100f819,0x8020400030105100f919,0x20409030105100f819,0x204000c0305100f819,0x204000301070f719,0x2040301070f619,0x2040003010529719,0x2040003010715719,0x2040003010652719,0x2040003010552719,0x2040003010710719,0x20400030710619]
def headers_32 : List (Nat) := [0x2040003180510719,0x20400030107b4719,0x204000301072d719,0x2040001072d619,0x20400030107b5719,0x2040003010728719,0x20003010728619,0x40003010740619,0x20400030141619,0xe020400030141719,0x20400030167619,0x204000c03010607819,0x2040b0003010607819,0x204090003010607819,0x204000c03010507819,0x2040b0003010507819]
def headers_33 : List (Nat) := [0x204090003010507819,0x2040003012407719,0x2040003390107719,0x2040003130107719,0x2040003230107719,0x204001e030107719,0x204000c030107719,0x2042b00030107719,0x2040b00030107719,0x2040900030107719,0x20400030107619,0x1f020400030107719,0x8020400030107719,0xe020400030107719,0x80400030107619,0xe0400030107619]
def headers_34 : List (Nat) := [0x21d00030107619,0x20a00030107619,0x204001e0107619,0x204000c030106738,0x2040b00030106738,0x2040900030106738,0x802040b00030105838,0x20a0900030105738,0xe020a00030105738,0x20409000c0105738,0x2040003010537729,0x204000301054f729,0x400030105117e729,0x204000301057e729,0x40003010611629,0x4000c03010511729]
def headers_35 : List (Nat) := [0x204000c03010511829,0x40b0003010511729,0x2040b0003010511829,0x4090003010511729,0x204090003010511829,0x8040003010511729,0xe040003010511729,0xa0003010511629,0x20a0003010511729,0x40003017f11629,0x20003010530629,0x20003010616629,0x200033a010516729,0x2000c03010516729,0x21c0003010516729,0x2040b0003010516829]
def headers_36 : List (Nat) := [0x20b0003010516729,0x204090003010516829,0x2090003010516729,0xe02040003010516829,0x56020003010516729,0x8020003010516729,0xe020003010516729,0x204090003010531829,0x2040003010531729,0x204000301050d729,0x204000301050f12829,0x2000301050f12729,0x2040301050f12729,0x20301050f12629,0x2040003010512729,0x20003010512629]
def headers_37 : List (Nat) := [0x204000301060f729,0x2040301060f629,0x204031801050f729,0x204000c0301050f829,0x2040c0301050f729,0x20409000301050f829,0x80204000301050f829,0xe0204000301050f829,0x20a000301050f729,0x2040b0301050f729,0x204090301050f729,0x802040301050f729,0xe02040301050f729,0x20a0301050f629,0x204000301053f729,0x2040003010615729]
def headers_38 : List (Nat) := [0x20400010615629,0x2040b0003010515829,0xe02040003010515829,0x20a0003010515729,0x204000c010515729,0x2040b00010515729,0x2040900010515729,0x8020400010515729,0xe020400010515729,0x20a00010515629,0x2040003051025729,0x2040003010525729,0x204000305102c729,0x204000301052c729,0x2040003010610729,0x20400030610629]
def headers_39 : List (Nat) := [0x204090003010510829,0x802040003010510829,0x204000c030510729,0x2040b00030510729,0x2040900030510729,0x8020400030510729,0xe020400030510729,0x20a00030510629,0x20400030140629,0x2040b0003010514829,0x204000c030114729,0x2040b00030114729,0x2040900030114729,0x8020400030114729,0xe020400030114729,0x20a00030114629]
def headers_40 : List (Nat) := [0x20400030107629,0x2040b0003010558829,0x204090003010580829,0x2040900030105b6829,0x204090003010581829,0x204000c03010506829,0x2040b0003010506829,0x204090003010506829,0x2040003012406729,0x2040003390106729,0x2040003130106729,0x2040003230106729,0x204001e030106729,0x204000c030106729,0x2042b00030106729,0x2040b00030106729]
def headers_41 : List (Nat) := [0x2040900030106729,0x1f020400030106729,0x8020400030106729,0xe020400030106729,0x80400030106629,0xe0400030106629,0x21d00030106629,0x20a00030106629,0x204001e0106629,0x20400030150629,0x8020400030138729,0x20400030147629,0xe020400030147729,0x204000301b7629,0x204090003012405829,0x802040003012405829]
def headers_42 : List (Nat) := [0x2040b00032405729,0x20409000301b805829,0x204090003015d05829,0x802040003015d05829,0x20400033b05629,0x20a00033b05629,0x204090003018205829,0x80204000301b905829,0x20400033a0105729,0x2040003180105729,0x2040003ba0105729,0x2040003390105729,0x2040b0003590105829,0x234040003130105829,0x20a040003130105829,0xe02040003130105829]
def headers_43 : List (Nat) := [0x2002040003130105829,0x20a0003130105729,0x2040900130105729,0x8020400130105729,0x2040b0003230105829,0x2044c0003230105829,0xe02040003230105829,0x20a0003230105729,0x20a00036c0105729,0xe0400035e0105729,0x20a00035e0105729,0xe02040003530105829,0x20400bb030105729,0x2040b005a030105829,0x204000c22030105829,0x2040022030105729]
def headers_44 : List (Nat) := [0x2040021030105729,0x2040033030105729,0x204000c83030105829,0x2040083030105729,0x2040054030105729,0x204004a030105729,0x204004b030105729,0x204002f0c030105829,0x204003c0c030105829,0x2040b000c030105829,0x20409000c030105829,0x1f0204000c030105829,0x80204000c030105829,0xe0204000c030105829,0x20a000c030105729,0x20409002f030105829]
def headers_45 : List (Nat) := [0x1f0204002f030105829,0x80204002f030105829,0xe0204002f030105829,0x204006d030105729,0x20400bc030105729,0x20409003c030105829,0xe04003c030105729,0x20a003c030105729,0x20400bd030105729,0x2040048030105729,0x802040048030105829,0x204006e030105729,0x2041c00030105729,0x21c00030105629,0x204be00030105729,0x2042b00030105729]
def headers_46 : List (Nat) := [0x2040b5b00030105829,0x204bf00030105729,0x2044300030105729,0x2046f00030105729,0x2047000030105729,0x204c000030105729,0x204c100030105729,0x2047b0b00030105829,0x204090b00030105829,0x2042e0b00030105829,0x25c040b00030105829,0x234040b00030105829,0x227040b00030105829,0x20a040b00030105829,0x27c040b00030105829,0x1f02040b00030105829]
def headers_47 : List (Nat) := [0x802040b00030105829,0xe02040b00030105829,0x7d02040b00030105829,0x2002040b00030105829,0x20a0b00030105729,0x204094900030105829,0x2044900030105729,0x2047900030105729,0x2044400030105729,0x204097200030105829,0x2047a00030105729,0x204c200030105729,0x2042e0900030105829,0x2044c0900030105829,0x234040900030105829,0x227040900030105829]
def headers_48 : List (Nat) := [0x20a040900030105829,0x271040900030105829,0x1f02040900030105829,0x802040900030105829,0xe02040900030105829,0x1b02040900030105829,0x2002040900030105829,0x20a0900030105729,0x2042e00030105729,0x20a4c00030105729,0x2041700030105729,0x802041700030105829,0x2044600030105729,0xe02044600030105829,0xe02340400030105829,0x2c30400030105729]
def headers_49 : List (Nat) := [0xe02270400030105829,0x2c40400030105729,0xe020a0400030105829,0x56020400030105729,0xc5020400030105729,0x57020400030105729,0xc6020400030105729,0x78020400030105729,0x51020400030105729,0xc7020400030105729,0x1b020400030105729,0x570400030105629,0xe1f0400030105729,0x2c800030105629,0x21d00030105629,0x2c900030105629]
def headers_50 : List (Nat) := [0x27300030105629,0x27400030105629,0x2ca00030105629,0x20acb00030105729,0x27500030105629,0x1f020a00030105729,0x8020a00030105729,0xe020a00030105729,0x20400330105629,0x204004a0105629,0x204004b0105629,0x20409000c0105729,0x80204000c0105729,0x2040003017f629,0x2040003cc01629,0x204000301141171a]
def headers_51 : List (Nat) := [0x2040b000301050d81a,0x204000301050d71a,0x20400030105100f81a,0x204000301060771a,0x204000301050771a,0x2040003010761a,0x20400030106639,0x204000c030105739,0x2040b00030105739,0x2040900030105739,0x8020400030105739,0xe020400030105739,0x20a00030105639,0x4000301051162a,0x204000301051172a,0x204000301051672a]
def headers_52 : List (Nat) := [0x2000301051662a,0x204000301050f72a,0x2040301050f62a,0x204000301051572a,0x2040001051562a,0x204000301051072a,0x2040003051062a,0x204000301051472a,0x2040003011462a,0x204000301055872a,0x204000301058072a,0x204000301058172a,0x204000301050672a,0x2040003010662a,0x204000301cd0572a,0x204000301240572a]
def headers_53 : List (Nat) := [0x2040003015d0572a,0x204000301820572a,0x204000359010572a,0x204000313010572a,0x204000323010572a,0x20400035e010572a,0x204005a03010572a,0x204000c03010572a,0x204002f03010572a,0x204003c03010572a,0x2045b0003010572a,0x2040b0003010572a,0x204090003010572a,0x2044c0003010572a,0x25c040003010572a,0x234040003010572a]
def headers_54 : List (Nat) := [0x227040003010572a,0x20a040003010572a,0xce02040003010572a,0x1f02040003010572a,0x802040003010572a,0xe02040003010572a,0x2002040003010572a,0x20a0003010562a,0x2040003010563a,0x2040003010562b]
def headers : Blocks (Nat) := [headers_0,headers_1,headers_2,headers_3,headers_4,headers_5,headers_6,headers_7,headers_8,headers_9,headers_10,headers_11,headers_12,headers_13,headers_14,headers_15,headers_16,headers_17,headers_18,headers_19,headers_20,headers_21,headers_22,headers_23,headers_24,headers_25,headers_26,headers_27,headers_28,headers_29,headers_30,headers_31,headers_32,headers_33,headers_34,headers_35,headers_36,headers_37,headers_38,headers_39,headers_40,headers_41,headers_42,headers_43,headers_44,headers_45,headers_46,headers_47,headers_48,headers_49,headers_50,headers_51,headers_52,headers_53,headers_54]

def drops_0 : List (Nat) := [0xb6ca20,0x504,0xcf2c10,0x860010,0x504020,0xa6b8e2,0x8e208a,0xd24945,0x510,0xdd7545,0x10,0xdd6504,0x20a,0x20,0x8a,0x610004]
def drops_1 : List (Nat) := [4,0xb4c210,0xcd6504,0x210,0x9efb4c,0xcf2c20,0x545860,0xb4c20a,0x61c504,0x860004,0xb4c504,0x220,0xd24944,0xb4d251,0xb6ca22,0x945051]
def drops_2 : List (Nat) := [0xdd7504,0xb6b8e2,0xb4c220,0x20c504,0x9c70cb,0xf5c504,0x210020,0x204,0x9efb6c,0x8e2084,0x20a092,0xd3cf2,0x860,0xf5c610,0xdd7551,0xb4d24b]
def drops_3 : List (Nat) := [0x50400a,0x84,0x8f2c10,0xe32c10,0x545964,0xb4ca20,0x20a0a2,0x610,0xb4c204,0xd24a20,0xa6ca20,0x8a20c,0x8e2092,0x20a086,0xb4ca04,0x8c608a]
def drops_4 : List (Nat) := [0x8e2c10,0x510c20,0x610020,0xcd7545,0xd32c10,0x9c6504,0x844010,0xa6b8c6,0x50408a,0x50420a,10,0x92,0xe1c504,0xb6ca04,0xb6ca0c,0x8e2086]
def drops_5 : List (Nat) := [0xf5d545,0xb4d545,0x9efb4d,0x8e2090,0x860c10,0x964c10,0xb5c504,0x964a20,0x220010,0xcd2504,0x86,0xa20010,0x9d6504,0xa20845,0xdf6504,0xb6ca0a]
def drops_6 : List (Nat) := [0x944510,0x945,0x9ebb4c,0x8d208a,0xb6b8c6,0x944010,0x45964,0x860a0c,0x210004,0xa0c504,0x9d7545,0xf5c612,0x51c610,0xd24860,0x220004,0x9c70ca]
def drops_7 : List (Nat) := [0x50608a,0x9c7545,0xa2,0x9c608a,0xb6cd24,0x24b8e2,0x545060,0xf7ce20,0xcd3545,0x964504,0xb4d250,0x610504,0xcd30c5,0xdf6d24,0xa2acd3,0xa6bcd2]
def drops_8 : List (Nat) := [0xf5c60a,0xf6ca20,0x204010,0x20c,0xa6b860,0x8f2c20,0x12,0x506,0xdd7544,0xc10504,0x9e6c20,0x8e2c20,0xb6c504,0xdf6c10,0x551860,0xe6b8e2]
def drops_9 : List (Nat) := [0xd24960,0xd24c10,0x245964,0xc5964,0x86020a,0x50c20a,0xa6b8d2,0xa4c20a,0xb4d245,0xa4b8e2,0xb5d545,0xb4d24a,0xc6b860,0xc6b8e2,0xb5c612,0x9c6510]
def drops_10 : List (Nat) := [0x8e2010,0xc10,0xcf2504,0xcd7504,0xb4c212,0x516612,0xd16504,0xd2494c,0xb6f9c6,0xa2cd24,0x9ebb4d,0xa6bcd3,0xb6b9c7,0x204020,0x9e6a20,0xa24945]
def drops_11 : List (Nat) := [0x9cfb4c,0xa6a8e2,0xdd6510,0xf5c60c,0xf5d504,0xb6f9c7,0xc50,0xe1c610,0x504950,0xcd2610,0xa0c210,0x8d30cb,0x8ebcf2,0xe32c20,0x210c20,0xc10004]
def drops_12 : List (Nat) := [0xb6ce20,0xc51044,0xf5d650,0xdd78e2,0x96b8e2,0xe6b860,0xd0c210,0xd24220,0xe2ca20,0xa0,0x245860,0xb5c510,0x9eeb4c,0xf5d651,0x545044,0x964860]
def drops_13 : List (Nat) := [0xdefb4c,0xd1c504,0x24d964,0x651044,0xb4d945,0x8c6504,0xc6b8d2,0xe32860,0xe32850,0xa20c50,0xd24950,0xa20850,0x504c50,0xf4ca20,0x504850,0x964d0c]
def drops_14 : List (Nat) := [0xb4c612,0x844,0xb4ca22,0xb4c222,0xa6ca22,0x51c612,0xd57504,0x86b8e2,0xd24b4c,0xc2086b,0xcd2084,0xa2a8e2,0xe3ac10,0xa24944,0x60c220,0x532c10]
def drops_15 : List (Nat) := [0x632c10,0xa32c10,0xd2ca20,0x504a20,0x504220,0xd24504,0xa0a210,0x9ebb6c,0x20a004,0x20a012,0x20a020,0xb6b9c6,0x8d2084,0x9eba4c,0x8eba4c,0x9c620a]
def drops_16 : List (Nat) := [0x616504,0x9e6a22,0xb4c010,0x964c20,0x945860,0x8ebb4c,0xd2494d,0x8a210,0xdf6c20,0xd32c20,0xb6c210,0x251860,0xdd7510,0x945050,0xf5d653,0xf5d652]
def drops_17 : List (Nat) := [0x24a,0x44,0xca,0x9eb8e2,0x545050,0xcf28e2,0x50,0xceb8e2,0x54524a,0x51c60a,0x964a0a,0xb6f8e2,0x5450ca,0x4964,0x504964,0x92cf2]
def drops_18 : List (Nat) := [0xb4d944,0x24d504,0xb4d504,0x250020,0x60c504,0xb4c510]
def drops : Blocks (Nat) := [drops_0,drops_1,drops_2,drops_3,drops_4,drops_5,drops_6,drops_7,drops_8,drops_9,drops_10,drops_11,drops_12,drops_13,drops_14,drops_15,drops_16,drops_17,drops_18]

def priceIndices : List Nat := [21,27,38,48,50,53,26,56,59,62,22,63,68,71,75,9,76,78,81,82,86,87,88,89,90,92,18,94,95,98,101,105,42,110,112,114,118,121,124,129,135,138,140,69,74,2,141,77,142,20,65,64,6,143,17,24,148,150,151,152,44,155,156,157,158,159,32,14,10,160,161,162,163,120,1,25,70,41,85,5]
def prices : List (Nat × Nat) := priceIndices.map domain
def descriptors_0 : List (Nat) := [4,5,0x51fc04,9,0x40fc05,12,0x410004,0x418409,6,0x418009,0x410005,0x1a,0x2b,0x1f,0x407c05,0x51fc0c]
def descriptors_1 : List (Nat) := [0x420809,0x420004,7,0x19,0x43,0x418404,0x41000c,0x618404,0x4a,8,0x418405,0x41001a,0x21,0x51fc06,0x517c2b,0x410009]
def descriptors_2 : List (Nat) := [11,0x40fc1a,0x40fc07,0x41001b,0x410006,0x420409,0x42040c,0x41841a,0x420005,14,0x41840c,0x407c07,0x1b,0x41001c,0x410008,0x40fc1b]
def descriptors_3 : List (Nat) := [0x418002,0x71802b,0x40fc19,0x31,0x27,2,0x51fc21,0x42081f,10,0x51fc0d,0x61840c,0x40fc08,3,0x618405,0x420006,0x410007]
def descriptors_4 : List (Nat) := [0x51fc0b,0x407c19,0x518409,0x520807,0x41000b,0x618009,13,0x527c00,0x34,0x407c1a,0x60fc05,0x14,15,0x418000,0x13,0]
def descriptors_5 : List (Nat) := [0x41801f,0x3c,0x527c02,0x38,0x418400,0x51fc0f,0x41000e,0x428d1fc0c,0x51fc0e,0x517c38,0x418407,0x41891fc04,0x420019,0x420421,0x420d1fc04,0x418927c00]
def descriptors_6 : List (Nat) := [0x407c08,0x61841a,0x1c,0x2c,0x41841f,0x420d27c00,0x51841f,0x46,0x428400,0x720917c2b,0x620407,0x627c01,0x410013,0x62081f,0x418403,0x41840e]
def descriptors_7 : List (Nat) := [0x420800,0x410000,0x20,0x428402,0x11,0x407c1b,0x42891fc04,0x10,0x23,0x527c03,0x61000a,0x22,0x61000c,0x16,0x517c2d,0x42]
def descriptors_8 : List (Nat) := [0x510004,0x420c10004,0x42000a,0x518404,0x428802,0x418420,0x12,0x618406,0x418006,0x510005,0x40fc1d,0x620803,0x620004,0x420c10009,0x60fc07,0x41891fc0c]
def descriptors_9 : List (Nat) := [0x620809,0x71800e,0x52080c,0x410002,0x428d1fc21,0x71002c,0x41841b,0x42000f,0x72040a,0x418402,0x417c0a,0x428818405,0x618407,0x518004,0x420802,0x420803]
def descriptors_10 : List (Nat) := [0x33,0x407c0a,0x518005,0x517c0a,0x420d1fc0c,0x418419,0x70fc27,0x620800,0x617c0a,0x620005,0x51fc16,0x15,0x520805,0x62040c,0x42891fc06,0x418008]
def descriptors_11 : List (Nat) := [0x520005,1,0x61fc0c,0x407c15,0x51001b,0x51fc13,0x428800,0x418001,0x1d,0x517c2c,0x51fc12,0x428910005,0x418807c05,0x420a27c01,0x61840e,0x52040d]
def descriptors_12 : List (Nat) := [0x51000c,0x620802,0x430c18000,0x420804,0x32,0x420009,0x429018400,0x420407,0x71801b,0x428c10009,0x418401,0x428d18409,0x420c10000,0x51891fc04,0x420c10005,0x51801a]
def descriptors_13 : List (Nat) := [0x418418,0x40fc15,0x431020802,0x428c1840c,0x410015,0x710018009,0x42880fc05,0x51800a,0x720804,0x18,0x40fc04,0x430d1891fc04,0x72000d,0x420927c00,0x42080c,0x61fc11]
def descriptors_14 : List (Nat) := [0x510008,0x618021,0x35,0x51001a,0x52040c,0x418003,0x410011,0x428910004,0x410010,0x41800a,0x51840c,0x71001b,0x71000d,0x51001c,0x429127c02,0x418a18404]
def descriptors_15 : List (Nat) := [0x71001a,0x718420,0x410021,0x418a27c01,0x618000,0x41891fc0f,0x61800c,0x41000f,0x728218404,0x41802d,0x72080a,0x42040e,0x418004,0x428a18404,0x26,0x510007]
def descriptors_16 : List (Nat) := [0x40fc27,0x430e20800,0x618002,0x41fc08,0x61fc09,0x428401,0x4b,0x420419,0x420e27c01,0x428e1840c,0x61fc04,0x417c09,0x17,0x41fc05,0x52091fc04,0x40fc09]
def descriptors_17 : List (Nat) := [0x420e20800,0x617c05,0x51800c,0x520802,0x51841a,0x51fc3c,0x51891fc0c,0x71002b,0x410014,0x420927c02,0x518010,0x418a18405,0x42080a,0x420818,0x617c01,0x407c09]
def descriptors_18 : List (Nat) := [0x41800c,0x2d,0x60fc0a,0x410016,0x520804,0x420010,0x420d10007,0x431020800,0x410012,0x60fc1a,0x418927c02,0x417c08,0x420c1001a,0x620003,0x25,0x42000e]
def descriptors_19 : List (Nat) := [0x520806,0x428801,0x410001,0x507c04,0x420e1fc0c,0x430c20d1fc04,0x420c07c07,0x61840d,0x428c18009,0x430e18000,0x428807c05,0x41891fc0b,0x428010005,0x407c34,0x61001b,0x420801]
def descriptors_20 : List (Nat) := [0x2f,0x51fc26,0x42091001c,0x60fc19,0x410003,0x518006,0x41841c,0x42040d,0x720805,0x420c0fc05,0x620404,0x418807c1a,0x61811fc04,0x618423,0x428a18405,0x418414]
def descriptors_21 : List (Nat) := [0x520808,0x407c04,0x417c04,0x41fc0a,0x47,0x418021,0x431020801,0x41842b,0x428818404,0x710004,0x41891fc06,0x52860fc04,0x41891fc0e,0x41fc27,0x428807c0a,0x518405]
def descriptors_22 : List (Nat) := [0x620000,0x418a1841a,0x520004,0x41840d,0x52921fc0c,0x42880fc19,0x52841000c,0x420806,0x410026,0x620927c00,0x630418001,0x49,0x420c10001,0x410020,0x431220802,0x420418]
def descriptors_23 : List (Nat) := [0x2a,0x510006,0x52000c,0x420c20005,0x418617c0a,0x618025,0x618419,0x61002b,0x530418000,0x418025,0x420d18409,0x52891fc04,0x520d1fc04,0x518008,0x52911fc04,0x517c08]
def descriptors_24 : List (Nat) := [0x428818419,0x518019,0x41891001b,0x44,0x37,0x70800fc1b,0x429018009,0x420c0fc1a,0x420c10002,0x620a27c01,0x51fc23,0x530618000,0x51891fc06,0x41891001a,0x429018401,0x518400]
def descriptors_25 : List (Nat) := [0x428218404,0x52081f,0x520800,0x41003f,0x42060fc0a,0x628e18407,0x530418400,0x528410004,0x40fc1c,0x420013,0x61891fc0c,0x530410000,0x60fc09,0x41fc07,0x71891fc0d,0x429118409]
def descriptors_26 : List (Nat) := [0x430d27c02,0x429010009,0x428c18409,0x429018409,0x52911fc0c,0x428418405,0x430e17c01,0x718006,0x428803,0x618427,0x418a20800,0x728218405,0x418917c08,0x420003,0x418807c08,0x2e]
def descriptors_27 : List (Nat) := [0x417c05,0x71840e,0x42000c,0x607c31,0x430d1891fc06,0x51fc22,0x420d1fc0d,0x42000b,0x620927c02,0x429127c00,0x718031,0x430c20800,0x52080a,0x518000,0x428218405,0x420c07c19]
def descriptors_28 : List (Nat) := [0x417c01,0x72080c,0x620801,0x50fc0c,0x520419,0x418005,0x518434,0x71801c,0x70fc10,0x529110007,0x428b1000a,0x42911841f,0x429028800,0x428c18407,0x30,0x528510004]
def descriptors_29 : List (Nat) := [0x420407c09,0x52861000c,0x420d10005,0x418910005,0x431127c00,0x41880fc09,0x42080fc09,0x420c0fc09,0x628800,0x431220800,0x420000,0x61001a,0x518021,0x420819,0x420002,0x420406]
def descriptors_30 : List (Nat) := [0x36,0x720819,0x728c00,0x520019,0x40,0x430c20d10005,0x520809,0x420c2040c,0x517c42,0x618022,0x418018,0x3b,0x40fc0a,0x420d27c02,0x630618001,0x420c07c05]
def descriptors_31 : List (Nat) := [0x41891fc12,0x41891fc13,0x428c1840e,0x718400,0x51fc00,0x528800,0x428403,0x420d1840c,0x52040e,0x510011,0x41fc19,0x618001,0x51fc07,0x407c00,0x428000,0x518407]
def descriptors_32 : List (Nat) := [0x417c00,0x410034,0x430d28510004,0x4f,0x418a1fc0c,0x518431,0x430c20c07c05,0x429017c0a,0x517c37,0x62040d,0x420812,0x420821,0x428910006,0x50fc05,0x60fc1b,0x52821fc04]
def descriptors_33 : List (Nat) := [0x51891fc0e,0x430d27c00,0x418427,0x41891fc16,0x72091fc0e,0x410618405,0x430e20802,0x610012,0x607c19,0x428d17c08,0x420414,0x418910004,0x418918006,0x51000f,0x428c02,0x418918404]
def descriptors_34 : List (Nat) := [0x517c00,0x72891840d,0x428920019,0x41891001c,0x620001,0x620002,0x518009,0x71000a,0x50fc07,0x520000,0x517c07,0x417c19,0x520819,0x51840d,0x418019,0x428a18419]
def descriptors_35 : List (Nat) := [0x628e1840c,0x618409,0x429028802,0x430c17c01,0x618413,0x70800fc05,0x710018000,0x420021,0x618617c05,0x428a0fc05,0x618003,0x41843d,0x520927c00,0x418435,0x420d1001a,0x61891fc0d]
def descriptors_36 : List (Nat) := [0x420c07c1a,0x418818404,0x420c20800,0x429018402,0x41881840e,0x620423,0x62060fc05,0x610025,0x528c00,0x41891000c,0x418918008,0x629010000,0x420c1000c,0x428d2040c,0x51000e,0x407c02]
def descriptors_37 : List (Nat) := [0x428c00,0x728c02,0x520409,0x520006,0x61000d,0x61800d,0x3e,0x528618404,0x518007,0x518433,0x518420,0x431020d1fc0c,0x420917c2c,0x610042,0x629318400,0x718a1841a]
def descriptors_38 : List (Nat) := [0x631220800,0x418a20803,0x61001c,0x418022,0x429028801,0x530418002,0x418418009,0x431418000,0x420c0fc07,0x429018000,0x71000b,0x62040b,0x62040e,0x410417c09,0x428910011,0x418927c03]
def descriptors_39 : List (Nat) := [0x618a1800c,0x61801f,0x428a0fc19,0x418a0fc09,0x420a0fc09,0x420e0fc09,0x51fc14,0x528720414,0x510017,0x420a1fc09,0x420808,0x61fc14,0x728f1000a,0x420408,0x420d1fc26,0x618b1000a]
def descriptors_40 : List (Nat) := [0x52041f,0x439018927c00,0x418033,0x431127c02,0x720821,0x41881841a,0x420e20000,0x420e20803,0x418a18406,0x428e18406,0x418818409,0x618029,0x428a20800,0x418a20802,0x720809,0x618400]
def descriptors_41 : List (Nat) := [0x628400,0x620a1000c,0x610000,0x420e1fc01,0x41850fc05,0x420918009,0x520400,0x520814,0x620e17c05,0x620e1800c,0x41fc14,0x420412,0x520803,0x72921840c,0x72881840d,0x720d1800a]
def descriptors_42 : List (Nat) := [0x420d18019,0x420918019,0x728a1000d,0x61fc0e,0x518011,0x40fc0e,0x418011,0x420811,0x429018001,0x61802a,0x728c01,0x29,0x61fc01,0x517c0c,0x518418,0x420400]
def descriptors_43 : List (Nat) := [0x51841c,0x520818,0x518001,0x41801a,0x24,0x610034,0x420a18404,0x617c36,0x720019,0x61fc1f,0x428418427,0x610041,0x507c34,0x430e20803,0x420c20407,0x718008]
def descriptors_44 : List (Nat) := [0x720005,0x630418401,0x42891fc0e,0x428a0fc0a,0x728e0fc0a,0x528410012,0x70800fc1a,0x610004,0x429018002,0x410028,0x710018002,0x420813,0x708017c09,0x630410001,0x42891000e,0x50fc1a]
def descriptors_45 : List (Nat) := [0x50fc10,0x417c15,0x710035,0x61811fc14,0x520d27c00,0x70fc0a,0x420427,0x528d27c00,0x710032,0x720004,0x418818405,0x420d27c03,0x60fc31,0x420c10003,0x418818400,0x410410005]
def descriptors_46 : List (Nat) := [0x420e20801,0x420e20802,0x418438,0x430e20801,0x431220801,0x717c00,0x620019,0x42881840f,0x50fc1b,0x420805,0x42080d,0x620c07c05,0x618438,0x420010013,0x420c17c1b,0x429020009]
def descriptors_47 : List (Nat) := [0x507c0e,0x418411,0x420411,0x617c09,0x3d,0x720807,0x728c03,0x420b07c01,0x518402,0x71840a,0x410018,0x707c01,0x618420010,0x4d,0x520820008,0x420f0fc28]
def descriptors_48 : List (Nat) := [0x430c20817c0a,0x618b1002c,0x528618021,0x707c17,0x707c10,0x71803d,0x70fc17,0x48,0x617c28,0x717c40,0x717c1f,0x70fc28,0x420840,0x420e1fc14,0x428910008,0x518820005]
def descriptors_49 : List (Nat) := [0x518818407,0x430d1891fc0b,0x51891fc12,0x410418407,0x629317c00,0x620a20802,0x428817c0a,0x418b18420,0x41041800a,0x420a18406,0x420817c0a,0x430d18a1fc11,0x430d1891fc0e,0x730c18000,0x420828400,0x418420005]
def descriptors_50 : List (Nat) := [0x620d27c00,0x720d27c00,0x530418403,0x530418402,0x720927c00,0x518818000,0x520c18000,0x530818000,0x531018000,0x420c0fc19,0x410037,0x710006,0x710011,0x71000e,0x620406,0x620411]
def descriptors_51 : List (Nat) := [0x517c32,0x530718000,0x530718400,0x618927c00,0x718927c00,0x530410003,0x530410002,0x52851000e,0x530618002,0x618018,0x620a20000,0x530610000,0x71003d,0x71fc27,0x61fc0d,0x720827]
def descriptors_52 : List (Nat) := [0x418910010,0x428910010,0x728d1800a,0x51891fc0b,0x428927c00,0x62091fc0d,0x439418927c00,0x728c07c0a,0x420827,0x431418927c00,0x528927c00,0x520d1fc0d,0x529127c00,0x720d1fc0e,0x439020d27c00,0x428810010]
def descriptors_53 : List (Nat) := [0x428a1000a,0x439420d27c00,0x728e1000a,0x431420d27c00,0x531527c00,0x439029127c00,0x439429127c00,0x429018927c00,0x618807c0a,0x429228800,0x620806,0x420a28400,0x418a27c00,0x420a27c00,0x420e27c00,0x4c]
def descriptors_54 : List (Nat) := [0x61841b,0x420c10007,0x420927c03,0x420e20003,0x420c1fc01,0x431220803,0x429218400,0x429318400,0x418818402,0x41,0x61841f,0x430f18000,0x620a20800,0x61002c,0x418a20801,0x42881840e]
def descriptors_55 : List (Nat) := [0x520a20800,0x428c18419,0x420e10000,0x610002,0x628a18000,0x707c00,0x407c31,0x518a1fc11,0x439018a27c01,0x439029227c01,0x439429227c01,0x420918000,0x420f1000d,0x428c1840d,0x629220000,0x629220002]
def descriptors_56 : List (Nat) := [0x629220003,0x430d18000,0x420d18400,0x430d18400,0x72911000e,0x629010002,0x629010003,0x518403,0x41891841a,0x731620800,0x731620802,0x731620803,0x407c14,0x430c20802,0x42001f,0x520821]
def descriptors_57 : List (Nat) := [0x420422,0x718a1000d,0x420c10018,0x430c10002,0x61840b,0x618418001,0x710418001,0x407c0e,0x418818001,0x40fc06,0x40fc0d,0x420c18001,0x417c06,0x728418001,0x417c0d,0x428818001]
def descriptors_58 : List (Nat) := [0x428c18001,0x430818001,0x430c18001,0x431018001,0x431418001,0x607c09,0x510010,0x728800,0x728400,0x627c00,0x41fc01,0x718000,0x710000,0x627c02,0x420a0fc01,0x420e17c01]
def descriptors_59 : List (Nat) := [0x520a27c01,0x430e27c01,0x431227c01,0x420d18001,0x430d18001,0x420016,0x507c19,0x420d20001,0x430d20001,0x420d28001,0x429118401,0x420426,0x420814,0x418426,0x520402,0x518427]
def descriptors_60 : List (Nat) := [0x420810001,0x430c10001,0x61842a,0x717c01,0x420402,0x417c1b,0x60fc01,0x1e,0x510001,0x520001,0x528001,0x529020407,0x718530418000,0x620d1fc06,0x620d1fc04,0x62030fc10]
def descriptors_61 : List (Nat) := [0x430d28510006,0x52071802b,0x430e28510011,0x430d2851000e,0x52921fc14,0x518920807,0x441431418927c00,0x51803b,0x628e18423,0x420e20407,0x418a18409,0x429010003,0x441431520e27c01,0x730e1891fc0d,0x428d1fc22,0x441431418a27c01]
def descriptors_62 : List (Nat) := [0x428018404,0x630c18000,0x528618406,0x42900fc19,0x439230418001,0x428d1fc06,0x439630418001,0x431630418001,0x70820fc0a,0x418020,0x428c18000,0x52000e,0x720018000,0x418b0fc17,0x520818000,0x439018818001]
def descriptors_63 : List (Nat) := [0x41040fc07,0x418818009,0x41000d,0x70800fc07,0x70800fc19,0x528510006,0x628510011,0x50fc08,0x618617c19,0x618617c1a,0x620a20002,0x52821fc0e,0x428d30227c00,0x52821fc0c,0x520217c2b,0x439520d27c00]
def descriptors_64 : List (Nat) := [0x431520d27c00,0x429120d27c00,0x439528d27c00,0x51891fc0f,0x52091fc0b,0x439020927c00,0x439420927c00,0x431420927c00,0x438c29127c00,0x731020800,0x620428401,0x420b28400,0x429328800,0x418020803,0x420c20801,0x420c20802]
def descriptors_65 : List (Nat) := [0x429018403,0x720c10000,0x418818403,0x41041001a,0x418818401,0x620e20800,0x410618419,0x41061841a,0x731220800,0x428e18419,0x520e20800,0x429010000,0x531220800,0x418b18400,0x530710000,0x530618400]
def descriptors_66 : List (Nat) := [0x428818400,0x428d20a27c01,0x439520e27c01,0x431520e27c01,0x429120e27c01,0x439120e27c01,0x439528e27c01,0x520a1fc11,0x439418a27c01,0x431418a27c01,0x439020a27c01,0x439420a27c01,0x431420a27c01,0x439020e27c01,0x439420e27c01,0x431420e27c01]
def descriptors_67 : List (Nat) := [0x418a1fc11,0x438c29227c01,0x429018a27c01,0x51fc3b,0x41840f,0x41801c,0x41850fc07,0x420918002,0x429020918001,0x41850fc19,0x629220001,0x62901fc01,0x420d20000,0x507c00,0x510000,0x520003]
def descriptors_68 : List (Nat) := [0x610021,0x610026,0x420d18402,0x439029118401,0x528400,0x430d17c00,0x431410000,0x629010001,0x71891840d,0x418b1840e,0x518432,0x528803,0x520407,0x420d2040c,0x4e,0x420d20800]
def descriptors_69 : List (Nat) := [0x431120800,0x731620801,0x428917c0a,0x430d20000,0x430d20800,0x42880fc08,0x430c20000,0x428c1000c,0x42911fc00,0x429120400,0x429120800,0x428c03,0x431018402,0x518423,0x420c10011,0x418026]
def descriptors_70 : List (Nat) := [0x418007,0x528403,0x51881841a,0x439430820801,0x418910011,0x41891000e,0x520c07c07,0x439020810001,0x418407c07,0x420810009,0x428c10000,0x430c10000,0x431420c10001,0x420c0fc27,0x439029010001,0x618411]
def descriptors_71 : List (Nat) := [0x507c06,0x51800b,0x528c18001,0x607c2b,0x407c06,0x718418001,0x720418001,0x40fc2b,0x41800b,0x41840b,0x42040b,0x42080b,0x520406,0x617c19,0x617c1a,0x530227c00]
def descriptors_72 : List (Nat) := [0x430927c00,0x720806,0x707c2b,0x50fc02,0x50fc04,0x517c04,0x520e27c01,0x528e27c01,0x430a27c01,0x429227c01,0x50fc19,0x518002,0x420918001,0x520002,0x528000,0x51fc19]
def descriptors_73 : List (Nat) := [0x507c1a,0x607c11,0x707c0d,0x428918401,0x418014,0x431118401,0x431518401,0x420d18401,0x430d18401,0x420920401,0x531520401,0x431120401,0x429120401,0x431128401,0x429128401,0x51001d]
def descriptors_74 : List (Nat) := [0x420b0fc01,0x40fc02,0x529010001,0x531010001,0x520427,0x528802,0x430810001,0x431010001,0x429010001,0x420d20801,0x430920801,0x430d20801,0x431120801,0x420d28801,0x431128801,0x429128801]
def descriptors_75 : List (Nat) := [0x420b17c01,0x40fc0c,0x417c02,0x717c11,0x417c0c,0x41fc02,0x72080e,0x531418401,0x428818401,0x417c1a,0x428c18401,0x430818401,0x430c18401,0x431018401,0x431418401,0x429128c01]
def descriptors_76 : List (Nat) := [0x431020001,0x431020401,0x42041f,0x431028001,0x430820801,0x430c20801,0x518401,0x520401,0x528401,0x70fc01,0x520801,0x528801,0x528c01,0x71fc01,0x420001,0x420401]
def descriptors_77 : List (Nat) := [0x727c01,0x428001,0x428c01]
def descriptors : Blocks (Nat) := [descriptors_0,descriptors_1,descriptors_2,descriptors_3,descriptors_4,descriptors_5,descriptors_6,descriptors_7,descriptors_8,descriptors_9,descriptors_10,descriptors_11,descriptors_12,descriptors_13,descriptors_14,descriptors_15,descriptors_16,descriptors_17,descriptors_18,descriptors_19,descriptors_20,descriptors_21,descriptors_22,descriptors_23,descriptors_24,descriptors_25,descriptors_26,descriptors_27,descriptors_28,descriptors_29,descriptors_30,descriptors_31,descriptors_32,descriptors_33,descriptors_34,descriptors_35,descriptors_36,descriptors_37,descriptors_38,descriptors_39,descriptors_40,descriptors_41,descriptors_42,descriptors_43,descriptors_44,descriptors_45,descriptors_46,descriptors_47,descriptors_48,descriptors_49,descriptors_50,descriptors_51,descriptors_52,descriptors_53,descriptors_54,descriptors_55,descriptors_56,descriptors_57,descriptors_58,descriptors_59,descriptors_60,descriptors_61,descriptors_62,descriptors_63,descriptors_64,descriptors_65,descriptors_66,descriptors_67,descriptors_68,descriptors_69,descriptors_70,descriptors_71,descriptors_72,descriptors_73,descriptors_74,descriptors_75,descriptors_76,descriptors_77]

def prepared : Blocks Ticket := prepare prices descriptors
def paidGrammar : Codebook := (3703,9,13,[
  ruleBlock 13 16 0x1500a803601b73bb9dc02a015003801c01e00f00f00780300180048024024012006003000200100300180060030020010000000,
  ruleBlock 13 16 0x1680b400802802b815dd18004000802808a0450008040060030000803409c04e00c807c09604b00e0059cf0e7801b00d9cf2e79,
  ruleBlock 13 16 0x300181d320077483a2801400a0330198048024040820400802574aba4c04e0277473a48066033010808400e01301f80fc056004,
  ruleBlock 13 16 0x3481a416e0b7001b9e40a2051000b9ec00ce7a03901c9cfae7d00639f00ba05d045022808404200039dc062e9f03601b1cf4e7a,
  ruleBlock 13 16 0x746ba3417a0bd75280b81920c903f01f80c6063003ba081800c002a01501620b103781bc07203900f3a00012e7e00c39fdd2eea9,
  ruleBlock 13 16 0x25ba2c06ce8800dba15d00e800660331d0ce86063031800200073fb9fc03003f01d00e9cf8e7c05582ac07a007743ba1c10e087,
  ruleBlock 13 16 0x74bb9e002ae8373d8029ceeeb807f83fc19e0cf0288085d02e8102d01680ea075003800427c13e7423a101bc0de04e0270026013,
  ruleBlock 13 16 0x153a181740ba75bba2406800a00939f4270138090048012009003c01e01a40d203d81ec06e03702bba501f80fc00c806407803c,
  ruleBlock 13 16 0x5702b812c00c02e80241aa0d500a8024018001073839c1c80e40528295d0404f0198001d62eea74c3a6001a00d016ba58060e8f,
  ruleBlock 13 16 0x5a02d00480220038029d38ec0019ba6dd6ee780fd87ec080040011008800eec9748ba4401ee8109784bc06c0780333a8823a11d,
  ruleBlock 13 16 0x173a91d40ea0745ba2c11a08d0008191d640437730094008e780363aa020a105048027c06801007683b404801201c800c39c1ce,
  ruleBlock 13 16 0x13ba743f01f8036060c28814408704380bc05e03180840f6ee30453ab1e42e9273db9edd3ce780d806c028214102c0161d64ee4,
  ruleBlock 13 16 0x3180880f0ee005ebb15d88ea4024ba9003ee780d206901c20e105402a01440a20260130186039040bc95d68ed675abad5d46ea3,
  ruleBlock 13 16 0xa505281b60db049824c09005a012015003801c0210005d3cef4741ba0c00e0240030004162ebd0a9854c1d40ea77e81a809604e,
  ruleBlock 13 16 0x75280dc03600c73ebc79d28e940003a102ca16502b84680f010b081040804804201380cc06c021000800c0e6ef30033a9c32a195,
  ruleBlock 13 16 0xac80cc03e01f0110004002f5903fbcc5d74f2e74f3a5dd0ae850d506a824612308a045012c096042021000c05a029014805a03c,
  ruleBlock 13 16 0x48000002400004e3b60024eaf022ba45cf6e8a0233a29d10e8873cba1dd54e8473f39f85762bb108084040820400a8660002082,
  ruleBlock 13 16 0x10ba69d88e907913a28006e8775739f0066e7700a883440e20706c03600da06d742816800602103c80340c000c0180025d9e001,
  ruleBlock 13 16 0xc606302ee1770a3851c27613b084042013203c01c803c0de009787001c03c007003800c0360017573d2de36f28761bb0c0baead,
  ruleBlock 13 16 0x123a840c028e00c06240ea0a504f827c0060557a080e807201e004800df34f087533bfc07eecd07b3b29cf0e890f3079833619b,
  ruleBlock 13 16 0x76dbb6dd8cec60393ac1d38e99744ba4c11426a0b405a1d10078024012007a03d010802400c0090120005d5e0000903bc0084eab,
  ruleBlock 13 16 0x4c8a144622310e887443241920a8054037209f7518130002043046810809002d000808802a01e00a804808400f0098028012000,
  ruleBlock 13 16 0x7418145d1604e01a00d002001000c001ddecfb87a2be41ee2f440003b68026ed7012bb31d7eebf034bad805ce9074f3a24606303,
  ruleBlock 13 16 0x79039e03a83ea7690b944c826412909484322190ff07f81d41d7754060c2f417a085842c00c0d801b82f80de08400801fc07805a,
  ruleBlock 13 16 0x75300300540077dd801804e00674100040c20010000004014f727d53c11e72ed50663b49cf4ea703b3a7dd36e9b73bba101ece7a,
  ruleBlock 13 16 0xee877438a1c50ba05d01ec0f6061830c1d40b400d81edd4a04c0230118486045075810c35a02d01580ac0a40280210091d2a019,
  ruleBlock 13 16 0x74f3b99f1aedc0153b45d9aecd73e3b2de26ec975e3af00a2eb374eba75e40e8974e39ec0362af0330a0801e25e0fa87d43d21e9,
  ruleBlock 13 16 0x8028c12e097027813c12c0427c200e41f202700b00580a201573b804804800f74e001dcf600701680181c400474f3c4423af07,
  ruleBlock 13 16 0x7773bb9ceeece03f3b080a8ebe0303a99deee8f75a3a1c04ae781680b41d5826a12a895447423a00008943961cb0dc86e41500b7,
  ruleBlock 13 16 0xcf018c092049003012008604309600cc25203008d00c018602a7c4009c1c201e004803c036009006001de12fbf01d3ec01a4f49,
  ruleBlock 13 16 0x11b88dc4442220db06d82d616b0a685340ce10900d842002a1027f0836ddf80ba04c82d01080b4011024c11c08e7cf01f001207b,
  ruleBlock 13 16 0x97bc29dc0f02030bc0418ced0037baf007ee98012ba25ff4e78754b9e03c034e1650b285822c115c0ae04f827c13b09d84b0258,
  ruleBlock 13 16 0x8048149df404e7f401180ba02a003006c000016033803408000d7ba001c120001015000413900b7a3bf9420af1d7c2bc65e20f10,
  ruleBlock 13 16 0x6188d04262130ed0769d1e18f09485c40ba16b00a85ac24c12600a84441f20f907983cc0200b8085827011608b01e01c814a069,
  ruleBlock 13 16 0x7c4bc01dc4ee2767bb3dd80ec9043bb1dd58eac755baadeccea473c3a4c092e9004a3a25e26e82755ba060b2e7b04fb9dc672339,
  ruleBlock 13 16 0x74080540d80150e580480a800f019803c72000977400100b400100f0005e6c00004f8000205052747400841afd67723f41e90f99,
  ruleBlock 13 16 0x19824c0260910a681ec22807803b01d821c07501801c811605e01e0151ee003100380b9ece02d00000906f602104c808404e021,
  ruleBlock 13 16 0x16e0b700482d614b8a5c0f6288127893c04823d112889442c21610508283661b31f0869c3421a10af857c2b815c09904c9ed2111,
  ruleBlock 13 16 0x760bb05d6ceb67413a92034ea2747ba3de72e8876b3a21d74e8086bb9f5df2e7b1aa14040303bd1ce0e702dc3511770bb9fe82e5,
  ruleBlock 13 16 0x7843e3004af687b03d80002f468193ce9d16f240acbc7014aefe0843bedfa2eed775bbac1f8ee9067bb841bced976b3b55d38ec4,
  ruleBlock 13 16 0x10808800002107c80480ce0100a5003dd3400978a001c0b4007006000c00c0030240005cf30e0088c23a10106179a3fb8074fdc,
  ruleBlock 13 16 0x80c02a001a0a30318259f0e0880cc021c10807e1c201d409c075078018dff806084d010837e03c02d00b5eb8027039009c078024,
  ruleBlock 13 16 0x378e3600c35a1980cc05b22d97d689cc45c22e10f887de641d1757067830c186012060005415376984bc0ba10887583b40260b2,
  ruleBlock 13 16 0x73fbb39d94eca0603afc072ebb74d3a68020e8a74fba25d04e82756ba05ffee7b7d639ddd36e7788b1519d7a3db7500eb8000393,
  ruleBlock 13 16 0x774c065e0901111a3fcdd38f95742bdbdeb4f5a79c3ce1e6af3504ebc51e34f0906abc0dd5aefb09c3bc4120eef7b73b8401eedf,
  ruleBlock 13 16 0x4808400c02185f8059ef00150ba003c04e00f000001c1be0047c9000c09200100e0005de313d0d544e1d9106585340e808b037,
  ruleBlock 13 16 0x74181a400005b00f0154018055019814426a04876a010809004278d00e40de03300200c405c02e05100b4074028010809c498021,
  ruleBlock 13 16 0x303d826a0f07a503b43e40c305302980b40a20ac827c00009f80402701f209c84202440960847af81e1d3a07276a81bc0d406a,
  ruleBlock 13 16 0x123091845622b03f07bc0b41e90f1878c21c1d17d186f05221bc0de06f00b41ad7828679d0618f73f8624300180018055a114111,
  ruleBlock 13 16 0x754ba25d4ae82003b9ec54057682f135c1c83990000e586d23697428d2c06c30f1518a8c52829484389e44e027013089844b625b,
  ruleBlock 13 16 0x78bbc5e148f15795bc4415cf068c33c00126efc7963bce08aee373bbb69db2ed97433b45da0ed07e23ac05e2eaa7533a983b4e98,
  ruleBlock 13 16 0x443f31f14fc884c3e99f3af9d7ce3e721e0f917dcbe0def4f7a7bcbde5feef637f33d7df92f5d0113d40030f4d851bd09e90f1b,
  ruleBlock 13 16 0xc646d1de314b02044f80630f777dc3d9d0f0e8886c37a3710918dbc241d210897ec41bdf3f05b7e140741ed0041bf3ffa358fe0,
  ruleBlock 13 16 0x42807c08401b078805807801283c003c10800f02400300240077f58018090006811000c16e00374700040c00017d60000348000,
  ruleBlock 13 16 0x381523be05208d01384e604873d810003c03900180e40a403109300a8258027019809c06002776a009064202106d8084060021,
  ruleBlock 13 16 0x1b03241820c102a02a22940a277c827413209915a824c3de08a03a81f9f7a07901201b011a06604681861060600060181d42054,
  ruleBlock 13 16 0x2d099c5fa23175a08a22bc21319088043a81d40e107080901ad7f4861820414a09a84d40001267b384460ec0d5813835423a0d5,
  ruleBlock 13 16 0x76a3a15fbee837bc3a0ddaae7e01239f41aae7902b91d00604350e4107453a4110720fcc64832418c0c6063c30c0120b3404e26d,
  ruleBlock 13 16 0x770bbedeecef505d3bd5dd8eec7f53bac074ecc001bb21d06eb67adbac1d60eb0758ba9dd4eea7856ba69d2ce9600aba5809ce8d,
  ruleBlock 13 16 0x741bd3a2e8f4a786bd0a10cf417a03d0021cf3202ebcbde54f2a7603c9a020f1c7d73c60000f1878b3c59d38f0e780bc062e0efc,
  ruleBlock 13 16 0x827414401f04c8e2c125f8303d803c0a415d00d741bf6a168fca8563f1df6afb50ed3eae0b0f947bdbdede6ef728593d7032af57,
  ruleBlock 13 16 0x91347ce31d1ad8b746ae0f717d826c51a2931278ddc499ecb125760c489f9711888ac375fa50db7cbc2ec34f0ab8134272181088,
  ruleBlock 13 16 0x2a00480a2012759002814000a01f80280ae00900c00240ae007003001c6240060668018060006874800c11a001144000008a000,
  ruleBlock 13 16 0x4200d809e03474b80c410a03101f80c007202d00180b42c40270128095d38024048008810802188a006c18c018759805481c015,
  ruleBlock 13 16 0xe1013a20004c0b101200f004873f80fc6ea03f0c180fdd8003d00380f612c03c73f00f00d203c02880f079203910b00e4042039,
  ruleBlock 13 16 0x75e823459a08703e01f004e0781f801d441406f033819dda8063012018c01806319501760a005a015015415c0540960144158051,
  ruleBlock 13 16 0x88d03541a00d015903301940ca050031dd640c4000830005c0b805a82d5dbc0a2024028805a0990468259e5a09300d824002c08e,
  ruleBlock 13 16 0x77e84f0252129743047651611a08d04681941187aa045c126117019845c258111096042c0020fd07b83ddd4c0e4015036c2c40d8,
  ruleBlock 13 16 0x13c89da2c423d00308dc0d220d00488062a61dd102070a54e16200605702ac15600c0540012150786852c15c1470d38510006141,
  ruleBlock 13 16 0x1ea8f547743ba00d8e05e463661ab8d5e1b83540048ccc61e30f29d0bb815c2d30528b289302c404c8af9cf82977510a084f2279,
  ruleBlock 13 16 0x88ba01d70e7f7feb9f9d1ee7e01839fa104e7a773983c6e45af07095249fc4fe18493bc94e46e21d90ec85842c0120ffc53a3e4,
  ruleBlock 13 16 0x777bbbdddaeed9553b7027cedb769bb4dd5cecb064bb0c0c6ec175f3af9d50ea8750ba85cfee980abba4de58e8a0063a14126e81,
  ruleBlock 13 16 0x767bd360f4f477afbd16038f43793bd0de78f3c8173cede66f33193bcc01ecf308cabc98002f15793bc36552eff7e7bbce570ef2,
  ruleBlock 13 16 0x7c53f75faafd57ea3f51f68fb40093ebdcfefab7d43ea1f4efa70a3be91f08fa07c7be3df62f7e913bdd82caf617af3d78084f5d,
  ruleBlock 13 16 0x2e3c3ea4110d9924c3322ef0c70b742da2d908b16541b20eb05c907c1060bf03101e40be18b02507b404e00b00592ec00c432ff1,
  ruleBlock 13 16 0x8b6c7480c31c989dc6fe0371b1916c67c54119391ac64039116994fc56e52f14c876c515e1313a8a8c4b815712099244480eb111,
  ruleBlock 13 16 0x91802408a00974a801005400373c80041e6001054000405c00181b4c860692f873f4b920ad2d38284acc04f26f951498e3251d8,
  ruleBlock 13 16 0x78084a9801e18a807800001c031806c0da01674c804dd4201205e803c15c00f0c8003415e00d0108031eee00a01e8029d62009,
  ruleBlock 13 16 0x1201143ae04200900f457003c0d980f021603c04200e40020348b300ce33203000680c054c02d04280a010202775c8084450021,
  ruleBlock 13 16 0x1f81d49f007203801c1d3406f04b0185f0c05b003016c072055081014640404875f812006604800f01200360480008120000046,
  ruleBlock 13 16 0x9a282dc7980b400a82d00360b19a582bc1080ae05482a41080a804e827401209c05d024c03608d93982163ac085894020409c07e,
  ruleBlock 13 16 0x9904506ba108083041810e10275d03f01e80f401203cc12c0f007703b9dda0ea7e983847920de06783780260d90ba033c1080c9,
  ruleBlock 13 16 0x5d0624bfa186364860c1fe17a9c405d00241740780589fe415001b04e1d0a13500084b5ec812c092049008a12315a845c22e117,
  ruleBlock 13 16 0x1bc0de06c63638aa8d7640a2fd0420b89f422df0030b667362c414d0a6a0e027f13689b49e4246240074401e1b986b06a8d561aa,
  ruleBlock 13 16 0x778173491e4bc0a692c00d84aa24d926c26448674a11d089a44d009111084042094090082ee3f62d18f61d8a3b49d38eac7563ab,
  ruleBlock 13 16 0xfba26568e867813a0ddcae831623a0c7e0e7e7dcb9f412ce7c73e39e4072e7900339e5dd0e7876439dc19e6ae0f198fc744612,
  ruleBlock 13 16 0x7c33c49ee6efd77d3be9d78ee77613b941feee2740bb7ddbaedd03abb7665cedc77b3b45d8eec7746bb19de4eaf0483aa8432e96,
  ruleBlock 13 16 0x843e89fc4f9b7623e0405cf8173f3df1eeaf7504b3dac234f600a53d59f2af510513cf4390f36908bca404af1f79a3c7a0fef14,
  ruleBlock 13 16 0x810c27401f09582d41fa0f907c98f41c632f0680db41922b304873ec0ba3f102774dc055cf700f08bc006150fff7663f71f2cfa5,
  ruleBlock 13 16 0x919c795e7d1cb92ac709d5f1b0006c55034f1447c9c4f00e11318c0c47e3d311b90fc441d4510c99a43ca3450e304fc3123150c1,
  ruleBlock 13 16 0x965cbde0e52e0a03cb1e8192c1950caae7d128083ec9b2829253a054929dc9239999c8940f72238df48566471fa75d47e63391f7,
  ruleBlock 13 16 0x780040060018fd8001e2400004980006eb3bca17cee276f3a81294e7c24d3869ad4de648d35d05a4d3415d32598ecc7dd392fc,
  ruleBlock 13 16 0x8b90010326004012801003e004794800dda2003757000dcf4003070800de9a001097800423a00106a8004126001044000408a001,
  ruleBlock 13 16 0x75d003dd7200f171003c33e00d03d803400000d0cf003079e0090630025eb4007025801e2ec0067a60019d90006084001801e006,
  ruleBlock 13 16 0x757006c01a01b95e0061da801805880600a8018012006007e0160108059cfa0150b7005400201304380481520100500041de400f,
  ruleBlock 13 16 0x9bd0095ed202207980880540220060089d3a021196808464e02102a808405a021012008405601f012807e0ec01e0b70079f5a01b,
  ruleBlock 13 16 0x500c000603007400b817602e01b80b899c02d00300b68d602ba1600ac29002a01580a004a0287ad809c54c02701b009e8d4025,
  ruleBlock 13 16 0x8a00e414403904b00e404803900780e40000397cf00de09203685500d1e9003403a80d232803389580cc22803301080cca68030,
  ruleBlock 13 16 0x89c8109d4204207c810812604200601080f204093900fe2f003c76380f082e03c11700f031e03c05280f002a03c9b780e5d74039,
  ruleBlock 13 16 0x9d10151d8405473f0151ec805133301443d804e0180139e1a04c0110124b7004809d812013804801e01205ee04513f81163da043])

def payloads_0 : List (Nat) := [0x406201f05300ae07e4b9,0x400801f111b9e288825522ca3e91ee8f4,0x400801f111b9e288807822ca3e91ee8f4,0x403e0a678f80940a425803c0324aa4b61,0x304801280e88b245947e980c8b2459,0x304801280e88b245947e980c8b2459,0x406201f0533b9897242c,0x1803d11629eea977447f23f916122e000503e45c,0x20d002184d80261510368341206900,0x1017034c1760be00102ec0284b9,0x20d0021804c5001210008551206900,0x3007a22c53e0dcee813fa4184fe13513fa4188b800138289fc8b80570ea917067e017,0xc90a4e81969d681684fe13513f92f00b6b6a13f92f16cee7b0ec2d900024bc,0x334481480adcf01969d6d2a104427f0cab9ec3b0001,0x40320e278fc9d032d3ada540ba04ff4a813f8004506001,0xc909d6f3cb09ac7f23f8b6d02da07c210135000a0942cc33f0b339ed03f0fc0240cfc02f0fc]
def payloads_1 : List (Nat) := [0xc571d26e9783812e40051808c00f0cc0cfa330304ecc0c1bc890ade4276b76016981805a6065b988996e013b30310bc06e02d01b8359f4602d,0x1018801003e0a6015c0fc972002,0xbdc2138f557f0bcea62efa104cbd54aaa90c4863e38054909484bd5422a5552aa8005f7d024,0x174abba2160f119778031e9606613989cdf1c558143036004433f000a43c0030fc,0x1814493a3c65197608360ab000c06c0a25f1c912760845521f0fc73e0120a32e7c,0x309e7fb45c85240c941589601920e5147a460aaa0c902a86105180c98fb47d800a1864141c2122a36f,0xc279fed17214d8325056258114a46105629814a83240101860109c2122a36f,0xc279f5303f028c1184b03fc03c00380f00e58232484b586097c7182523c07803801e208c91b,0xc279f5303f005c1184b010b777004608c9212d61825f1c60948f01e208c91b,0xc279cf0ff676080844b117509a81981ca60c306433cc1809a11603c00cc0552d60120c12066,0x184f39e1fec13501383c04b117509a9830c190cf30602684580f02d60120c12066,0x5d194467903a544b106797010b045242c96ccb665b306701e1c2c26a552216009c85906776181e019200b5be4bc0b58552,0xc885f613f89ef82940eb231117c36a1b50da76e89620ce1353018e70aaa39c91880d20ce00e493c8c5248603,0xc885f613f812c419e1df0da86d4369dfc25883384d4c0639c0528e720ce011493c8c5248603,0x62b8e8ca233fd84c3188099098407855e8c424a807829100a10b0ab642c2ad88c56fe55b,0x81d80620767a0c30a1850c22434f0437870e83c84c85233c18bf8a4420a13b148a4b426492d118cc5662a291]
def payloads_2 : List (Nat) := [0x101d00c60913f88c4158437821c2b094704c251c13086f0a381ec09d94706e439c96fa4c12605af96f8dca5be51c,0x300982401da1eefda388bad8e221bc0528e7e10e39f03484ec73eefe1cf916414a45998a4c503a239f,0x315c7463a25d123c69cb3db078d17e7b63db078d17e0990a442643c68bf84ee2fe02d148c32105093638a1c512661bc8bf45f8684291,0xc571d2602b7d492e40291808c00f0df4613b8c004507862917d18a4427717f04c885813222e38a1c512661bc016be8dd2c291,0x18ac80e9e82ecc7663b3230f0ef10543384b718741704ec37820a1cfc33873f0ce1cf8e8814b3c749ca4e4c243a25c10e8a78e39f,0x347e9bd001010a0859cd00f221600180103cdcf6f7438b86fc1e61bf0df86fd70b10b0cc80049121bf,0x342c06fd1da7340f301e442c37e0f301e442d0620f301e03cce2e1bf38b80f037e0f384606fc37e83101e3b9e118489885a0c4912489,0x5d2aee88583c465de00c7a581984e62737c715600b60d87ba43f026b368,0x605124e8f19465d820d82ac00301b01db7c72449d8211509ac3f01b000c02414641b000c,0x40f204388bc315f1ae82787bf2097e14725f92fc97e71d348045d7102f73901a40e3a68d38d24fc08a4bf49e0b4c0121a1,0x40800437b3024df00040000bc50e3a4bf3481a4022e14725f92fc97e2f73900bdc28e69038e9a34e3493f02292fd278b8b1608b4c0121a1,0x80f408613600985440db45b12186fd28a045067a5088be01a,0xcc580f93897c68430002ed7169851ce470cb39301152902d602e9c8c342345,0x5f9e01301bb9ec02c0fa12186fd28a045067a5088be020,0x5d1c10c009843033810c03e3c882d216900084845a62d60a3a52ce470cb3930115290b915c71c8c342345,0x34537eebb5ddae1517c6ca948be01a0573a4415c3ff22f811468a94e0678ffcd263ff]
def payloads_3 : List (Nat) := [0x63ea1a206204a816412a07e84a82a223211947d48be2e8748848ce522e80229854c2a6150679ca45d02e8,0x348305d834c1760bb91102ec1ac55b02e098631013213080f0abd18849500f052201d2ad956c46255b,0x20a99c0061e1d80a906b08c40be4869e086f0e1d0790990a4678317f1488414276291118cc5662a291,0x409e13901a034e1d803406b0dc80c51882b086f043856128e0984a382610de14703d813b28e0dca5bf2df1b94b7c6e4b94,0xca41de71a70e88195fb471175b1c443780a51cfc21c73e06909d8e7ddfc39f0e8cc5262839f,0x348305d834e1d80bb05da0d00d03c69cb3db078d17e7b63db078d17e0990a442643c68bf84ee2fe02d1488f197349540de20d12a21bc41a2e5c276291,0x1a4182ec1a6fea09d80c81760bb04c81ac97201d8c0460078613b7d1c6002283c3148be8c52213b8bfc4852a813b4a8c86452202d,0x409ef59775813c278fe41d101ba30f0ef10543384b718741704ec37820a1cfc33873f0ce1cf8e8a78f3c71d14f1c414b9d,0x3453068004c1a00fa9528778242e7b0aa05508be94b0100ffcd260ae74882b87fe3ff22f811468a94e,0x63ea1a206203042540c102603041fae7b09f84fc5d02e822f8ba1d22123394ae805d00453949854c2a615,0x17bbb9ee83a1470ea16c8012045169a0dc18c3fc022be908c40b7,0x405c04306983a017c035096846097201d,0x201f9f880c67e20190023dd4ac803f14f02080ea5b5041063cb6a69604100fe10b3da2b2159007e72c871000446ae8fa503a364c4082a463ecc26083a00500fc3c326202704c0384130027521a90c0fd,0x1795baa5e3e03a7478034ac8e9800681d4b6a00d84996d4d2c69683880fe10a00d887bb18ac804e3961cb28bf35c02c00c002c07502c3ecc1e883a02c00fc03803f02c0139d8c058,0x174ac758008f1174482ea01804202dba6c0cc95d0332569f9804073d80ce0b4f740204fe92ae06680dd0c97462947c3019a5340e70003bf0120e7b,0x403f3f1018cfc5d98f758c5020831f2c60413a6210a0829ed50c5dee082018000446ae8fa503a364c408276ec9880ea56700500fc3c203f887813a90d486]
def payloads_4 : List (Nat) := [0x5e5701d06200361e003377cbbd406600d05d443012000d11c3a6c01b1eb04b1a65e1000d01085645290e3,0x1804c122386ecc01808ec0600738c501ce1272c60ed00fc0e707184281cc09d2860f7bb186ea04e201100a8be0737478059dbb45f03a959cace03f00e00fc09cec6,0xd1fa8ed39a0428011fb40a50dfc0580d201375b077602c0690df829437eeb60dfc42c37eeb601e43961ca0a500081a400e06900387740021dd9a0804c37e022034800407807101e01d037e00103486640d2001,0x347ea3b4e6810a004a4f0b5a144fb70803ede5fe0420a23aae93d3b61a40d22141341a3a021c00e08700085a000216802146a8288007079821c332f50,0x1a3f51da7340850023b1c31e46580b021c02618f23287742001dd0a205a0288f3307d05125feec70f03b1e7b6f330c78004078022043801c3ba00105a85a28b6465011051000214400380f0288001043866410e001,0x2e950f2510dde8e8390a930805a23e016a5a498a015262816898af67262c591d00ed32613a01086843028a101dc0ee000aa0f52cc16b016a58dd2c96011f52b498a00626103549844c2,0xbd3e49c43202410c9fb600c060016e269022765818e1e66180038cfe5412a00bd00888652a00038121cf805a,0x6484ef4774006c0b401b09a806ce0a05b382806c2f4001412859974c1660009c1615eede011c2bc1e010802b98600ae048219016867e0260240cfc05e00c,0x3344814c075dd0e850228a8504469c7cd83cc482195120b9ed0443450009a723192590cc123033010034e03cc05208d,0x80641c4f1f77a3ba1d0a0450ed8ba1d0a001a1bbe6d04a00117410140025bb2dd96ee4b216c21a923086a40507980b1752f23,0x1803d11629f06e77409fcb7614d8c609fc54645c09a8e944ff18c8c601145461958c650dc08b18c247917004627f22e123c8b848f22e123c8b80f30a68a8c0301d5846123cad445c,0x400815700cc0a5e22ee874283c0b76ed4791ba142fa5bb04816f9d0a0902dd816c9184c82644859e46f23791d0800360077cd923000248ca3a10e000248c00383ce3d5259,0x315c73c0a92886e97012bea433804c01981301740ee02600cc26c2441233cf203406614a01300cc29421780cc0cc03779e03c271c1e777582341ca13601b845c3d40370f381083ce037,0x17a7ba16384432397bac48d0f588b1c0888d0e7c21f10fa2ecf3074a3a1400c96c0033b7886502a21d828a1fce7c,0xbd3dd0b1c22191cbdd624689b83ac5f2446823411a000c43e7a63d1a4bef9b7a651d486400192f0289d5c001,0xc6e803633f1d421181e000688704d41d606609d9cbc00d3a002d85881e0ea2000bd3011033fa1c0589f98f468ca058804413b83f04d40cc001]
def payloads_5 : List (Nat) := [0x5d3d01d1d445d409013b1d401210923a8219012086413b9d00ea02c40660b10a9c2c4f8e0b14b221c62820332eb02c40a009a822041400709a82802c40a00b104ec04413b01110c814013b00381225900a0,0xbcadd52f1f029124845649202d21301e0f532490ff22e2e7a0a13a9c554eb17c93b2c00cbb2003019de8cbaf00381680ce006033d1d40b406792f0289d5c067,0x17a7ba15f5ae85024213dfe0e8500607f83b6ff0427cbc40c609703184540360977cd87f82061fe024045509e0970ff025ca3ee7c02401e8018097,0x5e56ea978f80e9d0aede24a92562c25227c6028a1e805b7b007b67df1290588f6c7b712902baed42341a524a80d02340347cd846806811a02d013c0b403492f828a252034,0x5e9e732031beb4e642737f6bb88e640ff23403fc55b3e1978818c15e06301b9cc806e17a05783fc15f3a301b85e815e0ff01b85e9d5c0af,0x2e9e8a7c6584fe10879ea1484fe0a25dc458415627f9f600190a40a202bbcf66e000679e89fca3e69f0511a7dfda69f0511a7c00c85202b8168046e7a048bb79dbc69f,0xbd3dd0aefb7513a15d5609075890fa6e0eb121f10f88d102200310fa84125f7cdd1280851aa92f0168019074,0xc6e80371750060bae0182eb0e283900b701580d019848c00107800041102eb8db465038a022175c1f85d7001,0xc909d2ee898380d141e0bc15df0abc3309725dd8abc68a05b1a291ad2de1f202402581ce00178739ec68a02242abdd1f36f741a2bf3068b001,0x40092ea74bba260e008d123186e0360334b93b05e46f5402d824c3e496f0f907ca2280e7760846de1c08d038024c044855011022012008882d00883500930d441680c2022,0x806400801973c062a07e01b933016c3e037800085f5d64022,0x5f84e97087c4c00361bf07800cd2f10c612300000860904ba82400b603375139f1e1000183e822012143808d824023748b08d824c236001003824c48e001,0x33cb00cc0a5de873500006ac49297812490141e006607802412ea09002d892671ee7c07800060fb139000846c12011b8ca0924236001003901480a001,0x821410b09e77a1cd455e24a078000011a246033092a6e24cb75139f1e1111304850e01e0fcc8ca132e0fd3fa,0x31ba80dc1760180429b8ba6e34501a033091a2260908db522e8093fa,0x5f84e780c544c20370c6021845c12014200005080b6e9b9c7bc001e02820240a0a2260908db522e8093fa]
def payloads_6 : List (Nat) := [0x5f84e899f480ea6f6f5474c125601808d08ba16007e05b0f6902017497b1759cece7613539c0120e7008d02780fe4ea09301a0695fc935f204013c127275003845c2de034,0x5ee010f89825f820413501225f8a330a0757babc560bca73ea16d78e0489db3b49d56ef28f6009020c0125e2010828b3070a2c73c49b2a4,0x80125d4ef48730235e46ec1791bd51d82f23031824c0b60930f907ca1cd0e6873046de8c08d0113c8c1260707aa416811009382d018c0c2f46,0x400810f84f00add12e895e980cc174f91806045dea8f917fc87141e0bd006c071579b113000bbadcf603301b90bc06e00101b824c3d4001,0x17b8043e2600f34c3c355d422d6755c2802d0bd67e0010881605b205baad0b65190244ed86909847db9cf88160244c0bee8816001126c021ea02d63513d4004873e,0xc90a4e81969d680b029b2d813f80909781351d289fc0520f396c04d429a27f750d2a00b6045220812278a02613f92f278b3c59e28114048f577dd50dc3b0ea11ff9a89f753c5,0x20049753bd00c6744760ba84d4a06330dc2300486a542f018c1e674442f0f780b63de0be986dd830e64c6cbbce823de1ef018c3e698a9c80f780e02b67509a94d440630f9818c566741,0x5f840df78fceb437e117000045e01811742f4e5c0b72ae5ee0bacd446a209aaf6409048f00005f41265c109a80cc122093,0x18dd218436748a05d403234205b9fe3bfc1e0f8e29287162260938db3b70126e7b019d012873001,0xc6e81e01bf77e024e018117048047800011e08f016c06738f73e03c050424c217c44c1211b6003baca8093fa,0x63740f00dfbbf012700c8d0816c0660f00784ed41e09900240bac1100938db3b70126eb282d3dd1db9001,0x31ba00d86cc0660130003b5c17401380646841f41429fe3a146de36f1b7804c38b113049c6d9db80b5a2dd012873001,0x2f4f4320085d681f68742190402f3d74d21902caf3d0fb0168648003899012de7ce790fb3cf41333ec7c5d1b8096f3e73c8ae5dbcede,0x30bd7d49d1c0431c13a38805ea71343a38595fb60d8905c4d0e8efdb7edbe2c044021025bcf8006f5a0bd02662e20c09500120180001,0x5d3c10f74fbea665142673bc9f6822ff37c1800239f1cf06e11108880121f081b010f02d0a28365e761680a28ac8468e7d,0xd1f28fe031015c0281bf00a73c3b8629452807b42e6172e947709710151279a4094a1d6209173d03782b519d21dc969db33c215e00186f637b02b833cb883c926739e8122ed9]
def payloads_7 : List (Nat) := [0x347ca3fc02812900a80539e1d5b1bf79d3e5c6fcea706c801805415a768c7de7ab1230033d540ae05d0f1bcec93c49e74b00b5cf4e86,0xd1f28ff00a018c02a014e7892ac3da0f634b7ac00302b514e964b9f20cc006760815c03636673d264c12c1ad0030289cf4e7c,0x2f700c544c237cf44741cc9a2ee0068fd007807b2a674004bdd0120a088bace4ce16e016851532c02d93885141452e6,0x174a829a886ef489d82041ca08107282040ba17202e80b409202d4d13d609a2e7a0174a2a3384d1743219d0ce0ab7ff267c2d649e24f3cec00c99c017001933202d26883549a24d1,0x2f4f153269653aede8ad4d6c0652198850f0cadaede2b68168adb15a2b680422429a502d2f8805a17a74b15b405a56d0008168044bdf003c2bcada00104b001cada001016800405a0070083b7805a001,0x67970b077a05b03561710c005c453400f15305c48d646b8bc90148d66210081878c3cfd315318785340010c000048d62fa17d3f31db8405815c0ac021001,0x62b909e74bc1c097203515321aa5612af9580bea3e02fa15abd523e13982178bac5d642f04c8a981320329c61d2801e2b5007c7c044d1f001b98901262b521780dc01e03706b10bc3d400f,0x2094014025003e09404a025006210f0878250128e7889d8df81ca0ab01701742e405d017027009209c0170df9eb002a15fc67023a02e743448dd40e967569d35df0e7a0175201cf5027,0x2fd883715c0042e8776b4704ae02017a9bd4e2685707ed8019fb6fdb88315c02ca0c07b4801dd7f0ff905be7000e2c2,0x60506188773e3a65329c7ac3a9d0da05506c2f95f4462714e82add94e7a,0x68f747706f80940620258384958ae60de0233b6633a4a176cba9c19e0061628245cf45ca003037a896ff774a3d8e92a5730168378006ed9,0x17a7c958ae69a87ac0269d4e0de02abb6633a4a176c9728b945caa25bfddd28f63a4a95ce05429704d0378006ed9,0x1803d11629f06e77443a9dc662a3a843a85467505f72fac0302500678a8c000ecf5f41d4019e6a87709aa00c06a84d726b90e06a84d581edcfe1d500c03a8ea001812846310e06a8,0x17b8511021ee89a0f00a83f34179eac87019a9b175883345b2006,0xd1ee8ef26e015809406202581fd07c0180468a73b2c52ee7c7ac0268942eb104d39e846e006,0x68f747793749b80ec02581fd069d2c0dc00f011a54d11a74004440a30fa00352b42220a2088ba5863001e]
def payloads_8 : List (Nat) := [0x174f453e32d25626714a002037b0230dec08c0570d7033c0205c4008512879206426700421d2ed921dcb681bc01006f0119d4e0cf73d0244942eb105100409373c2,0x5f840df78fc1c279305d80605d0020306008011822e046008011835c01008b80400020330321d5825a010a18004008c0003a98c1860c62a019824655c010,0x604ce8904a3d56324eca4da13520dafbe76f3b2a26a04805580a842ced1a20c091e7402d9eb8121df00cd,0x30267448250eb20db8c93b28eb24d4836a6dc090ede7651d64156eca0150859da3441768bce8eb205d74b3f3405502a,0xbf627d207680fca0de8a048854bdc650e4da3589369f7c4da05581680904da00f0859d00ed373ccbc9e88ef801682b005afcd,0x5e56e979f480c4eb8ec197f1d707031837cd3b28eb8eca04d02ac0189ba8a74bc5e1075c0d6816809100b02d47fc1571ff,0x17ec4fa40ec75f759ca0de8a75f854bdc40a24da3af936a9544da05581689b401e10b437c36200375d3b4de8875f0168079df0fcd,0x5ee00947d4bd55fc2f3a7f88864132f5376544d4054eca01526ea048ed10d8c0901b6faa2aa80260da0487a9828805411d9a1cd0ddec141,0xbdc0128fa97aabf85e7531704cbd4dd951350153b2805455501500e1d0c04874351f4290e86055caa00020ab011155400e1e0000c3f21ff07c802cc66806148,0x17a7c9384e6ede906c83401841104d104641b1637c93b2dd9641103183d80c603902d015e30600c11bc3f80b4fe7016b9f0822141,0x17a7c9384e6ede906c83401841104d104641a00c01d803007ce7c02d3e4a41a063879c3fe15ef0182542be1ff04a2088005e0205a,0x1795bfe9d12eb37ef89f0eca01e3b28169d666b115c3b781320483b280790512f20d8bb4c0a328303c1d94ec403c854bae800601e097807800601e0018121ea6006,0x5d2b0b07734271dd11190153bc09aefbc78201760da33f1158205d40f9710c80f22320cd08401540541849a1ba1a232ef00afa1cd0e706d1a74c5c05b448,0x33447734271d18ef606d935e3b09bd0244615e7409902408ae7ecfa206684225154419ee4465f709bd439c1b662efa2,0x5d2aee878fbc45dd1060a378e065a801b11587a4018ebd033006c4e633f3b4418013410802a80303090fe73e41804563811c0816a02eebd75e89cc35b448,0xba55e3ef11746018e5fceae78408ac09022b3b446167ec09a9fb458dcf80037c93b2e0c022b1c088ac3d2f4b75e89cc4e6fa2]
def payloads_9 : List (Nat) := [0x2e958583a260deee800a90522d4021106be4002afd600f3ab017a01513e08ac15801520a0cfc21003c02a807830801e001ba0002a414961c2a450aeac13e00b4d62111,0x3344744c1bdd180519823ae9e89185943905021604820a042045641404c8120829164740000e1beed300a90502170a979741a4d62414,0x5d26e7875bbc7c05076b1c082343d2f4b3b589ce2e6bfa5fbbdaced662d3168268c5a4c8316bb2c006ecb5fa3ab8c5a76b5f8825864f4947c93c2012c62d,0x6378fe67f03a0dd00f2e762ba0de7a0ac06643e9da41110030330222ed208884462c8ed3001bae9da6111,0x2e78910bec23860303b7410409c25302743be182edd8498289dfd2b27d9cce814b1e40b781382de11a8f200d1f8a11a,0x18d23a15e38e7a7b1bbedd44e857db803dd560907538269d622378b1d102045066,0x309e7fb44ca16e25802b0619daa0e510b433e19ee9a12c0dbc09a0d810b009c42ced502a89600820473b8bb54b580d8,0xc279fec258013814de6c25802c861842d0cf867ba744b036f028036042c02710b096008804a3b8bb54b580d8,0x617afa992b1338a500f685cc2e5d28ee12e202a000c6b400349e69025287ac0289d4e0de02abb6633a43b92d3b6678449b,0x5ee00947d4bd55fc2f3a016cf5df9a0db7d526d001306d0243d4c14402a08ecd0e686eca89a812015602a016833405b4739ee3b44283024,0x30bd78fc0fe49c1ad8be818e5fa05a02bc60c01829787f43f80b507b96bcb5c0183e404d0f9053a0481f2458e5e2ecb0a0bab87c800c,0x34167b443d49ba51f26e8288ee810509904140be10526ebc7414425626e9ddc20a7773ba072026426726e899c144267082899c20b206003066c0aafa7987aff4336fa7001866df4e267,0xcffc0632217ee3b41e7a6ba0f61adc3d80620f63b403d80a20f652c69621ec0f61de89480c625203181444a40f612903d805a25204685400348c9ccc4540c00998813a6624a4,0x81d805007600f81d8062e7803b43080ed0c2237129d0ec132024017e5b73ec96d8288efaef823700b4efa3c396da7000b449e79e80b621403916400e4af3185601bb78af20a22bcba58af249e,0x315c749bfd84c205c099017c37826103115784c202d2af04c82762614e184ec37802d03580b45fa2169d9c8167673b3,0xd059ed10f5820c1e40602cb0da41e44aa10512ac1e40789c60e41e006540301950ff0654105195041407832a00307980aafa898830183ccfa80018799f5032a]
def payloads_10 : List (Nat) := [0x34167b443d5d3a05a76f40f207907902d3c74061079010841433602723881688e205a23884148e210501391c400c21002ac6be35ef7a2be0841ef4471,0x324806dc3b81b6faa10f802443e16b085bf9c072f3a10fc481f4205a7fdc7e023ae7a945505e7ab123,0x31bc759bdc40a316a43c9d8a5860990b5c7e5e8827c43c84bd0f20390288b7c0d22df02d0b7e1142df0034ec62c8e809533a0025eed3,0x2fd8018ba2458e6300993cf458ef3d099001814400635e82ac58e057051015c1440a886401200d03421638d09d760ac1a13aedcf434243e04c84ce2c7133828a40d15a1339ad0138267a4c24da30a9c99f6000de7ac091a10168684267,0x3026018ba2454c63094eca747860f635e82ac0b40578c1816852e0a2938cd6c0d721902d3a5823ae961e1899ddbc26790345684ce02d04b015412c22e8c2a7262b400376f3be1d2c267,0x1795bc7dd121268774a4e526eca10f883443e16b01c84bdd7701e1a14ca468421f75d8d0807321c08ebfee9313f60600a741560d589a8d08156e7a,0x174f00ae2e515c744bab488e03c1263e5c88e0f64e782ac0ba9cc84880f1dce87f77c01744b21b402eba580ba11d782087e51928c10fca306540cd10c8154432ead10cb03043202d001bfc643232a,0x3248a0f0df9ff725c945505e7ab123,0x2e9e015ba25d1225b80f096c07841a013938216e25b03787802ac4177f6012230eef8085ba5a67225b95f858859c16204088581023ae9bc1e0cc66ea03c19e0e250162,0x64660527b40251ed0f68271809c9c603c4ea809cf12e9d27180c0f0c1564413f9c14501e082938c9c6105773841643925c94546713a457c7432749d0ce7a,0x19243ab666ef04756a761dce51f79d3e5e93822e7f83e5dfe022e06688b8054115743000688202a01e00a8071024,0x19ffbb30128ecc7663ab69346c09661488a44f0475698d9fce0a277f00f00dc1ec7cbbb9c3d90f474a4ac819a11a09000d02405cd9e304813b652b778276e78c11a,0xc921eab05e07b036c15615f9be85ae1e402d9eb80f005b0a57710475d2d28a9ee51f423aed1,0x6348063a2446b5eb0eea74a3c2224005a7f380b40b4f5375388dc52f06679488dc00c09a758c58dcf94407c93ab846f066,0x637901f941bd140910a97b882b1e88e9600f04bdd00e7900f3a5a50e3b13588ec5f7c3b17b4812076202d0240ec403c07086f800dd012f2,0x18d23e31ed20064f384200b4ede7b180180ae9e48b0a785f1816b8853b7a4213c09e0277a42009a90807a40aa1e9742c05c0061e980bc05e02f210]
def payloads_11 : List (Nat) := [0x18d2507c696ea704d3ac62c714e7658a5dcf9066,0x2fc273c3fd803633f1d421189c034b07b03c1cf44e00781380042f30037c5d400d10e09a83940cc12c09dba5827634b0034e8013416207803c00cc04d02aba880f0ea2,0x5e56ff61d445d49c14ac1d401be9580f002404ec7500484248ea035a13508586b4276e968ff84ee7403a80b105881341627c705880cc0508718a080f12c8033303e590162,0x18434f5a3cb0f524908ac00c78973d1248060ede24901690980f07a992487f805a7f384162e2ffb168bac62c714e7c93049cf8e7a,0x31a4742818e5fd2d4742beb673a03c2e808b80905d07f83a143fc09a7f8174001811573e0005cf8003006474007d2f1,0xc5640753d601d470df182ca24a81d5ec6ede24a92562c25227c63f9c3d917187a3d805a93ef05880d01623db894813a2523db058b05625211a,0x18d24bbc1ec06301c986070222b0f4c48835a33f83dc7fdfb600c060026a2694727c90169d96ecb,0x5d2ae8c0f20791e3f06e8bd89540782558ab8054a56015295c2429360a27728b5ddf00150da3a0c25e01523bc86031e5d3741bb9cba70542e9ba584f805513e3a0e0d2003834c1a64325d3,0xc6f2834e960564c9a8331649534469d0120a,0x1795ba2607e4e608584b22d515727301bc13215695609304984e601e27c09ccef816d04b076e4e64f6bfb076f2841db80b421602d05e885817a3b4762a7a8c673b905ea7aa7720bd,0x610d3d602901d80a50f527488ac25916a02d00849d203029705589d203c4fb4ab020a05a274bc7414425695693a4222ee7088c31ddce1118b23b4d3e657c769a7cdd74111,0x30869eb01480ec05287a81a4216eb6297055a4f652e034bc740902dd0963fb00d2786085bfb25085b87f60415fd80481da3fb0768f5f0240ed0b703b40828120768048,0x2e957463a2400906f7f301e0078fe0741bdc4158f44741c48650e639741bb9cc721fe02418e693822e00f0455d00001740000e1beed3,0x315901d4f5807407687bc5ee9340658883e422f603c1c2526c3d8ee50f602883d818f933c99ddce40e08d016881cee72070228068fc175627e4a5703d04527e607a40e,0x637901f8b50144ec52c304c85adfbf069097bfb40a23b10348ec61143b100305e8762fa11d8c5921be00775d04be366e80,0x5e56e9704a3a7dcf008720a04b01ec09c010821e6fa16b0963f9c10efe795606b410e1ad08586b655a087088816822209c088830c0aa0c32e80cfc0903b106ad2ac76205a16f86b63fe111]
def payloads_12 : List (Nat) := [0x2e957465119e23020761c7da3ec9fc136c81e84a41d978418e0c706344280f09d826d31e4f8cc7800619f98f004e4ec0648154192f980018325f30f98,0xba55d194467fb4081e6d4250c33af204070808593b00b8e9d9f19c2c2c41352a93a749d80c901383240a6f9803c0325f30f98,0x308600fbda1cf11e587a80c05c10417479075e6ce8f0ab4af420a22b28f809c8f403023d46148f400611591e804e47a10201544091ae001c6ba35c47a,0xc8cc0a407602943d40d20270348194a5c069082842c20a05f99c81a650816274e85880f0027777411a08c162,0xc8844b9048018bb31d99320869434a64004e7d981d664010e7d9948a1a418f3bd04685c73ef74a4fbc59403418480d061203496e0c265b830960c0c265b811a,0x1910bb31f613f87cfbaf20410ef0273ecddba10e117843a0e418f0f61ade59820a08d3ece19c06f94884d4414efe105043814a10e02b043806940e08727fe23e20a,0x2e78910bec23860303b73a3e1c404e129813a1de10e7d9bb761260a29664ac9f6611a99d02963c8055027015409c0349ed280a42e11a,0x33ff9fc3af014a06544441c80781ec0310296523291024082807806e10504380b340e08727fe23e20a,0xc0260911c374782940ca05a74780f01440a599d00f23c80559ed280a42e11a,0x192415fc1b73372bf8cb60db49d7f6bce8afe05d10cbe842f4f07783bc0ddc457f9f084741ff25c01500de82e02aa3e852200aef6,0x19243d5666e15f196c1b693afed79d4c5df4217a07fc295dc40cd07f80a806f3dca3e852200aef6,0xc690b04ec197f160870217a0f4beb4b042730bd00f02f47687f6bb88b04ee204d4f840180378a73e4800eeae,0x31bc2c2bace608585854ba0003cf2e7a216144f8f0a7853c0c25e17a01cca1c5be58516fcd845bf3a316fcec62c92a68d9bae800eeba,0x637901f98201a6152fdf834bfb650e2df0348b7e6c22df9d18b7e76201e01bc37c00ef9d75d001df3ae80,0x179580c5d121268773a76652ebb90dd2627ec0c014e82add94e7a,0x2e9e04a3c7c0ece890d390523ba10b013c3300ba09909600f219803c50404b09b41a70f00c0021603973d0c000b40390564ab434e111180044419b0c706181564fa048502d2a846805a502d2a8468111]
def payloads_13 : List (Nat) := [0x174f00adf5225b80f096c0dc41aa38896c3c041702401a267225b95fcd641023ae9bc1e0e250162,0x2f4f92709cddbd2d796b80307c805b1f24b5c7c90f387fc2bc7c800178081680450af14e801c7c800100601dc01807a73e0169f252d7,0x174700c016cf0f0ae87f1d2004e05ccd7ddee56483881d4b6a5b584996d4d2c69677d4215f8a5642b200fce5803f60dc9c941ce8f03aa82df663ba41d043807f19774687083dee8d,0x2fcf73d824c17804001e8101e4ce7b7bb4892816f120332575d44c1e4ad255c0cd01b04803c1f0c1590acd0c94222947c3019a5340e7,0x173dbbe418e0c7063831ddf30dd7753c1212303292548720493fd9d83ab5eaa006055bb281ece9675039e9d0ca14,0x2e7b77cbbe418e02e9263ba9ec6f8c929c8723992c986a4b11d0af308bb3b0400ceca03339e9cf8a17,0x2e7b787bbe418e0c79263e42120f2e741bbe211d419a0c3a028d2318741bacdd340514203acc222e9605e81465cca1a,0xb9ede1f1f2099c9303601500d8054245f22f510052943a2fd0949e30360f2a11d024047400011d40ee0761b079501d4072075001cf7e07722f2c406c05101b09efc0eddba1b0,0x305373dc14e0a737e8298198184e7b999bbd60bb10c9f346880cd3ab033308404215914a01980c6282,0x20150414df9df207303501cc146073039cd7e582ee582250861f0fc1a173f05fe53c3741c44031e0a51c2060c0fca2379a02283de26a,0x5d1c03005fbc3c2ba06a000858009c0c59afc83dd1f18a087424e58c1da01fcf91d1afc5a18ba61848ef776eba600ea5672b3c1c621ee8d,0x17bb82743751f20dbbbe61ba1a78893c7a5ef300061be0c000e7da0883322893be0d384087c212c4458f840242c416239f6024234,0x80f0104f3779bbcc5fc8eb63c781d431e78f8223b0985a6c37541b0c07e06c361baa0d8608a4470228d8c6c6363054011488e3631b180d8c2a741b09c3ba01527a8054660f4e85a9b0c11488e,0x414a0b603a82fc014fd0751bcc5fc9071a12063e58d40101fc215d8cfc5a18bbdd41d0e22c5bbde940e8d,0x5cf6f3779b8448224e7b7588df9f550f285d8df9ff6e869fecec1f2e1e302b9d342d6f043a6bab5cf4ef6,0x2ee479b813001407f0890449cf634b07b3d61e1005a9298d2dff7440964c352588f6f74a006c6cc057513006dcf4eae]
def payloads_14 : List (Nat) := [0xbb91d46f3703f8448224e7b028cc11d74f4477c171c2234198fcba028d2318741a2442d601541e80542dc40e448ba0c222eba,0x2f77751bcde53d12d01988f45c42e20e5c7f470e0b404393d49eb1ec88139f5cef45d3c910805c4a2c08128a470e38727a8091452e7d,0x2f77751d075cf606909184b23fa1a105a0055cfc4230a502b9d02f060438115e3329500a8cc03eb4681a884a402a7958658055cfc7983cc1e5402b325,0x2f2c85444b45100301444b885102f10918bc5d220690ea0c6e6eb00d225495e28000309180c05dd2e209180c0f3679b51780c1d22eb5,0x173dbb91d4723973dc6c42b2e9b000502e7cd4099d58abe6f737c,0x2f7794f0029fa112d0a6d021d2208d1d283cc1688940078090546f827863b5227ee7989fba4403614d00dba4432a01b079806df04e85,0xcd25d4600a79bbcc5cf70521f0b9f6596ef2980030c9313d093ebfcc1991449df040834e8970d393d410f1ec44b869dcfb096,0x5e1ef1475281240e004600f0345db8e8390a9309df0969262805498a05a262bd9c98b0df261130898401e4218145080ee0770005507a9660b580b52c6e964b000e695a4c50033a009840d5,0x10aec4f9e9004f0234e464eb17b1c24f884a50449d243e1fdd2437e0bfca78618f052c44002a4f561807740fca3576128c83defee01fbab04a4150,0x40801ba03e00280f9294024ce382ea17576e1e78204f6451c0b10f3c1440093cec186a387c1830d13a03c3cf227419889d44d2268024c3c096222d87279e27ab0d801ec33007bcedf0a0121803e141c289a,0xc72816a024009a8ec098e900fc0059cf6ed4748c8dc11a3a58ed0a8dd22f0c786485a27ee91079d02032a03f0ca83cc1683e7007ba441e6f3504680e43f0003,0x40c74650050168026048026001802000c074c2bdd0b1c22191cbdd624687ac3e488d0468234001887d1767983a51d0a0064b60019dbc43281510ec145440,0x83c0178063021823401409300981081cc033008019802d43980dc175d440429f3468a03406612305640001590783bbc2b202105d0235482033021024d47c00f1d5845c0cc699,0xcc58164fdd0a8c095dae0cf0a6833cd382430a69e9008a7a47c11c9815cf0c770bc5c16ef575223a44f4214d22f8f9df04f17,0xbe2a22efdd0a8c095dae0831d291044870622208e287ce0ae786469a34c0b77c14b607ce0455220115e18f17220824829a4410478f9df04f17,0x198b3b5c12302576b8b4c28e38a091cb3659a3451c50e28714045057021815cf7b91d07d64742d302a02b987e0ae004c68dd7cf7b169a91c3430cb220823c68af7b]
def payloads_15 : List (Nat) := [0x331603e4e2604afc83d3890c74a3a595c82b8f4ef0c9e4078e5ba4fe0facb7408aa4a022b1158844621f38f9e346e919e4051c29a4fb1c50f9c3420ae04302b9d233c8,0x2040787810c00e037049be01e28fa47d23a45edb2017833c1a01a09317b851dfaf0187fa8751fea30317bba4428e1170400bdc2460ae3469a3415c11717bbfd428e1a129881bca622d3,0x5f1403d7de804df7a02406e4bd1f7a01536601a668cf020d08150342015057005652a045043ba0c6a23300fa908cf307980571c688c40ae1668d442591fd004c40a19614a02a4409e33468,0xbe2807a0137de80901b92f49a4229828e423091bc191462cd01213ec59a045a1485b86611240fac4902dc8a0166908c846f0638d02b88c4f0602a0b3459b0d91a885c4d98f020570686513429,0x31ed03c80f5f7a04c02286f65e8fbd971051c0614872eb01a43a831b0180c6e01a44a74882de2801233904e64f3679b12480244922f1795092428e249178cdd64af1cb,0x81e40f2079062445e63601307ecc383a8f6d0a3890c5d1399174051c5d0354968bad65a32d11740ba18913461743db4c422d33108ba21b81237b68b4c5a64410490ba06a90dc,0x1a53804c26d31b7e40752402642121d2a4c842f795c8bddfaefd780c3fd5fea1d4181bf5c3a88a9a54851c0fa2f709182b8d1a0ae08b8bddfeb30e0d0848d49b2cd057020c5eeff5,0x31ed03c80f40980450decbd2690fa418d875024631b18d9128486e912251129f040b775ac500b1658b022a2b1eda720748bdb589631b748bad5f105d629a048c28e5d61698c6dd22eb5,0x17474fee5d2e7b0678535eaef570679a7048614d3d20114f48f820caa940e4c0ae7860091dc2f1705b9e8429af5722f8f9df04f17,0x5d1d00f97480041f4e910448e965b0441121c189eae04552811047143e70573e08048f820e73c5e34c1ce78b82ddd22441056853646e4410550f9df04f17,0x17474654338ea400084845a6054169851c714123349802415cc4e966bc180a92cd1a2baf871438a1c5011415c08c05748ea4741f591d0b4d48e6930ee9a4e1961a122082a868af7b,0xba39d3323b7493a44f4e2431d28e949f64fb16b118a572f0601202b8f4ee917864f2230463f27f4b743eb2dd022a92828e14d0cab14432a4fb1c50f9c3420ae04602b9d233c8,0x5d1ce7b93fc391cf601536601a668cf020d08150342423772d17234601594a811652ae831a88cc03ea35109647f4013102865894802a14a02a4409e33468,0x5d1d27f8723a4914c147211848c0a8423211c68de0c8a316680909f62cd022815059a2cda1485b86611240fac3646a31240b722802e26cc78102b83420151290056513429,0x2e7b79652bdd48e7b971051c0614872eb3a45dee1c8034875063603018dc034894e9105bc5004920091248bc5e542490a389245e23750184dd64af1cb,0x1950c03dd492ab3d50024246c54091851c24730e0ea3db42e26210a3890c5d139917405c45d01471740d525a2eb5968c3725a22e8091bdb4f547aa3d50b4c5a64410568ba06a90dc]
def payloads_16 : List (Nat) := [0x2f2184fba4a61c0457b687524031a3321090e95264217b824c5ef2b917bbf5dfaf0187fabfd43a8ff5181bf5c3a88a99870684246a4d03794c40df2cd05702245eeff5,0x179652bdd48e927c13e906361d40918c6c63605418d9128486e91225112808af0c05bbce228058b2c58115158f882eb14d02461472eb00c06ea0301698c6dd22eb5,0x2040021c40006e0937c03c3e07d06b83584fa6192af01384f9f8c2d009f41ac22e080103ce5c40e117367bb6c0665880048684066f5c1038b402285d9183000027c8af,0x103c810df91117862be35d04f0f81f4bcdf1f03e835881c04e20709f3f19db6fc681f04fa0d607d7c7845c40e117367cbcc06613e2c40b040122c10d0be3c5a011410397642fa30636780025e68af,0x2040021bc51ecc0887c001000022d081f40f858306b979be3e61903e835cabc40e027103bf19db6fc67e300cc27c58816080245821a1884be3c5a011410397642fa30636780025e68af,0x636b1177ee82441bc14f7413b8629452807b42e6172e947709710151279a4094a1ff70e921dcb6a4b400606f126c00c37b1bd815c19e5c41e49339d62ed9,0xc6d5fba07c9c480a82a4edc756c6fde74f971bf3fedded3fd9d80019eaa05702e878de7649e24f3be1cf4e86,0x31b57ee82c9dae00c0aabb724ab0f683d8d2deb11cc14bc352588006760815c03636673d264c12c1ad0030289cf4e7c,0xbe2a69003d009bef40900dc00f0561db91be7a23a0e64d17700347ea83146918c0445d672670b73a5932c02d01cba581452e6,0x33160593f742a302587518a874b0ea3d0d02008a58e786117c7983e7007ba45e18e91770c3a839d1a6001be080481957488ffc7ce04516e0115e18f17,0x1a53bf200261367ee8245f1ae829e4bdb82b230604f9d4c22e24c0ac808417418608b86182e875608a003c60cf9174dd0c03546990004e5ceace9b,0x1a53bf21daeed776bc096838ea284d3e180674099d58001ea803352090bc22e033,0x67cf12f0360701d1400701a508e7c53a4a10bfba48742e7f94f0c3063847418cc1d84a358c23b09e68fc1,0x1787bc3e50a03f7c0001c06931ea123a3c4ed40174c4215d1afc5746d0c5dbaa0b74c3b75d1e58b52989e5d30e8d,0x45cc00d093802824e07c093849c02414c0ff87fddb9328a1339dc930e7d7dcc9f434e2341323fcc4c93be0090f840d80870123a058aef3b7e039f4564234,0x21780638174014022009808805c07000800a82b6f7489dbcea4949a27ac1345d6302426893449a200643382adffc99f0b5927893cf3b0032671cf4999016ba189a20d5]
def payloads_17 : List (Nat) := [0x20490db821c015055011049e0ab0557ba4ca1ec849873ecf424fb41106608d277c2c4162069d12ef8579dbf01e7601252b003c186264,0x405c133980ccb9d04f0f2c89645e803ba96abd024641fb83bc1dde80fc40d24669e80f108e3c71c3487b01dd00247740b47e21eb4348a598e387ede200ed,0x6388f0d017503c0800012c89645e803ba96a81c8b2319a45901ca4652320fdc1de0eef100d23d000011c70d21ec07740091dd02d1f887ad0394770348a598e387ede200ed,0x40800c703e002a52807c0174e3805416776e4cd1db009c01c8df9eb10248fc4ec1d40e967569d35df0e7a62d5201cf52b4,0x315b0264c041653dd8c73fdddd405777d8d2dff71cc73e4b100cceca00da89a016ede0d68259cf52c9,0x812418ef1482ac9fa0ab05576e46f9ee3326991d061d7431805eba5802a89101680e58baef801cba5a5cc12f,0x69051c4049839806e013072835a562edca0e4175f0ce9ba0493c8528a110330a5001f4a351f10bc066066,0xc59de29167741459e2cf275a11863c7093a4a10bcd248742e7e0cf0d44607e772c6114650440f7bfb8114252,0x43f81fc8b3cc040d40b88b3c9d6804276a00ba6210b3da7e280fc80456708702947745672b381d5d1e279529ba6009c375,0x218d17786345d804604886345d30590c686345461768753b8cc547b38750a8cf660cf3693b84da406036929714b89ab03dbb381d47b34381b4a08a2a33d98180da52e5,0xccf81bc17073d82883052562b9c6741bc4a12509285d4e0cf7ac1728b9449ba25bfddd28f63a4a95cc05b25a,0x4020fe3021c5b00200d684c845c30b3c982ebdb82e94300001d4c60c3063153c49eecf761830c1a44aef58a945483544f2,0x18a183782e6e8292b15cd350f580513a9ddb30e9250928494200606f172a896ff774a3d8e92a5738150a5c14525a,0x1796c27dd053c982ebdb82e83067c8cab9d374307bb3dd860c306912bbd62a5152123045c3544f2,0xccfa13337436a8409ec901480a4e84c906480241914c8aed280a39f42fae7d079be0dd5e17d04fc344daa1985310e1dde42dc7791ed9ff8a5f,0xba71d4b09d8ea3a08daa1027b240520293a19ecc8482e80123241920090645322bb4a0293a100905f413f0d136a86614c43877790b71de47b673e8271ff8a5f]
def payloads_18 : List (Nat) := [0xc0d9fd100e023037002004984cbf8c02a03311e8661ef038785a8b885c40153c91081cfa00038b80481e62a3009072e3fa1980a5026470e38775444085707b9,0x31ca05acdd004803d03842763a8e7b00a80cc47a1987bc0e1e16a2e21710055de4e77a2e9e488401cb8fe86602940991c38e1dd5110263000545707b9,0x819001a06400501201b206400807e41dc02a0bcb9ee83ced10154ff643802d4d8bac405b123,0x181b3fa1fc6046009c22c01817c73dd07e3992c986a3d601444a17588289cf5066,0x181b421201c0dc008012403c17f73dd069df141874041d822205187d001a95a1110510445d2d20a,0x2fe3008010dfd0fe3023004c0200d684cd0720bb40ba04ceac00009008b8eae55c033,0x606c17e005011a01c1c000801a840417b7f2508c31e3849f13b080fd243a173f05fe418379a42d6500fee79a3aa09544aa,0x8041fc61600bf002a01d08b10105edfc9402a12424c4f32177633f146ea375838876807eefa0183be8804402,0x819001a0640050bc81dc0240a60190092205102b9ee650f64a134c0202423401e50441991447c18000024300a2ba958888444,0xc0c00c60c28aa40c26a2118996d0720bb40b9f3039e3d6096141018cd32ea2,0x203c03981600bd39181803d00d40580bd81600694230c78e127c50449d250861f026a04507bc4d408a129054207a08a12902289544aa,0x414a0b903a83140b005e81803d00d40580bd8160069402a12424e58d40177d4215d1b2860f7c85c0eaec61ba8138804402,0x40794120ba80583fe016024805840b14c9943d9284d3000619261cfb3d011a40484680c313203844682b2132030c888444,0x20db00681742240480a902702b602d0b380182f307ca0f0dfa43602a50a505e7ab123,0x40c746508901681d205a0aa812005c0060be3c0683e34b90d803142f14e7658a5dcf9066,0x814401a01508900f01a20480ac00b40920480bfc2ba834ef8993506403ca1a9534469d0120a]
def payloads_19 : List (Nat) := [0x174e016c0b6ec099f811813409a3df8421cf4eea77dbe381567bf10fca76538f587539efc3fc7bc75f9ef1d7e7bc7711ef1cf4c63,0x67cf00f76e00183040de0e5495899c52807b42e6172e94770971015000635a001a4f34812943d60144ea7874bb648772da92d00181bc49b,0x30f9760052dd051030cd874c9ba51f26e8288ee8105099041413010526ebc7414410526e9ddc20a7773ba072026426726e899c144267082899c20b206003066df4f30f987800c336c66,0x67ca1397413c6c5401d67683cf4d741ec35b87b01361ec76807b01441eca58d2c43d81ec3bd129018c4a406302889481ec25207b00b44a408d4cc63273319988138540c69,0x10008820152187054813225f45904c87648dc4a743b04c809009896dcfb25b60a23bebbe08dc02d3be8f0e5b69c002d1279e7a02d88511b845c5797f695e414457994d95e405ac6c,0x348305d834e4440bb06b0bf43b826104a84c81301bc130826cabc261016957826413b130a70c2761bc016829005a2fd902cece766c6f,0x187ccaea5211030f3077e08307977bc1e44aa10512ac1e40789c60e41e006540301950ff0654105195041407832a0030799f51310988000c3ccc72,0x61f32ba741440c4201e274e8169dbd03c81e41e40b4f1d01841e40421050cd809c8e205a23881688e2105238841404e4710030841ef51af8d795f0420471,0xc26c05cf2202407ac58e6300993cf458ef3d099001814400635e82ac58e057051015c1440a886401201423421638d0a26634275db9e868487c099099c58e267051481a2b426735a02704ce2c728f98c014404853282880906bd001bfb4685206,0xbf0c0b415e85e3c881321ee15318c253b29d1e183d8d7a0ab02d015e30605a14b828a4e335b05248640b4e9608eba5878626776f099e40d15a13380b624263002d2995df12700bd3a584ce02d,0xc0b007b12f79103603e21268774a4e526eca10f883443e16b01c84bdd7701e1a14ca468421f75d8d0807321c08ebfedfe010875fbb881560d57710d08156e7a,0x5f8702b01739ec4321f4756911c07824c7cb911c1ec9cf055817539909101e3b9d0feef8756bab5d2c05d08ebc1043f28c946087e51832a016be5c432c7577c49c27ae32a,0x199c3a669200a005002043f425b80f096c07841a013938216e25b03787802ac4177f6012230eef8085ba5a67225b95f858805a1629bc0eba2506338940eb8102a68,0x187cc9fa0b129001507f49c602727180f13aa0273c4ba749c60303c30559104fe7051407820a4e32718415dce1057ac3a9dda2ed12be3bd800cc78,0x19a6025e06a12a08a845412e2f5081840c054200756ccdde08ead4ec3b9ca3ef3a7cbd27045cff07cbbfc045d12181200a9cf3024,0x19f2c0d00f8fe4090080dd5b49a3604b30a445227823ab4c6cfe70513bf80780a70f63e5ddce1ec87a3a52564f609e30480b9b3c6295cf180aec7b]
def payloads_20 : List (Nat) := [0x2fc382c3a400542067aac1781ec0db055857e6fa16b87900b67ae03c016bb8a14a11d74b409204ee86,0xc071f2a1e9107be31ed20064f384200b4ede7b180180ae9e48b0a785f1816b8853b7a4213c09e0277a4213c076a07a602e0030f4c05e02f210,0xbc9c26a0ef7b33a400cc21500d8cfc7508462700d2c1ec0f073d13801e04e0010bcc00df175003443826aea209604edd2c13b1a580181e12bf0783a880f0066,0x66700480793d9a8b006610c0ea22ea4e0a560ea00df4ac07801202763a802421247501ad09a842c35a13b74b47fc2773a01d4058a57ef8e0b14b225900788718a080ccc7e,0x187c81681eb2ba88180304364921158018f12e7a24900c1dbc49202d21301e0f532490ff00b4fe7082c5c5ff6ea78e6408800cc81,0x19a640d40900f804b84a812e02e081870c01821e742818e5fd2d4742beb673a03c2e808b80905d07f83a15fe0ff02e83b2dcf32f1,0x17b981681f71a70588885f182ca24a81d5ec6ede24a92562c25227c63f9c3d917187a3d821e912989481381623db1edc4a40aec84,0x2e9c0240351f2a00c1124bbc1ec06301c986070222b0f4c48835a33f83dc7fdfb600c0603f6e044ecb,0xc26dfb227c113c5ec4aa03c12ac55c02a52b00a94ae12149b0513d39df0f4e09780548ef2180c7974dd06ee72e9c150ba6e9677289f20d200383480b44f8ef8,0x667127f741516017a22d273042c25916a8ab93980de0990ab4ab049824c27300f13e04e690c84b076e4e64f6bfb076f2841db80b421602d9dccee4c660bd1da4ee417ac87,0xc3e614604988180784604e911584b22d405a01093a406052e0ab13a40789f695604140b44e978e828820b2ad2748445dce111863bb9e5cced32be3a01da6c8a,0xca420c30a3024c40c090233034842dd6c52e0ab49eca5c06978e812020a12c7f601a4f0c10b7f64a10b70fec082c9ec768fec1da4a0c76852e0858ed00903b4,0xcd3012f03581ac0d40921030e1807846cfe603c00f1fc0e8375d4285e88e8311744840a2639741bb9cc721fe02418e693822e75d000dd74ed3,0xbdce0691a704508e62f749a04f4441f2117b01e0e129361ec77287b01441ec0c7c99e4ceee720704680b440e773903a07b03d295c90c114c8d,0x1914bc3613a01e11e3acc0a316a0289d8a5860990b5bf7e0d212f7f681447620691d8c2287620060bd0ec5f423b186fbc29e14e80,0xc8a5d4b09d02408fc10e41409603d8138021043cdf42d612c7f3821dfcf2ac0d6821c35a10b0d6cab410e11102d044413811104380f0828f8406a812192051901e06b476e111]
def payloads_21 : List (Nat) := [0x6038f95064890a040ec38fb47d93f826d903d09483b2f0831c18e0c688501e13b04da63c9f198f000c33f31e009c9d8ec37cc000e5e0f98,0xcce01400a07b3516019224583901bde6d4250c33af204070808593b012ae9d9f19c2c2c41352a93a749d8ec37cc01e25e0f98,0x30f99484aea20620412441061c441d79b3a3c2ad2bd08288aca3e02723d00c08f518523d001845647a01391e9ef31ae001bde635c47a,0xca420c2f0d024c40c0f024b034809c0d209e29701a420a10b08282626720699420589d3a16203c411a08c162,0x31a08d38c2449d320869434a64004e7d981d664010e7d9948a1a418f3bd046a1e8e949f78c265b92dc184cb700aec93,0x6068e7b779cad9e3610e128be7e040ebc8778139f66edd918c1c831e1ec35bcb3041411a7d9c3380df29109a8829dfc20a88fd03821ca6b,0x18d0469c09c2540181db9d1f0e290bc3bc21cfb376ec24c1452cc9593ecc23533a052c791f8aa6e,0x409ef5995b3c6c21c25775e029413c88883900f03d809b052ca4652204810500f014e20a88fd03821ca6b,0x18403bce34e04e12d3a3c14a09e02d3a3c0780a2052cce80791e4763485c09ca6e,0x5d38fea8764e7005425d2bf836e66e57f196c1b693afed79d15fc0ba2197d085e9e0ef07781bb88aff3e108ebb8800d024783bc1c1aae86,0xce081a6fea87602bc1ac02a1303d5666e15f196c1b693afed79d4c5df4217a9f0c295dc53dc,0xce081a617a07f3faa9040af0e300304c6582760cbf8b043810bd07a5f5a58213985e807817a3b43fb5dc4582852bb8a398ecb,0x19c1002800e0370038be295c0af0e300784cc585759cc10b0b0a97ef96144f8f0a7853c0c25e17a01c82640a22df2c28b7e6c22df9d18b7e762eba7853c281aaed3,0x67040d377580dc5f603702482bc38c01e134c07e608069854bf7e0d2fed04c81445be06916fcd845bf3a316fcec5da6eba,0x605812785e3c881b026c09343b9d3b32975dc86dfe010875fbb88156e7a,0x181601f000e127a573c8809026f0d390523ba10b013c3300ba09909600f219803c50404b09b41a70f00c0021603973d0c000b403901e4ab434e11118004459330c70d380f046936111a012046830001e08d076ec96]
def payloads_22 : List (Nat) := [0x199c48881400a004089c84b701e12d829c83547112d878082e048050cce44b72bf9bc0eba6f0a68,0xba700b41047ca8030382e8578e39e9ec6efb7513a15f6e00f755824243706614bc539d972c4,0x2f2d175841e13e01b09a809c1e00270784ed5e6006f17583c00182eb75104b05d6e9617587141c81c580ac38c0f0246,0x330375e3b0e3ec6d89d6509483aec375e4080f840f92764eb27c670b07204d4aa40272763b0c2d6ec37cc17725e0f98,0xccf656cf1b9c8be7e0410ef0273b764630720c787b05d6efe45ab2700ea8b58390bad16aefe0f6460681d18129894c4a63181,0xd01803c1bb7f33f81d06e807973b15d06f3d04c83321f4ed208880181981117694b9825ee80769800e1be111,0x63411a702706f806076e820c85e1df0c176ec24c144efe9593ece6740a58f23b19f8a11a,0x17e7802800200701bb9ec02c8b80d980cc89a1b322681bc89a03364f9548aa47c5,0x1796816c0b6ec001b8005f007bf0d9b295f220ba82e8a50db60930be845ddf8f1280aa9c54e20d8651036038a033,0x441600d1058029d043040f8001c60220b17f3a282e21020be8091d7cf6473e80002fa6db0a21b6c0246db0b43e0dd5ecab1db812231eed27fa1b6dcfaca8,0xc26e29af809af01a447b21473ecbb40d33d22ca16502d141300a9411d0650476914108fa0cc2820b94a08e7d,0x17b9c0d291a17e794490010921401216500d2a747729650b2838a87c00fe1f00152823a0ca0806904214108fa06928201a4a08f34,0x18d052342fcf28a0100f00d2ea10e129dd4eee8f0121651df53e4747992c06047d23e80c0c96030325ba3cc961c23258708c96e98,0x1810c535f0135e03488f6428f64034cf48b285940b4504e7a71c0,0x1810bd084e10ab86889c03311899d7bccc2d0fc0a09d27a31f1c0,0x2f778544a79ffe14d1440535d220843e5aa0070e7cb0121f2d4fa2438313c31ceee9191baa003427cb05729f5e18000022bc300127c800487e0f901f83e429e94f4f353e432c408acae]
def payloads_23 : List (Nat) := [0xc9924fee82759004211201501988f4330f781c3c2d45c42e20e584099680120a50e1c16808727a93d63d910200abbc9cef45d3c910805c4a2c,0x31c47528125db93747451b54204f6480a4052742cc304f8090c36cc027a83cd97a1742058048a6e17442a80499753d990905d00246483240120c8a64576905d202817406632de742012,0xc7281f500f974c3a9d232373150e961d52d83d0d02008a58e786065407e04529b917c7983e7007be09e180247c143a9dc21ce78bc698006e91,0x4080f0f021bc51eccedc0198615d153c982ebdb82e8159183027cea611712605640420ba0c3045c30ca8301985d0eac1140078c19f232ae74dd0c0354699,0x3380000897c1521879c044be8b21c910711b837e4a70499218e1c11703933181266510b4024e3e07ce175aa1950c87608a0120c9c231,0xd211f9e0e806983a01d1222074035a56221c13088704382fd0db04c843803c2af5000abc03c15a82ce19055b04a8450462084,0x19c000044be0a90c3c3b01520d60e4846090d3c125381c894e48608b9c3a33413215ac32056a4869cc0ad40e409315a845046339611884c84620983e888c4c9c23103908c40e42b5,0x204f09cbf3c0680d387600d01ac05808c098443826135d158422e21c2b09aea0885613121584c48261312087022e62403f024cc484801b90bac90037235b8dc81362611b90fb46e407e2400dc80fccc9,0x10008821de60a902644be8b21c91074901e0517b02a3b0802b044138195002a65400a821cca805432a01f810e65400a9b79d066de1f69b787da6de03f1b780fc654,0x63941300200568080007787ba90b225917a00eea5ab1c703933300e43ba0048ee81688b210381c895a0722c8c6691640720d23d024641b98e3bd020ef07783b83b5e20f40,0x2f2d7603a0806ef9416386fc22818008b80ce9121148bc80cc5280ba08b82e830c2401200f184801141200900228e9b1202a255130c88bc824c01ea830990ad407213232b995e72c048070b33c228240,0x342274c90142c30bc7ca2a315181710c005c4cb446b04f91ae2f265a45f10d48d64352359cd4b2e29a0078a982e2cd214d11ac8d717920291acc4229a30f1879fa62a630f0a6917629a,0x5eeee7b79bbcdde63062748aa3c4863a51d2aa483424fb02413ec9f62d62314ae415ca928d1809015ca8f7863c303c68c18c123043c68c13709b84dc21f53709b8408acd5,0x21060068418014e829ca001c093394056005a43e0848a981519b6f1e034b361d0606c85981b0cba06c32ebc78cba06c32ebaa0cbb0a1850c2840d865d,0x180e4bf0438ce41b6009c43803c8858624192ce103788700de7d403788700de7d40c49f504382a90ebb3784daa950df800037e1b3013bc60f8a0c9,0x199eba0a56cf9910e0871dfcefe8609ae99ce21c0c788700ea21c761029407e21c7aa102014a1ef052ba3414a1d14440fb43a2480]
def payloads_24 : List (Nat) := [0x2e9c75281e400f14d06e3a2a6bca988a9bd900d2a98741804a166e7d8d83aea5e4e7d,0x5f9e001183810000ef0f0203c9a07c13e4458b40bbe2c10048b04fa82d081f0b060d72f37c7cc3095b30c81f41ad9d4090367800255e207013881ddb6fc67e31981f8cedb,0xc7280680400038101e1efd98ea3ca84741b012481d4bbe1b00a806c02a0f2a9ef48bddbaf2a510052943a2fd0949e320761b079508e812023a00008ea07703b79548bc0ea03903a800e7bf03b,0x2f7794f4fe429a2430a6c18a0c4e911fe0e941e61a144a02ba1182a30120a8dd22f0c78607e1e6b13f75abcd627ee91,0x64c8e8281580f5d051bd00a9b300d334678106840a81a109604099da16e0a5068416801573f108ddcb45c057052815ce81783005652a04578cca55d0635119807d68d0351,0x2f77751d07514c147211848c2524233ca868415c00902a108c846f063cac68de0c8a316680909f62cd022c8200a82cd166d0a42dc33089207d61b30d91a8c4902dc8a0,0xbc9dcf74af8decb8828e030a4397585100301444b885102f10918bc59e01c8748bbdc3900690ea0c6c06031b9bac034894f820003ad6280003,0x5e593f986c4361d222ee86205361b10d8022bdb55421a13eb87502467d75509f5c2527d754f090c96004554f12c20c44b09e24f11cfc53a004bad401253a004c36259c53a54daa6c5dccf3,0x5e5941d41b868428e0b07b6cc3808af6d0ea480506f1a378319084874a93210bdc7f82f70498bde5722f77ebbf5e030ff57fa8751feaff5181bf5c3a88a9,0x2f2c9fc848c5dd346091bdb5f04fa418d875024631b18da8bc63605418d9128486e912251129f04f0c05bbad5e711402c5962c08a8ac,0x2f2c9fc85360c4f6d0a3868428e1d47b68b4cf181293c605344864b0022cf120c44b09e24f121b12ce75a8bba59d0d89674b3a59c4b0,0x2f2d73dc27e6f65e204997881261890c480cc71a0930c482e8066cfc331998cbc400f049ce99deacf977a82345d739d67b012218608d,0x2f2d73dbd99f0337b0ac824c13e0930c486242b238d6814df03120ba12302e8cc6663223803c22f3a69124475d7a18667fc4740f0186,0x32990a1bb0006eea400d86cdff2e7774d94c417453105d5229deb18b0964b9e3420331233a6dff30157428dbc6de36f29293c8a4a1c5,0x32990a0427c1e01bf7bb4df01751a1049ba6c1e0093010cb9e342ff907803c276a0f04c801221862eb,0x194c84f613e0f00dfc6c5eec0ba8d0824c48c15907810e01b72e708b8241f22f129c7b9f01e02821262a900f042f]
def payloads_25 : List (Nat) := [0x329909d3c3406eea443086cdff2e7774dbbd5deb48a05d462c0a32e78d08919d36ff980abbfc1e0f8e29293c8a4a1c5,0x100083101fa00708800f409201000b006c0a90b400a821c49201214d09242e2378,0x5e4e0f308cbd0ce6a2af046809de380f073bc81c1e626d03782341e00000468919d44fc97c3132c996ea273e3a89d44036,0x653211f91a406c066f1c7c8ba6c0d20938633414258093758045c120f917894e3de000f01410122186282,0xccf412612295b3e666f6aa742c0768126e9855381d5deaf5474c1254fb46e4046a310126ec208ba16007eef520402e92f62eb39d9cec26a7380244ea8e7008d,0x19324fee37aed40a6d02032a1890caba4646e08d1d2bb501e60b444a003c0482a37c13c31f0521689fb9e627ee91,0x17b9bf91d801397ccc90047418f02a405802ad0e034979402a14a00a877602cd0b00a9796312ee585100fdd7c0872f2cf4cfc03ed3eeb420fc07dd3f01f74fc07dd,0x230a039840001410008004002000070248400200f2890f863c0a8ee50349795eacf562f2c625dcb0a275f3b1cbcb3d33f181a4fc60693f19794fc6069,0x6038f0d9f9c9000f6015000005400138475f48d8312eb67a742d43ae01502a4625dca087283821c000ebe8513b962cc0e1034800dd6d0e5,0x2f73741429e4800750c78151d84f4e129005479e01576109c118eee5763a31c07e054463bb09e9c0151f68fb47da04e1f68fb5d84ec2,0x305318684260a705300381240861607453ad9d66fda75981a4dce05137389540a26e70963d51d6ceb3049bd50dce666759d2ca964078a591998dcf4b2,0x1789804c00ef268b334440d22ac7814e102580547a702f402a00075b3b9402401501b00540a9189741c288000ebe763bb962cc0e1034800dd6d0e5,0x5e26211003c534398e8a13842ae1a22700cc462675ef33821b451cfb1b0979000dda6e7d,0x184d8125f0335e03488f6428e7d0360949d500699e9410e8270a1850812e142e7d,0x68a61de005034254b2a5024b9ec2a81549af01a447b21473ecbb40d33d2821d04e7a71c0,0x21a200683040140c18fac7d629a04609f84fdfcd2c590a39f65da0519e905c42e217177946c27a71c0]
def payloads_26 : List (Nat) := [0x2e8e1310028206103741040c092103008073c39efe67598086428eb30360949d50eb3741c10de690f801fc3e248703d0273f05f82f34,0xc0727e8ec7223827c8ca07b2839638a0e0b42238b5a7b6042043862488e465283941ca0e0871e6021c3ae08716b111da2e50776391945ad3db04cbb1c10eaa4043800e1450a2,0xba700780ce9173b1c31e02723288f43ba1500ee85403ba0b40c7919602cec70c791943bb0160a205282883cf0a205a1e672ff0213ccdcef2ff7638782144039043800e7b6f33,0x2e9c079832de86ec721c027c8ca23d04380fc10e0b401e0b5a1450a075580480843cf755cbfc084144755d27a76cfb70018d206910a0,0x322991a021e1570d19f702d275f3ee7e039f5d5eef273bbe0c57106a8353ff01db0de,0xc8a64680519b74b140d219803482d29662c47998049f80eaf757b9ddf0701f8c7bff01db0de,0xbdce0690a776398d83b463603a821e2241dd86aa310dc808737201b0dc8f3487c3cd0a7a08701e14f410e53d0f7821c2a053d68d14f4dc8f34,0x5d1d2649fa166813e1b31b64efc36659a2c7166813eaaa0dfc23037e1899dfcefc2be1b31e606cc3ae507283941c078d1d2cd06ccb350cd866c33619403c0af80e42be0039dfc32a1950cd,0x2e8e0bc05e1d24f430180000060d2377bb48006036c8bc3bdd52aef790005581681562133a3c2e2aad1abcb4a5a400074785c555a3d21e93a3e1c4003747c802401200,0xba380780c874948b80d22550348e41fb50167e907741680a50dfc059fb4eb60a501a479e1dd80b01a437e0a50dfc232216e7775b06fe2161bf75b00f00d2039034800e1cb0e5,0x17473c39d25234028c5880120518febd58168eb37ed3ace7dcab05583d7a610e770813d7a610eb375980e40a20ed759bacdd66f5e,0xc681dfa1397cc829486a0a50b88295a4c17101fca05df410e298c8c5e64ec276100fc3b53e4842bf15f8ae98,0x333d85381a40120690ee81a4f1e0a53c781a658e06913cbad84f211705287688100a574c029481006920401a412640877f10209001ef0e88295fa53aa052874413d3aa9d54ea8900408,0xc68291a1cc79441a007e27601fa3346af0681ab89da0d003f77f41a04f28cd1ab863cd4a27674c4f911944ef05289da0d0e8d46693bd1944ef46513bc07ed29,0x5e5aeeb8764e725462c7099024e1911790991f98fcc3c601e105c82e03309900cc26403314a4df017441a099060012600f019c32082e04808a105c1c23ae,0x420c00d083002800e07c787041a7281060560058cd2d2f07c8090cd20f91802acccd2669180030de7602455999a61aa16832899a4ca20c3328bf00ca301201e030e02501280934b0186651]
def payloads_27 : List (Nat) := [0xd211f9e0e8069c3b01d012d9588f182643c64350451ed90c81e34e5ded8f6c0991f985283c69cb84c856b0c815a8f1a7300939cc003c56af6c0993db272c0a108a3db0e941140709d282282b5,0x34847e783a01a6fea04985901d012d95892e41662a64354ac255f2b017d3d505f47e614a024e56011417d47c05f42b57aa47c273042f1758bac85e099153026414938c3a53b7c56a00f,0x181604324fc0227a149261a33ee05a4ebdeacf567ab3c5829416801c85a1f06fb977909900242b8835069c5711c0,0x5d3810c086043007a10c84e85a42d2087855c3467dc0b49d7bd582d0fc07c1babdceef8315c41aa0d51c0,0x302c01b801c24e0228a6be0156d36e962aad8330eb6a598b11e66eaf81705a0072168757bee5de4264009407e31f1c0,0x5d380377758c4006f14d0234a8c0a336e96281a4330eb6a598b11e661687e03abdd5ee777c1c07e31f1c0,0x1796bfa9cf6eeb9ce4a8c0ba4b377a80cc83403320d00cc8353a60c4998ccc6117223906a74c0ba0199068834d3220d106875c41a,0x3299095c88a7392a369daae5f22ab9019bbd40660ba7c8c62c2592e708bbd51f22ff90e283c1a700d82928eb838ad35,0x181601f1d334ae7ca069c10e4470198090798d3e1e6111c5ad2ed13201b088e0241e64e147993859c281b1e772ed1e63aa0000ea80f194283c61a7285078ca141e3285078ca14ea8,0x302c03e3a65e1cf9406dbd55a820db0af86602bee7d0afc3280242640093d540430ca7794c01de53d084b036e12d09684b3cec468e7d,0xbdcc09e07c7a43f91e501a7043a31014a0240d3c44a1aad4753a069dd8ef1e74c01b05ac1ef01207bde690f803600fde6853d28500f034e50a29e9428a7a50a29e94280d8d44,0xccf5dd604f09e3f91e5025b02e857c4b66c077f3bf8d8122474c02e8fb47da3ed096e19482e95782e88100ba01f82e88100ba2043bd481015f1d10294d803a20528e8814e25b1d1057c74415f2400e88174d4a,0x181609961780d80b680044286188773e3a65329c753bfc10feebf77102adff6ea7,0x2e9c024052400e26585e03602d400110a15c0042e8776b4704ae02017a9bd4e2685700b2c4d1cf4fdb06c482e2685707ed801a268fdb,0x5e9e03017888880003139ae02e4390021039003648efa67be800c01af8b74388880063931c9c2066b801c01380580420f18ac00584aa2689a9c205f26016,0x403ef75018cfc5d9807505f81d410532704100f00fc1da0413a6204604b041013a0f524b75c820801200118b39fa4c003f7a3d2324c407509804380140180f0c98809613003a84c009c00a00480280120fd]
def payloads_28 : List (Nat) := [0x1749bbd00360c4a293aa801aeb8031810c085465983bbbe8a2e77073c595d540960b1ca35df2f658a40001d1c00d7983cc003004001242900483190213b3c080054864bc05d0aeec760b9ddddaea27423dac0c63c073e3a11ddee7b,0x1749baddd2ae781864dfc61927810b0c3063c3c018f049a4127e901c9dc4073278904ba6863c0217ad8c79cf200d,0x1749bb9a13805d0625149d5400d75c3f461daef98a2cc341b600f8a8803625c03c007c0e28a2f6218e000005400d061836c1871de82785702a60ed79d854c01e3961cb017403807b00b036c1e308106900581a4016776bec801e016792cd4e102e8606d87dc186016,0x2e9373c3c440360c4a293c71e38e7777cbb39d5400d75c018c184042a32c951ddf45175508e1d5400c006825a2283c00063c14a810c995f039c0850d000d80700f6016031807004201c840827c02c063078c2041a40167514d4e102e7c031884812c016,0x2e93744c1bc02a0c40810035d670317703be5e0505c93d014401b4990b73c2c01a01578582b2072012006bf2a66d1d300f0035d76ebb8f083f01daf3f00f03841f901912f005403805100b014402d45e02885f40a202702883c40240160078059d8a05100e004802ce8002888a8072016,0x2e9e80e81bc188084006bcd801b1fe037bb7e2e0033006c57418523809c003406d27601c81e1e1339e7444b3dd1000d037ba6a1640217445221ddced5,0x682d0f573c00c01880279ae031665e00d923863215800d7fc000c01a0031144781d0e2220018e4c7270819ae3e5a10202181e4d4c000f93,0x1824470c01223b00481cc0ea0c503a81ce64e07393e01fa12803f039bb3662204e039812c0eb16b0273d1c0961500258ef477a00902c002402c07502c517c0ea058799006003803f02c3a35dac058,0xbd3c06016c03dba68026030849004dd3403001e4249dd8030a0dbe58060f9674d3bb0042001018001c060007094800425207ba2d84a404412900081ec04407b000c418060001,0x33ff8e1bb3001216c19100240ea1299ef39fa12428b858c2c425239009342c67a32929494a4a16203473f0005dba03403a869691807518f81d404439001a52307e0034,0x2019014006405727300c8095dd0ee800d83f403600a7718029f9c01b090806c014f5d04839dc16a000005039e2caeaa7b2ba1465000c005452200006310bbf89d46f9b94f0001d9e02410b8109d9f1e60ae0c95e030108ed39fc55e2af742ba100373cf73fb9edcfee82,0x5ee010f74fbea41e69877db3a85d570a00b4102c2d040b021102c0b640b021102d0b65190244ed86909847db902c816001012022130343d20580048160420d40090350168003ba8448e73e0008108226fb700dbeddeba12502105a008412e0210258e7c00c,0x324277a3ba00360dd0a6ba84036ea109a8e940360da079bed808a01b748cd980b60459b302340900d700dbc8da9a08d1b18235d220019c806542cc1950b350dc08afb6000bed81c0f2355e00041e6116862518091801807984281e604275083cc26329a2b515a957800c,0x10024ba9e22e890319d11d82fb6031986e118ea10480f780483de0318f780b63de0120f79d830e64c6cbbc7bc3de08d8f7823698a0114e407bc0701ef3c5404808878aca380c27410114d48e8807b03180000c600003184340c612830d81080c728e09a4450e8200c,0x174ac758008e97838006de5e042073010809801b0ce01080993070264f601cee840770000098f050243d95f120e7122039c09903a75101081a4e851578abdf6e0967423aade011507a346a5476000038000008402279e010800f38e8a801502b8061825010800e0420038108044f15,0x605001b797ba88036042819cf601ce000195baa80180167573d9402c00c7c480581ce01678039dc44a0167570259d5c0967570571e014a286843422de06300e006003808d0fc00001e30ba00e01084d135302a0031d1401600615000185400060d6801835a00600700c001c]
def payloads_29 : List (Nat) := [0x3028744818d1a0e7c7a5ba8a1411918c8839c73205b1cc81087330221a400301ce26e135803157f28da333ab80c0eae0722afc44a399879b54000e3630008e6400239902146a81c80071b180320e800c03085720e8f01,0xc0a1d13060a3389cdea606384100180193708e74a342c600c00dc47a23d11e21f10f8018f650bbbab80c0eae07380301ceeae06c10f844af4c7a3497e1f8f4ca3a94640030ff8e8018433d074780b9f2193228,0x605106002d0c49d82e8576f3b7a6a405a1b3458415601b19f8169ea6ede76f4b840b6f6984147400b404873e0168018fed006016887cf4c7a3497e15ef4c7a601680450af87fc3fddbcf01,0xbd3e0c031207acd481f636607783c81573697a98c4a104f699b841521040f800647400900fe006036087cf4c7a3497c1ae0017a651d61f90ff08081684eaf01,0x617af1f198ba2411af2f7e703a808503304b024012c0630bb806cab05588cc3eb1d56ff81973aaa2f817700640181c800c5612b083a50007a33f8811b1a57a8057000e15c003bc040193060ae01842b9074,0xc2f410a085898006c3663fc02a4da40a8eab00d8868200fb708cbaac08515f1b33fbc0373650eb816e6cb3657f7800011b1e300d8de06907ec7dbc0ce944d560eb80068e83cf003cd043ae0019b2c6a808402278abd41ea00ea8f347a9aa6001,0x604c334898023558b33b9f849a812d29a7b58151e460427e740ce41920c0738fcc0b63f377f8fcc00120c8be3c15e0a0e713709ac1c8d5f1f9c3cdab800792c8fcc0023f304b008812d1aa7a835663540e40038d8c12d074,0x604c10f7d49321e5e1f20484e34036f490f9479dd420480958109e92042a52baa9db406400013201b00487d2cbe41ce0e40210001590ac88003c563530a40f9001c12c0077a83d41e2af150214c182b9335,0x17958cdc0091960469fbe7e126a1b30d9a67608d5670234690f6b1a4010812c34891eba9851c05b8b2bed40b628e7dac5f279e0600a73c14690ea66b10a3a1e6acb003c96451cf879140a3800228e78a8d200020608f34dc812d074,0x2e9573c42c1fec01b03183cc68af6f73fc85803001b10d04001e71d5000006c0b62f40753a141ce08d3f93f3000e01876e0d14002edc1a2b9ec5e800183f015000f001,0x2fc27fb006c37e0f0777824dcef10e046bd5000009380604d6946f549b8c31812c2eb78004d40cc0488f582362260938db522df9809383f024c00f001,0x19e5c2c1e2216c0d5806ddde01b73bc43a42c00074281081e64057c3006c0b624974280302eee850469fd5f0e01b20283cdf98edc202b9ec49200183f05c400f001,0x5e56ef40469fbc12c09004b49a812c08d99dbf39f9cf6b755c0cdf6b23d02d8a39f6b17c782be25e0afb514743cd59600792cc8a051c0011473c55ea00607a6cdc812d074,0x5fb018a898044020404808fca3809001b0be83cdea4fb602a457c090eab02a0ce9e32f199a7816e2caf1902d80483e134f04b3ef812c50d7b58d8c1ce0961590aca066096568804a5f606ca1e8049f0ef507a8004800201278abc55ea00548f34dc8198001,0x1795ba5c21f13007984083e409094707c803708c7db3a8426a042079cc1de32f1978c816c0241f200907c9f7c1f228687c812c1f207387c85641f202107c9cfb2fb03650f5ea0f500090004024f1578abd40048f4d0f90184198001,0x600eee81a18011de928f76a415a8c6ed4046ab6a2c0e8504b0de2776e851fb00000363f600d8fd80b63f69ddbd95eca34019ebc15e0a17756b8fda1e6ad4003cfd4ad400156a001df363f60008fd9aca0221bc00042ee0072b54dc812d074]
def payloads_30 : List (Nat) := [0x300777440a64e8fa994c4041da8ee389b02341a516076a3a85d541ae7550509d5514297447215bb00078abf8a7eafba7f13f880371a50b44c182b9335,0x2e9573c42c203b28f9ce81528c6ed47e7006c4341008af83a85e8e8517a0001d0a2f400d8bd00b62f47a48bd22840e77428234fe4fce0752b805e8001a3a066000f3f59a0866000ef9b06d00045e800117a0d163540ea8f347a9ad0001,0x5d2aee87743c7e32d28f76a08e9ea47fb00c0d1803008d214c581da80487a93b3650405b8b2cbadd9a05b7d5ce0dda80b19744a5a52d4623fc00fe5f603f7c3be6df74fe29fabee807e00101fbc55f74fe202a47a8162001,0x600eee8814bbd253001b031c768ff6eb804690a62c0ed4750bb34030e98766816df5714297402351a6f2300c3a625f6f9b7dd3f8a7ea03f00080fde2afba8d4c7a9ad6001,0xbd3c036f2f08e475660f3d8073c595d54f050763d962910007a346a634a042767c7982b9074,0x178fcbaa4e8fa989c81ecb7c07b97b3d89d714a6078411c0484380000479d553717554bd80181047608c49f4b1c8571c1f6840f4683ed0823531a50b44c182b9335,0x18dd0234036135079823471a0f008fd0ca21c08d091528e018fce8af824c1e009077e03c006608d86300cc0b736b09580ce534066083bc000c606607781981e51eb8f5bc8c0cc08d57300cdf0e13504403cc11003387982e800e13500080cc0030c682d46a812600709bc7a80cc001,0xbf09cf1196078006e56a0f08ccc79c1e011f7ae83c25ac1351fe3d48000f860a10000284f7d02dbaa833cf0518947a00c600c18900301eb4500cf39f28a00005748001f0ef467a30001f0ef462cebd3634a024767c79833d074,0x2f1f9753bd22721290780bc5ceefb6a5303c07aa0f321c00908713d89b8baaa5ed1e87608c4a0ac19e46b4159cef26c7a341f684059d7a6c6948713060cf0185adc001,0xcf2e160ef400d85b0356ed4000443a284042046a2f9d0a1100b8ca604920002df0925d0a24900d89240b62492640925ede00c0bbc50811a7f5046818c11aaec124be1dd0a0f307189261e6435003be6c1ba00112480044924050114d042e20070b8c7a9ae2001,0x2f2b754bc7c07401b094bd48048122214cda5ea502302dbb343dafab04682c41f7383046ca5a8c47f801f869404803401f80d1f7403f01a00fc04804f01200d1fc405404685bc162034,0x5d3d14f8cb05c40f704375f04dc1a52ee0005185d7d1650003af878004808095a8a1a0540ae4ed40a806085d00600480e073b8245f6c060,0x5e9e5be03dbaa9d70021823ba8633d3f70303eb1d5400188346a40020248d285a1d9e00780005700451c9,0x5e9e0212f43aa88a0f5201088f48a024c7a93e1823ce8402db9de694e9a0064d2a694eaa000c419ae8f4d7c3c1f5e2a024767801dd35074,0x5d3ceb778f8012020e77009bae0026143069006c1d4ea175503e9d541427554c24036165753004ddfeeaa97dc6a40020b5800004de2a16898340002cb335,0x2f2b8374765efd0f18e0c809f7d1f102442e01803210603efa6d936c0603ad1d900489a1441a20d44c9a002a228336801102666d00070605134090007]
def payloads_31 : List (Nat) := [0x2f4f8ecc7066db0b80600c841800489b60301d0eec80a4cd0a20d106a264d001511410240088133368003830289a146,0xbcae0dd1d9743c3c61c32027df47c40900997530c86084ea68213a99d68ec8764018268431501151326800a88a0cda0044099000818000e060a2688a1f38001,0x2f4f8ecc3866da0997530c85d4d1987c9bb200c134218a808a899340054450409002204c80040c00070305134451435,0x32428373ba1d7200001e800002601813880604e2018009cec9d7202401e8b8802666f73b8605d540137fc4b41cfc33303005386660139de8000cd828b00381ec0452e59a803a80442e2003c5403021650308ccc00f0006bd01c00300700048005f74d770380b88002e7715185da00016510e8ccc0020180383a09f74fba,0x174f00c5cf0e7e7ac004ddd4e94009c84c0b4fcd00983d823c0060230018302006023001808ced77ac473408cf7e009c4f21fa141023497800c02292f3eedeb1350003008a4bc141794801de9802103800840e0057038002400334001c81c005a00173d0288304f4c8073ad0002f4c76e39e80b40ec,0x2e897463a240120b4789004c000013019804e4480138063a040260be08f027c23c0469b3847808c1818073b5de2400f8ee011a2960360a7004c2701d2023001e2a00277d9001c0440070423c4a6a002200380cc00e061003c44c1274389ba000687207008a01c00032ae0c2800601c21d73dbb7218c11c,0xbdc0314e8982f83e62c40137bc02640270b6007872c69e01206e004869801206e00481b93899ff003c02414c0090371f5e0487e583f029c0fc009bba402434912f03726c8012011473e6c936400000f40253509b2473e39e25e01e897800e01202881b1d4200f0a2804c01efa00a2804a4cc0dc159007a39f364,0x5d3d444087ba240ba07b75503665ca0d90dc84781a404602e86041d404604e01181b20d916b00e4138fa099540b429800f06cc13c0911e91aa80a81b21530e9054c08cf4a7be83662a0046755001c72c39600001901b607000c01c024c064012019018606401c81902d0001807003c6a400f032003c0c815c03200aa148064,0x5d3d06e73f3df9e48e8b90981202b0e9607b3eeded215573d4735f62ec89f539ea264e9473f3cf9d76e960510729cf4e87,0x68f947f01880ac1bf00a73c39fa4271b90a943f42b4e879f50019d3526105449c429f3cc,0x2f4f0b09ba9ea4ea18598591dbf02d17d0601d4218088e42cc30001004b02642bd38c2f5bc2c30000f0c04bec8a743d0c0000412c0070c0000686c00f00380426e5436,0xba5414d44374bc0fdcfcf3901b039406c0e501b00b801217200480b805a04901680ba3731cd016859c00c02e985835405ce79794ba228db46d73f418ddf003974b39e9e06f03,0x2f4f9cabff46ba02d7e680867691ce7c70019d0e16a7c9d0fde991061ae801c2cb2a0000836000e0ff00080b636544a,0x5e9f3958708d75e166ed9da3fadfd74477bf08a1d0f43f7a617b804435d003859654000106c001e86c00f8d95128dda001,0x617ae7873f3bee426fcd809cd1dd6217c75885e5cf530b9f53ca5d620219a3b9e800c17375880b5e530fd,0x1a3dd1dc1be025018809607f33c0bf80b40060467bf48462ab0040b85200282003]
def payloads_32 : List (Nat) := [0x174f453e32c0cf797861696c17418300406f604600c06b80a801002a0040000ecf1e481902e80109c5860a71406006f43582b801006f0119d0817673b82445b8eaa02a0040be25f1,0x30bd7d4abbe1dced5577887dea6ffb753bec6440141794c5da68eeb1104bac43cae7a,0x5d3d01d26a00861c2f7f26a1351df019474b00841564d4055812015602d0c5ba5800621676406c5d68e887bf9350012ef81063be039b02a,0x2f709f480c49a802179c80841564d40558644156f8b9103b549a802d0c700b431002d,0x2f2b8cb23640431c146c880653802114ea3642ca05a14e8a7409029d7d8b9e5d90ec887881203d115a02d074053a006,0x5d2b0b0788bba1d7210875a3c91daaeb910086ca17010875c84203581080d30421f62e790c23b21cfcfa27920804402201016a3711b9448,0x3344788ba31d68ed50dac2e02101af08406a4210fb17640024210ed610088051b8108,0x5d26eb778f80a1dac30c100baec6181650dc036024c3247c9b5f5d0e30c01cbad1daaebb,0x6050e7e87db9f837609903040100c000603039e9f63449,0x178f8149d26e788374138b411d700189d290a1be9f5bd6dd3549f1533a75cf4021801c96e630fb17d8b9e9f63449,0x302873f4385cfce8104fc010382006a238506616f29,0x302604a39e223305e7ff41b6956fbe79d3ab6536fcd06d80180bafeb73d49700550831003bd8090ef604e00a840ce8678180a813202a12ebbd81b1123a39d1ce00b07ca01c01687743a015012005419aa1dcc6600af4c,0x2f2b75bc1800c72fd96a460e8cf1e37a980b5ea6063970826a39c00c7b28879d5d1d01124f3801804875747404c6eae06c419a8e54728253c0645143500601680181a0780c12852e001825412a094f4c,0x17ec3fe802aeb3941bf81facfdf90c02641592689b1812076f0541db8265f9a01e7e588d9d7403c00f08f1d00f039b53ae813201e1333ae809120a00f008803c0227cec2ba15d43ca1d46ce15cf9da1e46cdf3b0ae,0x18130251f5311982f3ff824c34e8793ab6536fcd06d80180bafeb73d497255016377b0175dec12677b4778072e8678180a824cef6093448e8e6e86003d00e0f9005a1dd0e80540d2015034a87700598cbd320f802a,0x5e56ef4830018e5fb2d48c1d19e3c609c8853d4c0c72e104d473a51a163a3344780180399e7003033d11e88f419a8e4e7c003bc0645143595f4af9e0304a14b800609504a8253d31e0200c]
def payloads_33 : List (Nat) := [0xbf61ff4e8900abacc0f04897f03f59fbf21801c82b24d136304e0ede0a83b704cbf363c216375d0055d74faf01cba01e071e1a4bd25e41401e0113a0000f0ae85750f28751b38573e76878f9d8d9c2ba15c01e,0x2f2b018bea4ce50ee7c702acce421f94e3fec134ea7001c3f5d6204b003012dd621f100309b1cf486d02a8360c4efa23138a7453a6b47653d61e52e7a,0x30bd7d4ce55ffa35d016bf340420f674d0d74012fa206c089053a29d06c0819d2c0219da4739f1d0fd0113e4c002e877a60505cf2f4c,0x30bd78fc0fc18c2a9153074c5520c60eb19d405b35b0ee00b418ce960ec82b005b270001ba5818c04b016812ccea0a81e18aa418caf28b8bbe03dd02aa4c066e3e219b05121f1d2c19b001ba5833605a,0xc2f62e4e9f73c39f82ac1df136bae5df000912c86d1df003601680d9df022714282a02ac21f73f012043eef80fa40a8402055100879a5841e6100a215d2c1e6001ba583cc21f,0x17b83a2607f4707feba2006c32d961080413223c8f8ba21efe32d19680b440209913300b61700ff19683fc0900ff04c88181fe00604c897405a0ff7d8c101f38f03001be7000ee79,0x1924446404e1fd06d81744061e3013bff83c01e004e08fc0901eb74e87e84e402d756bd9c4de02d80181760a8e7a92e036c0ab1de0d306a40540488fb812032e11d016862c054006,0x5fb106e8ecbdfa1e31c19b688f013202d02442e018032106001204480c082a4db01800030113e4c00ee87003b9e5f391b2,0x31a48300c4a5fb04b02d083c62421b9a908846cc21510c02ac036fbe11fc429ea6312970826a0a8006031815437000c0d606be1fc05a0ce80300b42970240644018006,0x18de00564f4027119892e0ea0997d088c205e2390b700f045a02d90c076415931c9b188fe39afbe01e09bc05b36f7d786c836a12f06a812034736a09780b432936a,0xc0a267822a016c6e44240060fb801a6173ea,0xbc7c4b8e9393a3a266341088690422634f8b85b893c49c3f998d51e815624f0ab00f07860060f9801849e00698c03da8dd46ea370c9dd3546f6c03a6864e006,0x2fc27fb3e7c04e24275e3a69e6cf8b013cdcc4a218601b039406c06f85dd1e41ed0038ac4dcc6de21506c3a7405b47801b071006c055a4798cdf7e036,0x2f1f0293a4dcf106e8271681d1ee9a00189d290a2549f5d1e9d3549fa3cbfde2b0e7a92dcc61f62fb198595f1d68006,0x5d3cff6037891404e24b12601bc4ae18603780b445a02d0ee009c1b006f1b788601b01fa13900b406c1c7a4798cdf7e036,0x1a0b43d4060248018096839002712587880601df118074e00725b10d80183fa00698595f1d68006]
def payloads_34 : List (Nat) := [0xc0a267823611700843fce7e10f07f840022e0018456684ec8,0x67ff1c373f09504b4075128895c0eae7e11c875849d26193088840ae20302b812c06907a02594adfca057,0xc0a28e0ffd19688044d30b807f8cb41fe26307f89801fe00301bc10000eeb4,0x106d89f80ba29c0240c5013832f0168cec00c3680150e2683c37e90dc0927fb3b0,0x2063140806c53e05a161816862e04819f00186d600c1c6507c69721b8e64b261a92c4,0x40a228400a8a880782b70240c6805a3410240db803c38fa0d3be264d419a0c3a028d2318,0x41e027b0318a2811a2ae0498b181263230210d100663710330df683905da05cf9a8133ab,0x80f051a01514b05f457405419301f868e06c1ba02287014230c78e127c50449d250861f1243a173f05fe53c3,0x20a513c01d452003014c815065203c1a500fc6ee04e1c1d00a8490939635005df50857633a35f8b431,0x80f052608715a03e457a0241960c006640121bd030c70d3287b2509a6000c324c39f67a127da0883322893be,0x2e8e8f100f5e1ee9000194f1cf60301788889d5403013c0720042eb0923be99efa00392880015ea0007c451c4b11158236895406c00084c39e44513cd,0x5f9f1e201e8101e4ce7b8933a6a3fc1388b43b7deed15d13dc8e1e13049995c63406caf801b3e7cbc40b40139215df800f3d8456013eefc7444d802700ed,0x5cf71f2099c455df2f2c75cc9f0a86e7e144434e1a6e7e1ec4ee8b4c5a603d9ffa6b0288010a37e1a65a30108f6004e28792c416d1be03603d827e4b05a301ccd807b0003,0x5d1d1e20098101fb345e73dbae40f6e9a9ac150e4f85433798a21cfc288869c34c0123d875c8f627745a62d301ecffc009378002404e48892c416d1be03603d827e4b05a301ccd807b0003,0x173dbbe418e02e9263b59cfc284016802400c28100309f800d41095bb9f9d3400674d3d6e798afb,0xbdde3e537e0dd3be61baeb88a2c0ca25c293007bdf681b33002e81ec1b60000693bb413e00f75039dc1871de]
def payloads_35 : List (Nat) := [0x63c40790bc05e1e1ef2206d9521d5aeec7423ae1fa30ed776c51661a0db007809dd0312e01e003e070fde8094aa005427ea06ccc1d5aeec7aab9ddddb2f57d93a05e4ae84809036c24ce86,0xbddddf31f2099c931d70ece00dc951efb24f8a44041e6116f03180001a406673b825878000c,0x2e7b01215080814a17ec818ca96e857763c71e38e847673a11d700631453aac037254777bf7812cf05031803050324f8a43a15dd8ec174d39ddf64ec173bbbb5d44e847b5818c780e7c,0xbdde6fd1f20dbc931e0505c00a8a368b8edf7e54cd8526012926c94a932ee00be809e4ca00f05ec995d7601e,0xc789e1f4a184e80e4a9ce837af3ace062ee098fc9ea4d003c0b73b7c02aedf81cb9f5f953368e9baec03c05100f0a11f96ee907e03b64a4fe601e3acdd340510be814404eeb373eba05d8aeb373ebaedd76e80,0x60a6e7b829cdfa0a60362a8b9ee3770ad8ff01bddbf2278ae8a2a4711c5995c635d10af8037ba6a1640217445221eb6eee,0x2e8e8f152844ee0010b0000caa8e7b9230a4265e036923863013eeda73cc945ceeaf50183e59cee02181e3aa9f16e79,0x20090413be40e6133039828c0e60739afb9f851a07e766cc45e8ef47925b9f80eb3760873b362d604e,0x200929fbc3c2ba06a748012caaef7c03a8a427bc08476149f00fd09474c3b36622fe5982c92def8edd74c3b75e652eb74581d4108e8d,0x400235e77c8d6c6b111501c9515cf630c9bf8c324f02161860c7878031e0934825d771e001b00e6412e9a18f0085eb631e,0x253f0410029fa0ea3798bf9053332714b01fa478ecd83d492dd721f575cc98007ef47,0x30a800501fc22411273dbad1daa2a201683d800c29f0030a7279913c95bbae41500570b5b9f800ceb4,0x6692fd094f44b5cef3b21528b88cde09f7761230562e7f1c382d28a866f7fc4b40012060199cef5ec233357f0000cd905773f113c0303871c38025d552d0,0x5eeef3779bbcc5cf6e77876cc3404ee8115a4ea5d54eaa8278a700c111b99801ec0ba12623b006270af041e63ab5cef04f,0xbdde15112d079809c24607b155848e7021a1a150aa24820f31588116174045a16802682b037895002492ee7e91bc32dd7244f7488024150eb5,0x2e7b012158201f1bd76a01ede390457674115f9ced4804021e3560908cf3d95da8e7c892c5220211da00d9305d9c01b01239fc55e2af742ba100373cf]
def payloads_36 : List (Nat) := [0x334979b813225af1c7420aba4a80907fc3c1453f1258a401ec036024158b9fdd42018157806dceef05,0x173dc9fdd051bd7728409d6d0757814e120b803c028bb942dce81772bb7e168e8373ebb1e3a545a7e5bb95d011189295265d06f5678b3a0dcfc0152473aa1eacee52295174072e80,0x19a4ba8e472e7b818bb8007805189bc2d266c2b49890a8a23125201e00542940b47810aa092206c0a5005454b312,0x2f2ca57c6f65c71db01804a5def19977b872004e0690394879dee0728444719fbce7982049463b71db971c75dd1e03024a1674b3a4f827c3a3dd08e87,0x5cf70a8896c8691c40b42a1bd6ca8603c2a19bcc13f2583798a221a70d373f0f60012e790048f600133ba2d316980f67fe7be125db068e273f434c0133ba,0xb9ee83ae7b90d3b55e1730a15748e248913a8c69788168f9f010bfa49340ba2f13fa4066f09,0x5cf70a8896baaa2d321e8444719ec4f93928ba75f100210180aac93a59d27c00c1ceee79,0xc711e1a0490383e020bf08d759ba0e3e217d81785f6644edf91fc235cfaf19007c411f5e03c7e5bba5dd325207c85f5d66e837ab4f81d760f90beb9f5e7eee9,0x31c475281240e0f8076e417e6382ba991003c1f8f0b91fbc6401e2bd9890addf972520be809e0ea14a05a003cbb2e813d680e42fa4557c2bcfc1f80ed,0x2542006958001402400995b009800000815bc02cfba00dbcbc58d1d5983cf601cef627828b0decb1488b7bcc1cfe0241600001602000750bf240002dc02a4324018540,0xc1fdd8004c0123e01d04eb90a681505bcf6d9f93cfa702eb99448b61e0d00d73f3a440a8024748d0b5d72eb579f3ad6254e917b6bd5deae4622313c19d7ce9179f3ad42e20278624aee576054a153a864af415,0x183f801c0980247c03c500a82e77b68b565122db78340340a8024748809228e0a879f3ad6254e917b691888c4f0675f3a45e7ceb50b885365772bb02a02b8049147,0x33160594c6ddaeeb90a6ce05d7324173f3a4685aeb975ac4aa7332372314a2628e801013c31071542a1648c764af415,0x17c5445e636fc817249045a514705444aa732462944c51c5c214d16782b8599147,0xba3a7f6ea473dbae429a2fc091bae5cfc0a89c0bae415c2f6920b9f9d23366a16bae5d6b037895200404f0c495d802471542a17511624af415,0x1747403dd48e92182848c6040ae17cc9066cc2f38a3bcf816f12a17f853657600917802b85db147]
def payloads_37 : List (Nat) := [0x307f942977808c0032f539f9efd0f19098120634e9607b3eeded231773d473608113c95bb9ea264e9473f3cf9d76e960510e55cf4e87,0x31b588bc3140065ed76e39fa4271b918a0019d6913c95b8019d3526105449c46233cc,0x636b11776bc315f1ae8206781ec6413a2183027e172e7f8fa47d24f31521833fe27163119c5435a1920de2a00000be20001bd8061d7c3c90ba3aa82b80de,0xcf9e0b00002f3ba280ba07b74244da658ed876c0b5807209c7d04caa05a32c74086e633d04f024420dd4ce860a9ccc1ceef5573fc23c0482f38093aedf80fc09f03a12192e86,0x31b57ee81f271302502e81ee65800f8a8bab6752ff88278c5210615399800001b60180930b49e76fc0785b9dc2b802a,0x19f3c4bc048f8098ec1d40a80b402a00f1d66e8302a0c982dd32289bc8fc04809c7c2815242400f78cbebc09124d79fba0228ce7d759baa00a82f602a0be5d025d92ecba05d76e8175f39f5e7ee80,0x10203c3c08710001b9785f0125074ec079cef13275e3daa23b168785bb7e61406f8630c8dd3600f7ae4911d10eee89d4636256e9d1840c39d36e9a77abda85aa302740bdb1d0211722dba6dd10eee,0x1787bc3e50a0007c041382e2030178ba11d1e054194872265f21e8600150078eb08e33f7a44125174d1620b10e8474d1674b3a05417e015060a31518abac1d08e87,0x307f9428061f014b4194bb762234b41933b0a478eb874c3b360f4e8b746c92dd30edd73f40603de1ef7614badd16e8d,0x636afdd0593b5e04b22d8228c8e3ab16e7e48241ec4f0518bc93de0103a000018c030ea173bac0606600002a39dc2b800c,0xbe2a69003d009bef4bc80dc97a50a216c00f91fc5b5f0a00f1964c4863524d8a300480a206c16c0b6dd025d9a493a064cd04d,0x1a53bf2002613698dc9422d000f98501be47124489d4635df802718580cc0420ba0420b9001e1140078c80066f09,0x18f681e669003d026000037b2f49230bc62d321e8604719ec4f93928ba68b10e7774d16745bc2e718a81c9ceee79,0x307f9428060380e8a00380d1cfd11173f48f250507a925cdd9cfc1f50f781f9d9af47,0x85e013a1260050088026022017503dee9230007cca86653a97b1054dd5504f197c7a4054f4a8c8034813eeed7824e15f80f3b0002c11cee7b6007bcec2a60ed,0x810018ef1474c81c00200032f9b9fa1c2f7f7be00b4682e968dcc73405a33b73d3e4de06f0395bba228db46d73f418ddf003974b39e9cf2f03]
def payloads_38 : List (Nat) := [0x18ad8131e780b29eeb9f9e731b919f0019efc14101b44042d602d01cc0a9cf20d5,0x63880242b63a6681f3320210d11d56e857dbbd7413909a8043aac12119e782812249f0a678040e9d440420693a1455e2af8863d75ebaeab04b3a11d56f00,0x5e1ef0f88000f681f42b01e07222111087583a200e402190eba3df8803c7584719fbd0408a4c19624f03c74444200e433881e40f00e402174793e09f0fc418aba11cf3065,0x85740e6f1477e804272327c8f70211d84f7c03f0d1dd8523c9414bae60a1507e905421b6f3203f01d5ef90440f7cbadd16fd2,0x20400dd01f001407c94a00ba71c1750babb7246132c81906e5ec504f19dd0362e9190750003dd5a3cc785b9dd608000007b9dc01e153,0x80b826604c98082ca7bb3320483fe1e0a33e927be26074066069406df934a504b39dc0840e7,0x812436ef1482ac9fa0ab05576e50a26383470b748fe2db0787d78d0649b04d80ccd3802b10201c9eb5e16039740804801e0fc,0x69051c401b84d81ca0d6958bb724a121a8ff4c2a2ba344019c911e1318d9ab1ec1d113560379789d0211474080cdd10138,0x178780b84ef3019eed0ac6941c88e33d8a080ec889389568f033581e008406137518ab9dc006222,0x103504ce60206a05c459e4eae7e1a501d6479282982c36e182e7e8c23b34096150,0x333e84c8150c040cf7978d4e96c1749c58d4271406006f4359d0834d7b117c4be200084c44d80a80398a93a981bc35a,0x174e3d0dd040cf7978d6696c1741833d880a8e849c58d5a71406006f43580005f18b7bb8dd7005401cc5480000e702a3a981bc35a,0x333e84cbf8dd72ee39d93ae46c42e296839f8666060199cef5efa34d73b99b0cd828b04fbbb1d9d011a2a3d84666804,0x63940b52ed804c0e0fd98ea39edd72ee39d93ae46ca2e2337b9dc012f7d96839f8666060199cef400066c145827ddd8ece808d15000058e004bd84666804,0x174e1778026070017000cbf8e7e758ba500af2137e6c04e68eeb11b5bac46d0e7aa0843f5e52eb1010cd1dd6235675880b5e52f29,0x333e00197fdcf733c1b700b68211558020d42900f29]
def payloads_39 : List (Nat) := [0x174e4dd00485e403801263a905f07ccb15ef105c7b242d9dbf0397790055de510404e4ff80494570090de9cfafaf024493419801e774804a03225e7790145de43659ff05f402435f77901528ae01280c89784bc25e,0x2f2d2f0804c0e00e58ea4942866e9b91245a1dbe1590acbeca2561590acbc480def121b8bc4801f1dc74dc9126560338c68c3e2571dc7d93c48042f120423c486b2f12007c2ca59f2cf,0x40c800d0320028bce0d903200403f20ee1100881cf72309964c3665437a007c13c6d140d91abdf401e7b6755003c72c396,0x606cfe87f1811802708b84cccc86e31d592a3c146d724f8533d880a82dc7550151cef0d0,0x181b421201c0dc008012613342898e0dd2644edf7d78dba49b04d774804a4ca3627c285f46b80129333a044bc25e,0x20107f1810e2d801006b42664a121a8ff45a1dbf244995bbf004e09f019d2201080331a980cdd032cf,0x8041fc616084206f6117099a158dde65f21e923c102292eaa04fbf78726393,0x606c17e005011838108b10105edfc8e7e1bbcc9dcfc37403f4c15fa4fab9303eae1b63bd,0x404254510b84c00aa15a02a80b80aa0467ba0c30fd2e9a1864dfc04221618649e042cb079048c7878031e0934824fd20393b880e64f031e,0x40c600d85f8090ade01c036807005c0f10474cc9d4401b02145cdf930330483b68018096a3339f0018f8903039f06b435a8f439f1e00f0073bc341d5c0967574f3ca8054095f4af9d5c15c780528a1a10d0,0x952282535181805d402c2208a648c265930d9950e1a752eda015030e3bd04f0ae054c1daf3b0a9803c72c396,0x952e8250309a880ba65b3321bec7564a809076d003012c3c00063c14a810c995f039c0850d0,0x953a82503007b805809332da144c7070132276fc8fe66c3860090079d771e107e03b5e7e01e07083f203225e,0x18180084aa31549a8846265b25090d47fa2d0edf98545746fb23809c03b406d27601cbbb9eb6078784ce79d112cf,0x202729e0084aa915407b805805d32da158e0e65f21e923c719efb2048f03ad0042e87111000c726393,0x12ab81cc0b005e81803d00d40580bd8160068e7e1c1cc9dcfc38003f48f262204e8b58139e8e04b0a8012c77a3bd]
def payloads_40 : List (Nat) := [0x808401a00908917a8bda5f301717f0bff43599e0e3c05b1b91c600187130fd57dbe4c0073ea,0x174e0d8cae53ed741018d1a00636c4bcc011a3816c307a5cf8f4b7513eddd5600f755c6463223998c88108732ecb765800c018348006039de0000c5854a368cceae7c4818279d1e87570391614225,0x6136f42741407de8b2c302a0a15d010a1762cb78a932de9524a905652a46c60aca5482b29524bc8cc001e070bb4d61a01e028bae9f961929c9515961a25e,0x1a033d45d0501f7a281a6152e807973b165bc54996f014419806906603e49120cc0300d8c1980e124483321beee9774807a09b0eb75d0145d74015a2b3a01dd2ee900f003c03c25e,0x30217a139ec02aeb37f001a450ae807973b1402a807403864900e0511b48054570ec71b4b63ca1a3690c9021d00eed300abb4cbb8ed300f1ee403c0519c900781f8e802ee177003c0699c95158f7225e,0xbf0e0b0f227a880a8c5911974300a9f700db7ff049869d0f2756ca6df9a0db0030175fd6e7a8154aa1d0c05d77b0499ded1de01cba19e0602a0933bd824d123015420c324ef60303bd82a711b7433c0e23711b77b003c5b2396,0x174e0120aeb3ed00618be0c006397ecb523074678f18272214f53031cb841b11ce946b9f003711e00600e679c00c0cf447a23d0660063d942eeeae7c4818279d1e8757039c0180e7757036046e225,0x1a033d4403c63200abacc0f04897f03f59fbf218938c9a26c609c1dbc15076e0997e6c785d0001575d3ebc072e80781c78692f4979050079f961929c900781f8e80781cdaa72401e07e515863025e,0x178980b9e580d831a99ca1dcf8e05599c843f29c7fd8e49d4e00387ebac4096006025bac476000620e39e8ce41fe313bafcc4eee2313bfad620e7a06c14d9620141,0x30e706c17d9d2000331c4e55ffa35d016bf340420f674d0d74012fa206c0f5c53a29d06c0f09d2c0219da4739f1c00674394e5d0f43f,0x30e77413a4013263b0630aa454c3981548318736675016cd6c74202d0633a5873ce96938000dd2c0c602580b40966750540f0c5520c657945c5df03ad815031845c19b04c866e53619b94d866e4e0d92,0x1873bac802020131f39f82ac3a4136bae5df0eb977c00d805a03677c0f6850a0a80ab087dcfc04810fbbe076702a73f07984021e601688043cc02d100879a4e0d95,0xbf0e920e9000199068e10e17bf8cb658420104c8fb23e2e887bf8cb465a02d100826482c02d85c03fc65a0ff02403fc1323c207f801813240d01683fe820e79,0xbf0e0b0f2231199122320271dc836c0ba3bf0f1809dffc1e00f002707de0481d53a7476c422016bab5ece41f016c00c0bb05473d40a80ba3bc015012005409c1e100a81aa09920680a81b02d9,0x5d385cf2e93c35fb2003323c765efd0f18e0cdb47d809901681221700c019083000903d706041526d80c075a3b20a72003,0x2e9c2bc15edf2a62632541806252fd825816878a3121e74d487a83661e40f2c15601b7df0fbe214f531894b847250548410f440180481ebc3fa3a004820980301b0237]
def payloads_41 : List (Nat) := [0x680c62932680564f40271f18fee0ea0997d08f8205e3e90b700f07ba02d90c0e79ecf02f9b18fbe39afbe01e107c05a0151f300780783ec00f035409001e04c905a6d4318,0x2f277ca8084ca731a084434821131a7c5c2dc49e3fe1fccc6a8f40ab12785580783c38aa801849e00698c093c04346f193ba6a8ded98,0xbc9decce9001b1959f3e0271f93af1d34f367c5809e6e64010c345a217747907b400e2b13731b78f201b0e9d016befe91eb13,0xcbe9fb200332cc138b40e8f74d3ad00604049f5d1e9d3549fa3cbfde2b0e7a92dcc62440b16,0x6670f66a2c00d8cb806f1fa809c7f624c037901c30c06f0168f7405a3a101383600de36f1e5836076c422016befe91eb13,0x30f995d440c00665f0180fe006040a0e4009c7f63a70180e907c0398801c96c79c0061dcc3f5d90b16,0x334c04bc0d4254097017040c3860033314cf07cc22e01087f9cfc3d10ff0ef045d040,0x2f738d3812cccae7e20210280ea40120381d5cfc3e91cd8ffa4c32611ea015c77e0577f2c1e8096d9b,0x67040d37f5520815e1c600199a28e0ffd19688048330b807f8cb41fe41307f90401ff040,0x18a1800cc40e7e870b9f9d0209f802109400d4477948356080141,0x1796c27df3e02721581bc042f36001cdcc85c1868b400b41f202d1533a7438a0e401087140de1c52140715d3a02d784c126656f09,0x18a1800cc34e7e87db9f886209903040100c00060304f301ab449,0xcbe9fb200330ec138b411d775a00c08693eb7adba6a93e2a674eb9e804300392dcc61f27449,0x3143844b9fa1f6e7e7e9be95cfcfa57e9b9e6423040,0x613604997485c420417d019c3440a819875f39f65da17d120051048024002a0901d5efb9009499887aeaf8e99359de4fca26cbbc807201201cb9f5b3c3b7024463dff85377fa0900024b1973ebcfd63225e,0xbcb5d80037974a2e0ce44370d9a2e071b43374dc890480294120132c48017d120045c066da1895ba6dff243a7893a6e21348a884bc4a2ba08478944267f86780e294dca6e86d33c0360cf00d858f99e0a4a67880a99e0066b1c74dbcfd63830f]
def payloads_42 : List (Nat) := [0x5d3805b02dbb0267ef800b8bcbddc643a823c79c87a0547ef0f001b03927d2ba9a258da4,0x6042049974ce4c1f2033868821c33017d0bebd901f22400a209004801681204f662085c1009484a2085c173e80f1de4fca26e515dde403900900e5cfab221db812231f10d7fa0900024b2273e838402425e,0xd019f0305f01e00ce1a2f7801e03cdec81e019b005466c3360b40cd9de40157c1b9de7b203c77944109dd3fe0123bc83c001228c39f457106a00a8ae1ff867b7fa0cd8024b250090ae164a25e,0x1796bd99d20f817cf8210367126a19ba6ddea0ba19b0a5066c06f19b078066c093019b69ddf8f12037bfe5ff3109895c771e244a978944267f867e0e299eccf636f33f0dbccfc36f03799f8a4a67e80a99f8066b280198dbd65030f,0x1789ccfdf00e7e77182101a4e7e220009233c00923eb9f88fa06023e83908fae77,0xbdce91a17e79439f888c45004210a5cfc443012408e50400923eb9f88fa08423e82108faecd,0x1810c53408cf811384dba58a2700cc52aa9664560a211588ac16822b00480a33d973bb9f5d5efca26fbbca2084f19ff0091de510428f39f5b5aeb38c7bb48198daa7fa1158024b2b00900e565625e,0x2f2d7b3000408cf81226a18404e1b32268e36866e9b912115852845626591581f245604980cdeb91097893fe6212e9b01b3c4a2ba08478912c9e25488010cff0be81c52fa0391b605f401397d01b0b1f2fa1494be90152fa3c4a91230f,0x64c900f7590042112eb9771cec9d7245217119bc13eeec00019ec00048c260b9fc70e0b4a2a19bdcee0097becb41cfc3330300cce77af61199abf800066c,0x33e7807801dd9e602745033de5e45ba5b05d060c09f85cb9fe3e91f400014dc0012798a90c19ec40547424e2c72b38a030037a1ad0c906f15000005f1,0xc39dea2f227a880851a10fb76f808413edb6069057c012f6104e0181b6615c007854dd031918c8c64401e399007bdfa87c5f72fb97dcbee5f707697dc732003,0xc39c1b05f97483d4672b0e11aebc2cdda5fa93b8d7401210803d83600c029d0ae003c2a6e81376ced1fd6feba23bdf8450e872fbb9e688543f,0x326d2bf3b11ea2e907a882340f6000376c67df9c0ea02145cdf9303304b024012c0630bb806cab05587534661cf30420303eb1d56fde8be05dc01900603039e600c0e400623951ca8e5,0xba39d640fa7623a09f020c64740318dd507396c41cc0a90731b008706c1073007c1cc6c038a1b00d800003601b049a64d2ed0740c9a64d2ed040545e418c18088e0d8030036088e0002336ed00cdbb41b785eb1b00d806c06811b014406c0db9,0x1a473b0005d0e48398aa60e617175f3b400a807e10e01fa0e600f839d2d5d8480176149a64d2ed003f23ad014453768114c18c1800123b408a645302a114c0fc45303f00908a603f0630a820e62a00cdbb405402a01f68a800fc2a08c20a826eeb2e,0xbc9dd8002e87204c818c1710b884c85522a9154cbb80e413203911900e400f03904ca33405475800023350c00ab01c839013247445e4264b310c044700a818003906000e511c0000c54f9c19b153066c1323150cd8a983363983e8866cc9c19b039066c0e43150cd800c0e4dbf]
def payloads_43 : List (Nat) := [0x1a113b121c80c6154c66c0a8132154bb4233600f14d0870534ed014d05c453544ea273b41d0229a013ceba89d44e839a3a018c180405202a0e61713108a6a75c47314d092633619b0c93b42336b3459a0a6a75c59714d22ec534dc2,0x19f284e5d04f9906305c5d7c07e23381f818d4b5761140dd84b3722983188a6f5222981f88a607e012114c07e1ef1500e6c18c2a01f68a800fc2a08c20a826eeb2e,0x4002208054861c15204c897d16439220e0b885c48bc4647a93afa5dd13717d05a071416801205a1d7c00f816baec73cfd379fbcfde16dc5,0xd211f9e0e8069c8881d00d695888708c221c15484c88c81170990aa443846708bcf802640930990aa44392b0007945401e11417e8a982282fd1530bf474219217e83845fa00f08a0bf401edc8,0x2e9c0799605d88eb2898806c36643859d11944db04b23283cc7f80549b48151d56e85850003df6e4b87db83cc0844eb886457c6ccfef00d875c3aefef0214d95fde000046c78c0363787db87986907ec7dbc0ce944dcb,0xc071d88eb2898bae6758eb99b106cc50b06475c86d8366f160db003e80026d0db02128001b378b4191d021b601e06d8a690cd73f06ce19a1d7866d0003661b61b63df1ef81e63e29f168006840db081036cdce,0x65f402e75944c5f1015607980c04db3ac02a00c217cfc4007bf11d1f21d013c421d60e818843f121101c83c02ce83ae1d73c005583ae0300eb8ff03ae0720eb81c80781d70000708f9c1e60ab079801226d0f305583cc3a40180798c9c1e603907980e43150f3000c0e4dd1,0x5ee6ec009cbf91f32e7e85f3b09d73044042411099a07e4758a2e89f44f0240f3c0fc3cf03f049879e03f00491ddcfc4771f691dc0fc4778c211de6eedd4,0xcf94272e827ccb9fa17c07e888bae40fc46a76102120884cd7610a2e89f44f0240f3c0fc3cf03f049879e03f00491ddcfc4771f691dc0fc4778c211de6ee3cf,0x61f32ba741019c2c0e8a0e11680384ea190ec87643a3d52130f5484c3d521301c884c0721ea90980422100109f4442064e10801c8420072108000c0e4dd7,0x5ee6f480ae8575f326f676e80923dd1ee37b4110dec00976101f8048ec22149be4dec6f921490a4df207e37c81f88526f99bb4304dec10e1f684380fc10e8c2043a6eedda,0xcbe805d0e479b00f004e2a91548aa65d9108884442233402475800023340307e20085d60e9d2131099d3a4260121098048426039109a2104260003774f9c210013884006c2a9108009c4203a73e88840c9c21003908400e4315108000c0e4426,0x1a138210552228154bda8cea2280000aa404208400c0210030675054038410854996f3cfc95a4ad07692b495a22832b8210cae05432bc2cccae00096f00e433622801c866de7e19b070803c33666025692b407219b,0x5d383632c23a65f3c27a752023558a19e6f1bcc011a32d791ccee7e126a04b0235ed6ebb04b0091d033f002a3c8c084fce8b9bf2606720c9060fce418eff1f9800241917c782d2521fcf05073bc001c8de0,0x2e9c7413c39d8007c7ca0b1cdd50d5163c355db06fc37e0b1c58f4ab76c3b6004800037e034858e018a300b583c60f9286090058e2c71203a841f250f1203a85cee240007c47058e180750860205a1800000600480180061d2ac1862c706197ade76ed80618384bd602a0618900186180,0x184d80b9f282c73753af858f0430001bf01a42c700c51863e8470289090058e2408998901d76e7712012b62382c70c001522390b30c014dc13818075d8eaa2665eb01c8384bd666001c8900072180]
def payloads_44 : List (Nat) := [0x5f860242f842f1f284733753d4a3ce2fa04f9bf01a54607db039c0a8fa028abb7c048e810a9ba045f418075086022390b30c0003c12c0991d6ce30bd6f0b001bc2c30000f,0x302c01ec4bdf28126797ba7671a00980880e41f8ebb74e890208e2400753aec4800397be854dff0ebb1d83e965f20ed77f89001c8e77,0x2fc378740ac0f8f9402ecd88b8205d84782702ac6ff37fbab5e92f84024078004e6ff06907800781e00f18780078336756bd2466c1e001e0cd9e92e7719b003dfde05d7f7bfbc1d400f0eb80003ae3360eb857c24c1e002ec328fd90ca0930d382be0c38ef057c66cfef,0x17e1c0ade4c05d0d9855809005d847855804e6ff06907809d01e0054055866d22a0f00cd816922a3e13fbc0bafef7f783a801e1d733dbfbc2be34e0f0017469c15f1a7057c07234e2ee057c66cfef,0x17e1c0ae7e605d9b109300bb08f17d027cdfe0d202e963a02203c27581200a8e81756c4dc2a600f004bfbc0ba1d77a4875c01e1d7007857c4323b302e86481c27ec785800de161d7,0x2fc37cf0431d4923074ebbb416880d78b07809dd49374e8cd81a522a0f0146066c02476d054dff130902e85965f20ed77f8cd81c8e77,0x2fc3a480005f008ee797808427138d004c0441f24f1a49ba688ad04722b03a81f251e22b0091efa1537fc4fde5f20ed77f91581c8e77,0xbf0dcf723b02e944e1aaeb80f18002304b3d19c9a1cd0ef04847acf61aa0548c13b603c60a80f182a013252415f3ab457cea115f460813252a8c13ed262717a0000625f681e3090078c0ba1200f1848230412001546082404b60f18480030de6,0xbf0dd0523b06d97a1d5481086a836c0300db00c17a03c60db6f788f447a8102d91704090dec86a8151eaaed811e88f5ddaf5515620410202ac7508ab1eaa24c2968ab001ef6276d036c054f559544aa01c2e8606d95300545df06d80a8000de9,0xc9b4b0ee9991d93200f60000dcc67c3e40909c6806de921f20123b61d42e810f9479dd420482938109e920420f90272010e81a52ba11db44c806c0121f4b0420154be41ce0e40210001680b40,0xbc4c07af0e7413e52727031012036c10e05d04cbe840480878838be83962c4162021c02a1e00f00c001f2ed807c80e5cee30007cd24c1f2fa007cbc2c10f13717d004a8b430004e00481f2e77909003c0240c37d0ce31e7e1530708ac9e160fc007830de16444,0xbc9dd3323b0dcc0e00f68ee03d86e6070e8475c3f45fa3038740c3b671a24f7a4a6dc078ea181c40e1d02e9d28b3d24a2c2fa01e145a33d03881c00a801ef55013be965f25fa0721458000df2,0xbcb5d334907ca057c0ba02701e057c71b0ad013836c2be03c04c809c2b2fd185bb9dc04e1598c5c62c2be06f0f0055882f08d2383b7c2bef0b07cba0404e1b98ee39ddeb815f9b5ba6c01e0330af830e6b2f4a06dcd641023b60c902041c2081740820427000f0afba8001eb43,0xbc9e4fd23b1e9017404e1291e946647a51070138631fa2e9d750809c3192d696b0f4806003c0ab2208078f5280f01c801ee9d7580f487a407277381c80001b97423b687a504f01380a80c00db015009c0543b91e900a87a402a1e90c540542221e900a8000df5,0xcf9606807c7f23ca00ba12688398d83b4429214bc1211e63627a3d4807853303f3ab40fc03c29801fa0472eb766857c2403bf02e84802be1200af87bc2401500af8480030df8,0x2f1301ec0ade840150b885f4e0402419e3c080a8285821ba0c0a816e01e05b82dd2ca00a8af857c05415f05b807216e0b7009216a06c75081b031205475405ba3d801275081b02dc08aa2e02282dc16e04512d82dceac0b705b811401e0b702282dcdfb]
def payloads_45 : List (Nat) := [0x5e4ee99815bc98673097289893ca2709784bbaf896602419e3ae067209f19c827e12ef3e1fc80007f20001fc8fe467309715f12ccd0e24f1458090d4a3f90ab0fe47f21897da4c4e2f40007da425e12e41d0258fe46123f91278c247f23091fc8fe46123271fc8c24030dfe,0xbcb5d3302b01bba91f3ef6a0378cf096670208b815096633c75e021030c0270c3009e23af3e0c3009e23a2be19e0af80de2be965045c30c15688e92cc6733a625982e80df37c05d061894c0ba0198264a480ba88ece9496c4b60c34e9674a06f9d297f623a5fd03c447674ae01,0x5e4f27e815bc99f10171a438cf067833c02a3a3c0a81c800007203904b3381009057c4b319e00900610430e405583901c82598ce431218925980903120300c481503121c801206261741890e4483a41c04b907483839003020ec83839120e001c838390e04,0x174e3a0a0573f373f410dd9c054000144c0f6018000006000001825b0210d0f4b423cbaf80730b3989bae031317a29bbed1dacf24792000dd16fb4,0x1a13b9f9d7cece02a00000a802197292d81082be73f3aec57c03905a0af895aeb889b0001cff0f17921981d16e7f,0xc26dd04f4280fbacc0420542d93af9d6704375f40bc0a24e202885b80a22ac02a0ab055805415601440722ac007c99568c012750be140a8f19028c84a69f355028cd54a993552efcd54a980e17404d54a98e07,0xc3e625e3610a5819c2c027d13e809c2e30437cb009c0492ee74d01c9d54eda743bb20000e0a,0x2f73741429cb653de02a3b74b6504303a82123dc07501f96c807e45002a00926ec02474c00926ed10f2d9443e21e1ef74681d621ee0d,0xc26de4c8132f43a110270437b1177d026018a3097a015002711ea04e5dc03911e803c13efde29bb9ddf273ca,0x1a138870552eaa10e3af9d545df10e00628c31f40138ab04382ac75d8ab1d762ac256ba11db4e797641981cf2e77,0x1796c65406eea410e087004e47c10e0aa603ce9d15488708fe11701380d855202110e01bc49808408b86185582a9156087055824c1260ab022f157156045dd02e9d77e3d704390c686312bdd36e9d019d2580f002773cc30e52624c861c30c2280e17773db00f1489,0xd09dcfceaa7673aa8bbf2e525b02106794b42413af80730b37b13b69f273ca,0x32649fdc6f5d7214d079809c24607b00492d8150494091bae5cfc0a89c0bae415c1a1a15123a482e7e74883cc98204585d011685aeb975ad05606f12a,0x2f779fc928024649d091926815c1a1057124648248b022cd988ed14779f02de06f12a,0x1810bf65ea2e9a743bc921f6f0b07e44de08519840b4661f2660030018001da60073c9800c00e79,0x5d385d52ec3c35fb2f518ec800c444e79878c3866da0fc04c803c0900997530c863308168213a99efc600743bb200c0003]
def payloads_46 : List (Nat) := [0x19369629ea20070a7001dfb2f510469fbc33ce167980234642f239f849a86cc3668213a9844ab49109ccec11aace0468d222e6348709bdac69004204b0d2247aea61470181cee28e91ec5f1e0b00603039e4018f897828d21d4ce10,0x6042f2626401edd091367553ae226e0fc89bbd881ceeda192482dfa70421ad4109d02e77,0x1981806ca26024000144c0f6ea176700000304b62519a1c0360f301202d205aea17da45ea2f467b7da45e811a1e91e2806c3d208d01c87a400608d0f482343d2fb4,0x60393f400d944c04809f28981ec03058e73fbd49d9c0e773f9298d0e01b04c809013902d7a94c4e2f517a05402c415138379f02c40060a805882a0162fb4,0x1936973245d0107424af2578e7f7553b389520d200d83a80484ee816ba85ff00e78cf4c240361658210d680c112c,0x64da5c97a18084bd00902fd39dc8a00182f401edd544507a900001cf16f01088f48a024c012027047a00f7a93e19db534a74d00324ee00c7c58032694e77,0x64da5c6786bc98b7c07b0000889cef1367553ae004304701213c605aea17fc039defb3f78210d680c112c,0x174e3d440485969f68234fde096048025a4d4096046867833cec10468211e4733b7e73f39ed6eab8b9baae06723d14748f62f93cf7c4c019e0afb5,0x5d38e8201216664684b5081012097728e024006c2fa0f3012072c0480510120055f6c0f9012027205ae777a93ed80a915f02440201f300874081080a804278cbc6669e024817499887b34f04b3ef812c50d7b58d8c1cf494159007812c2b215940cc12cad1,0x64520242ce3a95e840f308107c812128e0f9006e1193907db021df6d2ec09a81081e6eab7aed295e3321278c87c80241f27df07c8a1a1f204b07c81cf1731590ac83e42b20f901083e4012,0x1855025cad459f9f6ca3dda819e70fbcc209704b742b9fe096e8582b518dda808d56d4581d0b1731bc387012c3789ddba147ec00000d8fd87ed3bb9ddbd95ecaf65a4a0031c32e79782bc142eead7,0x2e8e75903e80485a29fa4a62020ed40001669cef1367673b39dc7136046834a2c11da04380906c0ea17553df62852e88211442390add,0x61541212c69695d4a1727524a3dd0a0f35a60d1503304b825ba15cff04b825ce740a946376a3f39d0a042079821df9315f0750bd1d0a2f40003a145e82f40750bd1e922f48a1039dd0a08d3451fc8a9e08d3f93f381d4ae0,0x691c0242d448ba51eed411d00903b402403ac4da08aece7a91fedd7008d214c581da8048012021c04807e7a93b3650401873bb9fe0e30239c1bb501632e894b07bc16204e046ca5a8c47f8,0x61540fa01216ade8729800d818e3b4357750bb380487fb75c02348531608ed021e5d902374c408e2852e804682111a6381046a34de46ecd,0x5e4e0242d8bd0e27207b2df01ede38f1c777b9dde38e847674bd9ec4eb8a5303c208e02401e10e0a2c02421c467a5ec00c212bb04624fa58210c9e390ae3]
def payloads_47 : List (Nat) := [0xbcb4b205b484f8234036135079823471a0f0878024c958e770780565e6008d037824c9460f025dd0ca21c08d25f528c5280427e704d69492e78af824c1e009077e03c006608d74d90ea6d6527019ca680cc428780018c0cc3c80330f2e3d608d08a01980f11eb791819811aae6,0x5e4e0242dbbc35e4c0f000dcad41e02f10000631e38f620c63a10048030750baaa3ce0f025dbd741e12d609a8ff00491070393d480000907fc3b6833cf0518947a00c600c189003079d4500cf0c561fc19e73e5140000ae9,0xbc9c0485ba7a1c4e42520f0178ba10048357750b9ddf6d4a60780f541e64389c810e05f402421c0241db52f68f43b046250560cf06791ac3270cf235a0ace77,0x34222c996f5e8601b7113a14cb4f1c742b9dc1e065a798412e097216000443a42c01b021023517ce85079821c80a29a25a85c653024900016f8492e8512489242e22492640925ede00c0bbc50811a5973faa2ec11a7f5046818c11aaec,0x17b98090b810a700d84a40481da01201d5d9cf5201212f885336901213d004807e7a93b3604702304682c47a938304687bc16204e046ca5a8c47f8,0x5d38e8273dc8d002b08d0ab05f42fae8307c931c1320f904c84082fa05400a85f40a809900781502dd2ca00acb2813203915f003c57c05415f05f407949907c83cc2fa17d7d0826402417d02a3e8457c4838f880540d2483241bf589060e104c80789060542418af8906099,0x198180541e615601382640f615602a005498828504c803c50a4b60ab0af9e2d22a3e14b282ac04800a83cc1324e504c80001e6054965120c50a09900a8a149060e114297709062852418a14906285,0x2f13009801de84015094855804f46c05a2035e2c15602a00550380a801c83f00720180ab0af8168f1601c8af807215685a81b013209c03642e80d809929501b015008a0540054114f3e04503b415008a054022815006c,0xc26de4c015773809e2ae0150a813342a105c85f005499a05404cc2d9e160fc0078025e162fa0a2005428803c27585100000480a23a040d227c1ed00543240e179f800de7eedf,0x6136ec97a13acdd660f926801a410817d0bec0bc0a336e01201440d2ea1028803e03e24c15601a455805101c8ab001e2ac0120ab1d6606997608f40a2024932cbb05585a975996a40a25a92d4bb80b520e10288078b520512d48ab0b52051,0x5e260138723e58270e9a04200260b6e9a0423da80720fc01cc4145580210420ab00722ac01c8084024084009093013907812614b66240217d780e609a0ed7d7baee3c2012,0x6042f267cb0889d341c2004ba85f2c1c2750c4dc1f800f01b3c2c1a4eed97a8001ddae8101082f404219205ebcfc17a003070cd3a69c0bd,0x32298d44e4c6001cb012014410e01507c80f211aea176383e41e7107043c41e948087755bd742fa012043b9f62085c178c8c00600012061bb9c18608779d8c001f901207c92241862b20618108186012,0xc072350015817c07c042f0207c83cdebc0f928004080f610203dc9a212410209484082dc0510db005436c10207c86d801e1b60b886d9ebc0159840048204f5e1b64c2036c68493401442040390810078d086840289b60d0805134206d8204e25,0x17473ac81f50a3024be0402a1cb82fbb95fb4e2b7814f502fa4ca7814f50078b467a701508f2ee50348d81dca00f7728d8071436013839f5f94ec783c3b1c02523600f3a0cd026810349638d022b23408d80d02e28,0x18550486350ee5028c901032f027814e100720b47814e120b90be7a73aeddcae81741bb7c4e01447728049dcaec70a20bd0090144007821c01f23607e3a0c1c2f3f406bcfde16e2e]
def payloads_48 : List (Nat) := [0x691cec07413d09dca05177284a5fb40757814f51d02f029ea05f49890be74181500d207e7a73a05dcb4b503f09c00d8e830363f28880e837543b1c0d803f8f63b1e16a08a772822803ce8375607be3de1508f7c7bc3de4aa,0x18550486350ee5028c900108e8307c931e17cee503481f9d074b503f4625e9c012224bb961441980240151d8e07e91b03f1d0668a3454b0cd1406934501f8d14069,0x2f278d4072e072102138040839609f0e5827e072ea18eebb804e024f0be855839703902a04b02fa05113805f40481cb81c803c2585161381458a2c2fa28b004a4ca27000905f407907817d474e07303900f003cbdd27a1380144bdc5ee02897e8bdc2b22f71458bdce31,0x5e5b27f87201a402a0f901e01a40a31dd818c55dd771dd770455c0d206f04c85582580f91260931d7728893d8265dbeedf096072e20928803487801f308d9b585f401e0f9007d25817a0f9774845017a03c05e8f743240bd79f82f42700e19a7045269ce34,0x1793c6a025801595aca223bb031a363a063baee0a3600f006017d0ab3acc0a8ee702a04b01f20720123a04258eb001e3ac00a8072096072dcfa12c0be804a3a6ee783c3b9c0243157d780f003c4319aa00f003c3e09aa0c566a82229aa4d5062ae37,0x5e5b1a803480541f203c034c07c1f24d075b03e42ad28893d85f4258eb0034bac08bc072096072e11a0122264a224f60f9846cdac2fb08d03952580a20f977484524f44891f184500a2f6c02881e022805108a01c8228051,0x1a1146a002a05174180267a80f9269bada0eb23602a120a51123600781a4534e8314d05c45340150e5bf2a312ee5851092496a1717638a69dcafcb0c948d8b2e5970289bc0b2e0512cb8a68b2ee3a,0x17b9c0d214e01509480f0a0c02403abc082fa4cd85f00f00fc01503f11a80fc05403f05f616a06c22180f09e806c01fc7b007853003647bc7d201504507be3de1508f7c7bc3de4aa,0x6452ea57a14e4c13809f04e008410f37d05a441c10e4f4012529010e042a52474e8b4f1904e004818609c1f7830c10ef3b04e03b41862b20618108186012,0x5ee6fe4853bae5dba23a09488e91d6edd73f08e810823a03f42484750b1858c0ec72003f11d0e404750b19e8cf447e110f9490fc0474e3d,0x33037f486ce4ec1b336c481c0def6a01e13f41e60a804206d9e2d22a3e100f036c0270d981be6c44f70d980001e73620db09b41923f203783266c00c92ee4e1e70f387,0x1796b9ee13efe97f4bfa44db2761368e35e6c47c90381bded4ee7381061836c26d0db3fa436d26b0db003c1f21b6230bcd83672077f480f1dce03309a90ddd3a1b67b5032404e0c921589b41920270648fd40de0c904204501920789c3bda8193387,0x1981c76ca26027000144cdb002719e00c025253409481eca684b60138cf00600f309482d025200f849009c6d80301b64ad46d80000948db025236c19e0810b4003096000e44080030e14b0258036c,0xbc9dcf6f0d793476e3b71db19e009c00033c1788cf067817101842482520210b8cfac07802719e16822f015695e81ca124e9d1b60db1d3a36c0180db256a36c00004a46d80271b64800408027102168067820401388107f00309600c544080030e14b0258036c,0xbcb1cf600107d3c367e60300c6166813e030828c144318030178cb8e082eaa77b8151deeaaa03480906c01c296b3bdc0e4ef78838000b34eaa7ef3a3ca2003028800240605100181441dee510a4294403845100e11440000e40,0x2e8e7873a4a13e02109c3ef00de07b05a2035e2ce9a07c9400252039037bda80421b601082d1e2c0f90db04a6836000037d06c36d13201c80841da06f7cb3a6836ceec]
def payloads_49 : List (Nat) := [0x5e59002090bc342e4ea4971c5e00604fa77b80863aef88871206503205477b8151deee4603481c801e1c27583a3c0e50881abad305e82f49690bd1d1e2f40003a3c5e813517a0f487a42f4747953c06054f00480c0a9e0302a7bbdca9e222018153c38454f0e1153c384e43,0x2e8e0949569d2522e0108889f791d703d80c0252fd295abe58061092094ba68252500094803c06003c849506c000030a0dc4c8072021a42be59d34eec,0xbcb20040349174b8e3ae03003dbbdc0431d797180c20a212977bcf780a8e8f02a421c04807e0e101d4384ef70393bdddce0541abc65e5a403f747c9c9ceee8f74c009007e3d201fba3c09d4b0025d2c2960ef7027000dd1ee8d9434a18384402,0x1793c03dd2008b00b415cdb0eb903dc869d728e205a150deb654393e150cde609f92c1bcc510e7e144434e1a6e7e1ec0025cf20091ec3ae47b13ba2d316980f67fe,0x19810a2c012eec14581edefaeb89cf00d813eed576f8564bf4e770acbf79efef2976abdfdefee77,0x32fa7930a2c012eec1458a2ddd800011145bdd08eb874e834806ce9d776bd2617c18c2fd39ddf4ceda743bca5d0f3ca,0x33021279bc00f609f127bbb1efaeb874e834a8f00d212783aa20e65a2fd39dccb4fde7b0bd85e533097b0893c2cb12c,0x6604027004809c2520271548000444f62400940c0a939e76aba21dbf16f7553b6a4413ca,0x33020379bc20b606f136821215b207037bdaa73ced574401bde1602704f932c00002726581bc9964b8265ba05efee7976aba21efef7f,0x198100c0de00278288cf02520001113d8806081c0543cda8f033c01245e217d16f7553b6a4413ca,0x5e5b234034802404e0b4034814404e0510349418e0402775801a40e40f9039119004e09f8ee39ddeb806901992ec066e9d019d2580f002778d430e5263fb861c30e187489,0x181608461780010e63a28516f2f013c11c9ac0540c63df6440e77,0xbc9c00e21185e0004398e8a7d300003180001ab809c318fa67d300006ae5090123a75f4c0721ab85582fab310c63f784503270138631f4ce791ab8c9c4503271140c9c000e49,0x10008da82de00a74c8d9c6c816f0083ca1cfce79a323a21cfcfd37673b39d0f040,0x19a6025e06a12a04b80b82061c309f84fdcfd0fb73f3f4df4ae7e7d2bf4dd0eec8,0x1a2987780140d00098341fb21540aa39f9dc6e8173f3a05fbceb973f3a99d02e77]
def payloads_50 : List (Nat) := [0x5e273f373f39de8c808406939f89b20547ef3b5a1e2e77,0x434400d060802818212a060ccfc08c13f09fb9f9dc602106939f89be17176d3ae5cfd12c,0x2e8e1b80029d3204f1b6813c02139173f05580a9464740b9f9d02ece7673b5a1e2e7f,0x2f7303a957614eeb903a84a5dba1299efb9f80ea0848f742485170b18588a2c51639001f84a4720126858cf467a23f0887ca4a524390,0x5d1c2620053a6420602e081804039e1cf73f3a6a8c8e9a73f13880a9023811cc15e8eecd,0x18d0429c3b5094145893c5161da84a015014a50903a876a12807e05290a449e28b0beacddf56ecd988c25212804e02581d46123fe1278c2569e3095a78c24030e4c,0xccf656cf997cfbda80defb328311fc0a80a58f747b80de07e04200f00fc467052876817403f05282e80de0ba04212f817403c29982e81081ef08710b9fa4075087100421c407037843810810e7b50438108e4f,0x31a0853be2025305103a84a5dba054052941804807e05281d4048030773815014b197052942694044601200fc07803f0e107bc09c434027012c0ea04e20201388154b09434a18384402,0x605812785e3e5024cf2f013c11dd76eda75d9071f4b12c,0x5d3810c0098431fb21690b4c8c004e0d278b146c048fde98481742cb12c,0xba71fd403799f811a5468ee797808608e5210123b6a7ef12c,0xc0b00f8007093d2b9f29393818809010e05d773809010e5300120c0058808701e0c001f203973b8c0292650f8e9d1686000122e08001e320c3024107c18608706192241862b20618c00186444,0x5e5b2229ce4a8c2be05d013857c71b01e06d857ca66524a38b9dc04e2948c5857c078417286144a2120007ae057c066527019857e6b20db9ac820484415f040857c10215f08a02042beb43,0x63941300200568080fd901101546187e974d0c326fe02110b0c324f0216583c82463c3c018f049863c00306a800c618ebb8f000d807231e,0x1816053a178e8a0008850108f2f070c11de7eebb010be96258eda,0x1749bc440120c4a290084aa80210068024aae0a8010954401e00d826153801efb2a28bf1ca960002a4000000600d01cc9dca8a00378c03841db40500480728bc021078c2068bce880108072102e790109940072016]
def payloads_51 : List (Nat) := [0x605059303d8090b74fb62d5beda5d859006916341e60242ce3ed9d430ba73b816e1740001e00120af056a2868090b2d0c9012057276a024112c001e2b1a9767be1de2afba0123d35e9b335,0x5e9e5bd03d96dc0485a82e00090b680d22d29604b320242d88000b450ba8b28000b0e0001e015d4af659f28696282b85842b915f844b0002b48089fc45668d2958c002024003970c049335,0xba78062e7882bbaa80272e5009978648a0242f2003c02609f08f4d9c0001819b3cd9ddaef622f3cd9de305de7d7018029c003009bc680001d2109811a2a000001145400005db7b14d400000228a8084c0c2213003c00004207000c01c1f74fba01c81c286ce7702a180a00100e0ae0874006f8776e39dc0485ae,0x5d3ceb78ab3ff658462904cc4042ca62606c188c6480037d71989d6864775a190400666875a18e28840220018088006f9c7ad450400e0d57ad3e72364001,0xbd3e2acffd96118c81331010b298bc1b062c1923e2c2c6eb4004c812409204a210089cf2f9c7ad450400e0d57ad3e72365141,0x30288ab1964cbefbc33282a0cac65c7de18f8c9a63b329bef02ca64a31a991064802102a985c00661130a000cc1c0d5304182c006605,0x404268c0049accde46f538f9c88e9874f0019e09cfce79001c3a1cfc671016c6e4cdc006335801a8212b7,0x26923478498d726fb37f0270e3800f3970000eb01263b848c265930d99519f6752eda82799ae81b330,0x134c1a54d7e6c20121b7404870d3929cc400075b3b69dce6646748eac950120eda78299ba49f148,0x4d3c69b3629b20dae6da3809c4001e7343a91d78072776a144c70cef32276fc8fe66c67d98919c649b252,0x10139a0c0426a10421b44e087130079cdceaa76101b1de64a121a8ff3a2006c06f76fcc2a2ba67491c491265718d,0x809cd000213521b2cda870738b1ca0e740003b2000cef942b33d4cbe43d2478e33df6081251,0x4d546a70049ac0e147193959cf40307670259dfdcfc67a993b9f8cee07e91e4c4660b24b,0x2f778f904ce49800935382a209869b007bf1cd2a00034780024592030049a180431057add244d5a003,0x18f15285fb20214c7b9f9dd80213524404d540a80109a85d0304c34f003df64e777e39a600006920003aedf1600334648b2406e7e0109a25d34e7774d3a21d34e7775d8085312e79,0x33fb8debae40f66cb010bae41511d1a2a9b1401f0ac73f39dcd7f4347d73ae5cf2f189018025276eb944b39fde2ceb93fd39dc0133cd]
def payloads_52 : List (Nat) := [0x6692fd08969b500426d10079b2001f0ac3610000d7322b359bc624066ce0049af113201805a0024d6d22b,0x60ff2854cc3e020ae70738b3a69cfc70a38cbcf8e092453809c41d0323e0121c35cee6fb9159bc9f5cebb73cc80dceee9a73f9b80dd86e3377baedd020543feb9dde7ee79,0x18dac45e637057389c91647c6fe9159bd5f5d2038828060dcc6e97d01be000143e,0xc711d3340f82b9ca1f7872b054003ce6ee8173f3c2ce68e8191f1c9400000f39739dde3071f7d750f9e34f1a007884dd1135673f3c59e16039740b9ddd02f1a,0x405c1330263cf01653dd82b9ce9f7873d05448f8e6322b39148b00722137ad802416800f7d0000001e0ed,0x2e9c4cc004c0e002e8ea0025e5e7559229d4801efb27550025d5475b7551d61ceef183a63eb80c000378d524612aeaa010baa8e92eaa3a1baaa80b095,0x667d09982b9d91f787670541d8648a75e007bc60e9f22c78d44140007460001d00001405,0x808401b0bf00e01b403802e078823a0af0fb8263e8247c76da1a4781d6800975a4f35e34f1a8f04255d6803975a00e5d680e178d000e80b095,0x531f4129a880ba65b0573be3ef0efe0a83bcc914eec00f91f1dcc0007700004780ed400378c03841db405,0x18a1bd45d04e9a87dbb7c0420e40420390f0a0e4740bdfa87c0ed78d000d6a4f8b75a0025d6889c75a20016a4213,0xba71e86e8274d43ec4020e13c403842b80600ae01802b80600ae0181efcb557438d69f16eb47d72565d680ed75a05706b4213,0x5d38f4373dc55a1f60090c91e383240210bb80242ca50d0bb8498324e87004bdf9008f8b75a0211d680ed75a0211008213,0x6286f51001a67a2acffd9611e5c1331010b29e501b07911923e2dcf200990248124094427d72571d6889f75a03b40060ed75a200c282213,0x18a1a66d3431563dd9f05f787c70541ee0f7cfbc3d19ec8f407b57de0594f5e79a3d48c900127c40019eb00067a63e5000cf3a141,0x6286f810933cbe7c0f7d007b9dd27ceaa7e3a57dd548a573b8c92416fd37533a04000b580000c916b0213,0x178980b9d640017451231e5e7df8239f700a8ff83f13a112820004a9baa9f8e962755211400097a73b8f001b079a7d2c72102ce7701ca63102c213]
def payloads_53 : List (Nat) := [0x6286f81004bcbcfd60d200483a8fd00247550025efa94475522b9d5485100025f5cef3090048596390b5b00005956b6213,0xc39c0020467c08a2de5e0218239fd004910576d3f1d2caeaa45a3aa90a80004c039de7ef1c85af52456bc213,0x30e77a8ba41ea208403dcd5ded40a88e8c745f4003904f80e64ee0097b0baee192ebb74088a0000084000201a3f722b1143c61d7600378c23c51e28f1,0x1873c3910241294078151018815859a06ddbe818740a51de1704c4b4003c1502fa01220263cef0b421003e9220993d03f4de7ef0b7d0000c01ee52,0xc39dd65131004a08504824c004a09c132e8173f3b7d294f0b475003c1502fa07500241d481e0753c2d09c00f00002104027a30048649e7ef0b7d0000c01ee55,0x1873c391f2c82d010821106102d010cf80012f0b479ba05ddb2f5785834801f1057ad864806c0e101b003c06d49201b000c01ee58,0x17e1be784f4ea4935cd5ded40a8899c9dc01203904244cd06cf6a007c745f4022807202101c88390723aec1c91fb007bc60450f1878c03b62bce5b,0xbf0e47612603da1a50b4126436215c13809f7768498012848425827123483c41fa19930c00f847803d0c0983007a18e86885d73b803e3f67913d4849a11e15c09300e41380ed093003c24c396,0x17e1c0ade4c009094a1e00a8e7e40e02a129af3e43a8090012099437c7d11cef3e439498003146005422ac03000042b806015004b05400240960a8025bcf8096003054012c150e5e,0x1a13c4c91084504438151f780214b70084150e9a2280931102054010a3c00433560001142175105458b9dd0b5105001ba69f16f8b9e68085f16e61,0xba71ea20070a7001dfb2f51935c4ce4ee00979f4d5ded40a804203841080e175d83869240e1114018010806075d81800008a203004980c0f181144f356aa00378c0385d76b49,0x5d389924cabd0d1b607b46c027e8d88cc00480911508d501223251bc024469034918c81e45ea46a05a8ba012233c0008c373b9f8800085d0000f00f287af460143516e0390ae000d14415c41c9e1500c225,0x1810bd092288f9488a5411da02148280251c28e44872205204917437a42c01e8ff740a06001e9083fa23f0fd08f648d1f940008ba3ee21813074923cb9ec807278e75d9e2c1da0393c43e8007225e,0x19818025f7910148e84a40f693503d82a220282103da4bc0f600f47c84a5dd80099118002446f968ab01ec07207b001c4c80f6e64,0x61540979f6cd61d7335775c82a1d720840c95155cfc0390c90a2c2eeeb900039f91801770930649f5cfae9163c60072e67,0x17473ac81f53f4004827e0aeeb94961141d7287b75c82101a545575ca3f101228b73bbf1d1874349f9000dcfc0840ae0211ed4e6a]
def payloads_54 : List (Nat) := [0x615412175285c9d4935873f24c88a0eb943f3ae63a2e7e007a3fc01e28b0753ae4000eb946303aa11e00f9f903b5cfc084100c744108e6d,0x348e9174d61d7291d49c1141cfc81c7b55155d72827481203051601873f0061f8e7ee73f39fd1920180934980096eb9025800dcfce8b04245ae2d63bd,0x1759058dd24f4373f00e5f78021899be5801337f899803e202084899827c07200088085947803c00930c91f160039163c60072e70,0x330204fbec80f628b03dbec813e88a013a55804228b4b8a1c813efb2007809c1a428b17d24205f51050000a2c0008cf000218c000fb27d9000cf9ae9a3da8a2c0422280ae4d5c450e73,0x1796c27c108009491a4801091584a8224111b0b704225d10eb356007c74521600f40d809c13e7f700042dc1087eb4691f7d0cc986007cd8006c7d078d008406c7b801b1efa4ed2767b500d810830f,0xcbe9e4c027004a4a524c0277cb221127097743c009d2a0833007c2dd05a932412243901e02784c009d2ac00049600011aa0004348000450f183eb000cfa60210019eec0067c1114000c450003114000c450393,0x34227a1c559ef889385bcfc801f26b73f245102400904fbf1c51628b75ca36c91908f7be000cfb33f2935c9ac108e76,0x17b9c29c01296b4bba21d2e8830004a0a922e8154b8c9800307f146f00610d8018042012cf8e0098b5c5ae2d63bd,0x29bc4dca6fd3849c54e4272d39c9d14ea275d3b50574d9bef136c0a84d8491535a00f91f26a80009a7915a692459203,0x5d38f4351a2865462a0d512a8dd414a2e500a8893fca164fda8ad3eaa1f4f9284d3dea074f628a13cc9e950e278d4209e050227753f0213]
def payloads : Blocks (Nat) := [payloads_0,payloads_1,payloads_2,payloads_3,payloads_4,payloads_5,payloads_6,payloads_7,payloads_8,payloads_9,payloads_10,payloads_11,payloads_12,payloads_13,payloads_14,payloads_15,payloads_16,payloads_17,payloads_18,payloads_19,payloads_20,payloads_21,payloads_22,payloads_23,payloads_24,payloads_25,payloads_26,payloads_27,payloads_28,payloads_29,payloads_30,payloads_31,payloads_32,payloads_33,payloads_34,payloads_35,payloads_36,payloads_37,payloads_38,payloads_39,payloads_40,payloads_41,payloads_42,payloads_43,payloads_44,payloads_45,payloads_46,payloads_47,payloads_48,payloads_49,payloads_50,payloads_51,payloads_52,payloads_53,payloads_54]

def jobTest : Nat → Bool := tableTest target symbols headers drops 8 prepared (tapeAt paidGrammar payloads)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange0 : SectionOK floorAt 0 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange16 : SectionOK floorAt 16 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange32 : SectionOK floorAt 32 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange48 : SectionOK floorAt 48 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange64 : SectionOK floorAt 64 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange80 : SectionOK floorAt 80 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange96 : SectionOK floorAt 96 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange112 : SectionOK floorAt 112 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange128 : SectionOK floorAt 128 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange144 : SectionOK floorAt 144 16 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma floorRange160 : SectionOK floorAt 160 4 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange0 : SectionOK jobTest 0 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange24 : SectionOK jobTest 24 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange48 : SectionOK jobTest 48 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange72 : SectionOK jobTest 72 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange96 : SectionOK jobTest 96 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange120 : SectionOK jobTest 120 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange144 : SectionOK jobTest 144 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange168 : SectionOK jobTest 168 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange192 : SectionOK jobTest 192 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange216 : SectionOK jobTest 216 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange240 : SectionOK jobTest 240 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange264 : SectionOK jobTest 264 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange288 : SectionOK jobTest 288 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange312 : SectionOK jobTest 312 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange336 : SectionOK jobTest 336 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange360 : SectionOK jobTest 360 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange384 : SectionOK jobTest 384 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange408 : SectionOK jobTest 408 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange432 : SectionOK jobTest 432 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange456 : SectionOK jobTest 456 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange480 : SectionOK jobTest 480 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange504 : SectionOK jobTest 504 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange528 : SectionOK jobTest 528 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange552 : SectionOK jobTest 552 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange576 : SectionOK jobTest 576 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange600 : SectionOK jobTest 600 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange624 : SectionOK jobTest 624 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange648 : SectionOK jobTest 648 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange672 : SectionOK jobTest 672 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange696 : SectionOK jobTest 696 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange720 : SectionOK jobTest 720 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange744 : SectionOK jobTest 744 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange768 : SectionOK jobTest 768 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange792 : SectionOK jobTest 792 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange816 : SectionOK jobTest 816 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange840 : SectionOK jobTest 840 24 := rangeSound (by decide +kernel)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma paidRange864 : SectionOK jobTest 864 10 := rangeSound (by decide +kernel)

lemma allFloors : SectionOK floorAt 0 164 := sectionAppend (sectionAppend (sectionAppend (floorRange0) (floorRange16)) (sectionAppend (floorRange32) (sectionAppend (floorRange48) (floorRange64)))) (sectionAppend (sectionAppend (floorRange80) (sectionAppend (floorRange96) (floorRange112))) (sectionAppend (floorRange128) (sectionAppend (floorRange144) (floorRange160))))

lemma floorValue (i : Nat) (h : i < 164) : LowU true (domain i).1 target (domain i).2 := floorTableSound allFloors i h

lemma verified : verifiedPrices target prices := by
  have bounds : priceIndices.all (fun i => i < 164) = true := by decide +kernel
  exact pricesFromIndices (fun i hi => floorValue i (of_decide_eq_true (List.all_eq_true.mp bounds _ hi)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma preparedOK : ∀ b ∈ prepared, ∀ v ∈ b, ValidTicket full64 target v :=
  ready_prices verified (by decide +kernel)

lemma allJobs : SectionOK jobTest 0 874 := sectionAppend (sectionAppend (sectionAppend (sectionAppend (sectionAppend (paidRange0) (paidRange24)) (sectionAppend (paidRange48) (paidRange72))) (sectionAppend (sectionAppend (paidRange96) (paidRange120)) (sectionAppend (paidRange144) (sectionAppend (paidRange168) (paidRange192))))) (sectionAppend (sectionAppend (sectionAppend (paidRange216) (paidRange240)) (sectionAppend (paidRange264) (paidRange288))) (sectionAppend (sectionAppend (paidRange312) (paidRange336)) (sectionAppend (paidRange360) (sectionAppend (paidRange384) (paidRange408)))))) (sectionAppend (sectionAppend (sectionAppend (sectionAppend (paidRange432) (paidRange456)) (sectionAppend (paidRange480) (paidRange504))) (sectionAppend (sectionAppend (paidRange528) (paidRange552)) (sectionAppend (paidRange576) (sectionAppend (paidRange600) (paidRange624))))) (sectionAppend (sectionAppend (sectionAppend (paidRange648) (paidRange672)) (sectionAppend (paidRange696) (sectionAppend (paidRange720) (paidRange744)))) (sectionAppend (sectionAppend (paidRange768) (paidRange792)) (sectionAppend (paidRange816) (sectionAppend (paidRange840) (paidRange864))))))

lemma allExcluded : ∀ i < 874, ∀ h, lookupBlock headers i = some h → Excludes target (valuesOf symbols 8 h) :=
  table_sound preparedOK (fun i hi => sectionResult allJobs i (Nat.zero_le _) (by simpa using hi))
lemma root2 : Excludes target (11,2,varTabs) := by
  have h := allExcluded 873 (by decide) 0x2040003010562b (by decide +kernel)
  have e : valuesOf symbols 8 0x2040003010562b = (11,2,varTabs) := by decide +kernel
  exact e ▸ h

lemma root3 : Excludes target (10,3,varTabs) := by
  have h := allExcluded 872 (by decide) 0x2040003010563a (by decide +kernel)
  have e : valuesOf symbols 8 0x2040003010563a = (10,3,varTabs) := by decide +kernel
  exact e ▸ h

lemma exactLower (s : Nat) (hs : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf target) s) : 14 ≤ s := by
  apply assembleLower (r := 0xf5f5f5f5f5f5f5f5) (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (floorValue 21 (by decide)) _ root2 root3 s hs
  intro C legal computes
  exact markov2_of_chain (p0 := 5) (p1 := 21) (p2 := 23) (p3 := 55) legal computes
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
end Desk127281

end PEqualNP.Outside.V_meta_127281__k14

theorem PEqualNP.Outside.V_meta_127281__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15872053248632290544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15872053248632290544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127281__k14.CircuitTable127281.upper, PEqualNP.Outside.V_meta_127281__k14.Desk127281.exactLower⟩
