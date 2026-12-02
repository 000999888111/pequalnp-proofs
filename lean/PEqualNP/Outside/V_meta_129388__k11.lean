import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129388__k11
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

def canon64 (w : Nat) : Nat :=
  minComp full64 (w &&& full64)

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

def of6 (b0 b1 b2 b3 b4 b5 : Bool) : Fin 6 → Bool :=
  fun i =>
    match i.val with
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | 3 => b3
    | 4 => b4
    | _ => b5

set_option maxHeartbeats 0 in
theorem of6_ti (b0 b1 b2 b3 b4 b5 : Bool) :
    PEqualNP.MetaComplexity.tableIndex (of6 b0 b1 b2 b3 b4 b5) < 64 ∧
      ∀ i : Fin 6,
        (varTabs.getD i.val 0).testBit (PEqualNP.MetaComplexity.tableIndex (of6 b0 b1 b2 b3 b4 b5)) =
          of6 b0 b1 b2 b3 b4 b5 i := by
  revert b0 b1 b2 b3 b4 b5
  decide +kernel

theorem varTabs_ti (x : Fin 6 → Bool) :
    PEqualNP.MetaComplexity.tableIndex x < 64 ∧
      ∀ i : Fin 6, (varTabs.getD i.val 0).testBit (PEqualNP.MetaComplexity.tableIndex x) = x i := by
  have hx : x = of6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
    funext i
    fin_cases i <;> rfl
  rw [hx]
  exact of6_ti (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool :=
  T.testBit (PEqualNP.MetaComplexity.tableIndex x)

def row6 (p : Nat) (i : Fin 6) : Bool :=
  (varTabs.getD i.val 0).testBit p

set_option maxHeartbeats 0 in
theorem row6_ti : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (row6 p) = p.val := by
  decide +kernel

theorem full64_tb (p : Nat) (hp : p < 64) : full64.testBit p = true := by
  have hf : ∀ q : Fin 64, full64.testBit q.val = true := by decide +kernel
  exact hf ⟨p, hp⟩

theorem full64_eq : full64 = 2 ^ 64 - 1 := rfl

theorem varTabs_lt : ∀ i, i ∈ varTabs → i < 2 ^ 64 := by decide +kernel

theorem zero_lt64 : (0 : Nat) < 2 ^ 64 := by decide

theorem testBit_and_full {a p : Nat} (hp : p < 64) : (a &&& full64).testBit p = a.testBit p := by
  rw [Nat.testBit_and, full64_tb p hp, Bool.and_true]

theorem testBit_xor_full {a p : Nat} (hp : p < 64) : (a ^^^ full64).testBit p = !(a.testBit p) := by
  rw [Nat.testBit_xor, full64_tb p hp]
  cases a.testBit p <;> rfl

theorem and_full_lt (a : Nat) : (a &&& full64) < 2 ^ 64 := by
  have hfl : full64 < 2 ^ 64 := by decide
  have : a &&& full64 ≤ full64 := Nat.and_le_right
  omega

theorem lt64_of_xor {a : Nat} (ha : a < 2 ^ 64) : (a ^^^ full64) < 2 ^ 64 := by
  have h1 : full64 < 2 ^ 64 := by decide
  exact Nat.xor_lt_two_pow ha h1

theorem and_lt64 {a b : Nat} (hb : b < 2 ^ 64) : (a &&& b) < 2 ^ 64 := by
  have := Nat.and_le_right (n := a) (m := b)
  omega

theorem or_lt64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (a ||| b) < 2 ^ 64 :=
  Nat.or_lt_two_pow ha hb

theorem getD_varTabs_lt (i : Nat) : varTabs.getD i 0 < 2 ^ 64 := by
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

def toGate (t : Nat × Nat × Nat) : Gate :=
  if t.1 = 0 then ⟨GateOp.and, [t.2.1, t.2.2]⟩
  else if t.1 = 1 then ⟨GateOp.or, [t.2.1, t.2.2]⟩
  else if t.1 = 2 then ⟨GateOp.not, [t.2.1]⟩
  else if t.1 = 3 then ⟨GateOp.and, []⟩
  else ⟨GateOp.or, []⟩

def mkCirc (gs : List (Nat × Nat × Nat)) (out : Nat) : Circuit :=
  ⟨gs.map toGate, out⟩

def checkCirc (gs : List (Nat × Nat × Nat)) (out tab : Nat) : Bool :=
  (evalWiresNat (gs.map toGate) varTabs).getD out 0 == tab

theorem toGate_fanInTwo (t : Nat × Nat × Nat) :
    (toGate t).op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ (toGate t).inputs.length ≤ 2 := by
  unfold toGate
  split_ifs <;> simp

theorem mkCirc_fanInTwo (gs : List (Nat × Nat × Nat)) (out : Nat) :
    FanInTwo (mkCirc gs out) := by
  intro g hg
  simp only [mkCirc, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩
  exact toGate_fanInTwo t

theorem evalGateNat_lt (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (ws : List Nat) (hws : ∀ w ∈ ws, w < 2 ^ 64) : evalGateNat g ws < 2 ^ 64 := by
  have get_lt : ∀ j, ws.getD j 0 < 2 ^ 64 := by
    intro j
    cases hw : ws[j]? with
    | none => simp only [List.getD, hw, Option.getD_none]; exact zero_lt64
    | some w =>
      have hm := hws w (List.mem_of_getElem? hw)
      simp only [List.getD, hw, Option.getD_some]; exact hm
  rcases hg with h | h | h
  · unfold evalGateNat; rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat), acc < 2 ^ 64 →
        (xs.foldl (fun a j => a &&& ws.getD j 0) acc) < 2 ^ 64 by
      exact this g.inputs full64 (by decide)
    intro xs
    induction xs with
    | nil => intro acc ha; exact ha
    | cons j js ih =>
      intro acc _; exact ih (acc &&& ws.getD j 0) (and_lt64 (get_lt j))
  · unfold evalGateNat; rw [h]
    suffices ∀ (xs : List Nat) (acc : Nat), acc < 2 ^ 64 →
        (xs.foldl (fun a j => a ||| ws.getD j 0) acc) < 2 ^ 64 by
      exact this g.inputs 0 zero_lt64
    intro xs
    induction xs with
    | nil => intro acc ha; exact ha
    | cons j js ih =>
      intro acc ha; exact ih (acc ||| ws.getD j 0) (or_lt64 ha (get_lt j))
  · simp only [Set.mem_singleton_iff] at h
    unfold evalGateNat; rw [h]
    cases g.inputs with
    | nil => exact (by decide : full64 < 2 ^ 64)
    | cons j _ => exact lt64_of_xor (get_lt j)

theorem foldl_and_eq_all (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = (b && l.all id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.all_cons, id_eq, ih, Bool.and_assoc]

theorem foldl_or_eq_any (l : List Bool) (b : Bool) :
    l.foldl (· || ·) b = (b || l.any id) := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.any_cons, id_eq, ih, Bool.or_assoc]

theorem evalGateNat_bit (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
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

theorem evalWiresNat_bit (gs : List Gate)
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

theorem evalWiresNat_getD_bit (C : Circuit) (hC : FanInTwo C) (init : List Nat) (i p : Nat) (hp : p < 64) :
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

theorem upper_of_check {gs : List (Nat × Nat × Nat)} {out tab : Nat}
    (hchk : checkCirc gs out tab = true) :
    HasCircuitSize 6 (fOf tab) gs.length := by
  refine ⟨mkCirc gs out, mkCirc_fanInTwo gs out, by simp [Circuit.size, mkCirc], ?_⟩
  intro x
  have hti := varTabs_ti x
  have hbit := evalWiresNat_getD_bit (mkCirc gs out) (mkCirc_fanInTwo gs out) varTabs out
    (PEqualNP.MetaComplexity.tableIndex x) hti.1
  have htabs : varTabs.map (fun w => w.testBit (PEqualNP.MetaComplexity.tableIndex x)) = List.ofFn x := by
    apply List.ext_getElem
    · simp [varTabs]
    · intro i hi1 hi2
      have hi : i < 6 := by simp [varTabs] at hi1; exact hi1
      have hi1' : i < varTabs.length := by simp at hi1; exact hi1
      simp only [List.getElem_map, List.getElem_ofFn]
      simpa [List.getD, List.getElem?_eq_getElem hi1'] using hti.2 ⟨i, hi⟩
  have heq : (evalWiresNat (gs.map toGate) varTabs).getD out 0 = tab := Nat.eq_of_beq_eq_true hchk
  simp only [Circuit.eval, mkCirc] at hbit ⊢
  rw [← htabs, ← hbit, heq]
  rfl

def isNotG (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

theorem mono_ops (gs : List Gate) (hgs : FanInTwo ⟨gs, 0⟩) (hno : ∀ g ∈ gs, isNotG g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (hgs g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have hn := hno g hg
    simp [isNotG, h] at hn

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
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

theorem getD_append_last (xs : List Bool) (v : Bool) : (xs ++ [v]).getD xs.length false = v := by
  simp [List.getD]

theorem getD_append_gt (xs : List Bool) (v : Bool) {j : Nat} (hj : xs.length < j) :
    (xs ++ [v]).getD j false = false := by
  have hj2 : (xs ++ [v]).length ≤ j := by simp; omega
  simp [List.getD, List.getElem?_eq_none hj2]

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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

theorem le_inputs {p q : Nat} (hq : q < 64) (hle : p &&& q = p) (i : Nat) :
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

theorem markov1_of_pair {C : Circuit} {tab p q : Nat} (legal : FanInTwo C)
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

theorem foldl_split_not (gs : List Gate) (h : gs.countP isNotG = 1) :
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

theorem wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) a).length =
      a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g rest ih => simp only [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons, List.length_nil]; omega

theorem le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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

theorem not_eval_anti (g : Gate) (hg : isNotG g = true) {wa wb : List Bool}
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

theorem markov2_of_chain {C : Circuit} {tab p0 p1 p2 p3 : Nat} (legal : FanInTwo C)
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

theorem countP_split (gs : List Gate) :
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

theorem minComp_eq_or {m x : Nat} (hx : x &&& m = x) :
    minComp m x = x ∨ minComp m x = x ^^^ m := by
  unfold minComp
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem minComp_xor_self {m x : Nat} (hm : m ≤ full64) (hx : x &&& m = x) :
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

theorem normZ_xor_full {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) (hu : u = true) :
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

theorem normZ_and_full {u : Bool} {Z w : Nat} (hZ : Z ≤ full64) :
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

theorem and_idem_r (a Z : Nat) : (a &&& Z) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq; intro p
  simp only [Nat.testBit_and]; cases a.testBit p <;> cases Z.testBit p <;> rfl

theorem and_sub_mask {Z Z1 a : Nat} (hsub : Z &&& Z1 = Z) : (a &&& Z1) &&& Z = a &&& Z := by
  apply Nat.eq_of_testBit_eq; intro p
  have h1 := congrArg (fun n => n.testBit p) hsub
  simp only [Nat.testBit_and] at h1 ⊢
  cases hz : Z.testBit p <;> cases hz1 : Z1.testBit p <;> cases ha : a.testBit p <;> simp_all

theorem trivW_iff (u : Bool) (Z w : Nat) :
    trivW u Z w = true ↔ (w &&& Z = 0) ∨ (w &&& Z = Z) := by
  unfold trivW
  simp only [Bool.or_eq_true, beq_iff_eq]

theorem normZ_triv_true {Z w : Nat} (ht : trivW true Z w = true) :
    normZ true Z w = 0 := by
  rw [trivW_iff] at ht
  unfold normZ; simp only [ite_true]
  rcases ht with h0 | h1
  · rw [h0]; simp [minComp]
  · rw [h1]; unfold minComp; dsimp only
    have hx : Z ^^^ Z = 0 := by
      apply Nat.eq_of_testBit_eq; intro p; simp only [Nat.testBit_xor, Nat.zero_testBit]; cases Z.testBit p <;> rfl
    rw [hx]; cases Z <;> simp

theorem normZ_trivW (u : Bool) {Z w : Nat} (hZ : Z ≤ full64) :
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

theorem eqZ_iff (u : Bool) {Z a b : Nat} (hZ : Z ≤ full64) :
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

theorem normZ_idem (u : Bool) {Z Z1 w : Nat} (hZ : Z ≤ full64) (hsub : Z &&& Z1 = Z) :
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

theorem normZ_stepVal {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) :
    normZ u Z (stepVal u Z d a b) = stepVal u Z d a b :=
  normZ_idem u hZ (Nat.and_self Z)

theorem opU_lt64 (u : Bool) {d a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    opU u d a b < 2 ^ 64 := by
  unfold opU
  split_ifs
  · exact and_lt64 hb
  · exact or_lt64 ha hb
  · exact zero_lt64
  · exact and_lt64 (lt64_of_xor hb)
  · exact and_lt64 hb

theorem normZ_lt64 (u : Bool) {Z w : Nat} (hZ : Z ≤ full64) : normZ u Z w < 2 ^ 64 := by
  have hZ64 : Z < 2 ^ 64 := by rw [full64_eq] at hZ; omega
  have haw : (w &&& Z) < 2 ^ 64 := and_lt64 hZ64
  unfold normZ
  cases u
  · exact haw
  · dsimp only [ite_true]
    rcases minComp_eq_or (and_idem_r w Z) with hm | hm <;> rw [hm]
    · exact haw
    · exact Nat.xor_lt_two_pow haw hZ64

theorem stepVal_flip {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u) :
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

theorem flipOp_lt (u : Bool) {d : Nat} (hd : d < opsCount u) : flipOp u d < opsCount u := by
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

theorem normD_lt (fa fb : Bool) (d : Fin 4) : normD fa fb d.val < 4 := by
  revert fa fb d; decide

theorem normD_spec (d : Fin 4) (fa fb a b : Bool) :
    opB true d.val a b =
      (let v := opB true (normD fa fb d.val) (if fa then !a else a) (if fb then !b else b)
       if (!fa && fb && (d.val = 1 || d.val = 3)) || (fa && !fb && (d.val = 1 || d.val = 2)) ||
          (fa && fb && (d.val = 0 || d.val = 1)) then !v else v) := by
  revert d fa fb a b; decide

theorem trivL_spec (u : Bool) (d : Fin 4) (ta : Bool) :
    d.val < opsCount u →
      (∀ b, opB u d.val ta b = false) ∨
      (∀ b, opB u d.val ta b = true) ∨
      (∀ b, opB u d.val ta b = b) ∨
      (u = true ∧ ∀ b, opB u d.val ta b = !b) := by
  revert u d ta; decide

theorem testBit_opU (u : Bool) (d a b p : Nat) (hp : p < 64) :
    (opU u d a b).testBit p = opB u d (a.testBit p) (b.testBit p) := by
  unfold opU opB
  rcases Nat.lt_or_ge d 3 with hd3 | hd3
  · split_ifs with h0 h1 hu h2 <;> simp [Nat.testBit_and, Nat.testBit_or, testBit_xor_full hp, Nat.zero_testBit]
  · split_ifs with h0 h1 hu h2 <;> try omega
    · simp [Nat.zero_testBit]
    · simp [Nat.testBit_and, testBit_xor_full hp]

theorem stepVal_norm_inputs {u : Bool} {Z Z1 d a b : Nat} (hZ : Z ≤ full64) (hZ1 : Z1 ≤ full64)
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

theorem stepVal_triv_left {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u)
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

theorem stepVal_triv_in {u : Bool} {Z d a b : Nat} (hZ : Z ≤ full64) (hd : d < opsCount u)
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

theorem mem_varsOf_of_norm {u : Bool} {Z w : Nat} (hZ : Z ≤ full64)
    (hw : w ∈ varTabs) (hnt : !trivW u Z w = true) :
    normZ u Z w ∈ varsOf u Z := by
  unfold varsOf
  rw [List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
  rw [Bool.not_eq_true'] at hnt ⊢
  rw [normZ_trivW u hZ]
  exact hnt

theorem evalGateNat_step (u : Bool) (g : Gate) (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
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

theorem foldl_to_ValidProg (u : Bool) (gs : List Gate)
    (hgs : ∀ g ∈ gs, (g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2))
    (hno : u = false → ∀ g ∈ gs, isNotG g = false) :
    ∀ (ws S : List Nat),
      (∀ w ∈ ws, trivW u full64 w = true ∨ normZ u full64 w ∈ S) →
      ∀ (i : Nat),
        let outW := (gs.foldl (fun acc g => acc ++ [evalGateNat g acc]) ws).getD i 0
        trivW u full64 outW = true ∨
          ∃ P : List (Nat × Nat × Nat),
            P.length ≤ gs.length - gs.countP isNotG ∧
            ValidProg u full64 S P (normZ u full64 outW) := by
  induction gs with
  | nil =>
    intro ws S hws i
    cases hnone : ws[i]? with
    | none => left; simp [List.getD, hnone, trivW]
    | some w =>
      simp only [List.foldl_nil, List.getD, hnone, Option.getD_some]
      rcases hws w (List.mem_of_getElem? hnone) with ht | hm
      · left; exact ht
      · right; exact ⟨[], by simp, hm⟩
  | cons g rest ih =>
    intro ws S hws i
    have hg := hgs g (by simp)
    have hrest : ∀ g' ∈ rest, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hgs g' (by simp [hg'])
    have hno_g : u = false → isNotG g = false := fun hu => hno hu g (by simp)
    have hno_rest : u = false → ∀ g' ∈ rest, isNotG g' = false := fun hu g' hg' => hno hu g' (by simp [hg'])
    have hwsj : ∀ j, trivW u full64 (ws.getD j 0) = true ∨ normZ u full64 (ws.getD j 0) ∈ S := by
      intro j
      cases hnone : ws[j]? with
      | none => left; simp [List.getD, hnone, trivW]
      | some w => simp only [List.getD, hnone, Option.getD_some]; exact hws w (List.mem_of_getElem? hnone)
    rcases evalGateNat_step u g hg.1 hg.2 hno_g ws S hwsj with htriv | hmem | ⟨hng, a, ha, b, hb, d, hd, heq⟩
    · have hnext := ih hrest hno_rest (ws ++ [evalGateNat g ws]) S (by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hws w hw
        · left; exact htriv) i
      rcases hnext with ht | ⟨P, hPlen, hP⟩
      · left; exact ht
      · right; refine ⟨P, le_trans hPlen ?_, hP⟩
        have hc := List.countP_le_length (p := isNotG) (l := rest)
        cases hn : isNotG g <;> simp only [List.length_cons, List.countP_cons, hn] <;> split_ifs <;> omega
    · have hnext := ih hrest hno_rest (ws ++ [evalGateNat g ws]) S (by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact hws w hw
        · right; exact hmem) i
      rcases hnext with ht | ⟨P, hPlen, hP⟩
      · left; exact ht
      · right; refine ⟨P, le_trans hPlen ?_, hP⟩
        have hc := List.countP_le_length (p := isNotG) (l := rest)
        cases hn : isNotG g <;> simp only [List.length_cons, List.countP_cons, hn] <;> split_ifs <;> omega
    · have hnext := ih hrest hno_rest (ws ++ [evalGateNat g ws]) (stepVal u full64 d a b :: S) (by
        intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · rcases hws w hw with ht | hm
          · left; exact ht
          · right; exact List.mem_cons_of_mem _ hm
        · right; rw [heq]; exact List.mem_cons_self) i
      rcases hnext with ht | ⟨P, hPlen, hP⟩
      · left; exact ht
      · right; refine ⟨(a, b, d) :: P, ?_, ⟨ha, hb, hd, hP⟩⟩
        have hc := List.countP_le_length (p := isNotG) (l := rest)
        simp only [List.length_cons, List.countP_cons, hng, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hPlen ⊢
        omega

theorem circuit_to_ValidProg {u : Bool} {C : Circuit} {tab : Nat} (legal : FanInTwo C)
    (hno : u = false → ∀ g ∈ C.gates, isNotG g = false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x)
    (hnt : !trivW u full64 tab = true) :
    ∃ P : List (Nat × Nat × Nat),
      P.length ≤ C.gates.countP (fun g => !isNotG g) ∧
      ValidProg u full64 (varsOf u full64) P (normZ u full64 tab) := by
  have hF : full64 ≤ full64 := Nat.le_refl _
  have hws0 : ∀ w ∈ varTabs, trivW u full64 w = true ∨ normZ u full64 w ∈ varsOf u full64 := by
    intro w hw
    cases ht : trivW u full64 w
    · right; exact mem_varsOf_of_norm hF hw (by simp [ht])
    · left; exact rfl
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
  have hn_out : normZ u full64 ((evalWiresNat C.gates varTabs).getD C.output 0) = normZ u full64 tab := by
    unfold normZ; rw [hbit]
  have ht_out : trivW u full64 ((evalWiresNat C.gates varTabs).getD C.output 0) = false := by
    rw [← normZ_trivW u hF, hn_out, normZ_trivW u hF]
    cases h : trivW u full64 tab <;> simp_all
  have hfold := foldl_to_ValidProg u C.gates legal hno varTabs (varsOf u full64) hws0 C.output
  unfold evalWiresNat at hn_out ht_out
  rcases hfold with ht | ⟨P, hPlen, hP⟩
  · rw [ht] at ht_out; exact Bool.noConfusion ht_out
  · refine ⟨P, ?_, hn_out ▸ hP⟩
    have hs := countP_split C.gates
    omega

def insSort (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insSort x ys

def dedupSort (l : List Nat) : List Nat :=
  l.foldr insSort []

theorem mem_insSort {x z : Nat} {l : List Nat} : z ∈ insSort x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insSort]
  | cons y ys ih =>
    unfold insSort
    split_ifs with h1 h2
    · simp
    · subst h2; simp
    · simp only [List.mem_cons, ih]; tauto

theorem pairwise_insSort {x : Nat} {l : List Nat} (hl : l.Pairwise (· < ·)) :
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

theorem mem_dedupSort {l : List Nat} {x : Nat} : x ∈ dedupSort l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupSort]
  | cons y ys ih => simp only [dedupSort, List.foldr_cons] at ih ⊢; rw [mem_insSort, ih]; simp

theorem dedupSort_pairwise (l : List Nat) : (dedupSort l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [dedupSort]
  | cons y ys ih => exact pairwise_insSort ih

def varsSorted (u : Bool) (Z : Nat) : List Nat :=
  dedupSort (varsOf u Z)

def applyStep (S : List Nat) (a b c : Nat) (ka kb : Bool) : List Nat :=
  insSort c (S.filter (fun w => (w != a || ka) && (w != b || kb)))

theorem mem_applyStep {S : List Nat} {a b c x : Nat} {ka kb : Bool} :
    x ∈ applyStep S a b c ka kb ↔
      x = c ∨ (x ∈ S ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  unfold applyStep
  rw [mem_insSort, List.mem_filter]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]

theorem pairwise_applyStep {S : List Nat} {a b c : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) : (applyStep S a b c ka kb).Pairwise (· < ·) :=
  pairwise_insSort (hs.filter _)

def zCount (S : List Nat) (Z : Nat) : Nat :=
  (S.filter (fun w => trivW true Z w)).length

theorem filter_len_split (p : Nat → Bool) (l : List Nat) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp only [List.filter_cons, hx, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

theorem length_insSort_fresh {x : Nat} {l : List Nat} (hx : x ∉ l) :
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

theorem nodup_of_pairwise {l : List Nat} (hl : l.Pairwise (· < ·)) : l.Nodup :=
  List.Pairwise.imp (fun h => Nat.ne_of_lt h) hl

theorem length_filter_erase2 {S : List Nat} (hs : S.Nodup) {a b : Nat} (hab : a ≠ b)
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

theorem zCount_applyStep {S : List Nat} (hs : S.Pairwise (· < ·))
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

theorem porSteps_len_bound {u : Bool} {Z T lkOut lkA lkB lkOp : Nat}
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

theorem stepVal_pairFail_step {u : Bool} {Z a b d p q : Nat} (hZ : Z ≤ full64)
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

theorem porSteps_pairFail {u : Bool} {Z T tab p q lkOut lkA lkB lkOp : Nat}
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

theorem count_split_steps (u : Bool) (Z Zr : Nat) (S : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)) :
    countNZSteps u Z Zr S steps + countTrivSteps u Z Zr S steps = steps.length := by
  induction steps generalizing S with
  | nil => simp [countNZSteps, countTrivSteps]
  | cons st rest ih =>
    rcases st with ⟨a, b, d, ka, kb⟩
    simp only [countNZSteps, countTrivSteps, List.length_cons]
    have h := ih (applyStep S a b (stepVal u Z d a b) ka kb)
    cases isTrivStep u Zr S a b (stepVal u Z d a b) <;> simp <;> omega

theorem zCount_le_trivSteps {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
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

theorem validProg_proj_from_por {u : Bool} {Z Zr T lkOut lkA lkB lkOp : Nat}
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

theorem zCount_varsSorted_sub {u : Bool} {Zr : Nat} (S₀ : List Nat) (r : Nat) :
    zCount S₀ Zr = zCount S₀ Zr := rfl

def stepLess (g1 g2 : Nat × Nat × Nat) : Bool :=
  g1.1 < g2.1 || (g1.1 == g2.1 && (g1.2.1 < g2.2.1 || (g1.2.1 == g2.2.1 && g1.2.2 < g2.2.2)))

def CleanProg (u : Bool) (Z : Nat) : List Nat → List (Nat × Nat × Nat) → Nat → Prop
  | S, [], T => T ∈ S
  | S, (a, b, d) :: rest, T =>
    a ∈ S ∧ b ∈ S ∧ a < b ∧ d < opsCount u ∧
    let c := stepVal u Z d a b
    !trivW u Z c = true ∧ c ∉ S ∧ CleanProg u Z (c :: S) rest T

theorem cleanProg_to_validProg {u : Bool} {Z : Nat} {S : List Nat} {P : List (Nat × Nat × Nat)} {T : Nat}
    (hc : CleanProg u Z S P T) : ValidProg u Z S P T := by
  induction P generalizing S with
  | nil => exact hc
  | cons st rest ih =>
    rcases st with ⟨a, b, d⟩
    rcases hc with ⟨ha, hb, _, hd, _, _, hrest⟩
    exact ⟨ha, hb, hd, ih hrest⟩

theorem validProg_to_clean {u : Bool} {Z : Nat} (hZ : Z ≤ full64) {S_orig S_clean : List Nat}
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

theorem chopAtT_clean {u : Bool} {Z T : Nat} {S : List Nat} {P : List (Nat × Nat × Nat)}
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

def CleanPoolEq (u : Bool) (Z T : Nat) (S : List Nat) (P : List (Nat × Nat × Nat)) : Prop :=
  CleanProg u Z S P T ∧ lastIsT u Z T P

theorem dropUnused1_preserves {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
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

theorem pruneUnusedLoop_spec {u : Bool} {Z T : Nat} {S : List Nat} :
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

theorem dropUnused1_none_allUsed {u : Bool} {Z T : Nat} (P : List (Nat × Nat × Nat))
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

theorem invCount_le_sq (P : List (Nat × Nat × Nat)) : invCount P ≤ P.length * P.length := by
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

theorem invsAhead_cons_comm (g x y : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) :
    invsAhead g (x :: y :: l) = invsAhead g (y :: x :: l) := by
  simp [invsAhead]; omega

theorem stepLess_asymm {g1 g2 : Nat × Nat × Nat} (h : stepLess g2 g1 = true) :
    stepLess g1 g2 = false := by
  unfold stepLess at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
    decide_eq_false_iff_not, not_lt]
  rcases h with h1 | ⟨heq1, h2 | ⟨heq2, h3⟩⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩
  · exact ⟨by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩⟩

theorem invCount_porSwap1 {u : Bool} {Z : Nat} {P P' : List (Nat × Nat × Nat)}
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

theorem porSwap1_preserves {u : Bool} {Z T : Nat} {S : List Nat} {P P' : List (Nat × Nat × Nat)}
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

theorem porSortLoop_spec {u : Bool} {Z T : Nat} {S : List Nat} :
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

def PORAdj (u : Bool) (Z : Nat) : Nat → Nat → Nat → Nat → List (Nat × Nat × Nat) → Prop
  | _, _, _, _, [] => True
  | lkOut, lkA, lkB, lkOp, (a, b, d) :: rest =>
    (lkOut = 0 ∨ a = lkOut ∨ b = lkOut ∨
      lkA < a ∨ (lkA = a ∧ (lkB < b ∨ (lkB = b ∧ lkOp < d)))) ∧
    PORAdj u Z (stepVal u Z d a b) a b d rest

theorem pairwise_eq_of_mem_iff {a b : List Nat} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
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

theorem ne_of_stepLess_false {a1 b1 d1 a2 b2 d2 : Nat}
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

theorem porClean_to_PORSteps {u : Bool} {Z T : Nat} :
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

theorem validProg_to_PORSteps {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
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

theorem exists_bit_lt64 {a : Nat} (ha0 : a ≠ 0) (ha64 : a ≤ full64) :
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

theorem sepPairOK_false {Z p : Nat} :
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

theorem sepOK_false {Z mask : Nat} {S : List Nat} (hm : mask ≤ full64) :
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

theorem covPairOK_false {p zeros : Nat} (hz : zeros ≤ full64) :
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

theorem covOK_false {Z zeros : Nat} {S : List Nat} (hz : zeros ≤ full64) :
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

theorem validOK_false_no_por {u flip : Bool} {Z tab mask : Nat} {pts S S_sup : List Nat}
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

theorem updNz_spec (u : Bool) (S : List Nat) (a b c : Nat) :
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

def stepZc (remAfter a b c : Nat) (ka kb : Bool) :
    List Nat → List Nat → List Nat → List Nat → Option (List Nat)
  | [], _, _, _ => some []
  | Zr :: Zs, Lr :: Ls, nzs, zcs =>
    let ta := trivW true Zr a
    let tb := trivW true Zr b
    let tc := trivW true Zr c
    let zcn := zcs.headD 0 - (if !ka && ta then 1 else 0) - (if !kb && tb then 1 else 0) +
      (if tc then 1 else 0)
    let reml := Lr - nzs.headD 0
    if remAfter < reml + zcn then none
    else
      match stepZc remAfter a b c ka kb Zs Ls nzs.tail zcs.tail with
      | none => none
      | some zcR => some (zcn :: zcR)
  | _, _, _, _ => none

theorem stepZc_spec (remAfter a b c : Nat) (ka kb : Bool) :
    ∀ (rfZ rfL nzNext zc zcNext : List Nat),
      rfZ.length = rfL.length →
      stepZc remAfter a b c ka kb rfZ rfL nzNext zc = some zcNext →
      ∀ r < rfZ.length,
        let Zr := rfZ.getD r 0
        let Lr := rfL.getD r 0
        let zcn := zc.getD r 0 - (if !ka && trivW true Zr a then 1 else 0) -
          (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0)
        zcNext.getD r 0 = zcn ∧ (Lr - nzNext.getD r 0) + zcn ≤ remAfter := by
  intro rfZ
  induction rfZ with
  | nil => intro _ _ _ _ _ _ r hr; simp at hr
  | cons Zr Zs ih =>
    intro rfL nzNext zc zcNext hlen hst r hr
    cases rfL with
    | nil => simp at hlen
    | cons Lr Ls =>
      unfold stepZc at hst; dsimp only at hst
      change (if remAfter < Lr - nzNext.headD 0 + (zc.headD 0 - (if !ka && trivW true Zr a then 1 else 0) -
          (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0)) then none else _) = some zcNext at hst
      by_cases hpr : remAfter < Lr - nzNext.headD 0 + (zc.headD 0 - (if !ka && trivW true Zr a then 1 else 0) -
          (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0))
      · rw [if_pos hpr] at hst; exact absurd hst (by simp)
      · rw [if_neg hpr] at hst
        cases hsub : stepZc remAfter a b c ka kb Zs Ls nzNext.tail zc.tail with
        | none => rw [hsub] at hst; simp at hst
        | some zcR =>
          rw [hsub] at hst; injection hst with hzeq; subst hzeq
          cases r with
          | zero =>
            refine ⟨by cases zc <;> simp [List.getD, List.headD, Option.getD_none, Option.getD_some], ?_⟩
            cases hnz0 : nzNext <;> cases hzc0 : zc <;>
              simp [List.getD, List.headD, hnz0, hzc0] at hpr ⊢ <;> omega
          | succ r' =>
            simp only [List.length_cons] at hr hlen
            have ih' := ih Ls nzNext.tail zc.tail zcR (by omega) hsub r' (by omega)
            have hztail : zc.tail.getD r' 0 = zc.getD (r' + 1) 0 := by cases zc <;> simp [List.getD]
            have hntail : nzNext.tail.getD r' 0 = nzNext.getD (r' + 1) 0 := by cases nzNext <;> simp [List.getD]
            rw [hztail, hntail] at ih'
            simp only [List.getD, List.getElem?_cons_succ] at ih' ⊢; exact ih'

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

def chkKps (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) (rk m : Nat)
    (S : List Nat) (a b c : Nat) (nzNext zc : List Nat) (op : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Bool) :
    List (Bool × Bool) → Bool
  | [] => true
  | (ka, kb) :: rest =>
    let cost := (if ka then 1 else 0) + (if kb then 1 else 0)
    let ok :=
      if cost > rk + 1 - (m - 1) then true
      else
        match stepZc rk a b c ka kb rfZ rfL nzNext zc with
        | none => true
        | some zcNext =>
          let nxt := applyStep S a b c ka kb
          if !(ka && kb) && !validOK u Z mask nxt pts then true
          else rec nxt nzNext zcNext c a b op
    ok && chkKps u Z target mask pts rfZ rfL rk m S a b c nzNext zc op rec rest

def kpList : List (Bool × Bool) := [(false, false), (true, false), (false, true), (true, true)]

def chkOps (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) (rk m : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp a b : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Bool)
    (op cur : Nat) : Bool :=
  match cur with
  | 0 => true
  | k + 1 =>
    let disj := lkOut != 0 && a != lkOut && b != lkOut
    let skipPor := disj && !(lkA < a || (lkA == a && (lkB < b || (lkB == b && lkOp < op))))
    let ok :=
      if skipPor then true
      else
        let c := stepVal u Z op a b
        if c == target then false
        else if trivW u Z c || S.any (· == c) then true
        else
          let nzNext := updNz u S a b c rfZ nz
          chkKps u Z target mask pts rfZ rfL rk m S a b c nzNext zc op rec kpList
    ok && chkOps u Z target mask pts rfZ rfL rk m S nz zc lkOut lkA lkB lkOp a b rec (op + 1) k

def chkPairsWith (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) (rk m : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp a : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Bool)
    (bs : List Nat) : Bool :=
  match bs with
  | [] => true
  | b :: rest =>
    chkOps u Z target mask pts rfZ rfL rk m S nz zc lkOut lkA lkB lkOp a b rec 0 (opsCount u) &&
    chkPairsWith u Z target mask pts rfZ rfL rk m S nz zc lkOut lkA lkB lkOp a rec rest

def chkAllPairs (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) (rk m : Nat)
    (S nz zc : List Nat) (lkOut lkA lkB lkOp : Nat)
    (rec : List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Bool)
    (xs : List Nat) : Bool :=
  match xs with
  | [] => true
  | a :: bs =>
    chkPairsWith u Z target mask pts rfZ rfL rk m S nz zc lkOut lkA lkB lkOp a rec bs &&
    chkAllPairs u Z target mask pts rfZ rfL rk m S nz zc lkOut lkA lkB lkOp rec bs

def chkTree (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) :
    Nat → List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Bool
  | rem_k, S, nz, zc, lkOut, lkA, lkB, lkOp =>
    let m := S.length
    if m == 0 then true
    else if m == 1 then S.headD 0 != target
    else if m - 1 > rem_k then true
    else match rem_k with
      | 0 => true
      | rk + 1 =>
        if rk == 0 && m == 2 then
          chk2Base u Z target (S.getD 0 0) (S.getD 1 0) (opsCount u)
        else if rk == 1 && m == 3 then
          chk3Base u Z target (S.getD 0 0) (S.getD 1 0) (S.getD 2 0)
        else
          chkAllPairs u Z target mask pts rfZ rfL rk m S nz zc lkOut lkA lkB lkOp
            (chkTree u Z target mask pts rfZ rfL rk) S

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

theorem rfSubOK_getD {u : Bool} {Z tab : Nat} {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL) :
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

theorem rInv_step {u : Bool} {Z : Nat}
    {rfZ rfL : List Nat} (hlen : rfZ.length = rfL.length)
    {S nz zc zcNext : List Nat} {a b d remAfter : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hc : stepVal u Z d a b ∉ S)
    (rest : List (Nat × Nat × Nat × Bool × Bool))
    (hr : RInv u Z rfZ rfL S nz zc ((a, b, d, ka, kb) :: rest))
    (hzc : stepZc remAfter a b (stepVal u Z d a b) ka kb rfZ rfL (updNz u S a b (stepVal u Z d a b) rfZ nz) zc = some zcNext) :
    RInv u Z rfZ rfL (applyStep S a b (stepVal u Z d a b) ka kb) (updNz u S a b (stepVal u Z d a b) rfZ nz) zcNext rest := by
  let c := stepVal u Z d a b
  let nzNext := updNz u S a b c rfZ nz
  intro r hr_lt
  have hspec := stepZc_spec remAfter a b c ka kb rfZ rfL nzNext zc zcNext hlen hzc r hr_lt
  have hnz := updNz_spec u S a b c rfZ nz r hr_lt
  obtain ⟨hzc_eq, hnz_le⟩ := hr r hr_lt
  have hzc_nxt := zCount_applyStep hs (Z := rfZ.getD r 0) hab ha hb hc ka kb
  simp only [countNZSteps] at hnz_le
  refine ⟨?_, ?_⟩
  · rw [hspec.1, hzc_eq, hzc_nxt]
  · rw [hnz]; dsimp only [c] at *; omega

theorem rInv_pruned_impossible {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    {S nz zc : List Nat} {a b d remAfter : Nat} {ka kb : Bool}
    (hs : S.Pairwise (· < ·)) (ha : a ∈ S) (hb : b ∈ S) (hab : a < b)
    (hc : stepVal u Z d a b ∉ S)
    (rest : List (Nat × Nat × Nat × Bool × Bool))
    (hrest_len : rest.length ≤ remAfter)
    (hpor : PORSteps u Z (normZ u Z tab) (stepVal u Z d a b) a b d (applyStep S a b (stepVal u Z d a b) ka kb) rest)
    (hr : RInv u Z rfZ rfL S nz zc ((a, b, d, ka, kb) :: rest))
    (hnone : stepZc remAfter a b (stepVal u Z d a b) ka kb rfZ rfL (updNz u S a b (stepVal u Z d a b) rfZ nz) zc = none) :
    False := by
  let c := stepVal u Z d a b
  let nzNext := updNz u S a b c rfZ nz
  have ⟨hlen, hsub⟩ := rfSubOK_getD hRF
  suffices ∀ (Zs Ls nzs zcs : List Nat) (off : Nat),
      Zs.length = Ls.length →
      (∀ r < Zs.length,
        let Zr := Zs.getD r 0
        let Lr := Ls.getD r 0
        Zr ≤ full64 ∧ Zr &&& Z = Zr ∧ !trivW u Zr tab = true ∧ LowU u Zr tab Lr ∧
        zcs.getD r 0 = zCount S Zr ∧
        Lr ≤ nzs.getD r 0 + countNZSteps u Z Zr (applyStep S a b c ka kb) rest) →
      stepZc remAfter a b c ka kb Zs Ls nzs zcs = none → False by
    exact this rfZ rfL nzNext zc 0 hlen (fun r hr_lt => by
      obtain ⟨hZr, hZb, hnt, hlow⟩ := hsub r hr_lt
      obtain ⟨hzc_eq, hnz_le⟩ := hr r hr_lt
      have hnz := updNz_spec u S a b c rfZ nz r hr_lt
      simp only [countNZSteps] at hnz_le
      refine ⟨hZr, hZb, hnt, hlow, hzc_eq, ?_⟩
      rw [hnz]; dsimp only [c] at *; omega) hnone
  intro Zs
  induction Zs with
  | nil => intro Ls nzs zcs _ _ _ hn; simp [stepZc] at hn
  | cons Zr Zs ih =>
    intro Ls nzs zcs off hle hprops hn
    cases Ls with
    | nil => simp at hle
    | cons Lr Ls =>
      have h0 := hprops 0 (by simp)
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
      obtain ⟨hZr, hZb, hnt, _, hzc0, hnz0⟩ := h0
      have hzc_nxt := zCount_applyStep hs (Z := Zr) hab ha hb hc ka kb
      have htriv_le := zCount_le_trivSteps (u := u) (Zr := Zr) hZr hZb (by
        rw [← normZ_trivW u hZr, normZ_idem u hZr hZb, normZ_trivW u hZr]; exact hnt) hpor
      have hsplit := count_split_steps u Z Zr (applyStep S a b c ka kb) rest
      have hbound : (Lr - nzs.headD 0) + (zcs.headD 0 - (if !ka && trivW true Zr a then 1 else 0) -
          (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0)) ≤ remAfter := by
        have hz_eq : zcs.headD 0 = zCount S Zr := by cases zcs <;> simpa [List.getD] using hzc0
        have hn_eq : nzs.headD 0 = nzs[0]?.getD 0 := by cases nzs <;> rfl
        rw [hz_eq, hn_eq, ← hzc_nxt]
        dsimp only [c] at hzc_nxt htriv_le hsplit hnz0 ⊢
        omega
      unfold stepZc at hn; dsimp only at hn
      by_cases hlt : remAfter < Lr - nzs.headD 0 + (zcs.headD 0 - (if !ka && trivW true Zr a then 1 else 0) -
          (if !kb && trivW true Zr b then 1 else 0) + (if trivW true Zr c then 1 else 0))
      · exact absurd hbound (by omega)
      · simp only [hlt, ↓reduceIte] at hn
        cases hst : stepZc remAfter a b c ka kb Zs Ls nzs.tail zcs.tail with
        | some _ => rw [hst] at hn; simp at hn
        | none =>
          exact ih Ls nzs.tail zcs.tail (off + 1) (by simp at hle; omega) (fun r hr_lt => by
            have hr' := hprops (r + 1) (by simp at hr_lt ⊢; omega)
            have hz1 : zcs.tail.getD r 0 = zcs.getD (r + 1) 0 := by cases zcs <;> simp [List.getD]
            have hn1 : nzs.tail.getD r 0 = nzs.getD (r + 1) 0 := by cases nzs <;> simp [List.getD]
            rw [hz1, hn1]
            simp only [List.getD, List.getElem?_cons_succ] at hr' ⊢; exact hr') hst

theorem chk2Base_sound {u : Bool} {Z T a b : Nat} (h : chk2Base u Z T a b (opsCount u) = true)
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

theorem chk3Pair_sound {u : Bool} {Z T a b w : Nat} (hZ : Z ≤ full64)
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

theorem applyStep_two_eq_one {a b c T : Nat} (_ : a < b) (ka kb : Bool)
    (heq : applyStep [a, b] a b c ka kb = [T]) : c = T := by
  have hmem : c ∈ applyStep [a, b] a b c ka kb := mem_applyStep.mpr (Or.inl rfl)
  rw [heq, List.mem_singleton] at hmem
  exact hmem

theorem applyStep_three_to_two {x y z a b c : Nat}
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

theorem chkTree_sound {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {flip : Bool} {mask : Nat} {pts : List Nat} (hPM : ptsMaskOK u flip Z tab mask pts = true)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL) :
    ∀ (rem_k : Nat) (S nz zc : List Nat) (lkOut lkA lkB lkOp : Nat),
      chkTree u Z (normZ u Z tab) mask pts rfZ rfL rem_k S nz zc lkOut lkA lkB lkOp = true →
      NoPathFrom u Z tab rfZ rfL S nz zc lkOut lkA lkB lkOp rem_k := by
  intro rem_k
  induction rem_k with
  | zero =>
    intro S nz zc lkOut lkA lkB lkOp hchk steps hlen hpor _
    have hlen0 : steps = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hlen0; simp [PORSteps] at hpor; subst hpor
    unfold chkTree at hchk; simp at hchk
  | succ rk ih =>
    intro S nz zc lkOut lkA lkB lkOp hchk steps hlen hpor hr
    cases steps with
    | nil =>
      simp [PORSteps] at hpor; subst hpor
      unfold chkTree at hchk; simp at hchk
    | cons st0 rest =>
      rcases st0 with ⟨a, b, d, ka, kb⟩
      have hbd := porSteps_len_bound hpor
      simp only [List.length_cons] at hlen hbd
      have hm2 : 2 ≤ S.length := by
        rcases hpor with ⟨_, ha, hb, hab, _⟩
        cases S with | nil => simp at ha | cons _ xs =>
          cases xs with | nil => simp at ha hb; omega | cons _ _ => simp
      rcases hpor with ⟨hs, ha, hb, hab, hd, hntc, hcn, hpor_cond, hrest⟩
      unfold chkTree at hchk
      have hm0 : (S.length == 0) = false := by rw [beq_eq_false_iff_ne]; omega
      have hm1 : (S.length == 1) = false := by rw [beq_eq_false_iff_ne]; omega
      have hmle : ¬ (S.length - 1 > rk + 1) := by omega
      simp only [hm0, hm1, hmle, Bool.false_eq_true, ↓reduceIte] at hchk
      split_ifs at hchk with hrk2 hrk3
      · simp only [Bool.and_eq_true, beq_iff_eq] at hrk2
        have hlen1 : rest = [] := List.length_eq_zero_iff.mp (by omega)
        subst hlen1
        simp only [PORSteps] at hrest
        have heq_s : S = [a, b] := by
          have : S.length = 2 := hrk2.2
          rcases hS_eq : S with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
          · simp [hS_eq] at this
          · simp [hS_eq] at this
          · have hxy : x < y := List.rel_of_pairwise_cons (hS_eq ▸ hs) (by simp)
            rw [hS_eq] at ha hb
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | (exfalso; omega)
          · simp [hS_eq] at this
        subst heq_s
        exact absurd (applyStep_two_eq_one hab ka kb hrest) (chk2Base_sound hchk hd)
      · simp only [Bool.and_eq_true, beq_iff_eq] at hrk3
        have hlen1 : rest.length ≤ 1 := by omega
        have hn_len : (applyStep S a b (stepVal u Z d a b) ka kb).length ≤ 2 := by
          have hb2 := porSteps_len_bound hrest; omega
        have heq_s : ∃ x y z, S = [x, y, z] := by
          have : S.length = 3 := hrk3.2
          rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp at this
          exact ⟨x, y, z, rfl⟩
        rcases heq_s with ⟨x, y, z, rfl⟩
        obtain ⟨w, hw_case, hmem2⟩ := applyStep_three_to_two hs ha hb hab hcn ka kb hn_len
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          chk3Base, Bool.and_eq_true] at hchk
        have hlen_nxt : (applyStep [x, y, z] a b (stepVal u Z d a b) ka kb).length = 2 := by
          have hb2 := porSteps_len_bound hrest
          cases rest with
          | nil =>
            simp [PORSteps] at hrest
            have hmw : w ∈ [normZ u Z tab] := hrest ▸ (hmem2 w).mpr (Or.inr rfl)
            have hmc : stepVal u Z d a b ∈ [normZ u Z tab] := hrest ▸ (hmem2 _).mpr (Or.inl rfl)
            simp at hmw hmc
            rcases hw_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
              exact absurd (hmc.trans hmw.symm) (by intro h; rw [h] at hcn; exact hcn (by simp))
          | cons g2 r2 =>
            simp at hlen1
            subst hlen1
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
          rcases hmem_t with h | ⟨hmS, h1, h2⟩
          · exact h.symm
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
              rw [List.mem_filter]; refine ⟨hmS, ?_⟩
              simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
              exact ⟨h1, h2⟩
            rw [hfl0] at hin_f; simp at hin_f
        rcases hw_case with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · have hs3 := chk3Pair_sound hZ hchk.1.1 hd hd2
          rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hT2 hs3.2.1
          · exact absurd hT2 hs3.2.2
        · have hs3 := chk3Pair_sound hZ hchk.1.2 hd hd2
          rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hT2 hs3.2.1
          · exact absurd hT2 hs3.2.2
        · have hs3 := chk3Pair_sound hZ hchk.2 hd hd2
          rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hT2 hs3.2.1
          · exact absurd hT2 hs3.2.2
      · have ⟨hlenRF, _⟩ := rfSubOK_getD hRF
        have hstep_ops : ∀ a0 b0, a0 = a → b0 = b →
            chkOps u Z (normZ u Z tab) mask pts rfZ rfL rk S.length S nz zc lkOut lkA lkB lkOp a0 b0
              (chkTree u Z (normZ u Z tab) mask pts rfZ rfL rk) 0 (opsCount u) = true →
            False := by
          intro a0 b0 ha0 hb0 hops; rw [ha0, hb0] at hops
          suffices ∀ op cur, d ≥ op → d < op + cur →
              chkOps u Z (normZ u Z tab) mask pts rfZ rfL rk S.length S nz zc lkOut lkA lkB lkOp a b
                (chkTree u Z (normZ u Z tab) mask pts rfZ rfL rk) op cur = true → False from
            this 0 (opsCount u) (Nat.zero_le _) (by omega) hops
          intro op cur
          induction cur generalizing op with
          | zero => intro _ _ _; omega
          | succ k ih_op =>
            intro hge hlt hops_c
            unfold chkOps at hops_c
            rw [Bool.and_eq_true] at hops_c
            rcases Nat.eq_or_lt_of_le hge with hop | hgt
            · rw [hop] at hops_c
              have hok := hops_c.1
              have hpor_ok : ¬ ((lkOut != 0 && a != lkOut && b != lkOut) &&
                  !(lkA < a || (lkA == a && (lkB < b || (lkB == b && lkOp < d))))) = true := by
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
                  Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                  decide_eq_false_iff_not, not_lt]
                rintro ⟨⟨⟨hlo, hna⟩, hnb⟩, hbad⟩
                rcases hpor_cond with h | h | h | hlt | ⟨rfl, hrest_cond⟩ <;> simp_all <;> omega
              have hsk : ((lkOut != 0 && a != lkOut && b != lkOut) &&
                  !(lkA < a || (lkA == a && (lkB < b || (lkB == b && lkOp < d))))) = false :=
                Bool.eq_false_iff.mpr hpor_ok
              simp only [Bool.and_assoc] at hsk hok
              simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hok
              let c := stepVal u Z d a b
              have hc_nt : trivW u Z c = false := by
                change trivW u Z (stepVal u Z d a b) = false
                cases ht : trivW u Z (stepVal u Z d a b)
                · rfl
                · simp [ht] at hntc
              have hc_ne : S.any (· == c) = false := by
                simp only [List.any_eq_false, beq_iff_eq]
                intro w hw heq
                dsimp only [c] at heq
                exact hcn (heq ▸ hw)
              by_cases hcT : (stepVal u Z d a b == normZ u Z tab) = true
              · simp only [hcT, ↓reduceIte] at hok; exact Bool.noConfusion hok
              · dsimp only [c] at hc_nt hc_ne
                simp only [hcT, Bool.false_eq_true, ↓reduceIte, hc_nt, Bool.false_or, hc_ne] at hok
                suffices ∀ kps, (ka, kb) ∈ kps →
                    chkKps u Z (normZ u Z tab) mask pts rfZ rfL rk S.length S a b c
                      (updNz u S a b c rfZ nz) zc d (chkTree u Z (normZ u Z tab) mask pts rfZ rfL rk) kps = true →
                    False from
                  this kpList (by cases ka <;> cases kb <;> simp [kpList]) hok
                intro kps
                induction kps with
                | nil => intro hm _; simp at hm
                | cons kp1 kprest ih_kp =>
                  intro hm_kp hkp
                  unfold chkKps at hkp
                  rw [Bool.and_eq_true] at hkp
                  rcases List.mem_cons.mp hm_kp with rfl | hm_rest
                  · have hok1 := hkp.1
                    have hbr := porSteps_len_bound hrest
                    have hc_ins : c ∉ S.filter (fun w => (w != a || ka) && (w != b || kb)) :=
                      fun h => hcn (List.mem_filter.mp h).1
                    have hln_nxt : (applyStep S a b c ka kb).length =
                        (S.filter (fun w => (w != a || ka) && (w != b || kb))).length + 1 :=
                      length_insSort_fresh hc_ins
                    have hlf := (length_filter_erase2 (nodup_of_pairwise hs) (Nat.ne_of_lt hab) ha hb ka kb).1
                    have hS2 : 2 ≤ S.length := by
                      have : ∀ L : List Nat, a ∈ L → b ∈ L → a < b → 2 ≤ L.length := by
                        rintro (_ | ⟨x, _ | ⟨y, ys⟩⟩) h1 h2 hlt <;> simp at h1 h2 ⊢ <;> omega
                      exact this S ha hb hab
                    have hcost_ok : ¬ (((if ka then 1 else 0) + (if kb then 1 else 0)) > rk + 1 - (S.length - 1)) := by
                      dsimp only [c] at hln_nxt
                      rw [hln_nxt, hlf] at hbr
                      cases ka <;> cases kb <;> simp at hbr ⊢ <;> omega
                    simp only [hcost_ok, ↓reduceIte] at hok1
                    cases hzc_opt : stepZc rk a b c ka kb rfZ rfL (updNz u S a b c rfZ nz) zc with
                    | none => exact rInv_pruned_impossible hZ hRF hs ha hb hab hcn rest (by omega) hrest hr hzc_opt
                    | some zcNext =>
                      rw [hzc_opt] at hok1
                      simp only at hok1
                      split_ifs at hok1 with hval
                      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hval
                        exact validOK_false_no_por hZ hPM (fun _ h => h) hval.2 hrest
                      · exact ih (applyStep S a b c ka kb) (updNz u S a b c rfZ nz) zcNext c a b d hok1
                          rest (by omega) hrest (rInv_step hlenRF hs ha hb hab hcn rest hr hzc_opt)
                  · exact ih_kp hm_rest hkp.2
            · exact ih_op (op + 1) (by omega) (by omega) hops_c.2
        have hwalk_all : ∀ xs : List Nat, xs.Pairwise (· < ·) → a ∈ xs → b ∈ xs →
            chkAllPairs u Z (normZ u Z tab) mask pts rfZ rfL rk S.length S nz zc lkOut lkA lkB lkOp
              (chkTree u Z (normZ u Z tab) mask pts rfZ rfL rk) xs = true → False := by
          intro xs
          induction xs with
          | nil => intro _ hax _ _; simp at hax
          | cons x0 bs ih_xs =>
            intro hpw hax hbx hall
            unfold chkAllPairs at hall
            rw [Bool.and_eq_true] at hall
            have hx0_lt : ∀ y ∈ bs, x0 < y := fun y hy => List.rel_of_pairwise_cons hpw hy
            have hpw_bs := (List.pairwise_cons.mp hpw).2
            simp only [List.mem_cons] at hax hbx
            rcases hax with rfl | ha_bs
            · rcases hbx with rfl | hb_bs
              · omega
              · suffices ∀ ys : List Nat, b ∈ ys →
                    chkPairsWith u Z (normZ u Z tab) mask pts rfZ rfL rk S.length S nz zc lkOut lkA lkB lkOp a
                      (chkTree u Z (normZ u Z tab) mask pts rfZ rfL rk) ys = true → False from
                  this bs hb_bs hall.1
                intro ys; induction ys with
                | nil => intro hby _; simp at hby
                | cons y0 ys' ih_ys =>
                  intro hby hp_w
                  unfold chkPairsWith at hp_w
                  rw [Bool.and_eq_true] at hp_w
                  rcases List.mem_cons.mp hby with rfl | hy_ys
                  · exact hstep_ops a b rfl rfl hp_w.1
                  · exact ih_ys hy_ys hp_w.2
            · rcases hbx with rfl | hb_bs
              · exact absurd (hx0_lt a ha_bs) (by omega)
              · exact ih_xs hpw_bs ha_bs hb_bs hall.2
        exact hwalk_all S hs ha hb hchk

def rootFail (rfZ rfL cur : List Nat) (k : Nat) : Bool :=
  (List.zip rfZ rfL).any (fun r => k < r.2 + zCount cur r.1)

def chkSubsDirect (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) (k : Nat) :
    List Nat → List Nat → Bool
  | rem, cur =>
    if !validOK u Z mask (cur ++ rem) pts then true
    else match rem with
      | [] =>
        if cur.isEmpty || cur.length - 1 > k || rootFail rfZ rfL cur k then true
        else
          chkTree u Z target mask pts rfZ rfL k cur
            (List.replicate rfZ.length 0) (rfZ.map (zCount cur)) 0 0 0 0
      | v :: vs =>
        chkSubsDirect u Z target mask pts rfZ rfL k vs cur &&
        chkSubsDirect u Z target mask pts rfZ rfL k vs (cur ++ [v])

theorem rInv_init {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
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

theorem rootFail_impossible {u : Bool} {Z tab k : Nat} (hZ : Z ≤ full64)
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

theorem chkSubsDirect_sound {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {flip : Bool} {mask : Nat} {pts : List Nat} (hPM : ptsMaskOK u flip Z tab mask pts = true)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    (k : Nat) :
    ∀ (rem cur : List Nat),
      (cur ++ rem).Pairwise (· < ·) →
      chkSubsDirect u Z (normZ u Z tab) mask pts rfZ rfL k rem cur = true →
      ∀ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀.Pairwise (· < ·) → (∀ w ∈ S₀, w ∈ varsSorted u Z) →
        (∀ w ∈ cur, w ∈ S₀) → (∀ w ∈ S₀, w ∈ cur ++ rem) →
        steps.length ≤ k →
        PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps → False := by
  intro rem
  induction rem with
  | nil =>
    intro cur hcpw hchk S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    have hcur_pw : cur.Pairwise (· < ·) := by simpa using hcpw
    have hS0_eq : S₀ = cur := pairwise_eq_of_mem_iff hS0pw hcur_pw (fun w => ⟨fun h => by simpa using hS0c w h, hcurS w⟩)
    subst hS0_eq
    unfold chkSubsDirect at hchk
    split_ifs at hchk with hv hbad
    · simp only [Bool.not_eq_true'] at hv
      exact validOK_false_no_por hZ hPM (fun _ h => h) (by simpa using hv) hpor
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with (hce | hmlen) | hrf
      · have hce2 : S₀ = [] := List.isEmpty_iff.mp hce
        subst hce2
        cases steps with | nil => simp [PORSteps] at hpor | cons g _ => rcases hpor with ⟨_, ha, _⟩; simp at ha
      · have hbd := porSteps_len_bound hpor; omega
      · exact rootFail_impossible hZ hRF hS0pw hS0v hlen hpor hrf
    · exact chkTree_sound hZ hPM hRF k S₀ (List.replicate rfZ.length 0) (rfZ.map (zCount S₀))
        0 0 0 0 hchk steps hlen hpor (rInv_init hZ hRF hS0pw hS0v hpor)
  | cons v vs ih =>
    intro cur hcpw hchk S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    unfold chkSubsDirect at hchk; dsimp only at hchk
    split_ifs at hchk with hv
    · simp only [Bool.not_eq_true'] at hv
      exact validOK_false_no_por hZ hPM hS0c (by simpa using hv) hpor
    · rw [Bool.and_eq_true] at hchk
      have hpw_skip : (cur ++ vs).Pairwise (· < ·) := by
        refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hcpw).1,
          (List.pairwise_cons.mp (List.pairwise_append.mp hcpw).2.1).2, fun a ha b hb => ?_⟩
        exact (List.pairwise_append.mp hcpw).2.2 a ha b (List.mem_cons_of_mem _ hb)
      have hpw_keep : ((cur ++ [v]) ++ vs).Pairwise (· < ·) := by
        have heq : (cur ++ [v]) ++ vs = cur ++ v :: vs := by simp [List.append_assoc]
        rw [heq]; exact hcpw
      by_cases hvS : v ∈ S₀
      · exact ih (cur ++ [v]) hpw_keep hchk.2 S₀ steps hS0pw hS0v
          (fun w hw => by simp at hw; rcases hw with hw | rfl; exact hcurS w hw; exact hvS)
          (fun w hw => by have hw1 := hS0c w hw; simp at hw1 ⊢; tauto) hlen hpor
      · exact ih cur hpw_skip hchk.1 S₀ steps hS0pw hS0v hcurS
          (fun w hw => by
            have hw1 := hS0c w hw; simp at hw1 ⊢
            rcases hw1 with hw_c | rfl | hw_vs
            · left; exact hw_c
            · exact absurd hw hvS
            · right; exact hw_vs) hlen hpor

def baseOK (u flip : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat) : Bool :=
  !(full64 < Z) &&
  !trivW u Z tab &&
  !(varsSorted u Z).any (· == normZ u Z tab) &&
  (rfZ.length == rfL.length) &&
  rfZ.all (fun Zr => !(full64 < Zr) && (Zr &&& Z == Zr) && !trivW u Zr tab) &&
  ptsMaskOK u flip Z tab mask pts

def checkLowU (u : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat) (k : Nat) : Bool :=
  chkSubsDirect u Z (normZ u Z tab) mask pts rfZ rfL k (varsSorted u Z) []

theorem prove_lowU (u flip : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat) (k : Nat)
    (hB : baseOK u flip Z tab mask pts rfZ rfL = true)
    (hSub : RFSubOK u Z tab rfZ rfL)
    (hChk : checkLowU u Z tab mask pts rfZ rfL k = true) :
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
  unfold checkLowU at hChk
  exact chkSubsDirect_sound hZ hPM hSub k (varsSorted u Z) [] (dedupSort_pairwise (varsOf u Z)) hChk
    S₀ steps hS0pw hS0 (fun _ h => by simp at h) (fun w hw => by simpa using hS0 w hw) (by omega) hpor

def NoPathJob (u : Bool) (Z tab : Nat) (rfZ rfL : List Nat)
    (j : List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat) : Prop :=
  NoPathFrom u Z tab rfZ rfL j.1 j.2.1 j.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2.1 j.2.2.2.2.2.2.2 j.2.2.2.1

def chkJobs (u : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat)
    (jobs : List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  jobs.all (fun j =>
    chkTree u Z (normZ u Z tab) mask pts rfZ rfL j.2.2.2.1 j.1 j.2.1 j.2.2.1
      j.2.2.2.2.1 j.2.2.2.2.2.1 j.2.2.2.2.2.2.1 j.2.2.2.2.2.2.2)

theorem chkJobs_sound {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {flip : Bool} {mask : Nat} {pts : List Nat} (hPM : ptsMaskOK u flip Z tab mask pts = true)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    (jobs : List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat))
    (h : chkJobs u Z tab mask pts rfZ rfL jobs = true) :
    ∀ j ∈ jobs, NoPathJob u Z tab rfZ rfL j := by
  intro j hj
  exact chkTree_sound hZ hPM hRF _ _ _ _ _ _ _ _ ((List.all_eq_true.mp h) j hj)

def chkSubsCollect (u : Bool) (Z target mask : Nat) (pts rfZ rfL : List Nat) (k : Nat) :
    List Nat → List Nat →
    List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat) →
    Option (List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat))
  | rem, cur, jobs =>
    if !validOK u Z mask (cur ++ rem) pts then some jobs
    else match rem with
      | [] =>
        if cur.isEmpty || cur.length - 1 > k || rootFail rfZ rfL cur k then some jobs
        else match jobs with
          | [] => none
          | j :: js =>
            if j == (cur, List.replicate rfZ.length 0, rfZ.map (zCount cur), k, 0, 0, 0, 0) then some js
            else none
      | v :: vs =>
        match chkSubsCollect u Z target mask pts rfZ rfL k vs cur jobs with
        | none => none
        | some j1 => chkSubsCollect u Z target mask pts rfZ rfL k vs (cur ++ [v]) j1

theorem chkSubsCollect_sound {u : Bool} {Z tab : Nat} (hZ : Z ≤ full64)
    {flip : Bool} {mask : Nat} {pts : List Nat} (hPM : ptsMaskOK u flip Z tab mask pts = true)
    {rfZ rfL : List Nat} (hRF : RFSubOK u Z tab rfZ rfL)
    (k : Nat) :
    ∀ (rem cur : List Nat)
      (jobs jobs' : List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat)),
      (cur ++ rem).Pairwise (· < ·) →
      chkSubsCollect u Z (normZ u Z tab) mask pts rfZ rfL k rem cur jobs = some jobs' →
      (∀ j ∈ jobs, NoPathJob u Z tab rfZ rfL j) →
      ∀ (S₀ : List Nat) (steps : List (Nat × Nat × Nat × Bool × Bool)),
        S₀.Pairwise (· < ·) → (∀ w ∈ S₀, w ∈ varsSorted u Z) →
        (∀ w ∈ cur, w ∈ S₀) → (∀ w ∈ S₀, w ∈ cur ++ rem) →
        steps.length ≤ k →
        PORSteps u Z (normZ u Z tab) 0 0 0 0 S₀ steps → False := by
  intro rem
  induction rem with
  | nil =>
    intro cur jobs jobs' hcpw hchk hJOK S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    have hcur_pw : cur.Pairwise (· < ·) := by simpa using hcpw
    have hS0_eq : S₀ = cur := pairwise_eq_of_mem_iff hS0pw hcur_pw (fun w => ⟨fun h => by simpa using hS0c w h, hcurS w⟩)
    subst hS0_eq
    unfold chkSubsCollect at hchk
    split_ifs at hchk with hv hbad
    · simp only [Bool.not_eq_true'] at hv
      exact validOK_false_no_por hZ hPM (fun _ h => h) (by simpa using hv) hpor
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with (hce | hmlen) | hrf
      · have hce2 : S₀ = [] := List.isEmpty_iff.mp hce
        subst hce2
        cases steps with | nil => simp [PORSteps] at hpor | cons g _ => rcases hpor with ⟨_, ha, _⟩; simp at ha
      · have hbd := porSteps_len_bound hpor; omega
      · exact rootFail_impossible hZ hRF hS0pw hS0v hlen hpor hrf
    · cases jobs with
      | nil => simp at hchk
      | cons j js =>
        simp only at hchk
        split_ifs at hchk with heq
        have hjeq := beq_iff_eq.mp heq
        have hnj := hJOK j List.mem_cons_self
        rw [hjeq] at hnj
        exact hnj steps hlen hpor (rInv_init hZ hRF hS0pw hS0v hpor)
  | cons v vs ih =>
    intro cur jobs jobs' hcpw hchk hJOK S₀ steps hS0pw hS0v hcurS hS0c hlen hpor
    unfold chkSubsCollect at hchk; dsimp only at hchk
    split_ifs at hchk with hv
    · simp only [Bool.not_eq_true'] at hv
      exact validOK_false_no_por hZ hPM hS0c (by simpa using hv) hpor
    · cases hc1 : chkSubsCollect u Z (normZ u Z tab) mask pts rfZ rfL k vs cur jobs with
      | none => rw [hc1] at hchk; simp at hchk
      | some j1 =>
        have hJ1 : ∀ j ∈ j1, NoPathJob u Z tab rfZ rfL j := by
          suffices ∀ (rm cr : List Nat) jb jb',
              chkSubsCollect u Z (normZ u Z tab) mask pts rfZ rfL k rm cr jb = some jb' →
              ∃ pref, jb = pref ++ jb' from by
            obtain ⟨pref, hpf⟩ := this vs cur jobs j1 hc1
            intro j hj; exact hJOK j (by rw [hpf]; simp [hj])
          intro rm; induction rm with
          | nil =>
            intro cr jb jb' hs
            unfold chkSubsCollect at hs
            split_ifs at hs
            · injection hs with h0; subst_vars; exact ⟨[], rfl⟩
            · injection hs with h0; subst_vars; exact ⟨[], rfl⟩
            · cases jb with | nil => simp at hs | cons jx jxs =>
                simp only at hs; split_ifs at hs
                injection hs with h0; subst h0; exact ⟨[jx], by simp⟩
          | cons x xs ihx =>
            intro cr jb jb' hs
            unfold chkSubsCollect at hs
            by_cases hv2 : (!validOK u Z mask (cr ++ x :: xs) pts) = true
            · simp only [hv2, ↓reduceIte] at hs; injection hs with h0; subst h0; exact ⟨[], rfl⟩
            · simp only [hv2, Bool.false_eq_true, ↓reduceIte] at hs
              cases hs1 : chkSubsCollect u Z (normZ u Z tab) mask pts rfZ rfL k xs cr jb with
              | none => rw [hs1] at hs; simp at hs
              | some jM =>
                rw [hs1] at hs
                obtain ⟨p1, hp1⟩ := ihx cr jb jM hs1
                obtain ⟨p2, hp2⟩ := ihx (cr ++ [x]) jM jb' hs
                exact ⟨p1 ++ p2, by rw [hp1, hp2, List.append_assoc]⟩
        have hpw_skip : (cur ++ vs).Pairwise (· < ·) := by
          refine List.pairwise_append.mpr ⟨(List.pairwise_append.mp hcpw).1,
            (List.pairwise_cons.mp (List.pairwise_append.mp hcpw).2.1).2, fun a ha b hb => ?_⟩
          exact (List.pairwise_append.mp hcpw).2.2 a ha b (List.mem_cons_of_mem _ hb)
        have hpw_keep : ((cur ++ [v]) ++ vs).Pairwise (· < ·) := by
          have heq : (cur ++ [v]) ++ vs = cur ++ v :: vs := by simp [List.append_assoc]
          rw [heq]; exact hcpw
        by_cases hvS : v ∈ S₀
        · rw [hc1] at hchk
          exact ih (cur ++ [v]) j1 jobs' hpw_keep hchk hJ1 S₀ steps hS0pw hS0v
            (fun w hw => by simp at hw; rcases hw with hw | rfl; exact hcurS w hw; exact hvS)
            (fun w hw => by have hw1 := hS0c w hw; simp at hw1 ⊢; tauto) hlen hpor
        · exact ih cur jobs j1 hpw_skip hc1 hJOK S₀ steps hS0pw hS0v hcurS
            (fun w hw => by
              have hw1 := hS0c w hw; simp at hw1 ⊢
              rcases hw1 with hw_c | rfl | hw_vs
              · left; exact hw_c
              · exact absurd hw hvS
              · right; exact hw_vs) hlen hpor

theorem prove_lowU_jobs (u flip : Bool) (Z tab mask : Nat) (pts rfZ rfL : List Nat) (k : Nat)
    (jobs : List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat))
    (hB : baseOK u flip Z tab mask pts rfZ rfL = true)
    (hSub : RFSubOK u Z tab rfZ rfL)
    (hCol : (chkSubsCollect u Z (normZ u Z tab) mask pts rfZ rfL k (varsSorted u Z) [] jobs).isSome = true)
    (hJobs : ∀ j ∈ jobs, NoPathJob u Z tab rfZ rfL j) :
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
  rcases Option.isSome_iff_exists.mp hCol with ⟨j1, hsome⟩
  exact chkSubsCollect_sound hZ hPM hSub k (varsSorted u Z) [] jobs j1
    (dedupSort_pairwise (varsOf u Z)) hsome hJobs S₀ steps hS0pw hS0 (fun _ h => by simp at h)
    (fun w hw => by simpa using hS0 w hw) (by omega) hpor

theorem nbeq_eq (a b : Nat) : Nat.beq a b = (a == b) := rfl

theorem nbeq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem nblt_false {a b : Nat} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

def anyEq (c : Nat) : List Nat → Bool
  | [] => false
  | w :: ws => Nat.beq w c || anyEq c ws

theorem anyEq_false_not_mem {c : Nat} : ∀ {S : List Nat}, anyEq c S = false → c ∉ S
  | [], _ => by simp
  | w :: ws, h => by
    unfold anyEq at h
    rw [Bool.or_eq_false_iff, nbeq_false] at h
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1 rfl
    · exact anyEq_false_not_mem h.2 hm'

def anyEqZ (u : Bool) (Zr cz czi : Nat) : List Nat → Bool
  | [] => false
  | w :: ws =>
    let wz := w &&& Zr
    Nat.beq wz cz || (u && Nat.beq wz czi) || anyEqZ u Zr cz czi ws

theorem eqZ_eq_fast (u : Bool) (Zr c w : Nat) :
    eqZ u Zr c w = (Nat.beq (w &&& Zr) (c &&& Zr) || (u && Nat.beq (w &&& Zr) ((c &&& Zr) ^^^ Zr))) := by
  unfold eqZ; dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq]
  have hxor : (c &&& Zr) = (w &&& Zr) ^^^ Zr ↔ (w &&& Zr) = (c &&& Zr) ^^^ Zr := by
    constructor <;> intro h <;> rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [eq_comm (a := c &&& Zr) (b := w &&& Zr), hxor]

theorem anyEqZ_eq_any (u : Bool) (Zr c : Nat) :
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

theorem isTrivFast_eq {u : Bool} {Zr a b c : Nat} {S : List Nat} (ha : a ∈ S) (hb : b ∈ S) :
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

theorem testBit_eq_and_pow2 (w p : Nat) :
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

theorem sepPairOKM_eq (Z p : Nat) :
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

theorem covPairOKM_eq (p zeros : Nat) :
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

theorem validFailAt_no_por {u flip : Bool} {Z tab mask idx : Nat} {pts mpts S : List Nat}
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

theorem chk1R_spec (u : Bool) (rk a b c : Nat) (ka kb : Bool) (S : List Nat) :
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

theorem chk1R_no_por {u : Bool} {Z tab : Nat}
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

theorem updNzFast_eq {u : Bool} {S : List Nat} {a b c : Nat} (ha : a ∈ S) (hb : b ∈ S) :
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

theorem updZcFast_getD (a b c : Nat) (ka kb : Bool) :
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

theorem rInv_step_fast {u : Bool} {Z : Nat}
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

def unp10 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    (w % 64) :: ((w / 64) % 64) :: ((w / 4096) % 64) :: ((w / 262144) % 64) :: ((w / 16777216) % 64) ::
    ((w / 1073741824) % 64) :: ((w / 68719476736) % 64) :: ((w / 4398046511104) % 64) ::
    ((w / 281474976710656) % 64) :: ((w / 18014398509481984) % 64) :: unp10 ws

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

theorem chkTreeT_sound {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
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

theorem chkSubsT_sound {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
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

theorem prove_lowU_T (u flip : Bool) (Z tab mask : Nat) (pts mpts rfZ rfL : List Nat) (k : Nat) (trP : List Nat)
    (hB : baseOK u flip Z tab mask pts rfZ rfL = true)
    (hmpts : mpts = pts.map (2 ^ ·))
    (hSub : RFSubOK u Z tab rfZ rfL)
    (hChk : (chkSubsT u Z (normZ u Z tab) mask pts mpts rfZ rfL k (varsSorted u Z) [] (unp10 trP)).isSome = true) :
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
  exact chkSubsT_sound hZ hPM hmpts hSub k (varsSorted u Z) [] (unp10 trP)
    (dedupSort_pairwise (varsOf u Z)) hChk S₀ steps hS0pw hS0 (fun _ h => by simp at h)
    (fun w hw => by simpa using hS0 w hw) (by omega) hpor

def chkJobsT (u : Bool) (Z tab mask : Nat) (mpts rfZ rfL : List Nat) :
    List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], tr => some tr
  | (S, nz, zc, rem_k, lkOut, lkA, lkB, lkOp) :: js, tr =>
    match chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rem_k S nz zc lkOut lkA lkB lkOp tr with
    | none => none
    | some tr1 => chkJobsT u Z tab mask mpts rfZ rfL js tr1

theorem chkJobsT_sound {u flip : Bool} {Z tab mask : Nat} {pts mpts rfZ rfL : List Nat}
    (hZ : Z ≤ full64) (hPM : ptsMaskOK u flip Z tab mask pts = true)
    (hmpts : mpts = pts.map (2 ^ ·)) (hRF : RFSubOK u Z tab rfZ rfL) :
    ∀ (jobs : List (List Nat × List Nat × List Nat × Nat × Nat × Nat × Nat × Nat)) (tr : List Nat),
      (chkJobsT u Z tab mask mpts rfZ rfL jobs tr).isSome = true →
      ∀ j ∈ jobs, NoPathJob u Z tab rfZ rfL j
  | [], _, _, _, hj => by simp at hj
  | (S, nz, zc, rem_k, lkOut, lkA, lkB, lkOp) :: js, tr, h, j, hj => by
    unfold chkJobsT at h
    cases ht : chkTreeT u Z (normZ u Z tab) mask mpts rfZ rfL rem_k S nz zc lkOut lkA lkB lkOp tr with
    | none => rw [ht] at h; simp at h
    | some tr1 =>
      rw [ht] at h
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact chkTreeT_sound hZ hPM hmpts hRF rem_k S nz zc lkOut lkA lkB lkOp tr (by simp [ht])
      · exact chkJobsT_sound hZ hPM hmpts hRF js tr1 h j hj'

theorem lowU_to_circ_lb {u : Bool} {tab V : Nat} (hLow : LowU u full64 tab V)
    (hnt : !trivW u full64 tab = true) :
    ∀ C : Circuit, FanInTwo C →
      (u = false → ∀ g ∈ C.gates, isNotG g = false) →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf tab x) →
      V ≤ C.gates.countP (fun g => !isNotG g) := by
  intro C hF hno hcmp
  obtain ⟨P, hPlen, hP⟩ := circuit_to_ValidProg hF hno hcmp hnt
  exact le_trans (hLow P hP) hPlen

theorem thm_nm2 {tab V p0 p1 p2 p3 : Nat}
    (gs : List (Nat × Nat × Nat)) (out : Nat)
    (hU : checkCirc gs out tab = true) (hV : gs.length = V)
    (hp0 : p0 < 64) (hp1 : p1 < 64) (hp2 : p2 < 64) (hp3 : p3 < 64)
    (h01 : p0 &&& p1 = p0) (h12 : p1 &&& p2 = p1) (h23 : p2 &&& p3 = p2)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (ht2 : tab.testBit p2 = true) (ht3 : tab.testBit p3 = false)
    (hnt : !trivW true full64 tab = true)
    (hLow : LowU true full64 tab (V - 2)) :
    HasCircuitSize 6 (fOf tab) V ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tab) t → V ≤ t := by
  refine ⟨hV ▸ upper_of_check hU, ?_⟩
  rintro t ⟨C, hF, ht, hcmp⟩
  have hn2 := markov2_of_chain hF hcmp hp0 hp1 hp2 hp3 h01 h12 h23 ht0 ht1 ht2 ht3
  have hbin := lowU_to_circ_lb hLow hnt C hF (fun h => by cases h) hcmp
  have hsp := countP_split C.gates
  change C.gates.length ≤ t at ht
  omega

theorem thm_nm1 {tab V p0 p1 : Nat}
    (gs : List (Nat × Nat × Nat)) (out : Nat)
    (hU : checkCirc gs out tab = true) (hV : gs.length = V)
    (hp0 : p0 < 64) (hp1 : p1 < 64) (h01 : p0 &&& p1 = p0)
    (ht0 : tab.testBit p0 = true) (ht1 : tab.testBit p1 = false)
    (hnt : !trivW true full64 tab = true)
    (hLow : LowU true full64 tab (V - 1)) :
    HasCircuitSize 6 (fOf tab) V ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tab) t → V ≤ t := by
  refine ⟨hV ▸ upper_of_check hU, ?_⟩
  rintro t ⟨C, hF, ht, hcmp⟩
  have hn1 := markov1_of_pair hF hcmp hp0 hp1 h01 ht0 ht1
  have hbin := lowU_to_circ_lb hLow hnt C hF (fun h => by cases h) hcmp
  have hsp := countP_split C.gates
  change C.gates.length ≤ t at ht
  omega

theorem thm_mono {tab V : Nat}
    (gs : List (Nat × Nat × Nat)) (out : Nat)
    (hU : checkCirc gs out tab = true) (hV : gs.length = V)
    (hnt0 : !trivW false full64 tab = true)
    (hnt1 : !trivW true full64 tab = true)
    (hLowM : LowU false full64 tab V)
    (hLowF : LowU true full64 tab (V - 1)) :
    HasCircuitSize 6 (fOf tab) V ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tab) t → V ≤ t := by
  refine ⟨hV ▸ upper_of_check hU, ?_⟩
  rintro t ⟨C, hF, ht, hcmp⟩
  change C.gates.length ≤ t at ht
  by_cases hmono : ∀ g ∈ C.gates, isNotG g = false
  · have hbin := lowU_to_circ_lb hLowM hnt0 C hF (fun _ => hmono) hcmp
    have h0 : C.gates.countP isNotG = 0 := by
      by_contra hne
      obtain ⟨g, hg, hgn⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hne)
      rw [hmono g hg] at hgn; exact Bool.noConfusion hgn
    have hsp := countP_split C.gates
    omega
  · push Not at hmono
    obtain ⟨g, hg, hgn⟩ := hmono
    have hnt_pos : 1 ≤ C.gates.countP isNotG :=
      List.countP_pos_iff.mpr ⟨g, hg, by cases hc : isNotG g <;> simp_all⟩
    have hbin := lowU_to_circ_lb hLowF hnt1 C hF (fun h => by cases h) hcmp
    have hsp := countP_split C.gates
    omega

def tabT : Nat := 18442185279521358799
def witG : List (Nat × Nat × Nat) := [(0, 5, 0), (2, 3, 0), (1, 1, 2), (1, 3, 6), (1, 8, 6), (0, 4, 9), (1, 5, 7), (1, 1, 11), (2, 10, 0), (0, 13, 12), (1, 14, 15)]
def rf_f_0_pts : List Nat := [9, 43, 47]
def rf_f_0_Z : List Nat := []
def rf_f_0_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_0 : LowU true 186916976765440 tabT 4 :=
  prove_lowU true false 186916976765440 tabT 37383395387392 rf_f_0_pts rf_f_0_Z rf_f_0_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_1_pts : List Nat := [11, 13, 15, 21, 41, 45]
def rf_f_1_Z : List Nat := [186916976765440]
def rf_f_1_L : List Nat := [4]
def rf_f_1_mpts : List Nat := [2048, 8192, 32768, 2097152, 2199023255552, 35184372088832]
def rf_f_1_tr : List Nat := [585468021368572096, 594477349845073985, 576601524151785600, 594479651947022528, 576605922207205376, 27023934226829313, 9009467534479361, 9009398295183395, 594481748419690528, 585468021377208321, 27024071674703873, 288278741921793, 9009467584806944, 9431610768490592, 27866057591101665, 9853892464607233, 9009604973428768, 648524943436546144, 585470327245647873, 9713086316548131, 612929458126848096, 9007269618515968, 9009604973441057, 288072600125474, 9290873842040865, 9572485695799392, 576467487349149728, 9851728338223105, 9154534349877280, 576601526307653632, 27021701925570816, 422214075685184, 18436647481770081, 630644720762095680, 666673517781059776, 140771857795072, 576465255585284130, 576601527381133312, 576614718299701313, 6665814411328, 9853823225303072, 288278741913632, 9009467534483488, 18438810023231584, 142936537436161, 9853891944775715, 9009398814871652, 439806261854244, 640357874656221409, 9009398295183360, 9853823745146913, 435408215343137, 657527744644776032, 10293903349645344, 594481749493418016, 27023934234827009, 9853823761915905, 9009398815010848, 422214109364260, 9009604461854816, 576463124736114723, 576601525233649792, 27021701917589505, 576460753930819584, 576614718291318848, 576619116345952320, 576605922207205632, 27024002954446848, 594479619206283265, 9288777319057408, 9009398831775777, 594620287438684192, 576619081987262528, 18449839482994753, 576605925427644416, 145137162262528, 630649084465645760, 576601524151785728, 28147600758671616, 594620286356162624, 27021666484092929, 648659118197835904, 576467349398620160, 594620326076628993, 9851662311098624, 422214092587040, 18300271558131808, 576601524160169984, 9009604461854785, 9851727264481313, 9570149745168416, 576467418629668897, 9009467534487553, 9290873254842401, 426612122320930, 10135504880275488, 18454237520476449, 18449805122734080, 576601524160694272, 594615923743131648, 28147600750673921, 594615923743131840, 576601490891472896, 630644719689402368, 27866125781960768, 594629084068190208, 594620320715900928, 28147600750673921, 576619117419956544, 576467418679871520, 27021705138798593, 9570149761816640, 576467418629668896, 9290873791721473, 9009398815006720, 9009604461592673, 9009604990205985, 27591214110998561, 27021668094705665, 288348551778400, 576619082514696419, 630644719689138241, 27303175828539456, 576463226817351712, 576601524151785664, 648672316633122880, 10139764975995072, 630510546512382048, 630644685857102081, 27303175828539456, 9853892464478272, 9851728338223136, 576601528455923712, 630644720754114561, 594629116800534720, 594481816627316736, 9009535725733888, 422214109372448, 9290873254838305, 426612122320931, 612491855199875107, 431045073700864, 648663516235956320, 576467555556788224, 576462985695332352, 9288744561684480, 9009673692905507, 639937791984140384, 288141302827200, 9009467534487584, 27023797341257764, 576603791903430912, 630510890126415873, 9009673692905472, 576463020072370272, 422246834243648, 9853823216517219, 444204308365347, 143393]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_1 : LowU true 48037663028718080 tabT 6 :=
  prove_lowU_T true true 48037663028718080 tabT 48000279631233536 rf_f_1_pts rf_f_1_mpts rf_f_1_Z rf_f_1_L 5 rf_f_1_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_2_pts : List Nat := [11, 33, 41]
def rf_f_2_Z : List Nat := []
def rf_f_2_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_2 : LowU true 11038065953290 tabT 4 :=
  prove_lowU true true 11038065953290 tabT 8830452761098 rf_f_2_pts rf_f_2_Z rf_f_2_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_3_pts : List Nat := [11, 21, 29, 31, 33, 41]
def rf_f_3_Z : List Nat := [11038065953290]
def rf_f_3_L : List Nat := [4]
def rf_f_3_mpts : List Nat := [2048, 2097152, 536870912, 2147483648, 8589934592, 2199023255552]
def rf_f_3_tr : List Nat := [603482419878053952, 576463020054544449, 594615923735009344, 576465254511544320, 594615923743131648, 27305271764586497, 9290873791709185, 10135366921490464, 594481817139154976, 603763894863396865, 147403822989313, 9290873791582305, 9290873791709217, 27021701917577248, 142937048488000, 9291079430307840, 9009398814871649, 426611585450017, 585470189773129824, 9150136346353698, 9572417487765601, 27024072219164704, 594477351463948289, 576601525225527424, 140772930226240, 576601490890950656, 426644879968256, 612630321178869857, 594481816627841024, 576605922198425601, 9288710210193472, 9290873858818080, 28429076801126432, 426612138973248, 9007269601738752, 9009398831775776, 9009742412382241, 140738042134565, 9009467014647840, 288141319733281, 9009467534475296, 576605887863717985, 576605922206679105, 576601490891212800, 426644880230400, 576465220705452129, 9147971664871522, 576614719365060672, 576601489800169536, 630510613637892096, 9433845200191489, 576601490890950656, 594633515921053760, 27303176902543424, 576463264867813376, 18441044462927872, 27303141468801088, 576608397181716480, 27303176902803488, 594633482114701376, 576605924353900545, 18441047684417600, 9007234713655360, 9290873825136737, 10135367441322016, 594481885858631712, 9007303408095233, 9150136320131105, 576610320252930112, 422214142793792, 6665814671457, 576605888937199680, 648659118197835840, 576605922207467520, 9288709203560448, 2199576907876, 9009398814871649, 9290942511185953, 27303176894283808, 9009467534350400, 288140766085152, 9007199791743008, 27023797341257760, 426611585325248, 9009398815002656, 594481748419690531, 422213555847169, 9290873791725601, 9007303408099360, 9431611280080932, 422246833195072, 6665814671457, 9009398814871617, 576467418109837345, 27303175828539456, 140771856746496, 576601525233649664, 576605922198425601, 594475185181034496, 426644879706112, 576605922206416992, 9007235300854016, 18302470555963489, 576601525233649664, 9290873791584256, 576467349390368800, 34369177664, 594620323929004032, 594615922669387841, 576467418109446144, 576465254511280128, 648663482975389696, 426645953710144, 576605922206416993, 594615888301658113, 9290873808361536, 9007303408099360, 9150136303370276, 594481816627316800, 27303176894300161, 594615922661001216, 576467418117834752, 576460786671552576, 422246833457152, 576601525233647713, 576601525233649664, 594479654111283456, 576460856456648769, 658809814394341412, 594626917785802752, 9009467534475264, 576605956558032994, 9009398286911584, 27303143087931425, 594615888838137985, 426611610486848, 576601490354079744, 8390720, 2233391384576, 648678909407283200, 576460787208423716, 9007199264180256, 9009673692774433, 140737496745984, 594479652500670528, 142970871617601, 27586747294683168, 9009398278002752, 435408215343104, 9009398848557089, 576605888375162977, 576605922206679105, 9013865069414400, 594615888855046176, 426644879704129, 27023831684223073, 27024072219164672, 594479548876591105, 576601490328655937, 27866125781958656, 10135367441188928, 9007303408095264, 140772930488320, 18436649637906432, 576467349390235648, 426612122189825, 9009673709682688, 9290873280135265, 9007234151481376, 594629083539701760, 140772930226176, 142937048879105, 576467418118619232, 104153219073, 9009467534475297, 603482419887214592, 9431611289501697, 2233920002337, 658653954300840224, 594479550478549028, 18449839473825857, 576605922206418944, 140776151451904, 288140766351361, 9290873791709216, 18014467229356064, 9150136370337856, 594475257113743456, 285976110827520, 576463020071583841, 281509345101824, 9009398286385249, 426612122320929, 426610519965728, 594481816627314784, 594615922661396481, 576605922206418944, 140771856746496, 576601524151785536, 594615922669389888, 6665814673408, 576619116337958913, 104161347584, 27023797324480545, 9007303407964225, 9290873279873121, 612630287356395552, 27584651878992000, 576605922206416896, 576601491419174912]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_3 : LowU true 11574262083102968330 tabT 6 :=
  prove_lowU_T true true 11574262083102968330 tabT 11574259872803324426 rf_f_3_pts rf_f_3_mpts rf_f_3_Z rf_f_3_L 5 rf_f_3_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_4_pts : List Nat := [11, 27, 41]
def rf_f_4_Z : List Nat := []
def rf_f_4_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_4 : LowU true 720586935663331840 tabT 4 :=
  prove_lowU true true 720586935663331840 tabT 720584736505856512 rf_f_4_pts rf_f_4_Z rf_f_4_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_5_pts : List Nat := [5, 11, 21, 27, 37, 41]
def rf_f_5_Z : List Nat := [720586935663331840]
def rf_f_5_L : List Nat := [4]
def rf_f_5_mpts : List Nat := [32, 2048, 2097152, 134217728, 137438953472, 2199023255552]
def rf_f_5_tr : List Nat := [2267751794816, 9288777319055457, 576619083588567072, 28149697298432001, 612630288421361664, 9009536253960193, 612630288455057443, 27023934763446273, 9009535742642176, 9007302334349346, 576467418101055521, 9009398831650816, 9007302343393376, 422214142918692, 27021597790437408, 426644879706112, 576601525225652256, 422214075684864, 2267742738464, 585470186551908384, 585467952120598560, 9150136312004641, 9150135766489185, 281509873451040, 9290873791709184, 2199560257572, 657807090903040032, 10575103465226273, 648524977771255840, 9007302334222400, 9007199808520224, 657807020589973540, 10575103465226273, 576467383733327904, 576601525225263201, 27023796813694976, 27023797408370688, 576467349398620160, 10135607959490561, 140772930226176, 585470427070070785, 27021705138798592, 576465150886811648, 147404888217601, 576460753981145121, 27305272301191169, 9009467022641152, 9007302334349344, 422212473454690, 9009398865334304, 9009467534479392, 9572348231548960, 576601524160168032, 594481748419549440, 9007302342346752, 576465253429416000, 27305272301191169, 576601524160167936, 422246833195072, 576460786663555104, 576601524160169984, 27023796812908544, 576601491402397696, 27021598334650468, 9009467014252544, 439839011242016, 576467349977300992, 422248972681217, 27023934763442208, 431009648609280, 576601525225652256, 576601526307653632, 9009398831650816, 9570254443249760, 422214075818016, 27021633197834272, 9009467014252544, 439839011242016, 576467349977300992, 107374313473, 594615922669387872, 576605889449033729, 576467349398358016, 283674025263105, 9290873791709184, 9009398814998564, 657807090970132516, 9167728497786913, 576465189005039648, 9009673692778561, 27023797324484644, 142936528783360, 28147600759717989, 10293903274022912, 9288713490286624, 422214092587040, 27023865532121185, 621784820648777728, 431042918223872, 28149697264877603, 285943353315328, 576601524160168032, 576601524159907904, 28149697298432001, 9009467022641152, 27021700843831328, 283811456092160, 576605888375302432, 285977184569344, 9009398815014944, 576603689352036386, 9009398286649380, 18295875113713697, 594615922669390080, 585470322388502528, 9150136312004641, 18300310791526497, 576601489800693760, 648676714670458880, 576612794154747904, 612630321179918368, 576601524160167936, 576601490370857216, 576460788819298304, 576621315369207808, 612630287356004642, 612630321178871808, 657807090391449600, 630503986495488033, 9007302342346816, 576601524160168000, 576460753964498945, 576467349398358016, 594620320707512576, 594481748419549184, 9288777319057408, 648659118197833824, 9007302334349313, 594633518076657761, 594475152423649281, 648663516244344832, 27023796812908800, 27021705147844864, 9570186260645952, 422246825201696, 2199560257569, 576467349910212642, 9009398831650816, 10135298210005088, 9572348768288804, 576467349398356065, 9009398814998529, 576467349398356065, 576601490882560001, 576465253437802496, 594477526466838529, 576605924345514240, 594481885858502656, 9007302342346752, 576619116346212448, 158364034531329, 422246833457216, 576605923272171552, 594481748419549184, 27021700851828992, 576467349926844480, 6597606643712, 576601529529141248, 648676677626494977, 576605889448909056, 576601491435948128, 576619083672322049, 9007302334365697, 648524943411265572, 9007302334349313, 27023797324484608, 9288744561545216, 27021668094443552, 9007302334349313, 621496818915606628, 657807057633677377, 9007302334107681, 576623514393509952, 576460753981276161, 576467349398358272, 666534944504414245, 576605889449033729, 27024071690553344, 27443811839908096, 288175126087680, 594624719836413984, 140739132528896, 576467418663223328, 9007302334349313, 27303175845314657, 594637918270914593, 576467418629544192, 594620286356686912, 27584655100479616, 576605889448908800, 9290942561388832, 9007199791759395, 422214092595232, 27305271789355104, 422214075684864, 612492060267782179, 594475187328780352, 9007302342347072, 594481747907838048, 576601491402526721, 9147972176969729, 9288708599990272, 576467349910192161, 9007302334365697, 612641282531131428, 9290873263360164, 439806261854240, 594477349861326944, 576882966413049857, 594897364888977409, 9009398831646784, 10133202249187424, 422246834505792, 9288708591583264, 612496421823848482, 9007302334349313, 576465253454315618, 6209]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_5 : LowU true 765623619142290080 tabT 6 :=
  prove_lowU_T true true 765623619142290080 tabT 765621282543764096 rf_f_5_pts rf_f_5_mpts rf_f_5_Z rf_f_5_L 5 rf_f_5_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_6_pts : List Nat := [5, 27, 29, 31, 33, 37]
def rf_f_6_Z : List Nat := []
def rf_f_6_L : List Nat := []
def rf_f_6_mpts : List Nat := [32, 134217728, 536870912, 2147483648, 8589934592, 137438953472]
def rf_f_6_tr : List Nat := [9291148141414464, 9290873825263650, 10135367441322016, 9009467534483489, 9572348801974305, 9009467534483488, 9009398814998561, 594633481100070945, 576601524151519296, 576601524160170048, 594615923743131712, 576610320253716480, 576619116347000832, 576601528454875136, 594615923743131712, 594615924808484864, 594615922669389824, 576605922206418944, 576610320253190144, 594615922669389888, 140771856484352, 594615922669389888, 576601525233649664, 576460786671552576, 576605922206681088, 576605922206681088, 576601524159907840, 9288713498527808, 9572348801974305, 9009467534479392, 9009467568029696, 9009536253952032, 9009467551252512, 9009673692905504, 9572348768419876, 9009467534483488, 9009398814998561, 612647879559217185, 576605922206681088, 140776151451776, 576601525233649792, 576605922206681088, 576601524159907904, 576610285893191744, 594615922669389888, 576605922206681088, 576605922206418944, 576601528454875392, 594615923743131712, 594615922669389824, 594615888854911104, 594615923743918144, 576614719373445120, 576601524160169984, 140772930226240, 9009398815002658, 9290873791709217, 9009467551268897, 9290873808486436, 9154534392594464, 585470324007635168, 9009398815014912, 9009467551256610, 9009398815002656, 603484549695012897, 147403822989344, 9290873791713313, 9290942511194144, 9009398831779874, 9290942578298912, 9713086316556320, 603766265122793760, 10280503051681825, 9853891936655392, 9009398831788065, 2337015988257, 9009398865334304, 9290873791709217, 9853961184088096, 9291079950139424, 9290873808498721, 9290873808486432, 612630322244360224, 576601528454875200, 594637912902207488, 594615923744442432, 576605924345513984, 576601525233649664, 594615922669389824, 594615928038099264, 594620320707649536, 576605922206681280, 576601527381395520, 594615922669389888, 9288708599842816, 9009467534475296, 9291011247439904, 9009398865330208, 9009467534479392, 603484587208878177, 147403857330208, 9009398815002658, 9291148686397472, 9290942578298913, 9150136320135204, 9288709128194144, 9009467551268897, 9009398831775780, 9009536253952032, 9290873858818081, 658653954300844321, 9436078071218212, 585470461446604832, 9853892498032737, 9009467534487585, 9009467551252513, 9290942561517604, 9009467534479395, 585470219837902880, 576601527381393442, 594633519150663680, 594615923743131648, 594475185181296640, 576605922206418944, 648659119271577600, 576601524160956416, 9570185254275136, 9009467551121441, 9009467534487584, 9290873791709217, 9009467534479392, 9009398814998561, 9290873254842404, 9290873791709220, 9009398815002656, 9009604973432864, 9009742429163552, 9009673156038688, 9290942544740384, 9009467534475297, 10135298738618400, 9291010693791776, 9290873791709216, 9290942527979553, 9291148686397476, 10135367441317921, 9009467534475297, 10416842485153825, 9713086323884064, 576601525233649792, 594615923743131712, 576605923271772160, 576605922206418944, 576601525233649728, 594620321789642752, 594620320715898880, 576601524160169984, 594615923743131648, 576601524160169984, 594615924808484928, 576605922206418944, 576605922206418944, 612630322244225024, 576601524160169984, 648659118197835840, 10135366913378304, 2199577051169, 9572348768423969, 9290942511190048, 9290873791709216, 9290942578298912, 9009467534475296, 9009398831779840, 9290873858818081, 9009398814998560, 10135298738618402, 9290873791709216, 9290873791709216, 9291148736729120, 585470425996328997, 594615922669912097, 594633519150663680, 576601525233649728, 576605922206941184, 576601525233649664, 612489583690778624, 576601524160169984, 576601524159907904, 576601524159907904, 156302459275328, 9290942578311201, 10135298788950048, 9009467584815136, 9009467534475297, 594624684956450849, 630644720762619968, 612630322252613696, 145169902995456, 594615922669389888, 576601524160169984, 576460786671552576, 576605922206681088, 576605922206419008, 147507438946304, 9009467551121441, 9009467534483488, 9009398848552993, 9009467534479392, 9009398814998561, 9009467534344225, 9009398831783969, 9009467534479392, 9009467534479392, 9009398814998560, 9290873842044961, 9291011230666784, 9290873791713312, 612491989400817696, 594620322863646784, 576610320253192192, 576601525233649728, 147438719731712, 10135367508443169, 9009398848552994, 9288674785234978, 9009398815014944, 9290873808486433, 585470219837898784, 594624720910155812, 576601525233649920, 576605887847729152, 594615922669390080, 594615922669389824, 576605887846680576, 576601525233649792, 576601524160169984, 9288713448458304, 9009398831779840, 9290873808486434, 9009398815006752, 9290873808486433, 9290873791709216, 9009398831779840, 9290873808486434, 9009398814998561, 9291148686393378, 9290873791729697, 9570149745168417, 9009398815002656, 9291148686393377, 9290873791709217, 9290873825132576, 9009536253952032, 9009398831775777, 9290873808486432, 9009673692909568, 9009467534475300, 9431611296841760, 648663518392354880, 576601526307915776, 576605926501386240, 9009673164554272, 9290942544740384, 9009467534475296, 648678909407526948, 9009398848557056, 9009398815002656, 9290873858818084, 603623126747725856, 612650112388573184, 145171513608482, 9290873791709217, 594477350373183520, 576605922206943232, 9288708599580672, 10135367458111524, 9009467534479396, 9009398831644704, 9009742412386336, 594629082986446880, 594620323937912896, 594475186254776512, 576605922206943232, 576601524159907840, 9290942544611360, 9853892481396770, 9009673692909568, 9290873825263648, 9288710218723361, 576601524160170112, 594633515929438208, 9433845209237568, 576605888408856608, 576601525233649664, 576605926501648384, 594620325011130368, 9440476117729314, 585470531223050272, 648663517309829153, 594620325011130432, 10135298738489344, 9009536253952032, 594624720910155809, 576605927576438848, 2048]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_6 : LowU true 12249791719444316330 tabT 6 :=
  prove_lowU_T true true 12249791719444316330 tabT 12249791570596855946 rf_f_6_pts rf_f_6_mpts rf_f_6_Z rf_f_6_L 5 rf_f_6_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_7_pts : List Nat := [9, 25, 57, 61]
def rf_f_7_Z : List Nat := []
def rf_f_7_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_7 : LowU true 2449995581255328256 tabT 3 :=
  prove_lowU true false 2449995581255328256 tabT 37383932223488 rf_f_7_pts rf_f_7_Z rf_f_7_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_8_pts : List Nat := [9, 25, 43, 47, 57, 59, 61, 63]
def rf_f_8_Z : List Nat := [720586935663331840, 186916976765440, 2449995581255328256]
def rf_f_8_L : List Nat := [4, 4, 3]
def rf_f_8_mpts : List Nat := [512, 33554432, 8796093022208, 140737488355328, 144115188075855872, 576460752303423488, 2305843009213693952, 9223372036854775808]
def rf_f_8_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_8 : LowU true 12249977906276641280 tabT 5 :=
  prove_lowU_T true false 12249977906276641280 tabT 37386213959680 rf_f_8_pts rf_f_8_mpts rf_f_8_Z rf_f_8_L 4 rf_f_8_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_9_pts : List Nat := [1, 3, 7, 9]
def rf_f_9_Z : List Nat := []
def rf_f_9_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_9 : LowU true 43690 tabT 3 :=
  prove_lowU true false 43690 tabT 43040 rf_f_9_pts rf_f_9_Z rf_f_9_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_10_pts : List Nat := [1, 3, 7, 9, 35, 39, 43, 47]
def rf_f_10_Z : List Nat := [11038065953290, 186916976765440, 43690]
def rf_f_10_L : List Nat := [4, 4, 3]
def rf_f_10_mpts : List Nat := [2, 8, 128, 512, 34359738368, 549755813888, 8796093022208, 140737488355328]
def rf_f_10_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_10 : LowU true 187647121205930 tabT 5 :=
  prove_lowU_T true false 187647121205930 tabT 37529424275488 rf_f_10_pts rf_f_10_mpts rf_f_10_Z rf_f_10_L 4 rf_f_10_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_11_pts : List Nat := [11, 27, 33, 41]
def rf_f_11_Z : List Nat := [720586935663331840, 11038065953290]
def rf_f_11_L : List Nat := [4, 4]
def rf_f_11_mpts : List Nat := [2048, 134217728, 8589934592, 2199023255552]
def rf_f_11_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_11 : LowU true 723401728380766730 tabT 5 :=
  prove_lowU_T true true 723401728380766730 tabT 723399520633356810 rf_f_11_pts rf_f_11_mpts rf_f_11_Z rf_f_11_L 4 rf_f_11_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_12_pts : List Nat := [17, 19, 23, 25]
def rf_f_12_Z : List Nat := []
def rf_f_12_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_12 : LowU true 2863267840 tabT 3 :=
  prove_lowU true false 2863267840 tabT 2820669440 rf_f_12_pts rf_f_12_Z rf_f_12_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_13_pts : List Nat := [17, 19, 23, 25, 35, 39, 43, 47]
def rf_f_13_Z : List Nat := [2863267840]
def rf_f_13_L : List Nat := [3]
def rf_f_13_mpts : List Nat := [131072, 524288, 8388608, 33554432, 34359738368, 549755813888, 8796093022208, 140737488355328]
def rf_f_13_tr : List Nat := [27028194859948224, 27028194860996992, 27028194860734528, 576608121230342272, 604471947585128547, 27021705138546816, 612647913364916288, 576601525233649664, 576465150375100451, 684696712383563840, 604186071877552128, 27021707286030400, 630644719688353856, 630647056150706176, 576465150375100451, 145169903781888]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_13 : LowU true 187649984430080 tabT 5 :=
  prove_lowU_T true false 187649984430080 tabT 37532244901888 rf_f_13_pts rf_f_13_mpts rf_f_13_Z rf_f_13_L 4 rf_f_13_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩
    (by decide +kernel)
def rf_f_14_pts : List Nat := [1, 17, 49, 53]
def rf_f_14_Z : List Nat := []
def rf_f_14_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_14 : LowU true 9570295239278626 tabT 3 :=
  prove_lowU true false 9570295239278626 tabT 146030985248 rf_f_14_pts rf_f_14_Z rf_f_14_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_15_pts : List Nat := [1, 17, 43, 47, 49, 53, 59, 63]
def rf_f_15_Z : List Nat := [9570295239278626]
def rf_f_15_L : List Nat := [3]
def rf_f_15_mpts : List Nat := [2, 131072, 8796093022208, 140737488355328, 562949953421312, 9007199254740992, 576460752303423488, 9223372036854775808]
def rf_f_15_tr : List Nat := [10414608507881536, 9009536253825122, 9007269048090656, 27586747345010724, 666675990608484352, 9007269618515968, 27023797425143844, 9009673692913665, 612652380122914853, 612496180752158818, 9009398831775744, 27305271781367840, 576603723184078849, 9009398815006720, 27303072758104097, 594631315832307713, 594481782242676833, 657947797261125985, 435511841130496, 393312]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_15 : LowU true 9809552620260591650 tabT 5 :=
  prove_lowU_T true false 9809552620260591650 tabT 148312721440 rf_f_15_pts rf_f_15_mpts rf_f_15_Z rf_f_15_L 4 rf_f_15_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, trivial⟩
    (by decide +kernel)
def rf_f_16_pts : List Nat := [1, 9, 19, 23, 51, 55, 59, 63]
def rf_f_16_Z : List Nat := []
def rf_f_16_L : List Nat := []
def rf_f_16_mpts : List Nat := [2, 512, 524288, 8388608, 2251799813685248, 36028797018963968, 576460752303423488, 9223372036854775808]
def rf_f_16_tr : List Nat := [576603791904360576, 145176899356708, 9009398865334304, 10135298721841185, 9009536253956128, 576603860622508065, 9853823745134592, 9290873791709217, 9572348768419840, 604186072406167584, 9009536253823360, 9009398831779872, 711570940735131680, 10696083483265024, 9009536253952033, 9853892481384480, 594648908018352160, 9009673165080674, 9009536253960224, 9572348818751524, 140775648135392, 9853823208267808, 9009398814998566, 149569585414178, 9290873791709222, 576616883491569697, 9009398286649440, 9009398848552960, 594631315832573984, 621918998094678241, 9308160]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_16 : LowU true 9838150917705703970 tabT 5 :=
  prove_lowU_T true false 9838150917705703970 tabT 37531705942048 rf_f_16_pts rf_f_16_mpts rf_f_16_Z rf_f_16_L 4 rf_f_16_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_17_pts : List Nat := [11, 27, 37, 45]
def rf_f_17_Z : List Nat := []
def rf_f_17_L : List Nat := []
def rf_f_17_mpts : List Nat := [2048, 134217728, 137438953472, 35184372088832]
def rf_f_17_tr : List Nat := [9007233623271488, 9009398848552992, 9009604973436960, 9572348231548962, 585470151151976480, 9007233623009280, 9009398278127648, 9572348768428064, 9009536253960224, 603484549661458466, 9009398848423936, 9007199791747104, 9009536253952032, 576603689368813600, 9290873263622304, 9009398814998560, 9572348801974306, 621499016856862752, 576603860622247936, 585608726133082272, 594626917786589184, 9429449846032545, 576601526307915776, 576601526307391616, 621637520433610752, 576462985695467584, 612630321179394048, 576610320252930240, 612632520202127360, 576610320252928034, 576601525233649664, 140771848226816, 576605922206418944, 34938554496]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_17 : LowU true 11574427651565816330 tabT 5 :=
  prove_lowU_T true true 11574427651565816330 tabT 11574392329620554250 rf_f_17_pts rf_f_17_mpts rf_f_17_Z rf_f_17_L 4 rf_f_17_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_18_pts : List Nat := [9, 25, 35, 39, 49, 51, 53, 55]
def rf_f_18_Z : List Nat := []
def rf_f_18_L : List Nat := []
def rf_f_18_mpts : List Nat := [512, 33554432, 34359738368, 549755813888, 562949953421312, 2251799813685248, 9007199254740992, 36028797018963968]
def rf_f_18_tr : List Nat := [10414608507881536, 9572348768419874, 9009673692905504, 10135298184970276, 585470151118430240, 9007238991726592, 9572348852305956, 10135298721849376, 9009536253976608, 675542143665840162, 9009467534346368, 9009398848552992, 9009536253960224, 576616883491569697, 9009535725340704, 9009398831775776, 9009398848421920, 585470151118426144, 576612658863540224, 621637521004038176, 576621315370915904, 9433851113769249, 594624718762412096, 140771856484352, 657666318526318592, 576462985695991808, 576601524160170368, 576601526307391552, 612491991019948032, 576605922206418944, 585608723414648832, 576462985694951424, 576601524160956416, 36515612736]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_18 : LowU true 47851479037422080 tabT 5 :=
  prove_lowU_T true false 47851479037422080 tabT 148847503360 rf_f_18_pts rf_f_18_mpts rf_f_18_Z rf_f_18_L 4 rf_f_18_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_19_pts : List Nat := [15, 31, 33, 41]
def rf_f_19_Z : List Nat := []
def rf_f_19_L : List Nat := []
def rf_f_19_mpts : List Nat := [32768, 2147483648, 8589934592, 2199023255552]
def rf_f_19_tr : List Nat := [9007233623271488, 9009398848552992, 9009604973436960, 9572348231548962, 585470151151976480, 9007233623009280, 9009398278127648, 9572348768428064, 9009536253960224, 603484549661458466, 9009398848423936, 9007199791747104, 9009536253952032, 576603689368813600, 9290873263622304, 9009398814998560, 9572348801974306, 621499016856862752, 576603860622247936, 585608726133082272, 594626917786589184, 9429449846032545, 576601526307915776, 576601526307391616, 621637520433610752, 576462985695467584, 612630321179394048, 576610320252930240, 612632520202127360, 576610320252928034, 576601525233649664, 140771848226816, 576605922206418944, 34938554496]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_19 : LowU true 9404222468949967490 tabT 5 :=
  prove_lowU_T true true 9404222468949967490 tabT 9404220259189260930 rf_f_19_pts rf_f_19_mpts rf_f_19_Z rf_f_19_L 4 rf_f_19_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_20_pts : List Nat := [13, 15, 29, 31, 33, 45]
def rf_f_20_Z : List Nat := []
def rf_f_20_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_20 : LowU true 11532205763330744330 tabT 4 :=
  prove_lowU true true 11532205763330744330 tabT 11532170567684325386 rf_f_20_pts rf_f_20_Z rf_f_20_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_21_pts : List Nat := [5, 13, 15, 27, 37, 45]
def rf_f_21_Z : List Nat := []
def rf_f_21_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_21 : LowU true 723567299370066080 tabT 4 :=
  prove_lowU true true 723567299370066080 tabT 723531977424765056 rf_f_21_pts rf_f_21_Z rf_f_21_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_22_pts : List Nat := [5, 21, 33, 37]
def rf_f_22_Z : List Nat := [9570295239278626]
def rf_f_22_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_22 : LowU true 47851476196393130 tabT 4 :=
  prove_lowU true true 47851476196393130 tabT 47851330165407882 rf_f_22_pts rf_f_22_Z rf_f_22_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, trivial⟩
    (by decide +kernel)
def rf_f_23_pts : List Nat := [7, 23, 35, 43, 49, 51, 57, 59]
def rf_f_23_Z : List Nat := []
def rf_f_23_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_23 : LowU true 723401730907218080 tabT 4 :=
  prove_lowU true false 723401730907218080 tabT 2210299682848 rf_f_23_pts rf_f_23_Z rf_f_23_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_24_pts : List Nat := [13, 29, 41, 45]
def rf_f_24_Z : List Nat := [2449995581255328256]
def rf_f_24_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_24 : LowU true 2488276762212442760 tabT 4 :=
  prove_lowU true true 2488276762212442760 tabT 2488239378280219272 rf_f_24_pts rf_f_24_Z rf_f_24_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_25_pts : List Nat := [21, 27, 29, 31]
def rf_f_25_Z : List Nat := [2863267840]
def rf_f_25_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_25 : LowU true 12297641735351828480 tabT 4 :=
  prove_lowU true true 12297641735351828480 tabT 12297641732531159040 rf_f_25_pts rf_f_25_Z rf_f_25_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩
    (by decide +kernel)
def rf_f_26_pts : List Nat := [11, 15, 21, 29]
def rf_f_26_Z : List Nat := []
def rf_f_26_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_26 : LowU true 2459678464767330440 tabT 4 :=
  prove_lowU true true 2459678464767330440 tabT 2459678464228327560 rf_f_26_pts rf_f_26_Z rf_f_26_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_27_pts : List Nat := [7, 23, 39, 47, 53, 55, 61, 63]
def rf_f_27_Z : List Nat := []
def rf_f_27_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_27 : LowU true 11574427654092267680 tabT 4 :=
  prove_lowU true false 11574427654092267680 tabT 35324497535008 rf_f_27_pts rf_f_27_Z rf_f_27_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_28_pts : List Nat := [5, 21, 41, 45]
def rf_f_28_Z : List Nat := []
def rf_f_28_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_28 : LowU true 12249977903435612330 tabT 4 :=
  prove_lowU true true 12249977903435612330 tabT 12249940520038170762 rf_f_28_pts rf_f_28_Z rf_f_28_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_29_pts : List Nat := [3, 19, 35, 43, 51, 53, 59, 61]
def rf_f_29_Z : List Nat := []
def rf_f_29_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_29 : LowU true 2893606913523066920 tabT 4 :=
  prove_lowU true false 2893606913523066920 tabT 35322484238368 rf_f_29_pts rf_f_29_Z rf_f_29_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_30_pts : List Nat := [5, 11, 13, 15]
def rf_f_30_Z : List Nat := [43690]
def rf_f_30_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_30 : LowU true 12297641732488604330 tabT 4 :=
  prove_lowU true true 12297641732488604330 tabT 12297641732488561290 rf_f_30_pts rf_f_30_Z rf_f_30_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩
    (by decide +kernel)
def rf_f_31_pts : List Nat := [5, 11, 13, 15, 21, 27, 29, 31, 33, 37, 41, 45]
def rf_f_31_Z : List Nat := [48037663028718080, 11574262083102968330, 765623619142290080, 12249791719444316330, 12249977906276641280, 187647121205930, 723401728380766730, 187649984430080, 9809552620260591650, 9838150917705703970, 11574427651565816330, 47851479037422080, 9404222468949967490, 11532205763330744330, 723567299370066080, 47851476196393130, 723401730907218080, 2488276762212442760, 12297641735351828480, 2459678464767330440, 11574427654092267680, 12249977903435612330, 2893606913523066920, 12297641732488604330]
def rf_f_31_L : List Nat := [6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
def rf_f_31_mpts : List Nat := [32, 2048, 8192, 32768, 2097152, 134217728, 536870912, 2147483648, 8589934592, 137438953472, 2199023255552, 35184372088832]
def rf_f_31_tr : List Nat := [303878063022472, 1711189058932768, 576601525228171744, 576601497433802752, 236298278390466624, 297519703218991303, 576636676430641216, 353532710376966144, 129792950283577856, 110056723418448133, 9289052191740294, 576601495697489952, 99362866339119109, 307104592806828032, 9009604990130176, 720659573123711008, 128111074780545034, 585608725159739527, 72486437941053440, 344330208213999681, 108172702898010624, 1420778454777862, 720615909346283880, 344301596183494663, 24189340496067, 17871912633121, 2028014839333254, 1491286859186657, 90929853210833376, 9008642489582149, 127648936299466752, 5352495637100544, 200715847744881320, 55028361525624843, 648571473041871303, 857829540106560, 110339325818074144, 666581612519096326, 594497490565349381, 1733278076248194, 9008642365366693, 137359964728992488, 4574463493145037, 731835702996505633, 576487561759052096, 36732518822344960, 1209881650528386, 181973574625018112, 657666290820747270, 684549376752912384, 118219936895606914, 136234381678766144, 36603291965356032, 91479371727638530, 763557315781, 2003310739603489, 129793224595235232, 36677509550473476, 181864522185310210, 382955511573512198, 648527292355706901, 630526287151395266, 55809286114648512, 315253145419978752, 1715788189008736, 135108475830190432, 18329134266716167, 594503738225328193, 1447335260611206, 18315733686685696, 641916896934264833, 576621865126201344, 1833986485917920, 594475159726194696, 117094009163219717, 72424831074041861, 181837615254757441, 3730711764795718, 18315733686693921, 3127499741745473, 1715826549987873, 99080021906842112, 576601496420644864, 571884576970752, 90929821098992872, 92100007387486208, 289661940393345024, 9007554782703621, 36600612876582944, 55032762605387778, 129792949764772163, 571926435070281, 110483329685389540, 1994789173460998, 285943353442336, 128658253698081188, 11261542226067463, 571885649924193, 720751869002539392, 576469687999938643, 54901237753852099, 236337835125244227, 576619082590322695, 36600681595148352, 109801629299533888, 576469687999938643, 1420778454679942, 181864522686959968, 163677704377086150, 20570012498547461, 576476145517334785, 135108349683594055, 36640614153978317, 128084549061847296, 729585888533443021, 144115606978035748, 630528412168249734, 576489408878916039, 117093729931890945, 648540546004705926, 594497636167320133, 54905282463268864, 576487562043068419, 99081940767635712, 181991166811056128, 128128640341639174, 3401889078607872, 576605895473828196, 571815856832519, 576474369607336100, 200160119147745475, 36314740372406279, 720613323774632066, 571884576969926, 54914702425993440, 137641888126619843, 28147533649805773, 139620520001, 720584876075794536, 99079538671892992, 119345810178441225, 90929821100042304, 18300551866372096, 54903013742245888, 99079545148444997, 39156296640918217, 379162186843045890, 2028014839558599, 571885649924200, 217663762832818593, 576476214185712128, 217725307027787971, 1435962288134144, 1864783651180896, 738615078103154728, 54916757618995655, 135108613202006211, 72423981055029709, 110142477834920001, 24464201625795, 9007199808455457, 129793225044148256, 91783184290707456, 90929853210833346, 110927949156065349, 24189340496067, 594637885079093281, 45036345332072903, 576487834823696514, 297664203303449415, 5911489907265604, 126822071378280480, 576619116346212352, 127530505259214912, 54958505674420677, 378335354200281411, 110413000616577024, 127648936299462662, 2111105276868608, 110930003021271136, 572524661702661, 59978359346123172, 7736160707]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_31 : LowU true 12297829382473034410 tabT 7 :=
  prove_lowU_T true true 12297829382473034410 tabT 12297791850228089482 rf_f_31_pts rf_f_31_mpts rf_f_31_Z rf_f_31_L 6 rf_f_31_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_15⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_18⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_28⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_32_pts : List Nat := [5, 11, 13, 15, 21, 27, 29, 31, 33, 37, 41, 45]
def rf_f_32_Z : List Nat := [12297829382473034410]
def rf_f_32_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_32 : LowU true 12297829386768001706 tabT 8 :=
  prove_lowU true true 12297829386768001706 tabT 12297791854523056778 rf_f_32_pts rf_f_32_Z rf_f_32_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_33_pts : List Nat := [5, 11, 13, 15, 21, 27, 29, 31, 33, 37, 41, 45]
def rf_f_33_Z : List Nat := [12297829382473034410]
def rf_f_33_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_33 : LowU true 12297830481984662186 tabT 8 :=
  prove_lowU true true 12297830481984662186 tabT 12297792949739717258 rf_f_33_pts rf_f_33_Z rf_f_33_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_34_pts : List Nat := [5, 11, 13, 15, 21, 27, 29, 31, 33, 37, 41, 45, 52]
def rf_f_34_Z : List Nat := [12297829382473034410]
def rf_f_34_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_34 : LowU true 12302332982100404906 tabT 8 :=
  prove_lowU true true 12302332982100404906 tabT 12297791850228089482 rf_f_34_pts rf_f_34_Z rf_f_34_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_35_pts : List Nat := [22, 54, 60, 62]
def rf_f_35_Z : List Nat := []
def rf_f_35_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_35 : LowU true 5787125522518507520 tabT 3 :=
  prove_lowU true false 5787125522518507520 tabT 4503600970596352 rf_f_35_pts rf_f_35_Z rf_f_35_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_36_pts : List Nat := [16, 18, 22, 24]
def rf_f_36_Z : List Nat := []
def rf_f_36_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_36 : LowU true 1431633920 tabT 3 :=
  prove_lowU true false 1431633920 tabT 1410334720 rf_f_36_pts rf_f_36_Z rf_f_36_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_37_pts : List Nat := [20, 26, 28, 30, 52]
def rf_f_37_Z : List Nat := [5787125522518507520, 1431633920]
def rf_f_37_L : List Nat := [3, 3]
def rf_f_37_mpts : List Nat := [1048576, 67108864, 268435456, 1073741824, 4503599627370496]
def rf_f_37_tr : List Nat := [36039792177457216, 594615889912008705, 27586746766329856, 422246833195072, 45317609805316192, 45036169188343873, 621778327169929378, 657666319080226881, 428843904145472, 594475254966255712, 576601525225914370, 6144]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_37 : LowU true 6148820867675914240 tabT 5 :=
  prove_lowU_T true true 6148820867675914240 tabT 6144317266638209024 rf_f_37_pts rf_f_37_mpts rf_f_37_Z rf_f_37_L 4 rf_f_37_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_38_pts : List Nat := [20, 26, 28, 30, 44, 52]
def rf_f_38_Z : List Nat := [6148820867675914240]
def rf_f_38_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_38 : LowU true 6148838459861958656 tabT 6 :=
  prove_lowU true true 6148838459861958656 tabT 6144317266638209024 rf_f_38_pts rf_f_38_Z rf_f_38_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, trivial⟩
    (by decide +kernel)
def rf_f_39_pts : List Nat := [0, 2, 6, 8]
def rf_f_39_Z : List Nat := []
def rf_f_39_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_39 : LowU true 21845 tabT 3 :=
  prove_lowU true false 21845 tabT 21520 rf_f_39_pts rf_f_39_Z rf_f_39_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_40_pts : List Nat := [4, 10, 12, 14, 52]
def rf_f_40_Z : List Nat := [21845]
def rf_f_40_L : List Nat := [3]
def rf_f_40_mpts : List Nat := [16, 1024, 4096, 16384, 4503599627370496]
def rf_f_40_tr : List Nat := [18020995604682816, 576605922206681088, 576601525233649728, 576601525233649792, 594615922669389824, 594901762969042945, 612911763415240705, 9431611339309057, 603766265122789537, 10280503051681825, 27021632660969504, 9572348768295168, 585470186551906336, 576467418101452832, 9009398815002625, 32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_40 : LowU true 6148820866244302165 tabT 5 :=
  prove_lowU_T true true 6148820866244302165 tabT 6144317266616910149 rf_f_40_pts rf_f_40_mpts rf_f_40_Z rf_f_40_L 4 rf_f_40_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩
    (by decide +kernel)
def rf_f_41_pts : List Nat := [10, 20, 28, 30, 52]
def rf_f_41_Z : List Nat := [5787125522518507520]
def rf_f_41_L : List Nat := [3]
def rf_f_41_mpts : List Nat := [1024, 1048576, 268435456, 1073741824, 4503599627370496]
def rf_f_41_tr : List Nat := [18456402209406977, 283708368242688, 576467349398356064, 576605922198421505, 576601524159907904, 283984319744128, 576601524151910432, 612496215136798784, 594615922661392385, 576603723183425536, 622767821071321124, 27309669835999232, 27309669836396544, 594620320707516416, 576605923280160768, 422246834243584, 585470461446588448, 545652772]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_41 : LowU true 5787131041551484165 tabT 5 :=
  prove_lowU_T true true 5787131041551484165 tabT 5782627440580886789 rf_f_41_pts rf_f_41_mpts rf_f_41_Z rf_f_41_L 4 rf_f_41_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩
    (by decide +kernel)
def rf_f_42_pts : List Nat := [4, 26, 28, 30, 36]
def rf_f_42_Z : List Nat := []
def rf_f_42_L : List Nat := []
def rf_f_42_mpts : List Nat := [16, 67108864, 268435456, 1073741824, 68719476736]
def rf_f_42_tr : List Nat := [576463055488436288, 594615923743131648, 576610320253192192, 612630322252613696, 594615922669389824, 594615923734890496, 576605922206681088, 576610320252930112, 576601524159907904, 603904597974583296, 594622519739828224, 604753422561839204, 576612794154747904, 603623125715781728, 594631315832580160, 657952195307636833, 576462985695201280, 576601524160956416, 585890199465101440, 594477453997639680, 576605922206418944, 34368129024]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_42 : LowU true 6124895859722158165 tabT 5 :=
  prove_lowU_T true true 6124895859722158165 tabT 6124895789593395269 rf_f_42_pts rf_f_42_mpts rf_f_42_Z rf_f_42_L 4 rf_f_42_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_43_pts : List Nat := [10, 14, 20, 28, 52]
def rf_f_43_Z : List Nat := []
def rf_f_43_L : List Nat := []
def rf_f_43_mpts : List Nat := [1024, 16384, 1048576, 268435456, 4503599627370496]
def rf_f_43_tr : List Nat := [576603723184097408, 586734627079587876, 612630321170614272, 576601524160694272, 612639117271894080, 594620320715900928, 10282667111090176, 576601524159907968, 576601524159907904, 576605922206943360, 630653517929383936, 604753420414355584, 576603998061209600, 621637521037592674, 594618121693317248, 9009535725340834, 9009536287514656, 612632657641218080, 9009673726459904, 621499154329370656, 576603860622522368, 36012558371]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_43 : LowU true 1229839232383665220 tabT 5 :=
  prove_lowU_T true true 1229839232383665220 tabT 1225335632486793284 rf_f_43_pts rf_f_43_mpts rf_f_43_Z rf_f_43_L 4 rf_f_43_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_44_pts : List Nat := [10, 26, 36, 44, 52]
def rf_f_44_Z : List Nat := []
def rf_f_44_L : List Nat := []
def rf_f_44_mpts : List Nat := [1024, 67108864, 68719476736, 17592186044416, 4503599627370496]
def rf_f_44_tr : List Nat := [9007233623275584, 9009398848552992, 9009604973436960, 9572348835528738, 585470151151976480, 9007233623013376, 9009398882107424, 2199560265760, 9009536253960224, 603484549661458466, 612641316295297024, 586171673904941220, 576612658863278080, 9147974886098976, 594615922669389888, 576601524160432128, 9433844134709248, 576601524159907904, 576601525233649664, 639651920016836736, 612639117263640576, 612630286819133440, 576601528454875136, 576616987116832768, 576610324547895328, 576601527381657600, 576601524159907968, 657666322318493728, 8529920]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_44 : LowU true 5787213825782908165 tabT 5 :=
  prove_lowU_T true true 5787213825782908165 tabT 5782692565182906629 rf_f_44_pts rf_f_44_mpts rf_f_44_Z rf_f_44_L 4 rf_f_44_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_45_pts : List Nat := [10, 14, 26, 30, 36, 44, 52]
def rf_f_45_Z : List Nat := []
def rf_f_45_L : List Nat := []
def rf_f_45_mpts : List Nat := [1024, 16384, 67108864, 1073741824, 68719476736, 17592186044416, 4503599627370496]
def rf_f_45_tr : List Nat := [9007233623545984, 9290873858818080, 9009742479491104, 10698523620278308, 585751626095132708, 9007233623021568, 9290873892372512, 2199560257568, 10698523620294688, 621780423114096676, 648678909407291392, 640782217433319718, 9009398848423936, 10698523620278306, 586596051025281060, 9007235770501120, 10135298755395616, 10135298788974628, 576625850855587877, 576601524160430112, 594615922669389952, 612647879006226752, 576601524160430114, 666691114263119872, 576614720447449216, 10291469211404640, 576605922206419136, 576605923280160768, 10863215693793280, 576601525234698240, 576619117419694144, 676824209128687616, 576603998061484032, 36046112805]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_45 : LowU true 1229782939106296900 tabT 5 :=
  prove_lowU_T true true 1229782939106296900 tabT 1225261677432537156 rf_f_45_pts rf_f_45_mpts rf_f_45_Z rf_f_45_L 4 rf_f_45_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_46_pts : List Nat := [6, 22, 38, 46, 54, 60, 62]
def rf_f_46_Z : List Nat := [5787125522518507520]
def rf_f_46_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_46 : LowU true 5787213827046133840 tabT 4 :=
  prove_lowU true false 5787213827046133840 tabT 4521261876138000 rf_f_46_pts rf_f_46_Z rf_f_46_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩
    (by decide +kernel)
def rf_f_47_pts : List Nat := [4, 10, 20, 26, 36, 52]
def rf_f_47_Z : List Nat := []
def rf_f_47_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_47 : LowU true 382811809571145040 tabT 4 :=
  prove_lowU true true 382811809571145040 tabT 378308141156139328 rf_f_47_pts rf_f_47_Z rf_f_47_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_48_pts : List Nat := [4, 12, 14, 26, 36, 44]
def rf_f_48_Z : List Nat := []
def rf_f_48_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_48 : LowU true 361783649685033040 tabT 4 :=
  prove_lowU true true 361783649685033040 tabT 361765988712382528 rf_f_48_pts rf_f_48_Z rf_f_48_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_49_pts : List Nat := [8, 40, 42, 46]
def rf_f_49_Z : List Nat := []
def rf_f_49_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_49 : LowU true 93458488382720 tabT 3 :=
  prove_lowU true false 93458488382720 tabT 17592186065920 rf_f_49_pts rf_f_49_Z rf_f_49_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_50_pts : List Nat := [4, 10, 12, 14, 36, 44]
def rf_f_50_Z : List Nat := [93458488382720, 21845]
def rf_f_50_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_50 : LowU true 93823560602965 tabT 4 :=
  prove_lowU true true 93823560602965 tabT 76162655060293 rf_f_50_pts rf_f_50_Z rf_f_50_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_51_pts : List Nat := [2, 18, 34, 42, 50, 58, 60]
def rf_f_51_Z : List Nat := []
def rf_f_51_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_51 : LowU true 1446803456761533460 tabT 4 :=
  prove_lowU true false 1446803456761533460 tabT 4521260869489680 rf_f_51_pts rf_f_51_Z rf_f_51_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_52_pts : List Nat := [10, 12, 14, 20, 44, 52]
def rf_f_52_Z : List Nat := [93458488382720]
def rf_f_52_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_52 : LowU true 24018831514359040 tabT 4 :=
  prove_lowU true true 24018831514359040 tabT 19497639699874048 rf_f_52_pts rf_f_52_Z rf_f_52_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩
    (by decide +kernel)
def rf_f_53_pts : List Nat := [10, 12, 14, 26, 28, 30, 44]
def rf_f_53_Z : List Nat := [93458488382720]
def rf_f_53_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_53 : LowU true 6124988953138320640 tabT 4 :=
  prove_lowU true true 6124988953138320640 tabT 6124971359542968576 rf_f_53_pts rf_f_53_Z rf_f_53_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩
    (by decide +kernel)
def rf_f_54_pts : List Nat := [20, 26, 28, 30, 36, 44]
def rf_f_54_Z : List Nat := [1431633920]
def rf_f_54_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_54 : LowU true 93824992215040 tabT 4 :=
  prove_lowU true true 93824992215040 tabT 76162676359168 rf_f_54_pts rf_f_54_Z rf_f_54_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, trivial⟩
    (by decide +kernel)
def rf_f_55_pts : List Nat := [4, 12, 26, 30, 36, 44]
def rf_f_55_Z : List Nat := []
def rf_f_55_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_55 : LowU true 4919075458852851985 tabT 4 :=
  prove_lowU true true 4919075458852851985 tabT 4919057796806476033 rf_f_55_pts rf_f_55_Z rf_f_55_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_56_pts : List Nat := [4, 10, 12, 14, 20, 26, 28, 30, 36, 44, 52]
def rf_f_56_Z : List Nat := [6148838459861958656, 6148820867675914240, 6148820866244302165, 5787131041551484165, 6124895859722158165, 1229839232383665220, 5787213825782908165, 1229782939106296900, 5787213827046133840, 382811809571145040, 361783649685033040, 93823560602965, 1446803456761533460, 24018831514359040, 6124988953138320640, 93824992215040, 4919075458852851985, 5787125522518507520, 93458488382720, 1431633920, 21845]
def rf_f_56_L : List Nat := [6, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3, 3]
def rf_f_56_mpts : List Nat := [16, 1024, 4096, 16384, 1048576, 67108864, 268435456, 1073741824, 68719476736, 17592186044416, 4503599627370496]
def rf_f_56_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_56 : LowU true 6148914691236517205 tabT 6 :=
  prove_lowU_T true true 6148914691236517205 tabT 6144393429293269317 rf_f_56_pts rf_f_56_mpts rf_f_56_Z rf_f_56_L 5 rf_f_56_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_38⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_43⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_44⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_45⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_52⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_54⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_57_pts : List Nat := [11, 27, 33, 41]
def rf_f_57_Z : List Nat := [723401728380766730]
def rf_f_57_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_57 : LowU true 723401732675734026 tabT 6 :=
  prove_lowU true true 723401732675734026 tabT 723399524928324106 rf_f_57_pts rf_f_57_Z rf_f_57_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩
    (by decide +kernel)
def rf_f_58_pts : List Nat := [11, 27, 33, 41]
def rf_f_58_Z : List Nat := [723401728380766730]
def rf_f_58_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_58 : LowU true 723402827892394506 tabT 6 :=
  prove_lowU true true 723402827892394506 tabT 723400620144984586 rf_f_58_pts rf_f_58_Z rf_f_58_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩
    (by decide +kernel)
def rf_f_59_pts : List Nat := [10, 11, 41]
def rf_f_59_Z : List Nat := []
def rf_f_59_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_59 : LowU true 16492674420480 tabT 4 :=
  prove_lowU true true 16492674420480 tabT 14293651161856 rf_f_59_pts rf_f_59_Z rf_f_59_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_60_pts : List Nat := [10, 11, 26, 27, 41]
def rf_f_60_Z : List Nat := [720586935663331840, 16492674420480]
def rf_f_60_L : List Nat := [4, 4]
def rf_f_60_mpts : List Nat := [1024, 2048, 67108864, 134217728, 2199023255552]
def rf_f_60_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_60 : LowU true 1080880403494997760 tabT 5 :=
  prove_lowU_T true true 1080880403494997760 tabT 1080878204270412544 rf_f_60_pts rf_f_60_mpts rf_f_60_Z rf_f_60_L 4 rf_f_60_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_61_pts : List Nat := [10, 11, 26, 27, 41]
def rf_f_61_Z : List Nat := [1080880403494997760]
def rf_f_61_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_61 : LowU true 1080880403494997764 tabT 6 :=
  prove_lowU true true 1080880403494997764 tabT 1080878204270412548 rf_f_61_pts rf_f_61_Z rf_f_61_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_62_pts : List Nat := [10, 11, 26, 27, 41]
def rf_f_62_Z : List Nat := [1080880403494997760]
def rf_f_62_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_62 : LowU true 1080880403494997768 tabT 6 :=
  prove_lowU true true 1080880403494997768 tabT 1080878204270412552 rf_f_62_pts rf_f_62_Z rf_f_62_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_63_pts : List Nat := [10, 11, 26, 27, 41]
def rf_f_63_Z : List Nat := [1080880403494997760]
def rf_f_63_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_63 : LowU true 1080880403495259904 tabT 6 :=
  prove_lowU true true 1080880403495259904 tabT 1080878204270674688 rf_f_63_pts rf_f_63_Z rf_f_63_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_64_pts : List Nat := [10, 11, 33, 41]
def rf_f_64_Z : List Nat := [11038065953290, 16492674420480]
def rf_f_64_L : List Nat := [4, 4]
def rf_f_64_mpts : List Nat := [1024, 2048, 8589934592, 2199023255552]
def rf_f_64_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_64 : LowU true 16557098929935 tabT 5 :=
  prove_lowU_T true true 16557098929935 tabT 14349485736719 rf_f_64_pts rf_f_64_mpts rf_f_64_Z rf_f_64_L 4 rf_f_64_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_65_pts : List Nat := [10, 11, 33, 41]
def rf_f_65_Z : List Nat := [16557098929935]
def rf_f_65_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_65 : LowU true 579507052351247 tabT 6 :=
  prove_lowU true true 579507052351247 tabT 577299439158031 rf_f_65_pts rf_f_65_Z rf_f_65_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, trivial⟩
    (by decide +kernel)
def rf_f_66_pts : List Nat := [10, 11, 33, 41]
def rf_f_66_Z : List Nat := [16557098929935]
def rf_f_66_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_66 : LowU true 144131745174785807 tabT 6 :=
  prove_lowU true true 144131745174785807 tabT 144129537561592591 rf_f_66_pts rf_f_66_Z rf_f_66_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, trivial⟩
    (by decide +kernel)
def rf_f_67_pts : List Nat := [11, 27, 41]
def rf_f_67_Z : List Nat := [720586935663331840]
def rf_f_67_L : List Nat := [4]
def rf_f_67_mpts : List Nat := [2048, 134217728, 2199023255552]
def rf_f_67_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_67 : LowU true 721994332022049285 tabT 5 :=
  prove_lowU_T true true 721994332022049285 tabT 721992132864573957 rf_f_67_pts rf_f_67_mpts rf_f_67_Z rf_f_67_L 4 rf_f_67_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_68_pts : List Nat := [11, 26, 33, 41]
def rf_f_68_Z : List Nat := [11038065953290]
def rf_f_68_L : List Nat := [4]
def rf_f_68_mpts : List Nat := [2048, 67108864, 8589934592, 2199023255552]
def rf_f_68_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_68 : LowU true 361706383223360010 tabT 5 :=
  prove_lowU_T true true 361706383223360010 tabT 361704175543058954 rf_f_68_pts rf_f_68_mpts rf_f_68_Z rf_f_68_L 4 rf_f_68_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_69_pts : List Nat := [10, 11, 41]
def rf_f_69_Z : List Nat := [16492674420480]
def rf_f_69_L : List Nat := [4]
def rf_f_69_mpts : List Nat := [1024, 2048, 2199023255552]
def rf_f_69_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_69 : LowU true 4238617326063360 tabT 5 :=
  prove_lowU_T true true 4238617326063360 tabT 4236418302804736 rf_f_69_pts rf_f_69_mpts rf_f_69_Z rf_f_69_L 4 rf_f_69_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, trivial⟩
    (by decide +kernel)
def rf_f_70_pts : List Nat := [26, 27, 33]
def rf_f_70_Z : List Nat := []
def rf_f_70_L : List Nat := []
def rf_f_70_mpts : List Nat := [67108864, 134217728, 8589934592]
def rf_f_70_tr : List Nat := [612641316295288832, 586171673904941218, 576612658863278080, 140773500913696, 9009398848552992, 9572486207373346, 586171673930235936, 9572348768290816, 2336999211040, 603482350638202912, 576612658862753792, 140772426909856, 9009398848421920, 576605888375300128, 9572348239808546, 9572348768419874, 576608259742507040, 9009535717081088, 603484549091041312, 9007233623009280, 9572348768428066, 604190470452674594]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_70 : LowU true 1080863975245086735 tabT 5 :=
  prove_lowU_T true true 1080863975245086735 tabT 1080863966453825551 rf_f_70_pts rf_f_70_mpts rf_f_70_Z rf_f_70_L 4 rf_f_70_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_71_pts : List Nat := [10, 26, 33]
def rf_f_71_Z : List Nat := []
def rf_f_71_L : List Nat := []
def rf_f_71_mpts : List Nat := [1024, 67108864, 8589934592]
def rf_f_71_tr : List Nat := [9007233623271488, 9009398848552992, 9007199791751200, 9572348231548962, 585470151151976480, 9007233623009280, 9009398848552992, 9572348768428064, 9009536253960224, 603484549661458466, 612641316295288832, 586171673904941218, 576612658863278080, 612630287372781600, 612630321178871936, 576610320253454336, 621923396141189120, 612489583682258944, 576610320252930048, 576601526307389440, 612639117263640576, 612630323326355456, 576601526307391488, 576612589070059520, 576610285893189664, 576601489800693760, 576601524159907968, 621637523152046112, 8529920]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_71 : LowU true 363108260549100810 tabT 5 :=
  prove_lowU_T true true 363108260549100810 tabT 363108251892056330 rf_f_71_pts rf_f_71_mpts rf_f_71_Z rf_f_71_L 4 rf_f_71_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_72_pts : List Nat := [26, 27, 33, 41]
def rf_f_72_Z : List Nat := []
def rf_f_72_L : List Nat := []
def rf_f_72_mpts : List Nat := [67108864, 134217728, 8589934592, 2199023255552]
def rf_f_72_tr : List Nat := [612641316295288832, 140772393355426, 9009398278127650, 9290942511185952, 9009398814998560, 612641316295282720, 9572348768419840, 9009398815002656, 9009536287375394, 585608726107521056, 9007233623271488, 9572348768428064, 9009536287506464, 576603860622254112, 9009536253952000, 9007199825297440, 576608087448887328, 9009398286911520, 9572486207373346, 9009398815006720, 140774540839073, 9572348231548960, 9009467534475296, 140772401872928, 9009398848421920, 576608293556985888, 9572348239808546, 9572348768419874, 576608259742507040, 586453148915206243, 8792128]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_72 : LowU true 868072139797562115 tabT 5 :=
  prove_lowU_T true true 868072139797562115 tabT 868069931983045379 rf_f_72_pts rf_f_72_mpts rf_f_72_Z rf_f_72_L 4 rf_f_72_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_73_pts : List Nat := [26, 27, 33, 41]
def rf_f_73_Z : List Nat := []
def rf_f_73_L : List Nat := []
def rf_f_73_mpts : List Nat := [67108864, 134217728, 8589934592, 2199023255552]
def rf_f_73_tr : List Nat := [2199593682944, 9009398814998560, 9009536253952033, 9009398814998561, 621637520979001376, 9009398814869632, 9009398831775778, 9009536253960224, 9009536287375394, 585608726107521056, 612641316295288832, 604190470460934306, 9572348768290816, 9009398848552992, 586033101071851554, 9007233623009280, 9009398815006752, 9572348768432162, 612632520202518528, 576610320252928034, 612489585838524416, 576605922206418944, 576460786671550496, 594615922669389952, 576605922206418944, 586171675029014562, 576608259742513152, 9009535717081088, 603484549678243872, 9007233623009280, 9572348768428066, 604190470452674594]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_73 : LowU true 16557351567360 tabT 5 :=
  prove_lowU_T true true 16557351567360 tabT 14349537050624 rf_f_73_pts rf_f_73_mpts rf_f_73_Z rf_f_73_L 4 rf_f_73_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_74_pts : List Nat := [10, 26, 33, 41]
def rf_f_74_Z : List Nat := []
def rf_f_74_L : List Nat := []
def rf_f_74_mpts : List Nat := [1024, 67108864, 8589934592, 2199023255552]
def rf_f_74_tr : List Nat := [9007233623271488, 9009398848552992, 9009604973436960, 9572348231548962, 585470151151976480, 9007233623009280, 9009398278127648, 9572348768428064, 9009536253960224, 603484549661458466, 9009398848423936, 9007199791747104, 9009536253952032, 576603689368813600, 9290873263622304, 9009398814998560, 9572348801974306, 621499016856862752, 576603860622247936, 585608726133082272, 594626917786589184, 9429449846032545, 576601526307915776, 576601526307391616, 621637520433610752, 576462985695467584, 612630321179394048, 576610320252930240, 612632520202127360, 576610320252928034, 576601525233649664, 140771848226816, 576605922206418944, 34938554496]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_74 : LowU true 434041037028460038 tabT 5 :=
  prove_lowU_T true true 434041037028460038 tabT 434038829348160006 rf_f_74_pts rf_f_74_mpts rf_f_74_Z rf_f_74_L 4 rf_f_74_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_75_pts : List Nat := [10, 26, 33, 41]
def rf_f_75_Z : List Nat := []
def rf_f_75_L : List Nat := []
def rf_f_75_mpts : List Nat := [1024, 67108864, 8589934592, 2199023255552]
def rf_f_75_tr : List Nat := [9007233623271488, 9009398848552992, 9009604973436960, 9572348231548962, 585470151151976480, 9007233623009280, 9009398278127648, 9572348768428064, 9009536253960224, 603484549661458466, 9009398848423936, 9007199791747104, 9009536253952032, 576603689368813600, 9290873263622304, 9009398814998560, 9572348801974306, 621499016856862752, 576603860622247936, 585608726133082272, 594626917786589184, 9429449846032545, 576601526307915776, 576601526307391616, 621637520433610752, 576462985695467584, 612630321179394048, 576610320252930240, 612632520202127360, 576610320252928034, 576601525233649664, 140771848226816, 576605922206418944, 34938554496]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_75 : LowU true 723401728296551685 tabT 5 :=
  prove_lowU_T true true 723401728296551685 tabT 723399520616251653 rf_f_75_pts rf_f_75_mpts rf_f_75_Z rf_f_75_L 4 rf_f_75_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_76_pts : List Nat := [10, 11, 26, 27, 33]
def rf_f_76_Z : List Nat := []
def rf_f_76_L : List Nat := []
def rf_f_76_mpts : List Nat := [1024, 2048, 67108864, 134217728, 8589934592]
def rf_f_76_tr : List Nat := [9007233623541888, 9290873858818080, 9007199791743008, 2474505273380, 585751626095132708, 9007233623017472, 9290873858818080, 10135298721841184, 2474505289760, 621780423114096676, 648678909407283200, 604753420414355748, 9009398814869504, 2474505273378, 586596051025281060, 9007233623017472, 10135298755395616, 10135298788818980, 576463123134152704, 648659118198884608, 576601528446486784, 612650112388433920, 140738033617186, 158364042529024, 576601524160956672, 9009467006912576, 9009398278127648, 630506460397305889, 576601525233649664, 576601525233911808, 586734588953364672, 576608397181585408, 657952156652931072, 2302112040960, 10135298738618400, 576462951863685152, 594615922669652032, 576601528455137280, 576621594542344192, 9009673156034560, 603484823968956452, 9007233623017472, 10133099698602020, 604753420406112292]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_76 : LowU true 4222189326831360 tabT 5 :=
  prove_lowU_T true true 4222189326831360 tabT 4222180535567104 rf_f_76_pts rf_f_76_mpts rf_f_76_Z rf_f_76_L 4 rf_f_76_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_77_pts : List Nat := [10, 11, 26, 27, 33]
def rf_f_77_Z : List Nat := []
def rf_f_77_L : List Nat := []
def rf_f_77_mpts : List Nat := [1024, 2048, 67108864, 134217728, 8589934592]
def rf_f_77_tr : List Nat := [9007233623541888, 9290873858818080, 9007199791743008, 2474505273380, 585751626095132708, 9007233623017472, 9290873858818080, 10135298721841184, 2474505289760, 621780423114096676, 648678909407283200, 604753420414355748, 9009398814869504, 2474505273378, 586596051025281060, 9007233623017472, 10135298755395616, 10135298788818980, 576463123134152704, 648659118198884608, 576601528446486784, 612650112388433920, 140738033617186, 158364042529024, 576601524160956672, 9009467006912576, 9009398278127648, 630506460397305889, 576601525233649664, 576601525233911808, 586734588953364672, 576608397181585408, 657952156652931072, 2302112040960, 10135298738618400, 576462951863685152, 594615922669652032, 576601528455137280, 576621594542344192, 9009673156034560, 603484823968956452, 9007233623017472, 10133099698602020, 604753420406112292]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_77 : LowU true 865548760611228675 tabT 5 :=
  prove_lowU_T true true 865548760611228675 tabT 865548751819964419 rf_f_77_pts rf_f_77_mpts rf_f_77_Z rf_f_77_L 4 rf_f_77_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_78_pts : List Nat := [10, 11, 26, 27, 33, 41]
def rf_f_78_Z : List Nat := []
def rf_f_78_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_78 : LowU true 217020518665817100 tabT 4 :=
  prove_lowU true true 217020518665817100 tabT 217018310851297292 rf_f_78_pts rf_f_78_Z rf_f_78_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_79_pts : List Nat := [10, 11, 26, 27, 33, 41]
def rf_f_79_Z : List Nat := [723401732675734026, 723402827892394506, 1080880403494997764, 1080880403494997768, 1080880403495259904, 579507052351247, 144131745174785807, 723401728380766730, 1080880403494997760, 16557098929935, 721994332022049285, 361706383223360010, 4238617326063360, 1080863975245086735, 363108260549100810, 868072139797562115, 16557351567360, 434041037028460038, 723401728296551685, 4222189326831360, 865548760611228675, 217020518665817100, 720586935663331840, 11038065953290]
def rf_f_79_L : List Nat := [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4]
def rf_f_79_mpts : List Nat := [1024, 2048, 67108864, 134217728, 8589934592, 2199023255552]
def rf_f_79_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_79 : LowU true 1085102592571150095 tabT 6 :=
  prove_lowU_T true true 1085102592571150095 tabT 1085100384756630287 rf_f_79_pts rf_f_79_mpts rf_f_79_Z rf_f_79_L 5 rf_f_79_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_57⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_58⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_63⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_65⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_66⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_68⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_69⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_70⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_74⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_76⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_77⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_78⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_80_pts : List Nat := [11, 13, 15, 27, 29, 31, 41, 45]
def rf_f_80_Z : List Nat := [12249977906276641280]
def rf_f_80_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_80 : LowU true 12249979005788269056 tabT 6 :=
  prove_lowU true true 12249979005788269056 tabT 12249941619574309376 rf_f_80_pts rf_f_80_Z rf_f_80_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, trivial⟩
    (by decide +kernel)
def rf_f_81_pts : List Nat := [10, 11, 12, 26, 27, 41]
def rf_f_81_Z : List Nat := [1080880403494997760]
def rf_f_81_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_81 : LowU true 1080880403495001856 tabT 6 :=
  prove_lowU true true 1080880403495001856 tabT 1080878204270412544 rf_f_81_pts rf_f_81_Z rf_f_81_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_82_pts : List Nat := [10, 11, 13, 26, 27, 41]
def rf_f_82_Z : List Nat := [1080880403494997760]
def rf_f_82_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_82 : LowU true 1080880403495005952 tabT 6 :=
  prove_lowU true true 1080880403495005952 tabT 1080878204270412544 rf_f_82_pts rf_f_82_Z rf_f_82_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_83_pts : List Nat := [10, 11, 26, 27, 28, 41]
def rf_f_83_Z : List Nat := [1080880403494997760]
def rf_f_83_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_83 : LowU true 1080880403763433216 tabT 6 :=
  prove_lowU true true 1080880403763433216 tabT 1080878204270412544 rf_f_83_pts rf_f_83_Z rf_f_83_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_84_pts : List Nat := [8, 9, 40, 42, 43, 46, 47]
def rf_f_84_Z : List Nat := [186916976765440, 16492674420480, 93458488382720]
def rf_f_84_L : List Nat := [4, 4, 3]
def rf_f_84_mpts : List Nat := [256, 512, 1099511627776, 4398046511104, 8796093022208, 70368744177664, 140737488355328]
def rf_f_84_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_84 : LowU true 280375465148160 tabT 5 :=
  prove_lowU_T true false 280375465148160 tabT 54975581453312 rf_f_84_pts rf_f_84_mpts rf_f_84_Z rf_f_84_L 4 rf_f_84_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_85_pts : List Nat := [8, 9, 40, 42, 43, 46, 47, 57]
def rf_f_85_Z : List Nat := [280375465148160]
def rf_f_85_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_85 : LowU true 144395563541004032 tabT 6 :=
  prove_lowU true false 144395563541004032 tabT 54975581453312 rf_f_85_pts rf_f_85_Z rf_f_85_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, trivial⟩
    (by decide +kernel)
def rf_f_86_pts : List Nat := [8, 9, 40, 42, 43, 46, 47, 60]
def rf_f_86_Z : List Nat := [280375465148160]
def rf_f_86_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_86 : LowU true 1153201880071995136 tabT 6 :=
  prove_lowU true false 1153201880071995136 tabT 54975581453312 rf_f_86_pts rf_f_86_Z rf_f_86_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, trivial⟩
    (by decide +kernel)
def rf_f_87_pts : List Nat := [8, 9, 40, 42, 43, 46, 47, 61]
def rf_f_87_Z : List Nat := [280375465148160]
def rf_f_87_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_87 : LowU true 2306123384678842112 tabT 6 :=
  prove_lowU true false 2306123384678842112 tabT 54975581453312 rf_f_87_pts rf_f_87_Z rf_f_87_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, trivial⟩
    (by decide +kernel)
def rf_f_88_pts : List Nat := [9, 25, 43, 46, 57, 59, 60, 62]
def rf_f_88_Z : List Nat := [720586935663331840]
def rf_f_88_L : List Nat := [4]
def rf_f_88_mpts : List Nat := [512, 33554432, 8796093022208, 70368744177664, 144115188075855872, 576460752303423488, 1152921504606846976, 4611686018427387904]
def rf_f_88_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_88 : LowU true 6485282420969986560 tabT 5 :=
  prove_lowU_T true false 6485282420969986560 tabT 19792685717504 rf_f_88_pts rf_f_88_mpts rf_f_88_Z rf_f_88_L 4 rf_f_88_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_89_pts : List Nat := [9, 24, 43, 47, 56, 58, 60, 62]
def rf_f_89_Z : List Nat := [186916976765440]
def rf_f_89_L : List Nat := [4]
def rf_f_89_mpts : List Nat := [512, 16777216, 8796093022208, 140737488355328, 72057594037927936, 288230376151711744, 1152921504606846976, 4611686018427387904]
def rf_f_89_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_89 : LowU true 6125082411626703360 tabT 5 :=
  prove_lowU_T true false 6125082411626703360 tabT 37384804673536 rf_f_89_pts rf_f_89_mpts rf_f_89_Z rf_f_89_L 4 rf_f_89_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_90_pts : List Nat := [10, 11, 28, 29, 30, 31, 41]
def rf_f_90_Z : List Nat := [16492674420480]
def rf_f_90_L : List Nat := [4]
def rf_f_90_mpts : List Nat := [1024, 2048, 268435456, 536870912, 1073741824, 2147483648, 2199023255552]
def rf_f_90_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_90 : LowU true 17293839065803656960 tabT 5 :=
  prove_lowU_T true true 17293839065803656960 tabT 17293836862753866496 rf_f_90_pts rf_f_90_mpts rf_f_90_Z rf_f_90_L 4 rf_f_90_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, trivial⟩
    (by decide +kernel)
def rf_f_91_pts : List Nat := [9, 25, 42, 46, 57, 58, 61, 62]
def rf_f_91_Z : List Nat := [2449995581255328256]
def rf_f_91_L : List Nat := [3]
def rf_f_91_mpts : List Nat := [512, 33554432, 4398046511104, 70368744177664, 144115188075855872, 288230376151711744, 2305843009213693952, 4611686018427387904]
def rf_f_91_tr : List Nat := [10414608507881536, 27586747277901858, 10135298788950017, 27586746757939232, 666675990608609281, 10416773765660672, 9009398295175200, 288072684142628, 612654476083732514, 9009398831775744, 27586746758078496, 639511217433608193, 9570183576422400, 27023866043957280, 9007269618384897, 639651919471579233, 27162336343500928, 576621315370915904, 27448249623251233, 28015557894733889, 1619001409]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_91 : LowU true 7349986743765984768 tabT 5 :=
  prove_lowU_T true false 7349986743765984768 tabT 37385073091584 rf_f_91_pts rf_f_91_mpts rf_f_91_Z rf_f_91_L 4 rf_f_91_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_92_pts : List Nat := [8, 9, 40, 58, 59, 62, 63]
def rf_f_92_Z : List Nat := []
def rf_f_92_L : List Nat := []
def rf_f_92_mpts : List Nat := [256, 512, 1099511627776, 288230376151711744, 576460752303423488, 4611686018427387904, 9223372036854775808]
def rf_f_92_tr : List Nat := [594622519740090496, 676252465766598756, 576608258669021184, 153967640447328, 9009398815010848, 2336999211043, 640214872679907360, 9009605023631360, 10416911137505312, 603484687100411936, 9009398848424128, 9009398831775776, 676105299811250208, 9007233623001088, 9009604973436960, 9009467551252512, 594640111925329952, 9009398278131712, 603484549627908128, 9007233623009280, 9009467584811040, 604186072422940704, 9009604990076992, 9009398815002656, 140772426909792, 9009604990205984, 576603758071517216, 2146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_92 : LowU true 14699805262252880640 tabT 5 :=
  prove_lowU_T true false 14699805262252880640 tabT 54979003953152 rf_f_92_pts rf_f_92_mpts rf_f_92_Z rf_f_92_L 4 rf_f_92_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_93_pts : List Nat := [24, 25, 40, 42, 43, 46, 47]
def rf_f_93_Z : List Nat := []
def rf_f_93_L : List Nat := []
def rf_f_93_mpts : List Nat := [16777216, 33554432, 1099511627776, 4398046511104, 8796093022208, 70368744177664, 140737488355328]
def rf_f_93_tr : List Nat := [576608121231124608, 640786620848539746, 576608397181716480, 153967640447200, 9009398815010848, 9853961184083968, 640214872679907360, 9009605023631360, 9572486207373344, 603484893258842144, 576601526299154624, 576601525233649664, 612643517466675200, 576604066780678144, 576610320252928032, 594615922669390016, 594615922669389888, 9009398865334272, 603484549627908128, 9007233623009280, 9009467584811040, 604186072422940704, 9007199808391232, 9009398815002656, 140772426909792, 9009604990205984, 576603758071517216, 2146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_93 : LowU true 280379743272960 tabT 5 :=
  prove_lowU_T true false 280379743272960 tabT 54979809247232 rf_f_93_pts rf_f_93_mpts rf_f_93_Z rf_f_93_L 4 rf_f_93_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_94_pts : List Nat := [8, 24, 43, 47, 57, 59, 61, 63]
def rf_f_94_Z : List Nat := []
def rf_f_94_L : List Nat := []
def rf_f_94_mpts : List Nat := [256, 16777216, 8796093022208, 140737488355328, 144115188075855872, 576460752303423488, 2305843009213693952, 9223372036854775808]
def rf_f_94_tr : List Nat := [10414608507881536, 9572348768419874, 9009673692905504, 10135298184970276, 585470151118430240, 9007238991726592, 9572348852305956, 10135298721849376, 9009536253976608, 675542143665840162, 9009467534346368, 9009398848552992, 9009536253960224, 576616883491569697, 9009535725340704, 9009398831775776, 9009398848421920, 585470151118426144, 576612658863540224, 621637521004038176, 576621315370915904, 9433851113769249, 594624718762412096, 140771856484352, 657666318526318592, 576462985695991808, 576601524160170368, 576601526307391552, 612491991019948032, 576605922206418944, 585608723414648832, 576462985694951424, 576601524160956416, 36515612736]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_94 : LowU true 12249977904850556160 tabT 5 :=
  prove_lowU_T true false 12249977904850556160 tabT 37384804652032 rf_f_94_pts rf_f_94_mpts rf_f_94_Z rf_f_94_L 4 rf_f_94_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_95_pts : List Nat := [14, 15, 30, 31, 41]
def rf_f_95_Z : List Nat := []
def rf_f_95_L : List Nat := []
def rf_f_95_mpts : List Nat := [16384, 32768, 1073741824, 2147483648, 2199023255552]
def rf_f_95_tr : List Nat := [9007233623541888, 9290873858818080, 9007199791743008, 2474505273380, 585751626095132708, 9007233623017472, 9290873858818080, 10135298721841184, 2474505289760, 621780423114096676, 648678909407283200, 604753420414355748, 9009398814869504, 2474505273378, 586596051025281060, 9007233623017472, 10135298755395616, 10135298788818980, 576463123134152704, 648659118198884608, 576601528446486784, 612650112388433920, 140738033617186, 158364042529024, 576601524160956672, 9009467006912576, 9009398278127648, 630506460397305889, 576601525233649664, 576601525233911808, 586734588953364672, 576608397181585408, 657952156652931072, 2302112040960, 10135298738618400, 576462951863685152, 594615922669652032, 576601528455137280, 576621594542344192, 9009673156034560, 603484823968956452, 9007233623017472, 10133099698602020, 604753420406112292]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_95 : LowU true 14051445245434970880 tabT 5 :=
  prove_lowU_T true true 14051445245434970880 tabT 14051443043190440704 rf_f_95_pts rf_f_95_mpts rf_f_95_Z rf_f_95_L 4 rf_f_95_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_96_pts : List Nat := [11, 13, 15, 27, 29, 31, 44]
def rf_f_96_Z : List Nat := []
def rf_f_96_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_96 : LowU true 6124988954564405760 tabT 4 :=
  prove_lowU true true 6124988954564405760 tabT 6124971359559746048 rf_f_96_pts rf_f_96_Z rf_f_96_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_97_pts : List Nat := [11, 12, 15, 27, 28, 31, 44]
def rf_f_97_Z : List Nat := []
def rf_f_97_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_97 : LowU true 11024980115648977152 tabT 4 :=
  prove_lowU true true 11024980115648977152 tabT 11024962520912756992 rf_f_97_pts rf_f_97_Z rf_f_97_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_98_pts : List Nat := [12, 13, 28, 29, 41, 44, 45]
def rf_f_98_Z : List Nat := [2449995581255328256]
def rf_f_98_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_98 : LowU true 3674993371882992384 tabT 4 :=
  prove_lowU true true 3674993371882992384 tabT 3674938395496284928 rf_f_98_pts rf_f_98_Z rf_f_98_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_99_pts : List Nat := [10, 13, 15, 26, 29, 31, 45]
def rf_f_99_Z : List Nat := []
def rf_f_99_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_99 : LowU true 11889684438444975360 tabT 4 :=
  prove_lowU true true 11889684438444975360 tabT 11889649251321381120 rf_f_99_pts rf_f_99_Z rf_f_99_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_100_pts : List Nat := [10, 11, 26, 27, 44, 45]
def rf_f_100_Z : List Nat := []
def rf_f_100_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_100 : LowU true 17294086452145032960 tabT 4 :=
  prove_lowU true true 17294086452145032960 tabT 17294033675385570048 rf_f_100_pts rf_f_100_Z rf_f_100_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_101_pts : List Nat := [10, 11, 12, 13, 14, 15, 26, 27, 28, 29, 30, 31, 41, 44, 45]
def rf_f_101_Z : List Nat := [12249979005788269056, 1080880403495001856, 1080880403495005952, 1080880403763433216, 144395563541004032, 1153201880071995136, 2306123384678842112, 12249977906276641280, 1080880403494997760, 280375465148160, 6485282420969986560, 6125082411626703360, 17293839065803656960, 7349986743765984768, 14699805262252880640, 280379743272960, 12249977904850556160, 14051445245434970880, 6124988954564405760, 11024980115648977152, 3674993371882992384, 11889684438444975360, 6124988953138320640, 17294086452145032960]
def rf_f_101_L : List Nat := [6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4]
def rf_f_101_mpts : List Nat := [1024, 2048, 4096, 8192, 16384, 32768, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 2199023255552, 17592186044416, 35184372088832]
def rf_f_101_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_101 : LowU true 18374966859414961920 tabT 6 :=
  prove_lowU_T true true 18374966859414961920 tabT 18374911879605650176 rf_f_101_pts rf_f_101_mpts rf_f_101_Z rf_f_101_L 5 rf_f_101_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_80⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_81⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_82⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_83⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_85⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_86⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_87⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_91⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_92⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_93⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_94⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_95⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_96⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_97⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_98⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_102_pts : List Nat := [4, 11, 13, 15, 36, 41, 45]
def rf_f_102_Z : List Nat := [186916976765440]
def rf_f_102_L : List Nat := [4]
def rf_f_102_mpts : List Nat := [16, 2048, 8192, 32768, 68719476736, 2199023255552, 35184372088832]
def rf_f_102_tr : List Nat := [28591701467992065, 27303110934265921, 9009398303950912, 10135298738618401, 27023797324492835, 422214126016576, 9290873808486432, 630644720753842208, 422251128162368, 6665814409312, 27021668111093825, 576605922206681088, 27021701925570560, 576601524160956416, 576619116347000896, 630510751068866624, 9009467534350400, 9009467551252513, 27866126847705124, 9290873791584256, 594477590891335712, 422246833195200, 576467349398618213, 576619116337954817, 576601529528617280, 147644878161920, 444203788140645, 576467349926969376, 594615923743131648, 9009398295042048, 648525012751482912, 648659118198884352, 576467349398620416, 576619117411713025, 164961113606144, 422214092587045, 594481747907838048, 576605888929071105, 576601524159907904, 422213564237824, 2268279734304, 576467349926969376, 9009398814998529, 9288674768453665, 422214075809824, 9009398815002656, 426611141902372, 281509336862753, 594615922661412897, 576601525233911808, 28147600750673921, 594615922669389888, 28431240407287808, 594615926964357120, 27021700851828736, 576601491402397696, 576601525233649664, 28147600750673921, 666673516708366400, 576467692979357696, 27303181189251073, 10135298721716224, 9009398814998564, 18441112100683809, 666954958415599616, 585468055736287297, 10557511213121536, 576467452989430052, 9290943584803137, 422246833195072, 9288708599578720, 422214075809824, 666695508005355552, 576605889532794944, 594475185181034560, 27021700851828736, 143039599216640, 594481954594885667, 2268279746561, 576467349910192161, 585470151118422017, 630649118809391136, 576460789884784641, 27021700852877312, 594629117882927104, 9147972789207073, 27303175820541953, 576605889532795200, 594637913975949312, 28431240407435264, 594637913975949312, 28429075727384577, 428843902961728, 10416842434674784, 27303142559318113, 9288708599846912, 444204325163041, 648659118189576225, 594615889911879680, 422213538942976, 576467692996001888, 9009398814998529, 9290873791709217, 18016598069739553, 9290873281185856, 9009398814998560, 576467349398356065, 9009398814998529, 594620286348169249, 288072071907648, 285943353442336, 140771856744544]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_102 : LowU true 187282048985685 tabT 6 :=
  prove_lowU_T true true 187282048985685 tabT 149829934121541 rf_f_102_pts rf_f_102_mpts rf_f_102_Z rf_f_102_L 5 rf_f_102_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_103_pts : List Nat := [4, 5, 10, 11, 36, 37, 41]
def rf_f_103_Z : List Nat := [16492674420480]
def rf_f_103_L : List Nat := [4]
def rf_f_103_mpts : List Nat := [16, 32, 1024, 2048, 68719476736, 137438953472, 2199023255552]
def rf_f_103_tr : List Nat := [28288236258459649, 28710484744601665, 10698248163952640, 9570252295766080, 9572554926850080, 27021700843839522, 9009742462588928, 576465150987599904, 9009398848428288, 27586884750422048, 431010168707072, 9009673692905504, 9572554960420898, 27584650797260834, 10135642319099904, 684549789597188132, 281515787814912, 6597094932576, 666673482339581953, 612489590132967424, 448641555236992, 6597094932576, 27021668094316609, 594620320715900928, 27021700851828736, 576601525234698240, 612489586903353344, 594615889911879808, 167160135550976, 431046149015680, 576601524159905888, 169634038286400, 9007302342869090, 422246825066534, 10698248675262498, 422214109372450, 9290873279873120, 18017010453708832, 9291010718828544, 10698386147770400, 576467418117832802, 9009673709682689, 27584548355309600, 422214075684864, 9009398815019008, 27584650797277222, 10135642319099904, 684549514719281188, 431045074225344, 576467349398356068, 158364034531329, 648659085507432448, 18014508031150464, 576605928650180608, 156580557359104, 9288778392797282, 576465150886940704, 9009398848428288, 27021700843839520, 10135298721716480, 27868634621804580, 422214075684864, 9290873791713313, 576467486821056546, 9007306629316609, 283674604093472, 576467349398356064, 576601489792172033, 576601526307391616, 27028194860730368, 27028194859685888, 142936528654336, 622062069889501344, 18300273151836194, 576610320252930048, 439839019239744, 612656675098722341, 10555348134264833, 448601281137056, 694682481281990720, 576465150920362149, 27021700843831297, 9009398278002688, 9009398848552994, 422214126166048, 576467349398356064, 576601490882560001, 576605922206943232, 422213563975680, 10416773698551841, 694119904529481760, 27023865532907554, 145169903257600, 576610287495544833, 27021702999312384, 666532746461452288, 431047221184512, 594481747907838048, 612634719225382976, 27021702991060992, 666532746461452288, 576465189013030912, 27021700843831297, 9009398278002688, 9009398848552994, 422315544698912, 439912025694304, 281475513712736, 694682480208248932, 684714305635106852, 576610287495420032, 27584585845571620, 439806261729280, 9009398303162464, 9009467534491684, 576882966479896608, 576465255601799233, 426713591060481, 281512130379809, 621637486065877088, 612632520202266624, 27028194850773154, 576612865021581312, 621637527496821152, 10416773732114432, 576465150375100512, 10135298805727233, 422214075682848, 594481747899449440, 594620322863384960, 9288743598426176, 594620322854994016, 426612122196032, 149567949766752, 27023797324488704, 422214075685120, 27028194859827232, 9570183576557568, 426612139102241, 684714305635115040, 594615889911879808, 27021666492612641, 422214075682816, 576601526307389536, 612639119420164096, 140771856484416, 576601491402526721, 612639120493381632, 422214075684992, 576601525233909856, 594481747908364288, 612489584765831168, 27303176902543424, 587297574350227456, 27868359727132672, 10698248725469184, 10698661025546273, 9290873279873122, 167162921091104, 27024072202403874, 422214142793728, 693556817053237280, 10696085632346496, 6597606768674, 9007302334349313, 576467419703285925, 9009535725602817, 9007302334349344, 612656675098722342, 9147971103227905, 431049370241152, 576627913512714337, 9572554398656512, 9007304481845282, 10696049685430304, 9009398303162466]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_103 : LowU true 17523466571760 tabT 6 :=
  prove_lowU_T true true 17523466571760 tabT 15118284882880 rf_f_103_pts rf_f_103_mpts rf_f_103_Z rf_f_103_L 5 rf_f_103_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, trivial⟩
    (by decide +kernel)
def rf_f_104_pts : List Nat := [5, 10, 12, 14, 33, 37, 44]
def rf_f_104_Z : List Nat := [93458488382720]
def rf_f_104_L : List Nat := [3]
def rf_f_104_mpts : List Nat := [32, 1024, 4096, 16384, 8589934592, 137438953472, 17592186044416]
def rf_f_104_tr : List Nat := [10280502456371264, 648659124632164608, 576601524160956416, 422214075685120, 684687921659248736, 576627912440547328, 648663516244346880, 612630322244487460, 576605922206943232, 10135298822379584, 27023797324496928, 422214075684864, 9290873791709216, 156579475495009, 9291079966928929, 9290873808486432, 9009605023784994, 9290942561517600, 9009467534479395, 585470219837902880, 594629116809183265, 576601524160956416, 9288742959319104, 422214075682916, 576601524159905888, 648518381783484480, 9290873808361536, 594615923743129696, 594620320715900928, 576627912439236608, 576623515466205184, 147782316853568, 9853892514943011, 9009467534479392, 9009673692909601, 9291079966920739, 9290873791713312, 594477590891335712, 594615922669390016, 576601525234698496, 594615923743131712, 576619116347525120, 594615922669390080, 9291148141414464, 630510820333326336, 576605922206681088, 594615923743131648, 9007302342608896, 9291148669616160, 9007306637574208, 9290942511190048, 27866126847705120, 9009742429034496, 10698248775929888, 9291148686393376, 9290873808486432, 9009742429175844, 648520855139270688, 594615922669651968, 576605922206681088, 288347478036480, 576467349398356064, 594620320715900928, 426649166284864, 9009398831775777, 9009467534475296, 576601524151910433, 594615924808484928, 576605922206418944, 576605922206418944, 612630322244225024, 576601524160169984, 648659118197835840, 10135366913902592, 2199577051169, 9572417555009569, 9290942511190048, 9290873791709216, 9290942578298912, 9009467534475296, 9291148686397440, 9290873858818081, 9009398814998560, 10135298738618402, 9290873791709216, 9290873791709216, 9291148736729120, 585470425996328997, 594615922670436385, 594633519150663680, 576601525233649728, 576601524161481088, 630926198960293888, 594629083002961921, 27868221743564864, 576601491402397696, 684687921659512832, 585468055736551424, 630649118809391139, 422214075684928, 9009467534479392, 27309739083956256, 10135366913886208, 576605922198425636, 594475189476001792, 27021700852877312, 9009467014518784, 9572348785066016, 18302470581125216, 576467625878493184, 576465150903584864, 28147601824415745, 9009604973303808, 9009398815002656, 281476587327585, 594615924808892449, 576465220680030208, 9007302334349313, 9291148669616160, 9009536287506468, 576467624788099104, 657666319164112928, 576608121230878976, 648949394099406913, 9288709673715712, 9009467534475296, 576605888375291941, 576601525233649792, 10135366912706560, 10135573616529444, 9009398831775777, 9009398815002624, 9009398898884641, 594620323928868960, 630649118809393344, 576605887846942720, 576601525233649792, 585608723414648832, 9853892481396736, 2405735469091, 9009398882107425, 9290942511194144, 9458067750391843, 9009398831646752, 10135367458099232, 9572417504690209, 9291148686397472, 10135367457966498, 10135367458095137, 9009398278131745, 9009467551268897, 585470220928423968, 27305547195879424, 9288781614286848, 439840084852832, 10416841907241056, 594620286884780064, 594633515929438464, 9009467005864000, 9572348768419876, 576460787737038880, 594620320716163072, 594615923744180288, 594615922669914112, 594620320715900928, 594475185181034496, 594624719837202496, 576601524159907840, 630649117734864960, 576601524159907904, 594620321789642752, 594633515929436160, 9009467534475265, 27023866060734496, 28149765430577152, 27021700843835393, 594615922670700608, 34368129088]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_104 : LowU true 94188632823210 tabT 6 :=
  prove_lowU_T true true 94188632823210 tabT 76450417869194 rf_f_104_pts rf_f_104_mpts rf_f_104_Z rf_f_104_L 5 rf_f_104_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩
    (by decide +kernel)
def rf_f_105_pts : List Nat := [1, 3, 6, 9, 35, 38, 43, 46]
def rf_f_105_Z : List Nat := [11038065953290]
def rf_f_105_L : List Nat := [4]
def rf_f_105_mpts : List Nat := [2, 8, 64, 512, 34359738368, 274877906944, 8796093022208, 70368744177664]
def rf_f_105_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_105 : LowU true 99342593579610 tabT 5 :=
  prove_lowU_T true false 99342593579610 tabT 19868518733840 rf_f_105_pts rf_f_105_mpts rf_f_105_Z rf_f_105_L 4 rf_f_105_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_106_pts : List Nat := [0, 2, 6, 8, 35, 39, 43, 47]
def rf_f_106_Z : List Nat := [21845]
def rf_f_106_L : List Nat := [3]
def rf_f_106_mpts : List Nat := [1, 4, 64, 256, 34359738368, 549755813888, 8796093022208, 140737488355328]
def rf_f_106_tr : List Nat := [27028194859948224, 27028194860996992, 27028194860734528, 576608121230342272, 604471947585128547, 27021705138546816, 612647913364916288, 576601525233649664, 576465150375100451, 684696712383563840, 604186071877552128, 27021707286030400, 630644719688353856, 630647056150706176, 576465150375100451, 145169903781888]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_106 : LowU true 187647121184085 tabT 5 :=
  prove_lowU_T true false 187647121184085 tabT 37529424253968 rf_f_106_pts rf_f_106_mpts rf_f_106_Z rf_f_106_L 4 rf_f_106_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩
    (by decide +kernel)
def rf_f_107_pts : List Nat := [0, 1, 32, 42, 43, 46, 47]
def rf_f_107_Z : List Nat := []
def rf_f_107_L : List Nat := []
def rf_f_107_mpts : List Nat := [1, 2, 4294967296, 4398046511104, 8796093022208, 70368744177664, 140737488355328]
def rf_f_107_tr : List Nat := [594622519740090496, 676252465766598756, 576608258669021184, 153967640447328, 9009398815010848, 2336999211043, 640214872679907360, 9009605023631360, 10416911137505312, 603484687100411936, 9009398848424128, 9009398831775776, 676105299811250208, 9007233623001088, 9009604973436960, 9009467551252512, 594640111925329952, 9009398278131712, 603484549627908128, 9007233623009280, 9009467584811040, 604186072422940704, 9009604990076992, 9009398815002656, 140772426909792, 9009604990205984, 576603758071517216, 2146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_107 : LowU true 224519415450675 tabT 5 :=
  prove_lowU_T true false 224519415450675 tabT 214748417072 rf_f_107_pts rf_f_107_mpts rf_f_107_Z rf_f_107_L 4 rf_f_107_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_108_pts : List Nat := [8, 9, 32, 34, 35, 38, 39]
def rf_f_108_Z : List Nat := []
def rf_f_108_L : List Nat := []
def rf_f_108_mpts : List Nat := [256, 512, 4294967296, 17179869184, 34359738368, 274877906944, 549755813888]
def rf_f_108_tr : List Nat := [576608121231124608, 640786620848539746, 576608397181716480, 153967640447200, 9009398815010848, 9853961184083968, 640214872679907360, 9009605023631360, 9572486207373344, 603484893258842144, 576601526299154624, 576601525233649664, 612643517466675200, 576604066780678144, 576610320252928032, 594615922669390016, 594615922669389888, 9009398865334272, 603484549627908128, 9007233623009280, 9009467584811040, 604186072422940704, 9007199808391232, 9009398815002656, 140772426909792, 9009604990205984, 576603758071517216, 2146]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_108 : LowU true 1095216725760 tabT 5 :=
  prove_lowU_T true false 1095216725760 tabT 214748429312 rf_f_108_pts rf_f_108_mpts rf_f_108_Z rf_f_108_L 4 rf_f_108_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_109_pts : List Nat := [14, 15, 33, 41]
def rf_f_109_Z : List Nat := []
def rf_f_109_L : List Nat := []
def rf_f_109_mpts : List Nat := [16384, 32768, 8589934592, 2199023255552]
def rf_f_109_tr : List Nat := [2199593682944, 9009398814998560, 9009536253952033, 9009398814998561, 621637520979001376, 9009398814869632, 9009398831775778, 9009536253960224, 9009536287375394, 585608726107521056, 612641316295288832, 604190470460934306, 9572348768290816, 9009398848552992, 586033101071851554, 9007233623009280, 9009398815006752, 9572348768432162, 612632520202518528, 576610320252928034, 612489585838524416, 576605922206418944, 576460786671550496, 594615922669389952, 576605922206418944, 586171675029014562, 576608259742513152, 9009535717081088, 603484549678243872, 9007233623009280, 9572348768428066, 604190470452674594]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_109 : LowU true 215242286089155 tabT 5 :=
  prove_lowU_T true true 215242286089155 tabT 213034672849859 rf_f_109_pts rf_f_109_mpts rf_f_109_Z rf_f_109_L 4 rf_f_109_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_110_pts : List Nat := [1, 2, 6, 9, 34, 38, 42, 46]
def rf_f_110_Z : List Nat := []
def rf_f_110_L : List Nat := []
def rf_f_110_mpts : List Nat := [2, 4, 64, 512, 17179869184, 274877906944, 4398046511104, 70368744177664]
def rf_f_110_tr : List Nat := [9009536253823168, 9009536270729248, 9009604973445152, 9291011281002532, 585890202191527968, 9009398865201152, 9572348768428064, 9009398814867489, 9291011230662689, 639933394498748448, 9009536253823360, 9009398831775776, 9572623679889443, 576634475677622305, 9009810603247648, 9009605006983200, 9009398831779872, 585470151151980578, 576630387415844864, 694266861121964066, 576608121230342272, 604471947585128547, 576601528446625920, 648659118198097984, 576605922206419072, 145169894750208, 594615923743131648, 576601524161480832, 684549515264796672, 576605922206418944, 586453151566006272, 576463195074603008, 576601524151519232, 35441871040]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_110 : LowU true 112588272723558 tabT 5 :=
  prove_lowU_T true false 112588272723558 tabT 37529424258080 rf_f_110_pts rf_f_110_mpts rf_f_110_Z rf_f_110_L 4 rf_f_110_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_111_pts : List Nat := [4, 11, 12, 15, 36, 44]
def rf_f_111_Z : List Nat := []
def rf_f_111_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_111 : LowU true 168882409085337 tabT 4 :=
  prove_lowU true true 168882409085337 tabT 151221503525257 rf_f_111_pts rf_f_111_Z rf_f_111_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_112_pts : List Nat := [2, 3, 6, 7, 32, 40]
def rf_f_112_Z : List Nat := []
def rf_f_112_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_112 : LowU true 56294136401100 tabT 4 :=
  prove_lowU true false 56294136401100 tabT 55190329805824 rf_f_112_pts rf_f_112_Z rf_f_112_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_113_pts : List Nat := [5, 11, 13, 15, 36, 44]
def rf_f_113_Z : List Nat := [43690]
def rf_f_113_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_113 : LowU true 93823560624810 tabT 4 :=
  prove_lowU true true 93823560624810 tabT 76162655060618 rf_f_113_pts rf_f_113_Z rf_f_113_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩
    (by decide +kernel)
def rf_f_114_pts : List Nat := [12, 13, 14, 15, 33, 44, 45]
def rf_f_114_Z : List Nat := []
def rf_f_114_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_114 : LowU true 263947215237135 tabT 4 :=
  prove_lowU true true 263947215237135 tabT 211162067107855 rf_f_114_pts rf_f_114_Z rf_f_114_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_115_pts : List Nat := [6, 7, 32, 34, 35, 40, 42, 43]
def rf_f_115_Z : List Nat := []
def rf_f_115_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_115 : LowU true 16557098987760 tabT 4 :=
  prove_lowU true false 16557098987760 tabT 2207613251632 rf_f_115_pts rf_f_115_Z rf_f_115_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_116_pts : List Nat := [10, 11, 36, 37, 44, 45]
def rf_f_116_Z : List Nat := []
def rf_f_116_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_116 : LowU true 264913582821135 tabT 4 :=
  prove_lowU true true 264913582821135 tabT 211930866254607 rf_f_116_pts rf_f_116_Z rf_f_116_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_117_pts : List Nat := [5, 10, 13, 15, 37, 45]
def rf_f_117_Z : List Nat := []
def rf_f_117_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_117 : LowU true 182128088229285 tabT 4 :=
  prove_lowU true true 182128088229285 tabT 146806277144965 rf_f_117_pts rf_f_117_Z rf_f_117_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_118_pts : List Nat := [4, 5, 10, 11, 12, 13, 14, 15, 33, 36, 37, 41, 44, 45]
def rf_f_118_Z : List Nat := [187282048985685, 17523466571760, 94188632823210, 99342593579610, 187647121205930, 16557098929935, 280375465148160, 187647121184085, 224519415450675, 1095216725760, 215242286089155, 112588272723558, 168882409085337, 93823560602965, 56294136401100, 93823560624810, 263947215237135, 16557098987760, 264913582821135, 182128088229285, 16492674420480, 11038065953290, 186916976765440, 21845]
def rf_f_118_L : List Nat := [6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3]
def rf_f_118_mpts : List Nat := [16, 32, 1024, 2048, 4096, 8192, 16384, 32768, 8589934592, 68719476736, 137438953472, 2199023255552, 17592186044416, 35184372088832]
def rf_f_118_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_118 : LowU true 281470681808895 tabT 6 :=
  prove_lowU_T true true 281470681808895 tabT 226280351990735 rf_f_118_pts rf_f_118_mpts rf_f_118_Z rf_f_118_L 5 rf_f_118_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_102⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_104⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_105⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_106⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_107⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_108⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_109⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_110⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_111⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_112⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_113⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_114⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_115⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_116⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_117⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_119_pts : List Nat := [20, 26, 28, 30, 52]
def rf_f_119_Z : List Nat := [6148820867675914240]
def rf_f_119_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_119 : LowU true 6157828066930655232 tabT 6 :=
  prove_lowU true true 6157828066930655232 tabT 6153324465892950016 rf_f_119_pts rf_f_119_Z rf_f_119_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, trivial⟩
    (by decide +kernel)
def rf_f_120_pts : List Nat := [21, 27, 29, 31, 52]
def rf_f_120_Z : List Nat := [2863267840]
def rf_f_120_L : List Nat := [3]
def rf_f_120_mpts : List Nat := [2097152, 134217728, 536870912, 2147483648, 4503599627370496]
def rf_f_120_tr : List Nat := [18020995604682816, 576605922206681088, 576601525233649728, 576601525233649792, 594615922669389824, 594901762969042945, 612911763415240705, 9431611339309057, 603766265122789537, 10280503051681825, 27021632660969504, 9572348768295168, 585470186551906336, 576467418101452832, 9009398815002625, 32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_120 : LowU true 6148820869107548160 tabT 5 :=
  prove_lowU_T true true 6148820869107548160 tabT 6144317266659508224 rf_f_120_pts rf_f_120_mpts rf_f_120_Z rf_f_120_L 4 rf_f_120_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩
    (by decide +kernel)
def rf_f_121_pts : List Nat := [20, 27, 28, 30, 52]
def rf_f_121_Z : List Nat := [5787125522518507520]
def rf_f_121_L : List Nat := [3]
def rf_f_121_mpts : List Nat := [1048576, 134217728, 268435456, 1073741824, 4503599627370496]
def rf_f_121_tr : List Nat := [576463055488436288, 576605889465810945, 27305271789357120, 422248980678720, 594477659082457184, 594615889912008705, 27586746766329856, 422246833195072, 428912622698592, 594479656787253280, 622763423024810084, 424411513882624, 576608191014770849, 603623126773008672, 426612122583041, 594615922669389888, 103087605760]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_121 : LowU true 6510516212833320960 tabT 5 :=
  prove_lowU_T true true 6510516212833320960 tabT 6506012611728506880 rf_f_121_pts rf_f_121_mpts rf_f_121_Z rf_f_121_L 4 rf_f_121_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩
    (by decide +kernel)
def rf_f_122_pts : List Nat := [20, 27, 29, 31, 52]
def rf_f_122_Z : List Nat := []
def rf_f_122_L : List Nat := []
def rf_f_122_mpts : List Nat := [1048576, 134217728, 536870912, 2147483648, 4503599627370496]
def rf_f_122_tr : List Nat := [576463055488436288, 594615923743131648, 576610320253192192, 612630322252613696, 594615922669389824, 594615923734890496, 576605922206681088, 576610320252930112, 576601524159907904, 603904597974583296, 594622519739828224, 604753422561839204, 576612794154747904, 603623125715781728, 594631315832580160, 657952195307636833, 576462985695201280, 576601524160956416, 585890199465101440, 594477453997639680, 576605922206418944, 34368129024]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_122 : LowU true 12273716362325852160 tabT 5 :=
  prove_lowU_T true true 12273716362325852160 tabT 12269212759878860800 rf_f_122_pts rf_f_122_mpts rf_f_122_Z rf_f_122_L 4 rf_f_122_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_123_pts : List Nat := [20, 27, 28, 31, 52]
def rf_f_123_Z : List Nat := []
def rf_f_123_L : List Nat := []
def rf_f_123_mpts : List Nat := [1048576, 134217728, 268435456, 2147483648, 4503599627370496]
def rf_f_123_tr : List Nat := [576463055488436288, 594615923743131648, 576610320253192192, 612630322252613696, 594615922669389824, 594615923734890496, 576605922206681088, 576610320252930112, 576601524159907904, 603904597974583296, 594622519739828224, 604753422561839204, 576612794154747904, 603623125715781728, 594631315832580160, 657952195307636833, 576462985695201280, 576601524160956416, 585890199465101440, 594477453997639680, 576605922206418944, 34368129024]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_123 : LowU true 11067877561816645632 tabT 5 :=
  prove_lowU_T true true 11067877561816645632 tabT 11063373959638089728 rf_f_123_pts rf_f_123_mpts rf_f_123_Z rf_f_123_L 4 rf_f_123_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_124_pts : List Nat := [20, 21, 26, 27, 52]
def rf_f_124_Z : List Nat := []
def rf_f_124_L : List Nat := []
def rf_f_124_mpts : List Nat := [1048576, 2097152, 67108864, 134217728, 4503599627370496]
def rf_f_124_tr : List Nat := [576608121230346368, 622772219117832292, 576608396107974656, 149569627490464, 9009398815006752, 2474438164480, 622763423083659296, 9009536287377408, 10135573599748128, 603484824572919840, 576603723183827072, 145172587350050, 9009398814867489, 576608087398547489, 9009398286387236, 9009398831783969, 594622794617196576, 9009398278131712, 603484549627904033, 9007233623017472, 9009398848557088, 604749022376362017]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_124 : LowU true 1148417905246863360 tabT 5 :=
  prove_lowU_T true true 1148417905246863360 tabT 1143914305415020544 rf_f_124_pts rf_f_124_mpts rf_f_124_Z rf_f_124_L 4 rf_f_124_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_125_pts : List Nat := [26, 27, 52]
def rf_f_125_Z : List Nat := []
def rf_f_125_L : List Nat := []
def rf_f_125_mpts : List Nat := [67108864, 134217728, 4503599627370496]
def rf_f_125_tr : List Nat := [612641316295288832, 586171673904941218, 576612658863278080, 140773500913696, 9009398848552992, 2336999211008, 586171673930235936, 9572348768290816, 9572486207373344, 603484687100411936, 576612658862753792, 140772426909856, 9009398848561184, 576608224837509152, 2199031646242, 9572348768419874, 576608259742367776, 9009536287506432, 603484549661466656, 9007233623009280, 9572348768428032, 604190470452674560]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_125 : LowU true 17361376563765903360 tabT 5 :=
  prove_lowU_T true true 17361376563765903360 tabT 17356872963937206272 rf_f_125_pts rf_f_125_mpts rf_f_125_Z rf_f_125_L 4 rf_f_125_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_126_pts : List Nat := [26, 27, 30, 31, 52]
def rf_f_126_Z : List Nat := []
def rf_f_126_L : List Nat := []
def rf_f_126_mpts : List Nat := [67108864, 134217728, 1073741824, 2147483648, 4503599627370496]
def rf_f_126_tr : List Nat := [648678909407283200, 622772216970348836, 9009467534346240, 9009398882107424, 9290873791709220, 576601490395906084, 9290873263097892, 10135298721841184, 9009398814998528, 612492023827677217, 9007233623279680, 2336999211040, 10135573666856992, 576603998061068324, 9009398814998528, 9009673760014370, 576605888442417188, 9009673156034560, 2474505289760, 576612554164535328, 10135298193229860, 10133099698585636, 9009398815014948, 140774608472097, 9009398882123808, 576608361739599908, 2199031646244, 2474438164516, 648665991219396644, 576601524160167972, 145169902995456, 9009398865201408, 9853823745138722, 576460791571548416, 622772218580961316, 612630321178871808, 586734625468975268, 9009536287506432, 10135298755403808, 576601526307391488, 158364042528896]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_126 : LowU true 3689292523182489600 tabT 5 :=
  prove_lowU_T true true 3689292523182489600 tabT 3684788920132567040 rf_f_126_pts rf_f_126_mpts rf_f_126_Z rf_f_126_L 4 rf_f_126_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_127_pts : List Nat := [21, 26, 29, 30]
def rf_f_127_Z : List Nat := []
def rf_f_127_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_127 : LowU true 7378585041211097088 tabT 4 :=
  prove_lowU true true 7378585041211097088 tabT 7378585039531278336 rf_f_127_pts rf_f_127_Z rf_f_127_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_128_pts : List Nat := [20, 26, 28, 30]
def rf_f_128_Z : List Nat := [1431633920]
def rf_f_128_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_128 : LowU true 12297641733920194560 tabT 4 :=
  prove_lowU true true 12297641733920194560 tabT 12297641732509859840 rf_f_128_pts rf_f_128_Z rf_f_128_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, trivial⟩
    (by decide +kernel)
def rf_f_129_pts : List Nat := [20, 21, 26, 27, 28, 29, 52]
def rf_f_129_Z : List Nat := []
def rf_f_129_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_129 : LowU true 4340344141888880640 tabT 4 :=
  prove_lowU true true 4340344141888880640 tabT 4335840541251731456 rf_f_129_pts rf_f_129_Z rf_f_129_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_130_pts : List Nat := [20, 21, 26, 27, 30, 31, 52]
def rf_f_130_Z : List Nat := []
def rf_f_130_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_130 : LowU true 14714104410975436800 tabT 4 :=
  prove_lowU true true 14714104410975436800 tabT 14709600807922368512 rf_f_130_pts rf_f_130_Z rf_f_130_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_131_pts : List Nat := [20, 21, 28, 29, 30, 31, 52]
def rf_f_131_Z : List Nat := [5787125522518507520]
def rf_f_131_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_131 : LowU true 17361376567555522560 tabT 4 :=
  prove_lowU true true 17361376567555522560 tabT 17356872963898474496 rf_f_131_pts rf_f_131_Z rf_f_131_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩
    (by decide +kernel)
def rf_f_132_pts : List Nat := [21, 26, 29, 31]
def rf_f_132_Z : List Nat := []
def rf_f_132_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_132 : LowU true 11935946390194421760 tabT 4 :=
  prove_lowU true true 11935946390194421760 tabT 11935946387440861184 rf_f_132_pts rf_f_132_Z rf_f_132_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_133_pts : List Nat := [21, 26, 28, 30]
def rf_f_133_Z : List Nat := []
def rf_f_133_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_133 : LowU true 6172746240701890560 tabT 4 :=
  prove_lowU true true 6172746240701890560 tabT 6172746239290507264 rf_f_133_pts rf_f_133_Z rf_f_133_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_134_pts : List Nat := [26, 27, 28, 29, 30, 31, 52]
def rf_f_134_Z : List Nat := []
def rf_f_134_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_134 : LowU true 71776123339407360 tabT 4 :=
  prove_lowU true true 71776123339407360 tabT 67272519484178432 rf_f_134_pts rf_f_134_Z rf_f_134_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_135_pts : List Nat := [20, 21, 26, 27, 28, 29, 30, 31, 52]
def rf_f_135_Z : List Nat := [6157828066930655232, 6148820867675914240, 6148820869107548160, 6510516212833320960, 12273716362325852160, 11067877561816645632, 1148417905246863360, 17361376563765903360, 3689292523182489600, 7378585041211097088, 12297641735351828480, 12297641733920194560, 4340344141888880640, 14714104410975436800, 17361376567555522560, 11935946390194421760, 6172746240701890560, 71776123339407360, 1431633920, 5787125522518507520, 2863267840]
def rf_f_135_L : List Nat := [6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3]
def rf_f_135_mpts : List Nat := [1048576, 2097152, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 4503599627370496]
def rf_f_135_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_135 : LowU true 18446462603027742720 tabT 6 :=
  prove_lowU_T true true 18446462603027742720 tabT 18441958999169368064 rf_f_135_pts rf_f_135_mpts rf_f_135_Z rf_f_135_L 5 rf_f_135_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_119⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_120⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_121⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_122⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_123⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_124⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_125⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_126⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_127⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_128⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_129⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_130⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_131⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_132⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_133⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_134⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_136_pts : List Nat := [20, 21, 28, 29, 33, 41, 52]
def rf_f_136_Z : List Nat := []
def rf_f_136_L : List Nat := []
def rf_f_136_mpts : List Nat := [1048576, 2097152, 268435456, 536870912, 8589934592, 2199023255552, 4503599627370496]
def rf_f_136_tr : List Nat := [648678909407545344, 623335167997511972, 2268279605312, 9009398898884640, 9290873791709220, 576608362360356900, 9290941982574694, 10135298721841184, 9009398814998564, 622625191708737569, 9007235770763328, 10135436160794656, 10135573666856992, 576612794154762277, 9009398815006720, 9009811198967842, 576608362360356900, 9291010702051494, 9009398848552992, 10698523016302624, 149568587040804, 9009398815002658, 10135504913834018, 605311974561169446, 594618534009653248, 145136165062756, 576601524159907840, 666702383183562816, 576601490405198245, 576610320253192320, 9439232]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_136 : LowU true 3472278624930890499 tabT 5 :=
  prove_lowU_T true true 3472278624930890499 tabT 3467772816881877763 rf_f_136_pts rf_f_136_mpts rf_f_136_Z rf_f_136_L 4 rf_f_136_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_137_pts : List Nat := [32, 48, 49, 53]
def rf_f_137_Z : List Nat := []
def rf_f_137_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_137 : LowU true 14355442855575552 tabT 3 :=
  prove_lowU true false 14355442855575552 tabT 4503814375735296 rf_f_137_pts rf_f_137_Z rf_f_137_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_138_pts : List Nat := [0, 1, 16, 17, 32, 48, 49, 53]
def rf_f_138_Z : List Nat := [9570295239278626, 14355442855575552]
def rf_f_138_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_138 : LowU true 14355442858917939 tabT 4 :=
  prove_lowU true false 14355442858917939 tabT 4503814378881072 rf_f_138_pts rf_f_138_Z rf_f_138_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_137⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_139_pts : List Nat := [33, 36, 37, 41, 44, 45, 52]
def rf_f_139_Z : List Nat := [14355442855575552]
def rf_f_139_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_139 : LowU true 3689348813882916864 tabT 4 :=
  prove_lowU true true 3689348813882916864 tabT 3684790023925792768 rf_f_139_pts rf_f_139_Z rf_f_139_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_137⟩, trivial⟩
    (by decide +kernel)
def rf_f_140_pts : List Nat := [1, 9, 17, 25, 49, 57, 60]
def rf_f_140_Z : List Nat := []
def rf_f_140_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_140 : LowU true 1302123111085380114 tabT 4 :=
  prove_lowU true false 1302123111085380114 tabT 4523468415569936 rf_f_140_pts rf_f_140_Z rf_f_140_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_141_pts : List Nat := [5, 12, 21, 28, 33, 37, 44]
def rf_f_141_Z : List Nat := [9570295239278626]
def rf_f_141_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_141 : LowU true 1234568085866942754 tabT 4 :=
  prove_lowU true true 1234568085866942754 tabT 1234550347381473538 rf_f_141_pts rf_f_141_Z rf_f_141_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, trivial⟩
    (by decide +kernel)
def rf_f_142_pts : List Nat := [0, 9, 16, 25, 32, 48, 57, 61]
def rf_f_142_Z : List Nat := [2449995581255328256]
def rf_f_142_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_142 : LowU true 2454780728874967569 tabT 4 :=
  prove_lowU true false 2454780728874967569 tabT 4541052280119312 rf_f_142_pts rf_f_142_Z rf_f_142_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_143_pts : List Nat := [1, 9, 16, 24, 48, 56, 60]
def rf_f_143_Z : List Nat := []
def rf_f_143_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_143 : LowU true 1229801702959424034 tabT 4 :=
  prove_lowU true false 1229801702959424034 tabT 4541129321095200 rf_f_143_pts rf_f_143_Z rf_f_143_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_144_pts : List Nat := [8, 9, 24, 25, 40, 53, 56, 57]
def rf_f_144_Z : List Nat := []
def rf_f_144_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_144 : LowU true 229687085742687024 tabT 4 :=
  prove_lowU true false 229687085742687024 tabT 4506004812202032 rf_f_144_pts rf_f_144_Z rf_f_144_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_145_pts : List Nat := [12, 13, 28, 29, 33, 44, 45]
def rf_f_145_Z : List Nat := []
def rf_f_145_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_145 : LowU true 3459661728999223299 tabT 4 :=
  prove_lowU true true 3459661728999223299 tabT 3459608943045836803 rf_f_145_pts rf_f_145_Z rf_f_145_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_146_pts : List Nat := [8, 9, 16, 17, 40, 48, 49, 53]
def rf_f_146_Z : List Nat := []
def rf_f_146_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_146 : LowU true 14411298908615424 tabT 4 :=
  prove_lowU true false 14411298908615424 tabT 4558575211917312 rf_f_146_pts rf_f_146_Z rf_f_146_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_147_pts : List Nat := [4, 5, 28, 29, 33, 36, 37]
def rf_f_147_Z : List Nat := []
def rf_f_147_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_147 : LowU true 3674937515833294899 tabT 4 :=
  prove_lowU true true 3674937515833294899 tabT 3674937300279623683 rf_f_147_pts rf_f_147_Z rf_f_147_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_148_pts : List Nat := [8, 9, 24, 25, 32, 48, 49, 53]
def rf_f_148_Z : List Nat := [14355442855575552]
def rf_f_148_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_148 : LowU true 14355443711226624 tabT 4 :=
  prove_lowU true false 14355443711226624 tabT 4503815181053952 rf_f_148_pts rf_f_148_Z rf_f_148_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_137⟩, trivial⟩
    (by decide +kernel)
def rf_f_149_pts : List Nat := [4, 5, 20, 21, 41, 44, 45]
def rf_f_149_Z : List Nat := []
def rf_f_149_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_149 : LowU true 3674993371030683699 tabT 4 :=
  prove_lowU true true 3674993371030683699 tabT 3674938395446149123 rf_f_149_pts rf_f_149_Z rf_f_149_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_150_pts : List Nat := [4, 5, 12, 13, 20, 21, 28, 29, 33, 36, 37, 41, 44, 45, 52]
def rf_f_150_Z : List Nat := [3472278624930890499, 14355442858917939, 3689348813882916864, 1302123111085380114, 1234568085866942754, 2454780728874967569, 1229801702959424034, 229687085742687024, 3459661728999223299, 3674993371882992384, 14411298908615424, 3674937515833294899, 14355443711226624, 3674993371030683699, 14355442855575552, 2449995581255328256, 9570295239278626]
def rf_f_150_L : List Nat := [5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3]
def rf_f_150_mpts : List Nat := [16, 32, 4096, 8192, 1048576, 2097152, 268435456, 536870912, 8589934592, 68719476736, 137438953472, 2199023255552, 17592186044416, 35184372088832, 4503599627370496]
def rf_f_150_tr : List Nat := [667522309209096195, 65317587812622467, 58562600695511040, 126386732551119504, 38571435118727175, 301318966931382405, 16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_150 : LowU true 3689348814741910323 tabT 6 :=
  prove_lowU_T true true 3689348814741910323 tabT 3684790023976321795 rf_f_150_pts rf_f_150_mpts rf_f_150_Z rf_f_150_L 5 rf_f_150_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_136⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_138⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_139⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_140⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_141⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_142⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_143⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_144⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_145⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_98⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_146⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_147⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_148⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_149⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_137⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_151_pts : List Nat := [22, 23, 46, 47, 53, 54, 55]
def rf_f_151_Z : List Nat := []
def rf_f_151_L : List Nat := []
def rf_f_151_mpts : List Nat := [4194304, 8388608, 70368744177664, 140737488355328, 9007199254740992, 18014398509481984, 36028797018963968]
def rf_f_151_tr : List Nat := [612641316296345856, 622200475218872484, 576621454956824576, 149571775236256, 9009398848552995, 9572623646326820, 622772219159904288, 9572348801845440, 10133099698585632, 639513484119375904, 576621454955776000, 604749022401399072, 9572486274353152, 9009398815002660, 145170506975265, 9009536320929826, 576608156118024224, 9572623109464064, 603484549694881824, 9570183576438784, 10135298755412004, 604753420406095908]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_151 : LowU true 67817877217013760 tabT 5 :=
  prove_lowU_T true false 67817877217013760 tabT 4556376188710912 rf_f_151_pts rf_f_151_mpts rf_f_151_Z rf_f_151_L 4 rf_f_151_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_152_pts : List Nat := [6, 7, 22, 23, 53, 60, 61]
def rf_f_152_Z : List Nat := []
def rf_f_152_L : List Nat := []
def rf_f_152_mpts : List Nat := [64, 128, 4194304, 8388608, 9007199254740992, 1152921504606846976, 2305843009213693952]
def rf_f_152_tr : List Nat := [9007233623541888, 9290873791709221, 9009673692905504, 10135642386333732, 585470151118426148, 9007233623017472, 9290873791709220, 10135298822504480, 10135642386354208, 621498948137390116, 576603723184625920, 604753425783064613, 9009536253822976, 10135642386333728, 586596051025133604, 9007233623017472, 10135298721841186, 10135298788966437, 576625853002547237, 675680720827451680, 9851663922907392, 9854098723700768, 676824213985820704, 9572486207244544, 9572486207393824, 9009467006126368, 10133099765694496, 576603998061461540, 9009467534475264, 585751969759641636, 8800256]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_152 : LowU true 3472328298653073600 tabT 5 :=
  prove_lowU_T true false 3472328298653073600 tabT 4556585565208576 rf_f_152_pts rf_f_152_mpts rf_f_152_Z rf_f_152_L 4 rf_f_152_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_153_pts : List Nat := [6, 22, 38, 46, 53, 54, 61, 62]
def rf_f_153_Z : List Nat := []
def rf_f_153_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_153 : LowU true 6944656592455360608 tabT 4 :=
  prove_lowU true false 6944656592455360608 tabT 35323423776800 rf_f_153_pts rf_f_153_Z rf_f_153_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_154_pts : List Nat := [7, 23, 39, 47, 55, 60, 63]
def rf_f_154_Z : List Nat := []
def rf_f_154_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_154 : LowU true 10416984888683040912 tabT 4 :=
  prove_lowU true false 10416984888683040912 tabT 4521262949896208 rf_f_154_pts rf_f_154_Z rf_f_154_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_155_pts : List Nat := [7, 23, 39, 46, 53, 55, 60, 62]
def rf_f_155_Z : List Nat := []
def rf_f_155_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_155 : LowU true 5809732168785612960 tabT 4 :=
  prove_lowU true false 5809732168785612960 tabT 17730969292832 rf_f_155_pts rf_f_155_Z rf_f_155_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_156_pts : List Nat := [6, 22, 38, 47, 54, 61, 63]
def rf_f_156_Z : List Nat := []
def rf_f_156_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_156 : LowU true 11551909312352788560 tabT 4 :=
  prove_lowU true false 11551909312352788560 tabT 4538855404380176 rf_f_156_pts rf_f_156_Z rf_f_156_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_157_pts : List Nat := [7, 22, 39, 47, 54, 60, 62]
def rf_f_157_Z : List Nat := [5787125522518507520]
def rf_f_157_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_157 : LowU true 5787302131573760160 tabT 4 :=
  prove_lowU true false 5787302131573760160 tabT 4538922781679648 rf_f_157_pts rf_f_157_Z rf_f_157_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩
    (by decide +kernel)
def rf_f_158_pts : List Nat := [6, 23, 38, 46, 53, 55, 61, 63]
def rf_f_158_Z : List Nat := []
def rf_f_158_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_158 : LowU true 11574339349564641360 tabT 4 :=
  prove_lowU true false 11574339349564641360 tabT 17663591993360 rf_f_158_pts rf_f_158_Z rf_f_158_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_159_pts : List Nat := [7, 23, 38, 46, 54, 60, 62]
def rf_f_159_Z : List Nat := []
def rf_f_159_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_159 : LowU true 5787213828393574560 tabT 4 :=
  prove_lowU true false 5787213828393574560 tabT 4521263219384352 rf_f_159_pts rf_f_159_Z rf_f_159_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_160_pts : List Nat := [6, 22, 39, 47, 53, 55, 61, 63]
def rf_f_160_Z : List Nat := []
def rf_f_160_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_160 : LowU true 11574427652744826960 tabT 4 :=
  prove_lowU true false 11574427652744826960 tabT 35323154288656 rf_f_160_pts rf_f_160_Z rf_f_160_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_161_pts : List Nat := [14, 15, 20, 21, 28, 29, 52]
def rf_f_161_Z : List Nat := []
def rf_f_161_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_161 : LowU true 3472487244377407680 tabT 4 :=
  prove_lowU true true 3472487244377407680 tabT 3467983643941535936 rf_f_161_pts rf_f_161_Z rf_f_161_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_162_pts : List Nat := [4, 5, 12, 13, 14, 15, 52]
def rf_f_162_Z : List Nat := []
def rf_f_162_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_162 : LowU true 17361376563513323760 tabT 4 :=
  prove_lowU true true 17361376563513323760 tabT 17356872963885891776 rf_f_162_pts rf_f_162_Z rf_f_162_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_163_pts : List Nat := [6, 7, 22, 23, 38, 39, 46, 47, 53, 54, 55, 60, 61, 62, 63]
def rf_f_163_Z : List Nat := [67817877217013760, 3472328298653073600, 17361376567555522560, 6944656592455360608, 10416984888683040912, 5809732168785612960, 11551909312352788560, 5787302131573760160, 11574339349564641360, 5787213828393574560, 11574427652744826960, 3472487244377407680, 11574427654092267680, 5787213827046133840, 17361376563513323760, 5787125522518507520]
def rf_f_163_L : List Nat := [5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3]
def rf_f_163_mpts : List Nat := [64, 128, 4194304, 8388608, 274877906944, 549755813888, 70368744177664, 140737488355328, 9007199254740992, 18014398509481984, 36028797018963968, 1152921504606846976, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_163_tr : List Nat := [9009673206390787, 201299278189568107, 36603016983616000, 684687915210826253, 91497242130147328, 585470609673171907, 46867783328104488, 18301039428509826, 563190472425665, 288621819338920, 56044725987336224, 144981951201432452, 783767107656483395, 109918211799935360, 5453660615]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_163 : LowU true 17361641481138401520 tabT 6 :=
  prove_lowU_T true false 17361641481138401520 tabT 4556586373673008 rf_f_163_pts rf_f_163_mpts rf_f_163_Z rf_f_163_L 5 rf_f_163_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_151⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_152⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_131⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_153⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_154⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_155⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_156⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_157⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_158⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_159⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_160⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_161⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_162⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def root_f_pts : List Nat := [4, 5, 10, 11, 12, 13, 14, 15, 20, 21, 26, 27, 28, 29, 30, 31, 33, 36, 37, 41, 44, 45, 52]
def root_f_Z : List Nat := [12297829386768001706, 12297830481984662186, 12302332982100404906, 12297829382473034410, 6148914691236517205, 1085102592571150095, 18374966859414961920, 281470681808895, 18446462603027742720, 3689348814741910323, 17361641481138401520]
def root_f_L : List Nat := [8, 8, 8, 7, 6, 6, 6, 6, 6, 6, 6]
def root_f_mpts : List Nat := [16, 32, 1024, 2048, 4096, 8192, 16384, 32768, 1048576, 2097152, 67108864, 134217728, 268435456, 536870912, 1073741824, 2147483648, 8589934592, 68719476736, 137438953472, 2199023255552, 17592186044416, 35184372088832, 4503599627370496]
def root_f_tr : List Nat := [2535611406158400, 213479203831202, 13512998442267120, 27023797324546080, 164131230325960704, 159315438115880967, 141300512414009344, 2111070378424320, 576619133518746080, 648659120345319552, 576601490949675008, 864713520276047872, 146090014039890944, 157907952753998848, 20477314051640320, 2111070747496641, 36316869191270880, 9010773204615169, 36316869921210419, 27586747277901825, 864697725541945537, 128106779813612598, 9009398397673479, 9009398848552994, 128669730864627808, 612630325473839360, 18863324574255104, 135108504219156487, 576601490899343360, 18300478790567936, 10135298755270656, 9009536253968416, 127376230721781858, 612630323326355456, 73482870353561600, 864729680211608071, 90358466868371464, 576493737778086337, 9007338925719559, 1431564709920800, 126388861698183201, 864831917491488768, 103087605760, 2392545355137506, 18333257029911088, 2111070378422341, 576465499441856992, 91716898458175488, 18436616439729152, 864729680211608071, 54329669849407496, 576493737778086337, 9007270138871815, 18309137989500960, 2003484132376577, 1717471525256288, 3146836640033890, 146410968522566690, 9009398831783944, 182996118827827232, 14355294175893504, 13512998475989026, 54329627034189856, 9009536253952001, 290341433418402, 18309138224292529, 182677296392900609, 9572348768318090, 612496146562687008, 882739611972665409, 20310786528444424, 9572348801847489, 36316869185642528, 54332367257075713, 149535191994433, 576601497484657097, 576505456478914688, 139612145737670657, 182633288815381568, 2119865952112712, 18581851737989606, 18863326715489344, 9010566534791233, 2533276401139761, 9009536623058978, 576505424795279392, 157626591475683588, 182633288815381568, 9009398296088648, 9007897757483042, 2860929842696546, 90361164190933026, 612496284001505345, 882744010019176513, 20310786528444424, 9572348768293057, 36317006674927648, 54332367257145345, 189291923733745729, 621637496983388170, 158470482251747968, 164592502043610112, 2296478211015304, 9009536253952034, 20310737671036960, 9572348768293057, 27588259475496992, 13795641650057345, 33214117062643808, 9007271212515976, 15201985741594656, 27022296266973238, 13795641650057345, 54331405184401440, 103582791446757377, 103586090049798152, 18506985993601029, 1128236386222081, 2463507343766067, 2278789390316081, 9570778591265334, 9010567314546736, 864713513826910256, 612630323326355456, 864713513833595530, 9007611574267264, 9007618200723872, 105275352226750880, 19184558054506501, 14358522917556545, 103584990989869090, 18331754448323205, 117234339736977477, 612540161218607232, 182263854795851911, 91501890248509440, 3097015019310080, 200621298428088352, 1430127666792448, 181973583266258992, 1689298687014912, 109990753888501792, 1429789353183232, 93405722625638454, 72268705752416581, 612497314640315012, 576698283335617536, 864713467750254592, 128576890843709770, 882741312778928647, 145831027512738504, 612529829840981376, 612534227732267490, 153125686402551815, 612630323318239297, 612494024797882368, 576487140753104897, 2278612356589568, 18863291296911798, 874410862815215681, 864722638484540416, 20406987359521856, 136797356226777281, 195343703681040842, 109916012766822410, 54351597804217032, 972781987402354753, 117234340529963457, 20316810219580416, 585468715525476545, 3239161358065670, 21068979420832226, 2859430144118913, 122019409391780224, 117234334346019206, 108372471414552576, 195343703647981642, 146411569652203588, 2019218744946753, 1715755684489248, 2120375964842016, 2014822848309280, 918958660863010848, 20867837488793728, 10135573599621249, 54332367257075744, 576465220160459201, 198208961156485185, 201306405656725504, 585468716249186312, 54329492866220043, 3100908942528577, 2859520507814304, 576489373967057314, 109813792679420337, 109808226375172102, 189714204113252427, 285944980987972, 85568737322749984, 2462915491921930, 1447306415047217, 612630321172619830, 864840698557106176, 576676290944870528, 612534251354589184, 91693772283355396, 864713467800584709, 594497490141577584, 73201435289846086, 594510937034097153, 621778713021252096, 576601497434062881, 576601541339778112, 128845178105501696, 576503633409765895, 54909868391661577, 2111070378424320, 9007544051696096, 9572348801974308, 303535539503136, 99081528801361952, 27021947535818757, 128106787491545537, 175641055484903433, 2207820472916992, 576493737778086368, 936889515816263745, 576685087048599552, 576601524151787585, 576465220193753216, 126101271170646017, 576492192539644359, 576610320253454336, 126388999076972544, 9009673692803656, 27586747311456292, 135108504219029697, 290341399853056, 54331405550878752, 576610287495417921, 612630325473839360, 2005509234755584, 9572348768317729, 81066992852934688, 2564731132723524, 864734009572196976, 576493737770496323, 36613909005598727, 576610320252930048, 576483121575493957, 13794473418977345, 27023797324546080, 164142792502149120, 2674022479338496, 2111069892661488, 91512352905626080, 9572348768419841, 1432664456319328, 2564731132711008, 864734009572196976, 576493737769971777, 18581849590595591, 18445441435699200, 621496851656609859, 585468720114041287, 585468371148472710, 44017786553035, 864840698546135561, 576610320252930176, 18445408678224521, 882916669716957312, 146688698132465664, 612630321170755649, 18445417981675520, 18506990636761154, 9570270541254723, 576601497478406656, 576505456478914688, 2744388556300289, 164987217469506160, 576610287009143808, 576492262339381376, 864735830475022401, 422213555859521, 2016573164355618, 189716333896794144, 1974825963094026, 175641055484736112, 1974930145018442, 27585039618802146, 27585246471917697, 882712261490380993, 422246837651456, 576601526307914240, 181410659005630464, 864730991188639754, 175641055484903433, 576474158033011274, 183108302811957248, 576614689392822272, 864713520276046474, 612534218073067585, 2744390703783937, 164987217469506160, 576601490916121600, 612534253497878656, 864735848728633409, 496980346548289, 2862063129503776, 18445408309225504, 175641055484903433, 2577882474388480, 9009398414877312, 9572348801974306, 27587847057973280, 9009398814871681, 27024897104543778, 18863850851930305, 18863292101431361, 612630323326355456, 183108304964685184, 882846265560537088, 612534251350395968, 4518305869889, 864713472754079744, 1644920936094720, 612494050448380016, 864734019877638400, 864731133659615689, 864731408537522889, 576601498552147977, 918945466731726976, 864840672950618240, 576601541343969605, 972988636662598656, 1432663814570309, 18881030653411376, 612518170987362304, 614609420097159559, 576505250314848256, 864713467783809184, 9007955361923440, 576509897198310129, 13511148034373888, 576505179447775602, 9007611681178251, 576487563368358304, 15199997812041728, 91502171562463600, 181287528728652800, 864840665320652996, 576601547782753472, 93097854000978944, 175683266572194052, 175641011578929161, 2573623592259974, 180186866201698928, 585468715525505674, 3239161358065670, 140459776575414754, 182991858232860726, 290341043445770, 207167788861821680, 183010481451761696, 162424325664342026, 75087849174864065, 200269447053972033, 110206256026877959, 614609419744968710, 182263854426882055, 648663482455162887, 864734215726696704, 10135298202144842, 31525895860781092, 18300342418280641, 207165653743048704, 212166174098588352, 3145233705468491, 19752390915831840, 19186477921734849, 183380953938919435, 117234334244151306, 110830778624710656, 135108436034609545, 285942867079558, 18309137519887010, 1409573990825985, 2744391223517474, 92349081292112496, 576601542407529029, 612639137672988800, 882846275367078912, 183099523898279936, 873980150747777152, 91519303915950405, 91501890240973824, 73487749429356608, 128310945530515716, 1973142346410112, 576493875661774890, 612630321178871936, 126388999077496832, 864831917491488768, 103087605760, 9009399083466786, 9572348902637600, 1432114432180256, 9010773204533280, 90360065130889267, 9572348768419841, 1432664456319336, 13514098272637024, 9009948570812464, 54331268111925282, 9010773204602881, 36316869870878771, 27586747277901825, 128077711490158785, 1831786569400327, 878202718148127856, 135391732346032128, 576601537038393354, 126100892653980672, 9573035554637952, 11261198628692002, 101333190809624608, 2111070512742405, 1429880514060768, 9009536253968419, 303535539397282, 1432114465645216, 612520405459275888, 9572486375045760, 9009948570812450, 294739714810550, 128948524808143350, 576627879178410112, 27585245775661184, 31525896145866881, 576468517621338305, 9147948294210208, 612674275496828935, 720716712236288128, 864871483804223488, 18863324568004736, 2111070378425728, 18436618660389353, 576610320254500930, 20029427515421319, 9010498326499457, 54331405184401440, 576482742553214977, 1429889103452672, 1583348284936680, 4501125992560, 128113583159648263, 612701241831365248, 200832450787019785, 576487802009061376, 175640866663695048, 576502808786764359, 9007548374056969, 128948524808143336, 10135848024832128, 2861067231436832, 2861479029379170, 90075291167653922, 27585071705522501, 576601532741894145, 2852133331556480, 137359797761647200, 146296627198457856, 720598007384404615, 2392573817653504, 576505456472801316, 153125136244166721, 91655325801293824, 864867055770311680, 1429719048298821, 11821957209149984, 612630294897500194, 576610320252930048, 936889494350071936, 576601524164888576, 576601524151799873, 864902240150751360, 127822624901300549, 128948524802668544, 137360133432309760, 1831786570203141, 928305264002624802, 3041524216627234, 207165656964409376, 576492337501307584, 199899185925894855, 2837137296720197, 117657239807893920, 576487587267477888, 111211478517834119, 2837135147139397, 1437061782721256, 576601541341872176, 792638037692416007, 103584990989811713, 127227044344910149, 13514303703877760, 11261198628761648, 9009398815006752, 576495250286072176, 135108504219156487, 936889515828576577, 576685087048599552, 576601524151799873, 864902240154421376, 612520405520875845, 176485299112116680, 13553680643194931, 153123153445597747, 3133608242348038, 128779251433603682, 918777205089934336, 54329652669710345, 135108504219246593, 936753259077960138, 128071148776720384, 2846096317518282, 576610320255025634, 182963340157657153, 183134657829935232, 612494017212717184, 2856531378962433, 2432155156218400, 864724113929798134, 36316869185532423, 153125961280471041, 2862235073121280, 576636682771107936, 54331405184401416, 576465220160721473, 126135286761263169, 2119894934489728, 9009398815006752, 18445408711868450, 918875117314903104, 18581849601214464, 18445441435699200, 576491641708482627, 576492302596338055, 36317014557487751, 1831786570268673, 933090338606705972, 13514303695516096, 936781845450666032, 18436645347919872, 18520184777080898, 585468076112482371, 142936692961290, 13514304431259692, 9010773540077622, 294739479929504, 27021667574489203, 3097015018070081, 209419581883613216, 936889471979094023, 576465220193751435, 2865327471460353, 109916012766822818, 110197459933726720, 18863984715366406, 18863291849773121, 738766266126303297, 864713513837265221, 1432870614749511, 984036591663448097, 126101460386607145, 720609099676160455, 585468760622658038, 3239161369075718, 873699049801395234, 72207129271992330, 720613323904647687, 103583375547334664, 2111070378422789, 13511147974033888, 105273978288996384, 85568742691635205, 2001712460099649, 2278780800381472, 171421559922098728, 576601497878593543, 126395528618445312, 612521030895826944, 44710609821761, 111218219469111302, 18300478867505158, 2258946656309441, 1974930134573600, 2019218746532320, 18445922465522144, 9007955361923138, 576492131336631024, 285944980988615, 183380958173462624, 117095789435578496, 110197459933725190, 27584617527914571, 90212731126558785, 103583346648680960, 576605893292916741, 576610295548756229, 612630325473839360, 128101900754618368, 576601497383993801, 576601526307391616, 864726798243481600, 155374779851997191, 576491612734261248, 45036511671746567, 9009398814875781, 99362934606921762, 128665339252047877, 13512998442269248, 27023797324546080, 2111071041617920, 576498685599285792, 135108478532747272, 92183062925834240, 612630321178869829, 91690525204437504, 2181439777150976, 576498685599285792, 2111069859090504, 36316869191270880, 27586747277901825, 2258396900495553, 128102458000968752, 2004864965945472, 892276123386297440, 9783592095973382, 585468690829453344, 175640870807666786, 576502533904663111, 2181436524593161, 576493737778086368, 9009399083323719, 13511148754313248, 1974796703256944, 110760413119148656, 182818007224287241, 9290941976674313, 2111070378422820, 27022089664332272, 9009673692778625, 54332367257075744, 576465220160721473, 110197460915982401, 182255055122857991, 290341435342855, 165436951924310752, 111215601269905408, 422213555859521, 117657239807893920, 576487587267477888, 54373469386727817, 54329173778632769, 10133443295842369, 864713472754078053, 73207683754250567, 10135298755297281, 9009536253968416, 2001600906264674, 9572348768317730, 81066992852934688, 2564731132723524, 576502533904663136, 576493737770496323, 36613909005598727, 576610320252930048, 576483121575493957, 137641752283607105, 864831917491488768, 103087605760, 171137411995140578, 92746015026747392, 135108504219156485, 303816859744256, 101333328615047200, 27021947535818757, 171137411995140545, 18436621175134208, 2111070378422339, 576465288887796192, 18863326721214464, 126250332836593729, 576601524160432128, 27584652952733824, 135391732346032129, 864831917491488768, 103087605760, 9009399083466786, 9572348902637600, 1432114432180256, 9010773204533280, 90360065130889267, 9572348768419841, 1432664456319336, 13514098272637024, 9009948570812464, 54331268111925282, 9010773204602881, 36316869870878771, 27586747277901825, 1976921923784897, 585468403133757472, 142936705744902, 164419388269854764, 576601497979199495, 576505456478914688, 137923295877406721, 164557317520525312, 2111069859090504, 18581849590505952, 18863326715488256, 162132885145387073, 137362125216944136, 612630323326355456, 126388999076971146, 576502533898147968, 126395529012744713, 576492233876862976, 756649439418130497, 422213555859521, 135391732111151104, 9572348768318087, 27584650799522272, 9573035996749825, 191405183857721376, 9570221166034954, 576492027718541344, 864735830475022401, 422213555859521, 27587022155825184, 594620322865741824, 576601497979199495, 576505456478914688, 137925075168940292, 612630329768806400, 864713513833071242, 2014820700127239, 2860929289572512, 90360133398691874, 9291011381530689, 576601497484657121, 27022295822239872, 137925075168139392, 720716720825698304, 1974930140824202, 27022089663807968, 31525895860654209, 612496146409197761, 9719694072218274, 2115495814236736, 9572348768318114, 128961856380117472, 756754278512992257, 9009948570812423, 175640874150003136, 27023796946862663, 135108504219029697, 720580476964176330, 18300478790566538, 126104088906569856, 576493737771563072, 576492233476210695, 153125136244154433, 18863326715488256, 576465220160723456, 54331405184409601, 128948524808143297, 36317006624487552, 10135298721857537, 576509938277286592, 3145118653397504, 285944980988640, 18863326715486304, 137360132232452096, 864713513837265221, 594499340622385479, 70363648065, 612520954693721129, 576610320252928452, 73324265801255040, 157907994512748805, 20477314051640320, 135108504219029825, 572092328212480, 99081528801361952, 153122736850472965, 2005544644839488, 9572348768317729, 81066992852934688, 2564731132723524, 864734009572196976, 576493737770496323, 36613909005598727, 576610320252930048, 576483121575493957, 576491821602439625, 122028205484802801, 576613620929923072, 621637497616597664, 2007845789782276, 576509783651938922, 200550927510274440, 171421559502706816, 2674022062424071, 576494837249118752, 90784483768139783, 576610296800477314, 2837127629111621, 153123084725953056, 576492132416881152, 182150026881794055, 720611264422346759, 9570847677253632, 1429925089268064, 92816384393089072, 135108475372962117, 135108481794441670, 36613911276945866, 211671381694265344, 135108482339831819, 99362934606836107, 183380958173463173, 117095789435578496, 135108408117428230, 103584990537999046, 594497490204492421, 83316872287879494, 774108811889664, 9009398814875824, 1453554457137505, 135391732346032132, 13512998442269248, 27023797324546080, 2181482610966852, 9572348902637600, 1432664187994144, 576493737778086384, 9007270206242823, 1431564709920800, 18315664780824609, 1831786569400327, 878202718148127856, 13513616550293952, 576492269849153569, 422246837389312, 9572486240968704, 9572348801974306, 612511894460211872, 576601497845039111, 576505456478915072, 135108504218524160, 91512352899889152, 720725484874238464, 18300616233189701, 576601498113474567, 864735854105463296, 576493737769971777, 290341668287111, 18309138224292529, 576506966151991297, 2163839428723376, 720716712229404720, 864871483804223488, 18863324568004736, 2014820700127239, 18581849590505961, 576601524164102144, 864695733759509130, 9007590096764993, 864713470472376680, 576465220948482560, 1992351576752193, 720716712229339184, 576601524160432128, 2111096697653760, 576493737778086368, 576601524151799873, 648659118198884480, 127648936306411648, 2001763999452160, 173389007097475680, 162171505652924422, 9007690525208576, 146976255307292704, 2111070378414409, 1429882661544416, 101333328248602664, 9572485670567941, 720725482147967520, 2837120112658432, 576500826227372644, 135108337940430857, 720607421952718848, 612534259932221767, 182958786402867712, 720607281914716170, 9009398949249031, 576505316886729058, 10133649060004489, 2111070378422828, 92183062558573024, 576498136369889349, 864713505243660938, 91690516614500873, 153122736383098890, 135108476425732549, 135108480720699851, 576601526301663872, 576619116350147072, 720787057525393408, 1432114025201989, 19444255484739632, 207168056944801792, 135108482339831819, 104149040003068299, 183380958173463173, 117096064313485440, 135108408117428230, 103585540293812934, 864713467848819333, 612534227732267334, 2111096697653760, 576601532751938024, 93027485256801280, 9572486375014400, 576601497400770850, 576601526307391616, 13511284298369024, 576636708531995120, 864831900311619712, 135108521409907712, 18436619027642368, 612630321178869829, 612647913364916480, 864722226174232576, 11261198628584448, 9009398815006752, 2111070646849904, 91512352905626080, 9572348768419841, 1432664456319350, 2008807861653808, 576509783651938928, 200550927510274440, 128101900879960192, 576601497469714889, 612534253497879552, 576492193613348865, 183108302811957248, 135108504218522184, 91512490338842624, 720725484876335616, 612639082916348229, 9570673196042240, 181575687210139688, 9007690525208641, 146976667624177696, 576493737769971777, 290341433406087, 18309137989411496, 864731380889034753, 2564731132745792, 126395528618443360, 720607421952718848, 612534259932209217, 431009648881729, 153123084725953056, 2008051947143680, 128104100557619232, 648524943581650952, 2111070378422337, 18436618660381154, 576601528454873154, 18863326715488256, 18300478918535168, 594510936480808961, 135108504219060800, 27022089657547776, 2392580253814913, 162424326065267360, 18436612065333441, 1997228513956033, 2014820700041696, 2964294256296416, 13514098105081896, 10135573599813683, 54332367257075744, 576465220160459201, 198208961156485185, 864831877947590912, 576492337501307595, 285944980988615, 183380958173462624, 117096064313485440, 9007618551054342, 54373469386727840, 54329173778632769, 344134258753, 738623393510916137, 576671892904083909, 576505465061798213, 576601498113474567, 864902287309408768, 2111073239436288, 127532491236966880, 576605922206417354, 73333038439729152, 738766266214383882, 864713513837265221, 73207683754250567, 212091402594164737, 122028205048725515, 626149893790105606, 146929948324528768, 874410819675750984, 576493911611239424, 122028205484802801, 183006050372159488, 1128236388583424, 864729680226812450, 91690482406744072, 9009536253952008, 1432664187904674, 105273977922519088, 19184628653031429, 867127654931898369, 110549305879891976, 18331685093597192, 117234339736977475, 612540161218607232, 18342087336960647, 612534227912622146, 576465220193751686, 180146321708028170, 9007691198927368, 2861067231436832, 164530921079832672, 159315438115950599, 576610287009141257, 576492262339381376, 864735830475022401, 422213555859521, 612520962850029602, 576610320252928458, 27584650799523968, 2467312313598401, 54329628119532080, 128948937125528001, 183174240248535168, 612494017212717184, 9010567046172673, 612529690254508128, 576601526313158784, 81065491300354176, 2436526927528260, 146687358236885553, 612630321170763841, 612630297724848128, 612534251351179589, 19426291699965312, 612639092703797313, 612630327621848448, 27584652947007488, 157908056789884929, 18331685829512192, 576610320252928067, 18581851738777728, 18863341747874880, 157837101810057281, 141449981723709440, 576609633058564160, 117234340441620962, 612540161218779264, 327688827478704, 171700390778388514, 864731271098571776, 9009399083323721, 9007897757483042, 2860930060800368, 103586090049822762, 867373946507641477, 110830781863436297, 864731270480330761, 200269447053972105, 576487658127755264, 576505430827074272, 183380948434555552, 18863301054694026, 2251873004290113, 183003344676323362, 9009536253952007, 18445408678224546, 2744391257068039, 18863341747602032, 612630323326355584, 576465288887796170, 18300478794236554, 182435367897536512, 576601497484394953, 576505456478914688, 128783605471510529, 2569129179938825, 2119865952112752, 18581851737989606, 18863335305423936, 9010566536888385, 146648464476995633, 576601526307914314, 181410659005630464, 612529412055891978, 175641055484846089, 576474158033011272, 183108302811957248, 576614689392822272, 864713520278143626, 164980140290625601, 684696734932666496, 612534251350919168, 2682818052628481, 164424267516084834, 576601490916121600, 612534253497878656, 864735848728633409, 162626566931886145, 175820705376381056, 576492236731320448, 183108302811957248, 158470482251749376, 2462915458268160, 612494154619986486, 129065107283511296, 183099473457846272, 576465220193754112, 144260333014614529, 612630321172357770, 422223379171328, 175641055484186722, 864731408537525248, 612630323318239297, 18436618667427840, 18506990632304706, 182998420360007747, 117234340441620938, 612540161218779264, 327688827478704, 11824286054498338, 9009948570812450, 1432664187904680, 9009536253960240, 1432664187892386, 105274939995193392, 19184628653031429, 13548320574545921, 171140299693949546, 1731181160824843, 2859427761795616, 946318943659008544, 1919884850233355, 2015047828158496, 207165653743085600, 54329762994233994, 126105473765085249, 576601542413519936, 9572486375014401, 9009398398100130, 73324242339495970, 612674303791988997, 720716720825698304, 864713513833071242, 612630323326355584, 576465495046226378, 864713520279716490, 612674268366655553, 684578627794765952, 612534251350919168, 9572485687549953, 11261198628692010, 54332367257165856, 9009536253960193, 290341433406114, 18309138224292529, 9572966707171329, 128104718397214753, 576610320252928458, 18445408678224519, 864915437148897287, 720716712240745472, 18436621890226176, 576493737778610243, 290341399851655, 128104100624728116, 183099473457846272, 576465220193754112, 13513822548140033, 9570640044658688, 576610320252928488, 27584650799523968, 2392545522909633, 54329628115862056, 128948524808143297, 183099473457846272, 576465220193753216, 171418820236476417, 576601497979199495, 576505456478914688, 128783605471518721, 2569112000004105, 2111069859090528, 18581849590505952, 18863335305422848, 11540474070302785, 2014794408398882, 182991720781316128, 9570219571812352, 9009398848593954, 27022296367628328, 9572348801847489, 18581849590493664, 18863341747873792, 10135298210005057, 738590340533076000, 9570665686632576, 576610320252928488, 73482870347835520, 576601498012753927, 576505456478915072, 135108521398393856, 37447167138887680, 99081528434884610, 285947128582149, 612522603944484905, 576610320252928458, 18445408678224519, 576601498012753927, 576505462921366016, 576493737769971777, 290341399851655, 18309138224292512, 175816307328286721, 2016641884096640, 189716333896794144, 146090016186433546, 2462915458268160, 1974930134573622, 27585039618802146, 27585246471917697, 2258534339449025, 594506487431203872, 576610320252928458, 27021700846102656, 175641011622511041, 54332367240207360, 128948937125528001, 183174240248535168, 612494017212717184, 2014823416099393, 892276123386297440, 183172177749737478, 72207128869863434, 576601498012753927, 612534253497879040, 135671471351815168, 91512490338843008, 972927064011443200, 74894729187164485, 173952025803911233, 110478940329476551, 612538511951174144, 18340440217002633, 684578350089400387, 20862271184466631, 2859430060232833, 285944981004706, 11540474045416098, 2014794408398882, 182991720781316128, 9570219571812352, 9009398848593954, 27022296367628328, 9572348801847489, 18581849590493664, 18863341747873792, 9010566534266945, 720575942023577649, 189714649707448448, 81067130291879943, 1988264990868106, 720716712229380130, 864840672950618112, 684580266278125893, 572092361765511, 1433076538319537, 11822018833158256, 129065081001615394, 183099508865894784, 612520406011615360, 11261198628584064, 54332367257165856, 128948937125528001, 183174240248535168, 882709994854947840, 117234340446077377, 576511364199816256, 11822019351941760, 9572486240935970, 9572348869091382, 9570219571810976, 9009398848593954, 13514098323095592, 9009398295564400, 13514097987551266, 13512997922672738, 285944981094448, 175825103421218929, 972927089602988160, 576610320252930176, 1148169849184900, 864729680228385331, 19426248919048200, 612630323326355456, 630526318177419914, 91716898452449280, 874261828577008640, 9572485804728328, 9572348768419872, 73482870347833632, 175641055484903433, 55467063240072192, 9009536253952003, 1431702115230370, 105273977922519075, 612529205846409221, 9570630823838198, 612639119421997546, 612630329768806400, 576483129091424906, 182255055473244672, 648672283423801351, 183108302811957248, 183099473508177920, 18506985181808768, 612674268192309317, 612630323326879872, 612534251350919168, 576671866622595402, 9009948570812423, 1432114432090786, 128948524808143328, 189153933213857792, 31525547028914186, 891713244333347137, 1906690710700043, 189291932744202272, 612520990631547140, 128502174663052296, 720602912776820736, 182826805420360073, 92816384450364042, 200269451445141829, 576487658127755264, 576505430827074272, 630526287156871840, 612534227912622448, 864713467852489350, 756622330742182214, 612639119419902080, 612630327621848448, 73482666336888832, 576610330990872704, 183196263743752192, 576671864001137664, 183108302811957248, 882859464054016128, 864713520279716490, 2858800092827713, 288209504870434, 9009536421732386, 13514510270890016, 9007271212679216, 13513135881330720, 9007270138880048, 18309137956012080, 149534823354369, 9009398848585728, 10698386248441890, 576479037589954592, 756754307487912196, 576636708531996800, 864902286229941632, 612630321183067200, 864840672950618112, 183174290689493120, 576676308130466816, 9572485738545476, 11261198628692010, 103586090135019552, 9572348768485381, 103585128062263328, 13511497636577285, 74894682735268214, 867092469526298689, 576492124904659584, 110795594292789961, 183003391787304960, 576465357601541120, 110206256462955207, 183003232873613312, 882710063543421056, 18340317810434699, 299806971138115, 2862063129503776, 72207128860960800, 576610330990872704, 34370226176, 576601524160432256, 183108302811957248, 9009398296088648, 9007897757483042, 2860930060800368, 103586090049822754, 2744391491949189, 18881071382790768, 612630323326355456, 864713513833071242, 91716898452449280, 90934701220432896, 576610320253452483, 91628935380469760, 10133099967086602, 864728512421036064, 9007897757387968, 882916642592412016, 105273977922519048, 286218600513541, 576505456473166192, 576601541332720640, 973015050539239552, 864831876857596032, 882921065615982917, 972927064006985728, 19162615078977861, 576610290348605440, 612630323326355456, 612630321178871808, 18314157246923076, 756816429895686272, 200832403542379529, 576487802009061376, 864730762413343432, 576601526311585920, 576505456478915584, 9009536287375361, 9009536253952032, 576465495039976098, 183108302811957248, 576671864001136640, 864713520276046474, 14355293774568448, 9010567079723042, 18331756696567856, 576610320252928067, 18581849591294080, 18863326715488256, 175641013631582273, 175641011622511216, 182888378092487238, 576509646211395649, 207306326916202912, 189291932745758848, 183003505601290305, 18300478784301184, 9681545216, 10698386382659618, 2292079627739168, 576465357601022626, 864840696405166080, 576505456479439872, 576671892895965249, 18445417981151232, 1407375982985283, 91690525204435552, 18303570165632000, 175641055484712960, 182958744257207296, 576610320252928522, 612630323326355584, 18581851748699136, 576610320252930048, 18863324577926144, 18300343492584008, 9007271212489792, 15201985741594656, 27022296266973238, 13795641650057345, 54331405184401440, 63050394800447489, 91690525204435139, 181287477285751808, 9009535768088772, 9009398814998562, 157626090037448802, 9288675039313968, 648524943581650952, 576610320252928065, 612700692071058432, 864695665039508106, 183099523898279936, 183169842218801280, 27021667574493257, 1831786558390280, 864727103638102498, 135671497251095088, 36315392133603978, 147426925801898497, 117657238368026632, 20868043517988938, 19186477921734723, 612630321170481160, 864840698552649728, 612634723520350208, 684551679944688266, 882846300968585216, 612534251350394880, 612525294322200641, 27584617561490058, 422213555994625, 864728512421036064, 15203360164580544, 36316869235974178, 9007801636487681, 2860929792544817, 182958744543170658, 612630321179394570, 146507761893509120, 972781987402355210, 289171575156801, 91690525204611072, 303535100529664, 171699838872981616, 54329764873282186, 1831786558390273, 135671729585414626, 31278216994850, 128845178224967687, 2001626561118217, 2111069859090528, 18581849590505952, 18863326715488256, 13514097442160705, 135108477499736512, 864724113924061184, 183099473457844743, 18333257552660608, 286397011095619, 2014787429732448, 189151255233699872, 9009398882115594, 135108477391212644, 90072062365794369, 103586090049632768, 99081459630088322, 141304150787903941, 918945477460893750, 2014844333067456, 14638897829515360, 27585246186831924, 18300410901041345, 182991858220531713, 290341039243274, 211954031982150368, 183009312935378993, 294739078946826, 9009398848462896, 9572348768428064, 327655035633696, 20836913594503264, 83879887328247809, 11824286054613002, 9009948570812450, 189717433643368497, 9572348768419850, 13513135914954784, 9010567046013602, 81628441715343392, 1445857875739268, 1621779736187504, 1437061782721008, 44375603434230, 9573035996749824, 11824148716322848, 9009398848561186, 9007897757548584, 9572348801974304, 11261336336080930, 9007897757491244, 9009536253952038, 2860929792507952, 1170159613264162, 864713513837265258, 73702514974022656, 576610290348605440, 612630323326355456, 612630321178871808, 576465220211327300, 612507178015920394, 756643229465604553, 576492028825738249, 720602750102049481, 612525498735550857, 2210155810820105, 621500105631140002, 1831786570711047, 982348459531070882, 576465495039976074, 110206256462955207, 183003232873613312, 91501890242217984, 183003505602530304, 91502171562469504, 91502096399232000, 15201986110590986, 9010567046103074, 612713854526333602, 864831918565755904, 90358426245793792, 9009536253952001, 1432664187904674, 105273977922519088, 19184558054506501, 612630323318427649, 612630321178871808, 164705780986323269, 164142792539413504, 147253194414135296, 135108342887502153, 1721972757233675, 2859425513650208, 1429717035035170, 2859429909257264, 1429721430663586, 91242152092258736, 731837283996565829, 9748408438759478, 2549836235408104, 111340979837764192, 612631077093140480, 576487243661971462, 183268797677855113, 146967321391944005, 144152571624855552, 576505456472623360, 9009536253952004, 189717433408430128, 13511148653641738, 189154483421446192, 13511148754313226, 864704669432455856, 2290329967436101, 135671385988051424, 157837101973504006, 182991857786059968, 91513452467716106, 145979968483164165, 183009312533166080, 91531456963813386, 1429924621254661, 181573705351057968, 864713467740225544, 576492302596329800, 576487560985993632, 576493883177874144, 576492233910428320, 12387923202672800, 193658289526079522, 10135298990166343, 13511497351299108, 91690481985016182, 139612281108434112, 1432715191931205, 882756138862117600, 720624903009383153, 648568958238896841, 211669531638674119, 3140554261733381, 2859520507814304, 576489373967057314, 576487724699640241, 576489373967081865, 123286388868931975, 1733179378171909, 91971954094134006, 864709412198219781, 939497557543881737, 864841179592690688, 626149939898748336, 199218316085083520, 648659095835904000, 9009398378660235, 9009398815031328, 181575549771186210, 579697749004386629, 108508604612504576, 576601496343283712, 13512998089917126, 9009948570812448, 109517955800367136, 193655133028241733, 128783599029731653, 867409130596474887, 200832403518922761, 110795594253074441, 2682817148485638, 2211118034649097, 622063055852996770, 1831786569400327, 982348459531070576, 5120137929354, 576674231507445888, 213498777930042422, 576490887943161856, 20310877635347168, 585468715525476673, 3239161358065670, 2957686449152482, 1621779736187376, 2843474678817504, 1437061782721270, 918751926992261808, 576676293102274688, 20310923973495808, 9572348768293185, 103584990623309856, 9570847677415429, 181287477993034102, 576610287780630596, 576601524159907968, 918738795213641856, 880101935548989942, 576512894282115200, 207306327708402080, 54329629215518080, 1831786558390273, 135671729585414626, 36315392133603978, 117657238368026625, 189151254160347210, 164705777765093444, 175641014414278665, 2560085586907591, 294739046085216, 1717471524205024, 3146836640031202, 191552528651690466, 183009862169923658, 54329491715523210, 162428939933847617, 164986117931173888, 2254067690670080, 20972084958637090, 612630321171532032, 864840698556319744, 91690508025899136, 864831900315814912, 91716898452449280, 90921444917120000, 286158723940355, 135671385988051424, 126134874619904006, 576493737771663368, 18865420629474304, 13512998442434561, 294739479929504, 18300343492584112, 135673327346784256, 2283144497791010, 13512998442377248, 2860930060910624, 183099479884042338, 193654854340581504, 576465220160721482, 585468649660096513, 13843950922633290, 121599401310421408, 117657238368026673, 183173139646910538, 576465220160721482, 146580911756939530, 117234335502696456, 207306326892486662, 140456572542255627, 182990216468922824, 144405529109334016, 146417565527206400, 612534227890470920, 54364324881523334, 19158612157141057, 129229999676592200, 109808363807311872, 135704061749889024, 128948662291793920, 792635870888462336, 128669842508090368, 9009398405924992, 27022296266965026, 2155051498084480, 146686396162114080, 576493737769971777, 290341399851655, 18309137989411488, 146648514406252545, 2146283206514752, 189716333896794144, 1974828110577674, 171137438677496418, 1974930140824136, 27022089663807968, 29837046000390273, 6597086810305, 128216285380610624, 576610320252928458, 18445408678224519, 576610330990872704, 183134691092596736, 576610287009142784, 27022086442584192, 31525895860654209, 576467349390233793, 431047221184768, 135391732111151104, 9009398405924992, 81065491795410978, 2155079299514692, 189716333997457440, 139611938220015626, 576492233876862976, 612534251342537026, 19426275593836544, 612496146562576449, 576494425417478209, 183134691092596736, 135108470981793792, 36316869185533952, 54332367257075713, 12387237048094785, 422223328839808, 2155079299502188, 13512998576586784, 2861067499941939, 2111069859090528, 576492233509609952, 576601542405398593, 18445417981152320, 18304745984520259, 193561316294721, 164419594428284962, 576601498113417223, 576505456478914688, 139612145737670657, 182545327818049792, 2111069859090504, 18581849590505952, 18863326715488256, 162132885145387073, 135110256683794440, 612630323326355456, 126388999076971146, 648560402813983744, 126395529046299273, 576492233876862976, 612534251342274625, 126523003122233409, 10135298788848266, 756604738591302112, 9570666760636544, 576610320252928488, 73482870347835520, 576601498012753927, 576505456478915072, 135108521398393856, 91512352899889152, 648667890836311040, 20851518623449413, 792640131607232513, 576494425417478209, 183134691092596736, 135108470981793792, 36316869185533952, 54332367257075713, 9573174475755585, 612494439319341824, 576494425417478209, 918945464586340352, 576505456483110080, 576493737769971777, 36316869185535360, 9010773540077569, 294739479929504, 27021667574489203, 14393913685508130, 18343161881637491, 650365560428691522, 576601936477862144, 18340317810434699, 285942850285635, 576465288879686304, 864740297777655819, 147248796402496241, 585468719437486592, 19752119855743691, 73229673450180801, 207166006022374081, 585468363984601738, 1715657729114502, 109802282032849440, 110197459933855750, 285942867079558, 18863296665895586, 90247919784951873, 189291932645268096, 756816429895686272, 200832403542379529, 576487802009061376, 867154090499769032, 612718849049009152, 576505316886749833, 110206256462955207, 612727579634173952, 986499461260249264, 189291932745758848, 576601936481270848, 183381000053590027, 74890221715980938, 1429714898256197, 91502027679748656, 92253429082292229, 576483093129482565, 4677287825739]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem root_f : LowU true 18446744073709551615 tabT 9 :=
  prove_lowU_T true true 18446744073709551615 tabT 18442185279521358799 root_f_pts root_f_mpts root_f_Z root_f_L 8 root_f_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_56⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_79⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_101⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_118⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_135⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_150⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_163⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 0 in
theorem main_thm : HasCircuitSize 6 (fOf tabT) 11 ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → 11 ≤ t :=
  thm_nm2 (p0 := 0) (p1 := 4) (p2 := 6) (p3 := 14) witG 16 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f

end PEqualNP.Outside.V_meta_129388__k11

theorem PEqualNP.Outside.V_meta_129388__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442185279521358799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧ ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442185279521358799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  PEqualNP.Outside.V_meta_129388__k11.main_thm
