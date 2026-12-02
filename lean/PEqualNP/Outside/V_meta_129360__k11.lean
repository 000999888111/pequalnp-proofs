import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129360__k11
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

def tabT : Nat := 14723902567114702943
def witG : List (Nat × Nat × Nat) := [(1, 5, 4), (1, 4, 2), (0, 7, 0), (1, 8, 3), (1, 6, 8), (2, 7, 0), (1, 11, 1), (0, 3, 12), (0, 13, 10), (2, 9, 0), (1, 14, 15)]
def rf_f_0_pts : List Nat := [3, 15, 27, 31]
def rf_f_0_Z : List Nat := []
def rf_f_0_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_0 : LowU true 2290649224 tabT 4 :=
  prove_lowU true false 2290649224 tabT 8915072 rf_f_0_pts rf_f_0_Z rf_f_0_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_1_pts : List Nat := [7, 14, 23]
def rf_f_1_Z : List Nat := []
def rf_f_1_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_1 : LowU true 3233857728 tabT 4 :=
  prove_lowU true true 3233857728 tabT 3225452608 rf_f_1_pts rf_f_1_Z rf_f_1_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_2_pts : List Nat := [10, 11, 19]
def rf_f_2_Z : List Nat := []
def rf_f_2_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_2 : LowU true 202116108 tabT 4 :=
  prove_lowU true true 202116108 tabT 201588748 rf_f_2_pts rf_f_2_Z rf_f_2_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_3_pts : List Nat := [2, 3, 6, 15]
def rf_f_3_Z : List Nat := []
def rf_f_3_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_3 : LowU true 52428 tabT 4 :=
  prove_lowU true false 52428 tabT 19584 rf_f_3_pts rf_f_3_Z rf_f_3_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_4_pts : List Nat := [7, 10, 11, 14, 19, 23]
def rf_f_4_Z : List Nat := [2290649224, 3233857728, 202116108, 52428]
def rf_f_4_L : List Nat := [4, 4, 4, 4]
def rf_f_4_mpts : List Nat := [128, 1024, 2048, 16384, 524288, 8388608]
def rf_f_4_tr : List Nat := [649784988107294784, 594492813917036804, 290480483209284, 18302712148138016, 270529]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_4 : LowU true 3435973836 tabT 6 :=
  prove_lowU_T true true 3435973836 tabT 3427041356 rf_f_4_pts rf_f_4_mpts rf_f_4_Z rf_f_4_L 5 rf_f_4_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_5_pts : List Nat := [7, 10, 11, 14, 19, 23]
def rf_f_5_Z : List Nat := [3435973836]
def rf_f_5_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_5 : LowU true 4401482484940 tabT 7 :=
  prove_lowU true true 4401482484940 tabT 4401473552460 rf_f_5_pts rf_f_5_Z rf_f_5_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_6_pts : List Nat := [7, 10, 11, 14, 19, 23]
def rf_f_6_Z : List Nat := [3435973836]
def rf_f_6_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_6 : LowU true 8799528996044 tabT 7 :=
  prove_lowU true true 8799528996044 tabT 8799520063564 rf_f_6_pts rf_f_6_Z rf_f_6_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_7_pts : List Nat := [7, 10, 11, 14, 19, 23]
def rf_f_7_Z : List Nat := [3435973836]
def rf_f_7_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_7 : LowU true 70372180151500 tabT 7 :=
  prove_lowU true true 70372180151500 tabT 70372171219020 rf_f_7_pts rf_f_7_Z rf_f_7_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_8_pts : List Nat := [7, 10, 11, 14, 51, 55]
def rf_f_8_Z : List Nat := [52428]
def rf_f_8_L : List Nat := [4]
def rf_f_8_mpts : List Nat := [128, 1024, 2048, 16384, 2251799813685248, 36028797018963968]
def rf_f_8_tr : List Nat := [648940559905593408, 594479655185809473, 18445510147053633, 586171640099117120, 9288781606031360, 10135298788950048, 9009398815006753, 9009673692905507, 435407166767137, 594615922669650017, 576610320253192192, 576614718299441408, 147507438946496, 18300374611918945, 576605922198421505, 9007302342346816, 9009398831775776, 576601491402522660, 630644722909579456, 576601525233649728, 585608724488390912, 9288778384814080, 9572348818751520, 426612122189856, 9009398831775776, 2199560257572, 9009398303948896, 9009673692905505, 9009398882107424, 104153090272, 594615925882490977, 9007269073127424, 630649084977487904, 576605926501386240, 27866023231361025, 9290873791584320, 9009467551252512, 9009398815014944, 9007303408103424, 9009398815006752, 9009673692905507, 9009604990205984, 426611585318944, 9009467534475296, 612491851961860129, 576601525225656321, 612630321179920384, 594629118956406784, 439806278502499, 9009536253960224, 18014399046492192, 9290873791584320, 9009467534479392, 612491783242383393, 140772922232833, 576601491419172864, 576619116345952320, 27584651870603264, 576601525233649664, 576601524159908096, 576614718299441408, 426612155746336, 2199577038880, 9009398303686753, 10135573666856994, 39258816544, 585470186551908384, 585468021913817120, 603623121924128865, 424445856712768, 18441043389450240, 594620320707778624, 576605922206418944, 576467419720062976, 604190471534676002, 27303107109193728, 9572348768295040, 27584651870748704, 576601525234173952, 9009467534344192, 576465220680028257, 9009467534475265, 27023797341257760, 576467418117834752, 594475185181296704, 594624718754422785, 576601528454875136, 426714664667136, 576603860614127714, 585608726133082272, 426612122192128, 9009398831775776, 576601491419172864, 27303107109062720, 9572486207248512, 657527745223458848, 576467555557048352, 34368915648, 594615922661396481, 34368129024]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_8 : LowU true 14757170078986325196 tabT 6 :=
  prove_lowU_T true true 14757170078986325196 tabT 14718889482153656396 rf_f_8_pts rf_f_8_mpts rf_f_8_Z rf_f_8_L 5 rf_f_8_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_9_pts : List Nat := [7, 14, 23, 51]
def rf_f_9_Z : List Nat := [3233857728]
def rf_f_9_L : List Nat := [4]
def rf_f_9_mpts : List Nat := [128, 16384, 8388608, 2251799813685248]
def rf_f_9_tr : List Nat := [9440475572344960, 585470187625646112, 9431611288977441, 622061932450551969, 594615889911877696, 576605922206681088, 612641316295149632, 612489549867649186, 576610320253454336, 622209266480318464, 576601489791911936, 576601526307391552, 18298246464538752, 9290873808361472, 9290942511185952, 9154534391808032, 585470255288162336, 288073657094240, 27028194851164257, 27303143071416321, 594477455616512097, 594615925882617857, 612634719225645056, 576605922206943296, 576601525233649728, 27021667557443808, 9009398303162433, 576614685558833185, 576601526307391488, 27021700852090880, 576601525233649856, 576601526307391616, 422212473456704, 576605922206416993, 576605922206418944, 594481747908100096, 576605922206418944, 640214868896516096, 9288778384801792, 9290873808486432, 9009536253952032, 585470151135199265, 285873048387617, 9007269073387616, 9009467534479392, 576605922206941280, 422247906936832, 9009467534483491, 9572348801974306, 621498948154163232, 594481816627314723, 576605922206681088, 594615925891139584, 147368926251072, 576605889448906816, 426611610486784, 27023797358034977, 594615922669389888, 576605889448908800, 576605922206419136, 612639117271894144, 576467418101459008, 9290873808498689, 9290873808486432, 576463192381849633, 594481747899711489, 18436645342676992, 9009398815006721, 576601491419299875, 9009467022641216, 9288777311064064, 9009398814998560, 576467418092802080, 9009398815002625, 9009398831775776, 9572348785197088, 103079348320, 27305341020667938, 9288744049836097, 9291079950139424, 576605924345909281, 576467486812278785, 9009398815002625, 9009398831775779, 27584548254650400, 9009398831650816, 9290942511185952, 9290873808494624, 9009467568029729, 576610285884938272, 18436612073719808, 630649118800613377, 576605922206419008, 576467349926844544, 422214109233153, 9009398815002657, 9009536253956128, 2268296511521, 9009398303686752, 9291079950139425, 9009398831775776, 603766093324091425, 594481747908100129, 576601525234436288, 630510613646278656, 576610321326934080, 426612122191904, 9291079966920739, 33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_9 : LowU true 868082077088661696 tabT 6 :=
  prove_lowU_T true true 868082077088661696 tabT 865830277266571328 rf_f_9_pts rf_f_9_mpts rf_f_9_Z rf_f_9_L 5 rf_f_9_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_10_pts : List Nat := [10, 11, 14, 39, 51, 55]
def rf_f_10_Z : List Nat := []
def rf_f_10_L : List Nat := []
def rf_f_10_mpts : List Nat := [1024, 2048, 16384, 549755813888, 2251799813685248, 36028797018963968]
def rf_f_10_tr : List Nat := [9009398287583424, 9853892514943011, 10135504913838114, 9291079966928932, 2337049550883, 9853823745134626, 2268296523809, 9291148686393376, 9291011297779747, 9150136303353892, 576610324547897344, 576601525233649664, 576601526308440064, 576601524160169984, 576601524160430080, 594615922669389952, 145169902993408, 576601526307391488, 576601526307391488, 612647914438920448, 576619117420218624, 10133134133692416, 9009673156038688, 9009398848552992, 9009398815002656, 9290942511185954, 10135367441317920, 9851624738652192, 9009536253952032, 9009398831775776, 9009398831783968, 9291011264225315, 2336999211044, 9572348768419876, 9009467534475296, 9009398848552992, 9572348768423968, 9572348768436257, 9009398815010816, 9290873791709218, 9288674768453664, 9009536270733345, 9009398882111520, 9009398815006752, 2199560257569, 9009398815006752, 9290873791578145, 10135436211130404, 9009398882111522, 594629116800682016, 630653519002863808, 594629117883713664, 630653519003125952, 594615922669389952, 648663516244346880, 151975278675968, 9009536253960224, 9009604436566049, 9009398848552992, 9009398815010848, 9853823745130530, 10135436194349088, 9851624755429408, 9009536253952032, 9572348768419872, 9009398815006752, 9009398848561184, 9853961184092196, 9572486240940066, 9291011230662690, 10135436160794656, 576462987297173538, 576601525234174016, 576601524160432128, 576601524160692224, 594615922669389952, 648663516244346880, 140771856484352, 576601527381133312, 576601526307391488, 576619117419956224, 576601524160169984, 576601528455137472, 576610323474680000, 9572348801845283, 9572554943635488, 9009467534483491, 9009398848552992, 9009398815002658, 603484755819905058, 612639120493117474, 576619120640919680, 594615922669389952, 612643515318405120, 648663520539838720, 147576158423040, 9009467534479392, 9009398865199137, 9009398815010848, 2199560257569, 9009467551252512, 9009673709682720, 9009604436561952, 9290873791709216, 9009398815002656, 9290873808490528, 10135298721841184, 9853892498165792, 9009398815006753, 9290942511185953, 9158932413165604, 576610321327196160, 576601525233649664, 648659118198884352, 576601527372744768, 576601524151519232, 576601527381133504, 630649118809393152, 9288709186783424, 9853892464611360, 9009536270741537, 9290873791709218, 10135367458095136, 576463057090383907, 576601524159907968, 576601524160692224, 612630321170483264, 576605922206418944, 576614683939702784, 576601526307391488, 576601524160169984, 576601524160956480, 594615922669389888, 594615922669912064, 594615922669389952, 612489583690516736, 576610320252930112, 576619117419694080, 630503983274002432, 576460786671552512, 576601527381133312, 9726417307175104, 603484587208869984, 612639117263634466, 576601525233911808, 612639119420164096, 9009536253952000, 9291148669616162, 621780423114096673, 585470394908016673, 9994561242660896, 657527779515959587, 576614683939831840, 612643515318929408, 9009604445341824, 9009398831779872, 9290873791578112, 9290873263751200, 9851624738652193, 576462951863681056, 630503982200522880, 658372274785093760, 9290873791713280, 9572348768288801, 622062074218031266, 9007199825297408, 9009535726006304, 9572417487904800, 9572348768432128, 9853823745130530, 10135436160794656, 9007199825297440, 9009536253960226, 9572348768419872, 9009536321060896, 9572486207242274, 9572486257709088, 9572486257713186, 10135436227911714, 576601529520359520, 594624719836154176, 576460786671552512, 576610320253454336, 648663517319137280, 666682318169049088, 9163329914275968, 603484724681386080, 576601526299140128, 576601525233911808, 612639119420164096, 9009398815006720, 9009398278131744, 657527882628866083, 9009467006517281, 9009398831779872, 9290873791713312, 9290873264291876, 9290873254838307, 9440476092563488, 657527781663578401, 9007234177171488, 9291011230670882, 9009536321069092, 9572348768419873, 9717484370403364, 576601528455923712, 149570097514688, 576601524159907968, 612630321170483264, 648663520539838720, 147644877899776, 9009467534475297, 9009398865199137, 9009398814867489, 9290873791709217, 2268279734308, 9009398831779872, 9009467534479392, 9009673692905504, 9291148686401569, 621499016940765217, 648659118198882336, 145170977261568, 630644719688353984, 576460786671552512, 140771856484608, 612630321178871936, 145169902995456, 145170976737280, 576601526307391488, 576601524160432128, 586734627616721152, 9009467551252480, 9290942511054881, 9009604436561952, 9007199808520224, 9007199791755297, 9290873791709217, 10417048593236002, 140738051047457, 630644719688353920, 576605922206418944, 576601526307391488, 576601489800431616, 140771856484416, 612630321178872000, 576605922206418944, 594620286356162560, 576601526307653696, 576601524160956480, 576610285893453824, 576601526307391488, 576601528455137344, 576601524160430080, 594615922669652096, 594620320715901184, 576601524160692224, 666673516707315712, 604190474219030528, 9290873791713280, 2268279734305, 9009398831779872, 10135573599752225, 160804129349668, 639513382080362723, 640355572612730912, 9163330451275811, 9009505132230688, 9290873800884256, 576605922206419136, 140771848095808, 9290873791709219, 9853892464607264, 594615888838264928, 9147936751487168, 10135298721712225, 9009467534475296, 594615888838131744, 594620320715900992, 9009398287435776, 9290873791709217, 576601527372877856, 576601527372744896, 576601524160432128, 630644719688353856, 576601527381920000, 576619116345950208, 576601524160956480, 576601524160432128, 576601489800169536, 594615922669389888, 612634723520612352, 594618327842826240, 585890200052566113, 9290942511056896, 9009604436561952, 594622589532504096, 9290873791713280, 9009673692909600, 576608087465656353, 9009604445866017, 9009398865330208, 576601527372877856, 594615922661001280, 9290942511056896, 9009467551252512, 9449203466125345, 576601526307915776, 630503982200522880, 576460787745294336, 149567949768704]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_10 : LowU true 57421774844906496 tabT 6 :=
  prove_lowU_T true true 57421774844906496 tabT 19140628256423936 rf_f_10_pts rf_f_10_mpts rf_f_10_Z rf_f_10_L 5 rf_f_10_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_11_pts : List Nat := [11, 19, 51]
def rf_f_11_Z : List Nat := []
def rf_f_11_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_11 : LowU true 578721382704613384 tabT 4 :=
  prove_lowU true true 578721382704613384 tabT 576469582890401800 rf_f_11_pts rf_f_11_Z rf_f_11_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_12_pts : List Nat := [7, 11, 39]
def rf_f_12_Z : List Nat := []
def rf_f_12_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_12 : LowU true 150117696964744 tabT 4 :=
  prove_lowU true true 150117696964744 tabT 149567941148680 rf_f_12_pts rf_f_12_Z rf_f_12_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_13_pts : List Nat := [7, 11, 19, 23, 39, 51, 55]
def rf_f_13_Z : List Nat := [578721382704613384, 150117696964744, 2290649224]
def rf_f_13_L : List Nat := [4, 4, 4]
def rf_f_13_mpts : List Nat := [128, 2048, 524288, 8388608, 549755813888, 2251799813685248, 36028797018963968]
def rf_f_13_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_13 : LowU true 9838263505978427528 tabT 5 :=
  prove_lowU_T true true 9838263505978427528 tabT 9799982359381049352 rf_f_13_pts rf_f_13_mpts rf_f_13_Z rf_f_13_L 4 rf_f_13_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_14_pts : List Nat := [11, 14, 19, 51]
def rf_f_14_Z : List Nat := [578721382704613384]
def rf_f_14_L : List Nat := [4]
def rf_f_14_mpts : List Nat := [2048, 16384, 524288, 2251799813685248]
def rf_f_14_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_14 : LowU true 5208492444341520456 tabT 5 :=
  prove_lowU_T true true 5208492444341520456 tabT 5206240644527292488 rf_f_14_pts rf_f_14_mpts rf_f_14_Z rf_f_14_L 4 rf_f_14_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩
    (by decide +kernel)
def rf_f_15_pts : List Nat := [7, 11, 39]
def rf_f_15_Z : List Nat := [150117696964744]
def rf_f_15_L : List Nat := [4]
def rf_f_15_mpts : List Nat := [128, 2048, 549755813888]
def rf_f_15_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_15 : LowU true 4919206811837696136 tabT 5 :=
  prove_lowU_T true true 4919206811837696136 tabT 4919206262081880072 rf_f_15_pts rf_f_15_mpts rf_f_15_Z rf_f_15_L 4 rf_f_15_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩
    (by decide +kernel)
def rf_f_16_pts : List Nat := [7, 11, 19, 23]
def rf_f_16_Z : List Nat := [2290649224]
def rf_f_16_L : List Nat := [4]
def rf_f_16_mpts : List Nat := [128, 2048, 524288, 8388608]
def rf_f_16_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_16 : LowU true 4919131754134538376 tabT 5 :=
  prove_lowU_T true true 4919131754134538376 tabT 4919131754125623304 rf_f_16_pts rf_f_16_mpts rf_f_16_Z rf_f_16_L 4 rf_f_16_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_17_pts : List Nat := [7, 14, 39]
def rf_f_17_Z : List Nat := []
def rf_f_17_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_17 : LowU true 211930866303168 tabT 4 :=
  prove_lowU true true 211930866303168 tabT 211381110472768 rf_f_17_pts rf_f_17_Z rf_f_17_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_18_pts : List Nat := [7, 14, 19, 39, 51]
def rf_f_18_Z : List Nat := [211930866303168]
def rf_f_18_L : List Nat := [4]
def rf_f_18_mpts : List Nat := [128, 16384, 524288, 549755813888, 2251799813685248]
def rf_f_18_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_18 : LowU true 868280759244079296 tabT 5 :=
  prove_lowU_T true true 868280759244079296 tabT 866028409674039360 rf_f_18_pts rf_f_18_mpts rf_f_18_Z rf_f_18_L 4 rf_f_18_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, trivial⟩
    (by decide +kernel)
def rf_f_19_pts : List Nat := [7, 14, 23, 39, 55]
def rf_f_19_Z : List Nat := [211930866303168, 3233857728]
def rf_f_19_L : List Nat := [4, 4]
def rf_f_19_mpts : List Nat := [128, 16384, 8388608, 549755813888, 36028797018963968]
def rf_f_19_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_19 : LowU true 13889313184910721216 tabT 5 :=
  prove_lowU_T true true 13889313184910721216 tabT 13853283838127538240 rf_f_19_pts rf_f_19_mpts rf_f_19_Z rf_f_19_L 4 rf_f_19_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_20_pts : List Nat := [10, 11, 19, 39, 55]
def rf_f_20_Z : List Nat := [202116108]
def rf_f_20_L : List Nat := [4]
def rf_f_20_mpts : List Nat := [1024, 2048, 524288, 549755813888, 36028797018963968]
def rf_f_20_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_20 : LowU true 13889313181878979596 tabT 5 :=
  prove_lowU_T true true 13889313181878979596 tabT 13853283835103674380 rf_f_20_pts rf_f_20_mpts rf_f_20_Z rf_f_20_L 4 rf_f_20_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_21_pts : List Nat := [10, 11, 19, 51]
def rf_f_21_Z : List Nat := [578721382704613384, 202116108]
def rf_f_21_L : List Nat := [4, 4]
def rf_f_21_mpts : List Nat := [1024, 2048, 524288, 2251799813685248]
def rf_f_21_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_21 : LowU true 868082074056920076 tabT 5 :=
  prove_lowU_T true true 868082074056920076 tabT 865830274242707468 rf_f_21_pts rf_f_21_mpts rf_f_21_Z rf_f_21_L 4 rf_f_21_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_22_pts : List Nat := [7, 10, 11, 14, 39]
def rf_f_22_Z : List Nat := [150117696964744, 211930866303168, 52428]
def rf_f_22_L : List Nat := [4, 4, 4]
def rf_f_22_mpts : List Nat := [128, 1024, 2048, 16384, 549755813888]
def rf_f_22_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_22 : LowU true 225176545447116 tabT 5 :=
  prove_lowU_T true true 225176545447116 tabT 224626789613644 rf_f_22_pts rf_f_22_mpts rf_f_22_Z rf_f_22_L 4 rf_f_22_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_23_pts : List Nat := [10, 14, 39, 51, 55]
def rf_f_23_Z : List Nat := []
def rf_f_23_L : List Nat := []
def rf_f_23_mpts : List Nat := [1024, 16384, 549755813888, 2251799813685248, 36028797018963968]
def rf_f_23_tr : List Nat := [576603723184093312, 586171677126166563, 576612658863278080, 140773500913696, 9009536253952032, 9572486207373312, 586171673930235936, 9009398814869504, 9853961184084002, 603484755819888672, 612645714341804032, 145170439866595, 9009398814998561, 576608087415324704, 9009398286387234, 9290873808486433, 576608258668757024, 9009536304283648, 603484549678243872, 9007233623009280, 9572348768428066, 604190470452674560]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_23 : LowU true 9838263504833102916 tabT 5 :=
  prove_lowU_T true true 9838263504833102916 tabT 9799982358244622404 rf_f_23_pts rf_f_23_mpts rf_f_23_Z rf_f_23_L 4 rf_f_23_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_24_pts : List Nat := [10, 11, 14, 19, 23, 51, 55]
def rf_f_24_Z : List Nat := []
def rf_f_24_L : List Nat := []
def rf_f_24_mpts : List Nat := [1024, 2048, 16384, 524288, 8388608, 2251799813685248, 36028797018963968]
def rf_f_24_tr : List Nat := [576610320244693184, 576601525233649664, 594629117883451392, 594624721984161984, 585608723414649024, 630506181223405568, 576610320252930048, 576610321326671872, 576601525233649664, 576601527381395584, 9009536253823104, 9009604990205984, 9572486240944160, 576612622884012065, 9009535725340705, 9009398848552992, 9009398831779875, 586033101071847456, 576608465901459456, 604186072498309154, 9009398848424064, 9007199808520224, 622062035563327520, 9007233623005184, 9009536253960224, 9009467551264800, 594626986505281568, 586453148915206435, 630651455272003712, 594615922660999203, 576605922206419136, 594620320707651584, 576623515466205184, 36029073600]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_24 : LowU true 57645195634461696 tabT 5 :=
  prove_lowU_T true true 57645195634461696 tabT 19364598792880128 rf_f_24_pts rf_f_24_mpts rf_f_24_Z rf_f_24_L 4 rf_f_24_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_25_pts : List Nat := [3, 26, 30, 35, 42, 46, 58, 62]
def rf_f_25_Z : List Nat := []
def rf_f_25_L : List Nat := []
def rf_f_25_mpts : List Nat := [8, 67108864, 1073741824, 34359738368, 4398046511104, 70368744177664, 288230376151711744, 4611686018427387904]
def rf_f_25_tr : List Nat := [576605922198173888, 576601527381133376, 576605922206681088, 594615925890613248, 657666317452576768, 630506181224445952, 576614718300751872, 576605925427644416, 576601525233649664, 576601524160169984, 594477384205490240, 576460786671552512, 576601525234698240, 576601525234960384, 576619116347000832, 576605922198182208, 576619116345952320, 594615922669652288, 648659118197835840, 657666317454149632, 576621315370662080, 603909000852932899, 576603791902771200, 9009604445079648, 9009467534475296, 576603723183816736, 9009604973428736, 586596051025264673, 9851659627399168, 9009467534475296, 585608726090743840, 9853823745001472, 9007199791743008, 37052483617]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_25 : LowU true 4938272343467771016 tabT 5 :=
  prove_lowU_T true false 4938272343467771016 tabT 38281146597393536 rf_f_25_pts rf_f_25_mpts rf_f_25_Z rf_f_25_L 4 rf_f_25_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_26_pts : List Nat := [10, 11, 23, 55]
def rf_f_26_Z : List Nat := []
def rf_f_26_L : List Nat := []
def rf_f_26_mpts : List Nat := [1024, 2048, 8388608, 36028797018963968]
def rf_f_26_tr : List Nat := [576601524151662720, 576601525233649792, 576610320253454336, 576610322392025216, 585608724488390656, 612491782713915392, 576601524151519232, 576601525233649664, 576601525233649792, 594615922669389824, 576462985694951424, 576460786672076800, 576601525233649664, 576601524160432128, 576601524160170048, 576601526299146368, 576601525233649664, 576610322400413696, 612630321178871872, 585608725553744000, 576603860622522432, 586171675012237347, 576612658863278080, 140773500913696, 9009536253952034, 576603826790989858, 9572348239808546, 9572348768419875, 9007233623261184, 2199560269858, 586171674970423330, 9572486207244288, 9009536287506464, 36012558368]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_26 : LowU true 13889114499723561996 tabT 5 :=
  prove_lowU_T true true 13889114499723561996 tabT 13853085702696206348 rf_f_26_pts rf_f_26_mpts rf_f_26_Z rf_f_26_L 4 rf_f_26_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_27_pts : List Nat := [14, 19, 51]
def rf_f_27_Z : List Nat := []
def rf_f_27_L : List Nat := []
def rf_f_27_mpts : List Nat := [16384, 524288, 2251799813685248]
def rf_f_27_tr : List Nat := [576601524151658560, 576601525233649728, 576605922206681088, 576601525233649728, 585608724488390656, 594477384204429312, 576601524151519232, 576601489800169472, 576601525233649728, 594615922669389824, 576462985694947328, 576460786671814656, 576601525233649664, 576601524160169984, 576601524151519296, 576601525225400384, 576601525233649664, 576605923280160768, 576601524159907904, 585608724488390720, 576601525225400384, 576605922206418944, 576605922206418944, 594620320715900992, 585608724488390656, 576462985694947328, 576601524160169984, 576601525233647616, 576601489800169472, 594620320715900928, 594622519739291648, 603908995484223585, 576603791902771200, 585890200001972320, 147438719600640]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_27 : LowU true 13838646915996893196 tabT 5 :=
  prove_lowU_T true true 13838646915996893196 tabT 13836395116182667276 rf_f_27_pts rf_f_27_mpts rf_f_27_Z rf_f_27_L 4 rf_f_27_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_28_pts : List Nat := [7, 10, 23, 39, 55]
def rf_f_28_Z : List Nat := []
def rf_f_28_L : List Nat := []
def rf_f_28_mpts : List Nat := [128, 1024, 8388608, 549755813888, 36028797018963968]
def rf_f_28_tr : List Nat := [9147972755652608, 576608121221425152, 604190471534673954, 576603791894382592, 585608725042301024, 9009398831779840, 9009467534475296, 9572348801974307, 9009398815010848, 576605923271901217, 594615922669389824, 576610320253454336, 576601526307391616, 603908994947614720, 9009398277998656, 9009467534479392, 9009398815002656, 9009398831775776, 9433845736804384, 594615922669387776, 594615922669651968, 576601524159907840, 594615922669389888, 9147972772431872, 140771856484416, 576601525233911872, 576601524159907904, 594615888309651520, 594475151408498688, 594615922669652032, 576601525233911808, 576605922206418944, 576601525233649664, 594475151408498784, 576605922206681152, 576601525233649728, 576605922206418944, 576601525233649664, 9147972772431968, 594615922669389888, 576601525225261120, 594475185181034560, 576605922206418944, 9147972755654656, 576605923280420864, 140772930226176, 9710921064908800, 576605923280420864, 576605922206681088, 603623121924392960, 594620286347913216, 594615923743131712, 576605922206418944, 576608259742763008, 594475186255036448, 576601525225261056, 576601524160169984, 603908996557965345, 8521728]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_28 : LowU true 9548902814626120836 tabT 5 :=
  prove_lowU_T true true 9548902814626120836 tabT 9512873467842953220 rf_f_28_pts rf_f_28_mpts rf_f_28_Z rf_f_28_L 4 rf_f_28_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_29_pts : List Nat := [10, 14, 19, 23, 51, 55]
def rf_f_29_Z : List Nat := []
def rf_f_29_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_29 : LowU true 9838188447129945156 tabT 4 :=
  prove_lowU true true 9838188447129945156 tabT 9799907850288365636 rf_f_29_pts rf_f_29_Z rf_f_29_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_30_pts : List Nat := [7, 10, 11, 23, 39, 55]
def rf_f_30_Z : List Nat := []
def rf_f_30_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_30 : LowU true 918748342970748096 tabT 4 :=
  prove_lowU true true 918748342970748096 tabT 882718996187578432 rf_f_30_pts rf_f_30_Z rf_f_30_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_31_pts : List Nat := [7, 10, 11, 14, 19, 23, 39, 51, 55]
def rf_f_31_Z : List Nat := [4401482484940, 8799528996044, 70372180151500, 3435973836, 14757170078986325196, 868082077088661696, 57421774844906496, 9838263505978427528, 5208492444341520456, 4919206811837696136, 4919131754134538376, 868280759244079296, 13889313184910721216, 13889313181878979596, 868082074056920076, 225176545447116, 9838263504833102916, 57645195634461696, 4938272343467771016, 13889114499723561996, 13838646915996893196, 9548902814626120836, 9838188447129945156, 918748342970748096]
def rf_f_31_L : List Nat := [7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4]
def rf_f_31_mpts : List Nat := [128, 1024, 2048, 16384, 524288, 8388608, 549755813888, 2251799813685248, 36028797018963968]
def rf_f_31_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_31 : LowU true 14757395258967641292 tabT 7 :=
  prove_lowU_T true true 14757395258967641292 tabT 14719114112370245708 rf_f_31_pts rf_f_31_mpts rf_f_31_Z rf_f_31_L 6 rf_f_31_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_15⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_18⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_28⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_32_pts : List Nat := [7, 10, 11, 13, 14, 19, 23, 39, 51, 55]
def rf_f_32_Z : List Nat := [14757395258967641292]
def rf_f_32_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_32 : LowU true 14757395258967649484 tabT 8 :=
  prove_lowU true true 14757395258967649484 tabT 14719114112370245708 rf_f_32_pts rf_f_32_Z rf_f_32_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_33_pts : List Nat := [7, 10, 11, 14, 19, 23, 24, 39, 51, 55]
def rf_f_33_Z : List Nat := [14757395258967641292]
def rf_f_33_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_33 : LowU true 14757395258984418508 tabT 8 :=
  prove_lowU true true 14757395258984418508 tabT 14719114112370245708 rf_f_33_pts rf_f_33_Z rf_f_33_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_34_pts : List Nat := [7, 10, 11, 14, 19, 23, 25, 39, 51, 55]
def rf_f_34_Z : List Nat := [14757395258967641292]
def rf_f_34_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_34 : LowU true 14757395259001195724 tabT 8 :=
  prove_lowU true true 14757395259001195724 tabT 14719114112370245708 rf_f_34_pts rf_f_34_Z rf_f_34_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_35_pts : List Nat := [7, 10, 11, 14, 19, 23, 28, 39, 51, 55]
def rf_f_35_Z : List Nat := [14757395258967641292]
def rf_f_35_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_35 : LowU true 14757395259236076748 tabT 8 :=
  prove_lowU true true 14757395259236076748 tabT 14719114112370245708 rf_f_35_pts rf_f_35_Z rf_f_35_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_36_pts : List Nat := [7, 10, 11, 13, 14, 19, 23]
def rf_f_36_Z : List Nat := [3435973836]
def rf_f_36_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_36 : LowU true 3435982028 tabT 7 :=
  prove_lowU true true 3435982028 tabT 3427041356 rf_f_36_pts rf_f_36_Z rf_f_36_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_37_pts : List Nat := [7, 10, 11, 14, 19, 23, 24]
def rf_f_37_Z : List Nat := [3435973836]
def rf_f_37_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_37 : LowU true 3452751052 tabT 7 :=
  prove_lowU true true 3452751052 tabT 3427041356 rf_f_37_pts rf_f_37_Z rf_f_37_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_38_pts : List Nat := [7, 10, 11, 14, 19, 23, 25]
def rf_f_38_Z : List Nat := [3435973836]
def rf_f_38_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_38 : LowU true 3469528268 tabT 7 :=
  prove_lowU true true 3469528268 tabT 3427041356 rf_f_38_pts rf_f_38_Z rf_f_38_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_39_pts : List Nat := [0, 1, 6, 15, 16, 22, 30, 31]
def rf_f_39_Z : List Nat := [3233857728]
def rf_f_39_L : List Nat := [4]
def rf_f_39_mpts : List Nat := [1, 2, 64, 32768, 65536, 4194304, 1073741824, 2147483648]
def rf_f_39_tr : List Nat := [27023865517066432, 9572554415802432, 28712922112991267, 9572623136065600, 435442038480932, 648525081437413411, 594477453452378113, 27305340510406656, 648659118198360128, 576605889449033729, 28712715392387072, 576601526307651584, 422246833195072, 576460788811038756, 576601526307653632, 28149696719751168, 576601491469506688, 630510545539172452, 9572554960279616, 426645945450531, 594481748419682337, 9853961234290880, 585470150607634530, 28712715392647206, 648667918586349824, 18300375685922817, 9009398831650816, 9009398882111520, 648667918586347617, 576605889449033729, 576467624276264960, 28855584258658305, 10696085161115713, 6597623545889, 18436645342677184, 576601529520494656, 594620320715901120, 285976110827520, 648681110569881632, 594481748419549248, 28147601832413184, 10696090496534592, 422246825201698, 10979723651973153, 448602472316960, 10135779246604384, 594615923734898976, 28712715392649216, 27023796812646528, 426644879706176, 147506365464676, 9007302342344806, 9009467534491684, 27303182262992928, 576467624787974528, 285979860537441, 630503983265487073, 9288777319057408, 576601526307651681, 576605889449033729, 576467761715218432, 594615922669387776, 612630288438267905, 27023796812908544, 422246833195072, 422247906934880, 27305341037457408, 9009398295166977, 426644871581792, 684553809736896546, 2236067483649, 422246833195200, 576610321318678561, 594481748419549184, 28147602906155008, 281510418843648, 576601525225652256, 576614718299441152, 27303175820558337, 612634719225382976, 28147601832937472, 630657881087154176, 9291285580101632, 630649084994281505, 448602354884609, 684692279457873953, 28710550712355200, 630644686997952576, 27021668195385345, 97]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_39 : LowU true 3284386755 tabT 6 :=
  prove_lowU_T true false 3284386755 tabT 58868608 rf_f_39_pts rf_f_39_mpts rf_f_39_Z rf_f_39_L 5 rf_f_39_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_40_pts : List Nat := [1, 3, 15]
def rf_f_40_Z : List Nat := []
def rf_f_40_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_40 : LowU true 43690 tabT 4 :=
  prove_lowU true false 43690 tabT 10912 rf_f_40_pts rf_f_40_Z rf_f_40_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_41_pts : List Nat := [5, 7, 9, 11, 13, 24, 28]
def rf_f_41_Z : List Nat := [43690]
def rf_f_41_L : List Nat := [4]
def rf_f_41_mpts : List Nat := [32, 128, 512, 2048, 8192, 16777216, 268435456]
def rf_f_41_tr : List Nat := [576882965868189824, 630508448982761537, 18441113174284481, 604471911631558656, 18445407067963392, 576605888929202177, 9854166830680064, 9009398898888737, 612496284401684515, 426610521016320, 576610320253190240, 630644719688878144, 158365116270592, 594620287958390848, 576610321326934208, 594624718762412032, 684692314337839424, 612652314632652800, 18014435561965696, 435407695511553, 28149697231323169, 612639119419377792, 594615922669390016, 594615924808876033, 630657915975895168, 648663516244346880, 622490746826524992, 9288777311072256, 576467555531767840, 9009536253964289, 9009398815006754, 2474471718944, 9009398303686752, 9572486207373346, 9009398898884640, 9853961217646628, 585470288590950435, 612496352575750177, 630644719689926720, 576623518688741632, 604753420951226368, 9570252287774720, 2199577034785, 9009398303686752, 10416773732106275, 9291148703170594, 9572417487896609, 27028194859948224, 431010168702976, 9009536337838114, 612630288454916096, 576601524159908160, 576617195422877888, 641068090523650085, 612496146418106402, 576467486837309440, 576601524161218688, 576605926502172672, 576614719373182976, 622763424636209152, 9288778384801792, 2268279738400, 9009604461592675, 9009604973428770, 9009467534483488, 576882965305495584, 27021667557842945, 422250054420480, 9572348818751520, 612496146962718752, 9007302334361600, 630506284831080483, 666682312792342529, 630644719688353792, 10577336831314176, 576601491452729344, 10282669258574016, 576601491452729344, 587016103666911424, 285873048387617, 576614718299439200, 9009467014518848, 27023934780211234, 426644879706112, 630510544901767202, 9009536253956097, 2199577034784, 9009467023425632, 9009398814998562, 9009398814998561, 576463059237879841, 9009398848421889, 18441010111971361, 9291011247443969, 576467349910200353, 9572416976324736, 9009742412386338, 594477390101614628, 612639118337638401, 648663521613056064, 630510544910174208, 9291080000475137, 9453670248894497, 684692280505800768, 158364042791296]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_41 : LowU true 1431677610 tabT 6 :=
  prove_lowU_T true true 1431677610 tabT 1146454026 rf_f_41_pts rf_f_41_mpts rf_f_41_Z rf_f_41_L 5 rf_f_41_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, trivial⟩
    (by decide +kernel)
def rf_f_42_pts : List Nat := [2, 3, 4, 18, 20, 26, 27]
def rf_f_42_Z : List Nat := [202116108]
def rf_f_42_L : List Nat := [4]
def rf_f_42_mpts : List Nat := [4, 8, 16, 262144, 1048576, 67108864, 134217728]
def rf_f_42_tr : List Nat := [9009467007322304, 9572554943500389, 10417048626798627, 9572554943500389, 9288744628789283, 27305409807261733, 594477453452253184, 594479657317042176, 648659118198360128, 576605922198296704, 594479657315731456, 576601526307651584, 594615922669389888, 576460788819034177, 576601526307653632, 594479651947284480, 594481747908102272, 27305272384948324, 612496215715610625, 9572416967940416, 666673483430101024, 630649119882872960, 630503984347482112, 18458635575494656, 576601526307653696, 576605922198296704, 27021701926094848, 594620325002479744, 594620287447992384, 18454237528721536, 576601526307653696, 666682280042829888, 576610321326932033, 666677881485658112, 426647028238464, 9288714505158752, 9572554943500389, 288141370073123, 18445442501316672, 9009398815002625, 9572348768440353, 288210072772643, 9009398815002656, 18461143852908641, 639792692418838593, 594615923744440353, 648518347440523264, 18458635575232512, 576601524159905857, 576605922206681152, 285976110827520, 27586816047726626, 9009398831775745, 622059804831387681, 612634721374175269, 576601525233647681, 684687915218372608, 448602354751552, 165167271510113, 9290873808486433, 9009536270602341, 9009467534348386, 435408232124448, 18445446796155040, 576619120640919552, 594615922669389888, 27021701917593601, 285943446112448, 639792657497069664, 9009398287048737, 9291217388965985, 9288744645562401, 156131204796517, 9290942527983650, 27305409756794981, 9288744645558273, 594637879070824608, 18441045536933952, 145136635086848, 9291011247439904, 288210039083104, 9007269073522720, 426645953710400, 9288709681975397, 9009467534495744, 9572417504546917, 9007269618516000, 27305272301191201, 9009398278002688, 9288744645562401, 27586815997386784, 9572348785197057, 9288777311064096, 10414574155468832, 18302471109742625, 27023797324480513, 666532780293226561, 666682313874344000, 426645953708097, 10696084053557349, 9572348869087265, 28710550704099361, 9009398278002752, 288072600264737, 576625919565889569, 676252463669708898, 9572348785068096, 9007269601746976, 612634685410906213, 18441043389188096, 576605888938510336, 9013900477730917, 594637913975949632, 576610321318549824, 604186039203928128, 9291217472983040, 27303181189255200, 9572416950900736, 288141302956064, 27021668111487008, 4197]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_42 : LowU true 1010580540 tabT 6 :=
  prove_lowU_T true false 1010580540 tabT 807943200 rf_f_42_pts rf_f_42_mpts rf_f_42_Z rf_f_42_L 5 rf_f_42_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_43_pts : List Nat := [2, 3, 6, 15, 16, 20]
def rf_f_43_Z : List Nat := [52428]
def rf_f_43_L : List Nat := [4]
def rf_f_43_mpts : List Nat := [4, 8, 64, 32768, 65536, 1048576]
def rf_f_43_tr : List Nat := [594897364377671872, 594479655185809473, 18441113174284353, 594631315823794176, 639937793576929377, 9290873808357568, 576605888912166944, 9436078104643584, 576605922207203361, 9009467014252736, 437709789593632, 639513382080358626, 612491817644326944, 576601524160169984, 18298073054838817, 9009398831650816, 594622519739289632, 18449805659342946, 9290873791721473, 27303142543196192, 576601525233911808, 622490708187940864, 9007303408103424, 10135436227911713, 9572554960416802, 9572623679889442, 435407150252067, 594624719836151905, 594629116808923136, 612643515318405376, 143177038694592, 18300376759402593, 576614719365189633, 9007302342871040, 9572348768419873, 594624686055366690, 576610323474680000, 612630321178871872, 621918998632073472, 576465219069808640, 612634685948178433, 576605924353902592, 9572486240940033, 576467349910208545, 630653517929384128, 27021701917182080, 594624718762412096, 149567949506816, 612634686467872832, 576619117419694080, 576601528455137280, 6665798039616, 9291079430182912, 612494017699123233, 9007302342346752, 9009398831775776, 630503983273738336, 576601527373139969, 576601524160169984, 594615922670438464, 576467418118619136, 576605922206681088, 576619116345952256, 594629117883189312, 27303179041376320, 594620321790429184, 143108318955712, 9572348256845923, 9009398882111521, 9854029920342051, 27303179041507552, 594629117883451456, 630503983273740416, 630644719680360449, 594615922670176320, 147506365466816, 422213555585121, 27305341037449251, 594620321790427201, 9288777319581760, 594615889912004644, 612496215137583104, 648663517318088704, 435406612989952, 576601525234172001, 594615922670438464, 630644719689402432, 6665798035520, 630649117735127040, 612494017698992193, 576605922206418944, 9009398303164416, 594615922669650016, 576467418118619136, 648676710384142400, 10291464278378816, 27309738556135616, 576603791903570112, 140775631620131, 9290873280135267, 422213069176865, 576605922206416993, 426612172523584, 2405718687779, 9009398303424608, 9291148686393377, 27872825931595810, 9163329931319360, 603484655945128033, 27021704064811040, 594615922669390016, 9851728338235392, 630506147408904224, 594620320707907585, 576601528455137280, 612489550949779556, 594479651947022336, 576610286975717377, 576601525233911808, 18436647490422784, 140774004492288, 576614685558708416, 149567949768704]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_43 : LowU true 859032780 tabT 6 :=
  prove_lowU_T true false 859032780 tabT 857885824 rf_f_43_pts rf_f_43_mpts rf_f_43_Z rf_f_43_L 5 rf_f_43_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_44_pts : List Nat := [12, 13, 14, 17, 19, 28, 29]
def rf_f_44_Z : List Nat := []
def rf_f_44_L : List Nat := []
def rf_f_44_mpts : List Nat := [4096, 8192, 16384, 131072, 524288, 268435456, 536870912]
def rf_f_44_tr : List Nat := [9009604445489152, 9853823744999457, 9009398831783968, 9291011264225315, 9009398848552992, 9009604990210080, 9009398278131744, 9009467568037924, 9572486240940064, 9572486224150560, 9853892514947106, 9007199825297440, 9291011230679072, 9572486257704992, 9572348768419874, 9290942511185954, 2336999211043, 9572417538228256, 9572554926850081, 9290942527971362, 9291011230662691, 9009398815010849, 9009467568037924, 9572486240940064, 9572554943647777, 9853892514947107, 630506387910295584, 630649120956614656, 612643517466675264, 612630321178872064, 666677914753828864, 630503983275051072, 576601526307915904, 576614719373183040, 612639082912679936, 576605922206943424, 594629116808923136, 576601527381395584, 9009535726274752, 9853892548497445, 9854167376080930, 9572554943639585, 9291217405878307, 9853961234423843, 585470151118434337, 576605924354687010, 612639119420164096, 594624684402936064, 576601524159907840, 594615922669389952, 594615922670176320, 576601525234171904, 576610320252930048, 666677915827570688, 612643517465888768, 612630321178872000, 594620320715900928, 623053691410188480, 9572348801986560, 9007199825301536, 9853961184100384, 9572486257704992, 9572348768419874, 9572554926850082, 2336999211043, 9572348818751522, 9572554926850080, 9009398815006754, 9009536287506466, 9853823778697248, 9572486257713189, 9572348768428066, 9572417487896608, 9999028049813539, 612643517466151104, 576601524160432320, 648659118198884480, 666677914753828864, 648659118198622272, 641059295975180416, 9009536253960192, 9853961234419746, 9853961234415650, 9572348768428066, 9572417487896608, 9717484353626147, 612639119420164288, 576601529529927680, 576601526307391488, 630653521150347264, 576614719373969536, 9570187385505792, 9290873808486433, 9009604973428736, 9853823745134627, 9009467584819200, 9009398815010848, 9009398865334305, 9853823744999457, 9009467551252512, 9009398814998563, 9009398815002657, 9009604973432864, 9009535717089313, 9009673726459936, 9290942561529888, 9009398865342497, 9009398831783968, 9291148719951905, 630653517920610466, 576610320252930048, 576619117419694080, 576623515467253760, 684692314338625536, 9851661288212672, 10416842418032672, 9572486224171041, 9291011230662688, 9853892481384480, 612491991581855780, 576610320252930048, 576601524161218880, 666695508013877248, 576601529528879168, 9570186277423296, 2199593824291, 9009398815002658, 9291079983702050, 9853961184084005, 9572417487908898, 9291079983702050, 612491748882645027, 641059297601783973, 9570185724434432, 9572348768419873, 10416842468368418, 576601526299131936, 576601525233911808, 630653517929383936, 576603929341995008, 604190471585269794, 576625850856126656, 630657915967113315, 576610285893191808, 576605923280160768, 612639119419377664, 576601524160432320, 612643517466150976, 630653519003125952, 10135435632318464, 9570149778726948, 9009536253952033, 9853892481384480, 9572623679881248, 9009398815006756, 9009398865334305, 9433846903210018, 630653517929383936, 576614720447449216, 630644719679965248, 10555348142786688, 594624721984161920, 576610322400938176, 594629118956931200, 621918995410323456, 9009467567900672, 9009398815006752, 9009398865334305, 594624721984161920, 612630321178871872, 640223668211288192, 630655854391736448, 162763733469411, 9572486240935971, 576625679634931746, 9572554398239074, 9572486240935970, 149534160605219, 576614718299441152, 576601526307391488, 576605924354164736, 612639119420164096, 140771857270848, 576601524160432128, 612643517465888832, 576601524160432256, 594615922669914240, 612630321178871872, 630653517929383936, 612643480959191104, 576601524160432256, 576601527381657792, 612639120484731008, 576601526307391616, 612630323327141888, 604186075099302080, 9009535717089280, 9009467568029731, 9572486240940064, 9009536253952032, 10416842434805792, 9009398278127648, 9009467568033827, 9572486240940064, 9009604990210081, 9853892481392672, 9290873825263648, 9009398831783936, 9009536253952033, 9853892481384480, 9570149761941536, 9009398814998561, 9572348768428065, 9009398865334305, 9290942544740387, 9163330442887205, 576605922206416896, 630644719689140288, 576601526307915904, 576601524160432128, 594633515929438272, 576601489800693888, 576601524160432128, 576601527381133376, 576601524160694336, 612639118346160128, 594629116809447616, 594620325011654720, 576610321327982912, 9854029936986146, 9570149761945634, 9009398814998561, 9009398815006752, 9009398865334305, 9009467567898657, 9572348768419872, 9290942511185954, 9291079950139429, 639794821623599137, 630653517929644065, 594637918270916608, 612634723521136704, 2336471001152, 9009604973428770, 9009398848552992, 9009467568033824, 9572486240940064, 2199560269857, 9009467534479392, 9572554943627297, 9009398815006754, 9290873791713314, 9572348768419873, 10416842418028577, 640357840330043427, 648667916439388197, 666691108893362432, 676243668063226048, 9572554977189888, 9290873808490528, 630506253692567587, 612630324400621696, 149573318215808]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_44 : LowU true 4027576335 tabT 6 :=
  prove_lowU_T true true 4027576335 tabT 3221585935 rf_f_44_pts rf_f_44_mpts rf_f_44_Z rf_f_44_L 5 rf_f_44_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_45_pts : List Nat := [5, 10, 11, 14, 17, 21]
def rf_f_45_Z : List Nat := []
def rf_f_45_L : List Nat := []
def rf_f_45_mpts : List Nat := [32, 1024, 2048, 16384, 131072, 2097152]
def rf_f_45_tr : List Nat := [9009673164703808, 9853823778684962, 10135367441330208, 9009467534487585, 9572348785197090, 9009604973436960, 9009673692905507, 576619082590322720, 576601524151519296, 576460786671814720, 594615922669389824, 576614718291052544, 576601524160956416, 576601528454875392, 594615922669389888, 594615925882226688, 594615922669389824, 576601524160956416, 576614718299701248, 576601524159907904, 140771857532928, 576601525233649664, 648659119271577600, 594475185181034496, 576605922206418944, 648659118197835776, 576619116345952256, 9288713498527744, 9572348801974304, 9009604973441056, 9009467568029696, 9009536253952032, 9009398814998528, 9009673692905507, 9572348835528736, 9009604973436960, 9009673692905507, 630662278068437024, 576610320253192192, 140776151451712, 576601525233649856, 576601524160169984, 576619116345952320, 576614683939702784, 594615922669389888, 576605922206418944, 576601524151519232, 576601528454875392, 594615922669389888, 576601528454875136, 576601490345429184, 594615923743131712, 576601525233911808, 576614718299441152, 140772930226176, 9009398815002659, 9290873858818080, 9009536253968416, 9290873791709217, 9154534391808032, 585470324007634976, 585470258509250592, 9431610752630784, 657809323212146976, 9154533821382689, 585470255288162336, 576601527381131296, 576614718299441152, 140772930226176, 9572348768419873, 9007199254876193, 9290942511185953, 9009467534475296, 9009535725469728, 9288674802008096, 9009398814998560, 9290873791709217, 576614683931443232, 630644719688353792, 576614718299441152, 2199032823840, 9009467534475297, 9290873791709217, 10012359636680736, 2199576905760, 9290873791709219, 585470188699385888, 639654084161179681, 9009467534479360, 9288674768453665, 9291079950139424, 9290873791713313, 9009467551252512, 9009398831775776, 2199560257572, 9853823745130529, 9009398815002656, 9290873791709219, 9009604973428768, 9853823745146912, 9009398831775744, 9009604973428768, 9853823761907744, 9009398865330208, 9009398815002657, 9009673692905505, 576605888400457764, 576605922206943424, 666673517781059584, 576601529528616960, 594629082449184832, 576601524159907840, 576619116345952512, 576623514393774080, 576601490378983488, 594615923743131712, 576601525233911808, 576614718299441152, 140772930226176, 9290873791709217, 9853823744999456, 9009398814998560, 9290873791709219, 9150136345563168, 657527916955043936, 9009467005992992, 9290873791709220, 9009467534483488, 9572348785197088, 658653919941099552, 9009398831644672, 10135298738618400, 9290942527971360, 585470151135203360, 9431611323064352, 639513518445566241, 9444874164240416, 9291079421921312, 10135298721845280, 9572417487912992, 9290873791713312, 9290873791709217, 10135298788950048, 576601525225404448, 648676710383880384, 576605922206418944, 140772930226176, 594615922669389888, 576601524151519232, 648659122492803328, 152041850669056, 9290873808486433, 9009398831644704, 9009467534344224, 9009467551252512, 9290873791713312, 9009673692905505, 9009466997604384, 9572348785197088, 9009467534475296, 9009398848552992, 10135298721845280, 10135298721841184, 9009467534475298, 9009398831779872, 9431611280085028, 576601526307391552, 594615922669389888, 648659118198884352, 594615922661001216, 576605922206418944, 576601528454873088, 594615925882226688, 576605922206418944, 576601524151519232, 630644720753707008, 576601524160169984, 648659122492803072, 9291010702460992, 9570149745168416, 2336999211040, 9009398814998561, 9009398815002656, 537002017, 9009398814998561, 9572348835528737, 9290873808490529, 9290873791709217, 9009398831775776, 10135298721845281, 594477522171854885, 576601525233649664, 576601524160167936, 576601524160956416, 576601525233649664, 576605887846942720, 594615922669389824, 576605922206418944, 576601524151519232, 576601525233649664, 576605922207203328, 576601525233649664, 630503982199998720, 576601524160169984, 576619116345952320, 34368129024, 576601524160169984, 576601529528617024, 9288709170006272, 9009467551268900, 9291148669632544, 9853823745130530, 9290873858818080, 594620323928872992, 594615922669652160, 576610320253192192, 576614718299441408, 147507438946496, 9009398831644705, 9009467534487584, 9009398831775778, 9009398815002656, 9009673692905505, 9009398814867488, 9009398831788065, 9009467534479392, 9009398815002656, 9009673692905505, 9853823745134624, 9291079950151712, 10135298721845280, 630506181751869472, 576605925427906624, 576610320253716480, 576605922206416896, 576601525233649664, 140771856484608, 576601527381133312, 648659118198097920, 576619116345952256, 9288709186783232, 9009398815002624, 9572348785197091, 9009398815002656, 9290873791709217, 9009398278127648, 9009398815002624, 9009398831775779, 9009398831779872, 9853892464607266, 9009467601584160, 9851624721879073, 9009398815002656, 9290942511185953, 9009398882107424, 9290873841909792, 9009536253952032, 9009398865330208, 9290873791709220, 537002019, 9009398815002656, 9009467534479392, 594620322855131168, 576601524160170112, 576610320252930304, 604471948122523648, 9291148736729088, 9009536253960224, 537010208, 9009398815002656, 9290873808486433, 9150136303357984, 594624719836416128, 594615888301262848, 576605922206418944, 140771857532928, 576601526307391552, 648659118198097920, 648659118197835776, 585608726635874304, 9572417504681984, 2199577038880, 9009398848552993, 10135573599756320, 160804112564260, 9154534375030784, 585470255288158240, 9431611296845856, 585470151118422048, 9150136320135201, 594615922669389888, 576601524151519232, 9007233623132224, 9291011247439905, 9290873791713313, 9290873791709217, 9290976870924320, 576601524160167936, 576605923280160768, 9290873263226913, 9291148669616161, 9009467534475296, 9009467568033825, 9431611288977408, 9009433174743201, 576601526307391552, 158364043053056, 9009467568033825, 2199560261666, 630649117735127040, 594615922669389888, 594615922669389824, 576605922206418944, 594615922670438400, 594615922661001280, 576605922206418944, 576601525234698240, 594615922669390080, 576605922206419136, 576605923280160768, 594624719836413952, 576601525234173952, 9147971111225600, 9009398848424000, 9009398278135840, 9290873791709217, 149570633861216, 9009398815006753, 9572348835528736, 9009398815014944, 576608121230327841, 622209269164410914, 9007237917968384, 9009398815002656, 576460752840425505, 594615922669389888, 9572416959285248, 9572486207377442, 657527745223458848, 594629120030408736, 140775078496256, 576601525233647616, 576601524160169984]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_45 : LowU true 3425946675 tabT 6 :=
  prove_lowU_T true true 3425946675 tabT 3423698963 rf_f_45_pts rf_f_45_mpts rf_f_45_Z rf_f_45_L 5 rf_f_45_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_46_pts : List Nat := [1, 3, 27]
def rf_f_46_Z : List Nat := []
def rf_f_46_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_46 : LowU true 168430090 tabT 4 :=
  prove_lowU true false 168430090 tabT 34212352 rf_f_46_pts rf_f_46_Z rf_f_46_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_47_pts : List Nat := [1, 3, 15, 27, 31]
def rf_f_47_Z : List Nat := [2290649224, 168430090, 43690]
def rf_f_47_L : List Nat := [4, 4, 4]
def rf_f_47_mpts : List Nat := [2, 8, 32768, 134217728, 2147483648]
def rf_f_47_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_47 : LowU true 2863311530 tabT 5 :=
  prove_lowU_T true false 2863311530 tabT 581577376 rf_f_47_pts rf_f_47_mpts rf_f_47_Z rf_f_47_L 4 rf_f_47_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_48_pts : List Nat := [4, 6, 15]
def rf_f_48_Z : List Nat := []
def rf_f_48_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_48 : LowU true 61680 tabT 4 :=
  prove_lowU true false 61680 tabT 28832 rf_f_48_pts rf_f_48_Z rf_f_48_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_49_pts : List Nat := [20, 22, 30, 31]
def rf_f_49_Z : List Nat := []
def rf_f_49_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_49 : LowU true 4042260480 tabT 3 :=
  prove_lowU true false 4042260480 tabT 815792128 rf_f_49_pts rf_f_49_Z rf_f_49_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_50_pts : List Nat := [4, 6, 15, 20, 22, 30, 31]
def rf_f_50_Z : List Nat := [3233857728, 61680, 4042260480]
def rf_f_50_L : List Nat := [4, 4, 3]
def rf_f_50_mpts : List Nat := [16, 64, 32768, 1048576, 4194304, 1073741824, 2147483648]
def rf_f_50_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_50 : LowU true 4042322160 tabT 5 :=
  prove_lowU_T true false 4042322160 tabT 815820960 rf_f_50_pts rf_f_50_mpts rf_f_50_Z rf_f_50_L 4 rf_f_50_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_51_pts : List Nat := [16, 18, 26, 27]
def rf_f_51_Z : List Nat := []
def rf_f_51_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_51 : LowU true 252641280 tabT 3 :=
  prove_lowU true false 252641280 tabT 50987008 rf_f_51_pts rf_f_51_Z rf_f_51_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_52_pts : List Nat := [0, 1, 2, 3, 16, 18, 26, 27]
def rf_f_52_Z : List Nat := [168430090, 202116108, 252641280]
def rf_f_52_L : List Nat := [4, 4, 3]
def rf_f_52_mpts : List Nat := [1, 2, 4, 8, 65536, 262144, 67108864, 134217728]
def rf_f_52_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_52 : LowU true 252645135 tabT 5 :=
  prove_lowU_T true false 252645135 tabT 50990848 rf_f_52_pts rf_f_52_mpts rf_f_52_Z rf_f_52_L 4 rf_f_52_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_53_pts : List Nat := [0, 1, 2, 3, 4, 6, 15]
def rf_f_53_Z : List Nat := [43690, 52428, 61680]
def rf_f_53_L : List Nat := [4, 4, 4]
def rf_f_53_mpts : List Nat := [1, 2, 4, 8, 16, 64, 32768]
def rf_f_53_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_53 : LowU true 65535 tabT 5 :=
  prove_lowU_T true false 65535 tabT 32672 rf_f_53_pts rf_f_53_mpts rf_f_53_Z rf_f_53_L 4 rf_f_53_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_54_pts : List Nat := [0, 3, 4, 15, 16, 20, 27, 31]
def rf_f_54_Z : List Nat := [2290649224]
def rf_f_54_L : List Nat := [4]
def rf_f_54_mpts : List Nat := [1, 8, 16, 32768, 65536, 1048576, 134217728, 2147483648]
def rf_f_54_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_54 : LowU true 2576980377 tabT 5 :=
  prove_lowU_T true false 2576980377 tabT 294132096 rf_f_54_pts rf_f_54_mpts rf_f_54_Z rf_f_54_L 4 rf_f_54_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_55_pts : List Nat := [1, 3, 4, 6, 20, 22, 27, 30]
def rf_f_55_Z : List Nat := [168430090]
def rf_f_55_L : List Nat := [4]
def rf_f_55_mpts : List Nat := [2, 8, 16, 64, 1048576, 4194304, 134217728, 1073741824]
def rf_f_55_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_55 : LowU true 1515870810 tabT 5 :=
  prove_lowU_T true false 1515870810 tabT 302668288 rf_f_55_pts rf_f_55_mpts rf_f_55_Z rf_f_55_L 4 rf_f_55_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, trivial⟩
    (by decide +kernel)
def rf_f_56_pts : List Nat := [4, 6, 15, 16, 18, 26, 27]
def rf_f_56_Z : List Nat := [61680, 252641280]
def rf_f_56_L : List Nat := [4, 3]
def rf_f_56_mpts : List Nat := [16, 64, 32768, 65536, 262144, 67108864, 134217728]
def rf_f_56_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_56 : LowU true 252702960 tabT 5 :=
  prove_lowU_T true false 252702960 tabT 51015840 rf_f_56_pts rf_f_56_mpts rf_f_56_Z rf_f_56_L 4 rf_f_56_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_57_pts : List Nat := [0, 1, 2, 3, 20, 22, 30, 31]
def rf_f_57_Z : List Nat := [4042260480]
def rf_f_57_L : List Nat := [3]
def rf_f_57_mpts : List Nat := [1, 2, 4, 8, 1048576, 4194304, 1073741824, 2147483648]
def rf_f_57_tr : List Nat := [684969357453164545, 630930559971233793, 594897364989665281, 594479583228225664, 9009467534499841, 10698523653832736, 18155171003500580, 9290873808359424, 10698523553169440, 4433489063972, 10135642319224833, 576603998061477924, 9291285596733504, 576604033016545316, 694838614702688356, 174036379916544]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_57 : LowU true 4042264335 tabT 5 :=
  prove_lowU_T true false 4042264335 tabT 815795968 rf_f_57_pts rf_f_57_mpts rf_f_57_Z rf_f_57_L 4 rf_f_57_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩
    (by decide +kernel)
def rf_f_58_pts : List Nat := [5, 8, 9, 12, 13, 19, 23]
def rf_f_58_Z : List Nat := []
def rf_f_58_L : List Nat := []
def rf_f_58_mpts : List Nat := [32, 256, 512, 4096, 8192, 524288, 8388608]
def rf_f_58_tr : List Nat := [576625783209351232, 153967623407973, 9290873791713313, 9009398814867488, 9009467534487584, 594622519740071969, 9009398831788032, 9009742412382241, 9290873808486434, 639651920545452064, 594622519739832320, 145172587350117, 9290873875595297, 10698248675282976, 603623125673971744, 2199576905792, 10416773698555936, 603484618347384864, 9007234697529344, 9009467534495776, 603623124600225829, 9009398831646784, 10416773698555936, 585608726099003488, 594615926956120384, 576605922207991808, 576605888383551488, 612630322252613760, 143314478434304]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_58 : LowU true 3435934515 tabT 5 :=
  prove_lowU_T true true 3435934515 tabT 3427008531 rf_f_58_pts rf_f_58_mpts rf_f_58_Z rf_f_58_L 4 rf_f_58_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_59_pts : List Nat := [1, 3, 26, 30]
def rf_f_59_Z : List Nat := []
def rf_f_59_L : List Nat := []
def rf_f_59_mpts : List Nat := [2, 8, 67108864, 1073741824]
def rf_f_59_tr : List Nat := [576603723183827072, 149570633861154, 9009398815006752, 9572348768419873, 9009467568037888, 576603723184078880, 9009398815006720, 9290873791709184, 9290873791709217, 639651919471706144, 9007233623271488, 9572348768419874, 9009536287506464, 576603860622254112, 9009398848552960, 9009535717081120, 612636884467851296, 9009398815006720, 9009398815002656, 576617020963946530, 9009398286387232, 9009398848552960, 9009398831779872, 604190473682159648, 9009398848423936, 9009398848552994, 140772426909730, 9009398848421920, 594622485958369312, 586453148915206243, 8792064]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_59 : LowU true 1437226410 tabT 5 :=
  prove_lowU_T true false 1437226410 tabT 296375712 rf_f_59_pts rf_f_59_mpts rf_f_59_Z rf_f_59_L 4 rf_f_59_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_60_pts : List Nat := [0, 2, 15, 16, 18, 26, 31]
def rf_f_60_Z : List Nat := []
def rf_f_60_L : List Nat := []
def rf_f_60_mpts : List Nat := [1, 4, 32768, 65536, 262144, 67108864, 2147483648]
def rf_f_60_tr : List Nat := [576462985696262272, 594615922669389952, 576460786671552512, 666682314947823936, 576601524160170112, 612630321170626560, 666682314948347904, 576601524160432256, 594642310948456512, 675680715962058752, 576601526299146432, 612489585838000128, 612630321179396416, 612630321178871872, 675680718110066880, 576462985696262144, 576610320253716480, 576601525233649664, 612652313559697408, 576601524160170304, 612491922301671552, 576605922206418944, 576601526307391488, 576601524160170368, 666677914753829120, 576605922198182208, 594615923743131712, 576601524160432256, 594620320715900992, 676252462008502272, 576603723183827072, 604190472608417826, 10416911170930688, 9009398848552994, 140772426909730, 9009536337846306, 594622485941604384, 586171673988827234, 8804352]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_60 : LowU true 2779096485 tabT 5 :=
  prove_lowU_T true false 2779096485 tabT 564143520 rf_f_60_pts rf_f_60_mpts rf_f_60_Z rf_f_60_L 4 rf_f_60_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_61_pts : List Nat := [15, 16, 18, 20, 22]
def rf_f_61_Z : List Nat := []
def rf_f_61_L : List Nat := []
def rf_f_61_mpts : List Nat := [32768, 65536, 262144, 1048576, 4194304]
def rf_f_61_tr : List Nat := [2199576905728, 9007199791743008, 9009467534475296, 9009398831775776, 603623122452742177, 9009398814869568, 9290873791709184, 9009467534479392, 9009398831775777, 585608725017002017, 2199576905728, 9007199791743008, 9009467534475296, 576603689352040480, 9009398286649440, 9009398814867488, 9290873808486433, 603484549644681248, 576603791902771200, 585608725042301024, 576601489800300544, 576605923280553984, 9433844671318048, 143039590959104, 9009398831775776, 9009467534479392, 576601490328780833, 594615922669389888, 576605922206681088, 576601490337040384, 612630286819133568, 576605922206418944, 9009398286387200, 9290873254838307, 9009604973428768, 9433844671318048, 576601525233649664, 140771856746560, 9147971111225344, 576601489800169472, 576605922206416896, 585890198391359552, 576463055488157696, 140771856746496, 9147971111225344, 576601489800169472, 576605922206416896, 2081]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_61 : LowU true 16776960 tabT 5 :=
  prove_lowU_T true false 16776960 tabT 11173632 rf_f_61_pts rf_f_61_mpts rf_f_61_Z rf_f_61_L 4 rf_f_61_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_62_pts : List Nat := [1, 2, 6, 18, 22, 26, 30]
def rf_f_62_Z : List Nat := []
def rf_f_62_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_62 : LowU true 1717986918 tabT 4 :=
  prove_lowU true false 1717986918 tabT 572679712 rf_f_62_pts rf_f_62_Z rf_f_62_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_63_pts : List Nat := [4, 6, 20, 22, 26, 27]
def rf_f_63_Z : List Nat := []
def rf_f_63_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_63 : LowU true 267390960 tabT 4 :=
  prove_lowU true false 267390960 tabT 60821408 rf_f_63_pts rf_f_63_Z rf_f_63_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_64_pts : List Nat := [0, 1, 2, 3, 4, 6, 15, 16, 18, 20, 22, 26, 27, 30, 31]
def rf_f_64_Z : List Nat := [3435982028, 3452751052, 3469528268, 3435973836, 3284386755, 1431677610, 1010580540, 859032780, 4027576335, 3425946675, 2863311530, 4042322160, 252645135, 65535, 2576980377, 1515870810, 252702960, 4042264335, 3435934515, 1437226410, 2779096485, 16776960, 1717986918, 267390960]
def rf_f_64_L : List Nat := [7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4]
def rf_f_64_mpts : List Nat := [1, 2, 4, 8, 16, 64, 32768, 65536, 262144, 1048576, 4194304, 67108864, 134217728, 1073741824, 2147483648]
def rf_f_64_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_64 : LowU true 4294967295 tabT 7 :=
  prove_lowU_T true false 4294967295 tabT 866811808 rf_f_64_pts rf_f_64_mpts rf_f_64_Z rf_f_64_L 6 rf_f_64_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_38⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_43⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_44⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_45⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_52⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_54⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_56⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_57⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_58⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_63⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_65_pts : List Nat := [0, 1, 2, 3, 4, 6, 15, 16, 18, 20, 22, 26, 27, 30, 31, 40]
def rf_f_65_Z : List Nat := [4294967295]
def rf_f_65_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_65 : LowU true 1103806595071 tabT 8 :=
  prove_lowU true false 1103806595071 tabT 866811808 rf_f_65_pts rf_f_65_Z rf_f_65_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, trivial⟩
    (by decide +kernel)
def rf_f_66_pts : List Nat := [0, 1, 2, 3, 4, 6, 15, 16, 18, 20, 22, 26, 27, 30, 31, 41]
def rf_f_66_Z : List Nat := [4294967295]
def rf_f_66_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_66 : LowU true 2203318222847 tabT 8 :=
  prove_lowU true false 2203318222847 tabT 866811808 rf_f_66_pts rf_f_66_Z rf_f_66_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, trivial⟩
    (by decide +kernel)
def rf_f_67_pts : List Nat := [0, 1, 2, 3, 4, 6, 15, 16, 18, 20, 22, 26, 27, 30, 31, 42]
def rf_f_67_Z : List Nat := [4294967295]
def rf_f_67_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_67 : LowU true 4402341478399 tabT 8 :=
  prove_lowU true false 4402341478399 tabT 866811808 rf_f_67_pts rf_f_67_Z rf_f_67_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, trivial⟩
    (by decide +kernel)
def rf_f_68_pts : List Nat := [0, 1, 2, 3, 4, 6, 15, 16, 18, 20, 22, 26, 27, 30, 31, 43]
def rf_f_68_Z : List Nat := [4294967295]
def rf_f_68_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_68 : LowU true 8800387989503 tabT 8 :=
  prove_lowU true false 8800387989503 tabT 866811808 rf_f_68_pts rf_f_68_Z rf_f_68_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, trivial⟩
    (by decide +kernel)
def rf_f_69_pts : List Nat := [5, 7, 9, 11, 13, 44]
def rf_f_69_Z : List Nat := [43690]
def rf_f_69_L : List Nat := [4]
def rf_f_69_mpts : List Nat := [32, 128, 512, 2048, 8192, 17592186044416]
def rf_f_69_tr : List Nat := [576882965867927680, 612494050473279553, 18441113174284417, 604471911631558656, 18445407067963392, 576605888929202177, 9851624210040832, 9009398898888737, 612496284401684515, 426610521016320, 576610320253190240, 630644719688878144, 158365116270592, 594620287958390848, 576610321326934208, 594624718762412032, 648524943437332480, 630644719689664576, 576601529528879168, 576610322401724608, 27021667557443744, 9009467023163457, 576610287562653728, 576614720447449216, 27021701925570560, 612639118345635968, 576601527381919872, 666532783514191872, 648667914282860545, 666539616823672832, 27584584820984128, 10135298738493440, 9851727264493568, 9572486207381536, 9009398814998560, 612496146392301602, 9009536253952001, 9009398848561184, 9572623646326821, 10416979907321890, 576463054942904354, 666677916893323265, 158367263754240, 612634686467872832, 576601524159907840, 426610521016384, 576601529528877152, 576605922206418944, 604753420951226368, 9570252287774720, 2199577034785, 9009398303686752, 10416773732106275, 9291148703170594, 9572417487896609, 27028194859948224, 431010168702976, 9009536337838114, 612630288454916096, 576601524159908160, 576617195422877888, 9007302334369792, 149568553486370, 10416910625669218, 630506322412044320, 576460788811038721, 666682312792350721, 630644719688353792, 576601524160170240, 630644719689140288, 27021634883815680, 9290873808361536, 576467555531755552, 9009536253964289, 9572348768432160, 9290873791713312, 27584650822025248, 576467555540533346, 9009398865330177, 576467349399142434, 576601524161218688, 586734627617245184, 431010168703296, 675542143699394592, 27021632133810304, 9431954961209600, 576610287528974336, 576601524161218880, 604749026126202880, 9288779458543616, 2199577042978, 10416841906192481, 10135298721841184, 426714664665121, 612637194192289888, 9007302334369792, 140774607947938, 9009535742640224, 145171505356837, 10416841906192481, 426611048579104, 576623514392723552, 27021701917313280, 576605924354426944, 594481747908100096, 594633514856744960, 27021632736332032, 9854029920213184, 576467418092802081, 9009398848557057, 594901761878265889, 604753387120361473, 422214109235520, 676105093619261472, 27021632133810176, 576608431079692544, 9288777311064064, 594477419092639778, 612634720291127297, 426611074664512, 594637918270914656, 9439232]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_69 : LowU true 93823560624810 tabT 6 :=
  prove_lowU_T true true 93823560624810 tabT 76231374569482 rf_f_69_pts rf_f_69_mpts rf_f_69_Z rf_f_69_L 5 rf_f_69_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, trivial⟩
    (by decide +kernel)
def rf_f_70_pts : List Nat := [7, 10, 11, 14, 37, 44, 45]
def rf_f_70_Z : List Nat := [52428]
def rf_f_70_L : List Nat := [4]
def rf_f_70_mpts : List Nat := [128, 1024, 2048, 16384, 137438953472, 17592186044416, 35184372088832]
def rf_f_70_tr : List Nat := [444203796797504, 9440476201615361, 585470599976065056, 9431611306020898, 585470531223038177, 576610286975713280, 576614718299439104, 576463125281245376, 576614718300227584, 576605922207729664, 576605888434669920, 576601529528614912, 675680715962059072, 18298106879031488, 10417117295810624, 9009398898884640, 576463295469453347, 576614721520666688, 585470528546932928, 576614718291181605, 576614718300227648, 28717044711426368, 27021668111486977, 288142393348194, 104153090208, 285976102703201, 594481748436451360, 630644719688353920, 594615928038098944, 2199560261633, 9290873280135264, 9290873791709217, 9009398898884640, 426612122189856, 9009398848552992, 10416773698564128, 9009536270729248, 9009398865330208, 9431611296841765, 576605889465686400, 576605922206681088, 422212473456768, 576605922207203425, 576601525233649856, 576614718300227584, 6665798035520, 27021667574487040, 576605922206681088, 9009467534350336, 9009742412382241, 576614718299439200, 576605925427644608, 576623514392463424, 28710482529486912, 9009398831650880, 2199593812003, 9009398303424608, 9009742412382241, 648524943411249184, 9009467534475265, 9009398815019040, 9007303408091136, 9009467534487584, 426611057754144, 576601490882695168, 285976110827584, 594481748453228576, 594637912901945536, 2199576909824, 9009398303424608, 9290942511185953, 9009398898884640, 426612122189856, 9009398848552992, 10416773698564128, 9853892464607264, 9009467618361376, 27303177967769632, 666673516707317824, 576601526307391488, 147576159209600, 285976102436961, 288210022436896, 576605922206416992, 9009398303164608, 612630288421486629, 612630321179396096, 576601525234960384, 426612155746336, 9009742496268321, 9853823745151008, 27303177967765536, 666673517781321728, 576467624276262912, 666695506940659712, 27021637501061120, 639511251264995430, 9444874164240416, 422213002070048, 576614718299439204, 435408231991616, 675542143682621472, 9007303408115712, 2543157645345, 9853823234080865, 9009398814998561, 27584651870754848, 576601526307915776, 576467418117832704, 576601524160169984, 648525013741209600, 576614718299701249, 576601490890948673, 630657913827887168, 9163329931839488, 585470394908162080, 27303175820300320, 576601525233649664, 9007303408091136, 142937048616992, 630644720753705057, 27021701917448192, 576605922206416961, 576601525233911808, 630644686419134656, 140777225193664]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_70 : LowU true 56294136401100 tabT 6 :=
  prove_lowU_T true true 56294136401100 tabT 3380139294796 rf_f_70_pts rf_f_70_mpts rf_f_70_Z rf_f_70_L 5 rf_f_70_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_71_pts : List Nat := [7, 8, 11, 12, 39, 44]
def rf_f_71_Z : List Nat := [150117696964744]
def rf_f_71_L : List Nat := [4]
def rf_f_71_mpts : List Nat := [128, 256, 2048, 4096, 549755813888, 17592186044416]
def rf_f_71_tr : List Nat := [9007199263541312, 594481885858631712, 9572348768294912, 666537249206173792, 9009536253827072, 435440964730914, 9009604990222369, 426644871708705, 576467349943746594, 422252193781952, 576601490328651808, 9288779466541120, 576610320252928096, 10414644518846465, 9290873808355424, 422247898939424, 576467349994078240, 422252193782080, 621780526193313952, 27162336871710753, 165132919781440, 27023866043961376, 576614685030221888, 9453670257262593, 594481954041104416, 18436610974816256, 18302849587218432, 9290873791580480, 27023866043977760, 1099038721, 27023797341257761, 9009398303164480, 18458635567235109, 9290873279875392, 576467349977301024, 9009398881982720, 426644871708705, 576467349994078245, 422252193782080, 576605888375163168, 9288777319057472, 576623514392461408, 10414644552400897, 9009398814867552, 426644871708705, 576467349926969379, 422252193781824, 594481885875275808, 9853823745005568, 630508452187209824, 585470256361773056, 2199032307745, 9572417487896609, 27021704073052256, 576460753402333248, 27162336922173505, 142937057525761, 27584548254646304, 630644686419132416, 27023796796530689, 576623481124030464, 27162336871710721, 162728811837632, 9009604973432864, 585468021888397344, 9009398831644737, 576614685575610402, 10135298721841153, 9570256590733408, 630644686930976800, 585468054647078977, 576601524151517217, 27305271789357120, 422247906937024, 27024140402036768, 422247906937024, 648659122484809760, 27024071691601920, 422247906936832, 27024140402036768, 594622519730915328, 594615923743129633, 630510614157989888, 9007302342608896, 576467349960396897, 9288779466801184, 576614718299439200, 9851694565425153, 140773484134496, 9007302333956193, 594615889912016928, 576460855391813697, 576601524160167936, 27305271789357120, 288072600131584, 283742736613376, 9009398831775776, 27021668094447648, 586453115075690497, 576608328462239744, 639792725679413280, 576460752890630209, 576465253437802496, 594615923734745184, 103087867904, 576467349910192161, 426611602098240, 9009398831779872, 27021668094447648, 2474438039552, 27024003482910753, 576614685030483968, 9007305563570241, 594615889912008737, 585468054647078977, 576460786671812641, 576601524160167936, 27305271789357120, 288072600131584, 27305271781359616, 648659119271577600, 9007306637314048, 27021597790437473, 594615922669389888, 27021705138673664, 604753387187208193, 9009467534344192, 422247898939425, 576467349926969376, 422250046298176, 27023797341257761, 576467486838360064, 9290942511061056, 666537247058690144, 603482384964261888, 603484721426464800, 27731951540633632, 603623122477776896, 18157369389619264, 27162336343492608, 576601489808963648, 9007302342346880, 594615922669912163, 9007269584830465, 6666326114401, 9009398814873600, 576465253429149793, 35987134528, 576467349926969376, 576605889499240512, 9007302333956161, 576605922206416896, 435408232120321, 27021597781393441, 9431611288977440, 576467384269936801, 9007269643812960, 594620320715900928, 9851694514962433, 9009467534344288, 18436646408421409, 145136633776320, 18302471109738528, 18302504915965952, 603623122477776896, 576603723183560768, 9290873791578112, 18438810014842912, 435440964734976, 9009398831644704, 27305272301191200, 594615889400168448, 9009398831644673, 27023866043957280, 576623481123506176, 9290873791709185, 28147601832411232, 9007269584834560, 27021668094447648, 576601489792047104, 9290873791584320, 585468021888401440, 576465220755783745, 9288674785101858, 9009604973428768, 426644871708705, 576467349926969376, 422252193781824, 9009398815002624, 576467487365922848, 9572417487771712, 666537249206173792, 27023866060609536, 576605922206416896, 288072600260609, 27021700843704417, 9007302342871104, 576467349993951331, 9290941974186080, 9290873791709216, 9288778392797280, 594615889912008736, 9288777319841857, 9290873791578145, 27023865507086368, 9290873280137216, 18436610974941216, 9009467022641216, 27584651878989920, 576605922206416896, 288072600131776, 630644686419132513, 145136097562625, 576601524159907904, 9007302342608896, 576605922206416993, 10414644485292033, 576601524151517280, 576601525233649728, 576601491402526721, 27305271789357120, 576605889449054209, 630510751596943360, 10414644485292033, 34904997984, 422247898947617, 576467349960523808, 422250046298304, 9007199254876193, 594615889912008736, 18436646408433665, 576467418117832704, 576460753947596992, 27021700852090880, 18436612585164865, 576605922206416896, 9288780540282880, 594479652475506784, 576463294941106275, 594615923743129636, 9009398278000705, 9009398815002657, 594622519731159073, 594615888846522468, 594637912901945408, 576605922206418944, 576601490891472961, 604471946511386659, 585468021376681984, 4161]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_71 : LowU true 168882409085337 tabT 6 :=
  prove_lowU_T true true 168882409085337 tabT 150740467220505 rf_f_71_pts rf_f_71_mpts rf_f_71_Z rf_f_71_L 5 rf_f_71_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩
    (by decide +kernel)
def rf_f_72_pts : List Nat := [15, 41, 43, 47]
def rf_f_72_Z : List Nat := []
def rf_f_72_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_72 : LowU true 186916976765440 tabT 3 :=
  prove_lowU true false 186916976765440 tabT 35184372099584 rf_f_72_pts rf_f_72_Z rf_f_72_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_73_pts : List Nat := [1, 3, 15, 33, 35, 41, 43, 47]
def rf_f_73_Z : List Nat := [150117696964744, 43690, 186916976765440]
def rf_f_73_L : List Nat := [4, 4, 3]
def rf_f_73_mpts : List Nat := [2, 8, 32768, 8589934592, 34359738368, 2199023255552, 8796093022208, 140737488355328]
def rf_f_73_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_73 : LowU true 187647121205930 tabT 5 :=
  prove_lowU_T true false 187647121205930 tabT 35871566867104 rf_f_73_pts rf_f_73_mpts rf_f_73_Z rf_f_73_L 4 rf_f_73_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_74_pts : List Nat := [7, 8, 9, 14, 39]
def rf_f_74_Z : List Nat := [211930866303168]
def rf_f_74_L : List Nat := [4]
def rf_f_74_mpts : List Nat := [128, 256, 512, 16384, 549755813888]
def rf_f_74_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_74 : LowU true 215242286089155 tabT 5 :=
  prove_lowU_T true true 215242286089155 tabT 214692530257987 rf_f_74_pts rf_f_74_mpts rf_f_74_Z rf_f_74_L 4 rf_f_74_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, trivial⟩
    (by decide +kernel)
def rf_f_75_pts : List Nat := [36, 38, 46, 47]
def rf_f_75_Z : List Nat := []
def rf_f_75_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_75 : LowU true 264913582817280 tabT 3 :=
  prove_lowU true false 264913582817280 tabT 53463752900608 rf_f_75_pts rf_f_75_Z rf_f_75_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_76_pts : List Nat := [4, 6, 15, 36, 38, 46, 47]
def rf_f_76_Z : List Nat := [211930866303168, 61680, 264913582817280]
def rf_f_76_L : List Nat := [4, 4, 3]
def rf_f_76_mpts : List Nat := [16, 64, 32768, 68719476736, 274877906944, 70368744177664, 140737488355328]
def rf_f_76_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_76 : LowU true 264913582878960 tabT 5 :=
  prove_lowU_T true false 264913582878960 tabT 53463752929440 rf_f_76_pts rf_f_76_mpts rf_f_76_Z rf_f_76_L 4 rf_f_76_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_77_pts : List Nat := [5, 7, 12, 13, 14]
def rf_f_77_Z : List Nat := [61680]
def rf_f_77_L : List Nat := [4]
def rf_f_77_mpts : List Nat := [32, 128, 4096, 8192, 16384]
def rf_f_77_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_77 : LowU true 16557098987760 tabT 5 :=
  prove_lowU_T true true 16557098987760 tabT 16557098958928 rf_f_77_pts rf_f_77_mpts rf_f_77_Z rf_f_77_L 4 rf_f_77_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, trivial⟩
    (by decide +kernel)
def rf_f_78_pts : List Nat := [0, 1, 2, 3, 36, 38, 46, 47]
def rf_f_78_Z : List Nat := [264913582817280]
def rf_f_78_L : List Nat := [3]
def rf_f_78_mpts : List Nat := [1, 2, 4, 8, 68719476736, 274877906944, 70368744177664, 140737488355328]
def rf_f_78_tr : List Nat := [684969357453164545, 630930559971233793, 594897364989665281, 594479583228225664, 9009467534499841, 10698523653832736, 18155171003500580, 9290873808359424, 10698523553169440, 4433489063972, 10135642319224833, 576603998061477924, 9291285596733504, 576604033016545316, 694838614702688356, 174036379916544]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_78 : LowU true 264913582821135 tabT 5 :=
  prove_lowU_T true false 264913582821135 tabT 53463752904448 rf_f_78_pts rf_f_78_mpts rf_f_78_Z rf_f_78_L 4 rf_f_78_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, trivial⟩
    (by decide +kernel)
def rf_f_79_pts : List Nat := [5, 10, 11, 14, 37]
def rf_f_79_Z : List Nat := []
def rf_f_79_L : List Nat := []
def rf_f_79_mpts : List Nat := [32, 1024, 2048, 16384, 137438953472]
def rf_f_79_tr : List Nat := [576462985695217728, 576601525233649664, 576614718299703296, 594615924816873536, 576601489800169472, 594615922661148672, 576605922206681088, 576610320252930112, 576601527381133312, 603623121924128768, 594622519740090368, 622763424098551908, 576608397181716480, 603623122494556320, 576603723183564864, 604471946511386659, 142970879870976, 594622519730915328, 585890164568492132, 576608191023286272, 9290873791580192, 9009467534475296, 576605922206416928, 576601525233649664, 612630321170614272, 576610320252930048, 9009398286385152, 9853823745130531, 8388640]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_79 : LowU true 224519415450675 tabT 5 :=
  prove_lowU_T true true 224519415450675 tabT 224381976477715 rf_f_79_pts rf_f_79_mpts rf_f_79_Z rf_f_79_L 4 rf_f_79_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_80_pts : List Nat := [8, 10, 12, 14, 37, 39, 45]
def rf_f_80_Z : List Nat := []
def rf_f_80_L : List Nat := []
def rf_f_80_mpts : List Nat := [256, 1024, 4096, 16384, 137438953472, 549755813888, 35184372088832]
def rf_f_80_tr : List Nat := [648678909407287296, 640786615479830821, 9009467551123456, 9009398882107424, 9290873791709220, 576604033016545316, 9290873263360036, 10135298721841188, 9009398814998566, 640920996475453473, 9007233623287872, 10416911137505312, 10135573666856992, 576604135500173348, 9009398814998528, 9009673156034594, 576608431063056420, 587297573878892710, 576608533547206784, 9009398815002624, 576463226808721441, 9288709673478144, 10135298721841184, 677387159677853734, 9009398865201408, 9853823745138722, 162767022590245, 9009398848569376, 165202159083554]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_80 : LowU true 187647121184085 tabT 5 :=
  prove_lowU_T true true 187647121184085 tabT 151775554306133 rf_f_80_pts rf_f_80_mpts rf_f_80_Z rf_f_80_L 4 rf_f_80_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_81_pts : List Nat := [0, 2, 15, 32, 34, 40, 42, 47]
def rf_f_81_Z : List Nat := []
def rf_f_81_L : List Nat := []
def rf_f_81_mpts : List Nat := [1, 4, 32768, 4294967296, 17179869184, 1099511627776, 4398046511104, 140737488355328]
def rf_f_81_tr : List Nat := [702563775262652544, 594615922669389952, 576623514392463360, 666682314947823936, 576601524160170112, 612630321170643392, 666682314948347904, 576601524160432256, 594646711134062720, 675680715962058752, 612630323318110400, 612652313558910976, 612630321179396480, 612630321178871872, 675680719183808704, 576462985696262144, 576610320253714432, 576601525233649664, 612652313559697408, 576601524160170304, 666697845551298688, 622209273493457255, 576603860622247936, 140773500913824, 9009536337846306, 576603826790989858, 9572485678762018, 10416773698560037, 576608259742760994, 9572692399366144, 585470288557375522, 9570183576430592, 2199593840674, 35970482210]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_81 : LowU true 182128088229285 tabT 5 :=
  prove_lowU_T true false 182128088229285 tabT 35871566865824 rf_f_81_pts rf_f_81_mpts rf_f_81_Z rf_f_81_L 4 rf_f_81_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_82_pts : List Nat := [15, 32, 33, 34, 35, 36, 38]
def rf_f_82_Z : List Nat := []
def rf_f_82_L : List Nat := []
def rf_f_82_mpts : List Nat := [32768, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 274877906944]
def rf_f_82_tr : List Nat := [594622519739295744, 140772393355362, 9009398278127649, 9009398814867488, 2199560261664, 594622519739285536, 9572348768419840, 9009742412382240, 9009398831775777, 585608725017001984, 594622519739308032, 585608723951519845, 9290873791580288, 9007199791743008, 621498948221272097, 9007233623525376, 9009536253972512, 10416773698551808, 142970879868960, 594622519739291648, 585608723951519841, 576462985686554688, 9290873791580193, 9009742412382240, 576605922206416928, 576601489791780864, 576601524159907968, 576610320252928032, 140771857008640, 576601524160169984, 9009742412382208, 585470151202308096, 576463334661031936, 612630321179133952, 9147971111225344, 576601526307391488, 576623514392463488, 2085]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_82 : LowU true 1095216725760 tabT 5 :=
  prove_lowU_T true false 1095216725760 tabT 687194799872 rf_f_82_pts rf_f_82_mpts rf_f_82_Z rf_f_82_L 4 rf_f_82_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_83_pts : List Nat := [37, 39, 44, 45]
def rf_f_83_Z : List Nat := [264913582817280]
def rf_f_83_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_83 : LowU true 281470681743360 tabT 4 :=
  prove_lowU true true 281470681743360 tabT 228006928842752 rf_f_83_pts rf_f_83_Z rf_f_83_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, trivial⟩
    (by decide +kernel)
def rf_f_84_pts : List Nat := [2, 3, 6, 34, 35, 38, 40, 41]
def rf_f_84_Z : List Nat := []
def rf_f_84_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_84 : LowU true 56951266358220 tabT 4 :=
  prove_lowU true false 56951266358220 tabT 53326313960320 rf_f_84_pts rf_f_84_Z rf_f_84_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_85_pts : List Nat := [1, 3, 33, 35, 40, 42, 46]
def rf_f_85_Z : List Nat := []
def rf_f_85_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_85 : LowU true 94188632823210 tabT 4 :=
  prove_lowU true false 94188632823210 tabT 18279380833696 rf_f_85_pts rf_f_85_Z rf_f_85_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_86_pts : List Nat := [9, 11, 13, 45]
def rf_f_86_Z : List Nat := [186916976765440]
def rf_f_86_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_86 : LowU true 187282048985685 tabT 4 :=
  prove_lowU true true 187282048985685 tabT 152097676886101 rf_f_86_pts rf_f_86_Z rf_f_86_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, trivial⟩
    (by decide +kernel)
def rf_f_87_pts : List Nat := [5, 8, 9, 12, 13, 39]
def rf_f_87_Z : List Nat := []
def rf_f_87_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_87 : LowU true 225176545407795 tabT 4 :=
  prove_lowU true true 225176545407795 tabT 224626789580819 rf_f_87_pts rf_f_87_Z rf_f_87_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_88_pts : List Nat := [0, 1, 4, 32, 33, 36, 40, 41]
def rf_f_88_Z : List Nat := []
def rf_f_88_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_88 : LowU true 56294136361779 tabT 4 :=
  prove_lowU true false 56294136361779 tabT 52913997099808 rf_f_88_pts rf_f_88_Z rf_f_88_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_89_pts : List Nat := [15, 40, 41, 42, 43, 46, 47]
def rf_f_89_Z : List Nat := [186916976765440]
def rf_f_89_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_89 : LowU true 280375465148160 tabT 4 :=
  prove_lowU true false 280375465148160 tabT 52776558165760 rf_f_89_pts rf_f_89_Z rf_f_89_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, trivial⟩
    (by decide +kernel)
def rf_f_90_pts : List Nat := [2, 3, 4, 34, 35, 36, 42, 43]
def rf_f_90_Z : List Nat := []
def rf_f_90_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_90 : LowU true 66228395719740 tabT 4 :=
  prove_lowU true false 66228395719740 tabT 52913997102112 rf_f_90_pts rf_f_90_Z rf_f_90_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_91_pts : List Nat := [5, 7, 44, 45]
def rf_f_91_Z : List Nat := []
def rf_f_91_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_91 : LowU true 280375465083135 tabT 4 :=
  prove_lowU true true 280375465083135 tabT 227598906949727 rf_f_91_pts rf_f_91_Z rf_f_91_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_92_pts : List Nat := [5, 7, 8, 9, 10, 11, 12, 13, 14, 37, 39, 44, 45]
def rf_f_92_Z : List Nat := [93823560624810, 56294136401100, 168882409085337, 65535, 187647121205930, 225176545447116, 215242286089155, 264913582878960, 16557098987760, 264913582821135, 224519415450675, 187647121184085, 182128088229285, 1095216725760, 281470681743360, 56951266358220, 94188632823210, 187282048985685, 225176545407795, 56294136361779, 280375465148160, 66228395719740, 280375465083135, 52428]
def rf_f_92_L : List Nat := [6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
def rf_f_92_mpts : List Nat := [32, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 137438953472, 549755813888, 17592186044416, 35184372088832]
def rf_f_92_tr : List Nat := [612525008648143118, 37785954074796559, 2256272208953410, 91809364940457312, 110083688290080065, 54901166871588869, 36600828749955331, 153263133425930306, 612516496087064584, 91769778356764672, 290636115380032835, 857971343142917, 1434525620786214, 91502837281085472, 1434250744299526, 54901026260800043]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_92 : LowU true 281470681808895 tabT 7 :=
  prove_lowU_T true true 281470681808895 tabT 228006928875615 rf_f_92_pts rf_f_92_mpts rf_f_92_Z rf_f_92_L 6 rf_f_92_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_69⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_70⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_74⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_76⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_77⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_78⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_79⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_80⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_81⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_82⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_83⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_85⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_86⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_87⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_91⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_93_pts : List Nat := [5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 37, 39, 44, 45]
def rf_f_93_Z : List Nat := [281470681808895]
def rf_f_93_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_93 : LowU true 281470681939967 tabT 8 :=
  prove_lowU true true 281470681939967 tabT 228006928875615 rf_f_93_pts rf_f_93_Z rf_f_93_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_92⟩, trivial⟩
    (by decide +kernel)
def rf_f_94_pts : List Nat := [5, 7, 8, 9, 10, 11, 12, 13, 14, 19, 37, 39, 44, 45]
def rf_f_94_Z : List Nat := [281470681808895]
def rf_f_94_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_94 : LowU true 281470682333183 tabT 8 :=
  prove_lowU true true 281470682333183 tabT 228006928875615 rf_f_94_pts rf_f_94_Z rf_f_94_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_92⟩, trivial⟩
    (by decide +kernel)
def rf_f_95_pts : List Nat := [9, 11, 17, 19, 25, 56]
def rf_f_95_Z : List Nat := [168430090]
def rf_f_95_L : List Nat := [4]
def rf_f_95_mpts : List Nat := [512, 2048, 131072, 524288, 33554432, 72057594037927936]
def rf_f_95_tr : List Nat := [576882965867927680, 612494050473279553, 18441113174284417, 604471911631558656, 18445407067963392, 576605888929202177, 9851624210040832, 9009398898888737, 612496284401684515, 426610521016320, 576610320253190240, 630644719688878144, 158365116270592, 594620287958390848, 576610321326934208, 594624718762412032, 648524943437332480, 630644719689664576, 576601529528879168, 576610322401724608, 27021667557443744, 9009467023163457, 576610287562653728, 576614720447449216, 27021701925570560, 612639118345635968, 576601527381919872, 666532783514191872, 648667914282860545, 666539616823672832, 27584584820984128, 10135298738493440, 9851727264493568, 9572486207381536, 9009398814998560, 612496146392301602, 9009536253952001, 9009398848561184, 9572623646326821, 10416979907321890, 576463054942904354, 666677916893323265, 158367263754240, 612634686467872832, 576601524159907840, 426610521016384, 576601529528877152, 576605922206418944, 604753420951226368, 9570252287774720, 2199577034785, 9009398303686752, 10416773732106275, 9291148703170594, 9572417487896609, 27028194859948224, 431010168702976, 9009536337838114, 612630288454916096, 576601524159908160, 576617195422877888, 9007302334369792, 149568553486370, 10416910625669218, 630506322412044320, 576460788811038721, 666682312792350721, 630644719688353792, 576601524160170240, 630644719689140288, 27021634883815680, 9290873808361536, 576467555531755552, 9009536253964289, 9572348768432160, 9290873791713312, 27584650822025248, 576467555540533346, 9009398865330177, 576467349399142434, 576601524161218688, 586734627617245184, 431010168703296, 675542143699394592, 27021632133810304, 9431954961209600, 576610287528974336, 576601524161218880, 604749026126202880, 9288779458543616, 2199577042978, 10416841906192481, 10135298721841184, 426714664665121, 612637194192289888, 9007302334369792, 140774607947938, 9009535742640224, 145171505356837, 10416841906192481, 426611048579104, 576623514392723552, 27021701917313280, 576605924354426944, 594481747908100096, 594633514856744960, 27021632736332032, 9854029920213184, 576467418092802081, 9009398848557057, 594901761878265889, 604753387120361473, 422214109235520, 676105093619261472, 27021632133810176, 576608431079692544, 9288777311064064, 594477419092639778, 612634720291127297, 426611074664512, 594637918270914656, 9439232]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_95 : LowU true 361700864274598410 tabT 6 :=
  prove_lowU_T true true 361700864274598410 tabT 289643270202458122 rf_f_95_pts rf_f_95_mpts rf_f_95_Z rf_f_95_L 5 rf_f_95_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, trivial⟩
    (by decide +kernel)
def rf_f_96_pts : List Nat := [10, 11, 19, 49, 56, 57]
def rf_f_96_Z : List Nat := [202116108]
def rf_f_96_L : List Nat := [4]
def rf_f_96_mpts : List Nat := [1024, 2048, 524288, 562949953421312, 72057594037927936, 144115188075855872]
def rf_f_96_tr : List Nat := [576882965868451968, 648522847492243521, 585608728280563713, 442038042634240, 576601490328787105, 576610320253454464, 576746694055036928, 9007233623009280, 9009398848561184, 28147568001294372, 612491886331035681, 2336999084097, 10135435623931938, 140774608472226, 9009398831783970, 586033375983173664, 9570183576692800, 2199644143648, 586171673930252322, 9572623646197760, 10135435623923744, 576460786663164002, 576612658854234146, 621637521004038176, 576601490371117056, 9570149745033216, 140771848241184, 658238065646504192, 9572348231420160, 9719721444376610, 9009467022639169, 27303142534287392, 288073657094241, 103079348384, 285976102703202, 576467349910192161, 576601525233649792, 612647915512924160, 2336999219201, 9009398303162465, 9009398831775778, 9290873791717408, 422214092455970, 9290873825263648, 9009398814998560, 9009536253956132, 9572348768419873, 9713086290346018, 576610287495420160, 431008567003136, 576601527381655648, 576601524151519360, 576601526307915904, 426610520229888, 576601489800429664, 612630322252613632, 576467418117832704, 594615922669652096, 622209268627539968, 9007302334365696, 576467486812282912, 9009536253952001, 9009398814998562, 2337032765472, 9009398303948896, 9572348768419874, 9009398848552992, 576467486812282916, 10135436194349057, 9572486240935970, 576462986223427620, 576467349390229505, 9009398831648833, 594481885858627616, 576601524159907840, 9291010719090688, 2336999211040, 10133099187535968, 431010168700962, 9009398848561186, 594477455616643104, 576605922198421505, 422212473456704, 576610320252928099, 576619118493435904, 576605923280685120, 27584582086035456, 9007302359122021, 576601491452729344, 27021632133400704, 9009673692780800, 9572348768419872, 27866125773709346, 576601526299002880, 576462951872593954, 9156769343741953, 576467692979103906, 648524943411249153, 9009398882107393, 9572486207373344, 9290873791709217, 9572486207373346, 27303175820282016, 594615923743131712, 576467349398880256, 612630321179396096, 594615924816873472, 140772930226176, 439910951944288, 576467349398880288, 149567949506688, 10135298210005090, 9009398814998560, 422213002076194, 622061936208511075, 27584650797006884, 576601526307915776, 27021633743618084, 10135298721716480, 9009398814998564, 576882965305499681, 9009535717355521, 285976102830112, 9009398865199136, 576467624788107296, 439909877811234, 576603860614119520, 585608726133082272, 9007302334357504, 9572348801974304, 431009095098400, 576601524160430176, 612491922300209280, 576601489792172033, 140776151451776, 9007199280693344, 576603964229951520, 9007267974610944, 576463089302642720, 612639117263904769, 422213027104768, 9009398815006720, 285977176445024, 9290873825267744, 648659085440450592, 27584548254521408, 9572348768294912, 9009398815002656, 2268279734304, 9009398303162466, 9009398831775778, 9291148669616160, 2199593812000, 9009398294773856, 621499016890417186, 594481747908100128, 612630322252613632, 27584650796861504, 576601526307915776, 612496148002768896, 576601524160430081, 612630287901655041, 612630321178871936, 9158931876153344, 576467349399142434, 648659120345319616, 622062069361412096, 27584650796990498, 576619116345952384, 422213002070144, 576619116345950308, 435408215214208, 585470151151845408, 576610285885194240, 18300374620309504, 612630321170874369, 576601524160169984, 576467418117832704, 612634719225907328, 27303108753492032, 9009398831650816, 630510544901767201, 9009535717081089, 32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_96 : LowU true 217020518665817100 tabT 6 :=
  prove_lowU_T true true 217020518665817100 tabT 284786598084620 rf_f_96_pts rf_f_96_mpts rf_f_96_Z rf_f_96_L 5 rf_f_96_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_97_pts : List Nat := [8, 11, 19, 24, 51, 56]
def rf_f_97_Z : List Nat := [578721382704613384]
def rf_f_97_L : List Nat := [4]
def rf_f_97_mpts : List Nat := [256, 2048, 524288, 16777216, 2251799813685248, 72057594037927936]
def rf_f_97_tr : List Nat := [9007234688370816, 6597640323104, 9009536253827072, 576465255585808483, 140773995583488, 27023796812646400, 422248980678656, 27023796804648960, 576462985694947328, 576614718299965440, 27586952924497984, 288072583354496, 594477523782729760, 612496146929031168, 9851730494228608, 576467556102049890, 9570218464516128, 27584618047873056, 431042926217344, 576617056901011616, 639651921661528224, 9570217927782401, 27734082943320096, 28006761835266113, 576610321326669825, 576465150375102592, 612630321170483200, 9007302334224384, 27021668094451744, 612639117271894144, 9007199858860033, 630510751597076512, 422246825072768, 612496146962710563, 9572348801849536, 576465255586332768, 576462987297036288, 140773995579456, 27023796812646400, 422248980678656, 27023796804648960, 422251128162304, 576601528446877728, 27584547742812288, 648659122492803072, 9007306629191680, 648524943981674528, 9570252296816640, 576467349910065252, 9009466997475364, 576601491402530848, 27023934763442177, 576601490891212992, 9009536253956097, 9288781614547042, 576467349977301024, 9572348801849344, 576465255586332768, 9570185195296768, 576610320252930048, 612630288421355521, 27586952925284352, 9288675842195457, 576467349943746592, 9572348801849344, 576465255585808480, 2233919870976, 622062069889505440, 576460753939333154, 585608723985074336, 27725286288795776, 28006761835266113, 27584547742810113, 422248980678656, 27023796804648960, 9291011264221184, 6597640323105, 630653483023865856, 585468054645768257, 576601490865664000, 27023934763433985, 576601490890686464, 9007267974348801, 576610320252928096, 9007269584830465, 576465184710066272, 576465253438064640, 27305272301191169, 9440406853265408, 585470325098162208, 576460788810645601, 585608723985074336, 612493947377952896, 621496853812217856, 639511252850184257, 9009604973297729, 435443112214562, 9009398278127652, 9572348768419874, 576465253429149792, 9007199791618048, 9009398815006752, 18436650703388706, 281476075620352, 9572348768292960, 576601491402395744, 9007304490092544, 612489550933139488, 9009673181071360, 288072617033760, 143245749649440, 9290873791717376, 9288777319055456, 576623481651863586, 9288780540805185, 612496146962714658, 27024072202262720, 9572416976062464, 18436650703392802, 142936537565312, 622062069889505440, 594477556556759074, 422248980678656, 27586952916500512, 585470495789547521, 281512557809697, 27021597781393440, 585470220911640577, 612639083987206245, 576623516539947008, 18447606116517888, 9009398848424064, 18436645334679585, 576610285910755456, 9007302342346752, 288416214290528, 285979860539552, 4507031312544, 9009398815006720, 9570252295766112, 576623481718968353, 9007307711578177, 9007306637836384, 9291217389101088, 422252193927201, 612494050456502372, 622059737755687232, 576601491402526720, 27868359727128577, 630653482512681152, 9158932405026817, 2199593683041, 422246825197600, 6666359799840, 435443112089600, 27023796812644384, 444238139754624, 28431309127155749, 9009536253952000, 666539342474379299, 576601491435952128, 576465253437538369, 621778293925871715, 576601526299140129, 27584547743072256, 622062036653842433, 431045065445410, 27868359173734437, 9009535726649441, 630653517920874528, 285978786797696, 4504934160546, 9291011247448096, 27584652953518176, 9572416977111168, 18436650703392802, 9150135792306304, 576610320252928000, 422247906937024, 9007304481832997, 288072583352416, 648676711449624608, 576610320252930112, 439806261874689, 27023796804657188, 28288236258983937, 9007235267035201, 9290873791721472, 576467349943746592, 9572348768294912, 576465253438849120, 9009535716956160, 9572348768423968, 9007302342344800, 576623481651863584, 9007305564094529, 576605887838683170, 9572348256585728, 576465220680028256, 594624718754422785, 9570219538403329, 37052481635, 9009467534475298, 576601491402530848, 27023934763433985, 576601490891212992, 9007199791742977, 9009467534483488, 422212465459234, 576467349910061088, 422246825072640, 612489550949908514, 630653517928859648, 27021668127997953, 576601491435952256, 622059804839903297, 422247898546210, 612639119411380256, 288210072639680, 140771848499234, 27023796804257984, 422248980678656, 27023796804648960, 9570149233330240, 27023797358034976, 576465253429417984, 6803253887041, 576610320252930176, 27584654026999936, 603623089217085441, 9009535717081088, 9572348768419873, 9007302343655520, 576601491402530848, 103087603777, 9009467534475298, 576601491402530848, 27023934763438081, 576601490890688832, 576623481668632577, 18449841621704705, 162728819820544, 576460753394207010, 576610320253454336, 9570252296292352, 9158932429930528, 9007236332521760, 27866093024583712, 9009398898884609, 27586884716855330, 576603860622784640, 576465256155973667, 18447606107869282, 1090926592]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_97 : LowU true 651061555542690057 tabT 6 :=
  prove_lowU_T true true 651061555542690057 tabT 576752161673773065 rf_f_97_pts rf_f_97_mpts rf_f_97_Z rf_f_97_L 5 rf_f_97_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩
    (by decide +kernel)
def rf_f_98_pts : List Nat := [8, 10, 24, 49, 51, 57]
def rf_f_98_Z : List Nat := []
def rf_f_98_L : List Nat := []
def rf_f_98_mpts : List Nat := [256, 1024, 16777216, 562949953421312, 2251799813685248, 144115188075855872]
def rf_f_98_tr : List Nat := [9290873264027776, 9572348801974306, 9853823745138688, 9853823795462176, 9009398814998560, 9009605006983202, 9853823745138720, 9009398848421922, 9009604973428768, 9009398848552992, 9853823745138720, 9572486207373346, 10135504930611232, 9572554926862368, 9572348801982498, 10135436211134496, 603484618347380768, 576614719373180960, 576605922207467520, 576601527381133312, 666532780292704384, 576614718299441152, 630644725057063104, 630644719688353792, 648659122492803072, 612652313560221696, 576605922206418944, 9009467584677923, 9572692399357986, 9009398831783973, 9009398831775780, 9009536253960224, 9009673726472226, 9999028016250912, 576614718300489728, 630653517929384128, 630644719679965184, 576610320252930048, 576601524160694336, 140772930226176, 576601527381133312, 666677914754353152, 576601524159907840, 576605887847204928, 612630321179396096, 576601527381395456, 612634719225382912, 576601526307651584, 594615924816873472, 576601524159908032, 612630321179133952, 576614683939964928, 576601528454875136, 576601524160694272, 586734624395233280, 9570149761953792, 9009398831775776, 9009398831775780, 9009536253956128, 9009398815010849, 2268296511520, 9009467534475298, 9009467534487584, 9572348768419872, 9009398865334305, 9009605006991394, 9009398848421922, 9009604973428769, 9009398814998561, 9853892464615456, 9009398848552992, 9009535717089313, 10135298721845280, 9009398815002656, 9290942561521697, 9009398814998563, 9009673692909602, 9290873791709217, 9853892481396771, 9288674802008096, 9290873791709217, 9853961184084003, 576601527372888096, 576610323474680000, 594637912902469632, 576614719374493760, 576601524160956416, 612652313560221760, 9853823217453248, 10416773715341345, 9854167376089122, 9853892498173986, 9009604990210083, 9009466997612576, 9853961234423840, 9009398865334306, 630506181751877666, 594615922669389888, 576601525234436288, 576614719373183104, 594475187329566720, 630649117734864896, 576601524159907840, 576605887847204928, 576623515466205184, 594615922669389824, 594620320715900928, 2268279605349, 9009467534475299, 9009467534491680, 9853823761907744, 9009398865334304, 9290942511185952, 9290942511185920, 9290873842040865, 9290873791709216, 9009604973432864, 9290873791709217, 9572348785197089, 9009398831796257, 9854029920337954, 9290873791713313, 594624718754154656, 594615924816873472, 594633514855434432, 576601524160956480, 648659118198884416, 9288709220337984, 9009467584811043, 9009536270729249, 9290873825263648, 9009467551264803, 576463057090383904, 594615924816873472, 630649118809393344, 576460786671552512, 576601524160694272, 594615922669389952, 630644719679965184, 576610320252930048, 576605922206418944, 666677914753828864, 2199032047616, 9009467534475298, 9009467534487584, 9572348768419872, 9009398898888736, 2268279734304, 9009467534475298, 9009467534487584, 9572348768419872, 9009398865334305, 9009605006991394, 9288674802008099, 9009398814998560, 9009604990205986, 9290873791717408, 9009398831644706, 9291011230662688, 9009398815010849, 9572348785205280, 9009398898888737, 585470357310414882, 576601526299000867, 576610320252930112, 576601524159907904, 612639117272418304, 576601524160956544, 576460786671552576, 576605922206943232, 576614719373183104, 576601527381133312, 576605922206418944, 576614719373182976, 648667917512607808, 594615922669389952, 576601529520228480, 149571170732160, 666673518855325696, 9851662345177216, 9009467584806944, 9009398865199138, 9009536253952034, 9009398815010850, 2337049542688, 9009398848561184, 9853823745138720, 9009536253952034, 9572554960412704, 9853961217646628, 630657913819633696, 576623515466991616, 594475187329042432, 630649117734864896, 576601524159907840, 576605887847204928, 576623515466205184, 594615922669389824, 594620320715900928, 9009398831646818, 9290873808498721, 9572486207242272, 9009536253952032, 9009536287506467, 9009467551260707, 659086852694872096, 612632863799650304, 9572348239808802, 9572348818751522, 612643515310145570, 576601526307391488, 612647913364916224, 10414608507611264, 586314576082108448, 9851661774366720, 10416911171059744, 648520790714744864, 153970290984960, 576601526308177920, 576601524159907968, 576605924354951168, 576619117419694080, 640214871045048320, 9009467551252480, 9290873808486433, 9572348768432128, 9009398848552992, 9009604973428770, 9009467534475297, 612645853928249344, 153966566443237, 9009536253952035, 648520752060039202, 612630321178871808, 576601524159907840, 612632657641605376, 9009536287506432, 621498948170952736, 9007233623533696, 586033444669235234, 576614721520664609, 576610322400413888, 612634719225382912, 9853823216920576, 9854029920337955, 9009466997604385, 9009742429159456, 9291011230662688, 586171675062829088, 594622657178261504, 9009741884557410, 576617089650008096, 9572348239808738, 9572348818751522, 9288709673713698, 10416842418028576, 576605888375291936, 576601525233649664, 576605888384075776, 630657914901891072, 576605887846680640, 576601525233649664, 576610321327196160, 10135573599619106, 9291148736729120, 9009398831644705, 9009398865334304, 605034861039849505, 576604066780686336, 162763733469282, 9009536253952035, 576625885743022114, 9572348239808866, 576608224921387042, 9009398815002624, 9290873791721505, 594620320715900992, 9438243255486528, 594620320715900992, 612630322253924672]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_98 : LowU true 723401728296551685 tabT 6 :=
  prove_lowU_T true true 723401728296551685 tabT 576471790436810757 rf_f_98_pts rf_f_98_mpts rf_f_98_Z rf_f_98_L 5 rf_f_98_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_99_pts : List Nat := [27, 41, 43, 59]
def rf_f_99_Z : List Nat := []
def rf_f_99_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_99 : LowU true 720586935663331840 tabT 3 :=
  prove_lowU true false 720586935663331840 tabT 144115188109412864 rf_f_99_pts rf_f_99_Z rf_f_99_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_100_pts : List Nat := [1, 3, 27, 33, 35, 41, 43, 59]
def rf_f_100_Z : List Nat := [578721382704613384, 168430090, 720586935663331840]
def rf_f_100_L : List Nat := [4, 4, 3]
def rf_f_100_mpts : List Nat := [2, 8, 134217728, 8589934592, 34359738368, 2199023255552, 8796093022208, 576460752303423488]
def rf_f_100_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_100 : LowU true 723401728380766730 tabT 5 :=
  prove_lowU_T true false 723401728380766730 tabT 146929937877174784 rf_f_100_pts rf_f_100_mpts rf_f_100_Z rf_f_100_L 4 rf_f_100_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_101_pts : List Nat := [48, 50, 58, 59]
def rf_f_101_Z : List Nat := []
def rf_f_101_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_101 : LowU true 1085086035219578880 tabT 3 :=
  prove_lowU true false 1085086035219578880 tabT 218987531880890368 rf_f_101_pts rf_f_101_Z rf_f_101_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_102_pts : List Nat := [0, 1, 2, 3, 48, 50, 58, 59]
def rf_f_102_Z : List Nat := [1085086035219578880]
def rf_f_102_L : List Nat := [3]
def rf_f_102_mpts : List Nat := [1, 2, 4, 8, 281474976710656, 1125899906842624, 288230376151711744, 576460752303423488]
def rf_f_102_tr : List Nat := [684969357453164545, 630930559971233793, 594897364989665281, 594479583228225664, 9009467534499841, 10698523653832736, 18155171003500580, 9290873808359424, 10698523553169440, 4433489063972, 10135642319224833, 576603998061477924, 9291285596733504, 576604033016545316, 694838614702688356, 174036379916544]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_102 : LowU true 1085086035219582735 tabT 5 :=
  prove_lowU_T true false 1085086035219582735 tabT 218987531880894208 rf_f_102_pts rf_f_102_mpts rf_f_102_Z rf_f_102_L 4 rf_f_102_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_101⟩, trivial⟩
    (by decide +kernel)
def rf_f_103_pts : List Nat := [26, 40, 42, 58]
def rf_f_103_Z : List Nat := []
def rf_f_103_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_103 : LowU true 360293467831665920 tabT 3 :=
  prove_lowU true false 360293467831665920 tabT 72057594054706432 rf_f_103_pts rf_f_103_Z rf_f_103_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_104_pts : List Nat := [1, 3, 26, 33, 35, 40, 42, 58]
def rf_f_104_Z : List Nat := [360293467831665920]
def rf_f_104_L : List Nat := [3]
def rf_f_104_mpts : List Nat := [2, 8, 67108864, 8589934592, 34359738368, 1099511627776, 4398046511104, 288230376151711744]
def rf_f_104_tr : List Nat := [9007302334101696, 684696716679053410, 630653483057545217, 576467349399144576, 576625919575590912, 27021597790175264, 444239214545024, 576601525225652256, 422214075684864, 612494058618624032, 677673036971248039, 424411515201664, 576608259734247584, 9572692399366144, 576603826279153760, 9572485678762018, 281476587462695, 576467350983809120, 2113]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_104 : LowU true 363108260549100810 tabT 5 :=
  prove_lowU_T true false 363108260549100810 tabT 74872343822468352 rf_f_104_pts rf_f_104_mpts rf_f_104_Z rf_f_104_L 4 rf_f_104_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, trivial⟩
    (by decide +kernel)
def rf_f_105_pts : List Nat := [26, 27, 32, 33, 34, 35, 48, 50]
def rf_f_105_Z : List Nat := []
def rf_f_105_L : List Nat := []
def rf_f_105_mpts : List Nat := [67108864, 134217728, 4294967296, 8589934592, 17179869184, 34359738368, 281474976710656, 1125899906842624]
def rf_f_105_tr : List Nat := [612641316295555136, 145171513608355, 9009398278127650, 9290942511185952, 9009398814998562, 612641316295544864, 9853823745134592, 9009398815002656, 9009605006991394, 603623124617003040, 9007235770771520, 9853823745142816, 9009879884890144, 576612931593723936, 9009604973436928, 9009535717081120, 576608087499235360, 9009467006650400, 2405718687778, 9009398815006754, 140775614580961, 9853823845793825, 9009467534475296, 605311972329783328, 9009536270600192, 9009398815002656, 145170540529697, 9009398815023137, 576608156118024224, 587579048889157735, 8808512]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_105 : LowU true 4222189326831360 tabT 5 :=
  prove_lowU_T true false 4222189326831360 tabT 2814749817442048 rf_f_105_pts rf_f_105_mpts rf_f_105_Z rf_f_105_L 4 rf_f_105_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_106_pts : List Nat := [0, 2, 27, 32, 34, 40, 42, 59]
def rf_f_106_Z : List Nat := []
def rf_f_106_L : List Nat := []
def rf_f_106_mpts : List Nat := [1, 4, 134217728, 4294967296, 17179869184, 1099511627776, 4398046511104, 576460752303423488]
def rf_f_106_tr : List Nat := [576610320244684992, 612652313558911104, 576610320253454720, 594629118957193344, 675680715962058752, 630506181224708096, 612643515310016512, 576610325622163776, 576601525233649664, 576601524160169984, 612491782715242624, 576623514392463360, 576601525234960384, 576601525235484672, 612652313559435264, 576610320244701632, 666682314947823744, 576601524160432256, 612630321178871872, 675680723478773760, 666697845551298688, 622209273493457255, 576603860622247936, 140773500913824, 9009536337846306, 576603826790989858, 9572485678762018, 2199560265767, 576608259742760994, 9572692399366144, 585470288557375522, 9570183576430592, 10416773732126754, 35970482210]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_106 : LowU true 723396209347790085 tabT 5 :=
  prove_lowU_T true false 723396209347790085 tabT 146929937877173504 rf_f_106_pts rf_f_106_mpts rf_f_106_Z rf_f_106_L 4 rf_f_106_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_107_pts : List Nat := [10, 11, 17, 49]
def rf_f_107_Z : List Nat := []
def rf_f_107_L : List Nat := []
def rf_f_107_mpts : List Nat := [1024, 2048, 131072, 562949953421312]
def rf_f_107_tr : List Nat := [576601524151662720, 576601525233649792, 576610320253454336, 576610322392025216, 585608724488390656, 612491782713915392, 576601524151519232, 576601525233649664, 576601525233649792, 594615922669389824, 576462985694951424, 576460786672076800, 576601525233649664, 576601524160432128, 576601524160170048, 576601526299146368, 576601525233649664, 576610322400413696, 612630321178871872, 585608725553744000, 576603860622522432, 586171675012237347, 576612658863278080, 140773500913696, 9009536253952034, 576603826790989858, 9572348239808546, 9572348768419875, 9007233623261184, 2199560269858, 586171674970423330, 9572486207244288, 9009536287506464, 36012558368]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_107 : LowU true 865548760611228675 tabT 5 :=
  prove_lowU_T true true 865548760611228675 tabT 864985810657673219 rf_f_107_pts rf_f_107_mpts rf_f_107_Z rf_f_107_L 4 rf_f_107_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_108_pts : List Nat := [8, 9, 19, 51]
def rf_f_108_Z : List Nat := []
def rf_f_108_L : List Nat := []
def rf_f_108_mpts : List Nat := [256, 512, 524288, 2251799813685248]
def rf_f_108_tr : List Nat := [576601524151662720, 576601525233649792, 576610320253454336, 576610322392025216, 585608724488390656, 612491782713915392, 576601524151519232, 576601525233649664, 576601525233649792, 594615922669389824, 576462985694951424, 576460786672076800, 576601525233649664, 576601524160432128, 576601524160170048, 576601526299146368, 576601525233649664, 576610322400413696, 612630321178871872, 585608725553744000, 576603860622522432, 586171675012237347, 576612658863278080, 140773500913696, 9009536253952034, 576603826790989858, 9572348239808546, 9572348768419875, 9007233623261184, 2199560269858, 586171674970423330, 9572486207244288, 9009536287506464, 36012558368]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_108 : LowU true 868072139797562115 tabT 5 :=
  prove_lowU_T true true 868072139797562115 tabT 865820339983351811 rf_f_108_pts rf_f_108_mpts rf_f_108_Z rf_f_108_L 4 rf_f_108_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_109_pts : List Nat := [0, 1, 16, 32, 33, 40, 41, 48]
def rf_f_109_Z : List Nat := []
def rf_f_109_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_109 : LowU true 217020518514230019 tabT 4 :=
  prove_lowU true false 217020518514230019 tabT 216735732117668608 rf_f_109_pts rf_f_109_Z rf_f_109_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_110_pts : List Nat := [2, 3, 18, 34, 35, 40, 41, 50]
def rf_f_110_Z : List Nat := []
def rf_f_110_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_110 : LowU true 219553831959921420 tabT 4 :=
  prove_lowU true false 219553831959921420 tabT 218424581978325760 rf_f_110_pts rf_f_110_Z rf_f_110_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_111_pts : List Nat := [49, 51, 56, 57]
def rf_f_111_Z : List Nat := [1085086035219578880]
def rf_f_111_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_111 : LowU true 1085102592318504960 tabT 4 :=
  prove_lowU true true 1085102592318504960 tabT 866115060437614592 rf_f_111_pts rf_f_111_Z rf_f_111_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_101⟩, trivial⟩
    (by decide +kernel)
def rf_f_112_pts : List Nat := [2, 3, 16, 34, 35, 42, 43, 48]
def rf_f_112_Z : List Nat := []
def rf_f_112_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_112 : LowU true 217030452773587980 tabT 4 :=
  prove_lowU true false 217030452773587980 tabT 216735732117670912 rf_f_112_pts rf_f_112_Z rf_f_112_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_113_pts : List Nat := [9, 11, 25, 57]
def rf_f_113_Z : List Nat := [720586935663331840]
def rf_f_113_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_113 : LowU true 721994332022049285 tabT 4 :=
  prove_lowU true true 721994332022049285 tabT 577879143912636421 rf_f_113_pts rf_f_113_Z rf_f_113_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, trivial⟩
    (by decide +kernel)
def rf_f_114_pts : List Nat := [9, 11, 24, 56]
def rf_f_114_Z : List Nat := []
def rf_f_114_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_114 : LowU true 361706383223360010 tabT 4 :=
  prove_lowU true true 361706383223360010 tabT 289648789168652298 rf_f_114_pts rf_f_114_Z rf_f_114_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_115_pts : List Nat := [8, 9, 17, 24, 25, 51]
def rf_f_115_Z : List Nat := []
def rf_f_115_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_115 : LowU true 868082073905332995 tabT 4 :=
  prove_lowU true true 868082073905332995 tabT 865830274041184259 rf_f_115_pts rf_f_115_Z rf_f_115_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_116_pts : List Nat := [8, 10, 24, 56]
def rf_f_116_Z : List Nat := [360293467831665920]
def rf_f_116_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_116 : LowU true 361700864190383365 tabT 4 :=
  prove_lowU true true 361700864190383365 tabT 289643270135676933 rf_f_116_pts rf_f_116_Z rf_f_116_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, trivial⟩
    (by decide +kernel)
def rf_f_117_pts : List Nat := [17, 19, 56, 57]
def rf_f_117_Z : List Nat := []
def rf_f_117_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_117 : LowU true 1080880403244318735 tabT 4 :=
  prove_lowU true true 1080880403244318735 tabT 864707621129879567 rf_f_117_pts rf_f_117_Z rf_f_117_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_118_pts : List Nat := [17, 19, 24, 25]
def rf_f_118_Z : List Nat := [252641280]
def rf_f_118_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_118 : LowU true 16557351567360 tabT 4 :=
  prove_lowU true true 16557351567360 tabT 16557300580352 rf_f_118_pts rf_f_118_Z rf_f_118_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, trivial⟩
    (by decide +kernel)
def rf_f_119_pts : List Nat := [9, 10, 17, 25, 49, 57]
def rf_f_119_Z : List Nat := []
def rf_f_119_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_119 : LowU true 434041037028460038 tabT 4 :=
  prove_lowU true true 434041037028460038 tabT 289362898965495814 rf_f_119_pts rf_f_119_Z rf_f_119_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_120_pts : List Nat := [8, 9, 10, 11, 17, 19, 24, 25, 49, 51, 56, 57]
def rf_f_120_Z : List Nat := [361700864274598410, 217020518665817100, 651061555542690057, 723401728296551685, 868082074056920076, 252645135, 723401728380766730, 1085086035219582735, 363108260549100810, 4222189326831360, 723396209347790085, 865548760611228675, 868072139797562115, 217020518514230019, 219553831959921420, 1085102592318504960, 217030452773587980, 721994332022049285, 361706383223360010, 868082073905332995, 361700864190383365, 1080880403244318735, 16557351567360, 434041037028460038]
def rf_f_120_L : List Nat := [6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]
def rf_f_120_mpts : List Nat := [256, 512, 1024, 2048, 131072, 524288, 16777216, 33554432, 562949953421312, 2251799813685248, 72057594037927936, 144115188075855872]
def rf_f_120_tr : List Nat := [4644347953834240, 109803828823484416, 684578287845922816, 164122760649703883, 127648936299362304, 4517003198857225, 36614871076963360, 576630459346456833, 693695119388313888, 576601489791926277, 1992732847376640, 9009811131757280, 9007688344179168, 262616635432522208, 54920605960388620, 10696329396500800, 576619116346474496, 91787718252969989, 576619116338923520, 92183060778342400, 648602567430162432, 1438238048792771, 262899827492847648, 100205441279066125, 684705480676737607, 858134466556231, 9007825333276902, 10697292610273284, 93889502824775712, 99081390911193543, 648567004113010693, 126960882589444352, 181868438137614535, 581105106600742918, 1715667640393736, 207166069490581856, 1556948201767303, 136234728931086336, 235172346315276297, 226869182535827909, 54901028910305733, 72348008192147590, 288388742963003457, 93889502858207622, 1407379246678023, 54919651369812010, 648703069783998467, 54901028977414597, 666535081926869028, 612520693908658432, 648549489853878731, 1557117895735936, 56038122076045348, 20143066150339019, 235610292318128768, 17871367832005, 1556948193380480, 756627225966302058, 99079542162350412, 172544517240813568, 200287041388167187, 11822025344557383, 576610320253976576, 1548151035005056, 576483161397810020, 3119073971165184, 55045953476509732, 36618550840668423, 623044862039822466, 145830855711941248, 72348036906901894, 99644684913107009, 92093032477022720, 56180655915321728, 1548151028199619, 9007545033826304, 612520693289320484, 576500821329727947, 1993143545245895, 666673489872425216, 164131056008583168, 131198612087505223, 9007692706230467, 1993253521334309, 164122767092118242, 585468160988969344, 109802185495150628, 19144836586152336, 1548151028318209, 1438957927420772, 54920605960262432, 9009673258688707, 72058080670515554, 93590435745763393, 11822331278686720, 857833048142176, 93590435745788644, 756604742892782151, 860093507707010, 18015024594813158, 164132011053420801, 54901298915442887, 612489549936214019, 19144836586153984, 1574507697553409, 1438957927420772, 54921018277122854, 576610292864147651, 576469688687525893, 127561290511046656, 164122260370406016, 93746904055969792, 9007269065785351, 127567813048009184, 164122760649667271, 2012381207867847, 72058080670515558, 93616823974498369, 648531749983000896, 2564418235814347, 621637489337840102, 181868438086509056, 72348036906901894, 91919206450724929, 92093032477022464, 56154267636254720, 246009511898788035, 1570110314119621, 91541285861203968, 56154267636252997, 10133585768898563, 64460243585732672, 127563140116003072, 135108614899761157, 756607211384090819, 129210694888858502, 158342798010688, 99079540877296042, 198457520560312782, 2003310497237248, 18155145782653542, 131325707479159041, 858108226225042, 1993213876138917, 576483224663113762, 238277366060294144, 119345813179619328, 5389943565189575, 1460510392741924, 2001566430699557, 167500464665207268, 648531750188892179, 9007550554731717, 694117432192166016, 684574081932120974, 1429858500506502, 648549648065392996, 9007413016951168, 334394746418249793, 1829594361495559, 127532354242781218, 56077704407839173, 18155145780314437, 119345428782911745, 576619090131624328, 136234377367928837, 225180330938744837, 876468147061893, 54918895387825316, 195]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_120 : LowU true 1085102592571150095 tabT 7 :=
  prove_lowU_T true true 1085102592571150095 tabT 866115060639268879 rf_f_120_pts rf_f_120_mpts rf_f_120_Z rf_f_120_L 6 rf_f_120_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_95⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_96⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_97⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_98⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_52⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_102⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_104⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_105⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_106⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_107⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_108⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_109⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_110⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_111⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_112⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_113⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_114⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_115⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_116⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_117⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_118⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_119⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_121_pts : List Nat := [7, 11, 13, 19, 23, 39, 51, 55]
def rf_f_121_Z : List Nat := [9838263505978427528]
def rf_f_121_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_121 : LowU true 9838263505978435720 tabT 6 :=
  prove_lowU true true 9838263505978435720 tabT 9799982359381049352 rf_f_121_pts rf_f_121_Z rf_f_121_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_122_pts : List Nat := [7, 11, 19, 23, 25, 39, 51, 55]
def rf_f_122_Z : List Nat := [9838263505978427528]
def rf_f_122_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_122 : LowU true 9838263506011981960 tabT 6 :=
  prove_lowU true true 9838263506011981960 tabT 9799982359381049352 rf_f_122_pts rf_f_122_Z rf_f_122_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_123_pts : List Nat := [7, 11, 19, 23, 29, 39, 51, 55]
def rf_f_123_Z : List Nat := [9838263505978427528]
def rf_f_123_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_123 : LowU true 9838263506515298440 tabT 6 :=
  prove_lowU true true 9838263506515298440 tabT 9799982359381049352 rf_f_123_pts rf_f_123_Z rf_f_123_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_124_pts : List Nat := [1, 3, 27, 33, 35, 41, 43, 59]
def rf_f_124_Z : List Nat := [723401728380766730]
def rf_f_124_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_124 : LowU true 723401728380766762 tabT 6 :=
  prove_lowU true false 723401728380766762 tabT 146929937877174816 rf_f_124_pts rf_f_124_Z rf_f_124_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, trivial⟩
    (by decide +kernel)
def rf_f_125_pts : List Nat := [1, 3, 27, 33, 35, 41, 43, 59]
def rf_f_125_Z : List Nat := [723401728380766730]
def rf_f_125_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_125 : LowU true 723401728380766858 tabT 6 :=
  prove_lowU true false 723401728380766858 tabT 146929937877174912 rf_f_125_pts rf_f_125_Z rf_f_125_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, trivial⟩
    (by decide +kernel)
def rf_f_126_pts : List Nat := [9, 11, 17, 19, 25, 49, 51, 57]
def rf_f_126_Z : List Nat := [723401728380766730]
def rf_f_126_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_126 : LowU true 723401728380799498 tabT 6 :=
  prove_lowU true true 723401728380799498 tabT 576471790503624714 rf_f_126_pts rf_f_126_Z rf_f_126_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, trivial⟩
    (by decide +kernel)
def rf_f_127_pts : List Nat := [1, 3, 15, 33, 35, 41, 43, 47]
def rf_f_127_Z : List Nat := [187647121205930]
def rf_f_127_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_127 : LowU true 187647121337002 tabT 6 :=
  prove_lowU true false 187647121337002 tabT 35871566998176 rf_f_127_pts rf_f_127_Z rf_f_127_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, trivial⟩
    (by decide +kernel)
def rf_f_128_pts : List Nat := [1, 3, 15, 33, 35, 41, 43, 47]
def rf_f_128_Z : List Nat := [187647121205930]
def rf_f_128_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_128 : LowU true 187647121730218 tabT 6 :=
  prove_lowU true false 187647121730218 tabT 35871567391392 rf_f_128_pts rf_f_128_Z rf_f_128_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, trivial⟩
    (by decide +kernel)
def rf_f_129_pts : List Nat := [5, 7, 9, 11, 13, 37, 39, 45]
def rf_f_129_Z : List Nat := [187647121205930]
def rf_f_129_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_129 : LowU true 187647255423658 tabT 6 :=
  prove_lowU true true 187647255423658 tabT 151775688556554 rf_f_129_pts rf_f_129_Z rf_f_129_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, trivial⟩
    (by decide +kernel)
def rf_f_130_pts : List Nat := [1, 3, 15, 27, 31, 41]
def rf_f_130_Z : List Nat := [2863311530]
def rf_f_130_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_130 : LowU true 2201886567082 tabT 6 :=
  prove_lowU true false 2201886567082 tabT 581577376 rf_f_130_pts rf_f_130_Z rf_f_130_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, trivial⟩
    (by decide +kernel)
def rf_f_131_pts : List Nat := [1, 3, 15, 27, 31, 43]
def rf_f_131_Z : List Nat := [2863311530]
def rf_f_131_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_131 : LowU true 8798956333738 tabT 6 :=
  prove_lowU true false 8798956333738 tabT 581577376 rf_f_131_pts rf_f_131_Z rf_f_131_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, trivial⟩
    (by decide +kernel)
def rf_f_132_pts : List Nat := [3, 27, 35, 43, 59]
def rf_f_132_Z : List Nat := [578721382704613384]
def rf_f_132_L : List Nat := [4]
def rf_f_132_mpts : List Nat := [8, 134217728, 34359738368, 8796093022208, 576460752303423488]
def rf_f_132_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_132 : LowU true 2893606913523066920 tabT 5 :=
  prove_lowU_T true false 2893606913523066920 tabT 2317137330632665120 rf_f_132_pts rf_f_132_mpts rf_f_132_Z rf_f_132_L 4 rf_f_132_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩
    (by decide +kernel)
def rf_f_133_pts : List Nat := [3, 15, 35, 43, 47]
def rf_f_133_Z : List Nat := [150117696964744]
def rf_f_133_L : List Nat := [4]
def rf_f_133_mpts : List Nat := [8, 32768, 34359738368, 8796093022208, 140737488355328]
def rf_f_133_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_133 : LowU true 2459678464767330440 tabT 5 :=
  prove_lowU_T true false 2459678464767330440 tabT 2459528896826181760 rf_f_133_pts rf_f_133_mpts rf_f_133_Z rf_f_133_L 4 rf_f_133_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, trivial⟩
    (by decide +kernel)
def rf_f_134_pts : List Nat := [3, 15, 27, 31, 33, 41]
def rf_f_134_Z : List Nat := [2290649224]
def rf_f_134_L : List Nat := [4]
def rf_f_134_mpts : List Nat := [8, 32768, 134217728, 2147483648, 8589934592, 2199023255552]
def rf_f_134_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_134 : LowU true 2459565878212593800 tabT 5 :=
  prove_lowU_T true false 2459565878212593800 tabT 2459563668317669504 rf_f_134_pts rf_f_134_mpts rf_f_134_Z rf_f_134_L 4 rf_f_134_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_135_pts : List Nat := [1, 3, 27, 47, 63]
def rf_f_135_Z : List Nat := [168430090]
def rf_f_135_L : List Nat := [4]
def rf_f_135_mpts : List Nat := [2, 8, 134217728, 140737488355328, 9223372036854775808]
def rf_f_135_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_135 : LowU true 11574427651565816330 tabT 5 :=
  prove_lowU_T true false 11574427651565816330 tabT 2350914877088467456 rf_f_135_pts rf_f_135_mpts rf_f_135_Z rf_f_135_L 4 rf_f_135_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, trivial⟩
    (by decide +kernel)
def rf_f_136_pts : List Nat := [1, 3, 15, 59, 63]
def rf_f_136_Z : List Nat := [43690]
def rf_f_136_L : List Nat := [4]
def rf_f_136_mpts : List Nat := [2, 8, 32768, 576460752303423488, 9223372036854775808]
def rf_f_136_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_136 : LowU true 12297641732488604330 tabT 5 :=
  prove_lowU_T true false 12297641732488604330 tabT 2497808943330372256 rf_f_136_pts rf_f_136_mpts rf_f_136_Z rf_f_136_L 4 rf_f_136_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, trivial⟩
    (by decide +kernel)
def rf_f_137_pts : List Nat := [15, 27, 31, 33, 35]
def rf_f_137_Z : List Nat := []
def rf_f_137_L : List Nat := []
def rf_f_137_mpts : List Nat := [32768, 134217728, 2147483648, 8589934592, 34359738368]
def rf_f_137_tr : List Nat := [576603791903045696, 586453149972170787, 576608328462239744, 9009604444817440, 9290873808486432, 9290873254838304, 153969754114080, 9009398815002656, 2199577034784, 585608727164489760, 639651919530295296, 576603723184093376, 639651922165106720, 9009398286387200, 9853823761907747, 9290873791709216, 576614719373180960, 594615925890615296, 576601524160169984, 9009467006126176, 9009398278127648, 9290873808486433, 594615888846522464, 594615888309651520, 576605922206681088, 639651920570484736, 576608121230596160, 639651922718230560, 8525824]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_137 : LowU true 47851479037422080 tabT 5 :=
  prove_lowU_T true false 47851479037422080 tabT 47851433806014976 rf_f_137_pts rf_f_137_mpts rf_f_137_Z rf_f_137_L 4 rf_f_137_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_138_pts : List Nat := [1, 3, 31, 33, 35, 41, 43, 63]
def rf_f_138_Z : List Nat := []
def rf_f_138_L : List Nat := []
def rf_f_138_mpts : List Nat := [2, 8, 2147483648, 8589934592, 34359738368, 2199023255552, 8796093022208, 9223372036854775808]
def rf_f_138_tr : List Nat := [576610320244684992, 612652313558911104, 576610320253454720, 594629118957193344, 675680715962058752, 630506181224708096, 612643515310016512, 576610325622163776, 576601525233649664, 576601524160169984, 612491782715242624, 576623514392463360, 576601525234960384, 576601525235484672, 612652313559435264, 576610320244701632, 666682314947823744, 576601524160432256, 612630321178871872, 675680723478773760, 666697845551298688, 622209273493457255, 576603860622247936, 140773500913824, 9009536337846306, 576603826790989858, 9572485678762018, 2199560265767, 576608259742760994, 9572692399366144, 585470288557375522, 9570183576430592, 10416773732126754, 35970482210]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_138 : LowU true 11574262083102968330 tabT 5 :=
  prove_lowU_T true false 11574262083102968330 tabT 2350879006034758144 rf_f_138_pts rf_f_138_mpts rf_f_138_Z rf_f_138_L 4 rf_f_138_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_139_pts : List Nat := [1, 27, 31, 33, 41, 59, 63]
def rf_f_139_Z : List Nat := []
def rf_f_139_L : List Nat := []
def rf_f_139_mpts : List Nat := [2, 134217728, 2147483648, 8589934592, 2199023255552, 576460752303423488, 9223372036854775808]
def rf_f_139_tr : List Nat := [576605922198173824, 576601527381133376, 576605922206681088, 594615925890615360, 657666317452576768, 612491782714963968, 576614718291052544, 576605925427644416, 576601525233649664, 576601524160169984, 594477384205490240, 576610320252930048, 576601525234698240, 576601525234960384, 576619116347000832, 576605922198182208, 576619116345952320, 594615922669649920, 648659118197835840, 657666317452576768, 576601526299146432, 576610320253192192, 576601524160169984, 612639117271894144, 657666319600060416, 594477384205481984, 576601524159907840, 576601525233649856, 576605927575128064, 630644719688353856, 576603723183560768, 145171513608225, 9009398814998563, 576612485445058593, 9009398286387232, 9009398831775779, 594626917785813024, 586734623858362532, 9046016]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_139 : LowU true 9838150917705703970 tabT 5 :=
  prove_lowU_T true false 9838150917705703970 tabT 38315918652613152 rf_f_139_pts rf_f_139_mpts rf_f_139_Z rf_f_139_L 4 rf_f_139_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_140_pts : List Nat := [1, 15, 31, 33, 41, 47, 63]
def rf_f_140_Z : List Nat := []
def rf_f_140_L : List Nat := []
def rf_f_140_mpts : List Nat := [2, 32768, 2147483648, 8589934592, 2199023255552, 140737488355328, 9223372036854775808]
def rf_f_140_tr : List Nat := [576605922198173888, 576601526307391616, 576610320253454336, 594615924816873600, 657666317452576768, 630506181224445952, 576605922207729664, 576605925427644416, 576601525233649664, 576601524160169984, 594477384205490240, 576619116345952256, 576601525234698240, 576601525234960384, 576619116346476544, 576619116337715520, 576605922206416896, 576601524160956480, 594615922669389888, 657666317452838912, 576601527372888192, 576605922206681088, 576601524160169984, 594629116808923200, 657666318526318592, 594477384205481984, 576601524159907840, 576601525233649856, 576614683939702784, 612630321178871872, 576603723184351296, 9715323942996002, 594615922669390016, 594615922669389824, 585608724488390656, 576462985694947328, 576601524160694272, 576601525233649920, 576608191023155200, 603623122477778976]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_140 : LowU true 9404222468949967490 tabT 5 :=
  prove_lowU_T true false 9404222468949967490 tabT 180707484846129792 rf_f_140_pts rf_f_140_mpts rf_f_140_Z rf_f_140_L 4 rf_f_140_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_141_pts : List Nat := [1, 3, 15, 27, 31, 33, 35, 41, 43, 47, 59, 63]
def rf_f_141_Z : List Nat := [9838263505978435720, 9838263506011981960, 9838263506515298440, 723401728380766762, 723401728380766858, 723401728380799498, 187647121337002, 187647121730218, 187647255423658, 2201886567082, 8798956333738, 9838263505978427528, 723401728380766730, 187647121205930, 2863311530, 2893606913523066920, 2459678464767330440, 2459565878212593800, 11574427651565816330, 12297641732488604330, 47851479037422080, 11574262083102968330, 9838150917705703970, 9404222468949967490]
def rf_f_141_L : List Nat := [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5]
def rf_f_141_mpts : List Nat := [2, 8, 32768, 134217728, 2147483648, 8589934592, 34359738368, 2199023255552, 8796093022208, 140737488355328, 576460752303423488, 9223372036854775808]
def rf_f_141_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_141 : LowU true 12297829382473034410 tabT 6 :=
  prove_lowU_T true false 12297829382473034410 tabT 2497844815478794912 rf_f_141_pts rf_f_141_mpts rf_f_141_Z rf_f_141_L 5 rf_f_141_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_121⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_122⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_123⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_124⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_125⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_126⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_127⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_128⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_129⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_130⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_131⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_132⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_133⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_134⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_135⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_136⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_137⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_138⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_139⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_140⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_142_pts : List Nat := [7, 13, 14, 23, 39, 55]
def rf_f_142_Z : List Nat := [13889313184910721216]
def rf_f_142_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_142 : LowU true 13889313184910729408 tabT 6 :=
  prove_lowU true true 13889313184910729408 tabT 13853283838127538240 rf_f_142_pts rf_f_142_Z rf_f_142_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩
    (by decide +kernel)
def rf_f_143_pts : List Nat := [7, 14, 23, 28, 39, 55]
def rf_f_143_Z : List Nat := [13889313184910721216]
def rf_f_143_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_143 : LowU true 13889313185179156672 tabT 6 :=
  prove_lowU true true 13889313185179156672 tabT 13853283838127538240 rf_f_143_pts rf_f_143_Z rf_f_143_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩
    (by decide +kernel)
def rf_f_144_pts : List Nat := [7, 14, 23, 29, 39, 55]
def rf_f_144_Z : List Nat := [13889313184910721216]
def rf_f_144_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_144 : LowU true 13889313185447592128 tabT 6 :=
  prove_lowU true true 13889313185447592128 tabT 13853283838127538240 rf_f_144_pts rf_f_144_Z rf_f_144_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩
    (by decide +kernel)
def rf_f_145_pts : List Nat := [4, 6, 15, 30, 36, 38, 46, 47]
def rf_f_145_Z : List Nat := [264913582878960]
def rf_f_145_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_145 : LowU true 264914656620784 tabT 6 :=
  prove_lowU true false 264914656620784 tabT 53463752929440 rf_f_145_pts rf_f_145_Z rf_f_145_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_76⟩, trivial⟩
    (by decide +kernel)
def rf_f_146_pts : List Nat := [4, 6, 15, 20, 22, 30, 31, 46]
def rf_f_146_Z : List Nat := [4042322160]
def rf_f_146_L : List Nat := [5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_146 : LowU true 70372786499824 tabT 6 :=
  prove_lowU true false 70372786499824 tabT 815820960 rf_f_146_pts rf_f_146_Z rf_f_146_L 5
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, trivial⟩
    (by decide +kernel)
def rf_f_147_pts : List Nat := [6, 15, 20, 38, 46, 47, 52]
def rf_f_147_Z : List Nat := [211930866303168]
def rf_f_147_L : List Nat := [4]
def rf_f_147_mpts : List Nat := [64, 32768, 1048576, 274877906944, 70368744177664, 140737488355328, 4503599627370496]
def rf_f_147_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_147 : LowU true 3472487244377407680 tabT 5 :=
  prove_lowU_T true false 3472487244377407680 tabT 3467772263638515840 rf_f_147_pts rf_f_147_mpts rf_f_147_Z rf_f_147_L 4 rf_f_147_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, trivial⟩
    (by decide +kernel)
def rf_f_148_pts : List Nat := [6, 15, 22, 30, 31, 36, 52]
def rf_f_148_Z : List Nat := [3233857728]
def rf_f_148_L : List Nat := [4]
def rf_f_148_mpts : List Nat := [64, 32768, 4194304, 1073741824, 2147483648, 68719476736, 4503599627370496]
def rf_f_148_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_148 : LowU true 3472328298653073600 tabT 5 :=
  prove_lowU_T true false 3472328298653073600 tabT 3467824627080773760 rf_f_148_pts rf_f_148_mpts rf_f_148_Z rf_f_148_L 4 rf_f_148_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_149_pts : List Nat := [52, 54, 62, 63]
def rf_f_149_Z : List Nat := []
def rf_f_149_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_149 : LowU true 17361376563513262080 tabT 3 :=
  prove_lowU true false 17361376563513262080 tabT 3503800510094245888 rf_f_149_pts rf_f_149_Z rf_f_149_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_150_pts : List Nat := [4, 6, 15, 52, 54, 62, 63]
def rf_f_150_Z : List Nat := [61680, 17361376563513262080]
def rf_f_150_L : List Nat := [4, 3]
def rf_f_150_mpts : List Nat := [16, 64, 32768, 4503599627370496, 18014398509481984, 4611686018427387904, 9223372036854775808]
def rf_f_150_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_150 : LowU true 17361376563513323760 tabT 5 :=
  prove_lowU_T true false 17361376563513323760 tabT 3503800510094274720 rf_f_150_pts rf_f_150_mpts rf_f_150_Z rf_f_150_L 4 rf_f_150_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_149⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_151_pts : List Nat := [4, 6, 20, 22, 30, 47, 63]
def rf_f_151_Z : List Nat := []
def rf_f_151_L : List Nat := []
def rf_f_151_mpts : List Nat := [16, 64, 1048576, 4194304, 1073741824, 140737488355328, 9223372036854775808]
def rf_f_151_tr : List Nat := [9009536253823104, 10133099765694496, 9009536253968420, 9291011264225315, 586734625997586464, 9009398848423936, 10417048643575840, 9009398815019044, 9290873791709217, 622763420869066784, 576603723184625920, 605034900759775269, 576604066780694528, 9147975977142372, 576619116345950208, 648659118197835840, 9710925360662848, 576601529529665536, 594633519151712512, 657666323895027712, 630506530190543104, 576605923280160768, 576601527381133312, 576463264868731264, 594615922669652032, 576605927575390208, 594636061771302912, 9009673164294244, 10135642386350112, 576603998061199396, 9009742479491072, 603484824572940324]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_151 : LowU true 11574427652744826960 tabT 5 :=
  prove_lowU_T true false 11574427652744826960 tabT 2350914877322711040 rf_f_151_pts rf_f_151_mpts rf_f_151_Z rf_f_151_L 4 rf_f_151_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_152_pts : List Nat := [15, 30, 31, 36, 38, 52, 54]
def rf_f_152_Z : List Nat := []
def rf_f_152_L : List Nat := []
def rf_f_152_mpts : List Nat := [32768, 1073741824, 2147483648, 68719476736, 274877906944, 4503599627370496, 18014398509481984]
def rf_f_152_tr : List Nat := [9009398814869632, 9290873842040865, 9009604973436960, 9009398831775778, 585890201067454497, 9290873825134592, 9009467534475296, 9009604973428736, 9009398865330208, 621918995938934817, 9009398865201152, 9009467534479392, 9009467534475296, 576603689368813605, 9290873263884512, 9009398814998560, 9853823795462177, 639513415366365216, 576603929341724672, 585608727223339232, 612491782714169344, 576605922206418944, 576627912438974656, 612491852506990656, 630644719688353792, 594615922669651968, 666680113777608704, 576614719373180965, 576605922198030336, 576601524160169984, 9147972805986400, 576601527381395456, 594615922669652032, 585608728783357952, 576608121230080064, 2083]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_152 : LowU true 67555029229301760 tabT 5 :=
  prove_lowU_T true false 67555029229301760 tabT 45036684273807360 rf_f_152_pts rf_f_152_mpts rf_f_152_Z rf_f_152_L 4 rf_f_152_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_153_pts : List Nat := [4, 6, 31, 36, 38, 46, 63]
def rf_f_153_Z : List Nat := []
def rf_f_153_L : List Nat := []
def rf_f_153_mpts : List Nat := [16, 64, 2147483648, 68719476736, 274877906944, 70368744177664, 9223372036854775808]
def rf_f_153_tr : List Nat := [576610320244684992, 612489585838000128, 576610320253454656, 594624720910682240, 675680715962058752, 630506181224708096, 612643515318405120, 576610325622163776, 576601525233649664, 576601524160169984, 612491782715226240, 576460786671552512, 576601525234960384, 576601525233649664, 612652313559435264, 576610320244684800, 666682314947823744, 576601524160432256, 594615922669389888, 675680722404509696, 612491922301671552, 576605922206418944, 576601528454875136, 576601524160170048, 666699904986384512, 576605922198182208, 594615923743131712, 576601524160432256, 594615922669389888, 676252463082244096, 576603723183827072, 604190472608417826, 576603860622268416, 140773500913765, 9572486291267618, 576603689385590816, 9572485678762018, 9572692365811749, 8781856]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_153 : LowU true 11574339349564641360 tabT 5 :=
  prove_lowU_T true false 11574339349564641360 tabT 2350896598220820480 rf_f_153_pts rf_f_153_mpts rf_f_153_Z rf_f_153_L 4 rf_f_153_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_154_pts : List Nat := [15, 20, 22, 46, 47, 52, 54]
def rf_f_154_Z : List Nat := []
def rf_f_154_L : List Nat := []
def rf_f_154_mpts : List Nat := [32768, 1048576, 4194304, 70368744177664, 140737488355328, 4503599627370496, 18014398509481984]
def rf_f_154_tr : List Nat := [576601524151666752, 594615923743131840, 576605922207467520, 576601525233649728, 639651918943094848, 594477384205223936, 576601524160694272, 576601489800169664, 594615922669389888, 576601525233649664, 576462985695737856, 576619116346214400, 594615922669389824, 576605922207205376, 576610320254502912, 576601525225404608, 594615923743131648, 576605923280160768, 576601525233649664, 639651920016836672, 576605922198182208, 630644685328615488, 576605922206418944, 576601525233911808, 639651918943094976, 576462985695746112, 630644719688615936, 594615922669389888, 576614721520666624, 666673516707579904, 9853823745001472, 9009604973432864, 585470219837898784, 9851659627137024, 9009398814998560, 9009467534479392, 576603723183554593, 603908996557965345, 594618121692776448, 585890202149456097]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_154 : LowU true 67817877217013760 tabT 5 :=
  prove_lowU_T true false 67817877217013760 tabT 45088772842352640 rf_f_154_pts rf_f_154_mpts rf_f_154_Z rf_f_154_L 4 rf_f_154_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_155_pts : List Nat := [5, 14, 21, 37, 53]
def rf_f_155_Z : List Nat := []
def rf_f_155_L : List Nat := []
def rf_f_155_mpts : List Nat := [32, 16384, 2097152, 137438953472, 9007199254740992]
def rf_f_155_tr : List Nat := [9147972755652608, 576608121221425152, 604190471534673954, 576603791894382592, 585608725042301024, 9009398831779840, 9009467534475296, 9572348801974307, 9009398815010848, 576605923271901217, 594615922669389824, 576610320253454336, 576601526307391616, 603908994947614720, 9009398277998656, 9009467534479392, 9009398815002656, 9009398831775776, 9433845736804384, 594615922669387776, 594615922669651968, 576601524159907840, 594615922669389888, 9147972772431872, 140771856484416, 576601525233911872, 576601524159907904, 594615888309651520, 594475151408498688, 594615922669652032, 576601525233911808, 576605922206418944, 576601525233649664, 594475151408498784, 576605922206681152, 576601525233649728, 576605922206418944, 576601525233649664, 9147972772431968, 594615922669389888, 576601525225261120, 594475185181034560, 576605922206418944, 9147972755654656, 576605923280420864, 140772930226176, 9710921064908800, 576605923280420864, 576605922206681088, 603623121924392960, 594620286347913216, 594615923743131712, 576605922206418944, 576608259742763008, 594475186255036448, 576601525225261056, 576601524160169984, 603908996557965345, 8521728]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_155 : LowU true 13848780169779658800 tabT 5 :=
  prove_lowU_T true true 13848780169779658800 tabT 13839772833083850768 rf_f_155_pts rf_f_155_mpts rf_f_155_Z rf_f_155_L 4 rf_f_155_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_156_pts : List Nat := [4, 6, 15, 20, 22, 30, 31, 36, 38, 46, 47, 52, 54, 62, 63]
def rf_f_156_Z : List Nat := [13889313184910729408, 13889313185179156672, 13889313185447592128, 264914656620784, 70372786499824, 13889313184910721216, 264913582878960, 4042322160, 3472487244377407680, 3472328298653073600, 17361376563513323760, 11574427652744826960, 67555029229301760, 11574339349564641360, 67817877217013760, 13848780169779658800, 61680, 211930866303168, 3233857728, 17361376563513262080, 264913582817280, 4042260480]
def rf_f_156_L : List Nat := [6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 3, 3, 3]
def rf_f_156_mpts : List Nat := [16, 64, 32768, 1048576, 4194304, 1073741824, 2147483648, 68719476736, 274877906944, 70368744177664, 140737488355328, 4503599627370496, 18014398509481984, 4611686018427387904, 9223372036854775808]
def rf_f_156_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_156 : LowU true 17361641481138401520 tabT 6 :=
  prove_lowU_T true false 17361641481138401520 tabT 3503853974662967456 rf_f_156_pts rf_f_156_mpts rf_f_156_Z rf_f_156_L 5 rf_f_156_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_142⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_143⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_144⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_145⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_146⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_76⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_147⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_148⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_150⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_151⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_152⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_153⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_154⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_155⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_149⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_157_pts : List Nat := [15, 26, 27, 30, 31, 40, 41]
def rf_f_157_Z : List Nat := []
def rf_f_157_L : List Nat := []
def rf_f_157_mpts : List Nat := [32768, 67108864, 134217728, 1073741824, 2147483648, 1099511627776, 2199023255552]
def rf_f_157_tr : List Nat := [576603791903053888, 587016099925592101, 576608465901193216, 9290941982574624, 2199577034784, 9290873808486432, 145171513608224, 9290873791713312, 9290873875595296, 585608725017006112, 10416773698422848, 9009742412386336, 639513415366213664, 9288709673715712, 9009467534475296, 9009467534495776, 594631315832569889, 9009742412382208, 621498948221272097, 9288709673715712, 9009467534475296, 621637522035986464, 9007238991710208, 9007199791747104, 675680721859379233, 9853823745001472, 9009604973432864, 2085]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_157 : LowU true 3674993374449945600 tabT 5 :=
  prove_lowU_T true false 3674993374449945600 tabT 3674990072492477440 rf_f_157_pts rf_f_157_mpts rf_f_157_Z rf_f_157_L 4 rf_f_157_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_158_pts : List Nat := [26, 30, 40, 42, 46, 58, 62]
def rf_f_158_Z : List Nat := [360293467831665920]
def rf_f_158_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_158 : LowU true 6124988953138320640 tabT 4 :=
  prove_lowU true false 6124988953138320640 tabT 1224996691116053760 rf_f_158_pts rf_f_158_Z rf_f_158_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, trivial⟩
    (by decide +kernel)
def rf_f_159_pts : List Nat := [26, 30, 41, 42, 46, 58, 62]
def rf_f_159_Z : List Nat := []
def rf_f_159_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_159 : LowU true 7349986743765984768 tabT 4 :=
  prove_lowU true false 7349986743765984768 tabT 2449993382232090112 rf_f_159_pts rf_f_159_Z rf_f_159_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_160_pts : List Nat := [15, 27, 31, 40, 43, 47, 59, 63]
def rf_f_160_Z : List Nat := []
def rf_f_160_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_160 : LowU true 11024980115648977152 tabT 4 :=
  prove_lowU true false 11024980115648977152 tabT 1224996691116038400 rf_f_160_pts rf_f_160_Z rf_f_160_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_161_pts : List Nat := [27, 30, 41, 43, 46, 59, 62]
def rf_f_161_Z : List Nat := [720586935663331840]
def rf_f_161_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_161 : LowU true 6485282420969986560 tabT 4 :=
  prove_lowU true false 6485282420969986560 tabT 1297054285170760192 rf_f_161_pts rf_f_161_Z rf_f_161_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, trivial⟩
    (by decide +kernel)
def rf_f_162_pts : List Nat := [15, 26, 31, 40, 42, 47, 58, 63]
def rf_f_162_Z : List Nat := [360293467831665920]
def rf_f_162_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_162 : LowU true 11889684438444975360 tabT 4 :=
  prove_lowU true false 11889684438444975360 tabT 2377935788177368320 rf_f_162_pts rf_f_162_Z rf_f_162_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, trivial⟩
    (by decide +kernel)
def rf_f_163_pts : List Nat := [15, 26, 30, 41, 43, 47, 58, 62]
def rf_f_163_Z : List Nat := [186916976765440]
def rf_f_163_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_163 : LowU true 6125082411626703360 tabT 4 :=
  prove_lowU true false 6125082411626703360 tabT 1225014283302087168 rf_f_163_pts rf_f_163_Z rf_f_163_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, trivial⟩
    (by decide +kernel)
def rf_f_164_pts : List Nat := [27, 31, 40, 42, 46, 59, 63]
def rf_f_164_Z : List Nat := []
def rf_f_164_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_164 : LowU true 12249884447788258560 tabT 4 :=
  prove_lowU true false 12249884447788258560 tabT 2449975790046041344 rf_f_164_pts rf_f_164_Z rf_f_164_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_165_pts : List Nat := [15, 27, 31, 40, 42, 46, 58, 62]
def rf_f_165_Z : List Nat := []
def rf_f_165_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_165 : LowU true 6124988954564405760 tabT 4 :=
  prove_lowU true false 6124988954564405760 tabT 1224996691401255424 rf_f_165_pts rf_f_165_Z rf_f_165_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_166_pts : List Nat := [26, 30, 41, 43, 47, 59, 63]
def rf_f_166_Z : List Nat := []
def rf_f_166_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_166 : LowU true 12249977904850556160 tabT 4 :=
  prove_lowU true false 12249977904850556160 tabT 2449993381946873088 rf_f_166_pts rf_f_166_Z rf_f_166_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_167_pts : List Nat := [8, 9, 14, 24, 25, 56, 57]
def rf_f_167_Z : List Nat := []
def rf_f_167_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_167 : LowU true 14051445245434970880 tabT 4 :=
  prove_lowU true true 14051445245434970880 tabT 13835272463270838272 rf_f_167_pts rf_f_167_Z rf_f_167_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_168_pts : List Nat := [15, 27, 31, 41, 43, 47, 59, 63]
def rf_f_168_Z : List Nat := [720586935663331840, 186916976765440]
def rf_f_168_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_168 : LowU true 12249977906276641280 tabT 4 :=
  prove_lowU true false 12249977906276641280 tabT 2449993382232074752 rf_f_168_pts rf_f_168_Z rf_f_168_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_169_pts : List Nat := [12, 13, 14, 28, 29, 56, 57]
def rf_f_169_Z : List Nat := []
def rf_f_169_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_169 : LowU true 1080880407269928960 tabT 4 :=
  prove_lowU true true 1080880407269928960 tabT 864707624350810112 rf_f_169_pts rf_f_169_Z rf_f_169_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_170_pts : List Nat := [15, 26, 27, 30, 31, 40, 41, 42, 43, 46, 47, 58, 59, 62, 63]
def rf_f_170_Z : List Nat := [3674993374449945600, 6124988953138320640, 280375465148160, 7349986743765984768, 11024980115648977152, 6485282420969986560, 11889684438444975360, 6125082411626703360, 12249884447788258560, 6124988954564405760, 12249977904850556160, 14051445245434970880, 12249977906276641280, 1080880407269928960, 186916976765440, 720586935663331840, 360293467831665920]
def rf_f_170_L : List Nat := [5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3]
def rf_f_170_mpts : List Nat := [32768, 67108864, 134217728, 1073741824, 2147483648, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 70368744177664, 140737488355328, 288230376151711744, 576460752303423488, 4611686018427387904, 9223372036854775808]
def rf_f_170_tr : List Nat := [63477008567261504, 18301405941007246, 58562257223164545, 63332111410528464, 581105092674486501, 36609822377427728, 5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_170 : LowU true 18374966859414961920 tabT 6 :=
  prove_lowU_T true false 18374966859414961920 tabT 3674990073348128512 rf_f_170_pts rf_f_170_mpts rf_f_170_Z rf_f_170_L 5 rf_f_170_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_157⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_158⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_159⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_160⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_161⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_162⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_163⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_164⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_165⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_166⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_167⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_168⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_169⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def root_f_pts : List Nat := [5, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 21, 23, 24, 25, 28, 29, 37, 39, 44, 45, 49, 51, 53, 55, 56, 57, 60, 61]
def root_f_Z : List Nat := [14757395258967649484, 14757395258984418508, 14757395259001195724, 14757395259236076748, 1103806595071, 2203318222847, 4402341478399, 8800387989503, 281470681939967, 281470682333183, 14757395258967641292, 4294967295, 281470681808895, 1085102592571150095, 12297829382473034410, 17361641481138401520, 18374966859414961920]
def root_f_L : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 6, 6, 6]
def root_f_mpts : List Nat := [32, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 131072, 524288, 2097152, 8388608, 16777216, 33554432, 268435456, 536870912, 137438953472, 549755813888, 17592186044416, 35184372088832, 562949953421312, 2251799813685248, 9007199254740992, 36028797018963968, 72057594037927936, 144115188075855872, 1152921504606846976, 2305843009213693952]
def root_f_tr : List Nat := [91501706834397760, 658652073792948288, 256204798427185997, 928304543223666944, 612556585708819147, 164738675635128488, 18581825046085641, 172263314046321225, 18520175468929937, 19444123582279695, 576524799094558786, 18300342420262926, 9713086256857089, 164662901106577999, 261209616111517705, 3384434246422542, 720616151540888674, 2572928093033033, 18436626250203748, 18304743752659010, 286011779187599, 290341483766688, 164838793053279208, 172263313903194185, 18520175468929937, 256428172717658447, 730146159414536192, 256036685507531727, 164667397954114125, 4003400447482112, 201332879852627040, 4863364878635073, 576465221237666912, 256367525614904270, 255720021911933057, 91765585143419212, 164703355628159301, 18336084265589248, 165948022967275586, 585468928901847104, 91501839270286222, 309381210190174464, 275141808282474496, 261209756117127183, 4003268686570400, 274616704451687328, 1429717315356672, 91501907421729381, 576524524137742921, 4081402731619278, 202429682413794210, 576524867612713099, 731274738529128462, 164821196520837165, 576524867612709001, 274581039064548302, 4289299013178059, 666555084150286368, 36377291892496717, 4007616807759937, 22096782108021669, 612564385940115522, 36377308382173329, 576523303376650305, 4468933979342]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem root_f : LowU true 18446744073709551615 tabT 9 :=
  prove_lowU_T true true 18446744073709551615 tabT 14723902567114702943 root_f_pts root_f_mpts root_f_Z root_f_L 8 root_f_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_65⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_66⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_68⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_93⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_94⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_92⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_120⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_141⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_156⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_170⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 0 in
theorem main_thm : HasCircuitSize 6 (fOf tabT) 11 ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → 11 ≤ t :=
  thm_nm2 (p0 := 0) (p1 := 8) (p2 := 40) (p3 := 44) witG 16 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f

end PEqualNP.Outside.V_meta_129360__k11

theorem PEqualNP.Outside.V_meta_129360__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723902567114702943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧ ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14723902567114702943 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  PEqualNP.Outside.V_meta_129360__k11.main_thm
