import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128796__k12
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

def tabT : Nat := 1421654971739996074
def witG : List (Nat × Nat × Nat) := [(0, 2, 0), (0, 2, 4), (0, 4, 3), (1, 5, 7), (2, 8, 0), (1, 3, 7), (0, 0, 10), (1, 6, 1), (0, 13, 9), (2, 14, 0), (0, 11, 15), (1, 16, 12)]
def rf_f_0_pts : List Nat := [36, 61]
def rf_f_0_Z : List Nat := []
def rf_f_0_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_0 : LowU true 3472328295419215872 tabT 4 :=
  prove_lowU true true 3472328295419215872 tabT 1166485217486045184 rf_f_0_pts rf_f_0_Z rf_f_0_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_1_pts : List Nat := [44, 45, 47, 60]
def rf_f_1_Z : List Nat := []
def rf_f_1_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_1 : LowU true 17294086451893370880 tabT 3 :=
  prove_lowU true false 17294086451893370880 tabT 16140971433240035328 rf_f_1_pts rf_f_1_Z rf_f_1_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_2_pts : List Nat := [52, 53, 55, 60]
def rf_f_2_Z : List Nat := []
def rf_f_2_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_2 : LowU true 17361376563513262080 tabT 3 :=
  prove_lowU true false 17361376563513262080 tabT 16158915463005339648 rf_f_2_pts rf_f_2_Z rf_f_2_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_3_pts : List Nat := [36, 38, 46, 54, 61, 62, 63]
def rf_f_3_Z : List Nat := [3472328295419215872, 17294086451893370880, 17361376563513262080]
def rf_f_3_L : List Nat := [4, 3, 3]
def rf_f_3_mpts : List Nat := [68719476736, 274877906944, 70368744177664, 18014398509481984, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_3_tr : List Nat := [9150135800445184, 993959602823299, 630508416804061408, 18458635567497218, 576619116347000960, 577445916332529728, 19003961164038147, 630508451675508801, 846658850011395, 9851694531887136, 10135298721841186, 576467418696777760, 594624685485064193, 18863327794956288, 63065787996708865, 27305271773759488, 576469548933459969, 422214092587011, 576353498562657, 286012668379264, 426613774745766, 576601526307389536, 594481954066794496, 18306937372672001, 45599016616722497, 10133134066581668, 648659086581301280, 594475152423524416, 285978258311168, 36459806668099683, 10276035715147776, 45880491030611968, 703690126141440, 27303177968029728, 36028937713227776, 46724915978057728, 45599016054433792, 576467418629548032, 612496353087586305, 594484049985540097, 586171677713629185, 594635853465139200, 577164474700531970, 27021667583801536, 4194]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_3 : LowU true 17361641477096079360 tabT 6 :=
  prove_lowU_T true true 17361641477096079360 tabT 1202655301749178368 rf_f_3_pts rf_f_3_mpts rf_f_3_Z rf_f_3_L 5 rf_f_3_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_4_pts : List Nat := [4, 29]
def rf_f_4_Z : List Nat := []
def rf_f_4_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_4 : LowU true 808464432 tabT 4 :=
  prove_lowU true true 808464432 tabT 271593504 rf_f_4_pts rf_f_4_Z rf_f_4_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_5_pts : List Nat := [7, 14, 15, 23]
def rf_f_5_Z : List Nat := []
def rf_f_5_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_5 : LowU true 3233857728 tabT 3 :=
  prove_lowU true false 3233857728 tabT 3225419840 rf_f_5_pts rf_f_5_Z rf_f_5_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_6_pts : List Nat := [12, 14, 20, 28]
def rf_f_6_Z : List Nat := []
def rf_f_6_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_6 : LowU true 1347440720 tabT 3 :=
  prove_lowU true false 1347440720 tabT 1077936208 rf_f_6_pts rf_f_6_Z rf_f_6_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_7_pts : List Nat := [20, 21, 23, 28]
def rf_f_7_Z : List Nat := []
def rf_f_7_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_7 : LowU true 4042260480 tabT 3 :=
  prove_lowU true false 4042260480 tabT 3762290688 rf_f_7_pts rf_f_7_Z rf_f_7_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_8_pts : List Nat := [4, 6, 22, 29, 30, 31]
def rf_f_8_Z : List Nat := [808464432, 3233857728, 1347440720, 4042260480]
def rf_f_8_L : List Nat := [4, 3, 3, 3]
def rf_f_8_mpts : List Nat := [16, 64, 4194304, 536870912, 1073741824, 2147483648]
def rf_f_8_tr : List Nat := [9150135842654336, 4471648288772, 9851731567444100, 285944427184160, 576471748007034915, 81065102531506178, 576614718291318848, 612494054751471616, 594615925890615488, 1266946633236481, 286182261012512, 648538137626149156, 576610320253452353, 630644686419396736, 426644879706112, 285942892200032, 1139403285073956, 630515116894998816, 585470394908024996, 46023357775085571, 18025599818541184, 9009398865203393, 1280142920126626, 857928308111392, 288140816431136, 857829523193888, 27021701917454433, 55182495734055108, 72915522345506880, 63897018754144320, 612500544438796291, 431010219043072, 18456470970708065, 640355642388774977, 630644719689138211, 63052731262582787, 576601491939405827, 630653482520809538, 859852452933698, 156165011683552, 612504943089303584, 294773269610497, 36169536655200291, 9009536253833284, 27021807731220512, 36600852303581377, 18588652817491968, 4470012379201]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_8 : LowU true 4042322160 tabT 6 :=
  prove_lowU_T true true 4042322160 tabT 280031392 rf_f_8_pts rf_f_8_mpts rf_f_8_Z rf_f_8_L 5 rf_f_8_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_9_pts : List Nat := [4, 29, 36, 61]
def rf_f_9_Z : List Nat := [3472328295419215872, 808464432]
def rf_f_9_L : List Nat := [4, 4]
def rf_f_9_mpts : List Nat := [16, 536870912, 68719476736, 2305843009213693952]
def rf_f_9_tr : List Nat := [9009398286784576, 2199577034785, 9290873808490529, 9009467534479392, 594615922661132320, 594615922669389888, 594615922669389888, 585890198391621632, 2199560261632, 9009467534344224, 9290873808486432, 594615888863428640, 576605922206681088, 576605887846678528, 147438719469568, 9009467534479392, 9290942527832096, 9150136320131104, 576605923280160768, 576601525233649664, 143039599478848, 2199023386657, 9009398831775776, 576601490353946657, 576605922198028288, 603908996021094400, 9290873791713280, 9290941974315040, 576601525225392160, 594620320715900992, 2199031781376, 9009398831775744, 34359875616, 35441870848]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_9 : LowU true 3472328296227680304 tabT 5 :=
  prove_lowU_T true true 3472328296227680304 tabT 1166485217757638688 rf_f_9_pts rf_f_9_mpts rf_f_9_Z rf_f_9_L 4 rf_f_9_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_10_pts : List Nat := [29, 30, 31, 46, 61, 62, 63]
def rf_f_10_Z : List Nat := [17294086451893370880]
def rf_f_10_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_10 : LowU true 17294086455919964160 tabT 4 :=
  prove_lowU true true 17294086455919964160 tabT 1153115018921832448 rf_f_10_pts rf_f_10_Z rf_f_10_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_11_pts : List Nat := [7, 14, 15, 23, 39, 47, 55]
def rf_f_11_Z : List Nat := [3233857728]
def rf_f_11_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_11 : LowU true 13889313184910721216 tabT 4 :=
  prove_lowU true false 13889313184910721216 tabT 13853143100639150144 rf_f_11_pts rf_f_11_Z rf_f_11_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, trivial⟩
    (by decide +kernel)
def rf_f_12_pts : List Nat := [12, 14, 20, 28, 44, 52, 60]
def rf_f_12_Z : List Nat := [1347440720]
def rf_f_12_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_12 : LowU true 5787213827046133840 tabT 4 :=
  prove_lowU true false 5787213827046133840 tabT 4629771130356367440 rf_f_12_pts rf_f_12_Z rf_f_12_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, trivial⟩
    (by decide +kernel)
def rf_f_13_pts : List Nat := [4, 6, 22, 29, 30, 31, 36, 38, 46, 54, 61, 62, 63]
def rf_f_13_Z : List Nat := [17361641477096079360, 4042322160, 3472328296227680304, 17294086455919964160, 13889313184910721216, 5787213827046133840, 3472328295419215872, 808464432, 1347440720, 17294086451893370880]
def rf_f_13_L : List Nat := [6, 6, 5, 4, 4, 4, 4, 4, 3, 3]
def rf_f_13_mpts : List Nat := [16, 64, 4194304, 536870912, 1073741824, 2147483648, 68719476736, 274877906944, 70368744177664, 18014398509481984, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_13_tr : List Nat := [36319138972962945, 640505107762909313, 18034189752606784, 720725508321452098, 576636708534093952, 576605892670147072, 576601526309488640, 1275438353631232, 576601525233647904, 18014677757855744, 576480577873518658, 857862305759523, 585470393817512484, 82052155280326688, 81065071467299011, 993996167971104, 576601526299529345, 55028362778790080, 17802698700928, 1268836486090881, 868785985702115, 622060085681731746, 10284832378716195, 91338634289100832, 631770590060085252, 1416241860335616, 1427166161412128, 9594339043713059, 9570287754676451, 90936208754868260, 9288882554671108, 90929958486823203, 55309868365514880, 81065073590419651, 99923997911959552, 36310581234381123, 594494942559092865, 109924813161629696, 1279838087022592, 81065074688524576, 576487588342006022, 576605890003079168, 576480543589009408, 36310278539591940, 859887416389761, 73328632768770336, 1134766883620864, 612643517458690082, 9854098195089664, 612509341068689443, 1279835931549700, 36319136816562464, 1279868050343936, 612639120493117728, 10133307484803072, 9570360198443234, 612509341068689441, 18581746543239232, 9009467065647362, 9009398848561184, 9290873791709216, 9291011230662688, 720725478792626208, 612630323326879872, 612643517466413056, 594615925890615488, 640355881262778368, 65456165458804996, 612650666431490176, 658238068330858722, 72921947692730368, 18034189795608704, 567486512635970, 117658877297831970, 594501958388285446, 594615922669388166, 109929176908187648, 630644691871992000, 631770589598318982, 1134766883739712, 576601494120570944, 612513739115208708, 81065102538704896, 73203285229568261, 1134766883602691, 99644340863905824, 1266671763327104, 9007508493455648, 81911555356237859, 613474715532544128, 36310512522893312, 54610682041086081, 63050604239128576, 55028395536287872, 73324236264980676, 612647882269523972, 576605891135537347, 9007337801254944, 576601494154383489, 576601524160169984, 9009398831663616, 9009398815006760, 9853961234423842, 9009467534487584, 1145725484400672, 90938546256611489, 99079578358384640, 630526147537143808, 90929989582587904, 55591345489709248, 63754086125666501, 630512814808795648, 567486512758789, 1266641774850336, 9009604521111904, 55463976130445347, 576601524160692547, 630526147528765636, 1552544787335168, 612503090373591392, 576610288049590306, 576605926501386240, 594629116811020288, 576614718299441152, 630653519003125760, 612643517466675328, 576614720447449216, 9147971681650720, 576605925419782273, 612630321178871808, 576601524162004992, 109361862134991040, 9007476297437184, 648659118198096160, 109920410813360256, 630644722909579264, 576605922208516096, 612630321178871872, 576478483035982016, 576636710681577600, 81628061082061312, 594615893133117568, 18581780877543424, 9009398814884098, 11261198628683809, 9853961234423842, 9009467534487584, 621499021168607264, 9440406887596035, 576478483035980067, 72625080550574080, 9009398814884100, 9853823745130529, 576480750241718312, 9572554926850052, 9854098673377315, 9853961217671203, 585470155413391392, 9009398311821376, 9853961234415650, 36319136809889826, 9288983477487744, 576487557731319840, 630644719681562688, 576601524160694272, 576601525233649728, 18581785768118272, 866624610250946, 90940606825628002, 1005228565078019, 9851762731387042, 99923997912088611, 18581784677593411, 9851906042245122, 648667918579150880, 36319136816564352, 594629116808923200, 9009467534358656, 9853961217638432, 9851762731386912, 18016597635108899, 630519341548314690, 117377264370321472, 36319136809771206, 9007409188192259, 9853891979522273, 26526825580771, 81066992383561857, 612647913364916288, 576480543588221318, 1717506418950532, 18581746611269664, 594494942559215618, 1715547385366528, 630532535236562976, 63332008306409478, 9007409188192259, 55747507807871395, 9288812777963526, 9009467601584160, 9289093578096672, 36310306356224417, 630644719688614017, 576601524160169984, 36312505387843974, 36319136817610881, 576605922206417284, 576601525233649664, 1266671764113408, 9291011297787938, 603766230763044896, 9009467031298112, 9009398831808544, 63615819208343584, 576612587996198912, 11259207391645699, 859887349280993, 586453149411065890, 18155140326629440, 576601524152574018, 720716712235763776, 11261198628687876, 9572348768419874, 9009605006995490, 9009398831775779, 81065070335365152, 11261198628687876, 81911417783058466, 1266642227054592, 9572623679897632, 9290873842040867, 18166269090070560, 101333191226302530, 576610288049590272, 612511749026875392, 90929989582587904, 55591342268483776, 567486512648389, 54911810251391010, 99081391362416645, 9009398865219779, 63052731297050976, 576610291304650752, 630526147536357376, 55464142517307392, 720591507489196544, 576610288049590312, 54909820122300419, 63052594343452677, 9851971055145155, 576485079535194144, 585468163137077253, 9009673189728320, 11261748418084898, 9290873791709219, 9009536337838112, 9853961217638432, 9009398815010850, 731837139007963169, 9009535750774848, 9009398831775776, 18017147390935076, 1266671755993154, 117659014703218721, 81065102531493894, 630530784943407366, 576601525234434310, 630644691872516096, 26843554775430, 63334343711920257, 145139309871107, 576601525225787521, 576601524160170176, 18014817320724544, 55032794648944706, 594488760549509120, 36319137353435136, 612498416299149504, 9009467072972800, 9007618584625184, 109795032663457825, 1829593900386304, 9009535750774848, 10133309095018528, 859887349293474, 63334068885532704, 567486512652486, 63334069320155170, 576487589416011776, 117940214323742784, 720589553831903238, 594615922669389952, 109924813161629696, 576601524160169984, 109920410813360320, 36319137489750016, 594615922669390016, 576487455197235200, 630644719689140416, 630653519003125888, 109801906238918656, 576605922199627840, 81065243198883840, 11261748434829318, 11261336101224483, 18581747079979048, 612502985064317122, 9288916897904768, 8866976890912, 594493022239461505, 576610322400413696, 576601524159907840, 612630321178871872, 576601524159907904, 612652311411427392, 81628052492126208, 594624689259694208, 621778532799875072, 90934219077066816, 576485491851933696, 9851971055255557, 866627226841120, 731835182650243616, 868820378198080, 576614689351160163, 99079570841405632, 9719686095460544, 36310306355941505, 594494942559092865, 109924813161629696, 109353033283946496, 81909637552668676, 9009398815010822, 9009948570812449, 9853961234423842, 9572486240940066, 621498982497136674, 567486521147424, 9572554960412708, 567486512758816, 576480887185604896, 9009398831775748, 11261198679015456, 9009467534508064, 9572348768419873, 81909461459030306, 9871622182412291, 117938153788278816, 9288812777963526, 1717575222427680, 1717505984323872, 9009398815002656, 1717643396514211, 117940214367391779, 36310584455737350, 73192360921530497, 720716712236024068, 576601532743051456, 630530782796187648, 18014710969952768, 576601525226315842, 594615894853290304, 630521852485173638, 1717987455422468, 18161802382802979, 9572898557665346, 11261198628687912, 576476283509284898, 985199487748227, 63616093566537857, 9570359141629955, 18170563529015522, 36319137345052738, 9009467065761796, 9009398848585760, 81065102531506208, 9572623646214144, 9853823795470372, 81066992852930592, 612505529831532672, 640223669956640994, 576621454956824576, 81628022495250656, 36319136884195587, 55182499022909635, 91338634774462787, 72924221264648192, 630512814808647808, 576480543589007750, 630521957200183684, 36319136809773184, 81065003226120195, 567486512762883, 576480750208155681, 1715448661016580, 594633483742355520, 862226571329731, 18581751374823713, 1266644441772034, 81909499618656544, 10135436194236416, 9572486240935972, 612639086158815296, 862226571329731, 576478555479752993, 576480548344580164, 576601491956568068, 36319136816564480, 9290873825159168, 9009398814998560, 9007478495903777, 9009467534479392, 36312575173066784, 630653524371832961, 81065104678985732, 603484690287966208, 54610682041991202, 55318632297138432, 621780491348082691, 576482950859198500, 1002756769320965, 54909888841515040, 99081391362416645, 576601527374065861, 576614689351161856, 1420915933972672, 576474084989469024, 55465964111675587, 576605922206941507, 1271039821361413, 1266641774850337, 90941156540821856, 612498416299169792, 90929989582587904, 857859589421376, 1717643405701475, 90940812994162720, 99079540819898691, 9009535750774848, 55745586398625827, 55465964111802371, 576605923280159043, 55591342268483776, 90929958520377541, 594635713880139904, 90929995488168226, 576603723184093376, 55464146275141667, 55039353114494976, 54610682050676992, 594635713880139904, 9852008055965986, 55463973998825601, 9853823795351875, 866626741481824, 630528137758900264, 63050604196667456, 1266641774850309, 1266641774850336, 54909959708881248, 9150136362872837, 99644581834000608, 36319136901235011, 1717780811102400, 90938619288891749, 54610682042527749, 9009398865211779, 90938619288891747, 18170703107608773, 36312714759905346, 18014707755516033, 1266671755993154, 9009536320942306, 1266640667934752, 63050637457228064, 576478483035979780, 648667883680843968, 55309867291773056, 9007508493565956, 1266674984550624, 612643517458690082, 630653517929384192, 81628054632407044, 630653517929384064, 612498416299280384, 576614718299441152, 666673516707578118, 630644719688353920, 630644719688353856, 612647913364916224, 1266674985076992, 9009398815002656, 10133237708097763, 11261336201863200, 9009398815010856, 9572692365803553, 9572486207373344, 9009398865338403, 9009398815002656, 576478483035981856, 9007476297437184, 648659118198096160, 81065102531913856, 117658739357009920, 81066992384225286, 612647915513186432, 1279869124610176, 612509340607709474, 81065102531493892, 630653517929383936, 576469619280324736, 576636708525047813, 55591345489709184, 99362935075254595, 9009398865219779, 1023095621300577, 18581790130190498, 99081597520846850, 594488691822702787, 99926022006507584, 576601527374065861, 55463974023989312, 108653877577908421, 612630324400097472, 9289126285674688, 9572348768419872, 9572486240927779, 576614686096101411, 612643517465888960, 9289093577992512, 18016598069739552, 594501958421717058, 576601525233648006, 28587412162560, 1829593892262017, 117658739825311777, 9007618567831558, 11261198194061344, 1717506553290786, 36319137378738208, 576610288049590272, 576601525233649664, 576605894383003648, 630644719688353792, 576605922206418944, 576601524160170176, 109924811007355072, 9852073579407552, 576605894381932673, 630653515781376000, 630653517929383936, 996158097985571, 640357876803582240, 1844980621115427, 18581783587207330, 612665475075284994, 576605925428169216, 1704380520728576, 18581750317869218, 720589377194950850, 989594825537664, 36319137353564194, 36312677286543366, 9009398831669377, 567486512758816, 576487588334428578, 630644719688353856, 36319136809877510, 9009467106525574, 9007618584608800, 117940214801916321, 9572486341591046, 117658739390681128, 576476317273704512, 119499357765501156, 18168337125081478, 109353062812885058, 1152599572226052, 109803828321849376, 9007337801255104, 10135435732844836, 9007618567839780, 109922644296491424, 18581746610995206, 63228515759820802, 576485251872098496, 99782914216036386, 36310484698814528, 9007548271964289, 109801840774504800, 730709247864082432, 621496958016163843, 871022648758275, 1717574703014113, 630512814808762528, 9852038666522630, 11261336067649568, 9009604973461538, 9572554960404515, 9009467584700837, 9570568554807328, 36310279025353122, 585608728297341057, 594635713878833152, 63754086125668642, 109804002175256832, 576608397174638592, 604186041343017186, 117234334344820928, 109071560020203584, 576619084142612486, 576601528455923712, 10135298721845252, 612647885976134050, 576487590489229568, 109361863208732928, 117094009624723462, 82058753968967680, 576603929341724672, 65442971319009568, 612650666431490048, 594504322232377762, 55309836723685444, 109801941663885312, 109804002167367680, 36319136910424256, 9007478964617220, 648659118198096160, 612507588186630272, 1266641792016388, 9570430604542242, 36310279025353122, 585608727223599233, 594631315832322048, 612505530896494818, 594503772476563874, 630519512794149092, 594503772476563875, 26600931864963, 576621523667259521, 657666318039779360, 9158931911157824, 1715687533861412, 621497131382892640, 1559108034625568, 1836253240125667, 36310687636021601, 576601524160430209, 612511749019283653, 99081390917681350, 594501988991119557, 866626741481670, 36319137345069472, 576610288049590272, 576601525233649664, 576605894383003648, 630644719688353792, 576605922206418944, 9009398815002630, 9572348818759712, 604753392539148322, 576476454704785408, 612516356957145186, 630530755449586082, 18581784635638147, 63754118271074690, 576608258661173248, 18016597566562368, 73324265793921090, 1266642227054592, 81066992852930592, 576480681522120832, 9009398831775748, 612498416299149344, 585470188699281635, 567486521413667, 594490750671126561, 1842815856281600, 117515809277870497, 853291906906112, 63050636376018984, 594503738225068096, 621918997608139297, 576639116937017344, 722405562683230214, 9007615900393536, 9009948570828835, 9009398815002656, 11261748418060328, 567486513807392, 612665505551745443, 576601525235746944, 576601524160169984, 1134766883604608, 576480543581012000, 576614718292230148, 36319136816564224, 36312505379862656, 576480543588221057, 9853961183969668, 9007618584616994, 18170529697522081, 9853961183961154, 9009536253960226, 576480887185604899, 9009398831775748, 18155171507077536, 9570359158251586, 65304393695625504, 576474255681403008, 9853960680906816, 576480543580758050, 9442640227993600, 81065240506282274, 18161802382802950, 9572898557665346, 63052594343448610, 576489442686547968, 9570357531381763, 594490613232054498, 36310276324466752, 594494942559092865, 109924813161629696, 109353033283946496, 9007618567831556, 18581746584912160, 54907686597042178, 612630291642599424, 18581746577448963, 82193030198722562, 576480543588221187, 1279865903384576, 576480543588221216, 18155170365966400, 117940214852231234, 140771856484416, 576601496301867137, 594615922669389888, 576614718299441152, 9009398865217536, 11261336101224480, 9853823745130529, 158331839189024, 576601496301867137, 594615922669389888, 576614718299441152, 9009398865217536, 9572623713443872, 586314576048554017, 576489373974825152, 18190358496149928, 36310277901262914, 576601524160430209, 576601527374065861, 36310275301595136, 576601524160430209, 576601527374065861, 9570496111466496, 613483550835224931, 54900953144625280, 101331369581347141, 720725685539451075, 36319137370475011, 594629118958504064, 612665505550960640, 109071589983402112, 36310512515553280, 859956202975361, 720591471032274976, 18581783025813568, 576601524160692610, 1829621716748352, 9009604537618561, 9572898557788195, 36312578946891816, 36319137345060993, 90929960046309636, 55028392315062400, 9570496078428352, 73478374051422240, 72924221264644096, 862155662690304, 9007546125005024, 73042761305161761, 576601526300324037, 81065073590421504, 862295300003840, 36310581234381090, 55323033615466625, 54903013689278787, 55464111454836928, 36319136883671300, 55309871587788800, 81065071443718467, 72924220779409731, 1271344680423619, 621496960156061984, 621496958569152707, 9851969947045921, 1420780634640513, 63897019307130914, 576614689351160003, 612507350980364288, 55464142517569536, 55459437388902405, 612511749010096323, 90929989583112192, 55591344415967360, 576605922207203651, 81909429834633413, 9308534722396197, 18038794008811552, 10414993518370882, 55464111454826723, 36310653175353540, 630644719689138305, 55464111438061763, 640355783595544773, 9007476297437219, 576601494154383489, 11261198628687876, 576480544049725474, 10135436227791040, 81067130291892258, 1266642227054592, 81066992852930592, 1143630639400960, 612665507691245600, 720725508328786432, 576605892670259204, 576601526309488640, 1275438353631232, 612639119419900194, 55318633413363904, 90639479061225476, 72915423654054080, 81346578581573827, 576474293346250949, 648659085994496004, 612509478046140672, 648676712524046598, 1266643946965120, 720730184467112228, 576605890003079208, 612505080000415744, 63613587403448324, 18029997941989382, 55032794648944706, 864353629522048, 36319137353564200, 630530474657450176, 720725508329572352, 576478793324038272, 630644719688353856, 576487588341219718, 36319137395401094, 9009398815002630, 18016598069633444, 117375484149375042, 9009398831775750, 9851933424234528, 11261198194053152, 612518137295937570, 9852071398367620, 648676710376018049, 10135573633198080, 1708641171935266, 1704243125315681, 1559176241487936, 730429800631634464, 63202127472889861, 73773211209574400, 9007545016913923, 72915630844293472, 36319136809771395, 55039421843652611, 54907480446730243, 73760054129471875, 72625080559089664, 585468228600860672, 1134766883733508, 117095858591367200, 9009398831808518, 117377264413974565, 10284900553981958, 730709282743400992, 585468370427453476, 81065071467299078, 594501848330690849, 18041027308315041, 18016597600903234, 576601524152574018, 594651079224854592, 109924814235371520, 1266643946964992, 117940764591423522, 1279865895649286, 117659289614712866, 81065102531493894, 576487588341219590, 576478483035979780, 621778503322304800, 996157595713572, 1715687533988388, 1139403285096992, 109353032848904480, 109084754159741056, 9007478461440064, 720725516919243043, 9007508493985920, 720725516919243043, 81065111121848448, 117658739357009920, 73203491380801542, 63758482436263936, 857897849323715, 109353032848781600, 72919823806904384, 99787279455227904, 648661454660208640, 73484760198693224, 109638907993260294, 90639479061098886, 72915423653267456, 55309836246601923, 81065004871463235, 109953911658512390, 9994560798076934, 18581780869681281, 11261336067653634, 9009536388202530, 9853961217638432, 9009398815010850, 648661283389964321, 9572348265242688, 9009467534483488, 630644692350009376, 612630321178872000, 576605924354951424, 612630323326355456, 567486522067204, 567486512771104, 576605892670259234, 576487589416011776, 109353062820218944, 117094009624723462, 36319136817088512, 612630321178871936, 576601526308438211, 630644688600696832, 993992879638528, 36319136817086690, 576601527381133440, 9009536321069059, 9853823745130528, 9009398815010848, 576480750208163872, 612630323326355584, 612643517466413056, 594615922669390016, 9009707524032512, 576610324540035201, 576601525233649664, 109221157940496384, 576601525233649664, 576601524160169984, 9851933430909120, 10135436160794656, 9009398831783972, 36312608567078944, 567486512648321, 54911810251391010, 99081391362420741, 9009398848442563, 18581746561069408, 99081391362416642, 9009398848442563, 9009604521111904, 576482954114891808, 9583690259368192, 36319137412301028, 90929823681216517, 55464111421278336, 18161802358431780, 9009398831652930, 9572623679893539, 63050672933847074, 18029791781715974, 55032794648944706, 1002757885528192, 18161801855373346, 576483123194241090, 99079330348664872, 99362866339127301, 9009604528703488, 9009398865342496, 612634721365401633, 36319137354088451, 9290873808486405, 1552546934292712, 576485010815713314, 9009398865221632, 657807370219159777, 18581781447967045, 9853823745142786, 9009398949106016, 864285530009889, 1134766883735840, 81065141218844736, 576614689837023237, 73484760206542848, 36310275770566656, 576483023319482497, 9009398831667200, 81065073614782755, 594490681499596864, 594494942090760196, 36310483615744003, 36319137345065089, 576476282989850949, 630644719689140224, 576601527374065861, 612502955040200704, 18155141418201411, 576605922199347266, 63050606361466944, 63052731330081091, 576614689351161856, 91492908481644544, 630512814808760325, 54909991877871616, 55591342261043205, 55464111438049603, 1134766883733509, 81065141218844736, 576601527374065861, 81065073590421504, 36310275301595136, 54909891474636929, 81066992852930565, 99079501040865475, 55463975089877315, 1148099586963456, 91492908481380576, 63628737951051974, 90639479069087744, 55472699191068864, 10414786848751939, 1420781171114016, 1420781087121827, 1420915926380770, 9851969947045923, 55463976615686176, 108953015691509955, 117938362112151558, 91501569242435590, 10133237708097728, 90929961187278880, 73478374640085184, 630526149643219139, 576601494120570944, 857830647939396, 594493158621720864, 36310277449076933, 621497135661076609, 657525926237589829, 63050604214497605, 65460527526322240, 576474155881992195, 857864436461794, 576482881082491105, 576483092080886120, 54901164176572770]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_13 : LowU true 17361641481138401520 tabT 8 :=
  prove_lowU_T true true 17361641481138401520 tabT 1202655302029209760 rf_f_13_pts rf_f_13_mpts rf_f_13_Z rf_f_13_L 7 rf_f_13_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_14_pts : List Nat := [4, 6, 16, 22, 29, 30, 31, 36, 38, 46, 54, 61, 62, 63]
def rf_f_14_Z : List Nat := [17361641481138401520]
def rf_f_14_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_14 : LowU true 17361641481138467056 tabT 9 :=
  prove_lowU true true 17361641481138467056 tabT 1202655302029209760 rf_f_14_pts rf_f_14_Z rf_f_14_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_15_pts : List Nat := [4, 6, 22, 29, 30, 31, 36, 38, 46, 54, 61, 62, 63]
def rf_f_15_Z : List Nat := [17361641481138401520]
def rf_f_15_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_15 : LowU true 17361641481171955952 tabT 9 :=
  prove_lowU true true 17361641481171955952 tabT 1202655302062764192 rf_f_15_pts rf_f_15_Z rf_f_15_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_16_pts : List Nat := [4, 6, 22, 29, 30, 31, 36, 38, 46, 54, 61, 62, 63]
def rf_f_16_Z : List Nat := [17361641481138401520]
def rf_f_16_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_16 : LowU true 17361641481205510384 tabT 9 :=
  prove_lowU true true 17361641481205510384 tabT 1202655302096318624 rf_f_16_pts rf_f_16_Z rf_f_16_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_17_pts : List Nat := [4, 6, 22, 29, 30, 31, 36, 38, 46, 54, 61, 62, 63]
def rf_f_17_Z : List Nat := [17361641481138401520]
def rf_f_17_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_17 : LowU true 17361641481272619248 tabT 9 :=
  prove_lowU true true 17361641481272619248 tabT 1202655302163427488 rf_f_17_pts rf_f_17_Z rf_f_17_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_18_pts : List Nat := [4, 6, 22, 29, 30, 31, 36, 38, 46, 48, 54, 61, 62, 63]
def rf_f_18_Z : List Nat := [17361641481138401520]
def rf_f_18_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_18 : LowU true 17361922956115112176 tabT 9 :=
  prove_lowU true true 17361922956115112176 tabT 1202655302029209760 rf_f_18_pts rf_f_18_Z rf_f_18_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩
    (by decide +kernel)
def rf_f_19_pts : List Nat := [48, 61]
def rf_f_19_Z : List Nat := []
def rf_f_19_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_19 : LowU true 3689292519746568192 tabT 4 :=
  prove_lowU true true 3689292519746568192 tabT 1383168035556163584 rf_f_19_pts rf_f_19_Z rf_f_19_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_20_pts : List Nat := [49, 51, 56, 57]
def rf_f_20_Z : List Nat := []
def rf_f_20_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_20 : LowU true 1085086035219578880 tabT 3 :=
  prove_lowU true false 1085086035219578880 tabT 866098503338688512 rf_f_20_pts rf_f_20_Z rf_f_20_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_21_pts : List Nat := [49, 51, 52, 53, 55, 56, 57, 60]
def rf_f_21_Z : List Nat := [3689292519746568192, 17361376563513262080, 1085086035219578880]
def rf_f_21_L : List Nat := [4, 3, 3]
def rf_f_21_mpts : List Nat := [562949953421312, 2251799813685248, 4503599627370496, 9007199254740992, 36028797018963968, 72057594037927936, 144115188075855872, 1152921504606846976]
def rf_f_21_tr : List Nat := [55039421816924352, 36743479628294144, 621496818387540032, 10414610234736705, 28431309747658790, 10979792371458049, 10698591752822817, 612496559329910818, 576623480653611009, 594637879633250368, 612656709458462720, 27303175830112384, 612661074780494208, 2337015859559, 576465254503428326, 612630323326355520, 576476282956034113, 54606181989486593, 9007269601618240, 18306869173030944, 27021806640572736, 70363650112, 27023797324480547, 9007302342344769, 9009742445944866, 27021668094451744, 666537248132958208, 684709907597363584, 147368918261761, 9572691845980197, 422246825603200, 63331941726290017, 36607208888205443, 9007339958435905, 9291010719088736, 666539479896563744, 10977628245065729, 19021552251310242, 613474714526552065, 685532308497375235, 27303143172079619, 4194]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_21 : LowU true 18446462598732840960 tabT 6 :=
  prove_lowU_T true false 18446462598732840960 tabT 17025013966344028160 rf_f_21_pts rf_f_21_mpts rf_f_21_Z rf_f_21_L 5 rf_f_21_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_22_pts : List Nat := [16, 29]
def rf_f_22_Z : List Nat := []
def rf_f_22_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_22 : LowU true 858980352 tabT 4 :=
  prove_lowU true true 858980352 tabT 322043904 rf_f_22_pts rf_f_22_Z rf_f_22_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_23_pts : List Nat := [19, 23, 26, 27]
def rf_f_23_Z : List Nat := []
def rf_f_23_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_23 : LowU true 3435921408 tabT 3 :=
  prove_lowU true false 3435921408 tabT 3225681920 rf_f_23_pts rf_f_23_Z rf_f_23_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_24_pts : List Nat := [20, 24, 26, 28]
def rf_f_24_Z : List Nat := []
def rf_f_24_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_24 : LowU true 1431633920 tabT 3 :=
  prove_lowU true false 1431633920 tabT 1078263808 rf_f_24_pts rf_f_24_Z rf_f_24_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_25_pts : List Nat := [16, 18, 22, 29, 30, 31]
def rf_f_25_Z : List Nat := [858980352, 3435921408, 1431633920, 4042260480]
def rf_f_25_L : List Nat := [4, 3, 3, 3]
def rf_f_25_mpts : List Nat := [65536, 262144, 4194304, 536870912, 1073741824, 2147483648]
def rf_f_25_tr : List Nat := [9150135834654848, 576465254503958528, 630644719688353984, 648659085977194564, 9009604453470337, 81909390022148131, 288347461273600, 9009604973441058, 9163329931051105, 9570219605491716, 594495079998169120, 576601527381131329, 576480818407688192, 422214092587012, 18302780868413472, 640509504744194049, 576614718300225728, 55028394454423808, 630662278605441216, 36314738770837699, 9007339428519937, 55030556987756704, 9994560747747328, 9009673173078019, 859956068892708, 27303180115517472, 18300581853265987, 714820030709761, 55309837235923235, 54755681832665092, 9009604437094402, 18304741537095712, 55030557046491264, 9994560747620352, 82472238036551680, 594615891573878979, 72352367307522049, 1139303426048195, 73196899074576481, 9007408710418497, 36029037537407073, 27868221760604288, 1130505739180160, 576471919218917473, 9570183568433316, 849100572590112, 37295436579213408, 18309170705207362]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_25 : LowU true 4294901760 tabT 6 :=
  prove_lowU_T true true 4294901760 tabT 532283392 rf_f_25_pts rf_f_25_mpts rf_f_25_Z rf_f_25_L 5 rf_f_25_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_26_pts : List Nat := [16, 29, 48, 61]
def rf_f_26_Z : List Nat := [3689292519746568192, 858980352]
def rf_f_26_L : List Nat := [4, 4]
def rf_f_26_mpts : List Nat := [65536, 536870912, 281474976710656, 2305843009213693952]
def rf_f_26_tr : List Nat := [9009398286784576, 2199577034785, 9290873808490529, 9009467534479392, 594615922661132320, 594615922669389888, 594615922669389888, 585890198391621632, 2199560261632, 9009467534344224, 9290873808486432, 594615888863428640, 576605922206681088, 576605887846678528, 147438719469568, 9009467534479392, 9290942527832096, 9150136320131104, 576605923280160768, 576601525233649664, 143039599478848, 2199023386657, 9009398831775776, 576601490353946657, 576605922198028288, 603908996021094400, 9290873791713280, 9290941974315040, 576601525225392160, 594620320715900992, 2199031781376, 9009398831775744, 34359875616, 35441870848]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_26 : LowU true 3689292520605548544 tabT 5 :=
  prove_lowU_T true true 3689292520605548544 tabT 1383168035878207488 rf_f_26_pts rf_f_26_mpts rf_f_26_Z rf_f_26_L 4 rf_f_26_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_27_pts : List Nat := [19, 26, 27, 51]
def rf_f_27_Z : List Nat := []
def rf_f_27_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_27 : LowU true 868068828377776128 tabT 3 :=
  prove_lowU true false 868068828377776128 tabT 865817028362240000 rf_f_27_pts rf_f_27_Z rf_f_27_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_28_pts : List Nat := [16, 18, 48, 50, 58, 59]
def rf_f_28_Z : List Nat := [868068828377776128, 1085086035219578880]
def rf_f_28_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_28 : LowU true 1085086035472220160 tabT 4 :=
  prove_lowU true true 1085086035472220160 tabT 218987532133203968 rf_f_28_pts rf_f_28_Z rf_f_28_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_29_pts : List Nat := [24, 25, 26, 27, 28, 56, 57, 60]
def rf_f_29_Z : List Nat := []
def rf_f_29_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_29 : LowU true 18374686483949813760 tabT 4 :=
  prove_lowU true false 18374686483949813760 tabT 17005592196709089280 rf_f_29_pts rf_f_29_Z rf_f_29_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_30_pts : List Nat := [19, 23, 26, 27, 51, 55]
def rf_f_30_Z : List Nat := [868068828377776128, 3435921408]
def rf_f_30_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_30 : LowU true 14757170082422194176 tabT 4 :=
  prove_lowU true false 14757170082422194176 tabT 14718889485379305472 rf_f_30_pts rf_f_30_Z rf_f_30_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_31_pts : List Nat := [20, 24, 26, 28, 52, 56, 60]
def rf_f_31_Z : List Nat := [1431633920]
def rf_f_31_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_31 : LowU true 6148820867675914240 tabT 4 :=
  prove_lowU true false 6148820867675914240 tabT 4919338169050398720 rf_f_31_pts rf_f_31_Z rf_f_31_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, trivial⟩
    (by decide +kernel)
def rf_f_32_pts : List Nat := [16, 18, 22, 29, 30, 31, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_32_Z : List Nat := [18446462598732840960, 4294901760, 3689292520605548544, 1085086035472220160, 18374686483949813760, 14757170082422194176, 6148820867675914240, 858980352, 3689292519746568192, 3435921408]
def rf_f_32_L : List Nat := [6, 6, 5, 4, 4, 4, 4, 4, 4, 3]
def rf_f_32_mpts : List Nat := [65536, 262144, 4194304, 536870912, 1073741824, 2147483648, 281474976710656, 1125899906842624, 18014398509481984, 288230376151711744, 576460752303423488, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_32_tr : List Nat := [36319138972962945, 640505107762909313, 1548116700700736, 1425247383851137, 576484941652033890, 11542811195351045, 73205622723837984, 91220191925637124, 9009398815002628, 91215623186808864, 91220191925637124, 9009398815002628, 576480681027174689, 99081391362412548, 99079537564323840, 858000340287812, 1548490330354016, 857862305886560, 81067235552014628, 9871415940087840, 91066193725530338, 1416241860313411, 55323408242852192, 578008870146146309, 55883778581987333, 612516251143383168, 658229271768074466, 612674713961646080, 766610329827281059, 99360875102081029, 108944356996303040, 54901261276151813, 594615924810068166, 117938465141184512, 36310649954120067, 1548118277509249, 99079543008002400, 576601525234434311, 630644692962773248, 576492055107994055, 576483131232385664, 99642487517745157, 127376228993751232, 9007577213317125, 135110463292846114, 576601527381920000, 756754307497854976, 1548146740037696, 1561687691116898, 1570482710393186, 11822087568359776, 135673275807313954, 9852113324736519, 2003516881138145, 622062109617836387, 996295025242148, 81067235552149796, 9871416007204900, 603484690288126049, 9150136471912482, 1268836486090881, 612511816597639203, 99079569760722949, 576641108728350848, 73201431892987904, 73482909536766016, 576601524159907904, 73482838150221824, 73482909536766016, 594615922669389888, 81065104678977540, 1266671763327040, 99079435004809569, 11846344998780931, 585470156487133216, 36319136883933546, 1708847337046214, 630521749506621856, 1139509686317060, 36310583381864736, 576601524160430209, 738731110745508096, 81909530682863620, 9572486240815296, 82191002512654627, 55745448941723712, 576489339707470083, 72922085123186886, 630512814808647872, 127246687428179968, 1275472151841024, 630523945770164266, 11822432222973956, 756637928973693411, 630535260292161543, 9585543084380164, 639514037062871136, 91351826246930464, 72921947684489216, 73473835898259584, 54909820122562563, 54903013713641798, 594495079529066884, 55872789856411908, 18581751374823622, 99079569760338242, 92066644164892672, 612509340607449280, 612507627426955716, 756636049868325319, 36319136884195588, 1548118277505285, 99079572981838176, 630523876556146816, 1275438353629636, 9572486274498594, 73605711409586210, 596023268605296645, 758152855677173765, 72921947692877952, 82210621924067456, 576610526414116928, 639651929730844833, 668089657644556352, 612503124641196160, 9147974417123682, 9009398362411137, 11540963134672928, 567486512656675, 1156966554534177, 576601525226336546, 630644692962510848, 576601525233647943, 630644692962773568, 576492055107994055, 99923997912496320, 24876484403264, 9009398362411137, 11540963134672928, 74047847598653729, 99923994691270720, 576484942180014272, 128211887333574656, 594615890466050048, 91510537090762752, 594615922669389888, 128225090063042560, 612639085068554240, 128251439159050244, 622060080254159040, 9853823241953344, 630512814808629673, 108944456811546624, 55872817245194368, 567486512652486, 54916208297902115, 117095789871898630, 9570564798165379, 871026347081760, 750131056169990761, 91211296007266368, 9570564798165187, 576489477581701152, 585468164211081222, 10135298218664000, 18017216578621474, 1158885842886722, 1994858227171361, 9009398831775776, 10416773698555936, 9290873791709218, 18581747046416416, 127648906821906434, 576621453882820608, 649802579722633412, 73473835898382464, 9009398831775749, 576614691573858596, 18581751341273540, 576478655882985730, 9007688360937536, 567486521413666, 9290873791709217, 127085955810197536, 36310512515815424, 859887349280897, 18581781943816228, 140775070511106, 74168693944750209, 127670926538967104, 576601525233649664, 738731110745507840, 9290873346984064, 36319137345175584, 576605925421107392, 31306026059776, 81629942336983169, 128216254786961412, 36319136817088512, 9009467534364933, 612507630631534624, 738744276011975111, 36319136819184071, 594615922669389888, 128216287527569408, 54610682041102787, 594633483767515136, 576601525226074307, 630688667950125088, 36310317094838279, 594615895893737601, 92191889628858368, 594615895943546880, 128220686647822336, 140745130641408, 576615065110188161, 1271037606498336, 1148199378112800, 576601524160168224, 1561343027579072, 738612467667829088, 10414955318095877, 100488766245965856, 9009398831665479, 55309873231167776, 1570417211746304, 81067029360148768, 9585543067602979, 36313093252458592, 1279865903644801, 1990322238529600, 10135298721845280, 2003379442176482, 101614666152808480, 576605922206418944, 567486521018368, 81346406815891491, 81628025708627968, 576601524160168199, 92196283373877312, 576601525226338304, 630657913821354304, 612669906818697216, 612639126937929856, 36312643899755136, 54903014158262401, 117094036989821125, 621496959567409539, 72625080551772163, 1271073023864835, 612503159109845280, 576614686096101410, 36310306363803648, 9290873339662465, 74061042266800160, 594506318318696576, 9570468117874688, 9026991051382818, 18581751341385888, 36319136816562434, 576485285248893252, 9572554960404485, 9853823778684962, 648538138087653409, 576605892687036420, 766038583680174080, 576612587996198912, 18581782555527811, 18581752415015106, 857859588895042, 1548117842080099, 1275437834330464, 1275437834330400, 99079538722234658, 90929889750032448, 1433972626970624, 1702256692953440, 54916277017382944, 117095789871898630, 576482954633556355, 99079537564323845, 1420919114061824, 108944460025180384, 128225080392841408, 55745655167805632, 36319136900448581, 108944388085121029, 108955005327520195, 10135573599641795, 117095789871902752, 54909823343931779, 99079570925289798, 10003494329921957, 585470187625646112, 55039353115128227, 9440406887352320, 10438969603395713, 585470225223391264, 567486521803173, 1706651527426275, 108948620849971490, 109361829410517379, 72915351654107328, 576610292378390915, 612516147090163840, 55745686213756928, 640223637115003270, 576603860622247936, 36310721895094496, 136515573143830657, 90943018409545735, 18581753539092867, 9009604488605890, 108957416918757408, 640509506967331203, 99079542949552192, 576478624769908800, 1548118327836933, 594499340160991584, 81065104678977540, 1279836433697024, 576601524160168226, 90639479061479429, 576484941652296004, 99642521861627909, 9572967277156480, 36310308504076329, 1271039821627521, 576605892218212640, 576601525233649664, 576601524160432704, 1561343027579008, 36310652101603682, 55591313805955201, 99360879430881475, 55760839436691520, 594615922669912451, 871025861210501, 576482881082491232, 135671318880583685, 9009398831665605, 9009673760014372, 10135436160692706, 99079680908468260, 9876019684858112, 621496999295994017, 10007961609322499, 73614504667648032, 18581747096760324, 612513738636919106, 73201297137999877, 9852143339075776, 18581746577051777, 99642519713759554, 1271039821629568, 576605892218212640, 100205370974144512, 9871553403568580, 108944218449776681, 9007337801252867, 54916414456332323, 576487558369521990, 1985856145221632, 1548114536697890, 1842819070714083, 585608734203183593, 135248733859487808, 594506075684997312, 648659122492803072, 576492056180951296, 594624723058428032, 658233638692848071, 648533911303788544, 576492027760871721, 567486521803232, 9570667826642979, 73498092397273129, 2001626560493632, 18014675552178211, 91338634791231554, 594493228900696516, 128216284306343936, 630644690815551488, 594495080031601092, 135671221244133831, 127085959620466752, 54900953144625792, 54918853469143430, 92058397861245125, 567486521161728, 36319136809505123, 1548117809168389, 9009398362411137, 11540963134672928, 74047847598653729, 99079569761138752, 1438540332269891, 81067304254730592, 10153165308166147, 1990116165581026, 92057710666479713, 17872466485312, 9009398362411137, 11540963134672928, 74047847598653729, 1143870051874880, 92066506732470627, 1275438353635328, 81628054632296739, 2003378974247040, 1416241860313440, 1561684470006112, 127653677943239008, 10284900604575749, 748723681252883040, 9007687933763620, 127251016235618433, 622060184432418820, 18036873586831815, 1561311948578882, 576484941652296032, 738739878375739845, 1157203786729600, 135673756843675682, 612507280054943751, 1275469996519685, 36310277951615458, 576484947464835201, 90940606784493765, 63758487879942471, 136106349297664195, 127090358092825031, 36310277416038851, 576484947464835201, 91785031748180293, 117801683408388423, 648661454660212736, 594506426270351785, 90947692464964065, 1548117774442560, 91774248125477216, 117095789443940551, 594506454683627718, 871025861996741, 621778710495785312, 996157595975716, 2001630367205988, 1275435653009443, 81348673484890176, 9288954546505728, 1156967016038432, 36313089612849186, 109790634172219521, 2001599824136192, 36312712073998563, 747600049105563777, 10315893029076995, 648659085994496032, 180356424927360, 74168693944750209, 127670926538967104, 576601525233649664, 576601524160432128, 9147971111225408, 73337427737448484, 576480681027700928, 612630321178871872, 612507452902473988, 630512814808776740, 756754305341213312, 576610290274666624, 594615924816873600, 9009707524032512, 36319136808702081, 576478692918708288, 9288983470284804, 9009467534475296, 576484942146568224, 1145691192166656, 576601525226455076, 10003494774507520, 585468469638625312, 576469619280322595, 9570287754674182, 1702257137680416, 108959403826348066, 9570287754674179, 1702257137680416, 108959403826348066, 55745689435505027, 36312746501750818, 9007618065182849, 55745449000698272, 603766165298364614, 2117659513454634, 18175100081053920, 18581780870733890, 117095789394657666, 9009398865223875, 1139306698911968, 54916208348233763, 117095789871898630, 18581780870738307, 54905422561161602, 576485010371248454, 576483158125838339, 9570564798283781, 108957417403977760, 36310718673862854, 55885984659406977, 55028365523157379, 72928619900055555, 18581753488761219, 117095858608144386, 9851833682780355, 55745655134355488, 676252434133967046, 576621453882968064, 65724410384640324, 660217153341489155, 18168334466162752, 630530545592311874, 54901192564410368, 81065104678858950, 36319136809758918, 81065073614782724, 36310306356998342, 1148202599334017, 55872789370659106, 36319137395392710, 108944388084478148, 108944388085121029, 72915659785633797, 55745656693737600, 594495290484994308, 630521751041755396, 128233844289048580, 108957413705255232, 81909497447592323, 9009604470251584, 108957417991974944, 55745656191988099, 567486521944192, 576601491956568099, 576482881082490885, 1548115644907525, 648531783154925920, 612630321178871936, 18581746594217987, 90940812984058178, 576601495697381376, 9009536321069059, 630644689078452256, 1561312450598912, 612513876109951330, 612647915513186432, 612639120493643904, 36312471615309952, 576601526308176001, 576601524160169984, 630644719688353984, 648667918579292160, 594493120965249152, 576610325621639168, 576601525233649664, 36319137345177600, 36310277901277376, 576484941644189825, 594615893788852229, 128220686647822336, 612513944856043524, 99642519713882117, 1548118277511168, 9572348323692896, 9572486274490403, 9572486240940066, 567486521804835, 9009398815010848, 9853961234423842, 9572623646326816, 18581747197419561, 9288957162565634, 9007686280675360, 9009398815002656, 9572692365803553, 9009467534475296, 18166268679815200, 1829621709938754, 55745452666163232, 55745687287236672, 738605905998682688, 9852038666522665, 108944425715786147, 81630011542605827, 612507354161230019, 631783787462132164, 612520578324768896, 585608734203183586, 36312677211185216, 1548116735312001, 9007550461116770, 74047847598653729, 1143801332398144, 81346545312075811, 576478830391216128, 9007688360935748, 135110325887451170, 1145897343533509, 1985718119069793, 1849447311220800, 621498986792093856, 594492953554194438, 36319136860369350, 72915426245476358, 17871410835652, 996157585625217, 55314235316255009, 72933046886363331, 18157506820864128, 18581791608414274, 576619116346999234, 630653520076867840, 1548151035003335, 99644616227307552, 576601525233648068, 594615895943809280, 36313158339527111, 99079569760612481, 576478831464962176, 99642519714136069, 9291010779404416, 2003448228872224, 2003516463652896, 9851762731385315, 738739880573665312, 612509478048499840, 630535251702083844, 2155050358972423, 117095789436080257, 612516147082571974, 108948617678553287, 612520644886671747, 576491782370259426, 17730732558560, 1288937939669121, 1280142920921376, 1280142921040160, 576643375387668768, 739575538376509571, 576491779158317120, 18168375293247969, 594494942090633282, 576615061896824832, 90639479068426720, 594499340161515780, 36312712074000576, 18016598136733825, 1556912828325954, 1271073031324000, 576605892218212640, 1271069809838080, 81628052484804896, 9572486358255616, 9009398815002665, 91220161893507136, 9009398831661380, 18014707748569120, 1143772909936706, 576483019578675232, 9007577213325317, 9009536287518754, 9009467584806946, 576606266870333472, 576484941593059392, 612507351458643973, 63613594919632900, 36312471070703619, 9007577213186177, 576480681027698978, 604328974591590404, 576493772021192832, 613765020936831429, 631779385666576388, 766038551578148868, 576493840733321216, 73482699654040195, 36319136809615364, 576474157433241861, 55037188401135621, 63613653975445508, 36319136809498752, 91215695714468101, 612509341068580864, 9007508493574148, 1548118327951394, 81629942361620832, 1266642277386368, 127246481219518497, 36312608525918212, 54916208297795713, 108957413697667331, 63053316988354819, 11837342310858759, 9851762731385122, 738739880573665312, 11969352377305216, 36312471120121985, 18014814099497089, 9007577213182018, 9009604537889120, 54910026281267232, 576614718299439302, 612516147090950144, 108944456811546624, 1702459639353539, 22404714205216, 99079541926400129, 117093968270090435, 9009398865223875, 36310277416300960, 54910028913594497, 54916207853175110, 117095789871894534, 576474362032697731, 63050744874160323, 576610292378396672, 109788850704091136, 630512814808760326, 1139306757095684, 55182502251200738, 1702459639472131, 594615890466050080, 55745452238178368, 9570564798165188, 109788850703827168, 63628737951314119, 108653877578569728, 55758572214290624, 10133312962822531, 1702257204789280, 91774249684988386, 630530548763734211, 99079541875810368, 857831721687040, 594497625404485984, 594506454683627718, 9852043045658822, 666550651643760769, 56033449081581958, 108944252793270470, 18581784091963779, 117940214802034690, 55749847006326982, 108959472128110979, 857832375214467, 958688]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_32 : LowU true 18446462603027742720 tabT 8 :=
  prove_lowU_T true true 18446462603027742720 tabT 1421448632921096192 rf_f_32_pts rf_f_32_mpts rf_f_32_Z rf_f_32_L 7 rf_f_32_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_28⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_33_pts : List Nat := [4, 16, 18, 22, 29, 30, 31, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_33_Z : List Nat := [18446462603027742720]
def rf_f_33_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_33 : LowU true 18446462603027742736 tabT 9 :=
  prove_lowU true true 18446462603027742736 tabT 1421448632921096192 rf_f_33_pts rf_f_33_Z rf_f_33_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, trivial⟩
    (by decide +kernel)
def rf_f_34_pts : List Nat := [16, 18, 22, 29, 30, 31, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_34_Z : List Nat := [18446462603027742720]
def rf_f_34_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_34 : LowU true 18446462603027750912 tabT 9 :=
  prove_lowU true true 18446462603027750912 tabT 1421448632921104384 rf_f_34_pts rf_f_34_Z rf_f_34_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, trivial⟩
    (by decide +kernel)
def rf_f_35_pts : List Nat := [16, 18, 22, 29, 30, 31, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_35_Z : List Nat := [18446462603027742720]
def rf_f_35_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_35 : LowU true 18446462603027759104 tabT 9 :=
  prove_lowU true true 18446462603027759104 tabT 1421448632921112576 rf_f_35_pts rf_f_35_Z rf_f_35_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, trivial⟩
    (by decide +kernel)
def rf_f_36_pts : List Nat := [16, 18, 22, 29, 30, 31, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_36_Z : List Nat := [18446462603027742720]
def rf_f_36_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_36 : LowU true 18446462603027775488 tabT 9 :=
  prove_lowU true true 18446462603027775488 tabT 1421448632921128960 rf_f_36_pts rf_f_36_Z rf_f_36_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, trivial⟩
    (by decide +kernel)
def rf_f_37_pts : List Nat := [16, 18, 22, 29, 30, 31, 36, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_37_Z : List Nat := [18446462603027742720]
def rf_f_37_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_37 : LowU true 18446462671747219456 tabT 9 :=
  prove_lowU true true 18446462671747219456 tabT 1421448632921096192 rf_f_37_pts rf_f_37_Z rf_f_37_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, trivial⟩
    (by decide +kernel)
def rf_f_38_pts : List Nat := [32, 36, 48, 61]
def rf_f_38_Z : List Nat := [3472328295419215872, 3689292519746568192]
def rf_f_38_L : List Nat := [4, 4]
def rf_f_38_mpts : List Nat := [4294967296, 68719476736, 281474976710656, 2305843009213693952]
def rf_f_38_tr : List Nat := [45036136414445570, 10007960994451619, 630644722909579264, 630657917040723968, 576614718300227584, 142970879740096, 9009605023760416, 9009605023760416, 9853823795462176, 576614684477489184, 576460786663163904, 630644719688353984, 639651918943881216, 9853823795462144, 9007199791755296, 9009398815010816, 576614718291196131, 630503982199998656, 630644719689140416, 9009398286518272, 9009398815010851, 9854029903560739, 140775069452512, 630644719679965184, 639651922164320256, 537001984, 9009398815010848, 576614684527833123, 140771857270784, 142970880526528, 9009604973428771, 9163330493231136, 630644685320226816, 156165019273216, 9009398277996576, 45036134820221091, 292678935781537, 18302711074396320, 708087645092032, 435443112214563, 9851797057830944, 9854029392248928, 585470356765540451, 576614686632452128, 576467349399144448, 576614721512677377, 571883485923363, 576469651475660896, 630510545438511234, 422214075688960, 36028903328055456, 27021668094320640, 576467349398358208, 27023796813168705, 9994561283692672, 36451043844030466, 576601527373277184, 576467349389967426, 703689623470081, 36028934458310689, 285943353317376, 422214109237344, 18445510147190816, 25958400]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_38 : LowU true 3689348813882916864 tabT 6 :=
  prove_lowU_T true true 3689348813882916864 tabT 1383224256678068224 rf_f_38_pts rf_f_38_mpts rf_f_38_Z rf_f_38_L 5 rf_f_38_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_39_pts : List Nat := [42, 46, 58, 59, 61, 62, 63]
def rf_f_39_Z : List Nat := [17294086451893370880]
def rf_f_39_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_39 : LowU true 18374966855136706560 tabT 4 :=
  prove_lowU true true 18374966855136706560 tabT 1369299895395024896 rf_f_39_pts rf_f_39_Z rf_f_39_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_40_pts : List Nat := [32, 34, 42, 48, 50, 58, 59]
def rf_f_40_Z : List Nat := [1085086035219578880]
def rf_f_40_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_40 : LowU true 1085102592318504960 tabT 4 :=
  prove_lowU true true 1085102592318504960 tabT 218999669458468864 rf_f_40_pts rf_f_40_Z rf_f_40_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, trivial⟩
    (by decide +kernel)
def rf_f_41_pts : List Nat := [32, 34, 36, 38, 42, 46, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_41_Z : List Nat := [3689348813882916864, 17361641477096079360, 18446462598732840960, 18374966855136706560, 1085102592318504960, 3689292519746568192, 3472328295419215872, 1085086035219578880, 17294086451893370880, 17361376563513262080]
def rf_f_41_L : List Nat := [6, 6, 6, 4, 4, 4, 4, 3, 3, 3]
def rf_f_41_mpts : List Nat := [4294967296, 17179869184, 68719476736, 274877906944, 4398046511104, 70368744177664, 281474976710656, 1125899906842624, 18014398509481984, 288230376151711744, 576460752303423488, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_41_tr : List Nat := [63050604734185475, 36882159406948586, 848895521329219, 65880537764339936, 48272960697008130, 285943429070978, 54230426038049320, 73324235779487872, 18313607440916482, 844734168058368, 286150124109952, 81065071450521832, 47850922134737027, 630644688004589568, 27021701917589505, 684558275966939331, 81067542088794244, 721280718882816, 576471747481043136, 702568138964992130, 572023105798145, 29275596643106982, 72479808130390272, 756620268050336000, 18718089709367296, 45036168073068545, 576467418629548032, 73201190284197889, 46162072274473092, 648703067079846144, 28147611488108545, 286055637451012, 730251815030948, 648525632283783332, 846658850003201, 576645721513402594, 63050601486878724, 576472022314657792, 45036168073052162, 594482298343139712, 29836450610941953, 54227917845043456, 18313607943036928, 576478554406009344, 756616007409475780, 9007371054088194, 576467418118881379, 576610289173934273, 844427681599554, 573945111642346, 648525424472621153, 730077902938241, 28147609348604064, 844701418657856, 46161966015709408, 703690126141440, 29276283839447200, 422214092462144, 18595219848036458, 685250832967024641, 685277221950717954, 29843014042693634, 29843631822084096, 586734593274550528, 580751569453248, 64176365087236138, 684566934637524992, 985167384547396, 12105897916919840, 576467418629693472, 730427704796512385, 576474054421123137, 72640335235004576, 1130615781200130, 844734168695072, 721280718876896, 576471747461644448, 426612138973696, 18735679228362848, 775322826135175170, 28154094768625728, 580862115590403, 36631540979466432, 72359409996808324, 173971326858446848, 99079330408169537, 576468038195355814, 18313607440767233, 648533880734756864, 72638278448196227, 422521703764033, 730251815199008, 83879783578730660, 10698316899680519, 594484049985409505, 288830661863810, 1266638536460384, 81064975829704707, 576478662317314306, 576472022314658432, 12103602240356354, 648525630631051361, 63050601017114881, 576476145516546048, 703690193244226, 27305271806132384, 72484206294341632, 721280718881028, 576471747461644448, 426612138973696, 18735679228362848, 775340418321235970, 28154369646532864, 562953185789952, 594484089176730016, 851614705651780, 11842015160305824, 18592746457663520, 747670071820289, 720743100514830976, 27021701917589505, 72915420943751616, 730080552845314, 730247520215200, 648525494828052640, 576468038195353857, 36042269308754177, 288346968951168, 756618174204346408, 46161966015711232, 27866162817671168, 422214092462336, 37168100471210087, 684556081221345474, 45036168073093122, 630510819806808064, 27021701917589505, 63613555241136387, 756620268050448418, 286055567720708, 684558138518536356, 422214092632066, 612502747783102570, 721280719036419, 576471747461644448, 457441934991362, 756611334493438049, 18304948819607553, 756617931571603712, 576471888616763715, 466297083666790, 457507432972384, 572023105671268, 46725017933619203, 27303180115542018, 72497400417097728, 685277221263253634, 775322826135175170, 28154369646008832, 28154094768625728, 36314846136111236, 775322825540511744, 27021668262481922, 4196]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_41 : LowU true 18446744069414584320 tabT 8 :=
  prove_lowU_T true true 18446744069414584320 tabT 1421654971207647232 rf_f_41_pts rf_f_41_mpts rf_f_41_Z rf_f_41_L 7 rf_f_41_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_38⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_42_pts : List Nat := [32, 34, 36, 38, 42, 46, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_42_Z : List Nat := [18446744069414584320]
def rf_f_42_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_42 : LowU true 18446744069414585344 tabT 9 :=
  prove_lowU true true 18446744069414585344 tabT 1421654971207648256 rf_f_42_pts rf_f_42_Z rf_f_42_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩
    (by decide +kernel)
def rf_f_43_pts : List Nat := [32, 34, 36, 38, 42, 46, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_43_Z : List Nat := [18446744069414584320]
def rf_f_43_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_43 : LowU true 18446744069414600704 tabT 9 :=
  prove_lowU true true 18446744069414600704 tabT 1421654971207663616 rf_f_43_pts rf_f_43_Z rf_f_43_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩
    (by decide +kernel)
def rf_f_44_pts : List Nat := [32, 34, 36, 38, 42, 46, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_44_Z : List Nat := [18446744069414584320]
def rf_f_44_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_44 : LowU true 18446744069481693184 tabT 9 :=
  prove_lowU true true 18446744069481693184 tabT 1421654971274756096 rf_f_44_pts rf_f_44_Z rf_f_44_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩
    (by decide +kernel)
def rf_f_45_pts : List Nat := [32, 34, 36, 38, 42, 46, 48, 50, 54, 58, 59, 61, 62, 63]
def rf_f_45_Z : List Nat := [18446744069414584320]
def rf_f_45_L : List Nat := [8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_45 : LowU true 18446744069548802048 tabT 9 :=
  prove_lowU true true 18446744069548802048 tabT 1421654971341864960 rf_f_45_pts rf_f_45_Z rf_f_45_L 8
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩
    (by decide +kernel)
def rf_f_46_pts : List Nat := [0, 4, 16, 29]
def rf_f_46_Z : List Nat := [808464432, 858980352]
def rf_f_46_L : List Nat := [4, 4]
def rf_f_46_mpts : List Nat := [1, 16, 65536, 536870912]
def rf_f_46_tr : List Nat := [45036136414445570, 10007960994451619, 630644722909579264, 630657917040723968, 576614718300227584, 142970879740096, 9009605023760416, 9009605023760416, 9853823795462176, 576614684477489184, 576460786663163904, 630644719688353984, 639651918943881216, 9853823795462144, 9007199791755296, 9009398815010816, 576614718291196131, 630503982199998656, 630644719689140416, 9009398286518272, 9009398815010851, 9854029903560739, 140775069452512, 630644719679965184, 639651922164320256, 537001984, 9009398815010848, 576614684527833123, 140771857270784, 142970880526528, 9009604973428771, 9163330493231136, 630644685320226816, 156165019273216, 9009398277996576, 45036134820221091, 292678935781537, 18302711074396320, 708087645092032, 435443112214563, 9851797057830944, 9854029392248928, 585470356765540451, 576614686632452128, 576467349399144448, 576614721512677377, 571883485923363, 576469651475660896, 630510545438511234, 422214075688960, 36028903328055456, 27021668094320640, 576467349398358208, 27023796813168705, 9994561283692672, 36451043844030466, 576601527373277184, 576467349389967426, 703689623470081, 36028934458310689, 285943353317376, 422214109237344, 18445510147190816, 25958400]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_46 : LowU true 858993459 tabT 6 :=
  prove_lowU_T true true 858993459 tabT 322056994 rf_f_46_pts rf_f_46_mpts rf_f_46_Z rf_f_46_L 5 rf_f_46_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_47_pts : List Nat := [2, 6, 18, 22, 30, 31]
def rf_f_47_Z : List Nat := [3233857728, 3435921408]
def rf_f_47_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_47 : LowU true 3435973836 tabT 4 :=
  prove_lowU true true 3435973836 tabT 210291848 rf_f_47_pts rf_f_47_Z rf_f_47_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_48_pts : List Nat := [8, 10, 12, 14, 20, 24, 26, 28]
def rf_f_48_Z : List Nat := [1347440720, 1431633920]
def rf_f_48_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_48 : LowU true 1431655765 tabT 4 :=
  prove_lowU true false 1431655765 tabT 1078263893 rf_f_48_pts rf_f_48_Z rf_f_48_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_49_pts : List Nat := [0, 2, 4, 6, 16, 18, 22, 29, 30, 31]
def rf_f_49_Z : List Nat := [858993459, 4042322160, 4294901760, 3435973836, 1431655765, 858980352, 808464432, 1347440720, 1431633920, 3435921408]
def rf_f_49_L : List Nat := [6, 6, 6, 4, 4, 4, 4, 3, 3, 3]
def rf_f_49_mpts : List Nat := [1, 4, 16, 64, 65536, 262144, 4194304, 536870912, 1073741824, 2147483648]
def rf_f_49_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_49 : LowU true 4294967295 tabT 7 :=
  prove_lowU_T true true 4294967295 tabT 532348842 rf_f_49_pts rf_f_49_mpts rf_f_49_Z rf_f_49_L 6 rf_f_49_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_50_pts : List Nat := [10, 11, 14, 15, 26, 27, 43, 47]
def rf_f_50_Z : List Nat := []
def rf_f_50_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_50 : LowU true 14699973487531969536 tabT 4 :=
  prove_lowU true false 14699973487531969536 tabT 14699823953749213184 rf_f_50_pts rf_f_50_Z rf_f_50_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_51_pts : List Nat := [29, 30, 31, 42, 46, 58, 59, 61, 62, 63]
def rf_f_51_Z : List Nat := [14699973487531969536, 17294086455919964160, 18374686483949813760, 18374966855136706560, 17294086451893370880]
def rf_f_51_L : List Nat := [4, 4, 4, 4, 3]
def rf_f_51_mpts : List Nat := [536870912, 1073741824, 2147483648, 4398046511104, 70368744177664, 288230376151711744, 576460752303423488, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_51_tr : List Nat := [9994560747620352, 81065102531375300, 1266642243831872, 1266641690177824, 9291079447757088, 10979723735863333, 9290873791709216, 9853823745134624, 576474293798572064, 99079433394982915, 9291216946202624, 10979723769417765, 594499408880468320, 9290873842040837, 63191137154904096, 639651886757183491, 45176738645422085, 9433810858020866, 290311872460800, 27868222254612480, 9009467534348417, 9009604487819488, 9290873875595299, 63895063453503712, 576601491452737728, 290514809913345, 9009467534348576, 9009398303162464, 9009467534487584, 630644686930841888, 63053040492218368, 63050504304984102, 594490750192844993, 567519799017475, 576471816182431904, 9853823233294404, 9007270658715680, 630517248272760835, 9009398865330179, 9290873791709219, 72917412667854880, 9009604973441027, 9853823225696320, 576614687203786784, 18311266674149440, 576603929343178880, 577445956120479747, 576606128365254720, 576601490328655907, 630514942990354432, 72631539150356609, 9009604973441026, 576467349926969380, 8798827712578, 576610287495544833, 9009467534487555, 630644686930841888, 18718120320174080, 45317646270605312, 9007302334236672, 639513346697199651, 156337347100704, 576467762227052576, 9290873791586372, 630644686930841888, 577164474114115584, 576606059645777984, 426713591072803, 9290942511054944, 81067061589180448, 576627913513502784, 10852385949747392, 585470394908162080, 1266641707221030, 576465528317018464, 9009398915536896, 27023797341257766, 24189339981824, 576601524151787585, 576601490933684608, 576467349398358080, 576465459589025797, 9853823795462145, 631774987569737760, 91343032335601668, 72358928978153476, 100788245264877760, 45317781562853760, 998359796953089, 9007302342344803, 422214075809825, 576465499374748000, 63050464635125859, 9304067957198880, 19426549397063904, 578008870599135237, 684969357486718977, 685813781854818308, 9007474728370180, 9007577221824870, 9290873808486432, 9009398915661856, 594499408880468326, 10977902050279429, 10698248692039718, 631783784299237409, 1561307157495812, 576601524152959014, 81064999459489856, 1552516324022272, 576485353968370017, 576601525233649856, 55186996867631104, 684560548490129408, 989564223107395, 99361044737310945, 9009604973320256, 9290873791709217, 99361044737425440, 576601494623625216, 576614718299441536, 594615922669389888, 99079537615194112, 9853892464498752, 9290873892376611, 10696188760162592, 855626255190016, 998359812800800, 9291079472644323, 576614718291443744, 576605922207205376, 46725158594031620, 63895063453642755, 594615922669652160, 630644719689140224, 639651918943356928, 846658322319552, 630519547203952867, 9288986691252227, 9853823795466275, 9009398815010848, 9009398831775777, 855420600188963, 9854029953761507, 36314773129789541, 63052594360221697, 576623514384465921, 576601524160692224, 294876373581889, 63895027004997856, 10698454884048896, 9009467534475296, 45319670810677281, 684692314337839104, 55054781668133248, 576467452462381248, 28011193150998563, 576608328461977600, 684982584920246368, 576605992000030720, 24395498285472, 54619479242334210, 989564239886336, 703689640128672, 9290873296912545, 9853823795466275, 9290873842053152, 630519547203952864, 630512987665215491, 9851799205457922, 9009604990218273, 9009605023760419, 576476561541300257, 37317426886475904, 577445917977632770, 595464714516828163, 577164442430472195, 595183238466113538, 10702852880728066, 585470220928423968, 576465222827516070, 9854029987317795, 576476351675240677, 576605889449033729, 576605922206681088, 9007302334232576, 27024003482910720, 9009604973301953, 2199040831584, 54331268111925283, 27305272301191169, 63065788482851011, 63065787963160640, 9854235533785152, 576601527373684771, 594615923743131648, 594620320715900992, 684692314337839104, 1011586139687296, 143177030701280, 9291080034045987, 9009467534475296, 9290873791713313, 9290942561517601, 64741512939974691, 9163329922934784, 576605926494449669, 630512813760317440, 576467349390622722, 576601528454875392, 576465257204033538, 1409680760907778, 45038607647375715, 576605922206418944, 630644719688353856, 594486145971128512, 45880593003188226, 576605922207205376, 36736917949909056, 576605923280158852, 9291079950151682, 19566910001799201, 45880491550846977, 594620320707780673, 576605893760667648, 27303244548278336, 45036134820489216, 648540371529236641, 9290942511198213, 9290942561521696, 46727114430492707, 9431610769807552, 612656712679950720, 576610322400413696, 28712646673434624, 10838985652049984, 576627915660986752, 594615922669652032, 104161347648]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_51 : LowU true 18374966859414961920 tabT 7 :=
  prove_lowU_T true true 18374966859414961920 tabT 1369299895915183872 rf_f_51_pts rf_f_51_mpts rf_f_51_Z rf_f_51_L 6 rf_f_51_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_52_pts : List Nat := [2, 18, 34, 42, 50, 58, 59]
def rf_f_52_Z : List Nat := [868068828377776128]
def rf_f_52_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_52 : LowU true 868082074056920076 tabT 4 :=
  prove_lowU true true 868082074056920076 tabT 2260630468299784 rf_f_52_pts rf_f_52_Z rf_f_52_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, trivial⟩
    (by decide +kernel)
def rf_f_53_pts : List Nat := [3, 7, 10, 11, 14, 15, 19, 23, 26, 27, 35, 39, 43, 47, 51, 55]
def rf_f_53_Z : List Nat := [13889313184910721216, 868082074056920076, 14699973487531969536, 14757170082422194176, 3435973836, 3435921408, 868068828377776128, 3233857728]
def rf_f_53_L : List Nat := [4, 4, 4, 4, 4, 3, 3, 3]
def rf_f_53_mpts : List Nat := [8, 128, 1024, 2048, 16384, 32768, 524288, 8388608, 67108864, 134217728, 34359738368, 549755813888, 8796093022208, 140737488355328, 2251799813685248, 36028797018963968]
def rf_f_53_tr : List Nat := [1420848288760132, 576465289953948006, 868757564054085, 72348003671748898, 28448763933640704, 994199030468738, 138546671840]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_53 : LowU true 14757395258967641292 tabT 6 :=
  prove_lowU_T true false 14757395258967641292 tabT 14718964544227770436 rf_f_53_pts rf_f_53_mpts rf_f_53_Z rf_f_53_L 5 rf_f_53_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_52⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_54_pts : List Nat := [0, 4, 16, 29, 32, 36, 48, 61]
def rf_f_54_Z : List Nat := [3689348813882916864, 858993459, 3472328296227680304, 3689292520605548544, 3472328295419215872, 808464432, 3689292519746568192, 858980352]
def rf_f_54_L : List Nat := [6, 6, 5, 5, 4, 4, 4, 4]
def rf_f_54_mpts : List Nat := [1, 16, 65536, 536870912, 4294967296, 68719476736, 281474976710656, 2305843009213693952]
def rf_f_54_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_54 : LowU true 3689348814741910323 tabT 6 :=
  prove_lowU_T true true 3689348814741910323 tabT 1383224257000125218 rf_f_54_pts rf_f_54_mpts rf_f_54_Z rf_f_54_L 5 rf_f_54_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_38⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def root_f_pts : List Nat := [0, 2, 4, 6, 16, 18, 22, 29, 30, 31, 32, 34, 36, 38, 42, 46, 48, 50, 54, 58, 59, 61, 62, 63]
def root_f_Z : List Nat := [17361641481138467056, 17361641481171955952, 17361641481205510384, 17361641481272619248, 17361922956115112176, 18446462603027742736, 18446462603027750912, 18446462603027759104, 18446462603027775488, 18446462671747219456, 18446744069414585344, 18446744069414600704, 18446744069481693184, 18446744069548802048, 17361641481138401520, 18446462603027742720, 18446744069414584320, 4294967295, 18374966859414961920, 14757395258967641292, 3689348814741910323]
def root_f_L : List Nat := [9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 8, 8, 7, 7, 6, 6]
def root_f_mpts : List Nat := [1, 4, 16, 64, 65536, 262144, 4194304, 536870912, 1073741824, 2147483648, 4294967296, 17179869184, 68719476736, 274877906944, 4398046511104, 70368744177664, 281474976710656, 1125899906842624, 18014398509481984, 288230376151711744, 576460752303423488, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def root_f_tr : List Nat := [108163357056999814, 328965089482273158, 108373311260459088, 18371127857938822, 5433807402512450, 351366533165749472, 828666819262677011, 329529312791557074, 311056658551876480, 594568747831530705, 24155549987068821, 369576782950838337, 330261291736323380, 337208279254593554, 18300478781990062, 127816440903766018, 5155905642299411, 23438376444653952, 329419338313371714, 324826591014424658, 338987406650329152, 366084597655803028, 344833653514309653, 23174599862912213, 343989297298292801, 720658266849359872, 366006826535493714, 10838986504486932, 353815374265082246, 18376501117009941, 392940551744782593, 110083145537160469, 329977961108997318, 347134588924485632, 329406144202416193, 36314741999932565, 942518979485917204, 374924738805703954, 109810837950039380, 335519432095694867, 109806439559860417, 5268894085152787, 366006806134658216, 109810838487040020, 5160372425068563, 684551613369111726, 19426252159272277, 20011530389446667, 109801699245100288, 112670304426811784, 351562316795638150, 5720106169881812, 108315109109605609, 108172153287369095, 18300341359767942, 306812192488165443, 9010807564219473, 576465220680049030, 392941816573929472, 329410749469120896, 127816440693729298, 329497280925667393, 684643076073673938, 329558036472533013, 20011530390212626, 93822810595393, 3945119679537670, 702702302443660193, 690317403255551187, 20011530390290453, 347706622955233345, 348353087155811669, 18583108341204179, 306812192504942657, 145807646245598289, 18327078671745414, 54329138362192001, 936829143927492673, 311110339411838293, 594651092537652433, 828666801445797909, 12950529659429774, 6051735101718560, 356910689329277415, 109775242008011922, 316379218152734726, 702702296001229905, 576555379677204545, 36602025908535317, 228740306569216, 23730072588149126, 576627898795696193, 576554437675737109, 1715725630310400, 18863291415159168, 18300478781919298, 6006082573509826, 329683151310365926, 576555379677280256, 201306560289579093, 365729667012386816, 347715281604841537, 14638191298479443, 6051735101718567, 329356927937235431, 383852705560663187, 5379229743056083, 347705297651188966, 388999881648585088, 127816440366761984, 18301666664013843, 366367485664769218, 5147179644747797, 108229361933382887, 145805377970925958, 285944980967814, 18581816319684718, 387592520403787841, 6082521410394176, 774701255998047590, 337208303078215698, 110364600205128915, 828666799326498886, 18304739389477057, 6056133131309185, 684642182757352801, 336363880295645205, 347542451415754816, 285944980968659, 18300410062513134, 127816440366761026, 828671197344511315, 347987052993183765, 828744657386352725, 347706431510327314, 5295267880444820, 6079509033202862, 23728924556550528, 347706418318549057, 833874036756492309, 348268596655818002, 347708320251121748, 328281255737820501, 389088990441843584, 337288454994995904, 337289348348194048, 711709499555971091, 108172153066127744, 18300478781944198, 36314739852974976, 594569709098635329, 389281370265227285, 5255685780625792, 828744314082559147, 18309137440781522, 18300479070986241, 6079515474534465, 109776650745840936, 18301666960945606, 936842545303838722, 347485276362956818, 942043993683918869, 942004408177844242, 18301597306720274, 22316768181882947, 109776650744635457, 576550128962322886, 828671197344511251, 833874036119643284, 384100402755617938, 833874036194880192, 112076187155371154, 22303649204302214, 20011530520650113, 576546603884613761, 109802397276833830, 5437312961348808, 353336858002719968, 18309137436512321, 684595543900500097, 5379229745984785, 567418133759200, 6113307523372328, 936753608120598539, 181859643169464385, 5352561135346054, 5488781680264416, 18304739397862624, 201334531264090433, 110083872136962965, 378588380575646918, 384100402755618133, 109801629380860800, 109779724071338055, 110364998215327750, 329409356519207302, 351282099477101824, 351282111291851988, 18376118507933799, 365556832074469569, 369577893370340690, 108162642102715764, 109779763518009734, 109804790394413510, 342563912662147464, 356911527071135744, 702647304105493717, 30962317248696385, 347696501558095937, 203318578510192659, 201349579022344907, 351366533162492294, 684632032348999764, 198253904034878758, 302867151278596096, 109802322935681103, 342563912662147464, 5441708858803346, 5490102080718048, 18300616221029600, 329970448916025411, 5774650341123221, 23729660271288710, 6004101517942849, 127816440313439520, 109802116692262913, 109802185496764806, 365807538979475527, 576545779234186387, 18304773737283603, 18309137437036609, 109775261642068097, 18301666860282310, 256222378452656834, 255377950470987797, 110083872255728512, 36399580800877766, 3099798480433217, 576544802768204518, 366292748950836499, 576546535148442965, 127816440025450598, 109779724045336577, 127816448714760838, 5397178495541313, 351282095182398688, 18382137367540960, 36314741999931713, 329555703222572113, 369296563475392512, 110364601161434406, 54418358027683014, 365162395385520193, 5440802412606161, 353899807956145376, 18309137435988097, 201256024618905729, 5441698970231691, 365724231646221545, 145866378497313216, 18864685533180294, 374925995373839617, 343989366255563456, 365921939733428224, 201256024618910996, 351563559200121739, 684630844773848289, 371074591915587988, 366086004245873939, 145866378497312768, 24010399951171974, 5718925719375939, 198301354480792807, 576544802768216779, 109810852825968659, 18300343490973761, 693976557244649601, 576638977350699008, 693695136500287904, 702792473681467392, 696254784639339817, 702646431157221824, 109810852825968659, 18300343490973761, 693976557244649601, 576638977350699008, 693695136500287904, 702792473681467392, 696254784639339817, 18380762773617088, 36314740926189761, 109775252742084672, 109801699861860806, 127816448714763136, 329611734306021766, 18582165387739154, 18581816353230913, 201304379792564289, 369296563348748800, 347850316768692224, 702702300083337216, 18863292051099713, 311104754585706561, 311360470783931090, 5796647313426432, 5379229745984756, 388998556343944416, 109810852825968640, 5352494567077139, 347706568949708006, 87136640697619, 738630340171051723, 255346938303483969, 27022925229482438, 373237284042969154, 201257254584925440, 5441698970231691, 19730124365411008, 18300410062450753, 576546582946914370, 347706643037720597, 365720885099574485, 198159867516555329, 383681598445107584, 383735263974921491, 109806454779457536, 360573982082990099, 936843693134005524, 693976576878785811, 312680162263744, 109802322935681140, 20011530503872904, 5488781680185473, 28994121948284128, 18300478781935681, 257344082022764610, 365556850109768594, 5796647313414144, 24010330797015424, 347706136532095043, 5374832773215444, 145830850536145600, 18309137436512321, 365720865465438337, 5714389886645523, 702647716437558496, 392939137315194067, 352971029549495635, 109810852825968640, 4470009574675, 365662802963641035, 366005500481241107, 945896679977858261, 343989366255563456, 684551613369890880, 109775252728405248, 109801699861860806, 20011530487103882, 576545083217416321, 18436631912592723, 36314739852972353, 203850437428307086, 18584426671272331, 110084078244200449, 18304761174426822, 5714478688716052, 312680162263744, 109977557601357940, 18581822847345158, 576545779569730707, 285976107548691, 567417843748974, 5268879404782766, 109802397282338145, 342840989813920967, 5441709934118099, 20011530384879668, 1715651550711040, 109802185496798254, 936829144699244615, 347988029425661075, 29077684835399680, 54329156862214209, 774699487515381825, 5711845348420882, 365303151966971168, 351282084223410891, 370984157834462420, 48434703578324, 108375837511541126, 109810844161278342, 18581822847345094, 19730124127675539, 18300478781919298, 203863836447739970, 5709432291853003, 936839295107335456, 576545642659185875, 18303432645679552, 306812192488165443, 203370088768808017, 315253382670525131, 109824396616616320, 18301666860282310, 93822810742786, 738630340171051723, 255346938303483969, 36403958437667270, 5831832563171393, 112076186977830132, 18301735730712966, 3099386197786628, 18524573097550208, 109810844151865734, 5147021195612614, 351282110969763040, 54329142656899072, 257361765443571777, 204210118705865618, 365807539064435083, 392940393878261889, 109802603267492245, 110084078244200457, 18581816353230918, 351562315738652737, 348351693047552000, 347710883562869971, 6078104590357779, 111233193520137460, 36399572960698759, 348270377141350465, 109775252738278675, 108373312924553670, 109802185496764806, 345419423714644039, 351282098403883008, 90357976493196512, 311038715169083457, 369296559105959057, 109810837950039334, 252487659745574931, 127838795617854354, 18304760102519174, 201256024618913024, 5441698970231691, 702650830012289129, 3098858431263955, 18524573097550208, 109810844151865734, 18581822847345094, 347988833443034251, 19426241887207443, 18300410062450753, 256205053747336258, 369296578198954898, 343989366017825152, 257329771208594644, 127838794594202830, 111233193520136582, 18300478781948294, 342840989507129411, 347987960509842643, 684637303640950035, 936753191428452371, 163845252261392384, 361418338473162003, 351282097335043347, 255346938308019411, 54418356947149318, 127851979987746881, 18304761171358086, 5437311883232532, 109810852825968692, 18864685353668627, 942463111340122113, 343989366255563456, 684551613369890880, 351282097346917587, 201303029280933088, 198244145613537678, 18300759113786059, 18581816319684675, 585470598868639809, 10838986306490408, 603484996304586849, 14819699636437030, 713541721962736102, 18863291603170548, 10696187644743747, 936753608120598539, 109819640242508752, 18581822847345158, 347988833443034251, 351282111291851988, 18863291363496039, 201304242353610817, 369296584980038930, 201254614978086004, 351281253078799179, 365725295712170464, 708050324858732563, 648567492582522881, 109802698648190995, 10134507912454548, 576619116347524388, 18300374617292820, 362003622810357953, 576551428189872518, 113789854759864724, 201254609762516998, 37747626623394571, 360573914121844736, 576551428189851713, 23713464165943700, 198249024935067649, 594559201277698763, 352970928629749075, 576545710323270931, 198329104796305812, 32651173636366336, 110364998078325121, 36315157623234952, 365803141103166145, 90357955228153856, 18300343490973761, 327404551957450881, 684637853359583947, 111232334347501588, 18581829375012864, 365803141035073543, 32651186955958272, 18300478815473729, 146403553195860033, 373236952991293845, 113575175114541440, 109824417221836806, 54329139435672006, 347630462140944577, 365720885099574547, 369296509479550995, 219318141283809280, 36750078896717830, 18388441898160193, 370985443090366465, 720580428083316736, 109802603267489813, 36314760563655879, 348074616827019283, 255346938307753171, 18385162956202374, 109837581478265089, 72343557579813446, 5718786859685140, 720661702630180070, 344833653746741952, 72343558658720981, 111233743276034112, 18385174451220870, 347987960806854785, 348279516870821952, 112076186978436307, 18476214151582086, 594560981802156289, 5714388829757461, 20011530384879656, 1715651550711040, 109802185496798254, 576541174509604935, 347988029425661075, 29077684835399680, 54329156862214209, 702641893477453889, 5711845348420882, 145805446690792736, 18864685533180294, 201343759222907777, 347989314478563718, 347993643535306836, 5525355172541653, 110365553220912416, 18309159221200070, 109775252738886016, 109801699861860806, 109810846298303360, 329611734306021766, 576550059711086610, 30962317253279763, 18300341376528449, 4003474614588482, 4961018250003627, 201340370599019814, 23730141307888006, 347715284070576193, 109810852825968640, 201254609439430720, 365729669159871371, 828751757286838337, 10697389149913108, 594501960103146187, 384389266161800531, 353059781114677312, 109801629380860800, 1715651560341575, 20011530520650158, 383879111309529217, 27022937799131155, 18309137447780417, 201304246672949377, 111232471786721298, 18385174451220870, 10791019755679873, 26809290240715, 18327078675460811, 18309138509729985, 576545643725066305, 351282249482506261, 23451710392448211, 576555379693981763, 111233193520137491, 18385174451220870, 347707358468452481, 48434908497109, 108375837511541126, 145839641180242310, 18581822847345030, 365803141788148883, 285962680743936, 18300478815473774, 338897127453499457, 720665150258752384, 351282179688783892, 198159696892814027, 18327078674676160, 18309139583471745, 347710883558330433, 369296496913102099, 347762355737802752, 347707770495307860, 576547888944121173, 109802603267492256, 72343579809109193, 3096246017415552, 18524573097550208, 110364998680732038, 329409356519207302, 576546514534742016, 18498184716615699, 383544842304884929, 6056129730342930, 383685996491617632, 5432896349541651, 693976576878793958, 312680162263744, 109802322935681140, 20011530487103880, 5576742610407553, 23503181493388518, 18863428735356993, 257344082022764609, 720664878720279442, 351281973531140116, 353252407986905803, 198161957034139732, 348268527953175243, 576550040395587668, 384016757825811667, 201258216657598464, 198159695819596683, 18300759113786059, 18300478798696515, 387310894382325825, 347762356828321856, 383735351254795475, 365720904103366849, 18300478781994196, 108087147852337154, 22303649204302214, 112670304426811777, 36315157623243142, 936829143915327489, 352970945894838656, 109776580952016084, 54329138362192326, 311038715168821313, 201305735826289937, 684637303657727250, 32736859529363476, 18300478781919298, 702610688446895170, 576551346585554215, 366086794854870292, 708081112040159232, 127816440567955475, 828666799930343443, 18304739390001217, 327404551957450881, 576550912546878155, 351282132444930068, 110364621570835680, 18498184716615686, 36314739852972225, 337208314889311313, 684637853409915595, 18301611567874065, 18863291535784832, 201304242353610817, 576550128769303634, 109824393936719124, 108087147508089286, 18362999530353030, 109802884098449798, 290340981989768, 365725295712216308, 708050324858732563, 18301525361168449, 337208280558604355, 337208315198571668, 576551346585552046, 312680162336020, 109802116777250932, 127816448714763136, 110083104508747841, 18581816319680582, 311104754585710657, 936797869070160978, 5441709929477331, 347988833448494368, 18581816839583744, 18309137447780417, 347706554235818113, 5268879920145685, 201395367848260782, 365776752973996422, 576546535148434707, 109810852825968659, 54337934455214145, 365720865465438273, 5437311882966227, 576550912584058144, 18863291313164371, 347706554235756609, 369296584980038869, 23728856254989620, 6000331943059521, 109802603267491105, 11541940060188681, 23952181236904651, 18581885039157313, 347707770785314113, 201254612660131156, 581949520894256011, 576607228950636544, 366006806134659110, 375016203662476628, 112076186977961984, 384298370291765638, 110084078244203072, 36314741999932742, 3097634567098497, 684631193825096422, 347706604394910995, 369296496913103232, 365720886173316454, 690343772973962581, 576550179257189716, 127816440025450913, 109779724045336577, 127816448714760838, 329406237282410561, 347366929473863698, 351282098403883008, 18304794460423392, 311038715169083457, 364293396140975377, 108176551355959296, 54418375959142792, 329414661457895489, 365776754055970836, 585469299433145619, 9008512543252512, 18863291363496039, 311104754585706561, 828745069924787090, 684637303607395602, 347987052993183764, 346277046005280853, 5490102080718035, 576487561590110240, 54337934456000577, 329120184961077313, 5692053824005262, 576537718462874920, 18863291363496019, 257330956858564673, 576536934629770510, 693555792269303828, 18309159251218453, 203032609183818894, 198329928995336587, 302867151278596096, 328965089482248271, 18327078673867142, 351282096259465282, 5490102080718036, 328683609051788512, 329897538608697409, 338977717163731840, 690317402171845504, 343989366023127060, 330174617691174912, 127816440313096704, 110364997926207489, 109810844161278342, 108087766553989574, 18300341359763847, 306812192504942659, 576523717887468625, 347715282683114382, 352970960830070804, 18302470883116244, 54329186663534659, 347987960454975553, 828744657676612821, 576546514550841362, 684632089325757131, 198244145835357459, 18300759113786059, 18581816353230915, 347988029212467265, 5488783844525267, 5434267829536032, 18300478782076128, 347987960203055171, 5516559079519445, 110365553220912416, 18309159222510790, 702650898988294163, 936753191428633875, 201256017102980372, 693555792269304715, 18309159251218453, 109806454779457536, 594622932056094720, 18304773304354899, 576550110512629012, 110365553220914464, 112076186976519494, 351648008142877062, 145866378497308672, 36314741999931782, 383659259159908545, 594560981800060115, 347710883562913813, 18300478781994259, 5433050985140290, 347790130760074529, 348270377175434451, 384308313543946325, 20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem root_f : LowU true 18446744073709551615 tabT 10 :=
  prove_lowU_T true true 18446744073709551615 tabT 1421654971739996074 root_f_pts root_f_mpts root_f_Z root_f_L 9 root_f_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_15⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_18⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_43⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_44⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_45⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_54⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 0 in
theorem main_thm : HasCircuitSize 6 (fOf tabT) 12 ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → 12 ≤ t :=
  thm_nm2 (p0 := 8) (p1 := 42) (p2 := 43) (p3 := 59) witG 17 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f

end PEqualNP.Outside.V_meta_128796__k12

theorem PEqualNP.Outside.V_meta_128796__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1421654971739996074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧ ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1421654971739996074 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  PEqualNP.Outside.V_meta_128796__k12.main_thm
