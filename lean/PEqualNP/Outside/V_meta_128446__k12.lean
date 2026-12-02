import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128446__k12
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

def tabT : Nat := 18225505768458421043
def witG : List (Nat × Nat × Nat) := [(0, 2, 3), (2, 3, 0), (1, 0, 1), (1, 5, 4), (1, 1, 6), (0, 4, 10), (1, 10, 9), (0, 5, 8), (2, 12, 0), (0, 13, 7), (1, 11, 15), (1, 16, 14)]
def rf_f_0_pts : List Nat := [4, 28, 60]
def rf_f_0_Z : List Nat := []
def rf_f_0_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_0 : LowU true 1157442765409226768 tabT 4 :=
  prove_lowU true false 1157442765409226768 tabT 4521260533944320 rf_f_0_pts rf_f_0_Z rf_f_0_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_1_pts : List Nat := [4, 22, 38, 54]
def rf_f_1_Z : List Nat := []
def rf_f_1_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_1 : LowU true 22518341739479120 tabT 4 :=
  prove_lowU true false 22518341739479120 tabT 4503668347895872 rf_f_1_pts rf_f_1_Z rf_f_1_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_2_pts : List Nat := [4, 38]
def rf_f_2_Z : List Nat := []
def rf_f_2_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_2 : LowU true 88304527626320 tabT 4 :=
  prove_lowU true false 88304527626320 tabT 88029649719360 rf_f_2_pts rf_f_2_Z rf_f_2_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_3_pts : List Nat := [4, 22, 28, 30]
def rf_f_3_Z : List Nat := []
def rf_f_3_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_3 : LowU true 1347440720 tabT 4 :=
  prove_lowU true false 1347440720 tabT 1069120 rf_f_3_pts rf_f_3_Z rf_f_3_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_4_pts : List Nat := [38, 54, 60, 62]
def rf_f_4_Z : List Nat := []
def rf_f_4_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_4 : LowU true 5787213825698693120 tabT 3 :=
  prove_lowU true false 5787213825698693120 tabT 4591629277069312 rf_f_4_pts rf_f_4_Z rf_f_4_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_5_pts : List Nat := [4, 22, 28, 30, 38, 54, 60, 62]
def rf_f_5_Z : List Nat := [1157442765409226768, 22518341739479120, 88304527626320, 1347440720, 5787213825698693120]
def rf_f_5_L : List Nat := [4, 4, 4, 4, 3]
def rf_f_5_mpts : List Nat := [16, 4194304, 268435456, 1073741824, 274877906944, 18014398509481984, 1152921504606846976, 4611686018427387904]
def rf_f_5_tr : List Nat := [612507350939224192, 19285438280245380, 36600784658370625, 54329138403868866, 8865903290624]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_5 : LowU true 5787213827046133840 tabT 6 :=
  prove_lowU_T true false 5787213827046133840 tabT 4591629278138432 rf_f_5_pts rf_f_5_mpts rf_f_5_Z rf_f_5_L 5 rf_f_5_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_6_pts : List Nat := [8, 26, 58]
def rf_f_6_Z : List Nat := []
def rf_f_6_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_6 : LowU true 360293467831665920 tabT 4 :=
  prove_lowU true false 360293467831665920 tabT 72063091612845056 rf_f_6_pts rf_f_6_Z rf_f_6_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_7_pts : List Nat := [0, 18, 34, 50]
def rf_f_7_Z : List Nat := []
def rf_f_7_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_7 : LowU true 1407396358717445 tabT 4 :=
  prove_lowU true false 1407396358717445 tabT 281479271743492 rf_f_7_pts rf_f_7_Z rf_f_7_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_8_pts : List Nat := [0, 8, 34]
def rf_f_8_Z : List Nat := []
def rf_f_8_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_8 : LowU true 5519032976645 tabT 4 :=
  prove_lowU true false 5519032976645 tabT 5501853107204 rf_f_8_pts rf_f_8_Z rf_f_8_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_9_pts : List Nat := [0, 8, 18, 26]
def rf_f_9_Z : List Nat := []
def rf_f_9_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_9 : LowU true 84215045 tabT 3 :=
  prove_lowU true false 84215045 tabT 16843780 rf_f_9_pts rf_f_9_Z rf_f_9_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_10_pts : List Nat := [0, 8, 18, 26, 34, 50, 58]
def rf_f_10_Z : List Nat := [360293467831665920, 1407396358717445, 5519032976645, 84215045]
def rf_f_10_L : List Nat := [4, 4, 4, 3]
def rf_f_10_mpts : List Nat := [1, 256, 262144, 67108864, 17179869184, 1125899906842624, 288230376151711744]
def rf_f_10_tr : List Nat := [81065002723600576, 658800980192137411, 27021807714435072, 36330338151043202, 36325665217708098, 657525854909235329, 612502983989526560, 18586217637748865, 36319140566284416, 290409658992640, 63065787997233378, 33824835]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_10 : LowU true 361700864190383365 tabT 6 :=
  prove_lowU_T true false 361700864190383365 tabT 72344570884588548 rf_f_10_pts rf_f_10_mpts rf_f_10_Z rf_f_10_L 5 rf_f_10_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_11_pts : List Nat := [0, 4, 34, 38]
def rf_f_11_Z : List Nat := []
def rf_f_11_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_11 : LowU true 365072220245 tabT 3 :=
  prove_lowU true false 365072220245 tabT 73014444100 rf_f_11_pts rf_f_11_Z rf_f_11_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_12_pts : List Nat := [0, 4, 8, 34, 38]
def rf_f_12_Z : List Nat := [88304527626320, 5519032976645, 365072220245]
def rf_f_12_L : List Nat := [4, 4, 3]
def rf_f_12_mpts : List Nat := [1, 16, 256, 17179869184, 274877906944]
def rf_f_12_tr : List Nat := [36455410760824960, 576610320253452354, 630508485490507971, 18586247644055552, 36319140599838848, 55043751160977408, 18586216505677824, 630644721835837632, 576614718291320961, 993959619336384, 18586215440191712, 9853823217449152, 290410136219681, 290410152853536, 18584152244883491, 290410169774082, 18584152244883491, 576601490337169410, 576610286992627904, 594620323937126400, 36319138972965056, 9851659140204736, 27021807714304033, 9009398865203330, 594490681431957600, 2267776557123, 18586247643529442, 36459839945181376, 18999596370362434, 9007270155526210, 9291079430447202, 585468090104819745, 594479688471019555, 36455410811011072, 55037156204744833, 989596972222464, 576476282922475616, 612634687022045184, 36319171176302592, 18586250856894593, 9009535726266496, 54333605664661536, 576469619281108995, 576463057090263107, 36464237992478912, 576469619280982082, 138546526403]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_12 : LowU true 93823560602965 tabT 6 :=
  prove_lowU_T true false 93823560602965 tabT 93531502826564 rf_f_12_pts rf_f_12_mpts rf_f_12_Z rf_f_12_L 5 rf_f_12_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_13_pts : List Nat := [8, 28, 60]
def rf_f_13_Z : List Nat := []
def rf_f_13_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_13 : LowU true 1224997790627664128 tabT 4 :=
  prove_lowU true false 1224997790627664128 tabT 72076285752381440 rf_f_13_pts rf_f_13_Z rf_f_13_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_14_pts : List Nat := [8, 26, 28, 30]
def rf_f_14_Z : List Nat := []
def rf_f_14_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_14 : LowU true 1426085120 tabT 4 :=
  prove_lowU true false 1426085120 tabT 16798720 rf_f_14_pts rf_f_14_Z rf_f_14_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_15_pts : List Nat := [8, 26, 28, 30, 58, 60, 62]
def rf_f_15_Z : List Nat := [1224997790627664128, 360293467831665920, 1426085120]
def rf_f_15_L : List Nat := [4, 4, 4]
def rf_f_15_mpts : List Nat := [256, 67108864, 268435456, 1073741824, 288230376151711744, 1152921504606846976, 4611686018427387904]
def rf_f_15_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_15 : LowU true 6124988953138320640 tabT 5 :=
  prove_lowU_T true false 6124988953138320640 tabT 72151052543087616 rf_f_15_pts rf_f_15_mpts rf_f_15_Z rf_f_15_L 4 rf_f_15_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_16_pts : List Nat := [0, 4, 8, 28]
def rf_f_16_Z : List Nat := []
def rf_f_16_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_16 : LowU true 286331153 tabT 4 :=
  prove_lowU true false 286331153 tabT 17895424 rf_f_16_pts rf_f_16_Z rf_f_16_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_17_pts : List Nat := [0, 4, 8, 28, 60]
def rf_f_17_Z : List Nat := [1157442765409226768, 1224997790627664128, 286331153]
def rf_f_17_L : List Nat := [4, 4, 4]
def rf_f_17_mpts : List Nat := [1, 16, 256, 268435456, 1152921504606846976]
def rf_f_17_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_17 : LowU true 1229782938247303441 tabT 5 :=
  prove_lowU_T true false 1229782938247303441 tabT 76861433372020736 rf_f_17_pts rf_f_17_mpts rf_f_17_Z rf_f_17_L 4 rf_f_17_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_18_pts : List Nat := [0, 4, 18, 22]
def rf_f_18_Z : List Nat := []
def rf_f_18_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_18 : LowU true 5570645 tabT 3 :=
  prove_lowU true false 5570645 tabT 1114180 rf_f_18_pts rf_f_18_Z rf_f_18_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_19_pts : List Nat := [0, 4, 8, 18, 22, 26, 28, 30]
def rf_f_19_Z : List Nat := [286331153, 1347440720, 1426085120, 84215045, 5570645]
def rf_f_19_L : List Nat := [4, 4, 4, 3, 3]
def rf_f_19_mpts : List Nat := [1, 16, 256, 262144, 4194304, 67108864, 268435456, 1073741824]
def rf_f_19_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_19 : LowU true 1431655765 tabT 5 :=
  prove_lowU_T true false 1431655765 tabT 17912900 rf_f_19_pts rf_f_19_mpts rf_f_19_Z rf_f_19_L 4 rf_f_19_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_18⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_20_pts : List Nat := [34, 38, 50, 54, 58, 60, 62]
def rf_f_20_Z : List Nat := [5787213825698693120]
def rf_f_20_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_20 : LowU true 6148914689804861440 tabT 4 :=
  prove_lowU true false 6148914689804861440 tabT 76936200144814080 rf_f_20_pts rf_f_20_Z rf_f_20_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, trivial⟩
    (by decide +kernel)
def rf_f_21_pts : List Nat := [0, 4, 18, 22, 34, 38, 50, 54]
def rf_f_21_Z : List Nat := [22518341739479120, 1407396358717445, 365072220245, 5570645]
def rf_f_21_L : List Nat := [4, 4, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_21 : LowU true 23925738098196565 tabT 4 :=
  prove_lowU true false 23925738098196565 tabT 4785147619639364 rf_f_21_pts rf_f_21_Z rf_f_21_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_18⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_22_pts : List Nat := [0, 4, 8, 18, 22, 26, 28, 30, 34, 38, 50, 54, 58, 60, 62]
def rf_f_22_Z : List Nat := [5787213827046133840, 361700864190383365, 93823560602965, 6124988953138320640, 1229782938247303441, 1431655765, 6148914689804861440, 23925738098196565, 1347440720, 1426085120]
def rf_f_22_L : List Nat := [6, 6, 6, 5, 5, 5, 4, 4, 4, 4]
def rf_f_22_mpts : List Nat := [1, 16, 256, 262144, 4194304, 67108864, 268435456, 1073741824, 17179869184, 274877906944, 1125899906842624, 18014398509481984, 288230376151711744, 1152921504606846976, 4611686018427387904]
def rf_f_22_tr : List Nat := [117093799742589248, 117093870164508867, 117094312545616288, 731988872183419140, 126978199896486208, 18586224132913216, 181129150903898438, 55466169750528067, 1430053418700997, 117093728858165928, 117093939957203269, 576474156955599272, 630508485482395651, 54909851210102979, 1302133152686209, 1148199378376736, 147079482296141856, 19435521080046088, 36328002728239170, 129]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_22 : LowU true 6148914691236517205 tabT 8 :=
  prove_lowU_T true false 6148914691236517205 tabT 76936200162726980 rf_f_22_pts rf_f_22_mpts rf_f_22_Z rf_f_22_L 7 rf_f_22_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_15⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_23_pts : List Nat := [13, 21, 45]
def rf_f_23_Z : List Nat := []
def rf_f_23_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_23 : LowU true 2314885530818453536 tabT 4 :=
  prove_lowU true true 2314885530818453536 tabT 2314850346444259360 rf_f_23_pts rf_f_23_Z rf_f_23_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_24_pts : List Nat := [9, 29, 61]
def rf_f_24_Z : List Nat := []
def rf_f_24_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_24 : LowU true 2449995581255328256 tabT 4 :=
  prove_lowU true false 2449995581255328256 tabT 144152571504762880 rf_f_24_pts rf_f_24_Z rf_f_24_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_25_pts : List Nat := [1, 5, 9, 29]
def rf_f_25_Z : List Nat := []
def rf_f_25_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_25 : LowU true 572662306 tabT 4 :=
  prove_lowU true false 572662306 tabT 35790848 rf_f_25_pts rf_f_25_Z rf_f_25_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_26_pts : List Nat := [29, 49, 53, 61]
def rf_f_26_Z : List Nat := []
def rf_f_26_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_26 : LowU true 2459528347070365696 tabT 3 :=
  prove_lowU true false 2459528347070365696 tabT 144115188111638528 rf_f_26_pts rf_f_26_Z rf_f_26_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_27_pts : List Nat := [1, 9, 33, 49]
def rf_f_27_Z : List Nat := []
def rf_f_27_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_27 : LowU true 144680345676153346 tabT 3 :=
  prove_lowU true false 144680345676153346 tabT 144117387132796928 rf_f_27_pts rf_f_27_Z rf_f_27_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_28_pts : List Nat := [13, 17, 21, 25, 41, 45, 57]
def rf_f_28_Z : List Nat := [2314885530818453536, 2449995581255328256, 572662306, 2459528347070365696, 144680345676153346]
def rf_f_28_L : List Nat := [4, 4, 4, 3, 3]
def rf_f_28_mpts : List Nat := [8192, 131072, 2097152, 33554432, 2199023255552, 35184372088832, 144115188075855872]
def rf_f_28_tr : List Nat := [649503512032458816, 36600784658112707, 567417852133569, 36600853377329184, 19285435050229761, 18581817980358721]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_28 : LowU true 2459565876494606882 tabT 6 :=
  prove_lowU_T true true 2459565876494606882 tabT 2315413304987615778 rf_f_28_pts rf_f_28_mpts rf_f_28_Z rf_f_28_L 5 rf_f_28_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_29_pts : List Nat := [7, 21]
def rf_f_29_Z : List Nat := []
def rf_f_29_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_29 : LowU true 45036683478958240 tabT 4 :=
  prove_lowU true true 45036683478958240 tabT 45036683476860960 rf_f_29_pts rf_f_29_Z rf_f_29_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_30_pts : List Nat := [5, 23, 29, 31]
def rf_f_30_Z : List Nat := []
def rf_f_30_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_30 : LowU true 2694881440 tabT 4 :=
  prove_lowU true false 2694881440 tabT 2138240 rf_f_30_pts rf_f_30_Z rf_f_30_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_31_pts : List Nat := [7, 13, 15, 21, 45, 47]
def rf_f_31_Z : List Nat := [2314885530818453536, 45036683478958240, 2694881440]
def rf_f_31_L : List Nat := [4, 4, 4]
def rf_f_31_mpts : List Nat := [128, 8192, 32768, 2097152, 35184372088832, 140737488355328]
def rf_f_31_tr : List Nat := [577445918002657472, 54615081220309187, 594488414762711040, 36739081564594339, 585468021368567808, 36314739878395969]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_31 : LowU true 11574427654092267680 tabT 6 :=
  prove_lowU_T true true 11574427654092267680 tabT 11574251732229685280 rf_f_31_pts rf_f_31_mpts rf_f_31_Z rf_f_31_L 5 rf_f_31_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_32_pts : List Nat := [9, 27, 59]
def rf_f_32_Z : List Nat := []
def rf_f_32_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_32 : LowU true 720586935663331840 tabT 4 :=
  prove_lowU true false 720586935663331840 tabT 144126183225690112 rf_f_32_pts rf_f_32_Z rf_f_32_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_33_pts : List Nat := [3, 17]
def rf_f_33_Z : List Nat := []
def rf_f_33_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_33 : LowU true 2814792717434890 tabT 4 :=
  prove_lowU true true 2814792717434890 tabT 2814792717303810 rf_f_33_pts rf_f_33_Z rf_f_33_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_34_pts : List Nat := [1, 9, 33, 35]
def rf_f_34_Z : List Nat := []
def rf_f_34_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_34 : LowU true 11038065953290 tabT 3 :=
  prove_lowU true false 11038065953290 tabT 10995116279816 rf_f_34_pts rf_f_34_Z rf_f_34_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_35_pts : List Nat := [1, 9, 19, 27]
def rf_f_35_Z : List Nat := []
def rf_f_35_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_35 : LowU true 168430090 tabT 3 :=
  prove_lowU true false 168430090 tabT 33687560 rf_f_35_pts rf_f_35_Z rf_f_35_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_36_pts : List Nat := [3, 11, 17, 25, 41, 43, 57]
def rf_f_36_Z : List Nat := [720586935663331840, 2814792717434890, 144680345676153346, 11038065953290, 168430090]
def rf_f_36_L : List Nat := [4, 4, 3, 3, 3]
def rf_f_36_mpts : List Nat := [8, 2048, 131072, 33554432, 2199023255552, 8796093022208, 144115188075855872]
def rf_f_36_tr : List Nat := [36596492920313984, 81067130291888129, 1574501758800196, 1275434596045154, 73605708574626082, 614037666066202628, 9176524062728261, 27586747311456259, 36596491889152130, 18583945583919105, 64888781497827330, 18586219182424067, 10135298193369088, 55173633085931556, 55309835088433411, 577727392979230723, 33824836]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_36 : LowU true 723401728380766730 tabT 6 :=
  prove_lowU_T true true 723401728380766730 tabT 579275545154945538 rf_f_36_pts rf_f_36_mpts rf_f_36_Z rf_f_36_L 5 rf_f_36_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_37_pts : List Nat := [9, 27, 29, 31]
def rf_f_37_Z : List Nat := []
def rf_f_37_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_37 : LowU true 2852170240 tabT 4 :=
  prove_lowU true false 2852170240 tabT 33597440 rf_f_37_pts rf_f_37_Z rf_f_37_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_38_pts : List Nat := [9, 27, 29, 31, 59, 61, 63]
def rf_f_38_Z : List Nat := [2449995581255328256, 720586935663331840, 2852170240]
def rf_f_38_L : List Nat := [4, 4, 4]
def rf_f_38_mpts : List Nat := [512, 134217728, 536870912, 2147483648, 576460752303423488, 2305843009213693952, 9223372036854775808]
def rf_f_38_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_38 : LowU true 12249977906276641280 tabT 5 :=
  prove_lowU_T true false 12249977906276641280 tabT 144302105086175232 rf_f_38_pts rf_f_38_mpts rf_f_38_Z rf_f_38_L 4 rf_f_38_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_39_pts : List Nat := [1, 5, 19, 23]
def rf_f_39_Z : List Nat := []
def rf_f_39_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_39 : LowU true 11141290 tabT 3 :=
  prove_lowU true false 11141290 tabT 2228360 rf_f_39_pts rf_f_39_Z rf_f_39_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_40_pts : List Nat := [1, 5, 9, 19, 23, 27, 29, 31]
def rf_f_40_Z : List Nat := [572662306, 2694881440, 2852170240, 168430090, 11141290]
def rf_f_40_L : List Nat := [4, 4, 4, 3, 3]
def rf_f_40_mpts : List Nat := [2, 32, 512, 524288, 8388608, 134217728, 536870912, 2147483648]
def rf_f_40_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_40 : LowU true 2863311530 tabT 5 :=
  prove_lowU_T true false 2863311530 tabT 35825800 rf_f_40_pts rf_f_40_mpts rf_f_40_Z rf_f_40_L 4 rf_f_40_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_41_pts : List Nat := [17, 21, 25, 57]
def rf_f_41_Z : List Nat := [2459528347070365696]
def rf_f_41_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_41 : LowU true 12297641735351828480 tabT 4 :=
  prove_lowU true true 12297641735351828480 tabT 12153526547240189952 rf_f_41_pts rf_f_41_Z rf_f_41_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, trivial⟩
    (by decide +kernel)
def rf_f_42_pts : List Nat := [1, 5, 9, 33, 35, 37, 39]
def rf_f_42_Z : List Nat := [11038065953290]
def rf_f_42_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_42 : LowU true 187647121205930 tabT 4 :=
  prove_lowU true false 187647121205930 tabT 186916976765064 rf_f_42_pts rf_f_42_Z rf_f_42_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, trivial⟩
    (by decide +kernel)
def rf_f_43_pts : List Nat := [3, 7, 17, 21]
def rf_f_43_Z : List Nat := [45036683478958240, 2814792717434890, 11141290]
def rf_f_43_L : List Nat := [4, 4, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_43 : LowU true 47851476196393130 tabT 4 :=
  prove_lowU true true 47851476196393130 tabT 47851476194164770 rf_f_43_pts rf_f_43_Z rf_f_43_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_44_pts : List Nat := [3, 7, 11, 13, 15, 17, 21, 25, 41, 43, 45, 47, 57]
def rf_f_44_Z : List Nat := [2459565876494606882, 11574427654092267680, 723401728380766730, 12249977906276641280, 2863311530, 12297641735351828480, 187647121205930, 47851476196393130, 2314885530818453536, 2449995581255328256]
def rf_f_44_L : List Nat := [6, 6, 6, 5, 5, 4, 4, 4, 4, 4]
def rf_f_44_mpts : List Nat := [8, 128, 2048, 8192, 32768, 131072, 2097152, 33554432, 2199023255552, 8796093022208, 35184372088832, 140737488355328, 144115188075855872]
def rf_f_44_tr : List Nat := [630530687234382144, 145540533103902726, 576352467828996, 73201503884808288, 286287538692357, 144401338175594912, 38285105475104962, 54624187567321153, 90382054843506819, 91222562831882816, 576352492476736, 117938432944378220, 54632884959584256, 36886562134573187, 108935285018204608, 19712253877053632, 576352417349633, 36453208524329248, 576484947464826945, 2137458206050345, 73219026294167872, 27021738475274628, 73205763435938113, 128075615529611458, 54641399714820290, 18305220434460803, 36886557949952451, 612511616411373639, 54630340643279109, 1411842815557763, 612490002443288998, 108662743574528326, 19149303931469889, 54896900826210817, 54637001619165186, 576465220218650755, 668080860461015136, 578008869048033285, 612525009119870981, 73201437321199624, 576352468095237, 37190366764732512, 91228749143482563, 18458603405713669, 38285067927957639, 91198478719397953, 145540464384434436, 90360064628240516, 108662743524200712, 54624158650204225, 54898615591919747, 90920886525497602, 153685407211991234, 19562513080000769, 54896700154728513, 585468021377990658, 38285067927957633, 54624018501742657, 285943563026563, 1146139940491616, 91215759518337248, 576469757810729476, 127233320902987879, 19843988056711432, 18313606383300673, 73201567217750152, 576352467570949, 576352935743591, 54624292860858476, 54896898686845059, 126949683544461570, 73201643469930951, 576352467315008, 91233359237484960, 54641399714820290, 36334461268545667, 54624021254516801, 110061183842648195, 54641399714820290, 38003589823332483, 1691090222592065, 73482974095499624, 576352467833092, 73482911684235362, 30399438195802629, 36886557908549953, 72633946973671494, 73773039426764865, 612494022565179527, 18322402476310598, 19149303922845696, 82049958949429761, 18460800264712324, 54896486890078273, 576465220161110018, 207249477728]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_44 : LowU true 12297829382473034410 tabT 8 :=
  prove_lowU_T true true 12297829382473034410 tabT 12153527277384630818 rf_f_44_pts rf_f_44_mpts rf_f_44_Z rf_f_44_L 7 rf_f_44_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_28⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_38⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_43⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_45_pts : List Nat := [4, 5, 37, 53]
def rf_f_45_Z : List Nat := []
def rf_f_45_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_45 : LowU true 13511005043687472 tabT 3 :=
  prove_lowU true false 13511005043687472 tabT 4503668349992960 rf_f_45_pts rf_f_45_Z rf_f_45_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_46_pts : List Nat := [37, 53, 60, 61]
def rf_f_46_Z : List Nat := []
def rf_f_46_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_46 : LowU true 3472328295419215872 tabT 3 :=
  prove_lowU true false 3472328295419215872 tabT 4556444904980480 rf_f_46_pts rf_f_46_Z rf_f_46_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_47_pts : List Nat := [4, 5, 28, 29]
def rf_f_47_Z : List Nat := []
def rf_f_47_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_47 : LowU true 808464432 tabT 3 :=
  prove_lowU true false 808464432 tabT 3158016 rf_f_47_pts rf_f_47_Z rf_f_47_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_48_pts : List Nat := [4, 5, 28, 29, 37, 53, 60, 61]
def rf_f_48_Z : List Nat := [2314885530818453536, 1157442765409226768, 13511005043687472, 3472328295419215872, 808464432]
def rf_f_48_L : List Nat := [4, 4, 3, 3, 3]
def rf_f_48_mpts : List Nat := [16, 32, 268435456, 536870912, 137438953472, 9007199254740992, 1152921504606846976, 2305843009213693952]
def rf_f_48_tr : List Nat := [99103381134788736, 100510756017031168, 81084584569096320, 290409676032000, 19019489627355298, 576478415390249090, 576474157433237701, 676666222506430469, 576474156401951045, 36596421004628192, 18586218661421121, 9009741884434560, 18586247636078624, 36314809654313155, 621496958502043714, 9007236307222723, 18586217033650213, 18586214383229056, 4537649995905]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_48 : LowU true 3472328296227680304 tabT 6 :=
  prove_lowU_T true false 3472328296227680304 tabT 4556444908138496 rf_f_48_pts rf_f_48_mpts rf_f_48_Z rf_f_48_L 5 rf_f_48_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_45⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_49_pts : List Nat := [0, 1, 33, 49]
def rf_f_49_Z : List Nat := []
def rf_f_49_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_49 : LowU true 844437815230467 tabT 3 :=
  prove_lowU true false 844437815230467 tabT 281479271874560 rf_f_49_pts rf_f_49_Z rf_f_49_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_50_pts : List Nat := [0, 1, 8, 9, 33, 49]
def rf_f_50_Z : List Nat := [144680345676153346, 844437815230467]
def rf_f_50_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_50 : LowU true 217020518514230019 tabT 4 :=
  prove_lowU true false 217020518514230019 tabT 216457559970873344 rf_f_50_pts rf_f_50_Z rf_f_50_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_51_pts : List Nat := [8, 9, 28, 29]
def rf_f_51_Z : List Nat := []
def rf_f_51_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_51 : LowU true 855651072 tabT 3 :=
  prove_lowU true false 855651072 tabT 50343936 rf_f_51_pts rf_f_51_Z rf_f_51_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_52_pts : List Nat := [8, 9, 28, 29, 60, 61]
def rf_f_52_Z : List Nat := [2449995581255328256, 1224997790627664128, 855651072]
def rf_f_52_L : List Nat := [4, 4, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_52 : LowU true 3674993371882992384 tabT 4 :=
  prove_lowU true false 3674993371882992384 tabT 216228857257144320 rf_f_52_pts rf_f_52_Z rf_f_52_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_53_pts : List Nat := [49, 53, 60, 61]
def rf_f_53_Z : List Nat := []
def rf_f_53_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_53 : LowU true 3689292519746568192 tabT 3 :=
  prove_lowU true false 3689292519746568192 tabT 220957856717864960 rf_f_53_pts rf_f_53_Z rf_f_53_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_54_pts : List Nat := [28, 29, 49, 53, 60, 61]
def rf_f_54_Z : List Nat := [2459528347070365696, 3689292519746568192]
def rf_f_54_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_54 : LowU true 3689292520605548544 tabT 4 :=
  prove_lowU true false 3689292520605548544 tabT 220957856771538944 rf_f_54_pts rf_f_54_Z rf_f_54_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_55_pts : List Nat := [0, 1, 4, 5, 8, 9, 33, 37]
def rf_f_55_Z : List Nat := []
def rf_f_55_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_55 : LowU true 56294136361779 tabT 4 :=
  prove_lowU true false 56294136361779 tabT 56148107472896 rf_f_55_pts rf_f_55_Z rf_f_55_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_56_pts : List Nat := [33, 37, 49, 53, 60, 61]
def rf_f_56_Z : List Nat := [3472328295419215872, 3689292519746568192]
def rf_f_56_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_56 : LowU true 3689348813882916864 tabT 4 :=
  prove_lowU true false 3689348813882916864 tabT 221014004825325568 rf_f_56_pts rf_f_56_Z rf_f_56_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_57_pts : List Nat := [0, 1, 4, 5, 8, 9, 28, 29]
def rf_f_57_Z : List Nat := [572662306, 286331153, 808464432, 855651072]
def rf_f_57_L : List Nat := [4, 4, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_57 : LowU true 858993459 tabT 4 :=
  prove_lowU true false 858993459 tabT 53686272 rf_f_57_pts rf_f_57_Z rf_f_57_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_58_pts : List Nat := [0, 1, 4, 5, 8, 9, 28, 29, 33, 37, 49, 53, 60, 61]
def rf_f_58_Z : List Nat := [2459565876494606882, 3472328296227680304, 1229782938247303441, 217020518514230019, 3674993371882992384, 3689292520605548544, 56294136361779, 3689348813882916864, 858993459, 1224997790627664128]
def rf_f_58_L : List Nat := [6, 6, 5, 4, 4, 4, 4, 4, 4, 4]
def rf_f_58_mpts : List Nat := [1, 2, 16, 32, 256, 512, 268435456, 536870912, 8589934592, 137438953472, 562949953421312, 9007199254740992, 1152921504606846976, 2305843009213693952]
def rf_f_58_tr : List Nat := [612516563604130176, 576496358119202822, 153122530258354824, 181973578904805442, 18605935800115846, 576495936710644106, 45036442952007688, 182963212533375362, 36459842084545153, 18340542263331072, 607379244191882, 281476085588388, 182536531089580576, 18612679400759944, 181877262098370753, 54329212468330498, 684556628973846657, 54620068692897994, 307938468720642, 759006079486026278, 38438928824541192, 108959678167257224, 118219638498158720, 55907970520981890, 191403132375957506, 36882235609067715, 1693798871345664, 31276555829666, 39019470896783751, 173388724737024001, 108377350414311490, 612639084013846530, 20860006106689665, 38872271628280449, 119345461093492992, 648544777570619777, 118220078631239686, 11259070539393280, 55769428834386112, 63050978900849091, 117094036989817219, 155937346586411398, 18441012353433795, 18586866110960266, 13230647183488, 90947413285666819, 54643803790018688, 585386863899011, 648527217613349280, 153122937086945664, 109915985384859648, 756618144173654022, 567561271914696, 18735679228092648, 110650487077863490, 171174169389074688, 2537812565951042, 128944401648194080, 117094073621309440, 286319701659778, 164944862487814634, 648527628958736773, 756613613116205824, 180432882446110858, 36625557072932930, 720584806393971137, 136797491518947328, 38192644156848128, 63332491456577537, 65865628866838979, 576469628021381184, 612496732655460490, 594506147071824064, 720584809117675715, 36321542006902915, 2010320120971265, 2392544937771494, 576469898606191136, 576492227034353800, 45036479577616711, 2251802078912961, 135108510669079072, 180430556067557506, 28713058981945418, 20873200212795394, 38876944569475713, 144115259060812160, 153122943671468103, 38289977041789450, 181973580127678529, 54333611016482951, 607079266000961, 36919538927547043, 19989605693522051, 153159770861766656, 144715521460832256, 684552092378988610, 118219497298489990, 37875978820159744, 18624077740925569, 126391748931357056, 1974862580548034, 1973073649865130, 648555729880875494, 720580484018502016, 576474436069240832, 576498135833796803, 135389985637151171, 13408367833543, 136797054631936000, 54923432032237952, 182963237062344711, 612494087131496577, 128352592610197608, 576482955188109315, 56026861070721352, 594506080499822915, 648685474274873410, 576498135832985730, 2001600268761472, 3273400673, 37603305270841539, 585361177337863, 584940220186656, 37603305270841834, 162697485432283143, 136797319718250496, 146400385682639232, 720606936219275848, 18300412863979587, 765752675248908544, 155374816501170624, 18586739411264106, 720602879506939913, 117094012461797382, 37858386600567178, 39019470894948993, 63332491456577537, 720587141706022915, 576494149969125507, 9290873363759497, 2137450604925088, 576619088957170272, 182963309002400385, 182008763275321409, 576487280286892034, 108658831277451270, 612494360868552770, 163275690028828810, 720582538053042438, 576474188037238784, 72383325456826566, 38570902263212032, 9007272304320642, 612496285075247200, 63332491465326696, 65302401881079811, 301541080963712, 290685635009252, 578290346112848296, 37858386684542982, 36336735973544070, 110804394101967360, 576487763429818368, 110908012839854726, 162974054465536001, 594488791629838400, 684547149822181441, 73790871041503497, 108658212433444870, 720615728966795330, 871022697906371, 117094003872632929, 162974054465415424, 858074336999936, 20873199088578976, 730146160490708994, 55063552033169409, 18887410793081344, 648522814215585794, 2861517666263106, 92649831918602400, 182681797660770882, 190980783014412929, 110642146880700426, 18606210678548608, 180434707136647562, 612494096249921606, 164702514829334656, 126703672131062528, 684578009260501376, 128920082972680583, 9570220253380737, 576470167981658210, 182963273140797604, 144152983788069377, 180467242050291712, 684723075045392456, 36596842977820932, 20846810425987204, 695410327975755778, 576480990190503936, 20868801696901536, 290960580059777, 162697009243886242, 18340473534454528, 145524805469212810, 154248775924222208, 607514536206663, 128950801183023648, 126393534655264768, 1979647065350218, 191403122845552812, 38848050068193346, 110369320937193985, 182536531089686534, 144432535728947202, 128352591646720006, 36636174115815432, 137360477006598278, 180432470095697920, 1693670978379850, 180434707136684452, 684551690254295110, 602603407022464, 180461332747788836, 146934481954144258, 192106683021918849, 46865586382176394, 39019470813438018, 102456971650666634, 189854872901259329, 801640873870753930, 2819182173626498, 183005361029556384, 46865585812930562, 857829164449922, 36638476250921512, 857828627579018, 47287936781922984, 18303054671777923, 9158932029925632, 181975771552456704, 657525693875890176, 20873199644442626, 1979612812804554, 568042728202656, 20978682967892648, 290959355304064, 163967978769248775, 36346144672071682, 128920497890560256, 126393259777357824, 612494096216367178, 128101971763927168, 182158737075380224, 181973578887618567, 19747299810869383, 18624077742244230, 38737995842979968, 37440718142476929, 20860005504385031, 720585160200421386, 327791921373322, 612491748379464034, 576507481717342215, 36354940748472386, 18340542253930496, 48414316734451850, 164240656594936385, 126393259777348103, 720585158050222154, 569685032571018, 128385712201953408, 20873231823175690, 18621398874853513, 1979472213049351, 37722739654009248, 189714205338282496, 684578068216815617, 38848024407187591, 10133512025407489, 576501028963258758, 20868802166165641, 38746797414580806, 1693944782700553, 180434702841717152, 612494096249921606, 648544805655419008, 136797395016241536, 20310249799417993, 182554123275730950, 108403738709999618, 18605935801427968, 291001214701962, 109779787157233702, 18603881227362757, 108677928348815754, 39028266905411650, 100768121756848266, 189854872901259329, 693554482813862026, 288656162300034, 175924024973984, 585470847003659046, 47993683091521568, 146934473932447874, 40303981494913, 27022156245254408, 326143727110656, 36600681748501094, 54923426527346689, 20561420475435008, 180470128872559233, 2861650812766208, 1972936245266854, 36596839747711402, 756617932208869510, 860505405929536, 19145188253659370, 328204238197386, 10696670822531264, 1146104070668320, 857834371691110, 720589386328062496, 325731410530563, 36602742231269892, 17868274537033, 40303981494914, 27022156245254408, 326143727110656, 36600681748501094, 54923426527346689, 20561420475435008, 2819708323926657, 684565051229208608, 175922968044161, 72915840325910531, 9009810746917059, 172825915510906912, 172827834723610824, 64739524454023177, 594615891574952196, 576465841856872451, 648536261186830628, 765612667334336548, 9147947119805066, 2955498026999938, 63332075928813664, 9288914750541833, 19281040837345280, 73201645584392192, 720581036375048833, 82191008879907457, 720581036375056641, 576506932328701994, 20873236116949376, 175922968305794, 65302404530307075, 180592587550363657, 171277524571000905, 82349027237194112, 18586833932034689, 729583345792756224, 63332079201030147, 73047164227944680, 63050978900838784, 684551615563182601, 36602742231269888, 20591723695050882, 325731412910148, 576601500548632644, 37172604791947850, 11259102149869578, 989564239909056, 19175798477160672, 18340129972177280, 81065072465547914, 1144053123121160, 11259069954826340, 9007409305522368, 162455318004236513, 20873236116949376, 175922968297602, 594615891583304259, 20411343582527683, 325731412648008, 117095789435709862, 19747305188499588, 18582169590432004, 63334756028254720, 55907970522447875, 657525625120364928, 658651725321732356, 19173971664597030, 290414985220743, 55032801091387432, 1986405245820935, 72343958853259681, 286603167932490, 2427724906365120, 2674046640717832, 1146104104129126, 74494121620816102, 731835567748849673, 1268837066104841, 174517131797350816, 9009810646249664, 858246288400416, 65442935357585953, 63332079201030147, 756606937136762880, 2575606140123520, 72917412199161896, 184752992684035, 11259620833263648, 792774276277600874, 9185320703234090, 90931922846485152, 571825671376961, 29422932267115168, 90919303746035713, 756644462710661121, 2573521486094472, 576485113359276584, 576472056657891686, 2542148209877158, 155374187178369640, 171138985005941248, 73350662664264064, 155937765304842624, 81205572230709828, 792802893568829440, 576627881359978505, 37476313901565952, 54903598811459717, 66010283367333891, 54615190683521219, 18307143497420866, 66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_58 : LowU true 3689348814741910323 tabT 8 :=
  prove_lowU_T true false 3689348814741910323 tabT 221014004879011840 rf_f_58_pts rf_f_58_mpts rf_f_58_Z rf_f_58_L 7 rf_f_58_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_28⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_52⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_54⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_56⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_57⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_59_pts : List Nat := [2, 3, 32]
def rf_f_59_Z : List Nat := []
def rf_f_59_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_59 : LowU true 64424509455 tabT 4 :=
  prove_lowU true true 64424509455 tabT 60129542147 rf_f_59_pts rf_f_59_Z rf_f_59_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_60_pts : List Nat := [0, 1, 18, 19]
def rf_f_60_Z : List Nat := []
def rf_f_60_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_60 : LowU true 983055 tabT 3 :=
  prove_lowU true false 983055 tabT 196620 rf_f_60_pts rf_f_60_Z rf_f_60_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_61_pts : List Nat := [2, 3, 16, 17, 32, 48]
def rf_f_61_Z : List Nat := [2814792717434890, 1407396358717445, 64424509455, 844437815230467, 983055]
def rf_f_61_L : List Nat := [4, 4, 4, 3, 3]
def rf_f_61_mpts : List Nat := [4, 8, 65536, 131072, 4294967296, 281474976710656]
def rf_f_61_tr : List Nat := [576603860614514880, 585608693920825632, 54888002710937729, 36596215919694020, 36596493004046657, 857828466630721, 72200839787983200, 36596525124302848, 576465289954476289, 36596215919685891, 82340231144407041, 18586219182424068, 73051555829397504, 18586214383227075]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_61 : LowU true 4222189076152335 tabT 6 :=
  prove_lowU_T true true 4222189076152335 tabT 3940709804277763 rf_f_61_pts rf_f_61_mpts rf_f_61_Z rf_f_61_L 5 rf_f_61_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_62_pts : List Nat := [0, 1, 8, 9, 33, 34, 35]
def rf_f_62_Z : List Nat := [5519032976645, 64424509455, 11038065953290]
def rf_f_62_L : List Nat := [4, 4, 3]
def rf_f_62_mpts : List Nat := [1, 2, 256, 512, 8589934592, 17179869184, 34359738368]
def rf_f_62_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_62 : LowU true 16557098929935 tabT 5 :=
  prove_lowU_T true false 16557098929935 tabT 16496969387020 rf_f_62_pts rf_f_62_mpts rf_f_62_Z rf_f_62_L 4 rf_f_62_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_63_pts : List Nat := [8, 9, 26, 27]
def rf_f_63_Z : List Nat := []
def rf_f_63_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_63 : LowU true 251662080 tabT 3 :=
  prove_lowU true false 251662080 tabT 50334720 rf_f_63_pts rf_f_63_Z rf_f_63_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_64_pts : List Nat := [8, 9, 26, 27, 58, 59]
def rf_f_64_Z : List Nat := [720586935663331840, 360293467831665920, 251662080]
def rf_f_64_L : List Nat := [4, 4, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_64 : LowU true 1080880403494997760 tabT 4 :=
  prove_lowU true false 1080880403494997760 tabT 216189274838535168 rf_f_64_pts rf_f_64_Z rf_f_64_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_63⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_65_pts : List Nat := [33, 34, 35, 49, 50, 51, 58, 59]
def rf_f_65_Z : List Nat := []
def rf_f_65_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_65 : LowU true 1085102592318504960 tabT 4 :=
  prove_lowU true false 1085102592318504960 tabT 216470754059878400 rf_f_65_pts rf_f_65_Z rf_f_65_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_66_pts : List Nat := [0, 1, 8, 9, 18, 19, 26, 27, 33, 34, 35, 49, 50, 51, 58, 59]
def rf_f_66_Z : List Nat := [723401728380766730, 361700864190383365, 4222189076152335, 16557098929935, 217020518514230019, 1080880403494997760, 1085102592318504960, 360293467831665920, 2814792717434890, 1407396358717445]
def rf_f_66_L : List Nat := [6, 6, 6, 5, 4, 4, 4, 4, 4, 4]
def rf_f_66_mpts : List Nat := [1, 2, 256, 512, 262144, 524288, 67108864, 134217728, 8589934592, 17179869184, 34359738368, 562949953421312, 1125899906842624, 2251799813685248, 288230376151711744, 576460752303423488]
def rf_f_66_tr : List Nat := [74168660669688192, 576478622588612807, 135108473129812231, 54901364479754720, 1284234547316736, 56308396747919648, 18586251932352520, 18304808109219911, 82190902631600258, 36596454332039462, 154248880086581761, 126391199166111849, 1143973255053763, 1425482466472416, 18586257299882272, 73485722271365248, 290409650867072, 18881063854821602, 36314809647239298, 73214288323440706, 1161084330080512, 576482742611476776, 18586217638555973, 18304808695910728, 90072306081075330, 18586257300937280, 18304808628801861, 2256337464463490, 738628272182526312, 18304808209621121, 576491817886814338, 55045951240802567, 91215759519383556, 73201601527691392, 18881056338092161, 648536009428177026, 54909961873129476, 576465289963899008, 36314809646325763, 65583740474376258, 18999564719634944, 36314809647239298, 774637004079501378, 135107988872261895, 82210759354630664, 576482742619883776, 18586217638555973, 18304808695910728, 145702888320798850, 648540688778534980, 19144836066320513, 2428314381717634, 36596215919841828, 2159956234875329, 72917687545627104, 1284234547317120, 1024745944912164, 36325665217708264, 36596215919702082, 54908167599431745, 82191017546088707, 56035789837959488, 74050287065890819, 1429915979747588, 126391199166111844, 63613415637401925, 36596424260845571, 18586216581439489, 136797187765182593, 36596463921017157, 18586216581447681, 290409649807489, 19034985819181282, 585468022458945666, 585468231511179524, 857833415393323, 9147941089194432, 74065852562952192, 155374738007920900, 18586214383229184, 18586257300926659, 576480818469011720, 2427730281373764, 290409599737956, 750133046853896800, 576478830542209536, 36596454257737732, 155374741270561025, 36451010591857152, 18586214383226946, 82190976745734403, 36596454332039460, 154248880087630337, 290409599737961, 36598344167981507, 738731080723214785, 72906556628535296, 19281040803646144, 29273990285496450, 648531611381665922, 135108268119818247, 2265203450314947, 36598894334967840, 1284234480206337, 54901365461750048, 576465289953419393, 860574124875905, 36330338770894888, 82190971357888578, 64176365590824960, 36596215919688064, 12137028552622081, 720589386849978400, 9009535785128196, 72917549587112041, 1284234597648384, 1024745944912160, 36325665217708264, 36596215919702082, 66335743060484161, 9147940645896387, 612511818794928128, 36328143480422595, 36325665217708098, 55067941473357890, 612494086982863360, 19281040803643587, 18999564719624322, 750130883834679426, 55037158403248128, 91356226508701700, 55466582067388484, 74346777783861248, 36596356597172224, 36323812971126849, 36314809653788738, 828842651888386114, 36598963205320901, 91356226474876929, 55466101031051332, 738594876538757249, 55037158419873833, 1284234413097412, 1020347898401056, 36326214975357163, 36314809653788738, 55318630124490818, 576480823289594051, 63613415637403652, 36596394185720041, 55065878798540865, 2128657740988611, 2111069910597639, 73324236264980743, 84161301521637444, 18586218107259136, 18586251932368904, 576496452071858305, 576498686125703175, 127532353789626368, 91514622703857988, 18586214383229184, 36451014946064384, 1429574580449346, 18586220808904809, 2256337463681153, 648554127311274280, 100345834641557796, 2256337472866560, 18304808144359976, 90214963420598402, 155376936057571328, 99079535407925248, 144405597777052101, 36314809654837573, 576483124796457026, 90929958486286465, 36341129222197253, 18586214383226946, 91637706366550024, 36512587599841280, 54925622380888130, 18586220808904771, 2111577721675905, 720611442581047328, 1407375420457515, 36328143474294816, 36468610931130434, 144973014411776066, 1284230689069632, 155374738007920928, 18586214383229184, 54909820071968800, 17876341787136, 576601528447283715, 36596627163060224, 126391199166111809, 74065852562952192, 18586214383227140, 576478658022350977, 4537649995905, 146545658674151429, 657666289065525511, 145560496245055617, 36314809656183040, 720716683773214786, 290409650602440, 144405597734830372, 18304808695925248, 155377004726718594, 36598344579039684, 2427724947009729, 18586220808904809, 648659393067622529, 100345834641557796, 54892158117758976, 738625876119269573, 36596627163060808, 36596488633589825, 9007791970714113, 155374771260899776, 72915213175785984, 27023797324496899, 36596215919677570, 18586247636206017, 81065274329276545, 127258068515029317, 2427730281373767, 290409599737961, 27023797324496928, 720589346097074306, 36341129222197256, 18586214383226946, 156394538365255688, 39268123144, 144405598195286048, 82191006733336580, 648556279626997889, 576465289953419393, 9007542852126720, 18586217638556200, 18586251932368904, 738625732691107969, 1315020336275585, 144405597733781796, 18304808695925248, 155658411035594882, 19298632403001412, 29555465262207106, 81064864193450114, 22025204662560, 73214629773332480, 648540688778534980, 73188031594766465, 73201570439518208, 1301826196742273, 92328330011889956, 36596215919841285, 576601494155689985, 144405598195171588, 19162602182705156, 36486199310815362, 100205436414201922, 72348003689585216, 29555221655199873, 81064864193450114, 155374738007920932, 36348283127366184, 648531747747139650, 127259674940803689, 74045790317737984, 74027922148425732, 19158199841193988, 648538893534105730, 2256337464590340, 36314809654837800, 36468609790263362, 11259209169530946, 612494086973178144, 19281040803643587, 19025953032245378, 54918477684936834, 576491821560000512, 9007752282927111, 144405598329503776, 81065106826477572, 36323675649351809, 54901159303319618, 740701408816136195, 2271866035380353, 576621731974777572, 649784989751181636, 36323675649351809, 576474428587118658, 56154265906868231, 2427764625899523, 91620110288158752, 92328330012676359, 36596215919820805, 27021947334426625, 91492773148758146, 36596627163060800, 19444250047946817, 9007409204826242, 63613692697903136, 36596355531538629, 18304808176861633, 1425316035694722, 20006996509995234, 36323813524246658, 648659084937531458, 738594876546875717, 18881056338771971, 36314809647239298, 92200648166608962, 290410272296967, 864216190565090, 801641082101320484, 290410187603973, 18881062781227241, 585468022458945666, 11540852539150368, 859955549184069, 1425249463828512, 18876658292117730, 36596492980195458, 73486959171346497, 91230877854343173, 55466101031051335, 576465289953419393, 18586247636474112, 91065954951248448, 18586220808904771, 290409666584705, 864216190565090, 1427166178072868, 738615146688036910, 36328212151664835, 91065952166744130, 90362402147147843, 18586218723279173, 65583881152379008, 19989260996989125, 747597609044283522, 100205442917204000, 73201567260475716, 576474160721576199, 90362402700280135, 73482878935907008, 1139338859782273, 648522883992146212, 36596215919685955, 135108469858251073, 54901341931176388, 36596496702910791, 156359358228201985, 81628092305653768, 18881023069134917, 866486063468674, 135671009675333984, 55079072938074181, 91675355430125571, 290409667510277, 18586216581320937, 90254545837629569, 54903806043103361, 9007233615284224, 859955616825600, 290409650602464, 18304808150630626, 11259209135952002, 576480818407940201, 576476282922475588, 576751161903161411, 576478623789744128, 63050645024276768, 18876626138300613, 1143806229483650, 36596215919690080, 9007479065149697, 576476282965983465, 18586216564662275, 63613692697116679, 36596424260845571, 290409599737921, 18304808628797732, 11292396734124162, 55065878866335776, 657525828051402755, 290410194927621, 18881054191292642, 73183564845551746, 738603782144786756, 648522883992142087, 612494086973308932, 36314809646317571, 1427166730387522, 576478830357655778, 1024745944913920, 36325665217708264, 36596215919702082, 10293903275196417, 81065176081649952, 65599681228972132, 65599200236157440, 126391199200458752, 36314809645670529, 857829179654210, 160842231066912, 858134474129449, 54901329995252160, 18586247637106695, 81065106826080456, 36323675649351809, 36451010591854658, 54920880753504322, 1301826204860416, 144405597734830372, 18304808695925248, 28148017363161218, 648536148511035522, 648522883992272900, 36314809646342147, 720756260823273538, 576474189116997892, 36598344579041792, 55067945802588161, 18586217688877568, 576480818458540160, 576476282922475588, 576751161903161411, 648536219461879808, 576478626883580103, 612522534789460167, 1266641824653441, 144405597734306084, 18304808628816384, 36328173420417154, 54920605875597378, 36459810408921088, 82190971358412866, 64176365590825216, 36596215919688064, 82755842186938369, 210050875396, 73214872984224064, 2427730281373764, 54333605128183908, 144405598346182851, 81065106826506244, 648556279626997889, 648522883991347329, 290409658451968, 859955616825600, 290409650602464, 18304808150630626, 11259209135952002, 72917549587112041, 18586218107259136, 18586217033513088, 65763995537383553, 36596423799603395, 36596425342058753, 91083547154989057, 290409599737923, 90215238297846048, 576478660170877504, 1407374884354560, 36596424260735328, 18586251931439617, 55591312262701185, 18586217638555843, 73485035086283016, 29555221655199873, 101612537493328002, 73183495052595461, 74168659643728196, 91065952166744324, 72348003637665859, 137641473662386180, 63613415637401860, 36596425342058755, 18586216581439489, 127510982032629889, 126100999071858948, 92055720995848452, 1161155179839493, 36596425342058788, 18586256226406913, 27021877004476545, 56154262217691266, 83316877111066627, 144405597726722304, 36314809655886149, 36598619005272130, 91356226474876929, 55466238470004804, 91483905080959105, 101612676057159936, 36596421004628227, 36323813038637057, 649784984844374082, 65599200192634948, 36596355070558211, 17309761]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_66 : LowU true 1085102592571150095 tabT 8 :=
  prove_lowU_T true false 1085102592571150095 tabT 216470754110409740 rf_f_66_pts rf_f_66_mpts rf_f_66_Z rf_f_66_L 7 rf_f_66_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_65⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_67_pts : List Nat := [6, 7, 36]
def rf_f_67_Z : List Nat := []
def rf_f_67_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_67 : LowU true 1030792151280 tabT 4 :=
  prove_lowU true true 1030792151280 tabT 962072674352 rf_f_67_pts rf_f_67_Z rf_f_67_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_68_pts : List Nat := [4, 5, 22, 23]
def rf_f_68_Z : List Nat := []
def rf_f_68_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_68 : LowU true 15728880 tabT 3 :=
  prove_lowU true false 15728880 tabT 3145920 rf_f_68_pts rf_f_68_Z rf_f_68_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_69_pts : List Nat := [6, 7, 20, 21, 36, 52]
def rf_f_69_Z : List Nat := [45036683478958240, 22518341739479120, 1030792151280, 13511005043687472, 15728880]
def rf_f_69_L : List Nat := [4, 4, 4, 3, 3]
def rf_f_69_mpts : List Nat := [64, 128, 1048576, 2097152, 68719476736, 4503599627370496]
def rf_f_69_tr : List Nat := [576603860614514880, 585608693920825632, 54888002710937729, 36596215919694020, 36596493004046657, 857828466630721, 72200839787983200, 36596525124302848, 576465289954476289, 36596215919685891, 82340231144407041, 18586219182424068, 73051555829397504, 18586214383227075]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_69 : LowU true 67555025218437360 tabT 6 :=
  prove_lowU_T true true 67555025218437360 tabT 63051356868444208 rf_f_69_pts rf_f_69_mpts rf_f_69_Z rf_f_69_L 5 rf_f_69_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_45⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_68⟩, trivial⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_70_pts : List Nat := [4, 5, 37, 38, 39]
def rf_f_70_Z : List Nat := [88304527626320, 1030792151280]
def rf_f_70_L : List Nat := [4, 4]
def rf_f_70_mpts : List Nat := [16, 32, 137438953472, 274877906944, 549755813888]
def rf_f_70_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_70 : LowU true 264913582878960 tabT 5 :=
  prove_lowU_T true false 264913582878960 tabT 263951510204608 rf_f_70_pts rf_f_70_mpts rf_f_70_Z rf_f_70_L 4 rf_f_70_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_71_pts : List Nat := [36, 44, 45, 46, 47, 52]
def rf_f_71_Z : List Nat := [5787213825698693120, 3472328295419215872]
def rf_f_71_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_71 : LowU true 17361641477096079360 tabT 4 :=
  prove_lowU true true 17361641477096079360 tabT 17356873925958565888 rf_f_71_pts rf_f_71_Z rf_f_71_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_72_pts : List Nat := [4, 5, 22, 23, 28, 29, 30, 31]
def rf_f_72_Z : List Nat := [2694881440, 1347440720, 808464432, 15728880]
def rf_f_72_L : List Nat := [4, 4, 3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_72 : LowU true 4042322160 tabT 4 :=
  prove_lowU true false 4042322160 tabT 3207360 rf_f_72_pts rf_f_72_Z rf_f_72_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_68⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_73_pts : List Nat := [6, 7, 12, 13, 14, 15, 20, 21, 36, 44, 45, 46, 47, 52]
def rf_f_73_Z : List Nat := [11574427654092267680, 5787213827046133840, 3472328296227680304, 67555025218437360, 264913582878960, 17361641477096079360, 4042322160, 1347440720, 2314885530818453536, 1157442765409226768]
def rf_f_73_L : List Nat := [6, 6, 6, 6, 5, 4, 4, 4, 4, 4]
def rf_f_73_mpts : List Nat := [64, 128, 4096, 8192, 16384, 32768, 1048576, 2097152, 68719476736, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 4503599627370496]
def rf_f_73_tr : List Nat := [73210368639277504, 117093799793027200, 73781977253683267, 18586221916480004, 100768389622946176, 738594876539809987, 18304808159817924, 576483095260172418, 630541821390377321, 73221014847242538, 153122596761536512, 82903177842135235, 576478625272971524, 54911809765519590, 54901133499703425, 18586214383227139]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_73 : LowU true 17361641481138401520 tabT 8 :=
  prove_lowU_T true true 17361641481138401520 tabT 17356873929997680688 rf_f_73_pts rf_f_73_mpts rf_f_73_Z rf_f_73_L 7 rf_f_73_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_69⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_70⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_74_pts : List Nat := [2, 3, 6, 7, 32, 36]
def rf_f_74_Z : List Nat := [1030792151280, 64424509455, 365072220245]
def rf_f_74_L : List Nat := [4, 4, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_74 : LowU true 1095216660735 tabT 4 :=
  prove_lowU true true 1095216660735 tabT 1022202216499 rf_f_74_pts rf_f_74_Z rf_f_74_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_75_pts : List Nat := [0, 1, 4, 5, 8, 9, 33, 34, 35, 37, 38, 39]
def rf_f_75_Z : List Nat := [93823560602965, 264913582878960, 16557098929935, 187647121205930, 56294136361779, 1095216660735, 1030792151280, 64424509455, 88304527626320, 5519032976645]
def rf_f_75_L : List Nat := [6, 5, 5, 4, 4, 4, 4, 4, 4, 4]
def rf_f_75_mpts : List Nat := [1, 2, 16, 32, 256, 512, 8589934592, 17179869184, 34359738368, 137438953472, 274877906944, 549755813888]
def rf_f_75_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_75 : LowU true 281470681808895 tabT 7 :=
  prove_lowU_T true false 281470681808895 tabT 280448479591628 rf_f_75_pts rf_f_75_mpts rf_f_75_Z rf_f_75_L 6 rf_f_75_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_70⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_74⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_76_pts : List Nat := [2, 3, 6, 7, 16, 17, 20, 21, 32, 36, 48, 52]
def rf_f_76_Z : List Nat := [67555025218437360, 4222189076152335, 47851476196393130, 23925738098196565, 1095216660735, 64424509455, 45036683478958240, 22518341739479120, 2814792717434890, 1407396358717445]
def rf_f_76_L : List Nat := [6, 6, 4, 4, 4, 4, 4, 4, 4, 4]
def rf_f_76_mpts : List Nat := [4, 8, 64, 128, 65536, 131072, 1048576, 2097152, 4294967296, 68719476736, 281474976710656, 4503599627370496]
def rf_f_76_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_76 : LowU true 71777214294589695 tabT 6 :=
  prove_lowU_T true true 71777214294589695 tabT 66992066672721971 rf_f_76_pts rf_f_76_mpts rf_f_76_Z rf_f_76_L 5 rf_f_76_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_69⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_43⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_74⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_77_pts : List Nat := [48, 52, 56, 57]
def rf_f_77_Z : List Nat := [3689292519746568192]
def rf_f_77_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_77 : LowU true 18446462598732840960 tabT 4 :=
  prove_lowU true true 18446462598732840960 tabT 18225504742014976000 rf_f_77_pts rf_f_77_Z rf_f_77_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, trivial⟩
    (by decide +kernel)
def rf_f_78_pts : List Nat := [32, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 56, 57]
def rf_f_78_Z : List Nat := [6148914689804861440, 3689348813882916864, 17361641477096079360, 1085102592318504960, 18446462598732840960, 3689292519746568192, 5787213825698693120, 3472328295419215872]
def rf_f_78_L : List Nat := [4, 4, 4, 4, 4, 3, 3, 3]
def rf_f_78_mpts : List Nat := [4294967296, 68719476736, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 4503599627370496, 72057594037927936, 144115188075855872]
def rf_f_78_tr : List Nat := [55186899149926405, 18445441427843200, 36750079936182272, 37013960537671680, 18493789891211522, 55186932527006018, 18318007063289989, 612503022685411328, 612500578798936236, 72908616130101568, 37013961630023876, 54467607033811202, 48695446940172418, 528449]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_78 : LowU true 18446744069414584320 tabT 6 :=
  prove_lowU_T true true 18446744069414584320 tabT 18225505764217192448 rf_f_78_pts rf_f_78_mpts rf_f_78_Z rf_f_78_L 5 rf_f_78_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_56⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_65⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_77⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def root_f_pts : List Nat := [2, 3, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 24, 25, 32, 36, 40, 41, 42, 43, 44, 45, 46, 47, 48, 52, 56, 57]
def root_f_Z : List Nat := [6148914691236517205, 12297829382473034410, 3689348814741910323, 1085102592571150095, 17361641481138401520, 281470681808895, 71777214294589695, 18446744069414584320]
def root_f_L : List Nat := [8, 8, 8, 8, 8, 7, 6, 6]
def root_f_mpts : List Nat := [4, 8, 64, 128, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 1048576, 2097152, 16777216, 33554432, 4294967296, 68719476736, 1099511627776, 2199023255552, 4398046511104, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 281474976710656, 4503599627370496, 72057594037927936, 144115188075855872]
def root_f_tr : List Nat := [110478934812871360, 1715788039324166, 128519722766459424, 73205974642483590, 18591126718788101, 1720056128995457, 91215834799174068, 18305085168445440, 56154263290663426, 73205622707351747, 18608344220491781, 36314811827245185, 2418934305787970, 110083525683732872, 73491914616734214, 36910605395591492, 28869159559233, 73491776095936902, 576474156535644484, 91215830402212064, 18305153887926272, 36596215953764674, 110083522933825601, 64176642650825096, 73500291823697923, 18762069696315716, 55028363383820417, 37168102626300039, 648544873150423105, 73491845216233734, 37731050508517700, 576483021794844737, 18593473918415072, 64317037615272065, 36314810828193987, 18586214383759557, 54923152791470209, 108653809974937600, 154811793492062214, 153122396558098987, 109802178953740288, 576483021794337160, 109784106845339843, 55072343848931720, 91215830402213888, 36314841841678336, 18586214383759557, 792660411047501953, 756627006889312262, 92359115263205571, 45036206190252292, 73205905186365505, 18306868653760517, 859818177872194, 37168102626300064, 120189953585455169, 110365060297916852, 55072343848931718, 73206036097673216, 18307968165347333, 126960607744246082, 18595150113017922, 120471704513552513, 73205904122577332, 18603946173702149, 585468299518967937, 18304928082571459, 55048149241184578, 90639411466600451, 18304808109228227, 858174262366722, 792642400337801760, 1970784400076038, 91792118478561664, 56435736104161540, 73491776094605378, 576474156535644484, 91215830402212064, 18305153887926272, 36596215953764674, 936779998564458561, 127526036985119176, 36314810829242563, 54901334290481413, 37168102626300039, 91787369216745537, 54901027903656196, 1425247350034566, 63191135543900448, 37168102626300035, 585468090088169537, 585468371198280070, 153122396709085227, 918875068702949888, 576474186962452741, 648545222233952322, 576483021794443270, 1715376669352131, 55045955569865126, 91215830402213888, 36314841841678592, 18586214383759557, 1726233357877377, 127816515287253542, 63050742744162311, 1719774716035075, 73205904120480171, 36314813974839301, 859818177872200, 1425247350034608, 55459436333641952, 36314809645670659, 153122596845797637, 914155966189277315, 91794897205411008, 857860124725508, 118219628748487728, 73205904119431588, 18603946173661189, 64334629801316481, 36314810828193987, 18586214383759557, 1973321214230657, 127816515287253030, 63050742744162311, 1719774716035075, 73205904120480171, 36314813974839301, 859818177872200, 1425247350034608, 55459436333641952, 36314809645670659, 45036205788905733, 26910119698497, 936775598386737542, 63050742743982534, 73724455830167939, 18718089231204676, 55107528221020289, 37168102626300039, 138530005057, 109810912870268960, 859818177872198, 1425247350034592, 55459436333641952, 36314809645670659, 55028363383823552, 110083656093281280, 37731081538257157, 63050742743965761, 72915558869508547, 109784106837479490, 859818177872198, 110085578107916464, 109802117851013120, 576483021794341254, 73473834849665219, 18305153895498052, 36596215953764674, 91215834799153217, 144682607044212736, 38012556514967813, 70932042091864129, 72915558869508547, 774628001828048962, 109810466729003720, 73684872085922183, 18788457975382340, 118219948707836033, 55028363383820679, 73208714026553478, 18307968165347333, 126960607744246082, 18595150113017922, 695243675676188801, 1425247433859079, 144682607748067552, 120190261733752838, 37731081538257157, 73205903055659073, 18306868653719557, 859818177872194, 37168102626300080, 73685009777041473, 864704532519584068, 578290341816574192, 109802049031024646, 576483021794337160, 92332658289279171, 49539805817622788, 63050742743965761, 54909749221261315, 108653809957605508, 110085303306316032, 54901261276037381, 91215836861436038, 67765103915567104, 576483021793267778, 18591057999311076, 36314811827245185, 91215835754401858, 144682607479632072, 109810425391509894, 127816440024268806, 576483021794337160, 73473834849665219, 18305153895498052, 36596215953764674, 73491844815134785, 18305085176021316, 63050742744199170, 73205622707519491, 36314815048581125, 18586214383759557, 110083516499755137, 121879111593918856, 37731081538257157, 73205903055659073, 18306868653719557, 859818177872194, 37168102626300080, 73205622707331137, 18307968165347333, 127816440024268802, 73491776095674759, 18718089231204676, 55028363383820417, 72915558869510144, 1697715780587586, 1425247425266084, 92332658282475744, 49539805817622788, 63050742743965761, 54909749221261315, 90639411448123524, 54901030151803140, 144682606993999872, 156218646434310528, 100768598003286406, 18718089224933636, 110364999084966017, 576474214879740165, 91901586473226306, 18603946658517252, 55028363383820417, 72915558869510144, 144124053996179522, 576483021802179264, 774628001835909315, 73205905186386310, 18306868653826053, 73205930855645186, 36314813974839301, 576474186962452741, 18595150113017922, 109775243081687169, 91215834782400966, 63191135544059904, 576483021793267778, 18591057999311076, 36314811827245185, 110083522932772930, 55028363383823424, 109802181116570624, 576474186962452741, 576483021793267778, 55459436340183235, 36314809645670659, 92069193243111430, 49539805817622788, 73493556326572097, 18305085176021316, 859818177872194, 37168102626300064, 109775379447160897, 127947975662535047, 108946209234764102, 91215869040398402, 36314841841678592, 38012560809935109, 18304947729997889, 1425247350034562, 37087626767644704, 576489621530091585, 117093938272428486, 73473834842861763, 576474156434981188, 72915558869508295, 8865920323650, 109964363461996544, 1425247418999175, 144682607479632122, 73207958187542912, 18306868653719557, 73205930855645186, 36314813974839301, 576474186962452741, 18595150113017922, 108086874257760385, 109810844151083398, 859818177872198, 846676736421925024, 73491776563863942, 18305153895498052, 36596215953764674, 73208852069228609, 18307968165347333, 859818177872194, 37168102626300064, 104427354889658433, 49539805817622788, 109804859011637313, 118221689361035264, 55028363383820679, 1425247350034566, 90639411951186144, 18304808109228227, 91215834799292418, 90639411515766784, 18608344705028356, 36314811827245185, 109775281719873602, 73493556326592903, 18305085176021316, 859818177872194, 37168102626300064, 73205622707331137, 18307968165347333, 73205930855645186, 36314813974839301, 576474186962452741, 18595150113017922, 14579526348841089, 118219909080321152, 127820876725383559, 54916207845851462, 128238242335302019, 54901334290481413, 1425247350034567, 36314815048462820, 18586214383759557, 109812624312500353, 54923152791592967, 139330665392121856, 55028363383820679, 127947971265571840, 108946209234764102, 648540615831195714, 54909749221159107, 108653809957605508, 127816028561371526, 110085578176619014, 37731081538257157, 1425247953756225, 90639411951186148, 18608344772137220, 36314811827245185, 576483021793267778, 648527212273729731, 73491845283340742, 18305085176021316, 64176642650955778, 91215830402212291, 90639411532544256, 18304808109228227, 146088948896784386, 73491845895684486, 18306868653621572, 109802213313372674, 576474204142321925, 91792079705346114, 18603946658517252, 55028363383820417, 37168102626300039, 936779647348645953, 91215835884683655, 576474155822624967, 91792048676407328, 54903020600709380, 54909889948422210, 73482906869440963, 56022386285744194, 127820876724310082, 54916207845851462, 91215830402212227, 18305153887926272, 36596215953764674, 109802110232567873, 91787651712576192, 45036206458687748, 104146230038241345, 49539805817622788, 73491845283323969, 18305085176021316, 126960607744246082, 18595150113017922, 576460754467954817, 109802186570489856, 576474186962452741, 576483021793267778, 54909749221159107, 567418900713604, 859818177872243, 110085578107916464, 37731081538257157, 63050742743965761, 72915558869508547, 8865920323650, 109802048074834310, 55028363383820679, 110223843825821696, 55028363383823616, 91215830402214912, 90639411532544000, 18304808109228227, 54918754745135106, 684584526806790144, 576483021805846727, 118219628748484803, 55028363383820679, 55468442878480515, 91220021216833731, 36596215919677572, 1720054945161281, 127948003462640064, 108946209234764102, 576483021793267778, 55459436340183235, 36314809645670659, 576483021794341256, 73205622707347651, 18306868653719557, 36596215953764674, 63050742743965761, 118219628748668931, 55028363383820679, 1425247350034566, 55459436333641952, 36314809645670659, 110365066729307328, 118248352507783168, 1425247418738688, 36314813974720928, 73499123105401216, 18788457975382340, 55028363383820417, 72915558869510144, 8865920323650, 109810912870268960, 859818177872198, 1425247350034592, 55459436333641952, 36314809645670659, 55028363383823552, 91215830402214912, 90639411532544000, 18304808109228227, 55048424119091522, 90639411473154051, 857864486801668, 54909749221143008, 567418900713604, 1425247435256198, 144682607748067552, 117094041284902918, 37731081538257157, 1425247953756225, 90639411951186148, 45036206257361156, 18304947729997889, 1425247350034562, 67765103915448352, 118248352432525443, 73205903475212294, 37731050450452485, 657525893556871233, 36888649472422083, 18304947729997889, 14300523142582402, 576496355577430535, 1715794439860232, 2283174551380512, 54923152791642668, 2260665734301696, 109801629733096230, 1425247418475015, 90639411951186144, 18608344705028356, 36314811827245185, 91215882999042114, 36314859021547520, 576483021794341256, 73205622707347651, 36314815048581125, 18586214383759557, 1425247418474625, 37034025575790624, 576487147763146817, 73205903038902728, 18306868653719557, 126960882622153026, 18595150113017922, 117094004793024641, 55872788313952647, 73205622707347651, 135108198260686853, 37168102626300035, 684582466262409281, 576496358119211016, 128097922617737224, 55028363383823488, 774646007387663360, 91215834799292422, 144682607044212736, 864704563114164485, 576483021793267778, 54909749221159107, 126668208467087492, 54923152791466440, 576469618224039936, 146112319951339520, 63050742743982470, 73205622707453955, 36314815048581125, 18586214383759557, 576483021806108801, 110347056802955459, 55028363383820679, 1425247350034566, 55459436333641952, 36314809645670659, 109810912870793248, 54920605892362567, 91215830402212291, 18305085168445440, 36596215953764674, 146112322100273217, 109802186570489856, 576474186962452741, 576483021793267778, 54909749221159107, 90639411448123524, 49539805817622788, 73205971758882881, 36314815048581125, 37731081538257157, 18304947729997889, 110087502253265026, 1425247452291591, 37016158511839904, 135108336781893697, 55459436333641923, 36314809645670659, 109812624431538560, 860505372639558, 110086127863730336, 37731092275675397, 63050742743965761, 72915558869508547, 126109655486697538, 73500640908177799, 18718089231204676, 63050742743990401, 73205622707519491, 36314815048581125, 18586214383759557, 138644052684832897, 91215835862925767, 55872786149582848, 1425247450959938, 37087626767644704, 135108336781893697, 55459436333641923, 36314809645670659, 576474161276272968, 154248425767448776, 73503598696235463, 54925003905073476, 108248813835653186, 127816611821257094, 56317264833049032, 108086529587019779, 73205903039426950, 18306868653719557, 126960607744246082, 18595150113017922, 73689271458078849, 18788457975382340, 91215834799177857, 90639411515766784, 18608344705028356, 36314811827245185, 138204213666123842, 73205904112644486, 18306868653826053, 1425247418737154, 73473834842861792, 18305153896546628, 36596215953764674, 73491891926081601, 18718089232253252, 1425247418736769, 73473834842861796, 18305153896546628, 36596215953764674, 576487628598157377, 73493838148170235, 857829162352964, 73473834842075552, 857829062738244, 55459436332593632, 36314809645670659, 136963971973539840, 145540435509714951, 36314810844971203, 109801629733095424, 1425247418475015, 90639411951186144, 18608344705028356, 36314811827245185, 91215882999042114, 36314859021547520, 576483021794341256, 73205622707347651, 36314815048581125, 18586214383759557, 146112322098823297, 135108336781914502, 73473834843123907, 37731050507469124, 18304947729997889, 109810431765516418, 110369396056130055, 55028363383820678, 91215830402213888, 90639411532544000, 18304808109228227, 859818177872194, 92069126604066992, 18608344705028356, 55028363383820417, 37168102626300038, 126100928096378945, 73206041552122247, 585468160999292933, 1425247350034563, 36314815048462816, 18586214383759557, 153122874911621249, 65865492511089030, 120471428562288643, 55072343848931719, 1425247350034566, 55459436333641952, 36314809645670659, 146112457509204416, 576474186962452741, 1425247450959938, 90639412219621600, 18608344705028356, 36314811827245185, 648659530506833986, 73496201925521900, 576474156535644484, 73206036097671366, 878202136775753733, 1425247350034563, 36314815048462816, 18586214383759557, 576483021794603137, 55030557021319368, 128104963041136706, 108315096037064711, 109812624323772806, 145540435494597127, 8865928184003, 73491776095936902, 18718089231204676, 55028363383820417, 37168102626300039, 104427354889658433, 49539805817622788, 73205904113147969, 36314813974839301, 38012556514967813, 18304947729997889, 127816554946760834, 55075224715018566, 90639411473154051, 108944223432102148, 576483021793267778, 90639411532542151, 18304808109228227, 110086677705028034, 54903735177199877, 36314810754400259, 54920605892362568, 73205622707351747, 38012525427539973, 18304947729997889, 9233698683883650, 110215053204028544, 109802179078914502, 110092321776755080, 56317264833317632, 126668208485826563, 648540615832269190, 18592775986229476, 91792048676405377, 108944223331438852, 648540615831195714, 90639411532542151, 18304808109228227, 73205972857258434, 36886935780471237, 73496245611536449, 54925003905073476, 128105993833287746, 91215834799292423, 117093799742580736, 91215830402212035, 18608344219285760, 36314811827245185, 126323344034762818, 54901415894860037, 36314810761216003, 110527307407427584, 73632103381729286, 18306868653621572, 91796445658112514, 45036206626459908, 73493556326572097, 18305085176021316, 859818177872194, 37168102626300064, 2251938343690305, 63050742744105003, 120189953585577987, 91215834815947206, 36314841841680000, 91215835217029376, 90639411515766784, 45036206190252292, 18304947729997889, 109801629230043266, 1425247418475015, 37016158511839904, 657525893556871233, 18304883790721219, 36596215953764674, 1720055045824577, 859818177872241, 91787651627356336, 45036206190252292, 63050742743965761, 54909749221261315, 108653809957605508, 73496175182351552, 18788457975382340, 73205930855530625, 36314813974839301, 576474186962452741, 18595150113017922, 127816029870235777, 110085578176619014, 37731081538257157, 1425247953756225, 90639411951186148, 18608344772137220, 36314811827245185, 576483021793267778, 18593892677726432, 117094041393299585, 55872788313952647, 73205622707347651, 135108198260670469, 37168102626300035, 140876018360385, 110364999085146112, 1044857383040876934, 576469618231607491, 117094041284947974, 37731081538257157, 576483021794844737, 73473834849665219, 18718089231204676, 36314811827245185, 127816440023093314, 1425247418475014, 144682607479632096, 864704563114164485, 576483021793267778, 55459436340183235, 36314809645670659, 1724454167642118, 73494724563960224, 18305085176021316, 1425247418478978, 90639411951186144, 49539805817622788, 18304947729997889, 1425247350034562, 108653810729103584, 109810845224558592, 859818177872198, 1425247350034592, 90639411951186144, 18304808109228227, 73493556333904258, 18305085176021316, 55028363383820802, 91215830402214912, 36314841841678336, 18586214383759557, 109802225122934913, 118377826444509190, 73491777570496902, 857829061689668, 73473834842075616, 108944219615265092, 18595150113017922, 936749136974454913, 2280421477343624, 91787651712573824, 857870862143748, 73205622707337248, 135108198260670469, 37168102626300035, 109775379447160897, 73205903039422918, 18306868653719557, 859818177872194, 1425247350034608, 90639411951186144, 18304808109228227, 63191137708429698, 36314811520254147, 110197459927058688, 54903322860339461, 73473834842093568, 37731050507469124, 18304947729997889, 774619142383997058, 127793110297119432, 145540435494597127, 145812903864303811, 63050742743982470, 109810563819372547, 860917689499974, 1425247350034592, 55459436333641952, 36314809645670659, 2004169180873158, 91787650620606880, 45036206257361156, 576483021794844737, 73473834852286659, 18305153895498052, 36596215953764674, 765612284613763137, 36888649472422083, 657525893556871233, 36886931485503683, 18304947729997889, 127816440056385666, 73680480364398592, 18788457975382340, 91215834782400641, 36314841841678336, 576474186962452741, 18595150113017922, 109810839770636417, 55075224715018566, 567418925744131, 109775287089889708, 91215834782654918, 144682607546740936, 63050742743982470, 73205622707453955, 36314815048597509, 18586214383759557, 73491776062382209, 18718089232253252, 55045955569864833, 37168102626300039, 792660061226278977, 119908688039535046, 73473834842861763, 576474156434981188, 72915558869508295, 8865920323650, 109802110234395188, 576483021794337160, 109784106845339843, 55072343848931719, 91215830402213888, 90639411532544000, 18304808109228227, 145540435494597122, 145812903864303811, 65865492511089030, 73500291823697923, 18788457975382340, 55028363383820417, 37168102626300039, 585468090088169537, 138626432608268722, 576483021802334208, 18592775986229482, 585468299518967937, 18304928082571459, 55048149241184578, 90639411466600451, 18304808109228227, 145944783042928642, 65865492511089030, 792660061226401795, 756627006889312262, 73500291823591619, 18788457975382340, 55028363383820417, 72915558869510144, 576469618223747138, 900722447223908358, 110083524108251136, 1044857383040872838, 576469618231607491, 91792079706566662, 18603946658517252, 63050742743990401, 73205622707453955, 36314815048581125, 18586214383759557, 774650341110055041, 56317264833044934, 117093728841777155, 109802186570489856, 576474186962452741, 648540615831195714, 54909749221159107, 108653809957605508, 1425247418738944, 92332658282475748, 45036206190252292, 64176642650808385, 72915558869508547, 127798505346961474, 1425247418483078, 108653810460668132, 55045955569865095, 91215836861436038, 36314859021547520, 38012560809935109, 18304947729997889, 110085303230009474, 118248077640255488, 54903735177199877, 36314810754400259, 55030557055140168, 18304879776760003, 55048149241184578, 18304879084699843, 36596215953764674, 873698675670655041, 36888649472422083, 774621657657516097, 1726233392054272, 127947975645987366, 91215834799440262, 567419403776200, 91792079706419616, 18603946725626116, 63050742743990401, 73205622707494915, 36314815048581125, 18586214383759557, 858174262366337, 109810563819254304, 146123171288353024, 56317264844589824, 567418919452675, 91792088296472996, 108944223331438852, 648540615831195714, 18591057999311076, 36314811827245185, 140738210304066, 684584526857930752, 858174262366600, 109801629230043296, 1425247418475015, 90639411951186144, 45036206190252292, 18304947729997889, 73208988904460418, 18307968165347333, 91215835217027586, 90639411515766784, 45036206190252292, 18304947729997889, 576487140616310914, 774645943048732680, 54923152791617544, 109802181116569600, 859818177872198, 91787651627356320, 46162106097094916, 64176642650808385, 54909749221261315, 567418900713604, 1715794481775104, 145540435494334884, 110065581822050499, 63050742743982598, 1724172762480643, 55045955569865132, 1425247350034566, 90639412118958304, 18304808109228227, 576474161276272962, 110338190871105602, 73623307322277894, 18718089231204676, 73205930855530625, 36314813974839301, 576474191257420037, 18595150113017922, 127816579626049665, 1044857383040876934, 110347056798761155, 64176642650827456, 91215830402212227, 36314841841678592, 18586214383759557, 648545156248666241, 91215875484594182, 126668208970150088, 860093055779142, 91954362930434208, 18603946725626116, 55045955569864833, 72915558869510144, 576469618223747138, 1715822255058944, 91215834824311328, 567419403776200, 91787651712573824, 45036206190252292, 63050742743965761, 54909749221261315, 567418900713604, 859818177872243, 117094011252248752, 37731081538257157, 63050742743965761, 54909749221261315, 567418900713604, 1425247920369672, 567419403776224, 73491913501335979, 18718089238020420, 73493556333904001, 18305085176021316, 859818177872194, 37168102626300064, 156218750604419137, 154248734450934150, 684687887394058240, 45036205788905733, 127816515286999105, 861604884267334, 91792049673867424, 18603946658517252, 55045955569864833, 37168102626300039, 576487279112495169, 127816509389537736, 73491844781601158, 18718089238020420, 648547689666969729, 63050742743982534, 73206036097671555, 18306868653719557, 126960607744246082, 18595150113017922, 91215830402211969, 63191135543920640, 109805258444116034, 1425247418999175, 37016158511840954, 576489621530091585, 117093938272428486, 73473834842861763, 576474156434981188, 72915558869508295, 9016065175064642, 100208046780712960, 45036206190252292, 109806446723473473, 55142712593109384, 1847181699196928, 55028363383820704, 1425247350034566, 90639411951186144, 18304808109228227, 10133518793486338, 91215875490709947, 36314841841678336, 64176642650825160, 122723228375973891, 91215834815947206, 36314841841680000, 648540615832420358, 73205622707347651, 18306868653735941, 36596215953764674, 146556104426397761, 684573953150181767, 56317264833044936, 144682606995324931, 153122943671468422, 576649868449153415, 109810912870268934, 859818177872198, 1425247350034592, 55459436333641956, 36314809645670659, 91215834799292422, 144682607044212992, 576474186962452741, 648540615831195714, 54909749221159107, 90639411448123524, 56435736104161540, 1847630506758210, 648540615832269228, 90639411515764934, 857864486801668, 54909749221143008, 577028171204137092, 109813380226920448, 73208095653267456, 36314841841676805, 73491913501335944, 18718089238020420, 73205930855530625, 36314813974839301, 576474186962452741, 18595150113017922, 1715721340199041, 91215834792329636, 567419470885064, 146525324109152256, 63050742744104968, 1724172762480643, 55028363383820704, 1425247350034566, 90639411951186148, 18304808109228227, 110496527089664002, 55028363383820678, 91215830402213888, 36314841841678592, 18586214383759557, 576483021806108801, 110347056798761155, 63050742743984128, 91215830402212227, 36314841841678592, 18586214383759557, 576498410678943873, 54923152791617542, 73491840401418240, 18718089232253252, 91215835418353793, 90639411515767040, 45036206257361156, 18304947729997889, 576463707274743938, 110478934904320000, 54923152791592968, 127816579626051584, 1044857383040876934, 110347056798761155, 63050742743984128, 91215830402212227, 36314841841678336, 18586214383759557, 73623344768876673, 18718089231204676, 145830913805910145, 861604884267334, 576489614517473440, 108946209234764102, 576483021793267778, 55459436340183235, 36314809645670659, 117234334344710848, 774652574388751296, 157626334918762952, 18304910634266819, 109810912870268930, 55074537520251206, 90639411473154051, 857864419692804, 54909749221143008, 567418900713604, 73208851534209414, 18307968165347333, 1425247418475010, 90639411951186144, 45036206190252292, 18304947729997889, 108310697905229954, 576483021794599366, 110347056802955459, 63050742743984128, 91215830402212227, 36314841841678336, 18586214383759557, 127825243734016129, 91215834799292422, 567418968356864, 860093055779174, 1425247350034592, 55459436333641956, 36314809645670659, 54903047982432517, 648527212262132736, 73491845216233734, 37731050507469124, 657525893556871233, 18304883790721219, 36596215953764674, 120192014089986113, 120192770781626374, 576474204142321925, 109801629330968642, 91215834782392839, 36314841841678592, 648540615832265096, 73473834849665219, 18718089232253252, 36314811827245185, 110083516490321986, 91215835317690759, 36314841841678592, 1425247428411784, 73473834842861796, 18718089232253252, 36314811827245185, 576483021793267778, 110065581826244803, 576474191257420037, 73494380958715970, 18305085177069892, 860093055779138, 37168102626300064, 91791767263256641, 54901060015247620, 108653809975035904, 91215834782657280, 18603946172770560, 64334629801316481, 18590756813942979, 36314811827245185, 1830034025746498, 1973760928385824, 1831786474136116, 91215834799436338, 63191135543921664, 127816440023093314, 576483021794337160, 18592775986229482, 56154263290663041, 54909749221159107, 567418900713604, 73491776095678854, 18718089231204676, 91215834782400641, 36314841841679360, 38012556514967813, 18304947729997889, 576487559375622274, 91215834782400928, 63191135544085504, 127820876724310082, 54916207845851462, 91215830402212227, 18305153887926272, 36596215953764674, 146088949005951041, 1715657041248646, 54923152791466534, 110347056791193600, 792664808324464646, 858174262366664, 120471428562170400, 576483021794341255, 90639411515764934, 126958622914662660, 18595150113017922, 2001594363420801, 127526036984848868, 18304879085748419, 55872788313952642, 73473834842861763, 126958618142572868, 18595150113017922, 650347935854502017, 55074537520251206, 18304879067922627, 55048149241184578, 18304879504130243, 36596215953764674, 8257]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem root_f : LowU true 18446744073709551615 tabT 10 :=
  prove_lowU_T true true 18446744073709551615 tabT 18225505768458421043 root_f_pts root_f_mpts root_f_Z root_f_L 9 root_f_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_44⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_58⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_66⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_76⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_78⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 0 in
theorem main_thm : HasCircuitSize 6 (fOf tabT) 12 ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → 12 ≤ t :=
  thm_nm2 (p0 := 0) (p1 := 2) (p2 := 34) (p3 := 42) witG 17 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f

end PEqualNP.Outside.V_meta_128446__k12

theorem PEqualNP.Outside.V_meta_128446__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225505768458421043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧ ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225505768458421043 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  PEqualNP.Outside.V_meta_128446__k12.main_thm
