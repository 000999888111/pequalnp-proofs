import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129375__k11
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

def tabT : Nat := 18082226243633180791
def witG : List (Nat × Nat × Nat) := [(1, 2, 3), (0, 0, 1), (0, 6, 5), (1, 4, 7), (0, 9, 0), (2, 9, 0), (1, 11, 8), (2, 3, 0), (1, 10, 2), (1, 13, 14), (0, 15, 12)]
def rf_f_0_pts : List Nat := [1, 33, 43]
def rf_f_0_Z : List Nat := []
def rf_f_0_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_0 : LowU true 11038065953290 tabT 4 :=
  prove_lowU true false 11038065953290 tabT 2233382996488 rf_f_0_pts rf_f_0_Z rf_f_0_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_1_pts : List Nat := [35, 41]
def rf_f_1_Z : List Nat := []
def rf_f_1_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_1 : LowU true 187647121162240 tabT 4 :=
  prove_lowU true true 187647121162240 tabT 185413738168320 rf_f_1_pts rf_f_1_Z rf_f_1_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_2_pts : List Nat := [13, 43, 45, 47]
def rf_f_2_Z : List Nat := []
def rf_f_2_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_2 : LowU true 186916976765440 tabT 3 :=
  prove_lowU true false 186916976765440 tabT 2199023290880 rf_f_2_pts rf_f_2_Z rf_f_2_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_3_pts : List Nat := [3, 7, 9, 11, 15, 35, 41]
def rf_f_3_Z : List Nat := [11038065953290, 187647121162240, 186916976765440]
def rf_f_3_L : List Nat := [4, 4, 3]
def rf_f_3_mpts : List Nat := [8, 128, 512, 2048, 32768, 34359738368, 2199023255552]
def rf_f_3_tr : List Nat := [45036136414449666, 18306868619518083, 18311404088590338, 10430036047187969, 585470291812165664, 9717553107447845, 27024176355352800, 27303177993060453, 36600648317272165, 18311404130150400, 63331940183572545, 594483983958409445, 576623514385002498, 45599083666477057, 54331611189352448, 613483511080812609, 54043333596676099, 54617209360875585, 27021701917718528, 54615080641239040, 612496490560098306, 576474050596306945, 18445511220795713]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_3 : LowU true 187647121205930 tabT 6 :=
  prove_lowU_T true true 187647121205930 tabT 185413738176546 rf_f_3_pts rf_f_3_mpts rf_f_3_Z rf_f_3_L 5 rf_f_3_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_4_pts : List Nat := [3, 7, 9, 11, 15, 17, 35, 41]
def rf_f_4_Z : List Nat := [187647121205930]
def rf_f_4_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_4 : LowU true 187647121337002 tabT 7 :=
  prove_lowU true true 187647121337002 tabT 185413738176546 rf_f_4_pts rf_f_4_Z rf_f_4_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_5_pts : List Nat := [3, 7, 9, 11, 15, 21, 35, 41]
def rf_f_5_Z : List Nat := [187647121205930]
def rf_f_5_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_5 : LowU true 187647123303082 tabT 7 :=
  prove_lowU true true 187647123303082 tabT 185413738176546 rf_f_5_pts rf_f_5_Z rf_f_5_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_6_pts : List Nat := [3, 7, 9, 11, 15, 29, 35, 41]
def rf_f_6_Z : List Nat := [187647121205930]
def rf_f_6_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_6 : LowU true 187647658076842 tabT 7 :=
  prove_lowU true true 187647658076842 tabT 185413738176546 rf_f_6_pts rf_f_6_Z rf_f_6_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_7_pts : List Nat := [1, 33, 57]
def rf_f_7_Z : List Nat := []
def rf_f_7_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_7 : LowU true 144680345676153346 tabT 4 :=
  prove_lowU true false 144680345676153346 tabT 565149010362880 rf_f_7_pts rf_f_7_Z rf_f_7_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_8_pts : List Nat := [41, 49]
def rf_f_8_Z : List Nat := []
def rf_f_8_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_8 : LowU true 2459565875921944576 tabT 4 :=
  prove_lowU true true 2459565875921944576 tabT 2459000726945267712 rf_f_8_pts rf_f_8_Z rf_f_8_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_9_pts : List Nat := [13, 45, 57, 61]
def rf_f_9_Z : List Nat := []
def rf_f_9_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_9 : LowU true 2449995581255328256 tabT 3 :=
  prove_lowU true false 2449995581255328256 tabT 2199593681408 rf_f_9_pts rf_f_9_Z rf_f_9_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_10_pts : List Nat := [9, 17, 21, 25, 29, 41, 49]
def rf_f_10_Z : List Nat := [144680345676153346, 2459565875921944576, 2449995581255328256]
def rf_f_10_L : List Nat := [4, 4, 3]
def rf_f_10_mpts : List Nat := [512, 131072, 2097152, 33554432, 536870912, 2199023255552, 562949953421312]
def rf_f_10_tr : List Nat := [64888780372971522, 576608534620669952, 576465220789338336, 621637489933418592, 612504976853985344, 576467383733194854, 36598797161467971, 613193238954125312, 18304810281336962, 55057082705258496, 712485691066368, 288140817207331, 167126858883104, 54329171631538178, 9007269074698305, 36600543099099553, 18445409256996995, 27303281583732736, 730076812279809, 576465259879989474, 18311266666156035, 693836027516684672, 288106406481985, 28877574482694368, 1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_10 : LowU true 2459565876494606882 tabT 6 :=
  prove_lowU_T true true 2459565876494606882 tabT 2459000726945275938 rf_f_10_pts rf_f_10_mpts rf_f_10_Z rf_f_10_L 5 rf_f_10_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_11_pts : List Nat := [3, 9, 17, 21, 25, 29, 41, 49]
def rf_f_11_Z : List Nat := [2459565876494606882]
def rf_f_11_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_11 : LowU true 2459565876494606890 tabT 7 :=
  prove_lowU true true 2459565876494606890 tabT 2459000726945275938 rf_f_11_pts rf_f_11_Z rf_f_11_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, trivial⟩
    (by decide +kernel)
def rf_f_12_pts : List Nat := [7, 9, 17, 21, 25, 29, 41, 49]
def rf_f_12_Z : List Nat := [2459565876494606882]
def rf_f_12_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_12 : LowU true 2459565876494607010 tabT 7 :=
  prove_lowU true true 2459565876494607010 tabT 2459000726945275938 rf_f_12_pts rf_f_12_Z rf_f_12_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, trivial⟩
    (by decide +kernel)
def rf_f_13_pts : List Nat := [9, 15, 17, 21, 25, 29, 41, 49]
def rf_f_13_Z : List Nat := [2459565876494606882]
def rf_f_13_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_13 : LowU true 2459565876494639650 tabT 7 :=
  prove_lowU true true 2459565876494639650 tabT 2459000726945275938 rf_f_13_pts rf_f_13_Z rf_f_13_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, trivial⟩
    (by decide +kernel)
def rf_f_14_pts : List Nat := [1, 33, 43, 53, 55, 61, 63]
def rf_f_14_Z : List Nat := [11038065953290]
def rf_f_14_L : List Nat := [4]
def rf_f_14_mpts : List Nat := [2, 8589934592, 8796093022208, 9007199254740992, 36028797018963968, 2305843009213693952, 9223372036854775808]
def rf_f_14_tr : List Nat := [585468021368571968, 9851661254393921, 9290873791582308, 9290942511190048, 9009467534479394, 576467555556786275, 9009467534483457, 612630324391852064, 666673516707317824, 27021706212540417, 612634686467872960, 576610320252930048, 156233738750080, 27303072758104098, 9007305563832385, 288072583479329, 576601524160692320, 576601525233649792, 576465254502893568, 594615922669389888, 435440972728320, 612496146418106464, 140771856484352, 630649117726742592, 576601525233649664, 630510544927590400, 576601526299394049, 576601525233649664, 630510544927590400, 594615924808876033, 9851661237356544, 27023797341257761, 422214159571200, 9009467022639203, 9009536270729249, 630506320281337888, 576605922198296832, 594620320715900992, 630510544927590528, 576601526299394049, 9851662311098432, 422214126149664, 576467624276263012, 9009398815006721, 9291011230662690, 18436647481915488, 9288744050098176, 27868290974089248, 576601524160694272, 9009535742115905, 27303073277939744, 9009398831775745, 9009398815002656, 576467555556786275, 9009398815006721, 9007269601607712, 9290873791709217, 576467556068622371, 9570252287782913, 9009398814998560, 576467555556786275, 9290873791717377, 435444185704480, 648525287033667680, 594620320707903489, 576601524160432128, 576465258823813184, 18454309461301249, 622209233210841088, 9572554977189888, 9009398303162468, 9572486257713152, 9572348256583744, 630653481958637602, 576605887847205056, 18436612073457920, 9007267974610945, 9009398303162464, 612491785389875234, 422248981727488, 576601524160430180, 10417117329361056, 9007307703058466, 34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_14 : LowU true 11574262083102968330 tabT 6 :=
  prove_lowU_T true false 11574262083102968330 tabT 2236077836808 rf_f_14_pts rf_f_14_mpts rf_f_14_Z rf_f_14_L 5 rf_f_14_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_15_pts : List Nat := [1, 33, 39, 47, 55, 57, 63]
def rf_f_15_Z : List Nat := [144680345676153346]
def rf_f_15_L : List Nat := [4]
def rf_f_15_mpts : List Nat := [2, 8589934592, 549755813888, 140737488355328, 36028797018963968, 144115188075855872, 9223372036854775808]
def rf_f_15_tr : List Nat := [9009535726524480, 27868222271389729, 10135367458095105, 27868222271389729, 9290873875595265, 27586746758078496, 612491920681336833, 576601525234698240, 594615889400432640, 648659118197836096, 666673522076024897, 612630287910701056, 151835692236865, 9288674768453668, 9009467534475296, 9007269601738784, 27586747277901861, 9007269618515969, 9009536270598176, 9009398815002656, 9009742412255329, 9007269618516000, 288072583352418, 594615889945563136, 18441043389188096, 27023866043977729, 576601526307389505, 576601525233649664, 666673483438360576, 18445441435961344, 576601490891212800, 9009467567900960, 9007269635293217, 9290873808486433, 9009742462586976, 9007269652070432, 9999027999346786, 576605922206681216, 594615889400956928, 576465256659552320, 612634719225383232, 576465255585022017, 9009535725996032, 10416773178724387, 9009742412382240, 9007269618536480, 27868221734793249, 630506320264560641, 576601525225261056, 576601524160169984, 576623514384341056, 576465255585024000, 140771848362112, 594615922669389888, 18441043389188224, 576601524161218560, 18445441427576960, 4501134116864, 594615922669389888, 18302539812313216, 612634719225383232, 285976110827520, 9007269601738784, 27586815997378597, 9007269618515969, 18449841621448736, 576605923280160768, 612630321178872128, 18436646416416833, 594615889400957184, 18438810014847075, 9572554399701312, 27868222254624802, 9572554389979137, 285873560244258, 288347545292832, 585470150598602784, 666682314949132320, 18445446804408320, 576465255586334720, 576614718299701248, 27021668094316609, 143314477121601, 10416911187849250, 9009604453597216, 288278741782626, 648667880552005664, 18454237529245952, 648522847476779008, 28297065612449920, 612494050984988737, 18438810014847075]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_15 : LowU true 9404222468949967490 tabT 6 :=
  prove_lowU_T true false 9404222468949967490 tabT 565151166268032 rf_f_15_pts rf_f_15_mpts rf_f_15_Z rf_f_15_L 5 rf_f_15_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_16_pts : List Nat := [3, 7, 9, 11, 15, 49, 51]
def rf_f_16_Z : List Nat := []
def rf_f_16_L : List Nat := []
def rf_f_16_mpts : List Nat := [8, 128, 512, 2048, 32768, 562949953421312, 2251799813685248]
def rf_f_16_tr : List Nat := [9572416959961216, 9009536287375394, 9009398848569376, 9572348801974307, 9009673776799778, 9572348818751522, 9009535717089312, 9572486207373344, 9009536253952032, 9009742445944866, 9572348768436256, 10135298788970528, 10135436244697120, 9009605006991394, 9572692399357986, 9009673692921893, 621780423130873888, 594624720910155809, 576605922206419072, 612639122640603456, 612630322253924480, 576610321318283264, 612652313559435264, 612630322252613632, 612634719225380864, 576610322401724544, 149567949506624, 594615924816873536, 576601526307391488, 612489583690778624, 576610320253192192, 576601525233911808, 594615922669389824, 9570185270790144, 9572692399378466, 9009673692921888, 9290873791717409, 10416911137525792, 10135298788970530, 9009467534475296, 612647914430408864, 612630324400621696, 612652313560221696, 576605887846680896, 612639119419377792, 576610320253192512, 576601525233649664, 576610320253190144, 594637915049953408, 576601524160432128, 612639119419377728, 576610320253192512, 594615923743131648, 9572692399229029, 9009467568037925, 9291217456201761, 9009466997604385, 9009398848552993, 9290873791713313, 9009742445944832, 9572692399366144, 9290942595080225, 9572486207377440, 9009536253956133, 622061898107584545, 630649119882870818, 612639117272418304, 612630321170483328, 576610320244541568, 576623514394036608, 576601526307913728, 594637915049953408, 576601524160432128, 149570096990272, 666677916901312512, 612630323326879872, 594615922669651968, 576610320253192192, 576605922206419264, 576610320253190144, 576601526307391552, 140772930226176, 612630322252613760, 576605922206681088, 623044895317166080, 9570149778722816, 9572417487896609, 9572348785197088, 10416911171067936, 9009398848552998, 2336999215136, 9290873791713313, 9009467534475297, 9572486240927778, 9009467534479397, 9572348785197089, 9009467534479392, 2199593812003, 9009398848561152, 9572348785197089, 9572348785217570, 9009467534479392, 576605924345649312, 594615922669912064, 576601524160170176, 612639119420688512, 576623480033249408, 612639122641913984, 612630286819657856, 666695509087357056, 684687917364283520, 594637912903256064, 576623514392987648, 576610320253190144, 576601526307391552, 140771856746496, 594615924816873536, 576601524160432128, 594615922669389888, 576463088774285312, 666682318169573504, 594624720910420096, 576614719373182976, 666682314948347904, 9009398848557056, 9009398815002657, 10416911221399586, 9572486240935970, 621499262760538146, 10284969751871520, 675542180173060448, 151870606282784, 9290942511185953, 676105437216636962, 165270921027618, 9009398898892832, 147472550866976, 9572692399378466, 9009536337846309, 9291011230531617, 9009604990205984, 10416911171067936, 10416911171067937, 10698592306208806, 9713086340669474, 612639118345635968, 612630322253924480, 684696713458878464, 684687916290541568, 594475191624009856, 594620320715901056, 149567949506560, 666682314947821601, 612639119420688512, 594615922669652096, 612639117271894208, 9291010703362176, 9009398848552992, 9009467584811040, 9009398848557088, 622062241721753634, 576605923271901220, 666682314947823616, 612639119420688512, 9169963491788928, 594615888855042208, 612639117271891968, 612639122641127744, 666682314948348032, 576462951889375268, 666682318169573504, 612639119419902080, 9158932405946496, 666682314947821600, 612639119420688512, 9451438468499584, 9009398831646882, 9572692399366177, 9722019832012837, 9570149745035621, 9572486240948256, 2337015859362, 9290873791713314, 9009467534475298, 9572486240927778, 9009536253956133, 9572348785197088, 9009742429159424, 9009398814998561, 9572486207381536, 9009536270749730, 10416842418028576, 9009536287375394, 9009398848573472, 9572348801974307, 9009811215753250, 9572348768419874, 9009535717089312, 9572486207373344, 9009536253952032, 9009742445944866, 9572348768428064, 9572486207373344, 9572761169174562, 9572486308057122, 612639083465932837, 666682318169573504, 612630322253138240, 612652316780660736, 140772930226176, 612630321179134080, 612634719225382912, 676252463703261218, 666680251217500160, 9291011247443968, 9009467534475298, 576460752840433696, 576610321327196160, 576601530602358912, 576630181255448640, 693695117172934816, 612639118337382464, 666682314948347968, 621923396141189120, 149569014990848, 9288709674633280, 10416911154303013, 9572348785197089, 9572417504542754, 9009536253960225, 9009673692909568, 676105093636030497, 648663517319135266, 576601489801480320, 612630323326617728, 594615922670962688, 576610320253978624, 576605922206419072, 612630325473839360, 9290942544611490, 9009536270598178, 9290873808506912, 9009467534479392, 9290873808486437, 9009536253968421, 676949518566162465, 9721882376273920, 9572454011906402, 612630321180182592, 576601525233649664, 9288674239842432, 9291217389092898, 9009467534479392, 9572795445018657, 684687917364283456, 9710922138388480, 576605888475965472, 576601526307391808, 10843384319051840, 585470530166085664, 594624720910155814, 576619116346214528, 576605887846680704, 612630322252613760, 576605922206418944, 666673517772670976, 576610320253192192, 576601525233649664, 694825412425156608, 9291217472983040, 10416911221399586, 9854236129103904, 9713086357446690, 612643516392409280, 594615922670962688, 576610321318283264, 666682314948347904, 612630322252613632, 594615922661001344, 612639122641127552, 648659118198097920, 9291010702723200, 10698386214887457, 9854029903585314, 10838986264289314, 612634721373390912, 576623516540471616, 576619116346214400, 9572486224021921, 10698386147794977, 10698317394739234, 612639118337386528, 576610321318283328, 666682314948347904, 576601525233649728, 612639117272156160, 594624718762409984, 666673517781059584, 612630323326879872, 684687917364283456, 9288711300974656, 10698386131005475, 9290873892380710, 612489584756025376, 594624725205387392, 612630322252613632, 576601526307653632, 594615923743131648, 612489583691040768, 612634719225382976, 612630322252613632, 666682314939435008, 684687917364283776, 612634719225645056, 576601525234171904, 576610325622163584, 576627912439236608, 594624684402673792, 612639119419377664, 576610320253192512, 612630322252613824, 8652928]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_16 : LowU true 12297641732488604330 tabT 6 :=
  prove_lowU_T true true 12297641732488604330 tabT 12294826982721462306 rf_f_16_pts rf_f_16_mpts rf_f_16_Z rf_f_16_L 5 rf_f_16_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_17_pts : List Nat := [9, 17, 21, 25, 29, 35, 51]
def rf_f_17_Z : List Nat := []
def rf_f_17_L : List Nat := []
def rf_f_17_mpts : List Nat := [512, 131072, 2097152, 33554432, 536870912, 34359738368, 2251799813685248]
def rf_f_17_tr : List Nat := [576605888375163008, 576623514393774080, 576610320252930048, 594615925890615360, 162762089039872, 9572348785197090, 9009467534479392, 9009742412402720, 9009398814998560, 9431611356880933, 675823927880194401, 9453670257262626, 585470397055641632, 9994561276743714, 675823859160721762, 142937090555939, 9572348785197090, 675542487263219744, 165270886940704, 9290873875595297, 151733141647392, 10416773782442016, 9009742412402720, 9572348785066018, 9009604973432864, 10416773698551841, 9009467534487586, 10698248692039714, 9009811131879456, 9009398814998565, 594615888846913573, 576623514392463488, 140771856484672, 612630322252613760, 576605922206681088, 576610325621639168, 594615923743131712, 576627912440547328, 576601530602359168, 140777225193472, 666673516707577890, 576601524161218560, 576605922206943232, 576601525233649856, 9572348241119232, 9009467534479392, 9290873842040865, 9009467534483488, 585470494715805728, 594615924808618020, 666673516707579904, 576601524161218560, 9451436320491520, 576605888408852512, 576601525233647616, 576601529528617280, 666673516707317760, 594477419134582820, 666673522076026880, 576601524159907840, 9431611306412032, 666673516707577889, 576601524161218560, 9732911297202176, 676949896506509664, 165270886940709, 9009398848557088, 2199560278048, 9150136387239968, 9851659081615712, 9009398815019040, 585470494178934816, 9572348785197056, 10416773782437920, 676949552909125984, 9290873254838272, 585470151118422053, 2199577042944, 9009398814998562, 9009536253956128, 9290873825263648, 9009467534479392, 9009742412382240, 9009398815002624, 9572348852305952, 9009536253952032, 10416773715329057, 10416773698551840, 9009398865199136, 9009467534475296, 10698248675262501, 9009467534479392, 9009398814998561, 9009466997604389, 9290873791709216, 9009398815002656, 9290873808486433, 9009398815002656, 9009398815019040, 9009398898884645, 9009742412406816, 9009398898884646, 9717484387172384, 576605922207205376, 140772930226304, 576605922206943232, 576601525233649728, 666673522076026880, 576623514393774080, 576605922206943552, 576601525233649728, 587016103666911232, 10135367508434944, 9851624721874977, 9009398814998560, 9009398882107425, 9009467534491680, 9009398831775779, 2199644143648, 9009398814998561, 9009467534479393, 9290942527963168, 9009742412386340, 10135642319224864, 9009398882107429, 10135367458111520, 9009398831775777, 9713086340661285, 576610320252930176, 594615924816873536, 576605924345513984, 576605922206943232, 576601525233649728, 594620326084610048, 576610321326669824, 576610320253192192, 576601525233649728, 594615923744442368, 576601524161218560, 576601526299003200, 576605922206681088, 576601529528616960, 576610320252928000, 576601525233649728, 594615922669390144, 10135367441189029, 9009742412398625, 9009536270729253, 9290942578294817, 9009467534479396, 585470494715826208, 576601528455397408, 576610285893453824, 576601526307391488, 666673516707317824, 140772930226240, 612630321178871936, 576605922206681088, 576601524159907904, 594615924817135936, 576605922206681088, 666673522076027200, 612652311411427328, 9291011230533797, 10416773782442018, 9572692432912416, 9572348785197090, 9007199825301537, 9009536253972512, 9290873825263653, 585470494715805728, 612639117271892000, 576605922206681088, 576610285893191744, 594615924816873472, 576605922206681088, 594642310948456448, 612630321170483264, 576610321326671872, 576623514392463360, 576601525233649728, 576601525225261056, 576627912439236608, 594615922660999168, 576605922206943232, 576623514392463360, 576601525225261056, 576610320253192192, 666673516707318080, 9291010702202880, 2199593816098, 9009398814998562, 9009536253956128, 9290873892372512, 9572417504677920, 9009742412382240, 9009398815006720, 9572348785197088, 9009536253952032, 9290873825263649, 10416773698551840, 9290873825263648, 9572417504682016, 9290873791578112, 9009467534483488, 9713086340661280, 576605922206943232, 576601526299002944, 666673516707317824, 594620320715901056, 612489584764258304, 576610320252930112, 594615923743131712, 666673516707317760, 576605922206681152, 576601529529927680, 576605887846680576, 684687916290541568, 576623519761172480, 9007238555896128, 9009467534495781, 9572692365824032, 10698248725610534, 10416773782437920, 576601527372879904, 594633514855696576, 576627912439236608, 612489589059225600, 576605922206418944, 666673516707317824, 576601489800169472, 594615923743131776, 576601529528616960, 9570185287829504, 9009673726459936, 9853823829016613, 9009398831775777, 10276036294082597, 594615924817397760, 684687921659250880, 576627912440547328, 623330773709096960, 9572348768428032, 9009811131883553, 2337099878432, 9009398831775776, 9009467534495776, 10698248675262502, 576601526299138080, 576610320253192320, 576460792040261632, 576610320253192192, 576601524159907904, 594475185181034816, 576605922206418944, 576601529528617088, 147782318426112, 9009398848421920, 9009467534475296, 9572348768419874, 9009467534479392, 9009398814998561, 9009398848421926, 9009467534475296, 10698248675262498, 9291286108573728, 9009398278135841, 2199593812005, 10698248692039712, 9290942511190048, 9009398815006753, 9009398278127653, 9290873825263649, 9009467534487584, 9009742412382240, 9290873791578146, 9290873892392992, 585470563435282464, 576614721520664610, 576627918881425472, 684709905449355264, 576604066772289536, 585608729404377440, 594622519739836544, 162764773394534, 9290873791709218, 594477350373031968, 576605922206418944, 9007233622870400, 9291011230683173, 9009742412390433, 9009398848421920, 9007199791747104, 576619082524524576, 594620325011916800, 594475190549743872, 576605922206418944, 576601524159908224, 9572486207244320, 9291011264221216, 9009467534475264, 10416773715329058, 675821459431641125, 9172126544298018, 585470260656875552, 9290873791717376, 9290942527963174, 9290873264824354, 9290942511185957, 9431610743201825, 576605927575126048, 576610321326934080, 9009467534475264, 10416773715329058, 594624718762412160, 594615922669912064, 576605922206419072, 576605927575128064, 594615888309651520, 576605924353902912, 612634719225382912, 594637918271963136, 8390656]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_17 : LowU true 9838263504260440610 tabT 6 :=
  prove_lowU_T true true 9838263504260440610 tabT 9836011669514362914 rf_f_17_pts rf_f_17_mpts rf_f_17_Z rf_f_17_L 5 rf_f_17_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_18_pts : List Nat := [9, 19, 23, 27, 31, 41, 51]
def rf_f_18_Z : List Nat := []
def rf_f_18_L : List Nat := []
def rf_f_18_mpts : List Nat := [512, 524288, 8388608, 134217728, 2147483648, 2199023255552, 2251799813685248]
def rf_f_18_tr : List Nat := [9288674240518208, 9009467534483488, 9009398831775779, 9009398915661862, 10698248675262496, 9009742412402721, 9290873875595301, 9290873842049061, 9009467534483488, 10698248775925797, 9009398815019040, 9007235242024992, 594615924816873536, 576605922207205376, 576627912440547328, 576601524159907840, 9290873825134976, 9009467534483488, 9009811131858977, 9009398814998566, 10302562028879904, 585470260656871456, 9431611323584548, 694401138904144289, 9739543297261603, 585470329393133600, 9713086317072419, 9290873825134624, 9009467534483488, 9150136313315366, 10698248691911078, 9009604973432864, 594615924808482848, 576605922206943232, 576627912438974528, 576601524159908224, 612634725667833856, 666673522076026880, 612652311411427328, 576605922206681088, 684687921659250752, 576627912440547328, 576627912438974464, 9009535725600805, 9290873825263649, 10698248675266592, 9009398815023136, 576463364180541472, 594615923743131776, 576614718299703296, 594615924816873536, 684687915216799744, 9288710747981824, 9009467534344224, 9009811131883552, 9009398814998560, 145172587350182, 9290873808486434, 10698248775925792, 9009398814998560, 630655714805571616, 10698248675266560, 9009398815023136, 576617295808430112, 9009604445079776, 9009811131883552, 9009398814998560, 693695115109075110, 684690114241784192, 684687915217059878, 576601489800169472, 587297573811784064, 576614718291183616, 576601530602358848, 684547177728444416, 576460786663294976, 576627912438974528, 585608724052183424, 576605922198186368, 576601524161480832, 9009467567900672, 9009398831779840, 9572348785197088, 9009536253952032, 9290873808486433, 10698248675262496, 9009536270598176, 9009742412382240, 9572348768419874, 9009467534479392, 9009398814998565, 9290941974315046, 9290873791709216, 9009398815019040, 9290873808486437, 9009398815002656, 9288674768478240, 9009398814998561, 9009398831775777, 9009467534479392, 9009398831775777, 9009398915661856, 9009742412402720, 10698248759148576, 9009742412406816, 603484961944764448, 576610320244539426, 594615923743131712, 576605922207205376, 576601525233649792, 576614724741892096, 594615924816873536, 576623514393774080, 666673522076027200, 594615923743131776, 576601524160169984, 156508618229760, 9291148686409762, 9290941974315040, 9290873791709216, 9009398815014944, 9853823761907748, 9009398815002656, 9288674768478240, 9009398814998561, 9009398831779873, 10135367458099232, 9009398898884641, 10416773799215136, 9009398815014947, 9291148686397476, 10416773698555936, 612491920681361440, 594615924817659904, 576605922206943232, 594637913975949632, 576623514392725504, 576623520834914304, 152111643887936, 10135367508430883, 9009742412402720, 9009467534483489, 9291148686397476, 10416773698555936, 612491989400838176, 594615922669390080, 576610321328245120, 594615923743131712, 576627912440285184, 684687915216800128, 9572554398914688, 9009742429167649, 10417048576458789, 9009467534483490, 10416911154286626, 9994561334149152, 576610322400413888, 594615923743131712, 576605923271772160, 576605922206943232, 576601525233649728, 594620327158351872, 594620320715898880, 576601526307653632, 594615888309651456, 576601524160169984, 576601524160167936, 666673522076026944, 576605922206416896, 576601525233649792, 576601530602358784, 576601524160167936, 684687917364283456, 576623514392463360, 9572417521322213, 9288674768461857, 9009398814998561, 9009605006983201, 9009467534495776, 9009536270733345, 2199660920864, 9009398815002657, 9009536253956128, 9290873825263648, 9009467534483488, 9009811131858976, 9009467534483488, 10416911154286626, 9713086357438496, 576605922206943424, 594620326085920832, 666673516707579904, 576601524159908160, 576601524160167936, 576601529528617024, 612652311412738368, 9570149778589990, 9009604973428769, 9009398848552993, 9009467534483488, 9009398831775777, 9288674869116960, 9009398814998561, 9009398848557089, 10135711072264224, 9009398898884643, 9291011331325989, 9009535717081120, 9290873825263648, 9009467534487584, 9009811131858976, 9009398815006720, 9291148703178786, 9009398815019040, 10135711072280608, 9009398898884643, 9431611380727846, 594629118956931264, 594615923744180224, 576601524161480704, 576601526299003264, 576605922206681088, 576601530602358784, 576610320252928000, 576601525233649728, 594615922669390208, 9288674801879142, 9009398814998561, 9290873825263649, 9009467534483488, 9009398831775777, 9007199892406304, 9572348785197089, 9009604973428768, 9009467534475297, 9009398814998561, 10135436261457952, 9009811131883552, 9009467534479395, 585470563435307040, 630653517929644068, 576623514393249856, 684687921659251072, 594642310948456448, 9570149778589862, 9009604973428769, 9009398848552993, 9009467534483488, 9009398831775777, 9007199892406304, 9572348801974305, 9009398815002656, 9009536253952033, 9009398814998561, 9291011331325984, 9009398915661862, 9007199825322017, 9009398815002656, 10698248692039718, 585470563435282464, 612643518540152865, 576601526307391552, 576601525225261056, 576623514392725504, 594615922660999168, 576605922206943232, 576627912438974464, 576601525225261056, 576610320253192192, 684687915216800128, 2336471017536, 9009398815002657, 9009536253956128, 9290873825263649, 9009467534479392, 2611877117984, 9009398815002657, 9853961184088096, 9290873875595296, 9572417504698400, 9572761085280293, 9009398278127650, 9290873875595297, 9572417504677920, 9009811131858976, 9009467534475264, 9853823761907746, 9009398815002656, 2336999235616, 2199577034784, 9009398831775781, 612491920681361440, 576605924354689216, 576601524161481088, 576601525225261056, 576623514392987648, 684687921660823552, 576612862865311744, 576605922206941216, 612630321179134080, 145169903257600, 594615922669389952, 576601526307651621, 576601524160432128, 612639118345898048, 576605922206681088, 603623124709673120, 684698910333495360, 9009398815006720, 9009398898884641, 594615922669389888, 140771857795072, 9009467567898658, 9009467534483488, 9853823761907745, 9009536253956128, 9009398814998560, 9009536270598144, 9572417487896608, 9290873791709217, 9009467601588257, 9009398814998561, 9290942544748577, 9009398915661858, 9009398815006720, 9009398898884641, 612639121558604192, 648663517319137536, 576605887848253440, 666673517781059584, 585608723414648832, 9853961217650688, 2268313296929, 9572348785197088, 10698660992127008, 9735144681922598, 585470397005314080, 10557511213649954, 9009501894236581, 594620321781254272, 140774004230208, 9572348785197088, 612492161199509536, 666677916902099136, 140771856746816]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_18 : LowU true 9838150917705703970 tabT 6 :=
  prove_lowU_T true true 9838150917705703970 tabT 9835896916578148386 rf_f_18_pts rf_f_18_mpts rf_f_18_Z rf_f_18_L 5 rf_f_18_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_19_pts : List Nat := [33, 43, 57, 59]
def rf_f_19_Z : List Nat := []
def rf_f_19_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_19 : LowU true 723401728212336640 tabT 4 :=
  prove_lowU true false 723401728212336640 tabT 2816983150100480 rf_f_19_pts rf_f_19_Z rf_f_19_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_20_pts : List Nat := [1, 33, 43, 57, 59]
def rf_f_20_Z : List Nat := [144680345676153346, 11038065953290, 723401728212336640]
def rf_f_20_L : List Nat := [4, 4, 4]
def rf_f_20_mpts : List Nat := [2, 8589934592, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_20_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_20 : LowU true 723401728380766730 tabT 5 :=
  prove_lowU_T true false 723401728380766730 tabT 2816983318530568 rf_f_20_pts rf_f_20_mpts rf_f_20_Z rf_f_20_L 4 rf_f_20_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_21_pts : List Nat := [35, 41, 49, 51]
def rf_f_21_Z : List Nat := [2459565875921944576, 723401728212336640, 187647121162240]
def rf_f_21_L : List Nat := [4, 4, 4]
def rf_f_21_mpts : List Nat := [34359738368, 2199023255552, 562949953421312, 2251799813685248]
def rf_f_21_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_21 : LowU true 12297829379609722880 tabT 5 :=
  prove_lowU_T true true 12297829379609722880 tabT 12295012396459622400 rf_f_21_pts rf_f_21_mpts rf_f_21_Z rf_f_21_L 4 rf_f_21_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_22_pts : List Nat := [5, 13, 33, 43, 57, 59]
def rf_f_22_Z : List Nat := [723401728212336640]
def rf_f_22_L : List Nat := [4]
def rf_f_22_mpts : List Nat := [32, 8192, 8589934592, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_22_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_22 : LowU true 723401730907218080 tabT 5 :=
  prove_lowU_T true false 723401730907218080 tabT 2816985844973696 rf_f_22_pts rf_f_22_mpts rf_f_22_Z rf_f_22_L 4 rf_f_22_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩
    (by decide +kernel)
def rf_f_23_pts : List Nat := [33, 37, 39, 43, 45, 47]
def rf_f_23_Z : List Nat := [187647121162240]
def rf_f_23_L : List Nat := [4]
def rf_f_23_mpts : List Nat := [8589934592, 137438953472, 549755813888, 8796093022208, 35184372088832, 140737488355328]
def rf_f_23_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_23 : LowU true 187649984430080 tabT 5 :=
  prove_lowU_T true false 187649984430080 tabT 2236246261760 rf_f_23_pts rf_f_23_mpts rf_f_23_Z rf_f_23_L 4 rf_f_23_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_24_pts : List Nat := [33, 37, 45, 53, 57, 61]
def rf_f_24_Z : List Nat := [2459565875921944576]
def rf_f_24_L : List Nat := [4]
def rf_f_24_mpts : List Nat := [8589934592, 137438953472, 35184372088832, 9007199254740992, 144115188075855872, 2305843009213693952]
def rf_f_24_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_24 : LowU true 2459565878212593800 tabT 5 :=
  prove_lowU_T true false 2459565878212593800 tabT 565151267326088 rf_f_24_pts rf_f_24_mpts rf_f_24_Z rf_f_24_L 4 rf_f_24_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, trivial⟩
    (by decide +kernel)
def rf_f_25_pts : List Nat := [13, 39, 45, 55, 57, 61]
def rf_f_25_Z : List Nat := [2449995581255328256]
def rf_f_25_L : List Nat := [3]
def rf_f_25_mpts : List Nat := [8192, 549755813888, 35184372088832, 36028797018963968, 144115188075855872, 2305843009213693952]
def rf_f_25_tr : List Nat := [594622519740090432, 585468058403866724, 603904563632803841, 576621385163606016, 658651549119027296, 657666318039777345, 424445857642688, 140840567980129]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_25 : LowU true 2488276762212442760 tabT 5 :=
  prove_lowU_T true false 2488276762212442760 tabT 2254033776018056 rf_f_25_pts rf_f_25_mpts rf_f_25_Z rf_f_25_L 4 rf_f_25_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩
    (by decide +kernel)
def rf_f_26_pts : List Nat := [13, 43, 45, 47, 53, 55]
def rf_f_26_Z : List Nat := [186916976765440]
def rf_f_26_L : List Nat := [3]
def rf_f_26_mpts : List Nat := [8192, 8796093022208, 35184372088832, 140737488355328, 9007199254740992, 36028797018963968]
def rf_f_26_tr : List Nat := [27162336343496768, 594622519740082176, 603908998705449058, 576621385163606016, 27303175845316704, 27021701942607969, 585890204296937568, 165030905645056]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_26 : LowU true 48037663028718080 tabT 5 :=
  prove_lowU_T true false 48037663028718080 tabT 2816948801538560 rf_f_26_pts rf_f_26_mpts rf_f_26_Z rf_f_26_L 4 rf_f_26_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_27_pts : List Nat := [13, 33, 37, 39, 53, 55]
def rf_f_27_Z : List Nat := []
def rf_f_27_L : List Nat := []
def rf_f_27_mpts : List Nat := [8192, 8589934592, 137438953472, 549755813888, 9007199254740992, 36028797018963968]
def rf_f_27_tr : List Nat := [594622519740340288, 640509542844598369, 576608328462239744, 603623125699266784, 576616917323094080, 604753421488097316, 639937757606709248, 576608191023286272, 603623122511333600, 142970880145472, 9009398831775777, 594477350389940256, 576601524160169984, 576614718299441216, 576603723183949824, 9009467534479360, 585470151135199232, 594615923734874112, 576601525233649664, 145169902995456, 576603791903557632, 38143264800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_27 : LowU true 47851479037422080 tabT 5 :=
  prove_lowU_T true false 47851479037422080 tabT 2814786979006976 rf_f_27_pts rf_f_27_mpts rf_f_27_Z rf_f_27_L 4 rf_f_27_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_28_pts : List Nat := [3, 7, 17, 19, 21, 23, 41]
def rf_f_28_Z : List Nat := []
def rf_f_28_L : List Nat := []
def rf_f_28_mpts : List Nat := [8, 128, 131072, 524288, 2097152, 8388608, 2199023255552]
def rf_f_28_tr : List Nat := [576603860622796928, 605316372548814886, 9009398814869504, 9572485670502434, 9009536253820966, 576603689452699648, 9009398286387238, 10698386114224160, 9572348231557158, 605173399588831264, 612641316295305216, 149568486377638, 9572348768419873, 2199577034784, 623335171210485792, 9290873791580288, 9009467534483488, 621499085576208416, 587297538916378880, 576630530223245312, 587297574348654624, 147782316853248, 9572348869083168, 576463020583157792, 612639117273467008, 684547177729493120, 612641316286761344, 9009398815006720, 621498948137390080, 612639117263636480, 612639119420426240, 140772930226176, 612639117263640576, 648667916438865920, 693980994474084352, 648667914282600448, 612639121567385600, 2048]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_28 : LowU true 12249977903435612330 tabT 5 :=
  prove_lowU_T true true 12249977903435612330 tabT 12249975704401215522 rf_f_28_pts rf_f_28_mpts rf_f_28_Z rf_f_28_L 4 rf_f_28_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_29_pts : List Nat := [11, 15, 17, 21, 27, 31, 49]
def rf_f_29_Z : List Nat := []
def rf_f_29_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_29 : LowU true 9809552620260591650 tabT 4 :=
  prove_lowU true true 9809552620260591650 tabT 9808989668023205922 rf_f_29_pts rf_f_29_Z rf_f_29_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_30_pts : List Nat := [3, 7, 25, 27, 29, 31, 35]
def rf_f_30_Z : List Nat := []
def rf_f_30_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_30 : LowU true 12249791719444316330 tabT 4 :=
  prove_lowU true true 12249791719444316330 tabT 12249791682232451106 rf_f_30_pts rf_f_30_Z rf_f_30_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_31_pts : List Nat := [1, 5, 13, 33, 37, 39, 43, 45, 47, 53, 55, 57, 59, 61, 63]
def rf_f_31_Z : List Nat := [187647121337002, 187647123303082, 187647658076842, 2459565876494606890, 2459565876494607010, 2459565876494639650, 187647121205930, 2459565876494606882, 11574262083102968330, 9404222468949967490, 12297641732488604330, 9838263504260440610, 9838150917705703970, 723401728380766730, 12297829379609722880, 723401730907218080, 187649984430080, 2459565878212593800, 2488276762212442760, 48037663028718080, 47851479037422080, 12249977903435612330, 9809552620260591650, 12249791719444316330]
def rf_f_31_L : List Nat := [7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4]
def rf_f_31_mpts : List Nat := [2, 32, 8192, 8589934592, 137438953472, 549755813888, 8796093022208, 35184372088832, 140737488355328, 9007199254740992, 36028797018963968, 144115188075855872, 576460752303423488, 2305843009213693952, 9223372036854775808]
def rf_f_31_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_31 : LowU true 12297829382473034410 tabT 7 :=
  prove_lowU_T true false 12297829382473034410 tabT 2816986013403784 rf_f_31_pts rf_f_31_mpts rf_f_31_Z rf_f_31_L 6 rf_f_31_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_4⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_5⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_6⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_11⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_12⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_13⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_14⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_15⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_16⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_17⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_18⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_21⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_22⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_23⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_24⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_25⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_26⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_27⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_28⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_29⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_30⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_32_pts : List Nat := [1, 2, 5, 13, 33, 37, 39, 43, 45, 47, 53, 55, 57, 59, 61, 63]
def rf_f_32_Z : List Nat := [12297829382473034410]
def rf_f_32_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_32 : LowU true 12297829382473034414 tabT 8 :=
  prove_lowU true false 12297829382473034414 tabT 2816986013403784 rf_f_32_pts rf_f_32_Z rf_f_32_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_33_pts : List Nat := [1, 5, 6, 13, 33, 37, 39, 43, 45, 47, 53, 55, 57, 59, 61, 63]
def rf_f_33_Z : List Nat := [12297829382473034410]
def rf_f_33_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_33 : LowU true 12297829382473034474 tabT 8 :=
  prove_lowU true false 12297829382473034474 tabT 2816986013403784 rf_f_33_pts rf_f_33_Z rf_f_33_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_34_pts : List Nat := [1, 5, 13, 14, 33, 37, 39, 43, 45, 47, 53, 55, 57, 59, 61, 63]
def rf_f_34_Z : List Nat := [12297829382473034410]
def rf_f_34_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_34 : LowU true 12297829382473050794 tabT 8 :=
  prove_lowU true false 12297829382473050794 tabT 2816986013403784 rf_f_34_pts rf_f_34_Z rf_f_34_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_35_pts : List Nat := [1, 5, 13, 33, 34, 37, 39, 43, 45, 47, 53, 55, 57, 59, 61, 63]
def rf_f_35_Z : List Nat := [12297829382473034410]
def rf_f_35_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_35 : LowU true 12297829399652903594 tabT 8 :=
  prove_lowU true false 12297829399652903594 tabT 2816986013403784 rf_f_35_pts rf_f_35_Z rf_f_35_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, trivial⟩
    (by decide +kernel)
def rf_f_36_pts : List Nat := [9, 17, 21, 25, 29, 41, 49, 56]
def rf_f_36_Z : List Nat := [2459565876494606882]
def rf_f_36_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_36 : LowU true 2531623470532534818 tabT 7 :=
  prove_lowU true true 2531623470532534818 tabT 2459000726945275938 rf_f_36_pts rf_f_36_Z rf_f_36_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, trivial⟩
    (by decide +kernel)
def rf_f_37_pts : List Nat := [8, 16, 20, 24, 28, 41, 49]
def rf_f_37_Z : List Nat := [2459565875921944576]
def rf_f_37_L : List Nat := [4]
def rf_f_37_mpts : List Nat := [256, 65536, 1048576, 16777216, 268435456, 2199023255552, 562949953421312]
def rf_f_37_tr : List Nat := [659363930111873025, 576608534620669952, 603623124709411104, 630655714805049408, 623330771024742630, 576612933741447168, 621637524292634848, 594615924808615936, 576605922206943232, 585608724052183424, 684687916282308992, 576614718299703296, 18445510147053568, 630926161396373504, 576465256675541057, 283990250494081, 285976102703168, 27023797324488736, 576605922206681088, 576601524159907904, 9009467567905152, 9007302334218272, 9853823761907746, 9009398815002656, 576465150886961184, 9572486240927745, 9009742412386340, 9572761085280288, 10416773748899878, 10698248775925792, 630510682357504032, 576605926501386304, 576601530602358848, 27021666493663232, 576605922206681088, 576601530602358784, 594615889911877632, 684687915217061888, 605316369830905856, 27021667574218816, 594615924808751104, 9007302342871040, 9009398831775777, 648667881634136096, 576627912440547328, 576605922206681280, 576627912440547328, 9851729411836192, 9009742412394529, 10698248775925798, 693838429468885024, 576465220143157282, 18436646416419008, 9290873825263617, 576601525233647712, 9570258738219008, 9009811131883553, 18016735609360416, 9009398814873600, 10698248692039718, 585470563435282464, 594624686055231521, 576601524160432128, 594615889911877632, 34369439744, 576610320244932609, 576601524159907904, 281509344840064, 612630322252611680, 576601524161480704, 4434126178688, 9009398814871617, 612494050448506913, 576605922206681088, 9009398814998529, 140774004490342, 576623514384465921, 594620321789642816, 684687915216799872, 576467349389969408, 630644720762095744, 576601524160169984, 149567951079424, 666532779210964993, 576601524160169984, 630508382930864512, 10698248692047873, 9009398814998566, 9572348256583744, 10698248675282976, 18157335658758182, 594615924808488960, 576601525234173952, 422247906936960, 27021700843704384, 9431611323588642, 10698420473960865, 576605922198421505, 576465184718063936, 10416773715329025, 9570149225070624, 9009536253952033, 9290873808486433, 285976102703200, 281509344837728, 9572417504682018, 18016598069764128, 9009467534350336, 9176524582420517, 594633519142412289, 167160136599616, 576605922198421505, 576601524159908160, 9851729411835936, 18016666822778913, 9009536253827072, 10698661092786209, 435509684079014, 585470260656873568, 9431611373932581, 594620287421517856, 18155172513712192, 9009536253827072, 27866092051496993, 594637918270916736, 8390656]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_37 : LowU true 2459565876208275729 tabT 6 :=
  prove_lowU_T true true 2459565876208275729 tabT 2459000726945271825 rf_f_37_pts rf_f_37_mpts rf_f_37_Z rf_f_37_L 5 rf_f_37_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, trivial⟩
    (by decide +kernel)
def rf_f_38_pts : List Nat := [9, 17, 20, 25, 28, 41, 49]
def rf_f_38_Z : List Nat := [144680345676153346]
def rf_f_38_L : List Nat := [4]
def rf_f_38_mpts : List Nat := [512, 131072, 1048576, 33554432, 268435456, 2199023255552, 562949953421312]
def rf_f_38_tr : List Nat := [9288674240518208, 27023866043965472, 10698248675266561, 27023796804673568, 9009742429184001, 9007269668847653, 9009605007003681, 9007269618516001, 28712647285407781, 10696119445225473, 576605888375162977, 18436646416418944, 576627912438974528, 18436645334555008, 9290873825134976, 9288744561680416, 28712647285407776, 10696119445225473, 693838120231258530, 18465267608846369, 10021155159277569, 585470329376352288, 585468021378261027, 695243262293835777, 594615924808482817, 594479651947546624, 684687921659250688, 684551644494430273, 666673516707842112, 666673483439409152, 594615923743131776, 684687921659248705, 576601490892261376, 594477727803244609, 9009467534483456, 9009467014643746, 288484900364320, 576463363660709920, 594615923743131776, 594615925890613313, 576601490891212800, 612645714343231553, 9288744561676288, 28712647285407776, 623185668767612929, 9570184650688512, 9009398831648864, 9007269685624870, 27162373471080544, 576601490874171457, 9007269073127808, 576467762227052576, 695410359590193190, 18302923683530752, 18302504916092928, 9291010694080896, 9009467551121440, 9009467534475296, 9009536253825122, 9007269601738785, 2199660793952, 9009398815006753, 288210022453280, 9009467534483488, 288072583352417, 9288674248622118, 594615922669387873, 9288744050100224, 576465220680159264, 576627912438974464, 666673522076026880, 684687920585506881, 576601490892261376, 151835693809729, 9290873825263616, 9853823225303072, 288210022436896, 9854235542159392, 288210022436896, 9009742412402720, 9572691845972005, 288141302960160, 675542555462860832, 648663520539836451, 4501134116928, 422246833457216, 18302539829219360, 594633515929438272, 18436645343987712, 28149903473639425, 9290942578294785, 27023796804653092, 612491920681361409, 576465255585810432, 666673517781059712, 18441048758159424, 684551644495742976, 623049293355555136, 9291148686405632, 9007269668847652, 10135298202017825, 288141370069025, 585470562915450912, 576465257733029923, 612634725669406784, 18441043389450240, 684551644495742976, 28578547031611392, 612494050984988737, 9570149778589990, 9009604973428769, 9007269618516001, 27305272317968418, 10696119445225473, 9009398831779840, 27586816014155808, 10698386147770369, 27023796804661284, 9009467568054273, 9009535716954208, 648667916430344224, 18302470573004864, 18449843778750592, 576627879169755136, 9572486257576032, 27305547179102243, 288072684142593, 9009398848421926, 684551644486307936, 9458068278480961, 576605923271772288, 576605922206418944, 576610320244807808, 576465254511282240, 576460793105881088, 612630322252613696, 594479651947022336, 594615923743131648, 684551644494430273, 18463033622792320, 576465254512068608, 657666323886905344, 9853961217650688, 10698248155443233, 288072684015712, 576465220170027046, 18300375148793952, 17197440]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_38 : LowU true 1302123111085380114 tabT 6 :=
  prove_lowU_T true true 1302123111085380114 tabT 1301557961805533202 rf_f_38_pts rf_f_38_mpts rf_f_38_Z rf_f_38_L 5 rf_f_38_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_39_pts : List Nat := [9, 16, 20, 25, 29, 41, 48]
def rf_f_39_Z : List Nat := [2449995581255328256]
def rf_f_39_L : List Nat := [3]
def rf_f_39_mpts : List Nat := [512, 65536, 1048576, 33554432, 536870912, 2199023255552, 281474976710656]
def rf_f_39_tr : List Nat := [9288674240518208, 9009467534483488, 9009398831775779, 9009398915661862, 10698248675262496, 9009742412402721, 9290873875595301, 9290873842049061, 9009467534483488, 10698248775925797, 9009398815019040, 9007235242024992, 594615924816873536, 576605922207205376, 576627912440547328, 576601524159907840, 9290873825134976, 9009467534483488, 9009811131858977, 9009398814998566, 450937844006944, 585470260656871456, 9431611323584513, 694401138904144289, 9739543297261569, 585470329392994336, 9713086317072419, 18441043381059680, 693556953980602368, 169737644802080, 9290873892372513, 1610756128, 9572348785197090, 9009467534479392, 9009811131883552, 9009398814998560, 9009398848557094, 9009398898884645, 9290873825284128, 9009467534479392, 10698248775925798, 9009398815023136, 9288714496925728, 612630322252613760, 576605922206681088, 576627912440547328, 576601524159907840, 9009536253823360, 9290873808486433, 9009467534487584, 9009398831775778, 424412125986848, 9007199791616034, 684687921659248737, 576601524159907840, 9713086300162048, 576605922206941217, 684554153283819584, 27021700851828736, 9853995543697792, 576627912438974528, 576601524159908224, 585470397550430208, 576601527372877859, 576601530602359168, 684687915216799744, 10838985653485602, 695243296091564454, 10698248675266560, 9009398278127648, 9176524590809126, 9009604973299744, 9009398915661857, 10696049652006944, 18436610974810208, 693556953981913088, 169737644802080, 10698386114220064, 9570150818906144, 9290941974315041, 27305272301191200, 422246833195136, 9009467534479392, 9009398814998561, 9572416951025702, 444237057753120, 576467349910192162, 10416773715204160, 9009810620022880, 9009398831779840, 10416773715329056, 9009742412382240, 9290873808486433, 10698248675262496, 9009467551121440, 9009467534475296, 9290873791709217, 9009467534479392, 9009398814998561, 10416773698551846, 9009398815019040, 10698248775925797, 9009398815019040, 2372432715808, 576605922206943232, 630644720762095680, 576610320253192192, 576601524159907904, 576605922207205760, 666673517781059712, 576623514393774080, 576610325621639488, 594615923743131712, 684687915216799744, 9713085736966144, 594615924808751232, 666539411176953856, 576605927575390272, 27021706220537920, 576623514393774464, 648663482959026240, 576623514393512000, 9009535742118208, 426645945450529, 666539342474379297, 612494050985140225, 9291011280865445, 10416773782442018, 9572692432912416, 9572348785197090, 9009742445940769, 630506387910320160, 594615924817397760, 576605922206681088, 576601525233909760, 594615923743131776, 576601524160169984, 145170978310144, 576605923280160768, 576601524160432192, 576605922198030336, 140771856484416, 594615922669389888, 162762090350592, 9007269601738753, 576627879681462369, 422247898548224, 9009536253956128, 576623481635078182, 9572417521322213, 9288674768461857, 9009398814998561, 576601527381655649, 594615923743131968, 9007304490092608, 9288674768478240, 594615889912004641, 27023797324488705, 9009535742380032, 10696152194613281, 9290873825263648, 9572417504682016, 585470563435282469, 594615924817657890, 594637918270916608, 576601525233649728, 576601524161218880, 576601525225261056, 576623514392725504, 10414682595919872, 147368918129058, 27305478493184035, 9009467534479361, 2611365281894, 288072583479330, 576467762226925665, 576610320252928000, 576627879170015297, 612491858421088257, 576465253429415936, 9290873825138752, 9288778392797280, 422214075813920, 285977176440870, 576614718291443746, 594481817139025984, 27021700851828736, 10698248163953024, 576605889449058336, 684554152772110400, 9739542735489024, 576605924345514112, 576605922207205376, 612630321178871936, 576605922206681088, 576601524159907904, 576605922198030720, 594615924816873600, 576605922206418944, 576605922206943232, 576601524159907840, 576627913513240960, 684692313263311232, 27305271780968576, 9007269685624833, 576627912438972518, 9854029936986208, 9009536253956130, 9009466997604384, 10416773715329056, 594615889375002656, 576465254511280193, 2199560282113, 9290873791709217, 576601530602356832, 612491858421112833, 576601525233909760, 612630322252613632, 576610320253192192, 594615923743131712, 684687915216799744, 576601525233909760, 612630322252613632, 576623514392463552, 594620327158351936, 684687915218110592, 576460786672076928, 576623514392725504, 9290942527838272, 576627912438972514, 288141302829056, 594615925882621984, 576627879681464320, 27305271780968576, 576467418629541888, 151766974334976, 9291011281006626, 9009398915686432, 9009466997604384, 10416773732106272, 684554153384607776, 424411505104896, 424411505367393, 594475260334840225, 576605922206418944, 587297540005693760, 10135436194365440, 684554015861772324, 576601524160167936, 18436650711386176, 169737132709888, 675542384184011105, 9458068320550947, 585470535601903648, 9854029936984161, 9291217472983074, 96]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_39 : LowU true 2454780728874967569 tabT 6 :=
  prove_lowU_T true true 2454780728874967569 tabT 2454497054303461393 rf_f_39_pts rf_f_39_mpts rf_f_39_Z rf_f_39_L 5 rf_f_39_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩
    (by decide +kernel)
def rf_f_40_pts : List Nat := [8, 17, 21, 25, 29, 40, 49]
def rf_f_40_Z : List Nat := []
def rf_f_40_L : List Nat := []
def rf_f_40_mpts : List Nat := [256, 131072, 2097152, 33554432, 536870912, 1099511627776, 562949953421312]
def rf_f_40_tr : List Nat := [9288674240518208, 9009467534483488, 9009398831775779, 9009398915661862, 10698248675262496, 9009742412402721, 9290873875595301, 9290873842049061, 9009467534483488, 10698248775925797, 9009398815019040, 9007235242024992, 594615924816873536, 576605922207205376, 576627912440547328, 576601524159907840, 9290873825134976, 9009467534483488, 9009811131858977, 9009398814998566, 10302562028879904, 585470260656871456, 9431611323584548, 694401138904144289, 9739543297261603, 585470329393133600, 9713086317072419, 9290873825134624, 9009467534483488, 9150136313315366, 10698248691911078, 9009604973432864, 594615924808482848, 576605922206943232, 576627912438974528, 576601524159908224, 612634725667833856, 666673522076026880, 612652311411427328, 576605922206681088, 684687921659250752, 576627912440547328, 576627912438974464, 9009535725600805, 9290873825263649, 10698248675266592, 9009398815023136, 576463364180541472, 594615923743131776, 576614718299703296, 594615924816873536, 684687915216799744, 9288710747981824, 9009467534344224, 9009811131883552, 9009398814998560, 145172587350182, 9290873808486434, 10698248775925792, 9009398814998560, 630655714805571616, 10698248675266560, 9009398815023136, 576617295808430112, 9009604445079776, 9009811131883552, 9009398814998560, 693695115109075110, 684690114241784192, 684687915217059878, 576601489800169472, 587297573811784064, 576614718291183616, 576601530602358848, 684547177728444416, 576460786663294976, 576627912438974528, 585608724052183424, 576605922198186368, 576601524161480832, 9009467567900672, 9009398831779840, 9572348785197088, 9009536253952032, 9290873808486433, 10698248675262496, 9009536270598176, 9009742412382240, 9572348768419874, 9009467534479392, 9009398814998565, 9290941974315046, 9290873791709216, 9009398815019040, 9290873808486437, 9009398815002656, 9288674768478240, 9009398814998561, 9009398831775777, 9009467534479392, 9009398831775777, 9009398915661856, 9009742412402720, 10698248759148576, 9009742412406816, 603484961944764448, 576610320244539426, 594615923743131712, 576605922207205376, 576601525233649792, 576614724741892096, 594615924816873536, 576623514393774080, 666673522076027200, 594615923743131776, 576601524160169984, 156508618229760, 9291148686409762, 9290941974315040, 9290873791709216, 9009398815014944, 9853823761907748, 9009398815002656, 9288674768478240, 9009398814998561, 9009398831779873, 10135367458099232, 9009398898884641, 10416773799215136, 9009398815014947, 9291148686397476, 10416773698555936, 612491920681361440, 594615924817659904, 576605922206943232, 594637913975949632, 576623514392725504, 576623520834914304, 152111643887936, 10135367508430883, 9009742412402720, 9009467534483489, 9291148686397476, 10416773698555936, 612491989400838176, 594615922669390080, 576610321328245120, 594615923743131712, 576627912440285184, 684687915216800128, 9572554398914688, 9009742429167649, 10417048576458789, 9009467534483490, 10416911154286626, 9994561334149152, 576610322400413888, 594615923743131712, 576605923271772160, 576605922206943232, 576601525233649728, 594620327158351872, 594620320715898880, 576601526307653632, 594615888309651456, 576601524160169984, 576601524160167936, 666673522076026944, 576605922206416896, 576601525233649792, 576601530602358784, 576601524160167936, 684687917364283456, 576623514392463360, 9572417521322213, 9288674768461857, 9009398814998561, 9009605006983201, 9009467534495776, 9009536270733345, 2199660920864, 9009398815002657, 9009536253956128, 9290873825263648, 9009467534483488, 9009811131858976, 9009467534483488, 10416911154286626, 9713086357438496, 576605922206943424, 594620326085920832, 666673516707579904, 576601524159908160, 576601524160167936, 576601529528617024, 612652311412738368, 9570149778589990, 9009604973428769, 9009398848552993, 9009467534483488, 9009398831775777, 9288674869116960, 9009398814998561, 9009398848557089, 10135711072264224, 9009398898884643, 9291011331325989, 9009535717081120, 9290873825263648, 9009467534487584, 9009811131858976, 9009398815006720, 9291148703178786, 9009398815019040, 10135711072280608, 9009398898884643, 9431611380727846, 594629118956931264, 594615923744180224, 576601524161480704, 576601526299003264, 576605922206681088, 576601530602358784, 576610320252928000, 576601525233649728, 594615922669390208, 9288674801879142, 9009398814998561, 9290873825263649, 9009467534483488, 9009398831775777, 9007199892406304, 9572348785197089, 9009604973428768, 9009467534475297, 9009398814998561, 10135436261457952, 9009811131883552, 9009467534479395, 585470563435307040, 630653517929644068, 576623514393249856, 684687921659251072, 594642310948456448, 9570149778589862, 9009604973428769, 9009398848552993, 9009467534483488, 9009398831775777, 9007199892406304, 9572348801974305, 9009398815002656, 9009536253952033, 9009398814998561, 9291011331325984, 9009398915661862, 9007199825322017, 9009398815002656, 10698248692039718, 585470563435282464, 612643518540152865, 576601526307391552, 576601525225261056, 576623514392725504, 594615922660999168, 576605922206943232, 576627912438974464, 576601525225261056, 576610320253192192, 684687915216800128, 2336471017536, 9009398815002657, 9009536253956128, 9290873825263649, 9009467534479392, 2611877117984, 9009398815002657, 9853961184088096, 9290873875595296, 9572417504698400, 9572761085280293, 9009398278127650, 9290873875595297, 9572417504677920, 9009811131858976, 9009467534475264, 9853823761907746, 9009398815002656, 2336999235616, 2199577034784, 9009398831775781, 612491920681361440, 576605924354689216, 576601524161481088, 576601525225261056, 576623514392987648, 684687921660823552, 576612862865311744, 576605922206941216, 612630321179134080, 145169903257600, 594615922669389952, 576601526307651621, 576601524160432128, 612639118345898048, 576605922206681088, 603623124709673120, 684698910333495360, 9009398815006720, 9009398898884641, 594615922669389888, 140771857795072, 9009467567898658, 9009467534483488, 9853823761907745, 9009536253956128, 9009398814998560, 9009536270598144, 9572417487896608, 9290873791709217, 9009467601588257, 9009398814998561, 9290942544748577, 9009398915661858, 9009398815006720, 9009398898884641, 612639121558604192, 648663517319137536, 576605887848253440, 666673517781059584, 585608723414648832, 9853961217650688, 2268313296929, 9572348785197088, 10698660992127008, 9735144681922598, 585470397005314080, 10557511213649954, 9009501894236581, 594620321781254272, 140774004230208, 9572348785197088, 612492161199509536, 666677916902099136, 140771856746816]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_40 : LowU true 2459547111782486289 tabT 6 :=
  prove_lowU_T true true 2459547111782486289 tabT 2458983061744783377 rf_f_40_pts rf_f_40_mpts rf_f_40_Z rf_f_40_L 5 rf_f_40_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_41_pts : List Nat := [32, 33, 57]
def rf_f_41_Z : List Nat := []
def rf_f_41_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_41 : LowU true 217020518463700992 tabT 4 :=
  prove_lowU true false 217020518463700992 tabT 72905317502943232 rf_f_41_pts rf_f_41_Z rf_f_41_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_42_pts : List Nat := [0, 1, 32, 33, 57]
def rf_f_42_Z : List Nat := [144680345676153346, 217020518463700992]
def rf_f_42_L : List Nat := [4, 4]
def rf_f_42_mpts : List Nat := [1, 2, 4294967296, 8589934592, 144115188075855872]
def rf_f_42_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_42 : LowU true 217020518514230019 tabT 5 :=
  prove_lowU_T true false 217020518514230019 tabT 72905317553472256 rf_f_42_pts rf_f_42_mpts rf_f_42_Z rf_f_42_L 4 rf_f_42_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_43_pts : List Nat := [40, 41, 48, 49, 56]
def rf_f_43_Z : List Nat := [2459565875921944576, 217020518463700992]
def rf_f_43_L : List Nat := [4, 4]
def rf_f_43_mpts : List Nat := [1099511627776, 2199023255552, 281474976710656, 562949953421312, 72057594037927936]
def rf_f_43_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_43 : LowU true 3689348813882916864 tabT 5 :=
  prove_lowU_T true true 3689348813882916864 tabT 3616443496379973632 rf_f_43_pts rf_f_43_mpts rf_f_43_Z rf_f_43_L 4 rf_f_43_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_44_pts : List Nat := [4, 5, 12, 13, 32, 33, 57]
def rf_f_44_Z : List Nat := [217020518463700992]
def rf_f_44_L : List Nat := [4]
def rf_f_44_mpts : List Nat := [16, 32, 4096, 8192, 4294967296, 8589934592, 144115188075855872]
def rf_f_44_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_44 : LowU true 217020519272165424 tabT 5 :=
  prove_lowU_T true false 217020519272165424 tabT 72905318311395328 rf_f_44_pts rf_f_44_mpts rf_f_44_Z rf_f_44_L 4 rf_f_44_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩
    (by decide +kernel)
def rf_f_45_pts : List Nat := [16, 17, 20, 21, 40, 41, 56]
def rf_f_45_Z : List Nat := []
def rf_f_45_L : List Nat := []
def rf_f_45_mpts : List Nat := [65536, 131072, 1048576, 2097152, 1099511627776, 2199023255552, 72057594037927936]
def rf_f_45_tr : List Nat := [648678909407549504, 622772218044090661, 10135367441188928, 9009398915661856, 9290873791709220, 576608362343579685, 9290941982574692, 10135298721841184, 9009398814998564, 622625122989264929, 9007235770771520, 10416911137505312, 10135642386333728, 576612931593715748, 9009398815006720, 9009673156034594, 576608362343579685, 587297573878892710, 576608533547206784, 9009398848557056, 587159275923570721, 9288709673478144, 10135298721841186, 162763758526502, 9009398815014945, 648683548517204000, 9009398287436070, 9009467534483489, 165377725321248]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_45 : LowU true 3674993371030683699 tabT 5 :=
  prove_lowU_T true true 3674993371030683699 tabT 3602932478454530099 rf_f_45_pts rf_f_45_mpts rf_f_45_Z rf_f_45_L 4 rf_f_45_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_46_pts : List Nat := [8, 9, 48, 49, 56]
def rf_f_46_Z : List Nat := []
def rf_f_46_L : List Nat := []
def rf_f_46_mpts : List Nat := [256, 512, 281474976710656, 562949953421312, 72057594037927936]
def rf_f_46_tr : List Nat := [612641316295555136, 9719718768281763, 576601526307391552, 648659118198360128, 576601526307391488, 612639120493381632, 604186073488164992, 594624718754154496, 140771856484352, 612634719225382912, 594620322863384576, 604753419877484544, 9009398814869632, 9009398865338400, 622061898090819618, 9570183576963072, 9009536253952032, 9572348768428032, 594477384204681250, 576610320253454336, 576605923280160768, 576603860622116864, 576610286464141344, 576605922206419008, 612639120493119488, 140773534206080, 9290873791717409, 576603689352036385, 2267751385124, 9009467534475296, 9288709673713696, 9009398814998562, 586734624923848736, 9290873791580160, 9009398831775778, 36045850657]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_46 : LowU true 3689292519746581299 tabT 5 :=
  prove_lowU_T true true 3689292519746581299 tabT 3616390500778520627 rf_f_46_pts rf_f_46_mpts rf_f_46_Z rf_f_46_L 4 rf_f_46_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_47_pts : List Nat := [12, 13, 44, 45, 57, 60, 61]
def rf_f_47_Z : List Nat := [2449995581255328256]
def rf_f_47_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_47 : LowU true 3674993371882992384 tabT 4 :=
  prove_lowU true false 3674993371882992384 tabT 72060893428450048 rf_f_47_pts rf_f_47_Z rf_f_47_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩
    (by decide +kernel)
def rf_f_48_pts : List Nat := [1, 5, 13, 32, 36, 44, 52, 60]
def rf_f_48_Z : List Nat := []
def rf_f_48_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_48 : LowU true 1229782938533634594 tabT 4 :=
  prove_lowU true false 1229782938533634594 tabT 72340169098920448 rf_f_48_pts rf_f_48_Z rf_f_48_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_49_pts : List Nat := [0, 5, 13, 32, 37, 45, 53, 61]
def rf_f_49_Z : List Nat := []
def rf_f_49_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_49 : LowU true 2387225703656530209 tabT 4 :=
  prove_lowU true false 2387225703656530209 tabT 72340169082077440 rf_f_49_pts rf_f_49_Z rf_f_49_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_50_pts : List Nat := [4, 5, 36, 37, 52, 53, 57]
def rf_f_50_Z : List Nat := []
def rf_f_50_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_50 : LowU true 229687085742687024 tabT 4 :=
  prove_lowU true false 229687085742687024 tabT 72060892626289408 rf_f_50_pts rf_f_50_Z rf_f_50_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_51_pts : List Nat := [1, 5, 12, 33, 37, 44, 53, 60]
def rf_f_51_Z : List Nat := []
def rf_f_51_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_51 : LowU true 1234568085866942754 tabT 4 :=
  prove_lowU true false 1234568085866942754 tabT 72621643790418176 rf_f_51_pts rf_f_51_Z rf_f_51_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_52_pts : List Nat := [12, 13, 32, 33, 36, 37, 52, 53]
def rf_f_52_Z : List Nat := []
def rf_f_52_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_52 : LowU true 14355443711226624 tabT 4 :=
  prove_lowU true false 14355443711226624 tabT 844425785770752 rf_f_52_pts rf_f_52_Z rf_f_52_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_53_pts : List Nat := [0, 4, 12, 32, 36, 44, 52, 60]
def rf_f_53_Z : List Nat := []
def rf_f_53_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_53 : LowU true 1229782938247303441 tabT 4 :=
  prove_lowU true false 1229782938247303441 tabT 72340168812593408 rf_f_53_pts rf_f_53_Z rf_f_53_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_54_pts : List Nat := [1, 5, 13, 33, 37, 45, 52, 60]
def rf_f_54_Z : List Nat := []
def rf_f_54_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_54 : LowU true 1229801702959424034 tabT 4 :=
  prove_lowU true false 1229801702959424034 tabT 72341268324221440 rf_f_54_pts rf_f_54_Z rf_f_54_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_55_pts : List Nat := [8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 40, 41, 48, 49, 56]
def rf_f_55_Z : List Nat := [2531623470532534818, 2459565876494606882, 2459565876208275729, 1302123111085380114, 2454780728874967569, 2459547111782486289, 217020518514230019, 3689348813882916864, 217020519272165424, 3674993371030683699, 3689292519746581299, 3674993371882992384, 1229782938533634594, 2387225703656530209, 229687085742687024, 1234568085866942754, 14355443711226624, 1229782938247303441, 1229801702959424034, 144680345676153346, 2459565875921944576, 217020518463700992, 2449995581255328256]
def rf_f_55_L : List Nat := [7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3]
def rf_f_55_mpts : List Nat := [256, 512, 65536, 131072, 1048576, 2097152, 16777216, 33554432, 268435456, 536870912, 1099511627776, 2199023255552, 281474976710656, 562949953421312, 72057594037927936]
def rf_f_55_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_55 : LowU true 3689348814741910323 tabT 7 :=
  prove_lowU_T true true 3689348814741910323 tabT 3616443496379985971 rf_f_55_pts rf_f_55_mpts rf_f_55_Z rf_f_55_L 6 rf_f_55_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_36⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_10⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_37⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_38⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_39⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_40⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_43⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_44⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_45⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_46⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_48⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_49⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_50⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_51⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_52⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_53⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_54⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_8⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_56_pts : List Nat := [3, 8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 40, 41, 48, 49, 56]
def rf_f_56_Z : List Nat := [3689348814741910323]
def rf_f_56_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_56 : LowU true 3689348814741910331 tabT 8 :=
  prove_lowU true true 3689348814741910331 tabT 3616443496379985971 rf_f_56_pts rf_f_56_Z rf_f_56_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, trivial⟩
    (by decide +kernel)
def rf_f_57_pts : List Nat := [7, 8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 40, 41, 48, 49, 56]
def rf_f_57_Z : List Nat := [3689348814741910323]
def rf_f_57_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_57 : LowU true 3689348814741910451 tabT 8 :=
  prove_lowU true true 3689348814741910451 tabT 3616443496379985971 rf_f_57_pts rf_f_57_Z rf_f_57_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, trivial⟩
    (by decide +kernel)
def rf_f_58_pts : List Nat := [8, 9, 15, 16, 17, 20, 21, 24, 25, 28, 29, 40, 41, 48, 49, 56]
def rf_f_58_Z : List Nat := [3689348814741910323]
def rf_f_58_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_58 : LowU true 3689348814741943091 tabT 8 :=
  prove_lowU true true 3689348814741943091 tabT 3616443496379985971 rf_f_58_pts rf_f_58_Z rf_f_58_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, trivial⟩
    (by decide +kernel)
def rf_f_59_pts : List Nat := [8, 9, 16, 17, 20, 21, 24, 25, 28, 29, 35, 40, 41, 48, 49, 56]
def rf_f_59_Z : List Nat := [3689348814741910323]
def rf_f_59_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_59 : LowU true 3689348849101648691 tabT 8 :=
  prove_lowU true true 3689348849101648691 tabT 3616443496379985971 rf_f_59_pts rf_f_59_Z rf_f_59_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, trivial⟩
    (by decide +kernel)
def rf_f_60_pts : List Nat := [34, 43, 59]
def rf_f_60_Z : List Nat := []
def rf_f_60_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_60 : LowU true 868082073854803968 tabT 4 :=
  prove_lowU true false 868082073854803968 tabT 291612508278489088 rf_f_60_pts rf_f_60_Z rf_f_60_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_61_pts : List Nat := [32, 33, 34, 43]
def rf_f_61_Z : List Nat := []
def rf_f_61_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_61 : LowU true 16557098926080 tabT 4 :=
  prove_lowU true false 16557098926080 tabT 7730941132800 rf_f_61_pts rf_f_61_Z rf_f_61_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_62_pts : List Nat := [32, 33, 34, 43, 57, 59]
def rf_f_62_Z : List Nat := [723401728212336640, 868082073854803968, 217020518463700992, 16557098926080]
def rf_f_62_L : List Nat := [4, 4, 4, 4]
def rf_f_62_mpts : List Nat := [4294967296, 8589934592, 17179869184, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_62_tr : List Nat := [577727394070153408, 576478415407554820, 290480483209284, 18302711074396320, 270529]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_62 : LowU true 1085102592318504960 tabT 6 :=
  prove_lowU_T true false 1085102592318504960 tabT 364517825781432320 rf_f_62_pts rf_f_62_mpts rf_f_62_Z rf_f_62_L 5 rf_f_62_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, trivial⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_63_pts : List Nat := [32, 33, 34, 43, 57, 59]
def rf_f_63_Z : List Nat := [1085102592318504960]
def rf_f_63_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_63 : LowU true 1085102592318507008 tabT 7 :=
  prove_lowU true false 1085102592318507008 tabT 364517825781434368 rf_f_63_pts rf_f_63_Z rf_f_63_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, trivial⟩
    (by decide +kernel)
def rf_f_64_pts : List Nat := [32, 33, 34, 43, 57, 59]
def rf_f_64_Z : List Nat := [1085102592318504960]
def rf_f_64_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_64 : LowU true 1085102592352059392 tabT 7 :=
  prove_lowU true false 1085102592352059392 tabT 364517825814986752 rf_f_64_pts rf_f_64_Z rf_f_64_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, trivial⟩
    (by decide +kernel)
def rf_f_65_pts : List Nat := [32, 33, 34, 43, 57, 59]
def rf_f_65_Z : List Nat := [1085102592318504960]
def rf_f_65_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_65 : LowU true 1085102592452722688 tabT 7 :=
  prove_lowU true false 1085102592452722688 tabT 364517825915650048 rf_f_65_pts rf_f_65_Z rf_f_65_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, trivial⟩
    (by decide +kernel)
def rf_f_66_pts : List Nat := [0, 2, 33, 43, 57, 59]
def rf_f_66_Z : List Nat := [723401728212336640]
def rf_f_66_L : List Nat := [4]
def rf_f_66_mpts : List Nat := [1, 4, 8589934592, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_66_tr : List Nat := [27021668111482881, 288142376570980, 28154369635922016, 658805378758606849, 9009604461854784, 9572554960416800, 4398650638371, 9009536270729217, 9853961217650720, 9572554960420898, 283708896714787, 648659118198882401, 648659118197835840, 140771856484416, 576605922198290433, 576601525233649664, 27021666492614656, 576605922206419200, 612634719225382912, 435407686879232, 9853961184100385, 9009467534487586, 9853961234415648, 18014467841458210, 576601528446752768, 27023797324484609, 576619117419692097, 576601524160169984, 4398583517185, 9009467534475265, 10135436211126304, 648522744958435362, 9009398831775745, 9009398815002658, 9007306629185570, 9290873791717409, 9009467534475296, 18014467782737952, 640509542844596289, 576603929341724672, 585608689659676896, 283708368242688, 9009398831775745, 576614719365058656, 594615925890615360, 9009468608092160, 594624719828160513, 594615922669389824, 422213547460608, 9009398815002660, 9009398815014945, 603484721426610273, 4434075713570, 9009604973301825, 630644686411137057, 9007302342346752, 9009398831775776, 576605922206679136, 145172050479168, 576610321318678529, 594620321789642816, 586171674441811968, 9009741900808256, 9009398831779874, 10416773698572320, 9291148157780032, 9009467534475296, 648958152620244993, 9007302334220352, 9009398815002658, 283743256449056, 576605922206416960, 594615925890615296, 621918999168419840, 9163434067888128, 576605926493392897, 576610321326671936, 576605922206419008, 9288781605898338, 9009673760014368, 18016598069739553, 9290873791582208, 9444874139074592, 9009398865199105, 9009398815010849, 18302471092961313, 576467349390235648, 9290941999351808, 9572348785197088, 9158932413165601, 281512558071809, 576601527381131360, 576601524160169984, 576610320252930112, 576467349389969408, 576601524159907904, 576601524160694272, 594624718762412096, 594479583814748352, 9290942511198209, 621498948170944544, 576605889516015649, 630644719689402624]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_66 : LowU true 723401728296551685 tabT 6 :=
  prove_lowU_T true false 723401728296551685 tabT 2816983234315520 rf_f_66_pts rf_f_66_mpts rf_f_66_Z rf_f_66_L 5 rf_f_66_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_19⟩, trivial⟩
    (by decide +kernel)
def rf_f_67_pts : List Nat := [2, 32, 33, 57]
def rf_f_67_Z : List Nat := [217020518463700992]
def rf_f_67_L : List Nat := [4]
def rf_f_67_mpts : List Nat := [4, 4294967296, 8589934592, 144115188075855872]
def rf_f_67_tr : List Nat := [27021668128260097, 288211096047715, 6597086949472, 639513381006620899, 576463089361354784, 140771856484480, 9572486257713153, 585608726124298272, 9009398848423936, 630508448957997088, 9009536253827072, 612641316295286816, 586453148915206307, 9570185724438656, 18016598069739552, 585470324536772736, 612630321170612256, 288072072169472, 585470184941551651, 9158932439113762, 18302645072693472, 10007961020143616, 576601527373144065, 140775077710016, 630644722901590017, 630657913828673536, 630644722909579456, 585608723415435264, 9009604462116928, 9009398848565280, 9009398848565280, 9009604973441056, 18300271549614304, 9288744561547264, 27024003482923040, 576601524160432128, 422246833195200, 18016598069751842, 9009604973303808, 9009398848552992, 9009398815006752, 9007302334218272, 9572348768419875, 9009536253952032, 9009536253952032, 9853823795462176, 18014467824680992, 576601527373010944, 27023797324492801, 630644720762093633, 576601524160432128, 9009604973436929, 18016598120071203, 9009536253827072, 9009398848552992, 422213538938912, 9009398815006752, 9572348768419874, 9726417835261984, 612630287901523969, 285976111351808, 27023797324492832, 576610320252930048, 9009535742117888, 9009398848552994, 9009536287518754, 283708896714784, 612630321179656290, 630644719688353920, 576614721520666624, 9851729411835939, 9572348801974306, 9009398848552992, 69298421794, 576467349910192163, 422246833717313, 9572348768419873, 576465220680155168, 18016598069747713, 9009604973303808, 9009398848552992, 9007302334218272, 9572348768419875, 9572348768419872, 640076502758719520, 9009535716954146, 9009398865338400, 27023797324488736, 27021667582607425, 9570252295768064, 9009536253952034, 585470288607715360, 630657881103929376, 576601527381133312, 18157575548438656, 9572348818626688, 9009398848552994, 9851624201791520, 9009467534475296, 9009398848552992, 576610286983708768, 422213555853312, 422213538938914, 9009398815010848, 9572348768419874, 576465150886936608, 9009398865330177, 9009398815006752, 9009398814998562, 143392]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_67 : LowU true 217020518665817100 tabT 6 :=
  prove_lowU_T true false 217020518665817100 tabT 72905317705059336 rf_f_67_pts rf_f_67_mpts rf_f_67_Z rf_f_67_L 5 rf_f_67_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_41⟩, trivial⟩
    (by decide +kernel)
def rf_f_68_pts : List Nat := [0, 1, 2, 43, 57, 59]
def rf_f_68_Z : List Nat := []
def rf_f_68_L : List Nat := []
def rf_f_68_mpts : List Nat := [1, 2, 4, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_68_tr : List Nat := [9009398287583424, 9853892514943011, 10135504913838114, 9291079966928932, 2337049550883, 9853823745134626, 2268296523809, 9291148686393376, 9291011297779747, 9150136303353892, 576610324547897344, 576601525233649664, 576601526308440064, 576601524160169984, 576601524160430080, 594615922669389952, 145169902993408, 576601526307391488, 576601526307391488, 612647914438920448, 576619117420218624, 10133134133692416, 9009673156038688, 9009398848552992, 9009398815002656, 9290942511185954, 10135367441317920, 9851624738652192, 9009536253952032, 9009398831775776, 9009398831783968, 9291011264225315, 2336999211044, 9572348768419876, 9009467534475296, 9009398848552992, 9572348768423968, 9572348768436257, 9009398815010816, 9290873791709218, 9288674768453664, 9009536270733345, 9009398882111520, 9009398815006752, 2199560257569, 9009398815006752, 9290873791578145, 10135436211130404, 9009398882111522, 594629116800682016, 630653519002863808, 594629117883713664, 630653519003125952, 594615922669389952, 648663516244346880, 151975278675968, 9009536253960224, 9009604436566049, 9009398848552992, 9009398815010848, 9853823745130530, 10135436194349088, 9851624755429408, 9009536253952032, 9572348768419872, 9009398815006752, 9009398848561184, 9853961184092196, 9572486240940066, 9291011230662690, 10135436160794656, 576462987297173538, 576601525234174016, 576601524160432128, 576601524160692224, 594615922669389952, 648663516244346880, 140771856484352, 576601527381133312, 576601526307391488, 576619117419956224, 576601524160169984, 576601528455137472, 576610323474680000, 9572348801845283, 9572554943635488, 9009467534483491, 9009398848552992, 9009398815002658, 603484755819905058, 612639120493117474, 576619120640919680, 594615922669389952, 612643515318405120, 648663520539838720, 147576158423040, 9009467534479392, 9009398865199137, 9009398815010848, 2199560257569, 9009467551252512, 9009673709682720, 9009604436561952, 9290873791709216, 9009398815002656, 9290873808490528, 10135298721841184, 9853892498165792, 9009398815006753, 9290942511185953, 9158932413165604, 576610321327196160, 576601525233649664, 648659118198884352, 576601527372744768, 576601524151519232, 576601527381133504, 630649118809393152, 9288709186783424, 9853892464611360, 9009536270741537, 9290873791709218, 10135367458095136, 576463057090383907, 576601524159907968, 576601524160692224, 612630321170483264, 576605922206418944, 576614683939702784, 576601526307391488, 576601524160169984, 576601524160956480, 594615922669389888, 594615922669912064, 594615922669389952, 612489583690516736, 576610320252930112, 576619117419694080, 630503983274002432, 576460786671552512, 576601527381133312, 9726417307175104, 603484587208869984, 612639117263634466, 576601525233911808, 612639119420164096, 9009536253952000, 9291148669616162, 621780423114096673, 585470394908016673, 9994561242660896, 657527779515959587, 576614683939831840, 612643515318929408, 9009604445341824, 9009398831779872, 9290873791578112, 9290873263751200, 9851624738652193, 576462951863681056, 630503982200522880, 658372274785093760, 9290873791713280, 9572348768288801, 622062074218031266, 9007199825297408, 9009535726006304, 9572417487904800, 9572348768432128, 9853823745130530, 10135436160794656, 9007199825297440, 9009536253960226, 9572348768419872, 9009536321060896, 9572486207242274, 9572486257709088, 9572486257713186, 10135436227911714, 576601529520359520, 594624719836154176, 576460786671552512, 576610320253454336, 648663517319137280, 666682318169049088, 9163329914275968, 603484724681386080, 576601526299140128, 576601525233911808, 612639119420164096, 9009398815006720, 9009398278131744, 657527882628866083, 9009467006517281, 9009398831779872, 9290873791713312, 9290873264291876, 9290873254838307, 9440476092563488, 657527781663578401, 9007234177171488, 9291011230670882, 9009536321069092, 9572348768419873, 9717484370403364, 576601528455923712, 149570097514688, 576601524159907968, 612630321170483264, 648663520539838720, 147644877899776, 9009467534475297, 9009398865199137, 9009398814867489, 9290873791709217, 2268279734308, 9009398831779872, 9009467534479392, 9009673692905504, 9291148686401569, 621499016940765217, 648659118198882336, 145170977261568, 630644719688353984, 576460786671552512, 140771856484608, 612630321178871936, 145169902995456, 145170976737280, 576601526307391488, 576601524160432128, 586734627616721152, 9009467551252480, 9290942511054881, 9009604436561952, 9007199808520224, 9007199791755297, 9290873791709217, 10417048593236002, 140738051047457, 630644719688353920, 576605922206418944, 576601526307391488, 576601489800431616, 140771856484416, 612630321178872000, 576605922206418944, 594620286356162560, 576601526307653696, 576601524160956480, 576610285893453824, 576601526307391488, 576601528455137344, 576601524160430080, 594615922669652096, 594620320715901184, 576601524160692224, 666673516707315712, 604190474219030528, 9290873791713280, 2268279734305, 9009398831779872, 10135573599752225, 160804129349668, 639513382080362723, 640355572612730912, 9163330451275811, 9009505132230688, 9290873800884256, 576605922206419136, 140771848095808, 9290873791709219, 9853892464607264, 594615888838264928, 9147936751487168, 10135298721712225, 9009467534475296, 594615888838131744, 594620320715900992, 9009398287435776, 9290873791709217, 576601527372877856, 576601527372744896, 576601524160432128, 630644719688353856, 576601527381920000, 576619116345950208, 576601524160956480, 576601524160432128, 576601489800169536, 594615922669389888, 612634723520612352, 594618327842826240, 585890200052566113, 9290942511056896, 9009604436561952, 594622589532504096, 9290873791713280, 9009673692909600, 576608087465656353, 9009604445866017, 9009398865330208, 576601527372877856, 594615922661001280, 9290942511056896, 9009467551252512, 9449203466125345, 576601526307915776, 630503982200522880, 576460787745294336, 149567949768704]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_68 : LowU true 1080880403244318735 tabT 6 :=
  prove_lowU_T true false 1080880403244318735 tabT 360295666772017160 rf_f_68_pts rf_f_68_mpts rf_f_68_Z rf_f_68_L 5 rf_f_68_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_69_pts : List Nat := [1, 2, 33, 34, 57]
def rf_f_69_Z : List Nat := [144680345676153346]
def rf_f_69_L : List Nat := [4]
def rf_f_69_mpts : List Nat := [2, 4, 8589934592, 17179869184, 144115188075855872]
def rf_f_69_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_69 : LowU true 434041037028460038 tabT 5 :=
  prove_lowU_T true false 434041037028460038 tabT 289925823182800384 rf_f_69_pts rf_f_69_mpts rf_f_69_Z rf_f_69_L 4 rf_f_69_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_7⟩, trivial⟩
    (by decide +kernel)
def rf_f_70_pts : List Nat := [1, 33, 43]
def rf_f_70_Z : List Nat := [11038065953290]
def rf_f_70_L : List Nat := [4]
def rf_f_70_mpts : List Nat := [2, 8589934592, 8796093022208]
def rf_f_70_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_70 : LowU true 361706383223360010 tabT 5 :=
  prove_lowU_T true false 361706383223360010 tabT 361697578540403208 rf_f_70_pts rf_f_70_mpts rf_f_70_Z rf_f_70_L 4 rf_f_70_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_71_pts : List Nat := [2, 34, 43]
def rf_f_71_Z : List Nat := []
def rf_f_71_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_71 : LowU true 13245679143948 tabT 4 :=
  prove_lowU true false 13245679143948 tabT 4432406252552 rf_f_71_pts rf_f_71_Z rf_f_71_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_72_pts : List Nat := [2, 34, 43, 59]
def rf_f_72_Z : List Nat := [13245679143948, 868082073854803968]
def rf_f_72_L : List Nat := [4, 4]
def rf_f_72_mpts : List Nat := [4, 17179869184, 8796093022208, 576460752303423488]
def rf_f_72_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_72 : LowU true 868082074056920076 tabT 5 :=
  prove_lowU_T true false 868082074056920076 tabT 291612508480605192 rf_f_72_pts rf_f_72_mpts rf_f_72_Z rf_f_72_L 4 rf_f_72_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_73_pts : List Nat := [2, 34, 43, 57]
def rf_f_73_Z : List Nat := [13245679143948]
def rf_f_73_L : List Nat := [4]
def rf_f_73_mpts : List Nat := [4, 17179869184, 8796093022208, 144115188075855872]
def rf_f_73_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_73 : LowU true 217030452773587980 tabT 5 :=
  prove_lowU_T true false 217030452773587980 tabT 72906451424840712 rf_f_73_pts rf_f_73_mpts rf_f_73_Z rf_f_73_L 4 rf_f_73_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, trivial⟩
    (by decide +kernel)
def rf_f_74_pts : List Nat := [0, 1, 34, 43, 59]
def rf_f_74_Z : List Nat := [868082073854803968]
def rf_f_74_L : List Nat := [4]
def rf_f_74_mpts : List Nat := [1, 2, 17179869184, 8796093022208, 576460752303423488]
def rf_f_74_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_74 : LowU true 868082073905332995 tabT 5 :=
  prove_lowU_T true false 868082073905332995 tabT 291612508329018112 rf_f_74_pts rf_f_74_mpts rf_f_74_Z rf_f_74_L 4 rf_f_74_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_75_pts : List Nat := [0, 1, 2, 32, 33, 34, 43]
def rf_f_75_Z : List Nat := [11038065953290, 13245679143948, 16557098926080]
def rf_f_75_L : List Nat := [4, 4, 4]
def rf_f_75_mpts : List Nat := [1, 2, 4, 4294967296, 8589934592, 17179869184, 8796093022208]
def rf_f_75_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_75 : LowU true 16557098929935 tabT 5 :=
  prove_lowU_T true false 16557098929935 tabT 7730941136648 rf_f_75_pts rf_f_75_mpts rf_f_75_Z rf_f_75_L 4 rf_f_75_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_76_pts : List Nat := [32, 33, 34, 43]
def rf_f_76_Z : List Nat := [16557098926080]
def rf_f_76_L : List Nat := [4]
def rf_f_76_mpts : List Nat := [4294967296, 8589934592, 17179869184, 8796093022208]
def rf_f_76_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_76 : LowU true 16557351567360 tabT 5 :=
  prove_lowU_T true false 16557351567360 tabT 7731193774080 rf_f_76_pts rf_f_76_mpts rf_f_76_Z rf_f_76_L 4 rf_f_76_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, trivial⟩
    (by decide +kernel)
def rf_f_77_pts : List Nat := [0, 1, 2, 57, 59]
def rf_f_77_Z : List Nat := []
def rf_f_77_L : List Nat := []
def rf_f_77_mpts : List Nat := [1, 2, 4, 144115188075855872, 576460752303423488]
def rf_f_77_tr : List Nat := [576603723184093376, 149571707602979, 9009398815006752, 9853823744999457, 9009467568037922, 576603791903293472, 9009398815006720, 9291079950139426, 9290873791709217, 621918995938934816, 576603860622522432, 149569593673763, 9009398814998562, 9853823744999457, 585890201101017122, 9572348768290816, 9853823745138720, 585470151118426145, 576608328462505984, 604186072464754722, 630506390603311168, 576614719373182976, 9710921064908800, 576601525233911808, 576614718299703360, 2147]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_77 : LowU true 1085086035219582735 tabT 5 :=
  prove_lowU_T true false 1085086035219582735 tabT 364510094840303368 rf_f_77_pts rf_f_77_mpts rf_f_77_Z rf_f_77_L 4 rf_f_77_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_78_pts : List Nat := [0, 2, 32, 34, 43, 57, 59]
def rf_f_78_Z : List Nat := []
def rf_f_78_L : List Nat := []
def rf_f_78_mpts : List Nat := [1, 4, 4294967296, 17179869184, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_78_tr : List Nat := [576621315370657920, 658238069404600610, 576601529520359424, 648659118198884352, 576601524159907904, 648659118197835840, 9710925360662848, 576623514393511936, 648676714680158464, 576605922206418944, 576601525233649664, 658809814377302400, 9009673759885632, 9009398865330208, 677230993526108194, 10414612802849024, 9009398814998564, 9572348768428066, 576626061309247522, 675680716582815776, 10133099765565504, 9009398831775780, 140772460464224, 9291217456218148, 576603758071513120, 140773534468196, 2474505293860, 576603689419145248, 10417048047847460, 10417048576475172, 8781856]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_78 : LowU true 721994332022049285 tabT 5 :=
  prove_lowU_T true false 721994332022049285 tabT 1409574074911232 rf_f_78_pts rf_f_78_mpts rf_f_78_Z rf_f_78_L 4 rf_f_78_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_79_pts : List Nat := [2, 34, 57]
def rf_f_79_Z : List Nat := []
def rf_f_79_L : List Nat := []
def rf_f_79_mpts : List Nat := [4, 17179869184, 144115188075855872]
def rf_f_79_tr : List Nat := [576462985695467584, 612630321178871936, 576610320252930048, 612630323326355584, 576601524160432128, 140771848230912, 576460786672076800, 576601524160432256, 612630321178871936, 621637520433612800, 612491782714431552, 576610320252930048, 576601526307915776, 576601526307391488, 576610320253454336, 576460786663299072, 576460786671552640, 576601524160432256, 612630321178871936, 621637520433612800, 612491782714431552, 576610320252930048, 576601526307391488, 576601524160432256, 576610320252930176, 576460786663299072, 612630286819133568, 576601524160432128, 612630321178871936, 621637520433612800, 576603723183827072, 622209269164410914, 576603860622247936, 585608726133082272, 151766972901376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_79 : LowU true 219553831959921420 tabT 5 :=
  prove_lowU_T true false 219553831959921420 tabT 75438626704196360 rf_f_79_pts rf_f_79_mpts rf_f_79_Z rf_f_79_L 4 rf_f_79_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_80_pts : List Nat := [0, 1, 2, 32, 33, 34, 57, 59]
def rf_f_80_Z : List Nat := []
def rf_f_80_L : List Nat := []
def rf_f_80_mpts : List Nat := [1, 2, 4, 4294967296, 8589934592, 17179869184, 144115188075855872, 576460752303423488]
def rf_f_80_tr : List Nat := [576462985696524480, 594615922669389952, 594642310948456448, 684696717752535424, 576601530602621056, 684692313255065600, 612489585839835200, 576601524160432512, 594624718762412096, 693695114471541120, 594644579766913280, 695124487657752996, 576601526299142272, 576601524160169984, 594646708994967808, 594633514855432192, 10564144235546688, 648663516244609024, 612639118345898048, 576605922206418944, 576627913512978432, 149574962907136, 9009467551256612, 10698248675131425, 585890201101017122, 10135367457966080, 10698248675270689, 585470151118426145, 576608534620936192, 604186072515086370, 648520998492448832, 576627913512978496, 9710921064908800, 576605923280423168, 576627912439236672, 2150]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_80 : LowU true 1080863975245086735 tabT 5 :=
  prove_lowU_T true false 1080863975245086735 tabT 360288004801036296 rf_f_80_pts rf_f_80_mpts rf_f_80_Z rf_f_80_L 4 rf_f_80_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_81_pts : List Nat := [0, 32, 43, 59]
def rf_f_81_Z : List Nat := []
def rf_f_81_L : List Nat := []
def rf_f_81_mpts : List Nat := [1, 4294967296, 8796093022208, 576460752303423488]
def rf_f_81_tr : List Nat := [576612519277107264, 621923397214931105, 576601489791911936, 612630321179396096, 576601524159907968, 612630321178871936, 9429446088460288, 576614718299965440, 612639117263505408, 576610320252930048, 576601526307391488, 621923396141189120, 576601526299133952, 576601524151519232, 612639117271894144, 576610320252930048, 9429446088460288, 576614718299965440, 612630323326353408, 576610320252930048, 576601526307391488, 10001194818734080, 576601524159907904, 612630321178871936, 585608723415173120, 576462985694951424, 576610320253192192, 576610285893191680, 594477592510203904, 576610320252930048, 576610320252930048, 576603723183687680, 576601490337040419, 140771856484416, 576601524160432128, 585608726133082240, 151766972901376]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_81 : LowU true 651061555542690057 tabT 5 :=
  prove_lowU_T true false 651061555542690057 tabT 74592002851277064 rf_f_81_pts rf_f_81_mpts rf_f_81_Z rf_f_81_L 4 rf_f_81_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_82_pts : List Nat := [0, 1, 32, 33, 59]
def rf_f_82_Z : List Nat := []
def rf_f_82_L : List Nat := []
def rf_f_82_mpts : List Nat := [1, 2, 4294967296, 8589934592, 576460752303423488]
def rf_f_82_tr : List Nat := [576462985695996032, 594615922669390080, 576619116345952256, 648518385004448000, 576601524160170240, 140771848235008, 648518385005496320, 576601524160956672, 594615922669389888, 657666317452576768, 648520579733923968, 576619116345952256, 576601525234698240, 576601525233649664, 648676676025190400, 576460786663303168, 648518385004448000, 576601524160956672, 594615922669389888, 657666317452576768, 658809775186921728, 576603998061201408, 576601527985899808, 630657913828034560, 586734623321491684, 10135573071923200, 9009604973428768, 9009398865338400, 576601524160954402, 630644719688353856, 576605923280160768, 576601527381133312, 576463264868730944, 594615923743131712, 576619081986476032, 576601525233649664, 576601524160169984, 9009673155905792, 9572486207373344, 657527882628857888, 576603723184359680, 604753424709322788, 10133099765565440, 9009398882107428, 140772460464164, 9009673759883300, 594622485975007264, 2473909553252, 9009398882123812, 576603998061199396, 10135573062893568, 603484549694881824]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_82 : LowU true 868072139797562115 tabT 5 :=
  prove_lowU_T true false 868072139797562115 tabT 291611374609236736 rf_f_82_pts rf_f_82_mpts rf_f_82_Z rf_f_82_L 4 rf_f_82_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_83_pts : List Nat := [0, 2, 32, 34, 57, 59]
def rf_f_83_Z : List Nat := []
def rf_f_83_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_83 : LowU true 723396209347790085 tabT 4 :=
  prove_lowU true false 723396209347790085 tabT 2820247493674240 rf_f_83_pts rf_f_83_Z rf_f_83_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_84_pts : List Nat := [0, 1, 32, 33, 43, 59]
def rf_f_84_Z : List Nat := []
def rf_f_84_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_84 : LowU true 865548760611228675 tabT 4 :=
  prove_lowU true false 865548760611228675 tabT 289079199329881088 rf_f_84_pts rf_f_84_Z rf_f_84_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_85_pts : List Nat := [0, 1, 2, 32, 33, 34, 43, 57, 59]
def rf_f_85_Z : List Nat := [1085102592318507008, 1085102592352059392, 1085102592452722688, 1085102592318504960, 723401728296551685, 217020518665817100, 1080880403244318735, 723401728380766730, 434041037028460038, 361706383223360010, 868082074056920076, 217030452773587980, 217020518514230019, 868082073905332995, 16557098929935, 16557351567360, 1085086035219582735, 721994332022049285, 219553831959921420, 1080863975245086735, 651061555542690057, 868072139797562115, 723396209347790085, 865548760611228675]
def rf_f_85_L : List Nat := [7, 7, 7, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4]
def rf_f_85_mpts : List Nat := [1, 2, 4, 4294967296, 8589934592, 17179869184, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_85_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_85 : LowU true 1085102592571150095 tabT 7 :=
  prove_lowU_T true false 1085102592571150095 tabT 364517826034077448 rf_f_85_pts rf_f_85_mpts rf_f_85_Z rf_f_85_L 6 rf_f_85_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_63⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_64⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_65⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_62⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_66⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_67⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_68⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_20⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_69⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_70⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_73⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_42⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_74⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_76⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_77⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_78⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_79⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_80⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_81⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_82⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_83⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_84⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_86_pts : List Nat := [0, 1, 2, 12, 32, 33, 34, 43, 57, 59]
def rf_f_86_Z : List Nat := [1085102592571150095]
def rf_f_86_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_86 : LowU true 1085102592571154191 tabT 8 :=
  prove_lowU true false 1085102592571154191 tabT 364517826034077448 rf_f_86_pts rf_f_86_Z rf_f_86_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_85⟩, trivial⟩
    (by decide +kernel)
def rf_f_87_pts : List Nat := [0, 1, 2, 13, 32, 33, 34, 43, 57, 59]
def rf_f_87_Z : List Nat := [1085102592571150095]
def rf_f_87_L : List Nat := [7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_87 : LowU true 1085102592571158287 tabT 8 :=
  prove_lowU true false 1085102592571158287 tabT 364517826034077448 rf_f_87_pts rf_f_87_Z rf_f_87_L 7
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_85⟩, trivial⟩
    (by decide +kernel)
def rf_f_88_pts : List Nat := [35, 42]
def rf_f_88_Z : List Nat := []
def rf_f_88_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_88 : LowU true 225176545394688 tabT 4 :=
  prove_lowU true true 225176545394688 tabT 220744139145216 rf_f_88_pts rf_f_88_Z rf_f_88_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_89_pts : List Nat := [14, 43, 46, 47]
def rf_f_89_Z : List Nat := []
def rf_f_89_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_89 : LowU true 224300372118528 tabT 3 :=
  prove_lowU true false 224300372118528 tabT 4398046546944 rf_f_89_pts rf_f_89_Z rf_f_89_L 2
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_90_pts : List Nat := [3, 7, 10, 11, 15, 35, 42]
def rf_f_90_Z : List Nat := [13245679143948, 225176545394688, 224300372118528]
def rf_f_90_L : List Nat := [4, 4, 3]
def rf_f_90_mpts : List Nat := [8, 128, 1024, 2048, 32768, 34359738368, 4398046511104]
def rf_f_90_tr : List Nat := [45036136414449666, 18306868619518083, 18311404088590338, 10430036047187969, 585470291812165664, 9717553107447845, 27024176355352800, 27303177993060453, 36600648317272165, 18311404130150400, 63331940183572545, 594483983958409445, 576623514385002498, 45599083666477057, 54331611189352448, 613483511080812609, 54043333596676099, 54617209360875585, 27021701917718528, 54615080641239040, 612496490560098306, 576474050596306945, 18445511220795713]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_90 : LowU true 225176545447116 tabT 6 :=
  prove_lowU_T true true 225176545447116 tabT 220744139161668 rf_f_90_pts rf_f_90_mpts rf_f_90_Z rf_f_90_L 5 rf_f_90_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_91_pts : List Nat := [3, 7, 10, 11, 15, 18, 35, 42]
def rf_f_91_Z : List Nat := [225176545447116]
def rf_f_91_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_91 : LowU true 225176545709260 tabT 7 :=
  prove_lowU true true 225176545709260 tabT 220744139161668 rf_f_91_pts rf_f_91_Z rf_f_91_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, trivial⟩
    (by decide +kernel)
def rf_f_92_pts : List Nat := [3, 7, 10, 11, 15, 22, 35, 42]
def rf_f_92_Z : List Nat := [225176545447116]
def rf_f_92_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_92 : LowU true 225176549641420 tabT 7 :=
  prove_lowU true true 225176549641420 tabT 220744139161668 rf_f_92_pts rf_f_92_Z rf_f_92_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, trivial⟩
    (by decide +kernel)
def rf_f_93_pts : List Nat := [3, 7, 10, 11, 15, 30, 35, 42]
def rf_f_93_Z : List Nat := [225176545447116]
def rf_f_93_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_93 : LowU true 225177619188940 tabT 7 :=
  prove_lowU true true 225177619188940 tabT 220744139161668 rf_f_93_pts rf_f_93_Z rf_f_93_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, trivial⟩
    (by decide +kernel)
def rf_f_94_pts : List Nat := [2, 34, 43, 54, 55, 62, 63]
def rf_f_94_Z : List Nat := [13245679143948]
def rf_f_94_L : List Nat := [4]
def rf_f_94_mpts : List Nat := [4, 17179869184, 8796093022208, 18014398509481984, 36028797018963968, 4611686018427387904, 9223372036854775808]
def rf_f_94_tr : List Nat := [585468021368571968, 9851661254393921, 9290873791582308, 9290942511190048, 9009467534479394, 576467555556786275, 9009467534483457, 612630324391852064, 666673516707317824, 27021706212540417, 612634686467872960, 576610320252930048, 156233738750080, 27303072758104098, 9007305563832385, 288072583479329, 576601524160692320, 576601525233649792, 576465254502893568, 594615922669389888, 435440972728320, 612496146418106464, 140771856484352, 630649117726742592, 576601525233649664, 630510544927590400, 576601526299394049, 576601525233649664, 630510544927590400, 594615924808876033, 9851661237356544, 27023797341257761, 422214159571200, 9009467022639203, 9009536270729249, 630506320281337888, 576605922198296832, 594620320715900992, 630510544927590528, 576601526299394049, 9851662311098432, 422214126149664, 576467624276263012, 9009398815006721, 9291011230662690, 18436647481915488, 9288744050098176, 27868290974089248, 576601524160694272, 9009535742115905, 27303073277939744, 9009398831775745, 9009398815002656, 576467555556786275, 9009398815006721, 9007269601607712, 9290873791709217, 576467556068622371, 9570252287782913, 9009398814998560, 576467555556786275, 9290873791717377, 435444185704480, 648525287033667680, 594620320707903489, 576601524160432128, 576465258823813184, 18454309461301249, 622209233210841088, 9572554977189888, 9009398303162468, 9572486257713152, 9572348256583744, 630653481958637602, 576605887847205056, 18436612073457920, 9007267974610945, 9009398303162464, 612491785389875234, 422248981727488, 576601524160430180, 10417117329361056, 9007307703058466, 34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_94 : LowU true 13889114499723561996 tabT 6 :=
  prove_lowU_T true false 13889114499723561996 tabT 4435640060936 rf_f_94_pts rf_f_94_mpts rf_f_94_Z rf_f_94_L 5 rf_f_94_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, trivial⟩
    (by decide +kernel)
def rf_f_95_pts : List Nat := [2, 6, 14, 54, 55, 59, 62, 63]
def rf_f_95_Z : List Nat := []
def rf_f_95_L : List Nat := []
def rf_f_95_mpts : List Nat := [4, 64, 16384, 18014398509481984, 36028797018963968, 576460752303423488, 4611686018427387904, 9223372036854775808]
def rf_f_95_tr : List Nat := [9009398287849728, 9009398881976354, 9572348768428064, 9572348768419877, 9009536304283680, 9572348801974304, 10135573062885408, 9853823745151012, 9009742412394530, 9572554960404512, 9572348768419872, 9572348801990688, 9572692449706016, 9009742445948962, 9572554960404517, 9009536253960227, 585470151118422049, 594637912901943328, 576614720446924800, 576605927575128064, 576601526308177920, 612656711606994944, 594615928038099264, 587016098298202112, 9572554926870528, 9009536253960227, 9009398831775778, 9009398815010850, 9572554960416802, 9009467534483488, 576463329820803104, 666682316022089856, 612652311412738048, 140775078234304, 594615922669390016, 576610323474155520, 576601525233649664, 576614683939702784, 576601525233649664, 576601524160432320, 594615922669389888, 576610323474155520, 576601525233649664, 9007238505302016, 9572348852305957, 9290873808486433, 10416773748899875, 9853823745142816, 9290873791709218, 9158932396380192, 576623518687954944, 576601525233649664, 576623514392461312, 666673516707317952, 140775077710016, 594615922669390080, 576610323474155520, 576601525233649664, 576460786671552512, 576614718300489728, 576601524160169984, 576601524160170112, 630644719688353920, 140771856484416, 612630321178872000, 576605922206418944, 576460786671552512, 576601524160694272, 576601524159907968, 143177038170176, 9009741875511332, 9009398831775776, 9009398815010852, 10416979856982049, 9009467534475296, 10133099698585632, 9009467534475296, 9009398898888736, 9853823745134624, 9290873791709217, 9009536253956128, 10417048593236001, 9009604973428768, 9009398848565280, 9009467534479392, 576614718291200162, 666695506939873600, 140771856746496, 576601527381133568, 576601524160694592, 576614718300751872, 576601524160432384, 666673522076027072, 630644719688353856, 9009742412253477, 9853961234415653, 10135642369556514, 10416979856982049, 9572555010736160, 576462986223435810, 576601525234698240, 576601524160432320, 594637912901945664, 612647913364916224, 587016103667959936, 10414574675312640, 9009467534475296, 9009398865338400, 9853823745134624, 9290873791709218, 2199560257568, 9290873791709220, 9009742445936672, 9009398831775776, 9009398815006755, 9572623679889442, 9009398815019008, 10416911137505313, 9009467534475296, 9009398898896928, 9009536253956128, 9009398881976354, 9572348768423968, 9290873791709219, 9009536304283680, 9009536270733344, 9009467534475296, 9009398898896928, 10135436194361381, 576605922198177824, 648518380710266880, 576605922206418944, 630644720762095616, 576601524160432128, 576601524160954368, 612647913364916288, 576605922206418944, 576610320252930048, 630657915975370752, 576601524160170112, 659091250733123904, 576604066780678144, 9290873263884576, 9009467534475299, 9009467534475296, 576623514392461348, 666673516707317824, 594615922669389888, 585890198928230753, 594477453998950400, 576605923280160768, 603623121924917248, 576462985695205440, 594629116809185344, 10135298721857536, 9290873808498720, 9007199825301536, 9009398815010849, 9009536321060897, 9290873808486433, 576632276663533600, 153965997852672, 594615928038098944, 594637912901945344, 576610320252930048, 576605924353902592, 612630323326355456, 9007234193295360, 10133099698602020, 9291079950139424, 9009467534475296, 9290873842040865, 9009536354619424, 9290873808486432, 9172126008225824, 585470534528161824, 576601525225394208, 576601525233649920, 648659119271577600, 9009398815014912, 9009398815002659, 585470151135199265, 9150136313053221, 585470461446609253, 10276036269178915, 576601529529927680, 612630322252613760, 594637912903256064, 676252462008502272, 10135298721857536, 9853961234423840, 9572692399366176, 9150136370470946, 576623514392463680, 576601525234960384, 576601525225261056, 630644719688616064, 612630321178871872, 594624718754023552, 576605925427644416, 612634719225382912, 10135298193369088, 10135436244680740, 9572348768436258, 10557511254024226, 576601525225261056, 576601524160956608, 594615922669389952, 576605922206943232, 576601527381133312, 576601528446486528, 648659118198097920, 612630321178871936, 576623516540471488, 576601525233649664, 612643515318405120, 576601525234436224, 160632859527168, 10417048576458788, 9009536337838112, 9713086323888161, 158364042529024, 594615922669390080, 576610323474155520, 612630322252613632, 576460786671552512, 576605922207729664, 594615925890615296, 576610320252930048, 576605926501386368, 10417117295806625, 9009742496268320, 10276036210196516, 576601525225261056, 576601524160956672, 594615922669389952, 576605922206943232, 576601528454875136, 576601528446486528, 612630321179133952, 594615922669389888, 576623515466205184, 576601525233649664, 648518380709480448, 576605922206418944, 576601525233649856, 576601524161218560, 576601524160954368, 594629116808923200, 576605922206418944, 594624718762412032]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_95 : LowU true 14757170078986325196 tabT 6 :=
  prove_lowU_T true false 14757170078986325196 tabT 291608075872275592 rf_f_95_pts rf_f_95_mpts rf_f_95_Z rf_f_95_L 5 rf_f_95_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_96_pts : List Nat := [10, 18, 22, 26, 30, 35, 51]
def rf_f_96_Z : List Nat := []
def rf_f_96_L : List Nat := []
def rf_f_96_mpts : List Nat := [1024, 262144, 4194304, 67108864, 1073741824, 34359738368, 2251799813685248]
def rf_f_96_tr : List Nat := [576605888375163008, 576623514393774080, 576610320252930048, 594615925890615360, 162762089039872, 9572348785197090, 9009467534479392, 9009742412402720, 9009398814998560, 9431611356880933, 675823927880194401, 9453670257262626, 585470397055641632, 9994561276743714, 675823859160721762, 142937090555939, 9572348785197090, 675542487263219744, 165270886940704, 9290873875595297, 151733141647392, 10416773782442016, 9009742412402720, 9572348785066018, 9009604973432864, 10416773698551841, 9009467534487586, 10698248692039714, 9009811131879456, 9009398814998565, 594615888846913573, 576623514392463488, 140771856484672, 612630322252613760, 576605922206681088, 576610325621639168, 594615923743131712, 576627912440547328, 576601530602359168, 140777225193472, 666673516707577890, 576601524161218560, 576605922206943232, 576601525233649856, 9572348241119232, 9009467534479392, 9290873842040865, 9009467534483488, 585470494715805728, 594615924808618020, 666673516707579904, 576601524161218560, 9451436320491520, 576605888408852512, 576601525233647616, 576601529528617280, 666673516707317760, 594477419134582820, 666673522076026880, 576601524159907840, 9431611306412032, 666673516707577889, 576601524161218560, 9732911297202176, 676949896506509664, 165270886940709, 9009398848557088, 2199560278048, 9150136387239968, 9851659081615712, 9009398815019040, 585470494178934816, 9572348785197056, 10416773782437920, 676949552909125984, 9290873254838272, 585470151118422053, 2199577042944, 9009398814998562, 9009536253956128, 9290873825263648, 9009467534479392, 9009742412382240, 9009398815002624, 9572348852305952, 9009536253952032, 10416773715329057, 10416773698551840, 9009398865199136, 9009467534475296, 10698248675262501, 9009467534479392, 9009398814998561, 9009466997604389, 9290873791709216, 9009398815002656, 9290873808486433, 9009398815002656, 9009398815019040, 9009398898884645, 9009742412406816, 9009398898884646, 9717484387172384, 576605922207205376, 140772930226304, 576605922206943232, 576601525233649728, 666673522076026880, 576623514393774080, 576605922206943552, 576601525233649728, 587016103666911232, 10135367508434944, 9851624721874977, 9009398814998560, 9009398882107425, 9009467534491680, 9009398831775779, 2199644143648, 9009398814998561, 9009467534479393, 9290942527963168, 9009742412386340, 10135642319224864, 9009398882107429, 10135367458111520, 9009398831775777, 9713086340661285, 576610320252930176, 594615924816873536, 576605924345513984, 576605922206943232, 576601525233649728, 594620326084610048, 576610321326669824, 576610320253192192, 576601525233649728, 594615923744442368, 576601524161218560, 576601526299003200, 576605922206681088, 576601529528616960, 576610320252928000, 576601525233649728, 594615922669390144, 10135367441189029, 9009742412398625, 9009536270729253, 9290942578294817, 9009467534479396, 585470494715826208, 576601528455397408, 576610285893453824, 576601526307391488, 666673516707317824, 140772930226240, 612630321178871936, 576605922206681088, 576601524159907904, 594615924817135936, 576605922206681088, 666673522076027200, 612652311411427328, 9291011230533797, 10416773782442018, 9572692432912416, 9572348785197090, 9007199825301537, 9009536253972512, 9290873825263653, 585470494715805728, 612639117271892000, 576605922206681088, 576610285893191744, 594615924816873472, 576605922206681088, 594642310948456448, 612630321170483264, 576610321326671872, 576623514392463360, 576601525233649728, 576601525225261056, 576627912439236608, 594615922660999168, 576605922206943232, 576623514392463360, 576601525225261056, 576610320253192192, 666673516707318080, 9291010702202880, 2199593816098, 9009398814998562, 9009536253956128, 9290873892372512, 9572417504677920, 9009742412382240, 9009398815006720, 9572348785197088, 9009536253952032, 9290873825263649, 10416773698551840, 9290873825263648, 9572417504682016, 9290873791578112, 9009467534483488, 9713086340661280, 576605922206943232, 576601526299002944, 666673516707317824, 594620320715901056, 612489584764258304, 576610320252930112, 594615923743131712, 666673516707317760, 576605922206681152, 576601529529927680, 576605887846680576, 684687916290541568, 576623519761172480, 9007238555896128, 9009467534495781, 9572692365824032, 10698248725610534, 10416773782437920, 576601527372879904, 594633514855696576, 576627912439236608, 612489589059225600, 576605922206418944, 666673516707317824, 576601489800169472, 594615923743131776, 576601529528616960, 9570185287829504, 9009673726459936, 9853823829016613, 9009398831775777, 10276036294082597, 594615924817397760, 684687921659250880, 576627912440547328, 623330773709096960, 9572348768428032, 9009811131883553, 2337099878432, 9009398831775776, 9009467534495776, 10698248675262502, 576601526299138080, 576610320253192320, 576460792040261632, 576610320253192192, 576601524159907904, 594475185181034816, 576605922206418944, 576601529528617088, 147782318426112, 9009398848421920, 9009467534475296, 9572348768419874, 9009467534479392, 9009398814998561, 9009398848421926, 9009467534475296, 10698248675262498, 9291286108573728, 9009398278135841, 2199593812005, 10698248692039712, 9290942511190048, 9009398815006753, 9009398278127653, 9290873825263649, 9009467534487584, 9009742412382240, 9290873791578146, 9290873892392992, 585470563435282464, 576614721520664610, 576627918881425472, 684709905449355264, 576604066772289536, 585608729404377440, 594622519739836544, 162764773394534, 9290873791709218, 594477350373031968, 576605922206418944, 9007233622870400, 9291011230683173, 9009742412390433, 9009398848421920, 9007199791747104, 576619082524524576, 594620325011916800, 594475190549743872, 576605922206418944, 576601524159908224, 9572486207244320, 9291011264221216, 9009467534475264, 10416773715329058, 675821459431641125, 9172126544298018, 585470260656875552, 9290873791717376, 9290942527963174, 9290873264824354, 9290942511185957, 9431610743201825, 576605927575126048, 576610321326934080, 9009467534475264, 10416773715329058, 594624718762412160, 594615922669912064, 576605922206419072, 576605927575128064, 594615888309651520, 576605924353902912, 612634719225382912, 594637918271963136, 8390656]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_96 : LowU true 9838263504833102916 tabT 6 :=
  prove_lowU_T true true 9838263504833102916 tabT 9836011669514371140 rf_f_96_pts rf_f_96_mpts rf_f_96_Z rf_f_96_L 5 rf_f_96_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_97_pts : List Nat := [10, 19, 23, 27, 31, 42, 51]
def rf_f_97_Z : List Nat := []
def rf_f_97_L : List Nat := []
def rf_f_97_mpts : List Nat := [1024, 524288, 8388608, 134217728, 2147483648, 4398046511104, 2251799813685248]
def rf_f_97_tr : List Nat := [9288674240518208, 9009467534483488, 9009398831775779, 9009398915661862, 10698248675262496, 9009742412402721, 9290873875595301, 9290873842049061, 9009467534483488, 10698248775925797, 9009398815019040, 9007235242024992, 594615924816873536, 576605922207205376, 576627912440547328, 576601524159907840, 9290873825134976, 9009467534483488, 9009811131858977, 9009398814998566, 10302562028879904, 585470260656871456, 9431611323584548, 694401138904144289, 9739543297261603, 585470329393133600, 9713086317072419, 9290873825134624, 9009467534483488, 9150136313315366, 10698248691911078, 9009604973432864, 594615924808482848, 576605922206943232, 576627912438974528, 576601524159908224, 612634725667833856, 666673522076026880, 612652311411427328, 576605922206681088, 684687921659250752, 576627912440547328, 576627912438974464, 9009535725600805, 9290873825263649, 10698248675266592, 9009398815023136, 576463364180541472, 594615923743131776, 576614718299703296, 594615924816873536, 684687915216799744, 9288710747981824, 9009467534344224, 9009811131883552, 9009398814998560, 145172587350182, 9290873808486434, 10698248775925792, 9009398814998560, 630655714805571616, 10698248675266560, 9009398815023136, 576617295808430112, 9009604445079776, 9009811131883552, 9009398814998560, 693695115109075110, 684690114241784192, 684687915217059878, 576601489800169472, 587297573811784064, 576614718291183616, 576601530602358848, 684547177728444416, 576460786663294976, 576627912438974528, 585608724052183424, 576605922198186368, 576601524161480832, 9009467567900672, 9009398831779840, 9572348785197088, 9009536253952032, 9290873808486433, 10698248675262496, 9009536270598176, 9009742412382240, 9572348768419874, 9009467534479392, 9009398814998565, 9290941974315046, 9290873791709216, 9009398815019040, 9290873808486437, 9009398815002656, 9288674768478240, 9009398814998561, 9009398831775777, 9009467534479392, 9009398831775777, 9009398915661856, 9009742412402720, 10698248759148576, 9009742412406816, 603484961944764448, 576610320244539426, 594615923743131712, 576605922207205376, 576601525233649792, 576614724741892096, 594615924816873536, 576623514393774080, 666673522076027200, 594615923743131776, 576601524160169984, 156508618229760, 9291148686409762, 9290941974315040, 9290873791709216, 9009398815014944, 9853823761907748, 9009398815002656, 9288674768478240, 9009398814998561, 9009398831779873, 10135367458099232, 9009398898884641, 10416773799215136, 9009398815014947, 9291148686397476, 10416773698555936, 612491920681361440, 594615924817659904, 576605922206943232, 594637913975949632, 576623514392725504, 576623520834914304, 152111643887936, 10135367508430883, 9009742412402720, 9009467534483489, 9291148686397476, 10416773698555936, 612491989400838176, 594615922669390080, 576610321328245120, 594615923743131712, 576627912440285184, 684687915216800128, 9572554398914688, 9009742429167649, 10417048576458789, 9009467534483490, 10416911154286626, 9994561334149152, 576610322400413888, 594615923743131712, 576605923271772160, 576605922206943232, 576601525233649728, 594620327158351872, 594620320715898880, 576601526307653632, 594615888309651456, 576601524160169984, 576601524160167936, 666673522076026944, 576605922206416896, 576601525233649792, 576601530602358784, 576601524160167936, 684687917364283456, 576623514392463360, 9572417521322213, 9288674768461857, 9009398814998561, 9009605006983201, 9009467534495776, 9009536270733345, 2199660920864, 9009398815002657, 9009536253956128, 9290873825263648, 9009467534483488, 9009811131858976, 9009467534483488, 10416911154286626, 9713086357438496, 576605922206943424, 594620326085920832, 666673516707579904, 576601524159908160, 576601524160167936, 576601529528617024, 612652311412738368, 9570149778589990, 9009604973428769, 9009398848552993, 9009467534483488, 9009398831775777, 9288674869116960, 9009398814998561, 9009398848557089, 10135711072264224, 9009398898884643, 9291011331325989, 9009535717081120, 9290873825263648, 9009467534487584, 9009811131858976, 9009398815006720, 9291148703178786, 9009398815019040, 10135711072280608, 9009398898884643, 9431611380727846, 594629118956931264, 594615923744180224, 576601524161480704, 576601526299003264, 576605922206681088, 576601530602358784, 576610320252928000, 576601525233649728, 594615922669390208, 9288674801879142, 9009398814998561, 9290873825263649, 9009467534483488, 9009398831775777, 9007199892406304, 9572348785197089, 9009604973428768, 9009467534475297, 9009398814998561, 10135436261457952, 9009811131883552, 9009467534479395, 585470563435307040, 630653517929644068, 576623514393249856, 684687921659251072, 594642310948456448, 9570149778589862, 9009604973428769, 9009398848552993, 9009467534483488, 9009398831775777, 9007199892406304, 9572348801974305, 9009398815002656, 9009536253952033, 9009398814998561, 9291011331325984, 9009398915661862, 9007199825322017, 9009398815002656, 10698248692039718, 585470563435282464, 612643518540152865, 576601526307391552, 576601525225261056, 576623514392725504, 594615922660999168, 576605922206943232, 576627912438974464, 576601525225261056, 576610320253192192, 684687915216800128, 2336471017536, 9009398815002657, 9009536253956128, 9290873825263649, 9009467534479392, 2611877117984, 9009398815002657, 9853961184088096, 9290873875595296, 9572417504698400, 9572761085280293, 9009398278127650, 9290873875595297, 9572417504677920, 9009811131858976, 9009467534475264, 9853823761907746, 9009398815002656, 2336999235616, 2199577034784, 9009398831775781, 612491920681361440, 576605924354689216, 576601524161481088, 576601525225261056, 576623514392987648, 684687921660823552, 576612862865311744, 576605922206941216, 612630321179134080, 145169903257600, 594615922669389952, 576601526307651621, 576601524160432128, 612639118345898048, 576605922206681088, 603623124709673120, 684698910333495360, 9009398815006720, 9009398898884641, 594615922669389888, 140771857795072, 9009467567898658, 9009467534483488, 9853823761907745, 9009536253956128, 9009398814998560, 9009536270598144, 9572417487896608, 9290873791709217, 9009467601588257, 9009398814998561, 9290942544748577, 9009398915661858, 9009398815006720, 9009398898884641, 612639121558604192, 648663517319137536, 576605887848253440, 666673517781059584, 585608723414648832, 9853961217650688, 2268313296929, 9572348785197088, 10698660992127008, 9735144681922598, 585470397005314080, 10557511213649954, 9009501894236581, 594620321781254272, 140774004230208, 9572348785197088, 612492161199509536, 666677916902099136, 140771856746816]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_97 : LowU true 9838188447129945156 tabT 6 :=
  prove_lowU_T true true 9838188447129945156 tabT 9835932246979133508 rf_f_97_pts rf_f_97_mpts rf_f_97_Z rf_f_97_L 5 rf_f_97_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_98_pts : List Nat := [6, 14, 34, 43, 59]
def rf_f_98_Z : List Nat := [868082073854803968]
def rf_f_98_L : List Nat := [4]
def rf_f_98_mpts : List Nat := [64, 16384, 17179869184, 8796093022208, 576460752303423488]
def rf_f_98_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_98 : LowU true 868082077088661696 tabT 5 :=
  prove_lowU_T true false 868082077088661696 tabT 291612511512330368 rf_f_98_pts rf_f_98_mpts rf_f_98_Z rf_f_98_L 4 rf_f_98_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, trivial⟩
    (by decide +kernel)
def rf_f_99_pts : List Nat := [34, 38, 39, 43, 46, 47]
def rf_f_99_Z : List Nat := [225176545394688]
def rf_f_99_L : List Nat := [4]
def rf_f_99_mpts : List Nat := [17179869184, 274877906944, 549755813888, 8796093022208, 70368744177664, 140737488355328]
def rf_f_99_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_99 : LowU true 225179981316096 tabT 5 :=
  prove_lowU_T true false 225179981316096 tabT 4435842170880 rf_f_99_pts rf_f_99_mpts rf_f_99_Z rf_f_99_L 4 rf_f_99_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, trivial⟩
    (by decide +kernel)
def rf_f_100_pts : List Nat := [35, 42, 50, 51, 58]
def rf_f_100_Z : List Nat := [868082073854803968, 225176545394688]
def rf_f_100_L : List Nat := [4, 4]
def rf_f_100_mpts : List Nat := [34359738368, 4398046511104, 1125899906842624, 2251799813685248, 288230376151711744]
def rf_f_100_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_100 : LowU true 14757395255531667456 tabT 5 :=
  prove_lowU_T true true 14757395255531667456 tabT 14465782747253178368 rf_f_100_pts rf_f_100_mpts rf_f_100_Z rf_f_100_L 4 rf_f_100_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_60⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_101_pts : List Nat := [14, 43, 46, 47, 54, 55]
def rf_f_101_Z : List Nat := [224300372118528]
def rf_f_101_L : List Nat := [3]
def rf_f_101_mpts : List Nat := [16384, 8796093022208, 70368744177664, 140737488355328, 18014398509481984, 36028797018963968]
def rf_f_101_tr : List Nat := [27162336343496768, 594622519740082176, 603908998705449058, 576621385163606016, 27303175845316704, 27021701942607969, 585890204296937568, 165030905645056]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_101 : LowU true 57645195634461696 tabT 5 :=
  prove_lowU_T true false 57645195634461696 tabT 3382097780444160 rf_f_101_pts rf_f_101_mpts rf_f_101_Z rf_f_101_L 4 rf_f_101_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩
    (by decide +kernel)
def rf_f_102_pts : List Nat := [2, 6, 34, 38, 39, 59, 62, 63]
def rf_f_102_Z : List Nat := []
def rf_f_102_L : List Nat := []
def rf_f_102_mpts : List Nat := [4, 64, 17179869184, 274877906944, 549755813888, 576460752303423488, 4611686018427387904, 9223372036854775808]
def rf_f_102_tr : List Nat := [576621315370657920, 658809815451044130, 9009536320932160, 9009398865330208, 9009398815019044, 648683273723183139, 9572691838241124, 9572348768428064, 9009398898884642, 658090695143325728, 576630111463417984, 605316374662744482, 576604135500171264, 585608729405425764, 594640111925352448, 693976596427573537, 9570304]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_102 : LowU true 14699750063333179596 tabT 5 :=
  prove_lowU_T true false 14699750063333179596 tabT 288230413934002312 rf_f_102_pts rf_f_102_mpts rf_f_102_Z rf_f_102_L 4 rf_f_102_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_103_pts : List Nat := [14, 34, 38, 39, 54, 55]
def rf_f_103_Z : List Nat := []
def rf_f_103_L : List Nat := []
def rf_f_103_mpts : List Nat := [16384, 17179869184, 274877906944, 549755813888, 18014398509481984, 36028797018963968]
def rf_f_103_tr : List Nat := [594622519740340288, 640509542844598369, 576608328462239744, 603623125699266784, 576616917323094080, 604753421488097316, 639937757606709248, 576608191023286272, 603623122511333600, 142970880145472, 9009398831775777, 594477350389940256, 576601524160169984, 576614718299441216, 576603723183949824, 9009467534479360, 585470151135199232, 594615923734874112, 576601525233649664, 145169902995456, 576603791903557632, 38143264800]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_103 : LowU true 57421774844906496 tabT 5 :=
  prove_lowU_T true false 57421774844906496 tabT 3377737502854144 rf_f_103_pts rf_f_103_mpts rf_f_103_Z rf_f_103_L 4 rf_f_103_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_104_pts : List Nat := [2, 6, 43, 46, 47, 59, 62, 63]
def rf_f_104_Z : List Nat := []
def rf_f_104_L : List Nat := []
def rf_f_104_mpts : List Nat := [4, 64, 8796093022208, 70368744177664, 140737488355328, 576460752303423488, 4611686018427387904, 9223372036854775808]
def rf_f_104_tr : List Nat := [9009467534346368, 9009398848552992, 9853961217646624, 9290873825263650, 585608729311969312, 9009398848423936, 9009398815002656, 10135298721845248, 9290873791709218, 675680716490670112, 10133133530904640, 9853823745130530, 9009536304283680, 9853823208259616, 158364629731360, 9009536253960224, 9572348869095456, 9572348768419872, 576612658863808544, 621637521004038176, 576603929342011456, 10564143748745254, 594615922669389952, 140771856484352, 585608725562919040, 576462985694959616, 576601524160694272, 576601525233649728, 594477453998032896, 576605924353902592, 639651918943094784, 576462985695729664, 576601524160170368, 35441870912]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_104 : LowU true 14699973484122734796 tabT 5 :=
  prove_lowU_T true false 14699973484122734796 tabT 288234774211592328 rf_f_104_pts rf_f_104_mpts rf_f_104_Z rf_f_104_L 4 rf_f_104_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_105_pts : List Nat := [2, 34, 39, 47, 55, 63]
def rf_f_105_Z : List Nat := []
def rf_f_105_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_105 : LowU true 9548902814626120836 tabT 4 :=
  prove_lowU true false 9548902814626120836 tabT 289360676328342656 rf_f_105_pts rf_f_105_Z rf_f_105_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_106_pts : List Nat := [11, 15, 18, 22, 27, 31, 50]
def rf_f_106_Z : List Nat := []
def rf_f_106_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_106 : LowU true 9819122915499870276 tabT 4 :=
  prove_lowU true true 9819122915499870276 tabT 9817997013306835012 rf_f_106_pts rf_f_106_Z rf_f_106_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_107_pts : List Nat := [2, 6, 14, 34, 38, 46, 54, 62]
def rf_f_107_Z : List Nat := []
def rf_f_107_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_107 : LowU true 4919131752989213764 tabT 4 :=
  prove_lowU true false 4919131752989213764 tabT 289360675250373632 rf_f_107_pts rf_f_107_Z rf_f_107_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_108_pts : List Nat := [14, 43, 46, 47, 59, 62, 63]
def rf_f_108_Z : List Nat := [224300372118528]
def rf_f_108_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_108 : LowU true 14699973487531969536 tabT 4 :=
  prove_lowU true false 14699973487531969536 tabT 288234777620810752 rf_f_108_pts rf_f_108_Z rf_f_108_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩
    (by decide +kernel)
def rf_f_109_pts : List Nat := [6, 38, 39, 43, 54, 55, 59]
def rf_f_109_Z : List Nat := []
def rf_f_109_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_109 : LowU true 918748342970748096 tabT 4 :=
  prove_lowU true false 918748342970748096 tabT 288234774412135552 rf_f_109_pts rf_f_109_Z rf_f_109_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_110_pts : List Nat := [6, 14, 38, 39, 46, 47, 59]
def rf_f_110_Z : List Nat := []
def rf_f_110_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_110 : LowU true 868280759244079296 tabT 4 :=
  prove_lowU true false 868280759244079296 tabT 291608076074385536 rf_f_110_pts rf_f_110_Z rf_f_110_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_111_pts : List Nat := [6, 14, 38, 43, 46, 54, 59, 62]
def rf_f_111_Z : List Nat := []
def rf_f_111_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_111 : LowU true 5208492444341520456 tabT 4 :=
  prove_lowU true false 5208492444341520456 tabT 2251835386103816 rf_f_111_pts rf_f_111_Z rf_f_111_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_112_pts : List Nat := [2, 6, 14, 34, 38, 39, 43, 46, 47, 54, 55, 59, 62, 63]
def rf_f_112_Z : List Nat := [225176545709260, 225176549641420, 225177619188940, 225176545447116, 13889114499723561996, 14757170078986325196, 9838263504833102916, 9838188447129945156, 868082074056920076, 868082077088661696, 225179981316096, 14757395255531667456, 57645195634461696, 14699750063333179596, 57421774844906496, 14699973484122734796, 9548902814626120836, 9819122915499870276, 4919131752989213764, 14699973487531969536, 918748342970748096, 868280759244079296, 5208492444341520456, 225176545394688]
def rf_f_112_L : List Nat := [7, 7, 7, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4]
def rf_f_112_mpts : List Nat := [4, 64, 16384, 17179869184, 274877906944, 549755813888, 8796093022208, 70368744177664, 140737488355328, 18014398509481984, 36028797018963968, 576460752303423488, 4611686018427387904, 9223372036854775808]
def rf_f_112_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_112 : LowU true 14757395258967641292 tabT 7 :=
  prove_lowU_T true false 14757395258967641292 tabT 291612511714446472 rf_f_112_pts rf_f_112_mpts rf_f_112_Z rf_f_112_L 6 rf_f_112_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_91⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_92⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_93⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_94⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_95⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_96⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_97⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_72⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_98⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_99⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_100⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_101⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_102⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_103⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_104⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_105⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_106⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_107⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_108⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_109⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_110⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_111⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_113_pts : List Nat := [3, 7, 9, 11, 15, 35, 41]
def rf_f_113_Z : List Nat := [187647121205930]
def rf_f_113_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_113 : LowU true 187647121205934 tabT 7 :=
  prove_lowU true true 187647121205934 tabT 185413738176550 rf_f_113_pts rf_f_113_Z rf_f_113_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_114_pts : List Nat := [3, 7, 9, 11, 15, 35, 41]
def rf_f_114_Z : List Nat := [187647121205930]
def rf_f_114_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_114 : LowU true 187647121205994 tabT 7 :=
  prove_lowU true true 187647121205994 tabT 185413738176610 rf_f_114_pts rf_f_114_Z rf_f_114_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_115_pts : List Nat := [3, 7, 9, 11, 15, 35, 41]
def rf_f_115_Z : List Nat := [187647121205930]
def rf_f_115_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_115 : LowU true 187647121222314 tabT 7 :=
  prove_lowU true true 187647121222314 tabT 185413738192930 rf_f_115_pts rf_f_115_Z rf_f_115_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, trivial⟩
    (by decide +kernel)
def rf_f_116_pts : List Nat := [3, 7, 10, 11, 15, 35, 42]
def rf_f_116_Z : List Nat := [225176545447116]
def rf_f_116_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_116 : LowU true 225176545447118 tabT 7 :=
  prove_lowU true true 225176545447118 tabT 220744139161670 rf_f_116_pts rf_f_116_Z rf_f_116_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, trivial⟩
    (by decide +kernel)
def rf_f_117_pts : List Nat := [3, 7, 10, 11, 15, 35, 42]
def rf_f_117_Z : List Nat := [225176545447116]
def rf_f_117_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_117 : LowU true 225176545447148 tabT 7 :=
  prove_lowU true true 225176545447148 tabT 220744139161700 rf_f_117_pts rf_f_117_Z rf_f_117_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, trivial⟩
    (by decide +kernel)
def rf_f_118_pts : List Nat := [3, 7, 10, 11, 15, 35, 42]
def rf_f_118_Z : List Nat := [225176545447116]
def rf_f_118_L : List Nat := [6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_118 : LowU true 225176545455308 tabT 7 :=
  prove_lowU true true 225176545455308 tabT 220744139169860 rf_f_118_pts rf_f_118_Z rf_f_118_L 6
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, trivial⟩
    (by decide +kernel)
def rf_f_119_pts : List Nat := [3, 7, 8, 11, 15, 35, 40]
def rf_f_119_Z : List Nat := []
def rf_f_119_L : List Nat := []
def rf_f_119_mpts : List Nat := [8, 128, 256, 2048, 32768, 34359738368, 1099511627776]
def rf_f_119_tr : List Nat := [9572416960223360, 9009536287375394, 9009398848569376, 9572348801974304, 9009673776799778, 9572348818751522, 9009535717089312, 9572486207373344, 9009536253952032, 9009742445944866, 9572348768436256, 10135298788970528, 10135504964165664, 9009605006991394, 9572692399357986, 9009673692921893, 621780423130873888, 594629118956666913, 576601524159907968, 612639122640603456, 612630322253924480, 612656711606994944, 576601530602359168, 605030496807946240, 9572692399370240, 9009673692913701, 9009536270729252, 9009742412382240, 10135642352799778, 9009398815014944, 594477593038815265, 630653517929384192, 612652311411951616, 666673522076551488, 612639119420688384, 576610320253192512, 594615923743131648, 9572692416006245, 9009467568037925, 9291217456201761, 10698248759148577, 9009467618369570, 9290873808486434, 612643481546530848, 576610320252930112, 576460788819560576, 576627914586982400, 576623519761172608, 612639082912153600, 612639119419377664, 576610320253192512, 612630322252613632, 612630321170483328, 612639119420688448, 576605922206943232, 576605922206681088, 576601529528617088, 576601489800169536, 612630322252613760, 594615922669389824, 576601526299002880, 576605922206943232, 576601524159907904, 9572416960223232, 9009398831783936, 9009398815010849, 9572486207381536, 9572348852326434, 9009467534475296, 9009467551121442, 9009398831779872, 9572348801974304, 9009467618369570, 9290873808486433, 9009467534483488, 9572348768419873, 10416911171084320, 9290873825263649, 9440407373090848, 576623514392725696, 612639122641913984, 612630286819657856, 666695509087357056, 666673518854801536, 594637912903256064, 576623514392987648, 576601529528617280, 147712523634752, 9009398831783936, 9009398815010849, 9572692399366178, 9572692449697826, 10416911221399586, 9572692399378466, 9572417571782688, 9572692449697826, 9572486291279906, 151870052106277, 9009467534479397, 9290873791717409, 9290942511190048, 9735213961850913, 9570189557508258, 9009742412390432, 9009398865334304, 9009604990205985, 585470533387296800, 10557511229906978, 639513519536101603, 10561909325955106, 585470324007643168, 9726417927802917, 9572729946777696, 594615922669652096, 140771856484544, 9290942511185954, 2268279734304, 594620320715901056, 612634719225382912, 612639122641127552, 612639122641913984, 612639118345635968, 612630322253924480, 666682314949134336, 666673517781059584, 612652316780660864, 145173695168549, 9009398278131744, 10416911171067936, 10417117329498146, 604186073513467938, 9009467551123456, 9572486224150560, 9572486240948258, 640076434072817701, 9007236844496960, 10416911171067936, 10417117329498146, 640214872679915554, 9572348818622464, 9572486291267618, 9572486291279906, 9572416959285346, 9572486291267618, 9572486291279906, 666682314948345890, 630644721835837504, 576601524159907904, 576610321326671936, 594477523791251456, 612652311411425280, 612489589059750016, 612641662040541312, 576601490422237346, 612652313559173248, 149573318740096, 623053697349847168, 666698054929885312, 9572486240927744, 612641455883034661, 9009398865334272, 622906460493467682, 9572416960735360, 9009398831783936, 9009398815006753, 9572486207381536, 9572348785217570, 9009467534475296, 10416842417897506, 9009398815002656, 9572348801978400, 9572417571790882, 9290873791709216, 9572485670510629, 9009536337838112, 9009536253952032, 10417117329498146, 9009398815006752, 9570149778718754, 9572348768419872, 9572348768419874, 10416911171067936, 9009398848552992, 9572348768419874, 10417117329498146, 9572692449697826, 2302639493154, 594637915049953408, 594629116809447424, 594615922669389824, 576601526307653632, 666682314948348032, 594624725206435968, 684696711310346240, 594615922669914496, 594477523792037888, 140738067695717, 594615923743131712, 576605923280685120, 594615923743131776, 594624685023430656, 594615923743656000, 576601524160169984, 594615923743131712, 162763733207040, 9572417521455137, 9009398831775776, 576601490429444130, 612630323326617728, 594615922670700544, 621637526356232192, 594640111925860416, 594624720910155809, 576623516540471424, 576612589070059520, 594642313096200224, 2267751383040, 9290873791713315, 9009467534475298, 9572486240927778, 9009536253956096, 2199577034784, 9009467534479392, 9290873808486434, 9009398848557088, 9009673692905504, 9290873808486432, 9290873808506914, 9288674802016288, 9009536270737441, 9009467635138594, 9290873808486436, 594633481067569184, 162764237572160, 612634721372866560, 576623514392987648, 576619116346214400, 576601526307391616, 648659122492803136, 9851661271435264, 9288674818789409, 9291217389092898, 9009467534479392, 9290873875595297, 9009673776795680, 9290873808486434, 9453600985468960, 621780669034543264, 576460787737042977, 594615922669914112, 684687917364283392, 9009398848557056, 9009467534479397, 585470151135199265, 9713086300299301, 585470530149308837, 9009398865334272, 9288710218715136, 10416911137505315, 10557511186927650, 612634722447394880, 612630325473839168, 576627912440547328, 676811013915674624, 9291079413272576, 9009536270729248, 9009536253956128, 9291217422655522, 9009398815006752, 9291010693791777, 9009536270729248, 9291011230662688, 9291217422667810, 9572555010752545, 9572486224171042, 9009398848557056, 9291217422655522, 9009604973436960, 9288674802008097, 9572486207373346, 10135367458115618, 10416842418028577, 9854167409627168, 9713086340669474, 612643516392409280, 594615922670700544, 576610321318283264, 666682314948347904, 612630322252613632, 594615922661001344, 612639122641127552, 648659118198097920, 9291079422199936, 10416911221403681, 9854029903581218, 10557511270801442, 612639119410989120, 576601525234174272, 594615924816873536, 576601524159907968, 612630321178871872, 576605924345513984, 576601527381395456, 612630323326355456, 576610325622163584, 594615922669389952, 612652313559173120, 594615922670700672, 165029832820736, 9009467584675873, 10416911171067936, 9290873825263649, 9009467534475298, 9290873791709218, 9009467567898656, 9009398848557088, 9572417521451040, 9290942595080226, 9290873791713314, 9572486291263522, 9290873791717413, 630649083945680933, 612634684865906880, 612639119419377664, 576605922206681408, 612630322252613632, 612630321170483328, 576605922206419008, 576610322400938304, 576610320253192320, 151836766243136, 9572417538240545, 9009742445957157, 145136164143137, 612652313559435392, 576605922206419008, 576610321326672000, 576605922206418944, 140774003968000, 594615922669652096, 576601524159908032, 612639123714345088, 576610320254241088, 594615923743131968, 576605924345514112, 612652313559435264, 666673517781059584, 612489583691040768, 612639117271894080, 612630322253924480, 576605922207205376, 35442395264]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_119 : LowU true 168882409085337 tabT 6 :=
  prove_lowU_T true true 168882409085337 tabT 167748537683985 rf_f_119_pts rf_f_119_mpts rf_f_119_Z rf_f_119_L 5 rf_f_119_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_120_pts : List Nat := [35, 40, 41, 42]
def rf_f_120_Z : List Nat := [187647121162240, 225176545394688, 16557098926080]
def rf_f_120_L : List Nat := [4, 4, 4]
def rf_f_120_mpts : List Nat := [34359738368, 1099511627776, 2199023255552, 4398046511104]
def rf_f_120_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_120 : LowU true 281470681743360 tabT 5 :=
  prove_lowU_T true true 281470681743360 tabT 273739740610560 rf_f_120_pts rf_f_120_mpts rf_f_120_Z rf_f_120_L 4 rf_f_120_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, trivial⟩⟩⟩
    (by decide +kernel)
def rf_f_121_pts : List Nat := [3, 9, 11, 35, 41]
def rf_f_121_Z : List Nat := [11038065953290]
def rf_f_121_L : List Nat := [4]
def rf_f_121_mpts : List Nat := [8, 512, 2048, 34359738368, 2199023255552]
def rf_f_121_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_121 : LowU true 99342593579610 tabT 5 :=
  prove_lowU_T true true 99342593579610 tabT 97109210583122 rf_f_121_pts rf_f_121_mpts rf_f_121_Z rf_f_121_L 4 rf_f_121_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_0⟩, trivial⟩
    (by decide +kernel)
def rf_f_122_pts : List Nat := [8, 10, 35, 41]
def rf_f_122_Z : List Nat := [187647121162240]
def rf_f_122_L : List Nat := [4]
def rf_f_122_mpts : List Nat := [256, 1024, 34359738368, 2199023255552]
def rf_f_122_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_122 : LowU true 187647121184085 tabT 5 :=
  prove_lowU_T true true 187647121184085 tabT 185413738188885 rf_f_122_pts rf_f_122_mpts rf_f_122_Z rf_f_122_L 4 rf_f_122_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_1⟩, trivial⟩
    (by decide +kernel)
def rf_f_123_pts : List Nat := [3, 10, 11, 35, 42]
def rf_f_123_Z : List Nat := [13245679143948]
def rf_f_123_L : List Nat := [4]
def rf_f_123_mpts : List Nat := [8, 1024, 2048, 34359738368, 4398046511104]
def rf_f_123_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_123 : LowU true 66228395719740 tabT 5 :=
  prove_lowU_T true true 66228395719740 tabT 61795989467188 rf_f_123_pts rf_f_123_mpts rf_f_123_Z rf_f_123_L 4 rf_f_123_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_71⟩, trivial⟩
    (by decide +kernel)
def rf_f_124_pts : List Nat := [8, 9, 35, 42]
def rf_f_124_Z : List Nat := [225176545394688]
def rf_f_124_L : List Nat := [4]
def rf_f_124_mpts : List Nat := [256, 512, 34359738368, 4398046511104]
def rf_f_124_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_124 : LowU true 225176545407795 tabT 5 :=
  prove_lowU_T true true 225176545407795 tabT 220744139157555 rf_f_124_pts rf_f_124_mpts rf_f_124_Z rf_f_124_L 4 rf_f_124_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_88⟩, trivial⟩
    (by decide +kernel)
def rf_f_125_pts : List Nat := [7, 15, 35, 40, 41, 42]
def rf_f_125_Z : List Nat := [16557098926080]
def rf_f_125_L : List Nat := [4]
def rf_f_125_mpts : List Nat := [128, 32768, 34359738368, 1099511627776, 2199023255552, 4398046511104]
def rf_f_125_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_125 : LowU true 16557098987760 tabT 5 :=
  prove_lowU_T true true 16557098987760 tabT 8826157822064 rf_f_125_pts rf_f_125_mpts rf_f_125_Z rf_f_125_L 4 rf_f_125_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_61⟩, trivial⟩
    (by decide +kernel)
def rf_f_126_pts : List Nat := [8, 9, 10, 11, 15, 35]
def rf_f_126_Z : List Nat := []
def rf_f_126_L : List Nat := []
def rf_f_126_mpts : List Nat := [256, 512, 1024, 2048, 32768, 34359738368]
def rf_f_126_tr : List Nat := [576603723184363776, 623053696242026533, 576604066780694528, 586734625016252580, 612637193126696960, 586734623942248612, 576608397181999104, 605030497411663909, 659086852117121280, 648661660818622464, 587016104271677732, 165310078535680, 9854098623037475, 630506422353920032, 576614722594408448, 10291467500390400, 576601525233911808, 648518380709742656, 9009536287506432, 648520545935171616]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_126 : LowU true 1095216725760 tabT 5 :=
  prove_lowU_T true true 1095216725760 tabT 1060856950784 rf_f_126_pts rf_f_126_mpts rf_f_126_Z rf_f_126_L 4 rf_f_126_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_127_pts : List Nat := [3, 7, 40, 41, 42]
def rf_f_127_Z : List Nat := []
def rf_f_127_L : List Nat := []
def rf_f_127_mpts : List Nat := [8, 128, 1099511627776, 2199023255552, 4398046511104]
def rf_f_127_tr : List Nat := [9007233623271488, 9009398848552992, 9009673692913696, 9572348818751522, 585470150581551136, 9007233623009280, 9009398865330208, 9572348768436256, 9009536253960224, 603484549091033122, 612641316295292928, 586734623858362531, 576612796302231552, 621637525282228256, 576621315369867328, 621923396141189345, 142970880657408, 612641316295288832, 9429446624807074, 576612589070059520, 9572348768288800, 9009467534475296, 576610320252928032, 576601525233649664, 630644719680096256, 576605922206418944, 9009398286385152, 9290873791709220, 8388640]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_127 : LowU true 280375465083135 tabT 5 :=
  prove_lowU_T true true 280375465083135 tabT 272678883688567 rf_f_127_pts rf_f_127_mpts rf_f_127_Z rf_f_127_L 4 rf_f_127_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_128_pts : List Nat := [7, 8, 9, 15, 40, 41]
def rf_f_128_Z : List Nat := []
def rf_f_128_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_128 : LowU true 215242286089155 tabT 4 :=
  prove_lowU true true 215242286089155 tabT 211943751172163 rf_f_128_pts rf_f_128_Z rf_f_128_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_129_pts : List Nat := [3, 7, 8, 9, 35, 40, 41]
def rf_f_129_Z : List Nat := []
def rf_f_129_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_129 : LowU true 56951266358220 tabT 4 :=
  prove_lowU true true 56951266358220 tabT 53618371735620 rf_f_129_pts rf_f_129_Z rf_f_129_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_130_pts : List Nat := [10, 11, 15, 42]
def rf_f_130_Z : List Nat := [224300372118528]
def rf_f_130_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_130 : LowU true 224519415450675 tabT 4 :=
  prove_lowU true true 224519415450675 tabT 220121368903731 rf_f_130_pts rf_f_130_Z rf_f_130_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩
    (by decide +kernel)
def rf_f_131_pts : List Nat := [3, 7, 8, 10, 35, 40, 42]
def rf_f_131_Z : List Nat := []
def rf_f_131_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_131 : LowU true 94188632823210 tabT 4 :=
  prove_lowU true true 94188632823210 tabT 88656714944546 rf_f_131_pts rf_f_131_Z rf_f_131_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_132_pts : List Nat := [4, 5, 6, 36, 37, 38, 39, 43]
def rf_f_132_Z : List Nat := []
def rf_f_132_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_132 : LowU true 17523466571760 tabT 4 :=
  prove_lowU true false 17523466571760 tabT 7696581398400 rf_f_132_pts rf_f_132_Z rf_f_132_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_133_pts : List Nat := [9, 11, 15, 41]
def rf_f_133_Z : List Nat := [186916976765440]
def rf_f_133_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_133 : LowU true 187282048985685 tabT 4 :=
  prove_lowU true true 187282048985685 tabT 185083025694805 rf_f_133_pts rf_f_133_Z rf_f_133_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_134_pts : List Nat := [3, 7, 8, 9, 10, 11, 15, 35, 40, 41, 42]
def rf_f_134_Z : List Nat := [187647121205934, 187647121205994, 187647121222314, 225176545447118, 225176545447148, 225176545455308, 187647121205930, 225176545447116, 168882409085337, 281470681743360, 16557098929935, 99342593579610, 187647121184085, 66228395719740, 225176545407795, 16557098987760, 1095216725760, 280375465083135, 215242286089155, 56951266358220, 224519415450675, 94188632823210, 17523466571760, 187282048985685]
def rf_f_134_L : List Nat := [7, 7, 7, 7, 7, 7, 6, 6, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4]
def rf_f_134_mpts : List Nat := [8, 128, 256, 512, 1024, 2048, 32768, 34359738368, 1099511627776, 2199023255552, 4398046511104]
def rf_f_134_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_134 : LowU true 281470681808895 tabT 7 :=
  prove_lowU_T true true 281470681808895 tabT 273739740639351 rf_f_134_pts rf_f_134_mpts rf_f_134_Z rf_f_134_L 6 rf_f_134_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_113⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_114⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_115⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_116⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_117⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_118⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_3⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_90⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_119⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_120⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_75⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_121⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_122⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_123⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_124⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_125⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_126⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_127⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_128⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_129⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_130⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_131⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_132⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_133⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def rf_f_135_pts : List Nat := [12, 13, 14, 43, 57, 59]
def rf_f_135_Z : List Nat := []
def rf_f_135_L : List Nat := []
def rf_f_135_mpts : List Nat := [4096, 8192, 16384, 8796093022208, 144115188075855872, 576460752303423488]
def rf_f_135_tr : List Nat := [9009398287583424, 9853892514943011, 10135504913838114, 9291079966928932, 2337049550883, 9853823745134626, 2268296523809, 9291148686393376, 9291011297779747, 9150136303353892, 576610324547897344, 576601525233649664, 576601526308440064, 576601524160169984, 576601524160430080, 594615922669389952, 145169902993408, 576601526307391488, 576601526307391488, 612647914438920448, 576619117420218624, 10133134133692416, 9009673156038688, 9009398848552992, 9009398815002656, 9290942511185954, 10135367441317920, 9851624738652192, 9009536253952032, 9009398831775776, 9009398831783968, 9291011264225315, 2336999211044, 9572348768419876, 9009467534475296, 9009398848552992, 9572348768423968, 9572348768436257, 9009398815010816, 9290873791709218, 9288674768453664, 9009536270733345, 9009398882111520, 9009398815006752, 2199560257569, 9009398815006752, 9290873791578145, 10135436211130404, 9009398882111522, 594629116800682016, 630653519002863808, 594629117883713664, 630653519003125952, 594615922669389952, 648663516244346880, 151975278675968, 9009536253960224, 9009604436566049, 9009398848552992, 9009398815010848, 9853823745130530, 10135436194349088, 9851624755429408, 9009536253952032, 9572348768419872, 9009398815006752, 9009398848561184, 9853961184092196, 9572486240940066, 9291011230662690, 10135436160794656, 576462987297173538, 576601525234174016, 576601524160432128, 576601524160692224, 594615922669389952, 648663516244346880, 140771856484352, 576601527381133312, 576601526307391488, 576619117419956224, 576601524160169984, 576601528455137472, 576610323474680000, 9572348801845283, 9572554943635488, 9009467534483491, 9009398848552992, 9009398815002658, 603484755819905058, 612639120493117474, 576619120640919680, 594615922669389952, 612643515318405120, 648663520539838720, 147576158423040, 9009467534479392, 9009398865199137, 9009398815010848, 2199560257569, 9009467551252512, 9009673709682720, 9009604436561952, 9290873791709216, 9009398815002656, 9290873808490528, 10135298721841184, 9853892498165792, 9009398815006753, 9290942511185953, 9158932413165604, 576610321327196160, 576601525233649664, 648659118198884352, 576601527372744768, 576601524151519232, 576601527381133504, 630649118809393152, 9288709186783424, 9853892464611360, 9009536270741537, 9290873791709218, 10135367458095136, 576463057090383907, 576601524159907968, 576601524160692224, 612630321170483264, 576605922206418944, 576614683939702784, 576601526307391488, 576601524160169984, 576601524160956480, 594615922669389888, 594615922669912064, 594615922669389952, 612489583690516736, 576610320252930112, 576619117419694080, 630503983274002432, 576460786671552512, 576601527381133312, 9726417307175104, 603484587208869984, 612639117263634466, 576601525233911808, 612639119420164096, 9009536253952000, 9291148669616162, 621780423114096673, 585470394908016673, 9994561242660896, 657527779515959587, 576614683939831840, 612643515318929408, 9009604445341824, 9009398831779872, 9290873791578112, 9290873263751200, 9851624738652193, 576462951863681056, 630503982200522880, 658372274785093760, 9290873791713280, 9572348768288801, 622062074218031266, 9007199825297408, 9009535726006304, 9572417487904800, 9572348768432128, 9853823745130530, 10135436160794656, 9007199825297440, 9009536253960226, 9572348768419872, 9009536321060896, 9572486207242274, 9572486257709088, 9572486257713186, 10135436227911714, 576601529520359520, 594624719836154176, 576460786671552512, 576610320253454336, 648663517319137280, 666682318169049088, 9163329914275968, 603484724681386080, 576601526299140128, 576601525233911808, 612639119420164096, 9009398815006720, 9009398278131744, 657527882628866083, 9009467006517281, 9009398831779872, 9290873791713312, 9290873264291876, 9290873254838307, 9440476092563488, 657527781663578401, 9007234177171488, 9291011230670882, 9009536321069092, 9572348768419873, 9717484370403364, 576601528455923712, 149570097514688, 576601524159907968, 612630321170483264, 648663520539838720, 147644877899776, 9009467534475297, 9009398865199137, 9009398814867489, 9290873791709217, 2268279734308, 9009398831779872, 9009467534479392, 9009673692905504, 9291148686401569, 621499016940765217, 648659118198882336, 145170977261568, 630644719688353984, 576460786671552512, 140771856484608, 612630321178871936, 145169902995456, 145170976737280, 576601526307391488, 576601524160432128, 586734627616721152, 9009467551252480, 9290942511054881, 9009604436561952, 9007199808520224, 9007199791755297, 9290873791709217, 10417048593236002, 140738051047457, 630644719688353920, 576605922206418944, 576601526307391488, 576601489800431616, 140771856484416, 612630321178872000, 576605922206418944, 594620286356162560, 576601526307653696, 576601524160956480, 576610285893453824, 576601526307391488, 576601528455137344, 576601524160430080, 594615922669652096, 594620320715901184, 576601524160692224, 666673516707315712, 604190474219030528, 9290873791713280, 2268279734305, 9009398831779872, 10135573599752225, 160804129349668, 639513382080362723, 640355572612730912, 9163330451275811, 9009505132230688, 9290873800884256, 576605922206419136, 140771848095808, 9290873791709219, 9853892464607264, 594615888838264928, 9147936751487168, 10135298721712225, 9009467534475296, 594615888838131744, 594620320715900992, 9009398287435776, 9290873791709217, 576601527372877856, 576601527372744896, 576601524160432128, 630644719688353856, 576601527381920000, 576619116345950208, 576601524160956480, 576601524160432128, 576601489800169536, 594615922669389888, 612634723520612352, 594618327842826240, 585890200052566113, 9290942511056896, 9009604436561952, 594622589532504096, 9290873791713280, 9009673692909600, 576608087465656353, 9009604445866017, 9009398865330208, 576601527372877856, 594615922661001280, 9290942511056896, 9009467551252512, 9449203466125345, 576601526307915776, 630503982200522880, 576460787745294336, 149567949768704]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_135 : LowU true 1080880407269928960 tabT 6 :=
  prove_lowU_T true false 1080880407269928960 tabT 360295670797598720 rf_f_135_pts rf_f_135_mpts rf_f_135_Z rf_f_135_L 5 rf_f_135_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_136_pts : List Nat := [13, 43, 45, 47, 60, 62]
def rf_f_136_Z : List Nat := [186916976765440]
def rf_f_136_L : List Nat := [3]
def rf_f_136_mpts : List Nat := [8192, 8796093022208, 35184372088832, 140737488355328, 1152921504606846976, 4611686018427387904]
def rf_f_136_tr : List Nat := [27162336343496768, 594622519740082176, 603908998705449058, 576621385163606016, 27303175845316704, 27021701942607969, 585890204296937568, 165030905645056]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_136 : LowU true 6125082411626703360 tabT 5 :=
  prove_lowU_T true false 6125082411626703360 tabT 360290170638993920 rf_f_136_pts rf_f_136_mpts rf_f_136_Z rf_f_136_L 4 rf_f_136_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩
    (by decide +kernel)
def rf_f_137_pts : List Nat := [14, 44, 45, 57, 60, 61]
def rf_f_137_Z : List Nat := []
def rf_f_137_L : List Nat := []
def rf_f_137_mpts : List Nat := [16384, 17592186044416, 35184372088832, 144115188075855872, 1152921504606846976, 2305843009213693952]
def rf_f_137_tr : List Nat := [612641316296079424, 621918999168420003, 576616987116832768, 657666320187525280, 576612519277377728, 640791016747567140, 576617126702483456, 639651919530297376, 576603929342248960, 37103339552]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_137 : LowU true 3674993374449945600 tabT 5 :=
  prove_lowU_T true false 3674993374449945600 tabT 72060895995399168 rf_f_137_pts rf_f_137_mpts rf_f_137_Z rf_f_137_L 4 rf_f_137_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_138_pts : List Nat := [14, 46, 47, 57, 62, 63]
def rf_f_138_Z : List Nat := []
def rf_f_138_L : List Nat := []
def rf_f_138_mpts : List Nat := [16384, 70368744177664, 140737488355328, 144115188075855872, 4611686018427387904, 9223372036854775808]
def rf_f_138_tr : List Nat := [612641316296079424, 621918999168420003, 576616987116832768, 657666320187525280, 576612519277377728, 640791016747567140, 576617126702483456, 639651919530297376, 576603929342248960, 37103339552]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_138 : LowU true 14051445245434970880 tabT 5 :=
  prove_lowU_T true false 14051445245434970880 tabT 72060895844401920 rf_f_138_pts rf_f_138_mpts rf_f_138_Z rf_f_138_L 4 rf_f_138_tr
    (by decide +kernel)
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_139_pts : List Nat := [13, 14, 45, 46, 57, 61, 62]
def rf_f_139_Z : List Nat := [2449995581255328256]
def rf_f_139_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_139 : LowU true 7349986743765984768 tabT 4 :=
  prove_lowU true false 7349986743765984768 tabT 288236974932755968 rf_f_139_pts rf_f_139_Z rf_f_139_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, trivial⟩
    (by decide +kernel)
def rf_f_140_pts : List Nat := [12, 43, 44, 47, 59, 60, 63]
def rf_f_140_Z : List Nat := []
def rf_f_140_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_140 : LowU true 11024980115648977152 tabT 4 :=
  prove_lowU true false 11024980115648977152 tabT 72058696116504832 rf_f_140_pts rf_f_140_Z rf_f_140_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_141_pts : List Nat := [9, 11, 25, 27, 28, 30, 41]
def rf_f_141_Z : List Nat := []
def rf_f_141_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_141 : LowU true 6485282420969986560 tabT 4 :=
  prove_lowU true true 6485282420969986560 tabT 6485280220436779008 rf_f_141_pts rf_f_141_Z rf_f_141_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_142_pts : List Nat := [13, 43, 45, 47, 57, 59, 61, 63]
def rf_f_142_Z : List Nat := [2449995581255328256, 186916976765440]
def rf_f_142_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_142 : LowU true 12249977906276641280 tabT 4 :=
  prove_lowU true false 12249977906276641280 tabT 2201875417600 rf_f_142_pts rf_f_142_Z rf_f_142_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_143_pts : List Nat := [8, 10, 24, 26, 28, 30, 41]
def rf_f_143_Z : List Nat := []
def rf_f_143_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_143 : LowU true 12249977904850556160 tabT 4 :=
  prove_lowU true true 12249977904850556160 tabT 12249975704401235968 rf_f_143_pts rf_f_143_Z rf_f_143_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_144_pts : List Nat := [12, 13, 43, 44, 45, 59, 60, 61]
def rf_f_144_Z : List Nat := []
def rf_f_144_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_144 : LowU true 4323521613979991040 tabT 4 :=
  prove_lowU true false 4323521613979991040 tabT 288234775204858880 rf_f_144_pts rf_f_144_Z rf_f_144_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_145_pts : List Nat := [14, 43, 46, 47, 57, 60, 61]
def rf_f_145_Z : List Nat := [224300372118528]
def rf_f_145_L : List Nat := [3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_145 : LowU true 3675161597162081280 tabT 4 :=
  prove_lowU true false 3675161597162081280 tabT 72061992940112896 rf_f_145_pts rf_f_145_Z rf_f_145_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩
    (by decide +kernel)
def rf_f_146_pts : List Nat := [12, 13, 44, 45, 59, 62, 63]
def rf_f_146_Z : List Nat := []
def rf_f_146_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_146 : LowU true 14699805262252880640 tabT 4 :=
  prove_lowU true false 14699805262252880640 tabT 288233678109147904 rf_f_146_pts rf_f_146_Z rf_f_146_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_147_pts : List Nat := [12, 13, 43, 46, 47, 59, 62, 63]
def rf_f_147_Z : List Nat := []
def rf_f_147_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_147 : LowU true 14699973484965016320 tabT 4 :=
  prove_lowU true false 14699973484965016320 tabT 288234775053861632 rf_f_147_pts rf_f_147_Z rf_f_147_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_148_pts : List Nat := [15, 24, 25, 26, 27, 56, 58]
def rf_f_148_Z : List Nat := []
def rf_f_148_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_148 : LowU true 1081127793611304960 tabT 4 :=
  prove_lowU true true 1081127793611304960 tabT 720839823169974272 rf_f_148_pts rf_f_148_Z rf_f_148_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_149_pts : List Nat := [12, 13, 14, 43, 44, 45, 46, 47]
def rf_f_149_Z : List Nat := [186916976765440, 224300372118528]
def rf_f_149_L : List Nat := [3, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_149 : LowU true 280375465148160 tabT 4 :=
  prove_lowU true false 280375465148160 tabT 7696581431040 rf_f_149_pts rf_f_149_Z rf_f_149_L 3
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩⟩
    (by decide +kernel)
def rf_f_150_pts : List Nat := [8, 9, 10, 11, 15, 56, 58]
def rf_f_150_Z : List Nat := []
def rf_f_150_L : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_150 : LowU true 18374686479671688960 tabT 4 :=
  prove_lowU true true 18374686479671688960 tabT 18014398509482012672 rf_f_150_pts rf_f_150_Z rf_f_150_L 3
    (by decide +kernel)
    trivial
    (by decide +kernel)
def rf_f_151_pts : List Nat := [12, 13, 14, 43, 44, 45, 46, 47, 57, 59, 60, 61, 62, 63]
def rf_f_151_Z : List Nat := [1080880407269928960, 6125082411626703360, 3674993374449945600, 14051445245434970880, 7349986743765984768, 11024980115648977152, 6485282420969986560, 12249977906276641280, 12249977904850556160, 4323521613979991040, 14699973487531969536, 3675161597162081280, 14699805262252880640, 3674993371882992384, 14699973484965016320, 1081127793611304960, 280375465148160, 18374686479671688960, 2449995581255328256, 186916976765440, 224300372118528]
def rf_f_151_L : List Nat := [6, 5, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 3, 3]
def rf_f_151_mpts : List Nat := [4096, 8192, 16384, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 144115188075855872, 576460752303423488, 1152921504606846976, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def rf_f_151_tr : List Nat := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem rf_f_151 : LowU true 18374966859414961920 tabT 6 :=
  prove_lowU_T true false 18374966859414961920 tabT 360295671049260800 rf_f_151_pts rf_f_151_mpts rf_f_151_Z rf_f_151_L 5 rf_f_151_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_135⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_136⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_137⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_138⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_139⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_140⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_141⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_142⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_143⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_144⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_108⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_145⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_146⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_47⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_147⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_148⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_149⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_150⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_9⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_2⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_89⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
def root_f_pts : List Nat := [0, 1, 2, 4, 5, 6, 12, 13, 14, 32, 33, 34, 36, 37, 38, 39, 43, 44, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63]
def root_f_Z : List Nat := [12297829382473034414, 12297829382473034474, 12297829382473050794, 12297829399652903594, 3689348814741910331, 3689348814741910451, 3689348814741943091, 3689348849101648691, 1085102592571154191, 1085102592571158287, 12297829382473034410, 3689348814741910323, 14757395258967641292, 1085102592571150095, 281470681808895, 18374966859414961920]
def root_f_L : List Nat := [8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 7, 7, 7, 7, 7, 6]
def root_f_mpts : List Nat := [1, 2, 4, 16, 32, 64, 4096, 8192, 16384, 4294967296, 8589934592, 17179869184, 68719476736, 137438953472, 274877906944, 549755813888, 8796093022208, 17592186044416, 35184372088832, 70368744177664, 140737488355328, 4503599627370496, 9007199254740992, 18014398509481984, 36028797018963968, 144115188075855872, 576460752303423488, 1152921504606846976, 2305843009213693952, 4611686018427387904, 9223372036854775808]
def root_f_tr : List Nat := [585468998712203840, 585469068948276175, 274578856973434927, 91519578777127296, 175360011093676485, 19144770636251721, 164816809646685184, 27021667642659657, 19444121335012096, 18318212785934337, 4575068975009858, 91501917236423663, 292593254665568321, 580823631509032975, 93771378041171983, 330918640488773, 684614179214066729, 127530508097089552, 236760703552458945, 91768057969791301, 18317933545787717, 91511133797651017, 166289107810259013, 864695600675082825, 36315019093742320, 13411842852671553, 695244239633776656, 164705673878306831, 738594808894607685, 164705673886565327, 864695802471403848, 236760693892579343, 792640131504034117, 286222076645961, 18581820682821737, 166280174529417537, 18309143946613321, 92364003166056464, 576527823653835077, 164703422560400399, 202521246835167565, 92105040015430209, 91501771104719173, 576465224455168065, 164725447203030048, 299137041191433, 279291346873549798, 236760671578894351, 201322778086101317, 130106292175147585, 91505827667792197, 286217711652933]
set_option maxHeartbeats 0 in
set_option maxRecDepth 262144 in
theorem root_f : LowU true 18446744073709551615 tabT 9 :=
  prove_lowU_T true false 18446744073709551615 tabT 364517830076370824 root_f_pts root_f_mpts root_f_Z root_f_L 8 root_f_tr
    (by decide +kernel)
    (by decide +kernel)
    ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_32⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_33⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_34⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_35⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_56⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_57⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_58⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_59⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_86⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_87⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_31⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_55⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_112⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_85⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_134⟩, ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, rf_f_151⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    (by decide +kernel)
set_option maxHeartbeats 0 in
theorem main_thm : HasCircuitSize 6 (fOf tabT) 11 ∧ ∀ t : Nat, HasCircuitSize 6 (fOf tabT) t → 11 ≤ t :=
  thm_nm2 (p0 := 0) (p1 := 8) (p2 := 12) (p3 := 15) witG 16 (by decide +kernel) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) root_f

end PEqualNP.Outside.V_meta_129375__k11

theorem PEqualNP.Outside.V_meta_129375__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082226243633180791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧ ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18082226243633180791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  PEqualNP.Outside.V_meta_129375__k11.main_thm
