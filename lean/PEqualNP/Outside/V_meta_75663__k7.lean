import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75663__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (17216961118282247912 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (4008373480 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (60136 : ℕ).testBit (tableIndex x)

def rowVec (n r : Nat) : Fin n → Bool :=
  fun j => r.testBit j.val

def insertBit {n : Nat} (i : Fin (n + 1)) (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun j =>
    if h1 : j.val < i.val then x ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then b
    else x ⟨j.val - 1, by omega⟩

inductive SVal where
  | c (b : Bool)
  | w (idx : Nat)

def SVal.eval (ws : List Bool) : SVal → Bool
  | SVal.c b => b
  | SVal.w idx => ws.getD idx false

def svGet (mp : List SVal) (k : Nat) : SVal :=
  mp.getD k (SVal.c false)

def initMap (n : Nat) (i : Fin (n + 1)) (b : Bool) : List SVal :=
  List.ofFn fun j : Fin (n + 1) =>
    if j.val < i.val then SVal.w j.val
    else if j.val = i.val then SVal.c b
    else SVal.w (j.val - 1)

def stepAnd2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c false, _ => (SVal.c false, none)
  | _, SVal.c false => (SVal.c false, none)
  | SVal.c true, v => (v, none)
  | v, SVal.c true => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.and, [i1, i2]⟩)

def stepOr2 (a1 a2 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1, a2 with
  | SVal.c true, _ => (SVal.c true, none)
  | _, SVal.c true => (SVal.c true, none)
  | SVal.c false, v => (v, none)
  | v, SVal.c false => (v, none)
  | SVal.w i1, SVal.w i2 => (SVal.w nextW, some ⟨GateOp.or, [i1, i2]⟩)

def stepNot1 (a1 : SVal) (nextW : Nat) : SVal × Option Gate :=
  match a1 with
  | SVal.c v => (SVal.c (!v), none)
  | SVal.w i1 => (SVal.w nextW, some ⟨GateOp.not, [i1]⟩)

def stepGate (g : Gate) (mp : List SVal) (nextW : Nat) : SVal × Option Gate :=
  match g.op, g.inputs with
  | GateOp.and, [] => (SVal.c true, none)
  | GateOp.and, [k1] => (svGet mp k1, none)
  | GateOp.and, [k1, k2] => stepAnd2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.or, [] => (SVal.c false, none)
  | GateOp.or, [k1] => (svGet mp k1, none)
  | GateOp.or, [k1, k2] => stepOr2 (svGet mp k1) (svGet mp k2) nextW
  | GateOp.not, [] => (SVal.c true, none)
  | GateOp.not, k1 :: _ => stepNot1 (svGet mp k1) nextW
  | _, _ => (SVal.c false, none)

def reduceGates : Nat → List Gate → List SVal → List SVal × List Gate
  | _, [], mp => (mp, [])
  | nextW, g :: gs, mp =>
    let res := stepGate g mp nextW
    match res.2 with
    | none => reduceGates nextW gs (mp ++ [res.1])
    | some g' =>
      let recRes := reduceGates (nextW + 1) gs (mp ++ [res.1])
      (recRes.1, g' :: recRes.2)

def foldWires (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

private theorem getD_append_lt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : k < xs.length) :
    (xs ++ [y]).getD k d = xs.getD k d := by
  induction xs generalizing k with
  | nil => contradiction
  | cons a xs ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem getD_append_eq {α : Type} (xs : List α) (y d : α) :
    (xs ++ [y]).getD xs.length d = y := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private theorem getD_append_gt {α : Type} (xs : List α) (y d : α) (k : Nat) (hk : xs.length < k) :
    (xs ++ [y]).getD k d = d := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => contradiction
    | succ k => rfl
  | cons a xs ih =>
    cases k with
    | zero => contradiction
    | succ k => exact ih k (Nat.succ_lt_succ_iff.mp hk)

private theorem svGet_append_lt (mp : List SVal) (sv : SVal) (k : Nat) (hk : k < mp.length) :
    svGet (mp ++ [sv]) k = svGet mp k := getD_append_lt mp sv (SVal.c false) k hk

private theorem svGet_append_eq (mp : List SVal) (sv : SVal) :
    svGet (mp ++ [sv]) mp.length = sv := getD_append_eq mp sv (SVal.c false)

private theorem svGet_append_gt (mp : List SVal) (sv : SVal) (k : Nat) (hk : mp.length < k) :
    svGet (mp ++ [sv]) k = SVal.c false := getD_append_gt mp sv (SVal.c false) k hk

private theorem eval_sval_append (ws : List Bool) (v : Bool) (sv : SVal)
    (hlt : ∀ idx, sv = SVal.w idx → idx < ws.length) :
    SVal.eval (ws ++ [v]) sv = SVal.eval ws sv := by
  cases sv with
  | c b => rfl
  | w idx => exact getD_append_lt ws v false idx (hlt idx rfl)

private theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

private theorem getD_ofFn_ge {α : Type} {n : Nat} (f : Fin n → α) (d : α) (k : Nat) (hk : n ≤ k) :
    (List.ofFn f).getD k d = d := by
  rw [List.getD_eq_default]
  simpa using hk

private theorem stepAnd2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepAnd2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 && SVal.eval wSmall a2) = SVal.eval wSmall (stepAnd2 a1 a2 nextW).1 ∧
              (∀ idx, (stepAnd2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepAnd2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 && SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | false => simp [stepAnd2, SVal.eval]
    | true =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepAnd2, SVal.eval]
      | w i2 => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | false => simp [stepAnd2, SVal.eval]
      | true => exact ⟨by simp [stepAnd2, SVal.eval], fun idx hx => by simp [stepAnd2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepAnd2, SVal.eval, GateOp.eval]

private theorem stepOr2_spec (a1 a2 : SVal) (nextW : Nat) (wSmall : List Bool)
    (h1 : ∀ idx, a1 = SVal.w idx → idx < nextW)
    (h2 : ∀ idx, a2 = SVal.w idx → idx < nextW) :
    match (stepOr2 a1 a2 nextW).2 with
    | none => (SVal.eval wSmall a1 || SVal.eval wSmall a2) = SVal.eval wSmall (stepOr2 a1 a2 nextW).1 ∧
              (∀ idx, (stepOr2 a1 a2 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepOr2 a1 a2 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (SVal.eval wSmall a1 || SVal.eval wSmall a2) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 =>
    cases b1 with
    | true => simp [stepOr2, SVal.eval]
    | false =>
      cases a2 with
      | c b2 => cases b2 <;> simp [stepOr2, SVal.eval]
      | w i2 => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h2 i2 rfl⟩
  | w i1 =>
    cases a2 with
    | c b2 =>
      cases b2 with
      | true => simp [stepOr2, SVal.eval]
      | false => exact ⟨by simp [stepOr2, SVal.eval], fun idx hx => by simp [stepOr2] at hx; subst hx; exact h1 i1 rfl⟩
    | w i2 => simp [stepOr2, SVal.eval, GateOp.eval]

private theorem stepNot1_spec (a1 : SVal) (nextW : Nat) (wSmall : List Bool) :
    match (stepNot1 a1 nextW).2 with
    | none => (!(SVal.eval wSmall a1)) = SVal.eval wSmall (stepNot1 a1 nextW).1 ∧
              (∀ idx, (stepNot1 a1 nextW).1 = SVal.w idx → idx < nextW)
    | some g' => (stepNot1 a1 nextW).1 = SVal.w nextW ∧
                 (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                 (!(SVal.eval wSmall a1)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := by
  cases a1 with
  | c b1 => simp [stepNot1, SVal.eval]
  | w i1 => simp [stepNot1, SVal.eval, GateOp.eval]

private theorem stepGate_spec (g : Gate) (mp : List SVal) (nextW : Nat) (wBig wSmall : List Bool)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (match (stepGate g mp nextW).2 with
    | none =>
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = SVal.eval wSmall (stepGate g mp nextW).1 ∧
      (∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW)
    | some g' =>
      (stepGate g mp nextW).1 = SVal.w nextW ∧
      (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      g.op.eval (g.inputs.map fun i => wBig.getD i false) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)) := by
  have hlt_svGet : ∀ k idx, svGet mp k = SVal.w idx → idx < nextW := by
    intro k idx hk
    unfold svGet at hk
    by_cases hkl : k < mp.length
    · rw [List.getD_eq_getElem _ _ hkl] at hk
      exact hlt _ (List.getElem_mem hkl) idx hk
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)] at hk
      cases hk
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
      rw [hmap k1, hmap k2]
      exact stepAnd2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      exact ⟨hmap k1, hlt_svGet k1⟩
    · simp only [stepGate, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
      rw [hmap k1, hmap k2]
      exact stepOr2_spec (svGet mp k1) (svGet mp k2) nextW wSmall (hlt_svGet k1) (hlt_svGet k2)
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate, GateOp.eval, SVal.eval]
    · change (match (stepNot1 (svGet mp k1) nextW).2 with
        | none => (!(wBig.getD k1 false)) = SVal.eval wSmall (stepNot1 (svGet mp k1) nextW).1 ∧
                  ∀ (idx : ℕ), (stepNot1 (svGet mp k1) nextW).1 = SVal.w idx → idx < nextW
        | some g' => (stepNot1 (svGet mp k1) nextW).1 = SVal.w nextW ∧
                  (g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
                  (!(wBig.getD k1 false)) = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false))
      rw [hmap k1]
      exact stepNot1_spec (svGet mp k1) nextW wSmall

private theorem reduceGates_inv (gs : List Gate) (nextW : Nat) (mp : List SVal) (wBig wSmall : List Bool)
    (hwB : wBig.length = mp.length)
    (hwS : wSmall.length = nextW)
    (hlt : ∀ sv ∈ mp, ∀ idx, sv = SVal.w idx → idx < nextW)
    (hmap : ∀ k, wBig.getD k false = SVal.eval wSmall (svGet mp k))
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    let res := reduceGates nextW gs mp
    res.2.length ≤ gs.length ∧
    (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
    (∀ k, (foldWires gs wBig).getD k false = SVal.eval (foldWires res.2 wSmall) (svGet res.1 k)) := by
  induction gs generalizing nextW mp wBig wSmall with
  | nil =>
    exact ⟨Nat.le_refl 0, fun _ h => False.elim (List.not_mem_nil h), hmap⟩
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    have hspec := stepGate_spec g mp nextW wBig wSmall hwS hlt hmap hg
    set vBig := g.op.eval (g.inputs.map fun i => wBig.getD i false)
    have hwB' : (wBig ++ [vBig]).length = (mp ++ [(stepGate g mp nextW).1]).length := by
      simp [hwB]
    simp only [reduceGates, foldWires, List.foldl_cons]
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      rw [hopt] at hspec
      have hres1 : ∀ idx, (stepGate g mp nextW).1 = SVal.w idx → idx < nextW := hspec.2
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact hlt sv h idx hidx
        · simp only [List.mem_singleton] at h
          subst h
          exact hres1 idx hidx
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval wSmall (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq]
            exact hspec.1
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih nextW (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) wSmall hwB' hwS hlt' hmap' hgs
      refine ⟨Nat.le_trans hrec.1 (Nat.le_succ _), hrec.2.1, hrec.2.2⟩
    | some g' =>
      rw [hopt] at hspec
      have hres1 : (stepGate g mp nextW).1 = SVal.w nextW := hspec.1
      have hg' : g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2 := hspec.2.1
      have hev : vBig = g'.op.eval (g'.inputs.map fun i => wSmall.getD i false) := hspec.2.2
      set vSmall := g'.op.eval (g'.inputs.map fun i => wSmall.getD i false)
      have hwS' : (wSmall ++ [vSmall]).length = nextW + 1 := by simp [hwS]
      have hlt' : ∀ sv ∈ mp ++ [(stepGate g mp nextW).1], ∀ idx, sv = SVal.w idx → idx < nextW + 1 := by
        intro sv hsv idx hidx
        rcases List.mem_append.mp hsv with h | h
        · exact Nat.lt_trans (hlt sv h idx hidx) (Nat.lt_succ_self _)
        · simp only [List.mem_singleton] at h
          rw [h, hres1] at hidx
          injection hidx with heq
          omega
      have hmap' : ∀ k, (wBig ++ [vBig]).getD k false = SVal.eval (wSmall ++ [vSmall]) (svGet (mp ++ [(stepGate g mp nextW).1]) k) := by
        intro k
        by_cases hk1 : k < wBig.length
        · have hk1m : k < mp.length := hwB ▸ hk1
          rw [getD_append_lt wBig vBig false k hk1, svGet_append_lt mp _ k hk1m]
          have hsub : ∀ idx, svGet mp k = SVal.w idx → idx < wSmall.length := by
            intro idx hidx
            unfold svGet at hidx
            rw [List.getD_eq_getElem _ _ hk1m] at hidx
            exact hwS ▸ hlt _ (List.getElem_mem hk1m) idx hidx
          rw [eval_sval_append wSmall vSmall (svGet mp k) hsub]
          exact hmap k
        · by_cases hk2 : k = wBig.length
          · subst hk2
            rw [getD_append_eq, hwB, svGet_append_eq, hres1, SVal.eval, ← hwS, getD_append_eq]
            exact hev
          · have hkgt : wBig.length < k := by omega
            have hkmgt : mp.length < k := hwB ▸ hkgt
            rw [getD_append_gt wBig vBig false k hkgt, svGet_append_gt mp _ k hkmgt]
            rfl
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (wBig ++ [vBig]) (wSmall ++ [vSmall]) hwB' hwS' hlt' hmap' hgs
      refine ⟨Nat.succ_le_succ hrec.1, ?_, ?_⟩
      · intro g0 hg0
        rcases List.mem_cons.mp hg0 with rfl | hmem
        · exact hg'
        · exact hrec.2.1 g0 hmem
      · intro k
        have hk_eq := hrec.2.2 k
        simp only [foldWires, List.foldl_cons, vBig, vSmall] at hk_eq ⊢
        exact hk_eq

private theorem stepGate_eq_indep (g : Gate) (mp : List SVal) (nextW : Nat) (w0 w1 : List Bool) (g' : Gate)
    (hsome : (stepGate g mp nextW).2 = some g')
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    g.op.eval (g.inputs.map fun i => w0.getD i false) = g.op.eval (g.inputs.map fun i => w1.getD i false) := by
  rcases g with ⟨op, inputs⟩
  rcases hop with ⟨hop_mem, hin_len⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop_mem
  rcases hop_mem with rfl | rfl | rfl
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | false => simp [stepAnd2, hsv1] at hsome
        | true => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
          | w i2 => simp [stepAnd2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepAnd2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, _ | ⟨k2, _ | ⟨k3, rest⟩⟩⟩
    · simp [stepGate] at hsome
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 =>
        cases b1 with
        | true => simp [stepOr2, hsv1] at hsome
        | false => cases hsv2 : svGet mp k2 with
          | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
          | w i2 => simp [stepOr2, hsv1, hsv2] at hsome
      | w i1 =>
        cases hsv2 : svGet mp k2 with
        | c b2 => cases b2 <;> simp [stepOr2, hsv1, hsv2] at hsome
        | w i2 =>
          have e1 := heq k1 ⟨i1, hsv1⟩
          have e2 := heq k2 ⟨i2, hsv2⟩
          simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]
          rw [e1, e2]
    · simp at hin_len
  · rcases inputs with _ | ⟨k1, rest⟩
    · simp [stepGate] at hsome
    · simp only [stepGate] at hsome
      cases hsv1 : svGet mp k1 with
      | c b1 => simp [stepNot1, hsv1] at hsome
      | w i1 =>
        have e1 := heq k1 ⟨i1, hsv1⟩
        change (!(w0.getD k1 false)) = (!(w1.getD k1 false))
        rw [e1]

private theorem reduceGates_len_le (nextW : Nat) (gs : List Gate) (mp : List SVal) :
    (reduceGates nextW gs mp).2.length ≤ gs.length := by
  induction gs generalizing nextW mp with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    simp only [reduceGates]
    cases (stepGate g mp nextW).2 with
    | none => exact Nat.le_trans (ih _ _) (Nat.le_succ _)
    | some _ => exact Nat.succ_le_succ (ih _ _)

private theorem reduceGates_eq_len_indep (gs : List Gate) (nextW : Nat) (mp : List SVal) (w0 w1 : List Bool)
    (hlen : (reduceGates nextW gs mp).2.length = gs.length)
    (hw0 : w0.length = mp.length)
    (hw1 : w1.length = mp.length)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (heq : ∀ k, (∃ idx, svGet mp k = SVal.w idx) → w0.getD k false = w1.getD k false) :
    (∀ k, (∃ idx, svGet (reduceGates nextW gs mp).1 k = SVal.w idx) →
      (foldWires gs w0).getD k false = (foldWires gs w1).getD k false) := by
  induction gs generalizing nextW mp w0 w1 with
  | nil => exact heq
  | cons g gs ih =>
    have hg := hfan g List.mem_cons_self
    have hgs : ∀ g0 ∈ gs, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 :=
      fun g0 h0 => hfan g0 (List.mem_cons_of_mem _ h0)
    simp only [reduceGates] at hlen ⊢
    cases hopt : (stepGate g mp nextW).2 with
    | none =>
      exfalso
      simp only [hopt] at hlen
      have hle := reduceGates_len_le nextW gs (mp ++ [(stepGate g mp nextW).1])
      simp only [List.length_cons] at hlen
      omega
    | some g' =>
      simp only [hopt, List.length_cons, Nat.succ.injEq] at hlen
      have hv : g.op.eval (g.inputs.map fun i => w0.getD i false) =
          g.op.eval (g.inputs.map fun i => w1.getD i false) :=
        stepGate_eq_indep g mp nextW w0 w1 g' hopt hg heq
      set v0 := g.op.eval (g.inputs.map fun i => w0.getD i false)
      have hw0' : (w0 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw0]
      have hw1' : (w1 ++ [v0]).length = (mp ++ [(stepGate g mp nextW).1]).length := by simp [hw1]
      have heq' : ∀ k, (∃ idx, svGet (mp ++ [(stepGate g mp nextW).1]) k = SVal.w idx) →
          (w0 ++ [v0]).getD k false = (w1 ++ [v0]).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk1 : k < mp.length
        · have hk10 : k < w0.length := hw0 ▸ hk1
          have hk11 : k < w1.length := hw1 ▸ hk1
          rw [svGet_append_lt mp _ k hk1] at hidx
          rw [getD_append_lt w0 v0 false k hk10, getD_append_lt w1 v0 false k hk11]
          exact heq k ⟨idx, hidx⟩
        · by_cases hk2 : k = mp.length
          · subst hk2
            rw [← hw0, getD_append_eq, hw0, ← hw1, getD_append_eq]
          · have hkgt : mp.length < k := by omega
            rw [svGet_append_gt mp _ k hkgt] at hidx
            cases hidx
      have hrec := ih (nextW + 1) (mp ++ [(stepGate g mp nextW).1]) (w0 ++ [v0]) (w1 ++ [v0]) hlen hw0' hw1' hgs heq'
      intro k hk
      have hk_eq := hrec k hk
      simp only [foldWires, List.foldl_cons, v0, hv] at hk_eq ⊢
      exact hk_eq

theorem essential_drop {n : Nat} (i : Fin (n + 1)) (b : Bool)
    (f : (Fin (n + 1) → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (h_eq : ∀ x : Fin n → Bool, f (insertBit i b x) = g x)
    (x0 x1 : Fin (n + 1) → Bool)
    (h_diff : ∀ j : Fin (n + 1), j ≠ i → x0 j = x1 j)
    (h_ess : f x0 ≠ f x1)
    (y0 y1 : Fin n → Bool) (h_nc : g y0 ≠ g y1)
    (m : Nat) (h_sub : ∀ t : Nat, HasCircuitSize n g t → m ≤ t) :
    ∀ t : Nat, HasCircuitSize (n + 1) f t → m + 1 ≤ t := by
  rintro t ⟨C, hC, hsz, hev⟩
  set res := reduceGates n C.gates (initMap n i b)
  have hfan : ∀ g0 ∈ C.gates, g0.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g0.inputs.length ≤ 2 := hC
  have hinit_hlt : ∀ sv ∈ initMap n i b, ∀ idx, sv = SVal.w idx → idx < n := by
    intro sv hsv idx hidx
    simp only [initMap, List.mem_ofFn] at hsv
    rcases hsv with ⟨j, rfl⟩
    by_cases h1 : j.val < i.val <;> by_cases h2 : j.val = i.val <;> simp_all <;> omega
  have hinit_map : ∀ x : Fin n → Bool, ∀ k,
      (List.ofFn (insertBit i b x)).getD k false = SVal.eval (List.ofFn x) (svGet (initMap n i b) k) := by
    intro x k
    by_cases hk : k < n + 1
    · rw [getD_ofFn (insertBit i b x) false k hk]
      unfold svGet initMap
      rw [getD_ofFn _ (SVal.c false) k hk]
      unfold insertBit
      dsimp only
      by_cases h1 : k < i.val
      · simp only [h1, ↓reduceDIte, ↓reduceIte, SVal.eval]
        exact (getD_ofFn x false k (by omega)).symm
      · by_cases h2 : k = i.val
        · simp only [h2, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, SVal.eval]
        · simp only [h1, ↓reduceDIte, h2, ↓reduceIte, SVal.eval]
          exact (getD_ofFn x false (k - 1) (by omega)).symm
    · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
      rw [getD_ofFn_ge (insertBit i b x) false k hkge]
      unfold svGet
      have hkge2 : (initMap n i b).length ≤ k := by simp [initMap, hkge]
      rw [List.getD_eq_default _ _ hkge2]
      rfl
  have hinv : ∀ x : Fin n → Bool,
      res.2.length ≤ C.gates.length ∧
      (∀ g' ∈ res.2, g'.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g'.inputs.length ≤ 2) ∧
      (∀ k, (foldWires C.gates (List.ofFn (insertBit i b x))).getD k false =
        SVal.eval (foldWires res.2 (List.ofFn x)) (svGet res.1 k)) :=
    fun x => reduceGates_inv C.gates n (initMap n i b) (List.ofFn (insertBit i b x)) (List.ofFn x)
      (by simp [initMap]) (by simp) hinit_hlt (hinit_map x) hfan
  cases hsvOut : svGet res.1 C.output with
  | c bv =>
    exfalso
    have hy0 : g y0 = bv := by
      have h0 := (hinv y0).2.2 C.output
      rw [hsvOut, SVal.eval] at h0
      rw [← h_eq y0, ← hev (insertBit i b y0)]
      exact h0
    have hy1 : g y1 = bv := by
      have h1 := (hinv y1).2.2 C.output
      rw [hsvOut, SVal.eval] at h1
      rw [← h_eq y1, ← hev (insertBit i b y1)]
      exact h1
    exact h_nc (hy0.trans hy1.symm)
  | w outIdx =>
    have hlt_len : res.2.length < C.gates.length := by
      by_contra hnot
      have hle := (hinv y0).1
      have heq_len : res.2.length = C.gates.length := Nat.le_antisymm hle (Nat.le_of_not_lt hnot)
      have heq01 : ∀ k, (∃ idx, svGet (initMap n i b) k = SVal.w idx) →
          (List.ofFn x0).getD k false = (List.ofFn x1).getD k false := by
        intro k ⟨idx, hidx⟩
        by_cases hk : k < n + 1
        · rw [getD_ofFn x0 false k hk, getD_ofFn x1 false k hk]
          have hne : (⟨k, hk⟩ : Fin (n + 1)) ≠ i := by
            intro heq_fin
            have hki : k = i.val := congrArg Fin.val heq_fin
            unfold svGet initMap at hidx
            rw [getD_ofFn _ (SVal.c false) k hk] at hidx
            dsimp only at hidx
            by_cases h1 : k < i.val <;> simp_all
          exact h_diff ⟨k, hk⟩ hne
        · have hkge : n + 1 ≤ k := Nat.le_of_not_lt hk
          rw [getD_ofFn_ge x0 false k hkge, getD_ofFn_ge x1 false k hkge]
      have h_eq_out := reduceGates_eq_len_indep C.gates n (initMap n i b) (List.ofFn x0) (List.ofFn x1)
        heq_len (by simp [initMap]) (by simp [initMap]) hfan heq01 C.output ⟨outIdx, hsvOut⟩
      have hf0 : f x0 = (foldWires C.gates (List.ofFn x0)).getD C.output false := (hev x0).symm
      have hf1 : f x1 = (foldWires C.gates (List.ofFn x1)).getD C.output false := (hev x1).symm
      exact h_ess (hf0.trans (h_eq_out.trans hf1.symm))
    let C' : Circuit := ⟨res.2, outIdx⟩
    have hC' : FanInTwo C' := (hinv y0).2.1
    have hev' : ∀ x : Fin n → Bool, C'.eval (List.ofFn x) = g x := by
      intro x
      change SVal.eval (foldWires res.2 (List.ofFn x)) (SVal.w outIdx) = g x
      rw [← hsvOut, ← (hinv x).2.2 C.output, ← h_eq x]
      exact hev (insertBit i b x)
    have hm : m ≤ res.2.length := h_sub res.2.length ⟨C', hC', Nat.le_refl _, hev'⟩
    have hszC : C.gates.length ≤ t := hsz
    omega

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn2) rows

def c_Kw_0 : List Nat := [
0x400000000000000000000000000000000000000046c00000000000001a811a85144680000a200000000000000000000000000000000000000002ec0001a705d02144660000000390000232000050c172142071800046200005c00000001a6000069409800011804282120b70d200e401a0190100024008007002800800200c,
0x4000000000000000000000000000000000000000000000000000000000011e86bc00005900005384780bc043818429a00000008ec00003f00006b800014c000052c10c14a073000000023a11c88e00c00e50d680002921ac0368520044000000000035610b0a382700002370d506a428c00000000000000000000000000000,
0x40820c1075000000000006002fc48a244038000000000007481bc17c0000d986c807400012183a036204007381b817a0880000544000242120890047e000000000000000000008f800000000000000000000000000000000000018800000000000000000000000000000000000000021a0000a8000000000000006c029e10c,
0x40000000000000000000000000000000000000004900000ac000022000000000000002470db855c11209e00000000000000000558000000000000000000000000000000000000000000000000000036c1550da800000004d000000000015402281cc21e0240da0000000000123054c00009d000000000015200004380e4071,
0x4000064009893003e11708b0000000000000056c05a0eb02d00000000000de80000000000ad005818801e0000454228113061800000011202706f02221bb0dd092c3721590000928000063000000000000000000000000000000000000000000092400000000000000000000000000000000000000000000006106e0000000,
0x40002530e287103860000000000000000000057c00025202380001da000000000000000000005784a22500000000384000000000000000000000000000000000000000000000000049e0000e0809800005b00000000001c000006fc00015d008893804a24d0000464000000000057008c1be04f800000011800000000000ec,
0x400000000003182c61cb00000004ae00008d000000025600000003940000b105842c01c900003b80001c80e380004aa0000000000000000000000000000000000000000000000950000000000000000000000000000000000000000000000062800038c0000000000000000000000000000000000000000000000000000000,
0x4116166000098c3ae000000013c1141d608e09883aa0000ea09843a61d20e8874000026012f89784ba0000000000000000000000000000000000000001cf00000000000000000000000000000000039c00000009702ca1cd00000000000000000000000000000000000000012d800000025a00005904b21cc00000004b011b,
0x40000000000000000000000000000000007800000000000000000000000000000000000000000003b800000000000000000ed80001de16a00000000000001330000000000000000000000000000000000000b487682d000000007640000a002401984ca0650b380004c80000000474000000000076005c07503a0000000000,
0x40000000f4832800000013a89d04e616f00004800600f108f82883d00c913900001180000f389c400016e0f300000000a1017879419007803b800000000003385b423c27000009bc18e26e00001240ec1e40f185b02d61e202e00004da26c0f080003c01df0ef077400026b00009a84d226813380000000000000000000000,
0x44fa00000007b83da1ec0f5800000027c00000004f60000000000000000000000000000000000000000000928000000000092000000000000000000000000000000000000000000024600000000003d4000000000000027a0518000244000090800000000013c89e000000013b80004ec00000000000000000000000000000,
0x43ea08d00007d0000000000000000028a00007cc0282890938a200000001438a183e400000d07c42e8000000000000028500000000001f000e800024c0000000a1050600000000000241ef05300000000000000000504000000003c14a0f2000000000000000000005020000520a004fe00000009f82e61720b885c0000000,
0x40000000000000000000000000000000000000000460001478000000000000000000000000000000000000000000000000000000000000009407e03ee0000000000000000000000000028e02e80003ec0000000000000000000000000028d14600000000001458000000000000000000000000000000000000000000000000,
0x453017c06605ec52e200000000052c17a09587fc52a00000005e42f000000000001961fe00007f400029414984a82ee1fc149000000017609480000000000ba87ec120000148823c000000000000004e068018800000000004703d00001fa07980003f20000000000000000000000000029000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000000000002040000000000000000000000000000000000000000000000000000000080c53a00000000002fe000000080853800000005f840217d0000000000000000000000000000000000000000000000000000000000053629a14c8000000000,
0x40000000000000000000000000025c000105800054c0a803e0a940000930688608548051053800041400000003dc09400000000001a02a300002485442a115001080f6000104800053e0cf03d082040e181000005c0a007906700ec19a18009680000d229e096081800000007b0000000000102800012200007a8000000000,
0x442003210780000000001558000554000000000000000000000000000000000aa40000000000000000000000000000000000000000002a806984bc0000000000000000000000000000000000000000000000000838152000000000041a000000083000000000003481f000000000000002a700000000000000000000000000,
0x400000000000000000000000628000000000000000000000000000002b4159800042e00015900001ac0530c4885800009615884c442a04b010885000000000001ac310187000061830a2b000001480000d50000254078213157800055c04307c82ac00013010902a800000001501a81a80000c208441282ad000060c558000,
0x406602b036000000000002a0ae80000ae07d8ae40000000c7800000000015c02b456e2b6000000000000000000000000000000ad40000000000000000000000000000000000000000000fa0c704c8000000000000000000000000000000000000868000000000063431818b000000043200000002b0000218000035c0fa000,
0x400000009a80000000ff000000000009a04c80002680000000aec32200000000000000000000000000000000000000019000000001b0000000000026602807f0000000055000000000003e00a80001fa00000000d413007f000000003600000001f800000000000d0020000057800000002c01e83f0000000000025c000000,
0x400000000000005962ca00000000002c91640b1c0000000000b1858a000000000058821d1618b085822c006d00000002bf000000000013610e0000000000000000000000015f0af400000000000000000000000000000000000000000004415e0364000000000000000000000000000000000000000326000000086c000192,
0x400021e02f002800600b00000000522d50000b5000000000000005a6000000000000000000000000000000000b48000000000000000000000000000000000000b4400000000000000000001680000000000000000059e00000000000000000000000000000000000059c00000000000000000000b3400000000000000002cc,
0x44502ea113866c3342e90cc86605d01970cb0b9c000000000000000000017304e81601021130b9427222511202041b809b172036c100000000000000000009c088c444221171888043e1950ca01585c413717080385c00380000b7c06e03608080005bc10000e0b745b82db00000005b42d916c0b5c00000016b006000c008,
0x420c14106f8378104000115867c16410508202c40002fc0000bec2800dd000000045419e09f8be833a2f90000000000000000000000000002c0be05ee2f617a8bd05e61031148000000000000000000000000000000002f21788bc00002ef17700005da0000000000000000000000000019c02f84f827a13c09d815c5d82eb,
0x400000000000006081080000000000000000000000000000000000000000000000000000000000000000011682d400000000000000000000000000000000000000000000000000000000000000000168000000000000000000000000003030d10c080000000d08c0445800018000000000e017f8bf834010717e80000000b3,
0x4000000000000000000000000000000b6000000000000000000000000000000c1800030500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x445c00000000000000000000000616000000000000000000000000000000000000000000000000000000000000003460e2070800000000000000000000001850c240000000000000000000000000000000000000000000000000000000000042020c0000000000000000000000000061000018380000000000000000000000,
0x8c3461822f]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x461c0001d68c4c438628187000075631216e1eec61a00015a8c445b67bb186800036231016d1eec61a0000518c3c5a87bb1868000c5030e160188857e30e03398945820060140d0853a6271611c7803603a02e8dd855862910e1d481fe06e16a8ea857278616e82885b261b161987458a61f163988459062b1650000f7630d,
0x476c3181d68c4cf7630d0001e1c54e30e16998a061c0001e40c785a4628187000078c31d16898a061c0001e18c705a0628187000077e31b16798a061c0001de0c6859c628187000077631916698a061c0001db0c60598628187000076831716598a061c0001d98c58592628187000076031516318a061c0001d78c50588628,
0x400809f01e82840561a9178069c5dc5bd14296d85021af09b06b401a1ab01b9c7803675207f8a9c61c1b11880eac6240a31878ed062e3af18a1eec61a0003c38aa463e05325785601480040d1007c13e13205080c83522ef0d38bb434a2ec2df8a24b682800d784d835a00d0d580dce3c01b3a903fc7563120518c3c362310,
0x435e1363a903fc3623101d58c4814630f1dd8c6476031515a8c44000787190807c34e24a0d28374346081257014c14800405080d013e0330d48bc4b742842dc8a0835e1360d6803435603738f006cea40ff1538c3855231f0d88c407563120518c3c7663161d80c54f7630d0001e1c55632000f86943701a304092b80a60a4,
0x455a2f51558bd05522f31538bc835c2f915a8c44f7630d3c38c840002b21910b60f0e32100009fc6402d73c38c8400017b18f8b58f0e32100001bc61c01f0d486e434e0de0d28374346081257014c1480040508ae813e0332e10a28b72283156068c5563201548c7c54e30e1578b7c3560371588b8035a00d38f006c5662e1,
0x400e00a087800800071e1878c4400820b192806042225f107897841a25d105897000021229a0c9007027d0cd89ec0bc2730ee09d43ba2770ef09e43be27f1901e1c64200003815fc2f23230cd89f007017800409ec06c17701a9e1c64227f19005ec63e00003805b82e01720ba09c84e827613c1c7c6221a31588bdc55e2f6,
0x4b3a328003042c1c610709f042433a41b0ff002001600304684344445170b0001c01410f0010000e3c30f18b801041420c1078c9c00c10905b841c27c4170fd8020016003046843444210b10f945c2be007005043c00400038f0c3c626004105083464c17420a012c01000b083001800608d086888021621e084864ca2e1c8,
0x441a3261058c9400a09029a0c9065a06218f055462c15218902f86200bd18700fc2ec0080bc8c8c426009087800800e00a38f8c444f21df13b87784ea1dd13987702ea0e60b981b42e20bc0b7821c9322b6245062490418523f04bc8f81832bf083c8f403103500040da2b70bd8c7c0de30e0000ddc0e03791bd8dfc70e394,
0x463e17c18a07f484414320c850821800608384f821219d08588a40e20df1be83ac96a01a1c3057497c133052015c4161c928c895441a11928d895841e11a28f895c0de30e3dd8c345643221dd8c6476031500006bc21c2110bb8024622006086850c20e13e084867421622921185f001000b0018234a2e161108006041e327,
0x46f817119580040da0d403580c49000e923d821c0de30e0000ddc0e037c0b78ca807027d0cd89ec0bc27f1901e1c64200003809c84e827613c05e4652006085842421210808382d882403008684dc00800b0048c4400608d18700fc00e00a0878008a2e16100006bce3c21123d85dc64600103586240da0d4245855490010d,
0x40de30e3dd8c345643221de0c687683171d80c5479031e1dd8c647663161d78c5075a3130bd8c7c0001af1bb9c7842232e00081b442e06b01892302ac47b07301bc61c0001bb81c071017519680040da13003580c490810e23d81b40de30e0000ddc0e03800b98cb000206d06a01ac06248006011ec17806f18700006ee070,
0x40d800103580c421a13723d8c8c012311294096c2ec0080bc8ca44e61ea13a87ac4ee1ec13c87b4b3a3281bc05649600961bd05689640ae1bf056c96c0fc1c3057497c1331ca83b499a0d90b78ca82e232b1be83ac96a01a0b98cb07021be25c83f42ea32d038837c71215e26084d0148057003802821e00229a0c90426009,
0x443c413084884c01200038f084061c10b197802c0060f400480988601a8209842000e00a0028240a68324109802400071e1870cb0212323005800c1e800901310c028a41305b001c01400504814d06482130048000e3c30e196041c62200608586a42121a808385148620f4001002c00a29b196818864224624c82b091a217,
0x400e00a0378c380003770380dec6f817738f1048832008105083466600b0018a4800a293000001883200828e8c50664001035860c0da2b123e82f490c1b518885d063429a20a012c83e0ba0378c380000701bc8e082ee1070048cc403020f111083444220b110084c01200038f084021a3301710838030009013083443e20b,
0x401233120c03888260b60038028a6832410980240de30e0000ddc0e03791bd8df07043940bb9c7842010719a80040d603103682b08f603f24c018861e0f319603d08260b621805140de30e0000ddc0e03940bb94d420e00319a0c9800a03018902f861c03f23f04bc8f403103500040da0d4240043462833228e0728a2e15f,
0x442232e1ca83b46ec111266836495c053052015c21e00224c018865809029a0c9042600938f80d40de30e1e40c787563123dd8c3456432200004182ee07000286bc668018107858041a15f1058720000212108145c66600103580c40da0ac23d80fc93006218780c0658090002002c00633428b858041c0181068ccc416055,
0x46f237b1bf8e2c2ec07119c04945600b21a4818c35801f0d584143521400d3837834a0dd0d1820496a01a0d88c4076031500006b854c2a81550ab055c5b90528ccc6662110b0800042451719b801821a22f0858424212108000041821c41319b0018216109084842082403028b8ccc61c03f23d00c40d40010868cc00da0ac,
0x40de30e0001c786f237b1bf8e2c728177035001465032913c87b44ee1ec13a87ac4e61ea0bc0020b3a3280ba8cb42e632c0b88cac2de32a0388ce02f631f0000d0c6f83771bc8dec6fe3801c38e207163940bb0ce401016f01c85cc1381750ab85c40de17912111f4422483109923c43247f10911ec42017b18f8000686377,
0x401271f01a802420c2b219106c46203b618c0ed062e0a31878f2063c3ab1890000b6617703881a855c37b1bc8dfc71639419c001820e04b085838c21a23508482dc82a08e20d85dc84e29c20b84a062206e18b891464624718982fc8fa211241884c91e21923f88480e000103682b0930062196024021e00229a0c90426009,
0x42f231a0aa0c60088211062883c2c4486159121042a51c0948e0c3e83810f90c500e25bf0f996f424c4801578ac016434f0e00d342b837d0f786b003e5b919986ac20a1a90a0069c1bc1a506e868c1021af06f92ec31e4b907e8290008002005827c26a00519417441e42a70b78aa42e02ab0b88ab42e40a1056801c014213,
0x48f6210004841854e16f15485c055617115685c81420ad2d9028ce3e0351590c883623101df8c6c7663161d78c5075a3130518c3c79031e1d58c480003770bb81c462200608688d82161a921883d000400b0848c8c20e311002824000e00a0878008a68324109802400071e0040c3865833300c082c4b220d0e5948852e520,
0x461e3af18a0eac6240002d98d0c68c1ad19187b86f63382db02946f00a42da03c46fc1f01c507dcb741732e307d85600b21ab070c6941bd1a303a86880c30d6007c3561050d4850034e0de0d283743460810d7837c98419225b03f09640ae258025814800404f84d4ba20f21ca86389300621960ccc55e27d18786c00d6031,
0x405247d034961c0d44830c385ec63e0001bf0de02ec38e1bd01c00da33b003041c17410b05c10785304180fe043426e52312d147418a10f0010000e3c00818a8c6c00a1081088ce800c10705d042410810d0a1042c17041e0bd90702544180bb000021c31518c8c6c006338002029415c09f15c12cc1d44ae026828415a0a3,
0x46782b107896d414806f1870ac86440003a90d0c68c34503811e86f037719f003048e26a12289a4486268120899c47e266000092065a56819e8ca44f213d13b84f04ea13b13984e8f0e32100001c02f233c19485e001027909185d418227506305c40de27302d85bc0722770b685cc13859707c924c31a58302111fc1f0581,
0x461a2b219100003584b50d20c3c142341001850435e13f043050c29613d0a4916441845103d913419e0000a20d2469a35518a84e807a340006091c4c02450e9090c3a22410e808fc39e0001240c38a9633f0788d101862b005912c012c3ad1898000b681ad0528c8c09058101489f033806c00086b464606b01896c8146179,
0x404e09e00202846821a708a86a422c1af02b82940341a508c06c46203bc18d0ed86300a31878ec062a7bb1868ac86440000d612d497230f1a1802c0120ca00280c08300e220982d800030f18a80180045160838d0803e1a306106ac2204b101512bc1f41a708a86a422c1af02b82940341b11880eb46263ab1890ec062a7bb,
0x428410b05c084418a20f0b110702545200bc90602ec51c094800801610f001084c01271f014000000c31518c8010010338003043434e10b05c84242824250bf10741964190650020016005018104c66c1071a1145c66e00319c084c01210f001001c0143200760c680b43180120c5003c71f01b86a803e1a30df93001304ba,
0x441e164108858ca5020129007fc6400ec18c009098009825c005013c00405080f096405918904a041a194105864c84a14420e821082c0b710980240120262098d0421e00238f80a000e0671de0c687683170518c3c75e3140000c381481ab002842466c33608382d800010e2098d040aa20a00c041800c109042083439610d,
0x40e234600405d416217308201c000206d02109e414227709016080cc58808f96404f217b18f81bc61c0001a68d5468e37a0bb05b82e017803509f468834400480988263410878008e3e028003819c00030e0868d1466021109b8000e3c0080868d1018a51c0fe084065e41905c1c7c050007033800061c315002842c684018,
0x462a2b21910ed062e00004f85d890017813b8d2407027b06389d418c584028960c08406c00081c468c06b01d89cc68e16f07485c418027f19001bc61c00018a0df46f417624005e04f827813b0d2001017517405cc5ce17b18f9e1c6420000bb05b82e01781398d1c01017505885cc20817b18f80002ec16e0b805e04f0276,
0x40341a508c12e00281ab00f12d001e1a30df92e804e37b00896dc1f617b18f81bc61c3af18a0ac86443b618c0ec062a3b418b9eec61a1b11880ef063400018a027c9661762400d2831048408701c000217200401b40a21750cd16140ec38000996f007a16f07485c418006b01d8df00385b801981bc61c17b18f9e1c6423b0,
0x44882400a18d2000003705380f419e03901d114c0b044c072912004200001d0d2469e34409d8d100101750ab05cc20848d10c01c000206d02896140ee2781a409dc69227d1a201ac0761790a885c418016f0748df00385b80198e200b85c404c8d2002434c0080d5008c4c004c0d181d41ac00f86a422c1a708a86bc0ae0a5,
0x43821a50de12fc3204b301e06c46203bb18c8ebc6280000d6068834c1ae0d5028469601f0d583b034e1170d183089800fe25b825c96202a050001035e05705283f435224c0d284603623101de0c687663161d68c4c14630f3dd8c345643221da0c5c0001ac04f17106404b91a4803048e2e511f88944920170001d48078242,
0x400031905206ac61c31018a8d3c00003715180e41a000001d0d308a203c2aa8d3807e30f01811e812600419c0ddc622009083001c0144131a0843c00451719b884c01271f01a800063217718a81c469a11f2c488504f819c03500042f233c03684c05622882de804c0de30e1590c880001ac1c01214ea434d0380d3003e1a9,
0x414630f3dd8c347683170000c64ea403d0bb06b070007003589f414834c001850c29013f036050417644800b11405483450240d34698581069921036647c01c851400a0003a900f435838003801ac4fa37818804e827816f1a8012c20c0060848cd882a08e0858d08008338003802821a34500480988263410878008e3e037,
0x427a14909d839489a0cf0ba81c02e60401a400b890003b2c202506f801c2dc01f496a01e18a8d3c626059188807461e1100d50d2c34e1171bd80446f200e0d1830896e0972db80ac96603c2da80c896202a25783e81400040d7815c28a00504f80f4b7a0130bc8cf02f631f1590c887603151d98c5875e3141d68c4c756312,
0x462a3af18a0eb46263ab1890ac864400018c9d4807a1760d60e000e006b13e8d444d657e1078d0c6723890af0e182ba3760888df41d637e0ad8de02b237a0ad0e284a439507680002ec38003589f495e4b125992d096e4bf260130c9981af1a8000c2862390a088e027e237225082068e0662c182a88fc06f0b800202de350,
0x463e1b11880ef06343b018a8eac6240a31878ed062e2b21910eb46260000d606a89621761c00d3003e1a90dc86bc6a01a50dc06ac20a1a706f068c1024cd06c93083244c109a12f82664b607e12d40344b205712c012c4ae02982906982a70f88aac50c2af14396f40261b11880f2063c3bf18d8ef06343bb18c8ecc62c3b0,
0x43544b10520cac03e1af0df068c2b04b907e92b80a61a5089069c2261a908a06c46203b418b8eac6240000d606a89623810528ca801017519685cc65816f19505c465617919e0e242bc3760888df41d607106f86b803e1a304093042684b500d12b80a60a4002027c07a2a70f896f40261a5089069c2261a908a028405417b,
0x48301fd000043821810618a0c6001232500c083c64e20d193082c64a30e01f8c582a431005e8c4817c47a018920830a47c0c191f825e2130049c7c06a0000bb8dec6f237f1bb884000806b196094c9942bc0d1007c13c0040d7815c34a1120d3844c35211405080a878c31d0d88c4014630f3dd8c345643221d68c4c0001ac,
0x421e00200380286ec1111c189386fa0eb1bf056c6f01591bd056872a0ed038837ce3e0350d7007c2ec34c0d1856070232a266836497618f25b03f096a01a25902b895c0530520cac3521140d3844c34a1120378c383623101e40c7876c3181d98c587603151d78c5075631200006b03544b1193001821208408582e083817a,
0x479031e1d58c480001770380ddc0080a50040ca815806c00092600c406b0188cb066647b01f8c3c1e6002005801c0144131a0843c00471f01a81bc61c0000bb81c06ee0041ca002064e0f3001002c61c3330048c9463215318a843465a06224284c09020d424c82b00d80010358cb000a3340838cd421a3302098d0442232e,
0x435809f195801013e0fb052806896402c25a018c14630f1d78c507603150000280b6e3471a486b464e1f81b0871c5600b20d6007c3561ba0d783b4ba01f918783cc728327001002c00e00a2098d0421e00238f80d495c053266836434e0de15585c434608115385bc34a0dd15485c035214015685c8b640a30d88c40564322,
0x495e0fa050001013e32b0d7815c14a32c0d88c407763191d98c5875e3141d68c4c7563120518c3cf7630d1590c880001ac1878cb4016003079801406051719b904c682213004843c0040070050c3837400917e9c7c06e1aa19312c012c4ae0298eb46263ab18900003580a51960d0c97001425a003c7683171d80c5400030f,
0x422c1a708a92e00284b400782780080a1195868c1844b119306bc0ae0a519606c46203b418b8ec062a0a31879eec61a2b219100003581aa197045c34c34b25b825c35e0570528cb03460c22588c987663163dd8c3456432200006b03540a1195807c3521c10d3845c34a1bc0d1830835611025f864096e09725980f096202a,
0x462637a1a48d1c4fa31d00405bc49017302005d40e4171011925856848001d921004006a00085e467837c00e16e006638000996f007a392147973857a17b18f81bc61c3c618e8ac86443b418b8ec062a00004f81b02ec07019300040d60aa0388d348fc0bf03681080de30e0000c546323131bd160c2ee31000f86942301a9,
0x46282b21910ed062e3b018a800035809f1898d2468e33019481c445427909e89dc27827509d89cc2741780ce1e1c6420000d61d4856027c19580202f21510b883002ea0b10b984102de0b024086100e03260bb8c400da04213989b44f207713b81d8b040662c202806f801c2dc00cc2f631f1d80c54564322000027c62a319,
0x46860420360c98b0411d0bb8158f0e3210000de80e031304f89ec66a32603681082ee2272c10318f0e3210000de80e009f13a8cd005206c19316003c617702b1e1c642000038027c62237813d8c7465627d18e8ac414a75300d9c7c0500070338c3c65a31400f12d001e31801212e002837b00896dc1f64b202c86a865c3af,
0x4b0411d0bc81784ee07613c81dcb081e43c38c8400031504f8de863227b0b705c062635019c002419400504710601c4414025800062a3190030c4020e34c00000dc14c03903c91440c044a02f800007434d01e0d1827a34b001850c45a14107004fc10413d05a85e40bc1450029d4c03671f01b1e1c64200013e09ec27416f,
0x475a3133c38c847683170001d4827413d18a86b413e0391bd091c4f827b1a9801821a23008485042160b920b0a448320ca20e832c0103380028c4000e00a087800800031538f0c646241061a900182120b70858d0821a34520b84a061e0302098d0421e00228b8cdc4260090000c54e3c31208300146203460bb8c400e0335,
0x421c48d10c121431038000996f007a38802e171013217b18f8ef06342b21910ed062e0000b7027c2e01780bb01c469a3460bb8d340e031d1bc8038b6a06b25800546880cd2a6013862034c0830d4862635013c81dc4ee0760b88c1cb081e40b78d0c2f205e18c011caa8092228818069801025c005000e00a38f8400564322,
0x44ea13b13984e82f03503c38c8400016e04f85c06f427c13d0e282ec35501c09e45d627717509d444e27317489fc64078719080004f427c0bb8d5033017200409d80701750ab89e43d248f0c5964c31827519a01b064c0711a689cc68e78719085ec63e27f19000004f416e04f85c06f427c1c505e02ec35000405d42ac173,
0x431c4810c2092402e14500280ec00e07019489e427a27709e09d427627309d1d4c5bc4b4007933043637c00e16e0066394079174026a7871908f2063c2b21910ec062a00004f85e46aa3550bb8d507161272e386449841c40d60cac5643221df8c6c00075213d05b813e1701bd0d5c56027c1a80ca40e222a13c84f44ee13c,
0x48263411870ccc426009087800800e299004841865a06238f80d46361b50bb0d3493218e2438acc70408c2df04c87280f22e804d42f23551e40c785643221db0c6000016e04f85c00e2329001850c2a014112084fc48013d11f84ec47c46515480d800003915515a067a32c12a06a865c1ad0090d844923490a880f433e499,
0x448a13912182bc4821010040cf4ea601b38f80a000e2040000cb028634d00000dc0f403d03411342944470d5000069203a1a100e028233300000dc0f403d034113410a447085000069203a1a100e027e324046800801630e199945c66e00504814d06482130049c7c050007102000065800819e802c00608d00280c0a2e337,
0x45c6141112051400a0003a9050827403c09f09046523290b883002de0e924086106f801c2dc00cc7603151590c8800009f0388d5c00003705380f40d045302c111c13613a00184f467a14119984fc6480001a48d3469e03a0a205086840381ab000006e0a601e81a08a2060223851800034d01d0d0807013d19e8d2007a2fc,
0x47663161d80c5400003d1a40d2c35a35b00609143a42430e889043a023f0e780004902462a58d680ca244006155012423f06d11440c013c00185046b024119484fc07c24308e113c09255307b051400a24900b8000ea434d1a5050848c13a01e00e46b200c1228b9047e223124805c00075212300f04842400a08d6000613d,
0x46f427403505c46b60181088c0441e3001068bfc416055004809820c0062098d042160b408482cc4260090878008e3e0370868d1435432e1878cb435a35b1a508246920cf01e01fc89e1ad22603942740030a1889428222309f826827a0da0a280140002463a908fc6b8004050825c13e00f0528bf896c04525a804814630f,
0x435432e1d80c540001ac03601c08f831904f8d7c69e31100e8c6004831400f12c40d64b800a12d001e09e00202840640a51960c3c65a1aa1970eb46263b418b8ec062a0a318780003585b51af06d89180ab0bb0cec0d800103583580de30e0000de06f437e1c70c807125900380d7400206d07c01c420647e03781bc61c000,
0x496a01e24984c490618618a8d3071e0221bf806462201d2e5810cb7603425880a814000404f8d7c14a32c0d50cb800e0671878cb42f233c03500042de0391590c882f631f1d80c5478631c1d98c5875a3130518c3c0de30e00006b020e5872cb81b02e007023e0c646c034f18881b862801e0bb0c9896800f0528cb061e32d,
0x492613124186187000131c780886fe0192de0150b960432dd80d014000404f805097202418c8d802de03923e834c0d40010bc8cf014a32c0d50cb80da0291bc8038b6a35e0bd8c7c5643221da0c5c78631c1d98c5814630f0378c380001ac0839604b0e5970b801c06c203b24081c46f801c0bb0020b7007d0ba83042e609c,
0x477e31b1d78c5000075212186b02740a103816042e23611a305e41ce17705e91e812631100e8ddc1464b101516cc15a0a000205bc16009f1ab91f01520701b082946581aa1970de401c5b51af09dc2d42790b58ac86443ad1898eac6240a318780003581071a11604b0e59713905c06c00080bb81102ea0c10b98270908020,
0x406e17f25c01506880751ab8488b7a01313e00e0b2618a1c080802ee0be139865491c10f242808c8fc06f01d801c28a0052a6846c2821380a182bc62605925980f07161272e388684ea1e113b85a84f216b13d878862201d0d50cb896202a03500040da0291bc8038b6a35e1da0c5c56432213f8c80f0e3210378c3875a313,
0x468807501d801ca9a11b0528cb061e32d2248d8828a0050a084e02860af188807435432e25880a80d400103680a46f200e2da8d785643221d80c547683170378c3875a3130001d484802430d604e81420702c089f46c600309f81b027a147000051028014209d11246c414f22d82a027800301c000027e08001e8d44630024,
0x400227b0f101b40522790b589dc2d42750f08de401c5b51af0c4403a1aa19712c405417919e09fc64006f1870eb46262b21910000ea424012186b02740a103816046c801c1be80ecb7007d24081c496a01e0bb0d4462a34f18c00909700542de804c70204a2c480bc69a07b228021827c00309e84fc07800001c81e006e17f,
0x401017705e85e41d016f05805cc20817505891f015217b18f80006f03101a209c84f02760b801c46c607124001442ec33b03600046f60112db80ac6fe0192dd80d071e0222e5810c0d60940378c3878631c1590c887663161d78c50000378050961062837d0380d8468e1771aa09c807027d1b185c46c216f01c91f41a606a,
0x46fc38e1c485c0e3c36800c083c34020d115884434220b02a802404c106003104c68210b05a0424166213004843c00471f01b843468a1aa1970c3c65a00012300dc48214209d86b06ce00c120819048a0742aa0140aa0041000092069234d12308f84840371b30d882862fb09d8370890016000051068824611f050007a365,
0x47603150000d104fa34912300e007836a19d81b000206f18700006f037a1bf0e380d41760380da46ba0711b18c842fc3110ba00200aa20a00c083c34020d11588443424241199050096106003043420e10b05a0424166213004843c00427703b09e40ee1430809d4c0ba03b02780006882722c2891806e24109d96406f037a,
0x498204625c80409680630d60d9c4ea2722c58324b220a21a78d106aa0d109d0ca42861012ae85a4b1202f120003069a36609f8c9048a07412181cc6860f52a8010406c000139816cb0207513b81d84f20772c2028047e35c2a58d684920173a9817407604f1590c8877831a1da0c5c78631c1d98c5875e3141d68c4c14630f,
0x435a36b1ac090c2702411120000ea424601e05046ca1ab0a00d948900160a2801447e35c3a9817407604f0000d1048c03d1b403a02f03460b782c08f80a90380da42ee03538f0da02e235b035812871005c1c0004c71e0221bf80646f60111bc8038b880fe2de0150b960432dd80d0b6e02b2da80c814000404f805014a01a,
0x46c61711ad81c000206b02501b40843800098dec02231100e96f00a85b701592c40540a0002027c02827703b09e40ee06f1870ac86443b418b8ebc6283ad189828c61e0001a209c8b0a2742c196201481ab1bc12e06d800405080f013e014052806896402c25c80409680630518c3c75e3141da0c5c7603150000d2468e34c,
0x40ce009013104c68210f0011c7c06e3b618c0ac864417b18f81bc61c3b018a8ebc6283ad18980006882722c289d0b060a418706ac6f031920a907814236f005800c25400519b1074108007033802404c4131a0843c00471f01b800014830e0d58c6421236e1b185c420627703b09e40ee0001a209c8b0a2741bc0c400e236d,
0x409e03d1b40f0c6382b219101bc61c3b618c0ed062e3b018a828c61e0001a209f46922461228dc00160030bd801411c31a02d12e81ae5bf0460e0c0a448702605b801017103785dc0e217503805cc08047f055120007606a00085e46780711b68df00385b803e92d403c06d0210c5469e37b0088c4403a5b701592c4054007,
0x401210f0010de401c71f01b843468a00703396d46bc1aa1970c3c65a0a519606b46d658901796080cc34d0490d180f245103011280be27513a84f000659609216384f013f0428d6854e352153113012214309c95881de55a13295540ca55103a051400a27302d96040ea58405004ec04244901d00e06d41411b29d4c0ba03b,
0x46e23290a1840427e0db0001d4807813a1208db038a326101931c1b052e0e7172804420e00c0e381f220d08c81b000251b0ba884467406b025001067031a02d0e0002631400f0c4c6600711ab92e804e5bc01e92d001e09e00202846de20b02a907c174414025841800c1091b70c600484b81b6002404c4131a0842c458213,
0x463405a18a00786263300388d5cb8809925d009c96800f04f001014236f105815483e0ba20a012c20c0060848db84ea1e500380284260090528cb00120262098d0421e00238f80dc61e32d1bc8038b6a35e1d98c585643220378c3877831a1db0c607603150518c3c0003441390d24b0a5871a3960cb201ab0850430358319,
0x406e3b618c0ac864417b18f8ef063406f1870ed062e3b318b0ebc6283ad189828c61e0001a209c86925852c38d1cb065900d584282181ac1b7802c00617b002823883e0ba20a012c0000060040c40636107198027862c17825b81f8a3c11a2dd006441c0181bf01a841a1190360004a361751088ce80d60d60020ce071005c,
0x4118383029121c09832007605b80104c007f05cc13817702205d40e417101197140b84830c3121004038906b01a800217919e01b40840711b68e0002637f00c8dec02231100e96f00a85bb01a16dc0564b1015028000809f00a12e40483191b88de401c00901316d46bc30f19682946582750f2801c0144131a0843c00471f,
0x477831a1d80c5400034413e8d2448c36f1a78c3c22031100e8c6004831400f029420a4af0dd92c41864b80ae12d00c62af11406b06de10d181842c45871f01b8d1869603b02780f46d07bb18680006882721a4961448c1421a684f4b0e5831a11640356336005800c40000519b1094288108003041c66031a02d12e81ae5bf,
0x498204625a018c35832e0d58cd8b220a21aa882c68612b2c101988b210b223851868c34b2c3022c2780031a603406940f609f82002860af2ae83b8aa82642a9047048400c1208db048a3700a08d9427602122480e807036a01e8da0a9635a11f8d7028a005124805cea605d01d813c4e605b2c081d4b080a00518c3c766316,
0x469c0251c0004c6f801c1bd80440e235726002609740272de00f4b700332db8c9c13c00405080f069836b25900b0b040660a28014ea605d01d813c00e00a38f840048c36f05280689680630378c385643221de0c6876c3181da0c5c7603150518c3c75e3140000d104fa3490d68d1c66c004050825c13e098052806896c045,
0x46ae5bc01e81bc61c2b21910ecc62c3b418b800063058725b827c6d40030a0852827e085000051028413a09e11346a434c0830d4800e00a0001c7862031218c8c546b40cd2a601380700001880d3006e2060830d4807a3402a7859462807118982fc63004424000ec8fe0aa24200800d40010bb0c9827634403681086a8046,
0x489c03e09f000c2820bb2280248aaa04718c8d6862802d2a8024489a352189822827a05f1888138a9e0ce22581e4a9a0cd0a28014ea605d01d813ce3e1001230dbc14a01a25a018c68e3360518c3c7663161d80c5400034413e8d2435a1421a684e807236b010121408806a00085d864c06d0350dfc0325bb03f0e00026071,
0x468e3360378c385643221db0c6078631c1d98c5875e3141d68c4c14630f1d80c5400034413e8d2435a1421a68dac0f444d1a900d800013d1a580f402c4491b800e46d61450029d4c0ba03b0278d1c66c0001a209f46921ad0a10d342743711b105043560000a205082744491b8001014209704f8da896c0452c3022c694049,
0x40e236d1c1023071e0221bf80646f60111bc803862435a2df035cb960432dd80d0b6e02b2da80c862204e18c011c62802d0500010a9a0cc2aa0140aa004104f809c06c00025d8094b160c901e882007203a1a78d108960e4224008427437101d813c4e605b2c081d4b080a038f840048c36f052806896806313a8318b0616c,
0x44ea0c62c185b068e18022583900d60d51c10230b7c0d7050001014a096258830c13e02725d8094b160c91a7829c8a605801b000007203a01d801cea621d0a286b08900211590c880de30e1da0c5c76c3180518c3c75a3131e18c707663161d78c5000013b0a10d100781ad13e8d2466c0bf23f83e02ec36903600040d60d5,
0x40325bb01a0e3c0445cb02181bc61c3c318e0ac86443b318b0ebc6283ad189800014206a18881c06da04424202547000130bb0da40d800118c827cb780540388db4aaa34e25c8040b1202f188813869a36b1230dbcb080a02280530a9a0cc1bc8038b6a0321bd8044b6e02b1bf8064b760341c78088b96043139816cb02075,
0x404206f1870ac86443b018a8ed86300a31878eb46263c318e0ecc62c3af18a0eac62400009d850868803c0d689f46e40e80bc0d182ee19e0b782c08f80a90380db44f61e31bc8038b6a032139816c75a3131590c8800034405096004ec06a13c05c062237103711f40d21761b481b000237900716d406437b00896dc05637f,
0x46b627913d01ac1aa27713989d418c27302d966c4f658b064960c2d858103a91301ca3470c0112c1c835f154118c47a37705196cc15a37900716d406437b00896dc05637f00c96ec06838f011172c08638204616f81ae0a0002029412c4b1061827c04e4bb0128d3c14e45302c00d800003901d00ec00e75310e8514358448,
0x403c1ad00912d00fa5b900e0df46c237900716d40643b018a8ac86443ad18980001420702c20d20628336198041800c009013043420e10b05a042416630f0d80c682a84131a0891c3ae47b155921842c10f0010c506c21761b481b000271f01401c46c60070478c446e237c00e16e00fa4b5009161405c55114f8d2466c171,
0x46b23590a1852c48e1d72268a80aa22a10001d4869434818a84e869a03c01c8dc400003705380e407403d034114c0b0448010911c13603b02780006883421a784ec620018106865041619308400184220c510785882160b828e04a4830176001002c00a310087800842600938f80a000000618904300103150830d8c65c1ab,
0x406838f011172c08606f1870ac86443b018a8f0c6383b318b0ebc6283ad18980001420702c20d206263751a409142722430578000ea403c120050c6e81480a10dc000014418804e889237300184fc29c14311d850417645807b914014c03600000e46e213d1a5851400a75302e80000743461a50d2062a31809d0d346aa03c,
0x4b6a0321bd8044b6e02b1bf8064b760341c78088b960430378c385643221da0c5c78631c1d98c5875e3141d68c4c00027d01b891c14207018c0ddc65c1ab01206b402000018c0d3097237605f91fc1f01761b481b000206b04a0df00385b803e92d40241ac19706ac0b24b301e0de401c5b50190dec0225b70158dfc0325bb,
0x462a35a1898dd863037738f80a000e08f000051027414218809f406e24705081c06ea3752c280b869207a2268d4827a05f225881c68e02c0d60cb83560592a7022896603c1d78c5000014409d05084fa03712382840e03131bb01109080950bb0da40d800103581287000132de01509723762c480bc69a0502aa811c6f200e,
0x435832c25902b89600960a28014ea601b38f80a000e08f1d78c5075a3130000c4006e0a51bb80202ee0bd0bc83a02e61b20b886c42de0b00ba82c48f80a90380dd46f200e2da80c828a0053a9817407604f139816cb020750bd8c7c5643221d68c4c00034409d050862027d13c00dc48e0a11bb0cd8b0a02e1a48104aa202d,
0x4aa8050228029889807a2a80104aac2a5229029c6980101a4004869c0250d60de097402725c005096800f04f001014a3770a28014ea601b38f80a000e08f1db0c607683171d80c5414630f0000c401400371bc8d3c62801e18c009035432e1878cb400031005212d49721ac1bc0390274373225060089012c1a303a86880c3,
0x413445e030913807c24900b85e46aa0711ab8d200244b40078d300204b800a00e00000371bc80ec00e1431ba1d4c03671f014001c11e27f1900ac86443c318e0ecc62c3b418b8ec062a000188028035a09f224090848024401e1544aaa13f1bb800c286348120819027a06009f8214486073122859c28223c09d816007a07b,
0x4f7630d0000c401401ad05204e848424012200f0aa213c2aa8cd007027909189dc2da59707c961c0d406c19309cc68e1771aa09ec66a27519a0dec0225b71938d1819c17104185bc10454e04509f46d638f0110dfc0323121ad0d140f05cb06c16ec0fc3180238c5005a54d04493181884b6022891801835a0690d2809223f,
0x44f63351bd8044b6e3271a303382e20e10b78380a9c08a13e8dac62435a1a281e063004718a00b4a9a0891ab02a048c35822d043028000309f8ddc5621020bc8d540e23571a4004896800f1a6004097001404f00108923730a2801407000001b8de40760070a18dd0ea601b38f80a000e08f1590c8814630f1da0c5c760315,
0x448424012200f0aa213c1bd81c82e800824202540d83260b98c20b1211e0bb81580e23571c0004cb7803d0b782082e20830bc8d542f631f3c38c847683171590c8800075204f80e448e31809f89f04f637a091965c1f227801c01b064c2731a385dc6a81791aa81c46ae27f190000013e27c0b705c04ec38e13a09e86ee350,
0x469404913e8dac8bc06122700f868a07809f000c63209f2a682242820bb12300308a009211f8598aaa334124805c2f23551a4004896800f1a6004097001404f00108923730a2801407000001b8de40760070a18dd0ea601b38f80a000e08f0bd8c7cf0e3211590c8878631c0518c3c7683171d80c5400031005006b414813a,
0x401e34c00812e002809e00211246e614500280e00000371bc80ec00e1431ba1d4c03671f014001c11e2b21910efc6360a31878ed062e3b018a9eec61a000188028035a0a409d090848024401e15446680080ba86642e619713a0ddc2ee35413d8de871e02213b85b4b960d82c38da898c0c425b01142e20830b782086b40d2,
0x4f0e3211db0c607603151da0c5c0001ad04f82802843440b88da821e48f0c585c06a006c19305bc16a1771aa09f46d638b09389ec66a3121ad0d140f05c70c88dec0223180238c5005a54d04493083885b7193891801835605415501243461a588fc1b445a0a791440c013c1bd892402e2b108105e46aa0711ab8d200244b4,
0x42f631f3c38c845643221de0c687683171d80c540001ad158027c14013a13e00f02e013d1bb8c9cb6c0111a30d2c6f435b09e000c0d602009f820c2820e113a865890a0230bc8d540e23571c0004cb7803d13e8dac69801025c005007a0162248dc028a00509d8d100760073a9803469001225a003c69c02525d009c564322,
0x435a0a404f82802843441a500202ea0700b9810090034a18a8d4c2ee05612300304f435012183b848a0651ab02a0ab820b2aa02486f601101c0000b6e32725900b006e0a60b782d468c34b11f83688b414f22c842c8a206001d801c4920170bc8d540e23571a4004896800f1a600409700141aa01189800981208db0ea600d,
0x435a09f0a10de04f817009d04f007227a1bd0d4c09c2460060c4066824503a090c0e623f0ea154012254d06680e000003703d11346a413d1bb85c46d42411b600f402c4491b809f46d613b1a200ec00e145002892402e7530068ac420434800912d001e34c00812e002834e01292e804e3b618c0ed062e3b018a9eec61a000,
0x46ae17b18f8ac86443c318e0ecc62c0000d6827c2e00390bb05b827e35019d8e3c04437f00c972c1b05bb03f13181884b60228d681a434a02491780c244e01f04f8006141086116c1503571a8051400a7530068ac42040a500d12d001e16f01c91f40d206c19301c46ae1771aa0ac86443c318e0ecc62c3b018a9eec61a000,
0x42f23550388d5c69001215884086f200e2da81ac9600151a20d2814a01a25a003c4fe3203c38c842f631f1d80c5475a3131590c88f7630d00006b413e0a00a109f02e003c09d0de801017506085cc1384930c6920c30e38f0110dfc0325cb06c16ec0fc4c606212d808a35a0690d2809245e030913807c1791aa81b064c071,
0x44f81700b709e86a003813c88984ee19a13a86644fe3203c38c8400007013e09e84e417519a00e04f222613b86684ea1990ba00202e61a20a0000c27e3500b780e44e605b23e81a4b020290360c982ee35413d8c7462033412281d04860732a802440700002268d4806e12c09e8ddc48236c2248dc00760070a28014ea600d,
0x40120260868d14000310003104862a31b1890c386f608a2a7833862426f1a38c9cb042ad2db004456432200006b469203905009ec0da47e1238dec6ee07713c00e0b0805113b86604ea19724081002e40080ba8cd04e63470360c982ee3540bc8d540e23571be0070b7003313f8c80f0e3210bd8c7c7603151590c8800009f,
0x461c37b1a38a78a9e1651898cd46f637718d0764ea600d1a4004896800f05080a862231d1bc8038b6a06b258005400e00a2098d0421e00238f80d88f606d23f890c6280c72c201446f801c2dc00cc0d83260bb81580e23572408100f0e3211d80c545643221d68c4c0001ad04f912868a0392ab89ec2e62471be0d8c20e330,
0x413244b07209142ce556096914c0b031118e8de401c5b503592c002a3441a200ec00e7530068d200244b40078d3804a4ba013801c01410f001084c01271f01b01b064c17702b01c46ae3b318b0ac86447871908ed86303b018a8eb46263bc18d000035a09f0a104ec47c03913d85cc6fa33e1bb06086842052bf0780a941d3,
0x435a09f0a109f02e013b11f00e42dc37c0e608300305280be882c0aa002005802419400504710601c4414025883c3402110d0841800c240006043420e10b05a04241662471be090c23855307b0d2c08a4b703f0c802425ba00c8c5018e5900558df830e584028923411048204e120408024900b8df00385b80198e200b85c4,
0x418e58804a96100a248503912040e047f12205d00101731be81b064c10f001001c01431118e85dc0ac71f01b09e86a01791aa81c46ae37c00e16e006638000996f007a0a10150de401c5b503592c002a3441a200ec00e7530068d200244b40078d3804a4ba01385ec63e7871908ed86303b018a8eb46262b21910ed062e000,
0x40d248702611f007216e1be0de401c5b503580e00004b000a80dc14e23f03f8d1068845302c00ec00e75300681c46ae34800912d001e34e01292e804e38204616f826406f1870ac86443ad1898ed86303b018a800035a09f0a109f02e003c09d8ddc00c10d083842c168109059891c6ee37a19a841c6983121ad0c6023c314,
0x46fe0191bd804468e02c1bc803868604d2e5810cb760342db80ac96603c2da80c895e0fa0500de827637701d801c28a0053a980340e23571a4004896800f1a600409700141a700949740273c38c845643221e18c707663161d78c5075a3131d58c4876c3181da0c5c76031500006b413e14213e05c007834400081ac0a406d,
0x420e330004809821a345187874c6341d918982288263410000c646420060870c40aae54e18b152848e377005800c254005094107410841605b80006320061890020212353001850435e13f04304f429213b072916441845103d913419e0000a20d2469a3550a100f467633b0360c982ee05613d0d4c27a34b01c0d5871e022,
0x40da34613d8d146f00392a58cc803020f0b208343945280be947466420b02a800801600914a001411c2111810c5469841b11890601c4414025841800c242006043420e10b05a0424166007005043c004213004800049014238f0c6464213b11f0c4048824018b09186a600b001880000a17721288d08340e30850018212353,
0x400403b003851400a75300d9c7c06c27506416201e031304512e00284ba01393001300a500d12d001e37c00e16e006638802e171013206c19305dc0ac0711ab8ecc62c2b219105ec63e7871908ef06343b018a8ed86303b418b80004f624718c953813e37819f0608afc1e01bb8cf861c33f1a108144920170001d480e047a,
0x46ee556096914c0b013a1b9952c66444803c0d1c64e0380000c802425b600880f46765900558de86b63441b5050c45c48d04e91ec17817000405d40e017302012000a206b04a02846c227d05000dc0823540230d3804a34c0080d20024585063954405a16f01c86b06f03151ad153411247d0348c4463a17902f001c01410f,
0x462800013d8de01423810b70df40e033e03d914029a03c1a4090c15e1421a50d1402a34c00812c40d61ac1af02840645b40070de067c0a500d12e00284b40079d4c03671f01b09040c8245032955013e3ad1898ac86443b018a8ed062e00013d891c63254e04f8cc80fc4b602296e803234a07b0df80d455213196183cc316,
0x44f65892aa8c486f003c0d6828469837a00405dc17c1730d911f855c47c05485d416217108189d419027905085ec63e0000bc16246243781bd05b80e236a00405cc08017503905c404648001d921004006a1b485dc0ac17902f0dec0225b70158dfc0325bb01a0e3c0445cb02185ec63e7871908f0c6382b21910ecc62c3af,
0x411017200405d40e4171011921004006a1b485dc0ac0711b505bc68638000980d800013f04304ec2985bc02a00e41a04511a712e402027d01785e40bc03b003851400a1431ba1d4c03671f01b09040c837b00896dc05637f00c96ec06838f011172c0863bc18d0ac864417b18f9e1c6423b418b8f0c6383b318b0ebc628000,
0x40760073a9806ce3e0360528c8cb6a0a4225017c5643221d80c547683170518c3cf0e32100009ec6f05890d684f40780702a80d186e834b1a380b069837a01d801cea601b38f80d896603c01e84fc4820641d78c5000027b1bc0284b1255509e8c4835a36a0230d541ee4c007f11642165c502e04f000638903e050434448d,
0x413c00401c000014203c01b881896402c1a30dd0aa20732a78988a9a11b01d801cea601b38f80d814a3232da82908921470518c3c75e3141590c8800027b1bc162435a13d01e05080e024319f0cf86f801c1c0004cb7007d2de015096a012050001069204104f80502de0b501b000097201013e80bc0720791a68d2c2f205e,
0x46f4246006090c67c03b003892402e58807802946465b505209140ca44a02f88fc1b475300d9c7c06c03d09f89040c81430a691440c00a31878ed062e2b219100004f637818c86b4aaa13d0380cd466a37b0088c482ca5b707d953866409e00202840782b21910ebc6280a318780004f631905201c048e4b31bd01e068834a,
0x46ee0a31890da896603c2d982b41400040b8840c13e3570380cd407a13f0bc81780760073a9806ce3e03613a83204f20a12c403c014a3232da82904820641590c887683171d78c507563120518c3cf0e32100009ec6f03190d6955427a37a1b50c4c1140a0002153c40e09f00a00d80004b900800e40f234d1a58d1c0584b3,
0x46d41261a685705600b225c83f476831700006b4b7a0a51a3002c00608d00280c061c03f00484182ec0080b981b42de0870bc817800e00a2098d0421e00228b8cdc42600938f80d82f631f3c38c8400027b03885c02e847b19a8620700013242054cb780540bb0d189720100b7821c4ee26e1a68d2c8f40932c1047468e02c,
0x413206f1870ac86443ad1898ef06343b418b8ec062a0000d6828013e17001e0df003020f0b208442c652810094803fe20d0ca109428841d042042000c20b0e4842c6845191480010670009013043468a213004904c68210f001041c6980070050000e3c31518c8c8462030e1a40d2048a13912182bc4821010001d48078143,
0x419441d06580206700050180c386901071a6145c66e4131a08c440dc3200db0c60088314038884c01210f001001c01447d06992300f8484010120007671f01a81a800217619301b405237900716d40d658002412c002a27c1a20d106941431b51d4c01a0711ab82940344b40078df00385b80198e000265bc01e8e200b85c4,
0x40e23570bc8d5499821b2e2026498009825d009cb7803d25c005096800f01d801c28a005124805cea600d1d98c5856432213f8c800de30e1d68c4cf0e3211d80c5479031e1de0c6876c3181da0c5c0001ad050027c6761501960d3428433b23288380001441a48d346aa36101e8c9800c10d0d3842428210b05c90942fc419,
0x42740031888c7464012118c0478e3e03609f820c2820e109e8d2c4f403813e812068e32713b84804f20a12c080a4b6c0112c802acb100951bc80386f435b0360004b6a06b035808096001513a86584e6195246827490a0231a20d282e037c0a18da807a3261b0071871005c1aa011869c0251c0004c6980101a4004814a01a,
0x46440001bb16cc64003813f8c8000027213b09e04e827c13d0c7c01017b18f80002f016e0b805d02ec172187801014630f000028013c0a418700040de30e00001c00d406c19301f8b7401925b01146fc06a1a503d8b0c1e62a9047062c353121003048e332120875848a1672a78338aac12d01c000047e07f229816006e379,
0x456432200016f07023810098ac86440001c016f47000191590c880005ba1bf8dfc3e02b219100006fc5bb1bf07bc56432200016e06fa37d00e0ac86440001be16e46f80111590c880005b61bd8de43dc2b219100006f45b71a5003856432200016d06f23440520ac86440002da8de06640a31590c880005b21bb8c9c4fe2b2,
0x41f43ab18900001424af19107e4564322000174072a38b0790ac86440001ca17447140221590c880005ca1c78e2424e2b21910000b8c38b1c407dc5643220000e28b8e3871468ac86440002e20e2470c05c1590c880003882e28e145182b2191000070c5c31c207d056432200016f87063830460ac86440001c116fc7041f2,
0x476031500002849685b81c980cc76031500016e013e3920078ec062a00025a027c6280ae1d78c500004b20528e440563af18a00001425b71c800f075e314000028496638f07d8ebc62800004f92ccb6e3130190eb462600005096d471c02a1d68c4c0000a12588c480a63ab189000095c0a51c682b47563120000284b6638c,
0x40000a125d16f87361321db0c600005be04f8e6804e3b618c000097409f18b815076831700002849705bc1cc80f476831700016f013e39800a0ed062e00025c027c62c0fc1d98c580004b60528e5c0683b318b00001425bb1cb025c766316000028496e39503f0ecc62c00004f96ec96e31500d0ec062a00025a829472807d,
0x498e3a206c0f0c63800004f972c98e31b0c90efc636000261029474221a1df8c6c0000a12e38e803223bf18d800013e4c32e38c682683bc18d00009820a51cf83f877831a00002849805c41cf026477831a000171013e3190998eec63200025f029473a1901dd8c640000a125f8c6031e3b618c00009760a51ce035c76c318,
0x461a00015786b46420563c38c8400017703809ec7521983c38c8400007013b85cc7501973c38c840002750b98e9c32c78719080000e02750b88e9832a78719080004e61711d28b98f0e32100001c04e616f18f036479031e000133414a3a415f0f2063c0000509330ba031c0218f0c638000050972c7462bb1e18c700000a1,
0x4a2e3371098024e3e03500002946f23771bf8e082ee3180358ea800c10d0a1842416e10b05c908c2f8107198905c3f641d06580206540050180c782aa31205f0c3807e48a0c491f825e47a01881a864c06d09812102a6071188904c68210f001145c66e2130049c7c06a0000528de470037b1bb8e0870e17718c8c344507bb,
0x46643610e38d583863551288d4849e34f0e00d2837a3490318d181d43420dd96f468c2b005916d06464cd1d213087424c11cf92f873a4bb1ce12d872e4b51ca12c87224ae1c6800035a0a51d580182160e308686982120840838cc48361fe20e05e801032a00280c062c15218700fc90418523d00c40e23112098d0421e002,
0x462230e04f8cec14a3ab00006b414030d192843434c10719890702f4315086802065448106a001465006c19301ac754319186843c0040711889c7c06a17619c8e5471638a1c38e2470c3861c20e0c70637e1bf0df46fa3761900de86945d10fc17183ec5c50fa97085165bf0f996e82e65b909296c84fc3811c096d814a378,
0x499a1c61b0883807836a232054065834d0a10dac6903203a9803468a0152588c4814030d00006b469a06b13e8c8c6f837d04a16e072658501712d40240a0186800035a06b13e8d2064035413e847c4f63a92c48ac02ec3690360c986f23442da8e386f63792db8e406fe37f2dd8e5871e3892e58e8c0000a11c00d340e006a,
0x400a14319005e467817718e0000ea438003801ac4f827a12385bc65012313c0c7cb2e13113b8ea04ea3a724906dc2e430f0ba8cd04e63470bc8cf02ee31c0000e380e006b13e09e82e016e1928c3c2ea30c0b98c2c2de22d0b888b80007520bc09f02ec1431900d504f63a900001c04f817718e0e2872a2b52e80c70b3a27c,
0x42cc55502389185f02af19080ec00e1450028d1402a4b11890e2c7105c71d00e3c7125cb1d19c7c05000714b06ac0481431901d4c01a17919e05dc63827d19181a862234c00812e07320a018696f47000000d68c6070007013d0c7863e27518209e460a2770f384e800658910a05041c013f04104f416a27318f1210366145,
0x408e24503289040c855c06895500a003600008fc0fe03901d00f40d0448010911c13603b003892402e7530068d0c09a4af1910d1402a4b1189028061a0000d68c6069a35509d8c8400003d06e00e407444801084e800613d18309d863e2790f4964c31413f04185041c22751d309cc74a48e08785c064a16f19400dc0a023f,
0x427433118785d46141730d109186b024309c0000ea417803589f02ec27b0b805b80782400a08ca869603d00b04f00064491b104ec642354023130073c5c51c28e240f813f04185041c248d04e80ec00e1450029d4c01a34500a92c462434701612cc71e0a018689f46460000d68c6069a17803585082e2328006090c1dc247,
0x4700070199003048e04712283bcaa80502b184b806c00001c812448608011f82688bc06122700f827c0030a08ca848236c09e8d2c07a0162248dc02de34301d801c28a005124805c68a0152588c4868e02c2598e3c69604525b8e546b60c42638e8814030d0b88ca02863203a980344fa32300006b463034d0bc01ac2ec27b,
0x409a4af1910ddc64e5b31c6028061a0000d68c6070031118785cc1101750da05bc09848c03e12180a43881c28e087045c41cf16f87364c102312ec04a3551908d3c62013a19885c465027a18f050c64017718e09f464606a18885e46787530068d0c09a4af1910d1402a4b11890d300204b81cc828061a5bd1c0000035a318,
0x42ee3281b9050c29003d034112004244704d8d0c09a4af1910d1402a4b1189028061a0000d689f462013b19086782ec30f13d8cd42f20e70ba83982e606d0b882f02de08723d024c68604d2578c886ee3272d98e3014030d00006b40e231e18785e41ce17303685bc10e17702205d40e417101191e812648410a81c0664343,
0x46b824503285041762471ba95500a045005300d80000391b88c5066c5850170d246d62411b604f46961431b500f402c4491b984ec64234c017962012a3111b681b064c06b01009f06a827b1d4921408803b003851400a24900b9d4c01a34500a92c462434701612cc71e34b02292dc72a0a018681c463c380188800035a318,
0x4ea600d1a1813495e3221a280549623121bc8d10b6a38e1bd8de4b6e3901bf8dfcb763961c78e24b963a30500c342f233c0388c780001ad18c0cc805e34d191962009438018881a86d23791a216d471c07118f0e3c7125cb1d18dec6f25b71c80dfc6fe5bb1cb028061a177194000035a31813e8cc410013e001890801823f,
0x46303320350da46f23442da8e3871e3892e58e8c6f63792db8e406fe37f2dd8e5814030d0bb8c700e231e13a83204f20a100006b44f858913d04ec62202525d0e6c69e3102df8e082740031c181482820e009f820827a0b524381302863200b70c944fa33113d84782e20232c401289080200350da42ee3281c00c4428a005,
0x462204e38f840048c00c12085a448a07412181ccab80d12a801046a80461a4004898039e25a0e4cb8a3852dc8df07120d61be8250b221202c281d84ec31f13985b8b140d51c10e08a9a0cc2df0e6c06c00011f81fc97602501c80e807a0681a78c40890021223826c076007124805cea600d1a1813495e3221a28054962312,
0x46d23791a216d471c38f1c4972c74637b1bc96dc72037f1bf96ec72c03d00b0d1402a4b1189028061a4491b8051400a1431901d4c01a17919e05dc63807118f000035a27c09d05c465000608686942121a408582e48281fa20e832c01033800280c0a2e3372098d0461c3480838d30426009087800800e00a190076862802d,
0x427413f188800c2820e009f820827a0b50b70c942e232809d8c4428a0050a18c80ea600d0bc8cf00d43691bc8d10b6a38e1c78e24b963a31bd8de4b6e3901bf8dfcb763960500c342ee31c0388c780001ad13e16244f433100812e073234d1a596f470013c0018e0404013f04185041c248501180ec00e34701612cc71e06a,
0x406c00001c812448608011f82688bc06122700f8076007124805c68604d2578c8869604525b8e546b60c42638e880d43691bc8d10b6a38e1c78e24b963a31bd8de4b6e3901bf8dfcb763960b78d0c2e23281208db007a0161a280549623120500c348923700a280142863203a980342f233c0bb8c700e231e00006b44f827b,
0x46504491b805bc686145002892402e34500a92c462434701612cc71e318199050c64075300685e467806a1b48de46885b51c70e3c7125cb1d18dec6f25b71c80dfc6fe5bb1cb028061a17718e01c463c27a198800035a27c2c484e86680700ba0c3c90003b0b98c246f837c1230030b7039312283bc96a0122b184b8692324,
0x40e824303995701a25500208d5008c348009130073c4b41c9971470a5b91be0e240f837d01d9234110481020092402e753006828061a318199001c0144131a0843c00451719b884c0120000d681ace3c23e01b95302e631100609140e824704f95406e824319f15546f423f06d04f000613f18885046542411b600f402c171,
0x466203b003892402e7530068d0c09a4af1910d1402a4b118905e467831819901a86d23791a216d471c38f1c4972c74637b1bc96dc72037f1bf96ec72c0a018685dc63807118f000035a27c2c48ca800c10d0d2842434810b05c90503f441d06580206700050180c386901071a60c803b43140168c4409c24600609042d2245,
0x46b4311027091801824307709140ca24103215701a25540280d5008c34c008130073c4b81cc971470a5bd1c00c4c23a38903e0e04040583055123413a48501191f80de17018785cc6221750da05bc0984860290e0870454d06616f873603600008fc0fe4bb01280e407403d0340d3c620448010911c13613a19a1c7c06c27a,
0x4b763961c78e24b963a30500c342f233c0388c7863033200006b44f83311d305c064a27418f85bc09827913a12180a458a06a81a86d23791a216d471c38f1c4972c74637b1bc96dc72037f1bf96ec72c0a018685dc63807118f09cc4e22770f389ec1e031819916246540000d689f07063110208d2066c551016961418e315,
0x461a27c198800035a06b188800c2820e009f820827a34b0b70c9407a0160b88ca089237009d8c4069c02525d0e6cb7e3821c18c4469801025c0e64b7a38013d83c070204a2c48ca80d43690a18c802ee31c01d801c28a0053a9803468604d2578c8868a0152588c486f23442da8e3868e02c2598e3c6f63792db8e406fe37f,
0x46a62501a2805497e3182588c4814030d0a280140760073a980340001ad1910cd8b0a02e13e0cc462a35a38f80d462236d18c0cc86260bf0bb0da46f23442da8e3871e3892e58e8c6fe37f2dd8e588fe0f81bd8de4b6e3900500c340d83260388c780d631100006b46903201c00e040945bc1cc962405e4b90080d346460a0,
0x46500370d50c6000071f1918d1461e31100004346420671878c440000071900d7835a32200016d463c32e0d68c880001aa18c0cb435a3220000c3c62232c0d68c880000a518680000720d001b8dd8aa809f1230dbc69a36b1a40c8028636a01e805889237309d8c8462236d0358c444f22762c789dc4f833118c0cc80e231e,
0x466814519900ec662753196800027e03813e82840e034219c8cfc61e3111248cd000054b19b809861e3112098cb800000919a805cea632d00009246680053a98cb4000145199001cea632d00000ec6623410878ca8000413197006ce3e3230001d4c65a00938f8c8c0002131960008e3e323000043c6543442da8c78000379,
0x464c06b02501b41f23801c0165824858901796f073235a0970d340a04b901215881de5550328c646b42440060c5066c2471ba961405c036000090c10034919200f40d044708511780c223f04d09041b613b01091240d831100e92c462431302c92cc71e38f1c4972c74614311d113807c31704f12dc72a1aa18c1c7c646249,
0x464812c01b00006880e801e867c2f030f0bb80fc2ea0e60b981b42e20bc0b7821c8f80a923d024c0e03241bb8c9cb6638c22481b00763311878c446f232800004fc07027d0508cd86c858002409085f434400b00f000003707a8d0867224106d84ec04244903606b464475319680ec66254b19b800027e03813e82840e0324,
0x46ae1791aa97106325bc1cc12e062c5b81c912d062809e187028466c449036114010c37919400ec6620a518686b464400009f80e04fa33918785d40e017304405c413a17703705bc072480028923015647d03481b064c06b06b161405c5910510d240f435507b913410a4590a70de465000009f89f42f00701be8c44712037,
0x4b721252e287d469207a1aa83dc06c000121820007a0161a283c456032b13e8ce489206c22682148b214e22f018447e09a120836c49233438f8c8c14a30d0d68c8835431801d8cc4ea632d2da8c7800013f01c0c9064c06d01481ac094580024162405e34400b0d340f603c00000dc6483881c28e007003101bc0df06f8071,
0x463a17104185bc1043101bc01c46ae1791aa92e062c4b418a027861c0a11cb16e82e62b01958d2809244e01f00e06483791941d4c65a0a518686b464400009f89f066c0472aa014048c00c1a6049848a0ef2de0e64ac612e18c8d6897237818a00786b628e189816462201d25a0e4cb963a32598e3c9623120500c3813e319,
0x471418c1bf01a8b241220360c986ac20d0358250abc1db2c280b848800c1a48dbc48e04e2a6833447e09a120836c48608001e81ec6981812280218b0c08b1a5012489c03e01c0c904f83360388d5c6f837c2dc0e4813c30e0508c4896001d1098cb03543181248cd014a30d3a98cb400013f188801442020a1a20ce46a027b,
0x468612b2238428b0c08b1a5012489c03e2cb04906b40d222f01844e616e2c507a069c20a22906b807032413e0cd821236e0d68c886f23280048cd4e3e3230868c8421e32a1878c4400e3200d50c6014a30d2a58cdc00013f18c8c44676018106873441e11a2958808a3e178191870862e09e2618c6896e3152e30e20b7437f,
0x462e09e25b8e543543182a58cdc00013f05081c467c00c123822448a1d511f82684820db121820007a07b1a606048a008601c0c904923343a98cb400013f188153467235f23e86c40da0290b80d80b000481a20ce4416055083001842233a0858d0800833818d016862801e0388d5c97431725a0c5013c30e0508c4896001d,
0x467631801211240d844d04280e064827c19b0de46500a51868c3c6221aa18c06b464400009f92e467e30f0bc839c2e606d0bb86782de0b00ba82c42e210323d024c68612b22384284ea0c813c8284b1011f1a606048a008613985b8b141e81a708288a41ae1bb8c9cb6638c13d89c0b0c08b1a5012489c03e01c0c904f8336,
0x47465bb1cb12cc71e4b1189028061c319126827c62c4b919f965824858604589f066c35a0690d2809203819211780c244e01f113410a4490360de46501aa18c0c3c622413197001c6400a5186800027e33b01695401222461b78d2005c5841b081c467c34503c153467237c1be16e07260a0187027c6283151a792d46f0311,
0x40005b60380c506923181c080e42741421238c9005a55004889186de34801716106c237c1be16e07264b500f0c546f631a02d12e87365bf1c10e0c0a448702605b861e17702205c404617506085cc36e484010124c26206a1930d140f006d03515346723801c005e467838f1c48dfc6fe31302c8c4403a5bc1cc81c467c5cb,
0x40f234705291280be2b019584f000627d1b785046ca247192050c6d403d00b04ec04244901d1d4c65a1ad19104fc6761451990000b6c07018a0d246883181c080e466c32603581280da0422c480bcb0406613e0cac5620a51a6824868c079228818089405f09e0d488980912a880b4aaa0471bd8de4ea632d0d68c8828a332,
0x464837309d837089001601e000006e04111f8598aa202d2aa811c48c32401c8cd87003802de0e649720242db8e4062201d2588c4828a33201d8cc435431800002840e03141a48d106303391b3090c0e634c09315400822b019580d800027d1b780f46d023f1ae092466875319686b464403b19880006923442de80e048c324,
0x4b6c3491a200e448c32919b00006203141a48d100703241b384e865224000609140e82430399540082036000050c6d403d1b408fc6b824719200ec66224919a1d4c65a13f19d86b464400018a0d2462034401c0cd86e613b06e112002c03c00000dc08223f0ea154405a54d044851466403b19880006203141a48d10070247,
0x462437b1bc96dc72031704f12dc72a17919e0df06f85b81c992d403c00919a801c64030f1889c7c64610d190843c6541aa18c1d4c65a1ad19100ec662145199029461a00005081c06283491a20cd80f244a02f8d1c14a13c0018ac06561411b289f46de13b010850c6d403d00b112407413f19d851466475319686b4644000,
0x40165210b180142ee21019790681c610a003041c66031a02d12e87365bf1c10e0c0a448702605b861e17103785dc0e217503805cc08047f055120007606a19301b408458203309f06562b10528d1869613c1a9113012234c068154405a55404f89186521431b500f402c13b010912407403819204246dc31819c8c4403a4b1,
0x41aa5be1cd962c1924bb02d0d3c25a31b0b4155c6ee2461a988fc0fe45302c04e800614108609143b613d02f89043ac45b054157c41a44b03c953c19c31100e92c462431704f12dc72a1431b506a863054b19b843c6540071901c7c64624919a1d4c65a13f19d851466400005089f40d63461ab0c8463203c01c8c902f2002,
0x491a09d242808c8fc06f0b80c3c2de0390bb81c42ea0700b981008fa0d324000ec0d432603680a4b0004813e0cac5620f118880749623121bd8de4b6e3901c58e20b8e3a00bc8cf06f837c2dc0e4c14030e25a80784923343a98cb428a33201d8cc435a3220d50c606f23282da8c7814a30d00002780e03141a28ca4704383,
0x44fa02e1a48cd868a3292c20d846f837c2dc0e4c96a01e0500c38ea632d0d68c886f23280d50c6014a30d00002780e031418f003047e07f123822448a1d5121846c48226109d0dcca9817f22404b006c00001c8c9007a35118c009064034925c0e646ae1222e28e14b7a3801a38198b2618a1c481f07020202c182a891c10f,
0x46460a518686b464430f188904c65c10d190800013c0701928c3c2e60880b781302ee0440ba81c82e202324601f090c052242008000017818c0e047063890358c7064a16f02605c4046486029121004006a1b485dc63837b1bc96dc72037f1bf96ec72c38f1c4972c74637919400001420701c08e0c4f427c1920cac562125,
0x47005be1cd801411c5bc1cc92ec0b420b02a907046441402592e46f031b1bd84186c63191a792d049631418f05e467837719396cc71831100e92c462431302c92cc71e37b1bc96dc72037f1bf96ec72c38b1c4171c74038f1c4972c7460a0187051466403b19884fc6767531968de46501aa18c084c65800919a801c64071f,
0x46d403d00b11246e613b1880d3819234c017962842c58804a8d5c24434b0458d1c0cc3450240d0c4d84870aa12140885930c6161c0d4583021160405257f0c105d86d206c19301ac63835405109f064827b09096406ba3881c2971073c4c10760c842fa5290e60830030211062883c4b051c094948452a3821c10008016380,
0x40004b41870c400e03251bb8c9cb6638c0500c3814a30d00002786240030a086a827a14609d826c88c12b01c000006e0f50a18da86840e701e867c2f030f0bb80fc2ea0e60b981b42e20bc0b7821c8f40931878c44ea632d01d8cc4a963370a28cc827e33b0000dd80e231005411682180381ab05000063481ac84f4696143,
0x49703140000c406520240d50c609703140000c6062037c2dc0c4000037c193807835431825a0c380003141928d5c13c31200001c464835504f0c4800017918c8c6413c312000171063c39a04f0c480005be18b8c5c13c31200012e863839804f0c480005bc18b0c5813c31200012e062839204f0c480005b81880c5013c312,
0x46283251878c4400831c000042c63a31d0388c9013c3121bc8ca062032900009ec61a36e0528c3461e3110d50c60630310000042463c33818c0c400123350038c8062832500000106383852e20c7800038818b8e08b7c3170000e0862c05a0d50c6097431c0000c686283802de0c580003801870de035a3220528c3496830e,
0x440652b1010c9c38a3230e1131c6364c318d17287125c61c40e3831a38a0c5924818248e0ab884462220b18e884c65800418e06a863009e18900000da17518f0154e3e3230048cd420c320000082c63a0060878ca821231e0868c8421631d000041864033a38f8c8c0123350848c7863431418a0c9400831c0000844622342,
0x4664318188000068834d1a50d2007a31a1a004ec1b803c18d08fc3b05560b4153009c2461b78c5064a1451990c6862831019480004fa3441a68d5469231b00184ec04213d19e85046664490660d0c1ea036000050c6d403906684fc67614519900ec66254b19b9d4c65a0001a20d3469254d01e0c6803020f0e7083439a52f,
0x400831c1088c4441631d1098cb04f630d1c40c5c2f23191c00c380e23241bc8ca000006a2420c8400614105d84f467a4500530d0c1ea03600000e46e21431b504fc67614519900ec66254b19b8c5064a753196800069a34a1a400f0274320001850c29a13b0d684f428e1410a511440f644e104912002c44c15104fc676145,
0x469608b2c381a86fe37f2dd8c5496c09e18b05e0a3c11a107006041a11928d85d46a80a21a600bc68a04818981644f831f2598c4c4ee1202db0de4b200ab1bd0d6c91a09d0b80c3c4f20a113a8320b100950b984384e605b2c080a42de0390bb81b88fa0690ba8c780d83261248cd062032901d8cc4ea632d04f0c48354318,
0x46a0584028920408017218785d463c17703705bc07247d03481b064c171011921064214519900ec66275319681c46483791940c4065217918c8df064e27b18682786243181880e2062e00003500f062200c12183b848a065120819048e04e2ae0344aa80502a6833006c00001c80e847e07f224008427432001e8c6869231b,
0x461e27c1a805c404648419085d463c17703705bc07247d034960405206c19305146643141928c6862837c19385e463227b18682786243101948de465007119200000d431008584f06a445807b91300f413b0a600d80004511a7050c6d40390680d34636354051164015648d044155013e2461b78d140905810148d2005c27c,
0x46220000b88c5c1ac38818b81a86200002c80c5812837c19381a86200002c20c540f838818b81a86200002460c500a438218b01a86200002430c3809438018701a86200002c40c4c04038018701a86200002420c446e01430a584ec1b844800b113419e03c18888fc3b05560b409186de34801716100a24810200d14090172,
0x40dc31019485d861a00023e0c4814459018b09f06280001aa0c4405c58418a89f06280001a40c3c05e58818989f06280001a60c3861e17918c85d463017118b85bc62217318700002ec30d1a8027862416f18889ec61a17118b80004f831404412306280000b98c3809848618700002de31103912106220000ba8c60046484,
0x81204f83142c08c3868830d0000c3c1a606a1880de465047c1890000b0230e18d89f062834c1870d2061e354188800068830d]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 5 2) (rowVec 5 10) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 1) (rowVec 6 5) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [1, 6], Gate.mk GateOp.or [4, 6], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.or [0, 9], Gate.mk GateOp.or [5, 7], Gate.mk GateOp.and [10, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75663__k7

theorem PEqualNP.Outside.V_meta_75663__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961118282247912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961118282247912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75663__k7.upper, PEqualNP.Outside.V_meta_75663__k7.lower_0⟩
