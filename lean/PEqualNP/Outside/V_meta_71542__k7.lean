import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_71542__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (243194379878006783 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (56623103 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (863 : ℕ).testBit (tableIndex x)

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
0x400000000000001b80790000000262000000000000004d0000104000000000000015800009806d400000000006d0000000000000000012f0970000000078000009c00000000001dc000000000000000000009680003661b2020000000000000000000b80000d8836c2580da06c807802e036000800c0140190028008024011,
0x41c20000a080001c00df0a0070c000000000000000013f000000038400000004f8382000000070037e07d01581f004c00009e800037c0ad09e06f40001bc0dd800000013b09d000027200009c03780bc13700006e80001b909b06e00f60000db86d80f40dd02e80a800013509a04cc26400000000000000000000000000000,
0x4000000000000000000002105140001d1057800000000000003943a000000000001c80000e787380581cd0418208102080000073000014403f850c0c200000000000000000000000000000000000000000000000000001420e587283921c800000000001c7000000038c000071838815c06002f81f80001c50000710000000,
0x4000000000000000000000000003b800000000003b60370ed05403b214f00000000000430000000000000000000000000000007601d014e0eb87580000000000000000000000075400000000000000c40000000000000000000000029a14c016839c3a80e60a580000000000a5074c2920b00a4051c00000000005180001d2,
0x40000000f100000000000000000000000014000011404f0000550000000007000000008900002c81100000a98000000000006800007200005885480001e1043821810a08400000000000e902707800001df0000000000000000000000000000000000000000000000000000000000000000000000000000380ef05440001dd,
0x400002407582343da15b0f6000000000000001140000000ad07ac000000000000000000004600002b203200005600000000000000000000000055c00000000000000001ea00000000c800000007a43d00000000000000000000000003601f075079c3cc0100f280003c800004580002ac0440f1855400000f0000000000063,
0x4000000000000000000000000000000000000000000000000000000000007605783dc00000000000a002e0000574000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004605980000000000000000000000000000000015c00000000000000000000000000,
0x41dc08f00000003f400000000002c0000000000000000000007e40a208e07687e00001f70fb07d43e80000000000000000000000000000000000000000000f98000000000000000000000000007c800000000007c400000000000002be00000000000000000000000000000000000000000000007c000000000000000001ef,
0x4000000000000000000000000002d2201000000000000000005a0000000000000000000000002401e41670000598000165000080000000000000000000b50ff800000000000007f80000000b200000000000fe800000000000000002c60b40fe03c42c40f00b080000000ef00007ec00000000000000000000000000000000,
0x400000005c8000000000000000000000000008340ca20c000082c41420900000002e016f00000002dc2080b68000000094000000000020700000000000000498000000206000081440800000005b00000000000000000000000000017016b00005a81240b705b000000020300002441e80f310100000000000000000000000,
0x400000000008580002150000000000000000000000000000000000000000000000000000000000000000010a03d80000000000000000000000000000000000000000000000000000426095000000042421100000000000660000000000000000000000000007a884000000010785c441c00000000000000000000000000000,
0x40000000000000000000000000000000000000a40000000000000432000000000000000000000cc0000000000000000000000000000000010c000000000000000000000000000000000067000000000000000000000000000000000174000000000000000000000000000000b980940000fb000085c1f40f907c03dc000172,
0x40000000000000000000000000000000000000001f800000000000000000000000000000000086c0000000000000000000000000000000005d80000000000000000000000000000000000000000000000000000000000000000000000003a00000000000000000000000000000086800000000000000000000000000000000,
0x4000000000014c446222000000000000002905d40000000000884202000000000000000000000000001740000000000100110000000000004b800000000007f800000000000003f8000000000000005e09607e800000000000002f00000680000000000000000087c43c21d10e000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000000000bc800045200000000000000c000005e00000000000000000000000000017e228113800000000000000ec000000000000044c0be000000000017711280000001760000000000000000089000000000000000000000000000000000000000017a000,
0x40000000c0000000023500000000002340858000000000085026446623206200d02fe23108484200000000bf08c020e00011785f445c22d00000000000c3000000000010600000001840c104c0000458000082800000017c000041000000000008ac07a22a0bd80000000000bd00f00a800000000002060000810000000000,
0x4136055000000000000011d81a4312000000000000000000000000000000000000000000000000000000000000000000000c40000000000000061c4741860000000000000000000030a000000026818c020088861018a18311c88e0304000000000022010f000000000010e000000021a2370c0800046c10c0000000000000,
0x4000000000033c4880000c884600000000000000000243000000000000000000000002420c80338000000000027c4820cd0c7833000006a01f032c000000000045c31c0000c68458000000000000019424011f88f847a0c9000000000009e04e845431811408980000000000c5844800000011e0270314000064031c08e000,
0x4000000000046c0da030000000023400000000000420130000000000000124866433000002b0000000000000000000000000000000000000000000000000000000000000012400002322470cb80000000a000000000000000000918000000000000032c0000ca865048a000036012000000000000000001930358000000192,
0x400000001f800000000000000000000000cd8290000000038800000000008e81c0000000000000049c11c00000000000590000000000000000000000024d000001c49800002c00880de0000000020000000051800000000005102840dc000000092c0000000000000000009000000033400000000001a0057005800000024a,
0x400025a00000000000000000000000259000000000000000000004b0257000000000025612a89504a6252000016800000005281280e400000000000000000000000000000000000000000000000000000000000000000000024800000019d08f894400000000000000000001280670000000000000003800000004781a224f,
0x40000000000000000000000000000026600000000000000000994000000000000000000013200000000000000000000263000000000000000000004c40000000000000000000098400000000000000000000000980000000000000000019e12f89784ba00000000004b8000000000000000000000004b60000000000000000,
0x41501250d3835814e12405306981aa123000000000000000009e04ee27613a84882421200d286903461a206a034c0e81a101a8680000274026008c4e6272039816c4e2270137800000026e13689b04d600000009a803a01a069067c0000160188018028000134812c4d0267000000000000000000000000000000000000000,
0x451e1ac00000000000000000000000000000001002a28e1468a3051628a1448000000000000000000000000000000000001440a1c50c0001428a100002830000000000000000000000000000c01d81560aa05486ac0ea00000000005040001408a004fe27e13e89f04f627a13c800000000000000000001270d506a4350126,
0x400000000006bc530000000000000000000000000000000000000000000000000000000000000000002970000000000000000000000000000000000000000000000000000000000000000000604ac2540d80d70a580000000948a545281ad094035c000000000000000000000000005260001490a445200000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005320000000000000000000000000000000000000000000000000000000,
0x8a680000000000000000000000000000000000000000000000000000360000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x45360001d60a804ac62814d800075429f1381eec53400015a8a784de7bb14d000036229d1371eec5340000518a704ce7bb14d0000c5029b12e18884a231811118944ba0060250d3046462712f1c780b403a00a8e004806290ce9d480e406e1348ed049678613882884da61b12918744a661f12a18844aa62b12b8000f7629a,
0x40007872e80a6c4cc62814d80007922ac13298a05360001e18aac4c862814d80007822aa13198a05360001df8aa44c462814d80007782a813098a05360001dd0a9c4c062814d80007722a612f98a05360001db0a9433a62814d800076a2a412d98a05360001d90a8c4b462814d80007602a212c98a05360001d70a844b0628,
0x475429f3dd8a687922ac0001e1c5522ae00512c00180a4002068800009f01006a450a1a714186945045b307b06bc1a61ad03986ac06871e02d1d480e40a105217405363ac150028c5381b114e8ea853e7bb14d0f245580003c38a9c55a0d8156887855621d154887054e21b15986845620d21578680e3c05a3a901c856a29e,
0x40401a914396cc1f01af06986b40e61ab01a1c780b475203902841485d014d8a9c55a2a915706c453a3b2151828c5383aa14f9eec5343c91560000f0e2ab157800034a00d0d18358966008052001013e0200d48a1834e2842d983dc35e0d30d681cc35603438f0168ea40720508290ba029b1538ab436229d1d70a8414629c,
0x44d478715800000de29b00006a401e1a70d6069424e1a306b12e000c0a4002027c0405b307c8ab01b02ab1578aa455c2a715682841485d014d8abc3401ab01a0ac41a41ad0399c780b42b30d086bc1a675203906c453a3b5152028c5383aa14f8ad453c3c91560000f0e2b0000069c01c1a5093868c1ac4b7003829000809f,
0x45523b2151800035e27715880040d60690368274b122082c1080c0e200b1bd809c9660081c00068970006052000c0de29b3dd8a685642af1da8a9075c2a100006bc4ea29e06c0ac40282af1468ab45182ab1458aa45142a714486b851c2b514f1eec53478715800005642af1361e1c56000013f8ab84d678715800002f62ad,
0x44fc17313d85c44f216f13c1e1c56017b15680000e027315980040da0ce03581a4b1c20e2c488280e200b1c000689700061c3822c97e0a3052000c0de29b3dd8a685642af1dd0a9c76a2a400006bc4f22b200081ac0d606d08b164c42058610381c401637f04512dc00e38a01193080360a400181bc5367bb14d0ac855e3bf,
0x422248f0a711f01c60710058de41104b10050e280464c200d829000606f14d9eec5342b21578efc5523ac150000035e16f14f06acea605a0bc81d4e3e27313d007435a12813a8a784ee2b113c8ac84e62b4038802c1480033c38ac04fe2ae3dd8a685642af0000ac035e27c15a8acc0000701398ad00041790d505dc502175,
0x40001af0ba8ad000206b02381b431a48f0a7920815e0710058dfc1144b70038e280464c200d829000606f14d9eec5342b21578efc5523b2151800035e17315900040d603d036827090a0e523f02b80e200b1bd809c9660081c00068970006052000c0de29b3dd8a685642af1da8a9075c2a100006bc2e22b100081ac08e06d,
0x435c2b01530aa055c2aa156029457003c01e048888e02909d00242861250a0835427e0a509e835028a0190001d4868423f15b805848e20212282404860f312083c847e201000092065a56815b00040da24303580f49140e724283980e200b1c000689700061c3822c97e0a3052000c0de29b3dd8a685642af1dd0a9c76a2a4,
0x453e00005206a4578004050808413e01225c079095e0850518a7076a2a41d50a7c0000a40d38aec0080a108d827c0244bc0f492bc1080a314e0ee454c3aa14f80001481a515d001014202104f80489701e3257820c14629c1da8a9075429f00002903462b900006ac5281ad09406a45261a70d6069424e1a306b06c453a000,
0x42f200001d00f088c54a1a18b0001214103c84f40b813b01284fc0540000a205088a044715f849807a09812300588a21be12286a44861a8120869c47e125124807000075218c0d302862be00105dc39817504105cc10217104005bc0fe17b156800061c17823d8af40080a1068027c0244c20f592bc10c0a314e0efc5523aa,
0x400e01310980c00060bb20984ac00071e1050c3c21200816180d44221f610787d441a1f410587cc00021229a0b080080a515c02840ae2af10c027c19e5bc01416dc0cc38004f0dec1901af15892141ca47e0570a9c1ec2a907b8aac1f02ad07c828c5383b51520eb85422b215780000e25b31580c602e22c100880e42f4037,
0x40e20a00d50b180041730a785bc29c17507305c41ca48e0ca921013c38b05d0e040505c708e96f40ae17b1568ac855e3bf1548ed45480000bc01c42ec0a1162800035e0030d6854414a02f0d4821834e0850d282103460830d88a74f7629a1590abc75429f0000d083544af16200d44220eb1078574a2c0fc002004041a1a4,
0x47922ac000027c35606d0bb8cb459001808581d820e05b08480fc21a12f20d85d082a0fe20b83fc8461760000c4462631718f84380122c700006b41d21a9007869c01c1a5006868c0181af00592e000c4b700392cc0104b1005029000809f00912bc5881b114e8ed45483b21518eb85423ac150028c5383aa14f800068434c,
0x458457f0b5084c06010f002801c02627c0d58c782ae3160aa0c482a63100a91c7c0682b107d0dd80481aa16206b42a24be03792d81404b202b12c00d85b201012b802475300a80ec45217b15681bc5362b21578ee854e3b21518eb85423ac1500ea853e0001a105e00e009f164819c7281982e881c49300e826605705642af,
0x43cc4cd024930c1a04b9010801c026534161084c060430164043c00a71f01a0f245583bf1548ed45480000d5828459401808684d021613308484c820e13100004388602c800c043426810b099842426410709890c4202002008001420432d164002458e17600105d410417304085c410016f03f91e818e06c00081ac134534,
0x42ee02b24586449060ca23f83208fa11223d826c0e02c91bb0090b640201bc02e4b6811a1bd0198b6c0cf1bf00c8b740a11c300e4b8411c0bd8ab47742a71590abc7642a31d70a847582a01d50a7c00034204f8c3c2f02cb00c042c09810702004340ee109013109817c41c0290020020003080801420432d0ae0c8c3d8319,
0x400071e004043459c0eb10800d4a2c0fc107848441a120105847c8260da10980c000071e187802000a10b16680d44220eb107857441a1ed28b03f04161a220983644260300001c7861e008002841c584010001840400a102003804ca682c210980c08602c8087801400071e0040cb05980020ba839c2e60af0b882b82de0e3,
0x459c0091638c782ae3160aa0c482a63100a90c383c04be03792d81404b202b12c00d84ae009001c02610f0029c7c0683ba1538ec85463ae1508eb05403aa14f800035609f16100400060bb0028b088260d9003804c00071e187802020e2c3161882c34600038f0c3c01010916780d442227710789d841a27510589d0426030,
0x407c10d1671c7c06800909482900080a1165027c58410b168028c5383bc1540ed854a0000d580145a201000180e800a1002138130834076003804ce3e03400484a462e1e225b801c64415a261006c1480040508b2813e2c20518a7077e2a91d90a8c0001ab0858b4002000305d801459a41306d0428030107161842459e10d,
0x45483b21518eb85423ac150000014a3420bc8b08030107020042404c42601d10700a200200800145a210b168043459c3220ad0c603ca00909493080364b8003029000809f161028459410f002801c02671f01a0efc5523b5152028c5380000d58b48030109096841c15641f05e109417a10f0028c6c3ce4bb02c0c843d44c1,
0x442c2b107d0ab41f22ab07c0aa41ee2a707b06bc0705b20b90ac855e00018712b814a3421bb8b281f42b009416c82e41ac0000dd83121af00581c002e27c00e89ec0ea27905509dc15227505409cc35447b0e6868c0184b1005069401a4b3004069c01c4b700386a401e4b80030ac855e1ab16906c453a78715809fc55c3b5,
0x4aa622f2278418a9e0c0224840c07001101e842428207c09e81ec0760d10a2806449201c0001d4847c3441a30d286a434d01b11445a000103688fc0d603d240051490a02c0bb00086fa0621c000682ea2b40b98ac82e22b10b78a7896a06d25c00180de29b0bd8ab476a2a41d80a880000a518a8c602f00700d78ae05702af,
0x434a0840d1820c35e00305280bc14629c1da8a9075c2a11d50a7cf7629a1590abc3562d20d88a740004af01e84f45a801612387e048a05012182344820ec11f87dc000248187152c5a60090a1872c28214309f81f827a14209d818000032d0a211905a2126123005828400912287f84861fa09f82b04821f909d81e8ab6236,
0x407a14116b00101420d004f82809840ea25b810c6ac0c51a5841c8b605f22702b03580000d4821834e0850d282103460830d7800c14a02f0518a7077e2a91d90a8c75429f3dd8a685642af0d58b4836229d00012bc07a13f16a801014202104f815897001e25981386980981a384148a207b22501743580000d4821834e085,
0x42d227904889dc16c27505a964c32657e06381b000206b02a09cc56627f15701bc5360001870d5c6ee38a03811e85ae00404f81bc14202125f80c497001e1a9843469809822b037c8a207c0d600003520860d3821434a0840d1820c35e00305280bc14629c1dd0a9c76a2a41d50a7cf7629a1590abc3562d20d88a740004af,
0x40000a000206a45781a715d86945741a315c86bc0063bf15486ac5a41b114e828c5387bb14d0ac855e00004f0d5c1482d9004850c36a14103c84fc1b813d02e04ec0520000a20c3888e2d700e89f402e27b03a89e415427705489d415017815e91e85ae27315989fc55c787158000061c3571bb8e280e02d800e89f442427b,
0x403875300a800007403c1b00cb45a21882320b44ad02b60a2806449201c0001d486c00371968b6c0220370c400e40663610168d3403c4cd02492e40421ac00002800081a915e069c5761a515d068c5721af0018f245583b515206ac5a41b114e828c5387bb14d0ac855e00001d15a48ca03c04f11441482da075130c1a01ac,
0x455c06f14d80006460a11bd8d286fe0700bc0b740041730a805bc3b61770ed05d43b21710ec124c32c491122923c48838b05d171c23a38d10d172449e38f07d972c33817b1568f0c5562b21578f045543bf15480006460a10bc01b45b801808686c02160da08484ac20e0d900004388262db00880e447403716d95a056c249,
0x45480003a906b461c10901e850c6460a116e80744fa01713d81d44f20aa13b82a44ea0a80bc0b744e62b313f8ab8f0e2b00000c8c14237b1a50dfc0e02de03a05d800427a00e89dc4081730e809f42dc2790b689d42d81750a405c428e16f0a3160831647e089961831848208a81a800206d16e09cc56678715805ec55a27f,
0x408247f06405d858a17906b81c05bc37e01916e81444b70218d2c20e44e09e0de80cc31611016d833251e0f712cc09c20e01a8d1c20a2110f791282705201108c4812c004008000c0a231815f0d3403c4b9010884c06041601f907404c20b0d18834348009017104c5b610f0029c7c09400704a8ac855e3b21518eb85423b5,
0x4f7629a0d58b4836229d0000d5814830e08480f45be01d13e884c4f616913c82444ee0b613a82d4b2e2462bf031c0d800103581504e62b313f8ab80de29b0000c386ee35b1c701c08f42c100105d41cc17305785dc06e16f0ee121013c483065124848e17116085e41ae17b156800056003d2d98dfc6303261c00e380e22de,
0x413c0040508b746440e10a100242822d609e8b5027e05f09d81f495c0b022d031468403c1588a203580000d48af034e2bb0d28ae83462b90d7800c88e2d70a28064ea601501d807c01202e2098b6c21e00538f812800e09520b00fc83a026215836c4fe2ae3c38ac05642af1e18aac76a2a41d90a8c75c2a11d50a7c14629c,
0x45583aa14f86ac5a47bb14d0ac855e1b114e80000740a418700f057c01d13e805c4f607513c82a84ee0a913a82a02f02bd23d0b044e62b30388b7871e0fb2e5894070202826302c8b7a06e1ad061c97001e22f85046982be19382fc632051001004000a09618984e08961051bf00c868c04e1bb0090b740a12590158b64020,
0x464634a0508dfc70e07016e80744fa01713d81d44f20aa13b82a44ea0a81398acc4fe2ae3c38ac00000700bc8b040080a1024827c0244cc01692bc5883601688d0c5801ac00006a45781a715d86945741a315c86bc00654b169892403844716b851403275300a8cb0598009017104c5b610f0029c7c09400704a828c5383c9,
0x45721af001884c06071f0250ac855e3ba1538ec85460a314e0ed854a7bb14d06ac5a41b114e800014800600400f42863230858b780e817600109e803a2770b805cc29a27d0b709e42da2750b605d42901710a385bc28c58e0c8122822e5860c6120822a06a00081b45b817916089cc56678715805ec55a27f15701bc536000,
0x41423790388b8029248306505d858a17906b81c05ba38601c8df80645c203816e81440a0002027c4984bf01892dc0864bb0f40d4c21a34b0838d3c4684560a011382784520e08c782ea3160800c68178004008000c0745260af084006a20f090883424020b08f909c09841e09710680ec1ac00006a45781a715d86945741a3,
0x457c10d167002405c41316d884c06010f0029c7c09444716b801c12a14500c9d4c02a03b00f86b00001a915e069c5761a515d068c5721af0019e1c56027f15705ec55a06f14d8ac855e3ba1538eb05403b01510f0c5560a314e0ef05507bb14d06ac5a41b114e80006ac0a41870b841c847d08905d858a17906b800007a311,
0x44925b8125131c23c0a0002027c3344b104392d43c24c10ac8d142083491168d5430220f0f8912037244c0dd916038852a1130c401fa3140b98c8017a004008000c07420b0d110ac0f0427020109015641809610500b610600c042c5bc322070850801214116b04f45a813f02f84ec0fa4ae05804245be45a0628d0807803c,
0x44e40000520c3c07a45b0a18b700e827a00e85d800427910305d43a227d10789dc2e027510685cc29a1710eb05bc3aa58411e920047858e0c8122822e06a00081b45b817916089cc5660711700e180725c203812fc062353086915828031e0ba94982bc21001a88343e452e1140c9828245e0c38de017237c10b8d6c1645b4,
0x40fa45a062851403275300a80ec03e1ac00006a45781a715d86945741a315c86bc00630e1709eec5342b215786ac5a41b114e80006ac0a401e8b5816034201e12bc5ac44703c800035a03d0a08b3859c10c00c1c7c4d0000084002020c10a0870b78030107161842459e10d167042c5bc10f002801c02600914a8c881c271f,
0x44f82df00081b432606b04d164842257f04881bc5360000380e286ee27916e00082e22990ba8a002e627d0b786bc2f22c10bd8ab4f0e2b00001d480e013d12385d84f827716a00040d618b0368638b062052c4082c0de29b00001c070031218c8dec4f62ce0580d080784af16a111c0b813c004850459c14316e04fc0be13b,
0x45a47bb14d06c453a0001ab02900e013d16f80082ea0820b982042e20800b781fc8f40c703600040d609a2bf85a84f82df0bc8b042f62ad0378a6c00075203804f468437712389e84f017616a00082ea27f0b989f02e227a13a00744ee2d40b786bc4e62b30bc8b042f62ad3c38ac04fe2ae0001d480e013d12389e84f0176,
0x4086245078827c5924af1620d4c21634b0be157c30434301d80d8022039062090434a23f06a11680bc45709f915027c44f09d911c0b824900e1d4c02a03b00f86b00001a915e069c5761a515d068c5721af00180f45ac17916081bc5362b21578eb85423aa14f8f245583bf1548ee454c3b51520ee854e3b2151828c5381ab,
0x409c347115953c11c3180290c4c1fe41d013105807e10800c043436610b026041c080420111909817c31d0fe802059810f002891802c71f025090c2c60071138cb45a25590bf8c8c5ba3760120d8405a38b05d0d442ac3810140e1807237e01916c82324cd024971c23a4bd08d96f40ae5c203816e81440a000212fc0624b7,
0x414629c0d58b48f7629a0d88a7400035605201c02822dc00105c43a816f0a505d43ba1730a81224484485065924c32c17b15680002f03801c20e382ec06d16a00040d6117036832c9161d7242052c0de29b00001c070031918f0e1c2ee2ce00081b419606b089921029647f0a205d85a827916e09ec59c37a03316d83324b3,
0x4b7a057050001013e2c92578b1021e0051a180ece3e02201b004448c01601c831048a0a712184904821a611f83548bc1ca22e07188b40ad22381e449201c3a9805407601f0d600003522bc0d38aec34a2ba0d18ae435e00301e8b582f22c10bd8ab40de29b1590abc7742a71d50a7c7922ac1e18aac7822aa1dc8a9876a2a4,
0x42de07f23d01500d40010368b502ee2ce1c300e4b8407025f80c46a62352ad82d063e17618c014884412f20e81dc218018084836c20e07808584c085417821405dc0102cc19385a064a1671968b44ac61862b086106ec0241b080b471e0fb1ad82c86b215b1c288647020282d9046499a0492e5867098e11e262866cb8224d,
0x45c40020ba82082e60810b882002de07f0bd8ab40001780bb11ec5c001101b80ec0720331a10b1069a01e2570464972021050001013e0200d600003522bc0d38aec34a2ba0d18ae435e00322380a48a00250d58b4875429f1da8a9014629c3dd8a685642af0d88a7400003a05200f02765b216a00082ea0820b982042e2080,
0x43562d20d88a7400003a0520c3c07817809d97445c80020ba877c2e21de0bd8ab40001780bb05b82e449817180cc0700111a6807806e03b25c81b86842cb04f00101420570d600003522bc0d38aec34a2ba0d18ae435e00322380a48a00251da8a9014629c3dd8a685642af0d58b4836229d00000e814830f01e05e02765bd,
0x42ec2e313d00744f221513a88502e61d30b785284fa20c13b8824b3a24824c866090a0cb2c486384e62b30bc8b04f0e2b013f8ab80000701c00e5069a06d16581a00700111b080b406e03b26681c46842cb04f00101420a40d600003522bc0d38aec34a2ba0d18ae435e00322380a48c80601e48ab014629c3dd8a685642af,
0x46c0068122814048608d12083b00700112a50b0006e03b1248070ea60150d600003522bc0d38aec34a2ba0d18ae435e0031398acc2f22c113f8ab8f0e2b00378a6c5642af1dd0a9c7642a31d70a847582a00518a707922ac3dd8a683562d20d88a7400003a05200f00e044622511388a245623288f86ee3801ca0d0c5c6074,
0x40e013b17283a09321971960b30b381710048b1c4f801d188073c4f607413c82444ee0b613a82d42ec2e023e08ecafc09a23d01500d40010368b2c63c0b418b03b862408e2ad0430aa417d2a703046a40311a5010c68c04e1bc02e497c06f25b02809640562da046813c004087801414204938f808899802d1230058698033,
0x404256916d028000809f1648d0c5c639503397445c838101416f45c437601216c85a823f09111900c045c0e2915c384450012913c37844b09b111c05224900e1d4c02a1ac00006a45781a715d86945741a315c86bc0061791608ac855e3ba1538ec85463c11550ed45480a314e1eec5341ab16906c453a00001d029061e03c,
0x436229d00000e814803c03804fc06e2aa020109817c10600c0c8c5ba10b0980e1807237e01904340ee10901310a02ee5c203816e814441c0290c942ce4bf01892dc08631905995843083530858d2c2f85550bf002059810f00280d802271f01100e406624600b0d642b634d00f0cb456c245048090c1e624107913143364b9,
0x46b60b21a6807870c0391968ad848a09026384789720212e101c0ad22da050001097e03104f8b246a610b1a180ec49201c0d600003522bc0d38aec34a2ba0d18ae435e0030bc8b0488e0dc22800a88ae0de22f07248c807e11f82944821231218298ea60151590abc7642a31e18aac76a2a41dd0a9c14629c3dd8a683562d2,
0x48f405403500040da2cb1398acc2f22c108780144fe2ae3c38ac00de29b00001c06c234d38f0ddc6fe3801888c4c63e39415b00c8b740a21bf8b7496e0431a588b8aa60ee19102f862e1742138130834076085006020e07808681dc21202621505e08380520040b3021e00519385a06320b338f8088ac61862aa85f848c016,
0x426a24900e1d4c02a03b00f86b00001a915e069c5761a515d068c5721af00180f45ac2b21578f245583b51520ee854e3b21518eb85423ac1500ea853e0a314e1eec5341ab16906c453a0001ab02900e013f15703a09321971960b30b381710048b1c4f801d18b07484f607413c82444ee0b613a82d42ec2e02410454afc09a,
0x40e239415b0c781683120470c402be55a086153818254c0bd8e040503520188df80643460270d1010e37601216f40dc4be03796e81424b202b12c00d85b20101c7c04409e002091802c0a102492e003c245078933005a34c019957c30636003400e0022037155090c14c24109188fc14a46403f115c1bc450015112c1ba449,
0x40321ac00006a45781a715d86945741a315c86bc0061431551d4c02a03b00f80f45ac3b9153028c5383aa14f86ac5a47bb14d0ac855e1b114e80006ac0a409d090c59200909e86942821a609f848c28a0190a18aa800075201e04e84822b300b091c24c2450d4890c3502410d388fc24a24900e0000ea403c0a18aa80ce5d1,
0x413e01209f002495e2c409e817868617922d860806c01101c860c2820a72b40240abc0f12a5814028a0190a18aa8ea601501d807c07a2d61d50a7c3562d20000d5814813a1228a982364bc0ab02800083500bf827c02403600892bc5880390620d0c58045a02f115027c44702e04f001213f05305042485580b1952c11a145,
0x40c03aa14f86ac5a400001d029007813b1218b240244af16202785b434316015a01e454b076111c05245001291900c03aa14f86ac5a400001d029007813b1208a9801214106a84fc14a13d06a08f802c245153090c592241159851403224900e050c55475300a80ec03e03d16b00006ac0a412304e85ba2da23201f88a002a,
0x43562d21dd0a9c7642a31d70a847582a01d50a7c00007123d05d813e2a600912bc58809e16d0d0c580568048152c0a024400b090c59224115308fc244464030114004a44701484e85ba24900e1d4c02a03b00f80f45ac3aa14f86ac5a40001ab029048c2e200912bc58809e16d0d0c580568079952c11a447014914004a464,
0x40e02e52d90b503580000d48af034e2bb0d28ae83462b90d7800c5642af1da8a9014629c3dd8a683562d20d88a7400003a0520c3c07813b16480082ea0e70b982bc2e20ae0b7838c91619124183288fe0c823e84482f21ce1c300e46fc0321bd01986f00b91a10b10b8411c2dd0284b6c0cf2da046895c0120bd8ab45642af,
0x400003a0d680f0e3c0710508ab801213f15705045b813d16f85140321431551d4c02a13b16480ec03e30e17080f45ac0001ab02900e02c516285e42981770d6921013c38101416f40ae3b51520ac855e0000508d3001207116a027890a14c1c080a069a01e0bc0b14b7a05725c808414000404f8a982ee02b23d826c6ec024,
0x456017b15680006ac45a2280a7054c17701591ec13637601216c804009e002028455c0701629c7c04424617100f45ac30e17086b00001a915e069c5761a515d068c5721af00180ec03e2b21578ea853e0a314e06ac5a41b114e9eec5340001ab02905982cc1968b440122d41b080b469a01e26681249720211e48ab076a2a4,
0x402e16f14f05cc56417115885d456847b0230ddc0704af01781b000207100581ac0d638a011964c12827c15a8ac40281ae00006a401e4b8003069c01c4b7003869401a4b3004068c0184b100506b41184c200d829059813d02f050415a3bf15486ac5a43ac1500eb85423b21518ed45481b114e9eec53406f14d8ea853e787,
0x435c0000d4803c9700060d3803896e0070d280349660080d1803096200a0d6823098401b0520b3077e2a90d58b487582a01d70a847642a31da8a9036229d3dd8a68f0e2b00bd8ab40de29b1d50a7c0003560858ab801213f01504ec04a14315500f407834305b95fc18c44716b851403275300a80ec03e30f01585d8004179,
0x453a7bb14d1e1c56017b15681bc5363aa14f80006ac107162804000603a002840084e04c20d01d800e01318b852490618d1bf8228644036247065001202e18780ac8f60461bb80e095e02f03600040d606b1c5008cb260942098b6c21e00538f812c2ec0020bc805c0e200b13e0ad45620140b78a782e62b20b88ac42ea2b4,
0x405c30f01591ec08c37701c12bc05e06c00081ac0d638a011964c12841316d843c00a71f02585d800417900b81c401627c15a8ac402816f14f05cc56417115885d45681ae00006a401e4b8003069c01c4b7003869401a4b3004068c0184b100506b41184c200d82905983bf15486ac5a43ac1500eb85423b21518ed45481b1,
0x435c0000d4803c9700060d3803896e0070d280349660080d1803096200a0d6823098401b0520b3020e2c51df8aa43562d21d60a8075c2a11d90a8c76a2a40d88a74f7629a3c38ac02f62ad0378a6c75429f1e18aac00035601b8b4402000301d00141fa42702010500b60070098c441c847d0888de411032201b1238328009,
0x463205120e80986b40f52cb046071c045263012092603719382fc8560db001004000e013002825862604123f82706f602720b00fc2102de0858ab801202e18780ac8f60461bb80e095e02f03600040d606b1c5008cb260942098b6c21e00538f812c2ec0020bc805c0e200b13e0ad45620140b78a782e62b20b88ac42ea2b4,
0x42f62ad3c38ac0f7629a0d58b4836229d1df8aa47742a71da8a907642a31d70a847582a01d50a7c00035616a029827c00912100582761c712387ec48a0f012083bc28207c09e81ec8bc1852aa08c08a0108124807047e2b70a18aa807a03c1a182dcafe0c62238b5c28a0193a9805407601f1a60190b100cc1c0006890a02c,
0x400e0130360004e3e04b03581ac2ec0020bc805cb260941c5008c6f60271c0006870e08b1bf82286f20881bb80e00e200b0ba8ad02e62b20b88ac42de29e13e0ad45620140d7000035a08c0d4803c34e00e0d2803434600c261006c97e0a325c001896e007259802096200a25780bc1482cc0a28064ea601501d807c0de29b,
0x44921620000918aaa14114e0a708b60c42288b4007001101b8b446980642c4033090a02c18c8144004010002825883a02620b00fc2102de0838b142162ae01e80f047e2b72238b5c01202e1a382486260411a983d069616f1a285ac6860b718780ac8262db2c182748fe09c2c78338b0e1162c08628afe0c623d811821e005,
0x42c424507809041de13b01284fc05406f14d85ec55a7bb14d06ac5a41b114e8f245583bf1548ed45483b21518ec05443ae1508eb054035616a0ea853e00001b09188a05551628040006051002825883a02620b00fc0003190030c4801010915b8aa807a2920000918ea4143157005848612411f83544820ef12283c0ea619e,
0x456417115885bc53c27c15a8ac40281ae00006a401e1a700706b41121a5006868c01817916113300b24c200d92e000c4b700392d40da4b300412c40140a416c827c0244af1620d0c2f43480610d1812e54b04680e002224200b00f452023f06a113027444a02e84f001244715f850c55c14114e051403203b0689d4c33c249,
0x400003609d04f80701423a90a7002000301d00142e6427020106025810616f042456e00902990c05903130208cb009a32201b0c5428a10b0d7043c00a0070098c6005847f08a12600aa48e023920447c71f025921007a06a00081b413a17600116101265820490e5009e38a0118df40c437b0138e0003407100585d4568173,
0x401c1a5006868c0184b800312dc00e4b300412c40140a416606bc56a2b106906b40e627d0cf86ac5a41b114e8ed45483b21518eb85423ac1500000ea62d000006a45781a715d86945741a315c86b40e61af15a8ac41a427d0cf86ac5a41b114e8000ea60a416600242820ad09e81788b609901e004428a01901d83446ac2d4,
0x420e0ab20f82f084a0bd00200400062c5000001821c31a1918c9c6400080840b705bc10b026041c0f042601d10a817e0000870c8c64e008084000c58a29c01c88c4aaa2c509f80a82760250a18ab8ea62d000000d848c34d2280b6803875316800004922d600c9d4c5a00000a28b441a275316800000762cc00006a401e1a7,
0x458055c0ff952c0a034e0850d2820c24400b090c14c23f052914827a44e056111c1b824115984f801214315701bc53617b1569eec5341ab16906c453a3c91560f0c5563bf1548ef05503b61528ed45483b21518eb85423ac1500d585a83aa14f80ec59824916b1d4c5a0145168800048c13c0a000f007213a16e8b7821612e,
0x400271f02581b448217600116400ca58a05c0e5009e38e0228e280463830318e0003438902201c401617515a05cc56417115885bc53c27c15a8ac40281ae00006a401e1ad0aa869c01c1a5006868c01817916113300b24c602413080364c101f12ec0b04b800312dc00e4b300412c40140a416c827c0244af1620d5021e343,
0x43562d20d88a7477e2a91de0aa076a2a41d90a8c7602a21d70a847582a01d50a7c0762cc1248b5800003c2230d1469235538f041c0102df0080014178003028907825a41d01304205b80090298c8408432c0268c9806e32201b0c6c0c231801610c059048d03512600aa49204f923808e487066921007a10f002801c02606a,
0x4b200652c2024c7140231be81887120440ba8ad02e62b20b88ac42de29e13e0ad45620140d700000e218923d8af435200f0d3803834a00d0d682c434600c1bb8b282f22c2261006c98203e25c001896e00725a81b4966008258802895e02f1a18b001482be2a58b4c61e2c3003804c8480ab21381000de29b0bd8ab4f7629a,
0x465a0530040b7c20c0182098b6c8602c80868a602162970848a5821e0050a18ab888e0290378a6c2f62ad3c38ac0f7629a0d58b4836229d1e48ab076a2a41d90a8c7602a21d70a847582a001d8b30ea62d0000091807813b1a28d246aa71e15e804000a0bd00180e864204219100d891a06a247011c0d400103683242ec002,
0x45481b114e86ac5a47bb14d1e1c56017b156800007813b1a2891869235516501540d400124c81340da0c90bb0008b080930bc805c72804f1be81880e200b0ba8ad02e62b20b88ac42de29e13e0ad45620140d7000035200f0d3803834a00d0d682c434600c266016497000625b801c96a06d259802096200a0520b2461c02e,
0x45943540870d2018434408191601c044c09c91200f413a16e800027814012300f00722bd00105e402e07100585d456817315905c456216f14f09f056a2b100a06b80001a9007869c01c1a500686b41621a300612e000c4b700392cc0104b1005029059230e04a85dc0960060251c7857a03b1660eb05403ae1508ec85463b5,
0x456817315905c456216f14f09f056a2b100a06b80001a9007869c01c1a5006868c0181ad09512e000c4b700392cc0104b100505ec55a7871581eec5341ab16906c453a3b51520ec85463ae1508eb05400000bb00f414a2ca165000006c2461a68af457a03800880f421214103e04f40f645016d00ec59800001b091869a2ca,
0x414a2ca2578b5407801109f0a706ac2d41d50a7c0762cc3a98b400000360a105d827403816d021c96006c0d6000013c2d90d48af034e2bb0d28ae83462b90d7800c14a2ca1a2841007801101c80cc8a002522401e87582a00d58b4836229d1ab0b50f7629a1590abc0762cc00000d869817609d8b4c00417900b81c4016175,
0x41482d91a3025c13e012225017495e2c409e00246862c00a0829ca9605012200584822b3121858447e1602238afc07a09809f80a8aaa0c322880cc0702da09d8b4c2862ae1a68af42f62ad0d58b4836229d1da8a907642a31d70a847582a01ab0b5075429f0a28b440762cc3a98b404922d600000d848c17616e8b6413e012,
0x407a09809f80a82760252aa830c8a20330a18ab80de29b3dd8a683562d20d88a7476a2a41d90a8c7602a21d70a847582a01ab0b5075429f0a28b440762cc3a98b404922d6000091869803916980082ea2b40b98ac82e22b10b78a7835c0000d4803c34e00e0d6822434a00d0d180302f22c225c001896e007259802096200a,
0x407a0a515f80040d60690368324b120642c2024c6fa0621c000684f82b515880500e22c60d700001420210d4803c34e00e0d6822434a00d0d1803097000625b801c96a06d259802096200a0520b646900c21a3025c13e01222604e889405d2578b102780091a18b002820a72a581404880161208acc48616111f858088e2bf,
0x40762cc00000d848c2c001e111c5ae34305b8c3c05657f06311ec08c06c00081ac0d25890320e0003437701c01c401627c15a8ac40281ae00006a401e1a7007069401a1a300606b42544b800312dc00e4b300412c40144af01785145a206f14d9eec5341ab16906c453a3b51520ec85463ae1508eb05403aa14f8000698177,
0x4ea62d01590abc77e2a90d58b487582a01d50a7c36229d3dd8a680762cc00000d80700a415703808b218109d0a706a815909f8b5498019a257004835800004f0b643522bc0d38aec34a2ba0d18ae435e0030528afc07801101c8b4c2ec2dd1a68af42862ae3a98b407782a81d50a7c3562d20d88a746ac2d43dd8a685642af,
0x45521b114e86ac5a47bb14d1e1c56075316801bc53600001b00e057a0360bb0a9891c19523d826c0e02d818786d86460e20a10a7027607a1c582e889210422388a8b8e24e1a2021c6ec02409f8b546842c426103a896006c2d9008095c0120d6000013c2d90d48af034e2bb0d28ae83462b90d7800c8b609901e00446ac2d4,
0x408e31515c123c06c3190df8c8c1c414214e04fc05413b01285e402e4510848e2804637d03101c401627c15a8ac402834c15f86b80001a9007869c01c1a5006868c01817616506b42544c200d92e000c4b700392d40da4b300412c40140a4157116c13203c00880ec59835616a0eb05403ae1508ec05443b21518ed45483bf,
0x476c2a500000d814a3230a08ae008231204711fc22854e060960812424616000e053800001b11284fa37a0bb81ac68e2ae004850c1c413f14884ec51e322047890c2cc23f0b2957822014105684f40bc45b04c891858003814e05145a235616a000006c03d1510af400003601c0a701265850648d2045806c000913437406b,
0x435a1581aa04386a418022c070c8ac0df22584dc00e0132180b2021e00538f808848c2c001c0a7097605825f828c98203e26301209980590d1803096200a0d280349660080d3803896e0070d4803c9700060378a6c2f62ad3c38ac0f7629a0d58b4836229d1da8a907642a31d70a847582a01e48ab07862ab1de0aa07742a7,
0x4b160cd1a708cc90c0612ab07f06342dc0848adc6260ed2a7830068e2ae004814c642042196013464c03718c00b091a06a24c015492409f24200f40d400103683382ec0022c80194b1c0f40bc805c72804f1c701147060631bd809c70001a1c4811070e08b038802c2ea2b40b98ac82e22b10b78a784f82b5158805035c000,
0x48602c80878014e3e0221230b0007029c0a18aa807a2a225d816098203e26301209980590d1803096200a0d280349660080d3803896e0070d4803c9700060378a6c2f62ad3c38ac0f7629a0d58b4836229d0a28b4476a2a41d90a8c75c2a11d60a807922ac1e18aac7782a81db0a94ea62d000000d814a13a09f0c8c57a0b8,
0x401205318d8184626041196013464c03718c00b090e0cd23f8450930055249027c90803d03500040da09d0bb0008b140b82c102482f20171ca013c71c0451c1818c6f60271c00068712044038802c2ea2b40b98ac82e22b10b78a784f82b5158805035c0000d6822469c10a1a3025c8a41c022501742780090a08ae000e013,
0x46f6027038802c2ea2b40b98ac82e22b10b78a784f82b5158805035c0000d6822498401b0d1803096200a0d280349660080d3803896e0070d4803c9700060378a6c2f62ad3c38ac0f7629a0d58b4836229d1da8a907642a31d70a847582a01df8aa40000a51910d1c5700652c881a86a810f2460108ab81641900b702122b7,
0x457032315e80e053814315500f45444bf05193080361a300612c40141a500692cc0101a700712dc00e1a900792e000c06f14d85ec55a7871581eec5341ab16906c453a1451688ed45483b21518eb85423ac1500efc5523ba1539d4c5a000001b029427413e15f811c0d400124780d80da09d0bb0008b040920bc805c714023,
0x455a7871581eec5341ab16906c453a35616a0ed45483b21518eb85423ac1500f245583c31558ef05503b6152800006c0a509f8aa408e06a000923c06c06d06705d800458e07a05e402e38a0118e1c11607100585d456817315905c456216f14f09f056a2b100a06b80001ad0ac0d4830045606f850001213d02e912c12e347,
0x40343890220dfc11407100585d456817315905c456216f14f09f056a2b100a06b800032204786b42aa55e0880d3821434a083116c0be45209e913815844b06e801c026430164043c00a71f011091858003814e12ec0b04c101f13180904cc02c868c0184b1005069401a4b3004069c01c4b700386a401e4b800301bc53617b,
0x46ac2d41e48ab07862ab1de0aa076a2a41d90a8c75c2a11d60a800000360528ae00ca5910350d5021e48c02115702c832016e042456e31307680240a631b030953c18032c0268c9806e318016121c19a34715712600aa49204f921007a06a00081b422c17600116281705860b785e402e3940278e3808a3830318dec04e380,
0x464408f0d682c4abc1101aa04386900c21a2040c8b607d22c038089813922584d889007a22380a42742bf09f8aa435200f0d3803834a00d0d18030998059263012098203e25c001896e007259802096200a003804c4260302180b2021e00538f808848c2c001c0a7007a2a20378a6c2f62ad3c38ac0f7629a0d58b4836229d,
0x441e121106848041611f0018b142142de0848adc20e2df18983b40120531908108a9e0c0196013464c03718c00b091a06a1a38ab8930055249027c90803d03500040da18a0bb0008b200652c005ac2f20171ca013c71c0451bd809c70001a1c481106f2088038802c2ea2b40b98ac82e22b10b78a784f82b5158805035c000,
0x453a3aa14f80ec598753168000006c3131888c7c54c2a623d826c2ee1ad1bb0090b6402004f0b6414a2b80040aa46ac2d41d50a7c5642af00000d80e22ae16684285bc004008042459e107161801c02600305d904c5b610f0029c7c0442461600c3857c03d151029457003b166000006c00815487c0a5222510800d4008010,
0x405413e004850437a13d09d91382fa5530770c5c58e10f0029c7c04424616000e053814315504ec59230e15f00f454437601216c804034a02186b00001a915e069c5761a315c86945741af00192d814037e01916e814209e16c829457000815481c455c2b21578f245583b515205145a235616a0ec85467bb14d06ac5a41b1,
0x45761a315c86945741af00192f80de38601c970823809e16c829457017916081c455c10901f905c1fe00815481bc5362b21578ed45483c915605145a235616a0ee854e7bb14d06ac5a41b114e8ea853e03b1661d4c5a000001b0c4c6222b015b0e540ce38101417440e25bd037133005a4b800f0d800d034c01991900fc450,
0x45c006d16585dc59c3810140e540ce5bd03717440e24b800f133005a34c0618d800d05540599190286318029050001241d03b84fc1bc13d09f8430030456086042c36855b05a108844831f153041c0b641507f043c00a71f011091858003814e050c55413b1648c3857c03d1510dd80485b20100d480621ac00006a45781a7,
0x435e0030528ae02862aa01e8a8807029c0878014e3e0221230b000de29b1590abc76a2a41e48ab028a2d11d70a847582a01d50a7c3562d20d88a740762cc1ab0b50f7629a3a98b4000003615380242821b809f84d427a1b70a18aa82762c91870af807a2a20528ae028a2d101d8b30ea62d000000d88922a602a01a800247b,
0x4aa80b31b001a0630052232050883a02609e00242100180a084dc27e0dd08686c82161b1225030482c21f2a7823820e05b1898ac082a0fe188057ca9817b2248a982f22c10388ab80102a91bd019868c04e1a2021c6ec0242db033c96405625801b0b640200d600002762c91870af813c2d90d48af034e2bb0d28ae83462b9,
0x42762a6000090455e1662af0a880002431570594abc2a200008fc5380991ab0b508b429c00000f455805f22d0a7000013f15481f48b429c00004ec54c2381ab0b5006c2a700015785442371ab0b5006c2a700011685381440bb0b808fc11323d01500d40010368b2c7020282de81b872a06725c0078ba20711a6030c99802d,
0x464408f38f808895e2c4123005869a1081a180ec48a0a722881f088e07901b0a9c0de29b0bd8ab4f7629a0d58b4836229d1da8a907862ab1de0aa076c2a51d90a8c75c2a11d60a806ac2d41d50a7cabc2a21248b584822af11f8a704862ae3a98b4007a2ac00005045542aa3a98b4007a2ac000050c5602b33a98b4007a2ac,
0x491a19223d81180d800103581a42ec0022c4819071c0451c1818c6f60271c000687120441bb80e02ea2b40b98ac82e22b10b78a784f82b5158805035c0000388b1835a0e9050808435200f0d3803834a00d0d180302f22c2263012098203e25d816097000625b801c96600825880288262db0520b6421e005003804c13e012,
0x406c2a72288aa400034d15300ec06c2a72238a98000343156072027829c000117c55407b09e0a70000451154817027829c000111c54c0090a28b442862b009f8aa42762a60a08aa800013c14e03d4b2c1181ad88e49260372b1880064e2dc0848adc01202e18c00b0636061189810464204218780ac9080cc243863c8fe09c,
0x414829f000130454a0581db0a9414829f00012ec55c0061da8a9014829f00012e05460071d90a8c14829f00012dc5420081d70a8414829f00012cc54000a1d60a8014829f00012c45542d91ab0b5013e2aa000029053e0121d50a7c95e2a7000027c5542c40d58b486862ac00012bc54e18501b0a9c8be2aa0000d6c552108,
0x43562d20d68a900001ae1560b186862ac1a68a983562d20508ad800007115c03a469a2a625c0a8c0001ad152008476a2a425c0a8c0000a115b003c9702a300006a454200e25b8a840001a715980349662a0000069455e00c2588aa80001a314f8b086862ac0520a7c00017915581207862ab0520a7c0004c615400f87782a8,
0x400038015281109822a50d70ab000038915502209622aa0d70ab000037915380e095e2a70d70ab00003771520ad035c2ac00005d45422b20d70ab000017314f8ac435c2ac00005c453c29e0d70ab000016f14e8ad456229d0d70ab000027c14d0050f7629a0d70ab00002b114e800036229d0d48a8434e2b30d18a7c34a2af,
0x400006c14f812c2ec29a0001c7c53c0691c00a94b122a800001ac53a0020bd8ab42f22ab0ba8a842e229e0b78a742e629f00005d85340f51ad8aa44f829a000165c54c0641a68a984f829a00016245500452630aa035c2ac0000e3855c06325d8ab835c2ac0000e0c5400272598a8035c2ac0000dec54601a25c0a8c35c2ac,
0x471c2ae2cb8a980d829f000124854a0cc2c48aa07002a50360a7c000484150063c7062a00360a7c00048715182706f62a30360a7c00047f15486487122aa0360a7c00048d15384446f22a70360a7c00047d15201186ee2a40360a7c00047b1508014e3e29e000043c53a01338f8a7800000714d80040e22b80378a6c0d629d,
0x401229a18c0a8c00010914f80b882629f1878a9800000914d00dc2ec29a2490a9400032615000b02ec29a2420a8000031815181842ec29a2438a8c00031b15401042ec29a23f8aa400031315381082ec29a2468a9c00032115203902ec29a23e8a9000031115080ac2ec29a23d8a8400030f1530b6c21e29d000104c53e118,
0x400000314e83f46222a120a0a7400000514e01e020c29c00010ac53c05b0830a7000041414e8b7821229f0048a6821e29d0858a8800010614e06b827829c0a18ac0e3e29e1238a9000010b151023cabc2a21918a8c0002471520b7000e29b0878a746362a81930a8001229a1908a9021229f0000c8c5462b71898a9c00e29b,
0x1008001c53600914d000c53a00514e000053c0bf1930a8085629e]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 fn2 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn2 rows (by decide) unsat

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 fn1 t → 6 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 5 5) (rowVec 5 21) (by decide) (by decide)
    (rowVec 4 5) (rowVec 4 0) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨4, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 6 37) (rowVec 6 53) (by decide) (by decide)
    (rowVec 5 21) (rowVec 5 0) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 3], Gate.mk GateOp.and [1, 3], Gate.mk GateOp.and [2, 6], Gate.mk GateOp.or [7, 8], Gate.mk GateOp.and [5, 9], Gate.mk GateOp.and [4, 10], Gate.mk GateOp.not [11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_71542__k7

theorem PEqualNP.Outside.V_meta_71542__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (243194379878006783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (243194379878006783 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_71542__k7.upper, PEqualNP.Outside.V_meta_71542__k7.lower_0⟩
