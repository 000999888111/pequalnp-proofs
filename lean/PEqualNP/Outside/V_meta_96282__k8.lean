import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96282__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22758184393293413387881059272171192319 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (2242545495423524863 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (286463263 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (4895 : ℕ).testBit (tableIndex x)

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

def F : List (List ℕ) := enc2 4 4 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x40000000000000000000000000021a00000000000000d800005a800000000000002d20000b407e03ee000000059c00000000000001361660b281900001f600001e40000000fa82683e81640000000000000086000000000004c87cc00000000000000f00000b1858821604200380e004a0320008040008016001001800a00f,
0x40000000ff8000222000000000000000000000003fc000000000000007c0000000000043000000007206600001583fa000032800000009f00000000001fc00000000001fb08800000aa00000000001b6000000043c3f41f90b884380f600006d05c013c09d03d027000016f0b705b42d8000000000000016b00000000000d9,
0x4000000000000000000002b884041e20e01a083400000000002881ba20c105882806600010488200ce17703f81f814207d00000002ec11408983702240000000000000000000000000017500005d02e6207103000000000010280000000000000000000204101800040400000005c80000a010088000000000000000000000,
0x400000000005f8000000000000000000000000002fa17c0bd8460000000000000000021a0000000000000000000000000008b886408a2180000000000000000085c000000000000000000000000002f403a10b00001c0116000000042a17902202901be0a306f00000000000260850426027109084400000000005e022a000,
0x40001860c280000000000000000000000014000023804d11388980000000c2000000001e000060c23611a0c10894448223016800002600005300904440e100c0884440011000000043e0a5000060443c21d10e000000000010d80000000000000000000000000046430000000005fc00000000000000000000000000000000,
0x40000a907182a04600000c7000000000000008bc0000000000000000000000000000000001d800000011f00008b8000000000000000000000008b400022c0000000000000000000000002e034038845618d0000000318000000000031603505386284541890c40000100000013000023c05811488a0000187000000000011d,
0x4000000000000000000000000000000000000000000000000000046a00009184881ca19100000004680590000390154000000000000000000000000000000c80000000000000000000000004084840002330000000000000000000000000009000000000000000000000000000000046418f00008c40000000000000000000,
0x447e1980cb80000d400000008f832c1950ca08f447800004182b00d208205588ec00023a11c88e046e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011b0000248000000000000000000000000000000000000000000000064c00000000000003240e6,
0x40000000000000000000000000000000012280000000000000000000000000000000000012200000000e70000000000000000090c0000000000000000126057000000000000000000000000000000000000000090833a000000000000019c12082b4000125000000048019b0cd01ac00000000000000000000000664000000,
0x400000012a01b40000000000000000000000094c0d825200000004a20000000000108250000000000000000000000001270000000000000000000000000005906840000000000000000000000013849e24e000093449824b00000001621a0000067c1600e905783a000024a124892048e2460cf00000000000000000000000,
0x425825e000069034612b12e80000000000000000000000000000000012a04280000000000000000000000000000000000012e096c4b425900006884b0000000000000000000000004ae12900000000000000000000000256000000000000000000000000000940000000000000000000000000009540000000000000000000,
0x40b60000000000000000000000000000000001bc000000000000000000000000004c200000001180000000000000000000000000000000009700000000000000000000000000000000005a0000000000000000000000000000000000dc000130000000000000000000000000d480a40001a8000097c34e1a60d284b40000b3,
0x40000b40000000000000000000000000000000000000000000000000000000000000000000006a80000000000000000000000000000000007500000000000000000000000000000000000000000000000000000000000000000000000012f00000000000000000000000000000098800000000000000000000000000000000,
0x40000b700004dc16c269000000000026809b06b01d800000004d42680001338000000000000000000013300000000001ab13300000000000990000000000098800010e00013284c000000000000000b803c075800000000001782d40000860000000000264000000000000000000004c600000000000000000000000000000,
0x4362000000000000000000000000000ed000000000000000000000000000000000000000000000000000000004ec00000000000000000000000000274000000000000000000004e400000000000004da1b000000000001af0d70000000138000000000026c00006b4000000000000000000000009ac11208800000004d4000,
0x4000275000000000000004580004e8000000000037405e13980f41701b900000000000f3038017400000000003c81e2000000000037000000000004e41b7138800000005000000000000f009f000000000007786d80001b50da03b84e026f00004f436600001584f04dc000015013c114000000000006c0000d90000000000,
0x41ec07113f86fc0000000df017c4fc0000000000000000000000000000000000001ea000000000000014100000004fa000000000000027c13d8000000000000000000000000006f400000013d000028000013c80004f00000de03d000000000000004ee000000000000013f00000000001bb13b00000000000000000000000,
0x4000000000071c0a42880000718000000000000000000014380000000000a580001fc286046000029407414283f41740fc14203ec50614901803e8000000000052007e14714103e400000000000005020000e2800028c1c400000000001c302385143840f80e0800000000002880f828814303983dc0e40000e00508172280,
0x400000000002380c000300000000a600000000000580230000a400000000a785381fe1cd0000000000000000000051e00000000000001cc00000000000000a68234396000000000000000000000000000000000000000000000000039428e000000051a000146000039228b0e4053000000000000000000001450000000289,
0x400000014a80000000000000000000000000010000000014a00000000000e8054c0000000000000000293149000000000001080000000c20248548000000000012018200003a80805220000000074000000060000000000005f82f817a0000000000000000000054439e01f000000017800000000002a00bb00a80000001ce,
0x40001d8000000000000000000000001d7000000000000000000001940c900000000000c8063831818a0c4000024400000004801503ac00000000000000000000a643aa000000000000008f00000003a82980aa8000000154000000000000000000000000000000a5c0000000000a583a6000000000009400000007481861d1,
0x40000001500000000000000000000000014f8000000000000000053c0000000000000000000076c000000000000000000014e8000000000000000000029c00000000000000000000536000000000000000000007680000000000000000092066833019600000000003b2000000000000000000000005340000000000000000,
0x42ba1020ae025820215b04a879412815a000000000000000007902b21580ab8abc3c61e20f087802ac2ae069077c0961de0110ab45582ab08001840002aa06881043ba09315480000000d01540a9c54c000000033c54a1dc15200000000ce00d805003800000000645462a2000000000000000000000002a10000000000000,
0x457e01a00000000000000000000000000000002002400e006803001600a0000af80000000000000000000000000057a00015e0aec57400015c8ae00002b7000000000000000000000000000f5057c56c2b50f484201a82b415987a02bc2b2158879c20e00015804180001050f300000000000000000000031082034c206097,
0x40000000000b1c1ae000000000000000000000000000000000000000000000000000000000000000000d600000000000000000000000000000000058c00000000003e400000007c4000000004818c58a2c40000b0c00000000b85840002c20f803540002c10f787b83da160031000058009803b81d806e00000007b03d6109,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001648b202140000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4598000000000000000000000000000000000000000000000000000000000000000000001658b2800000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x43de1a306a12e008e0a4000827c0565b30d30ab000c1af0688acc55a1ad0250ac43bc1ab0108abc3ba3aa06406c41242b50ee1eec19e0a30600ed4122628061988c19431805a801803071e020189419634c05b80e819a752068189c19838005c81b819c62b064987418a61b062188418e61f0630000f0e0a01530aa05542cc,
0x43460d425b807014800104f80ac3522bb2d986945542cc0d7834435a04a0d580847540c81d907603620923dd833c1460c01da8244c500c331183286300b50030060e3c040312832c6980b701d0334ea40d031383307000b90370338c560c930e8314c360c4310831cc3e0c60001e1c1402a61540b340001a90c4069c5821a5,
0x43460d4259807814800104f80ac3522ba0d38ae0b661a41540b3435e0d10d681283560211d5032075c1d70d88248f760cf051830076a091314030cc460ca18c02d400c01838f0100c4a0cb1a602dc0740cd3a90340c4e0cc1c002e40dc0ce3158324c3a0c530d8310c420c730f83180007870500a985980000d3861834a1ef,
0x40284b001602900021a2000027c0561a915c869c56e1a515b16cc2582a616606bc1a21ad02506ac0423aa0640eb03ac1b10491eec19e0a30600ed4122628061988c19431805a801803071e020189419634c05b80e819a752068189c19838005c81b819c62b064987418a61b062188418e61f0630000f0e0a0166800034a183,
0x454a78716600000de2cd00006a431a1a50c5869c30e1a303f930c1844bb02412e403e0a016686c41247bb067828c1803bf0ed0edc3b23b504898a01866230650c6016a62506586ac04200600c0d3016e62706606b409471e02000e819a38005c86bc1a275206801b819c61f063188418e61b062187418a62b0648000f0e2cc,
0x4122628168800076a2da0ec18a05a20001d90b6453262816880007602d80eb98a05a20001d70b5c3ac62816880007582d606418a05a20001d50b543b87bb168000056a2d40491eec5a00000d88b4c5507bb16800001462d21511eec5a00003140b445527871660000f762d01539e1c59800013f8b3c54c78716600002f62ce,
0x40020a102902941a84af008027c0560a31690ea85aa00015316c83462d115098a05a20001e48b90540628168800078e2e314f98a05a20001e28b8853c62816880007842e114e98a05a20001e08b803b4628168800077e2df14e18a05a20001de0b7853662816880007742dd14d18a05a20001dc8b703b2628168800076e2db,
0x4e3c324187801041420c1078ba002a10906c041c21042c076002001c00301704342ae10b0f1145c1c800700d843c02600038f0ca061e00410508345ce1b021785a801000e083005400602e08685582161e1084877ca2e190003806c21e0130001c7865430f002082c5cc03110888e441e23810688dc4162360000848a682e5,
0x45ce20b173001406a30e0700cb41c632b0c78ca44643251180c744564ae02913340a64cb0ea132452e4c514a92f452400700d843c026534172884c03471f0108ea85aa3c91720f1c5c63c51710f045c03b916e0000b641ab0508ba402a10b086041c2101090f510a0274008007000c05c10d0ac145c24200700d843c026000,
0x43dc17916011e80e21710af85bc0c207000289ec49a06b0a109cc4b027512c85ec59c06f16680006ec3111bc89f00d85972c00ba04c632c0548ab82c04cc04802900020a1174827c0563c9172028c5a43aa16a8000ba05b20d58b9c02a10d0b3041c21010b0f584243d44200d6002001c003017145c244210018883c5d020d,
0x40d827717600dc4f22b513b8ad04fe2cf3c38b3000027c13d09d04e417917588782f000f0ba87b42e61ec0bb87b893028f0b8857c2de06103800140d61420368504b0224e2bf02c04f803713d89744f21a313b86884ea12a13989702f62ce0378b344fe2cf0000dd87283601a18cb46883792ce0ba801e17503f05cc0fa177,
0x439616f03081c000a06b0a105e43d01770f385d43cc173157960449417b16701bc59a78716600007202721bc81b04ea2ee03881c03ca47b03e05b801e17908385dc2ba17508305cc20a1710821e1c59817b16700006ec2731740ba0b2c25b2c089300003761888de44f806c13c8bb45d059612d16044960001bb0c446f227c,
0x40002b31bb0e5035a0a11a18cb461c31918892c05e600503581c80e21ed23e882c0de2cd0000de40d82780ba8bc800a06b03901c43d847d10501bc59a0001bc81b04ec17317880140d628203881849080dd0378b3400038013901b0b1216f17800140d6072038857c8fa2090378b3400037903609d02e22ef0bf05c001e494,
0x4486246120891447e19d000092065a56817501c40e00d323d85d82ec00f0ba8bc82e62f10b78bc02e22ef0bc8578b1025113d00dc4ea2ee13c8bb44ee2ec03685384fa12b2ce0ba86f006d2da073468a1821c081b8b7a0741c882ccb9a1d31b0816099a0531398ba0f0e2cc0bd8b384fe2cf1d60b587922e41e28b8876a2da,
0x43522240d3888c34a2220d6812835602138f01001462d21da8b687542d50d88b4c7582d60001d4c9622ee0030acc00e2ad0060aac0162a90050a9c0122b10ef0abc3ba71e0200ad45a87bb1680000ea60a40d78bb400613b162850c12c14104a84fc12813d04985143b60003a91c7842210712308fc5d8024123892448a247,
0x476e2db0001d4c2de2f200082841840a5023930831a4b90c4028c5a43bf16f8ed45b400004f06a45e2001050807c14a01c25c061c96c1860518b4876a2da1d90b6400009e0d38bc00020a1024029403c4ba0c592c83060a31690edc5b63ae16b800013c1a5177800414201f04f808897007f25780403440000d78bb414a014,
0x40001a9178869c5e01ad02506ac04271e02006945de09f02f868c0584b117701bc59a3ac16b06c45a63bf16f8ec85b20003a985cc5e800503581cc0da03d24384548f80321bc80740e20081c100b49740200520bb435c0000d48bc434e2f00d6812835602138f010034a2ef04f817c34602c2588bb80de2cd1d60b583622d3,
0x45ec03713c8ac44ee2b013a87984fa2ac13d8aa80e20081398ba06ee01225780081482ed0d700003522f10d38bc035a04a0d58084e3c0400d28bbc13e05f0d180b09622ee13f8b3cf0e2cc1d60b583622d31d50b540007530ba8bd400a06b0a581b407c48f08b920804c0710040dfc04a4b700e0e281504c202482905da1ae,
0x4ea62f600005145dc2a33a98bd800003b17680140d602f036811890a0a223f00cc2e000f0ba8bd42e62f40b78bc870018a1bd809c0e200825c011c96601e0520bb435c0000d48bc434e2f00d28bbc13e05f0d180b09622ee0d580842ee0ff0d681282f22ab38f01000de2cd0bd8b3876a2da1d70b5c3622d31d60b58000753,
0x408e2b200312e43142af0068ab40182ab0058aa40142a70049eec5a03b516d0ad45a80001580e0035e2f5000828409009f0e712e80ce4b50c202940c43490db913021e34e04500f02b245302104e800614304b04fc12814104a84f41260a31690edc5b63b016c05145dc75317b000047e1ad17a0a90ea62f600009245e41db,
0x434a2f817381c45862730839e1c59800001e85e45d62eb13e87a44f615e13a87a0f0e2cc00001c04e41791738bac4fa1e913d85782f000f13a84a82ea1802ce853893214d0b783742e60de3c38b302f62ce00005c02ec48403801b44e439416880003562e70d18b443622d300006b035c2a62e8069034c1a82d90bdc00e0a5,
0x45f215510500c40121301088bb041e1f110687c0828077083005421a10908583582120d5109806821e0131880604e3e0210d50000346010258017c95c02209d000c28609609f825028209509e824c35a2f43a98bd83622d30d28be07582d61d50b5428a2ee000091847e1ae0d4069813e2ef01102785de4af10f8ea85aa000,
0x432a32c12409185f254c11d95a033a0a31690eb05ac3c9172000047e09e0d58bb03a80a0000932831e0a51620ca83600080aa8828062211176083c3e220d0f810bc2d410600a843421210b06b04241aa13a001850c12c13f04a050412a13d049843c02621300d1c7c0423c7171828c5a475317b05145dc00011f8278356246,
0x495e2201d50b540001a7177838035400018782083460101230bbc95c02204f0be4a9623a0d68bd03622d30d28be07542d500008fc35c1a80d30bb00020a100f82940284b803f92c00581a200006ac5d81ad17a028c5a43b516d0eb05ac1b116986945f000011f86b83501a604f0be40020a500a02840a64b008c93301c6310,
0x45aa7bb1681d4c5ec2b516a069c5de145177000047e2f90030abc01a2b300386b85d82b112f8ab434c2ab0d28aa43482a709602940041a900b96d011a5b201592b804434507700f02b244803d04e800614304b04fc12814104a84f41262b516a1eec5a01a71778ea85aa3ac16b05145dc75317b000047e09f178008813c2f0,
0x436603b17688fc5f20001a215342762ec0a081b000a37700901ac29007100412bc00457e05816240d60a400389f00322b20030e005ea2b10088abc01a2ad0060aac0162a90050a9c0121ae17606a45e209f17805e45d63420d90d344e403c0ac91403f844704d84e80061ad17a050c12c14104a84fc12813d04981bc59a3aa,
0x40001af24285d85e800f0b980982de03224180f88fa03d1bc80749620141bf809496e01c0bc8b9c4e62e81bb804895e0020388020148007159001855e00d1568030562011153802455200a155802c2e20a20ba828c2f62ce3dd8b4056a2d41d50b547642d91d60b580001af24285d80da2f000200dc4de03d01b11200f4039,
0x47542d51e28b887822e000006bc2740370a101ac5e000f0b9845c2de115247052c90c07303500140da2f01c100b49740201c502a09840490bc8b9c4e62e81bb804895e0020388020148007159001855e00d1568030562011153802455200a155802c2e20a20ba828c2f62ce0378b34f762d015a8b507542d51df8b7c76e2db,
0x40001af18881b45f400309f880828206509e88188b827922801bc8c027c1ac095c69806b1ae0210b2828d2c40520b3008c1c00bd47182312620a5872008026402384f80190bc8b9c4e62e81bb804895e002038802035a016052001c564006157803455a00c153802455200a155802c5620110a28bb8f762d015a8b50ea62f6,
0x45f600f0ba81102e60260b880cc2ee0a10b780c891605124180f88fe04623e80f46f201d25880506f602725980786fe02525b807070e03a25f80fc2f22e71398ba06ee01225780080e2008052001c564006157803455a00c158804454e009154802855600b0bd8b38f762d015a8b507542d51dd0b747642d91d70b5c7582d6,
0x448619312088f0a9823d1c00bd472008026402384f80190bc8b9c4e62e81bb804895e002038802035a016052001c564006157803455a00c153802455200a155802c5620110a28bb80de2cd3dd8b4056a2d43a98bd87542d51e28b880001af1a2091c6222fc178050c0600360021d4c5ec03b176800035e24701c04e80d603c,
0x45fc00e00182d800a12f004816c83e06320a01dc826041000001862030e18d841c5fa1f90a1000c8901b50a0825c27e07609e81d428a2ee0000d10620240122090827403d17605d028400323083d028209709f81d827a07501e0bec65017f0bb0bd06b808424a072890802f2cc02300d40050368be82762ec01c86cc48a194,
0x4004316180805421a1f408587ac8340eb000043820c1081070c580122ff018883c2b020d0ab882c2ac10c00a842c5fe10f009884c03400038f0c3820c1081080c0055c20e01880240b620d0f1082c3c24130b0884c03400038f0c3842010b17f803800613500284c401205b20e81e082c09820984280000061870c64624109,
0x403827c00c85e45ce2731740ddc0244af00101c40101ad00b029000e2b20030abc01a2ad0060a9c0122a90050aac01617617a121005e38017a8ac40227bb1680ad45a875317b0ea85aa3b216c800035e24703580e462e2ff04c906c26610a00a801001c10d0f180245fe00700d843c02620f072947c32200038f0418210211,
0x400407100406b402c0a40038ac800c2af0068ab40182a70048aa40142ab005801c03671f0300c6008617617a121005e38017a8ac40227bb1680ad45a875317b0ea85aa3ae16b800035e24718701ac20c039180899c00430129086484203000001c7861c3190830c58210302041961c28c34a078920809655211f8dfc04a4b7,
0x46300431218398abc24319105ec2ec2f424200bc7002f5247052c7140a82610124148007159001855e00d1568030562011153802455200a155802c77e2df3dd8b4056a2d400006bc68824703580e0274303058960c28834607791f80ac54e11f0c485fc1081810c5c5fe37b01392cc03c27c00c85e45ce2731740ddc0244af,
0x490c07324200bc7002f51c100b497402013e00642f22e71398ba06ee01225780080e20080d68058148007159001855e00d156803054e009154802855600b158804400e01b38f81806222fc01d8bb447e2f93dd8b4056a2d43a98bd87542d51db8b6c0001af1a2091c61c06b17d8bec07a2ec1888bf048212412282b0aa819b,
0x46222fc0a28bb80762ed3a98bd875c2d73dd8b4056a2d40bd8b387542d51d60b587742dd1d90b640001af1a2091c0da3181760bb027603611f8be4000344188090048424401e8c1060410917f001c03600038f0c386243160830c6460600401b817407a036229810827430301c8c0420e2fd18d00e469c06c0bb0bd0b14149,
0x448a0ad2ad849463e11612181a8aa619a18b812c4820692a7865c6260560bb003c2e602624180f86fe02525b80702e20330ba81109160511c380e897e03f0b780c88fa03d1bc80749620140bc8b9c4e62e81bb804895e00203880208fe0461bd809c96601e052001c564006157803455a00c158804454e009154802855600b,
0x403671f0300c445f814517700ec5da75317b05ec59c06f1669eec5a02b516a0ea85aa3ba16e8edc5b63b216c8eb85ae3ac16b000035e3441238c3860a00309f827827607a0a0819427a05522783c08920ed22806e007000401b83c869806b2c403ec90a0432aa89007002f51a5820cb0e14713e006435a0160a180c007a304,
0x406616f0190d1c1623530938d2c10648b028920c07c47f02311f407a5830e1163c38c5870a381b000a06b17d8de403a4b100a0dec04e4b300f0dfc04a4b700e0e0805a4ba0100e1c0744bf01f89f003217917389cc5d037700912bc00407100406b402c0a40038ac800c2af0068ab40182a70048aa40142ab0058ac4022007,
0x401606f1668ea85aa7bb1680ad45a80000d78c3cafe2ec00184f41b414108804fc13c13b03d112c27a45713a913c1e044907680e00080370dc8d380d858a07e921c0725571208c6c5fa1061818c605d814301800f4608245056890c0d4241034956c24a5530cd153c32e31f08b0c5c09631302b05d801e17502205cc04c171,
0x42f22e71398ba06ee01225780080e20080d68058148007159001855e00d156803054e009154802855600b1588044f762d015a8b50ea62f61d50b5476e2db00006bc2840370358bec0cc17617a11ec4fe48401781a800a06d0a08e005ea0710040ddc0244af001029000e2b20030abc01a2ad0060ac40222a70048aa40142ab,
0x496e01c1c380e897e03f13e00642f22e71398ba06ee01225780080e20080d68058148007159001855e00d156803054e009154802855600b15880442f62ce0378b340762ed3a98bd8f762d015a8b507542d51dd0b747642d91d70b5c7582d600006bc68824717801748a60421a701b02742f02c5052470402d25d00804f8019,
0x428215b09f856827a1e42a8066028a2ee3a98bd800034801e00dc28424117e003c2ea0440b980982e20330b780c82ee066245814490603e23f81188fa03d23d82e00d80050358bec06c00401c84ec6860b02bf8bb028603001e8c1048a06812182044820aa2a5020861c3051888bf06f201d25880506f602725980786fe025,
0x407e16f01911f407a37900e92c402817917389cc5d007100411ec17037700912bc0040a40038ac800c2af0068ab40182b10088a9c0122a90050aac01610f0099c7c0300070430c445f43aa16a9eec5a02b516a05ec59c3ac16b0ee85ba3ae16b8ec85b275317b0edc5b60000d789180da0370a104ec60a10f09d000c89a270,
0x45a02b516a05ec59c3aa16a8eb05ac3ba16e8eb85ae3bf16f800035e06d01e00dc28413a1218c1807248607e8c6c5fa58b036041802a34f02e843421210b06b04241aa4530210e0805a4ba01009f00321ad00b0c3c0cc17600785cc04c48301f0dfc04a4b700e05c406647f0230dec04e4b300f05d408848b0288e1c0744bf,
0x410c31117d0c3c0cc47b05c0c4c0ac31702585d801e17301305c406647f0230dec04e4b300f05d408848b0288e1c0744bf01f85bc06447d01e8de403a4b100a05e45ce2731740ddc0244af00101c401048301f0dfc04a4b700e029000e2b20030abc01a2ad0060ac40222a70048aa40142ab00585145dc75317b0ec85b27bb,
0x4f762d015a8b502f62ce1d50b547582d61dd0b7475c2d73a98bd876e2db00006bc0da0371228c1c01c00309c001425e00902d909c2d241403b904c0821061818c6008648407d96240d634d03791440aa13c0018c882f648e145964c2503570dd850420213f080157c1cc38017a8e281504c202489f00321ad00b1c7c030007,
0x435a01638f806000e0861888be861e06623d82e062605618b812c2ec00f0b980982e203323f81186f602725980782ea044245814470e03a25f80fc2de03223e80f46f201d25880502f22e71398ba06ee01225780080e200824180f86fe02525b8070148007159001855e00d1568030562011153802455200a155802c7642d9,
0x401a2ad0060ac40222a70048aa40142ab005891460e23f17c89245e417b1671eec5a02b516a0ea85aa3ac16b0ee85ba3ae16b8ec85b275317b0ec05b03b716d800035e24603680f006e31a1840bf420c30318d00e463004324303f49080fb2c581b0b1206b1a786e469a0f22ab8670aaa0ac1c00bd470402d25d00804f8019,
0x460c14303d84ec08445202e8d380d858a07e921c07238201692e8040349093161450037d08e12d417827c00c86b402c17600785cc04c48301f0dfc04a4b700e05c406647f0230dec04e4b300f05d408848b0288e1c0744bf01f85bc06447d01e8de403a4b100a05e45ce2731740ddc0244af00101c40100a40038ac800c2af,
0x40744bf01f85bc06447d01e8de403a4b100a05e45ce2731740ddc0244af00101c401048301f0dfc04a4b700e029000e2b20030abc01a2ad0060ac40222a70048aa40142ab00588fc5f224917900ec5da3b216c9eec5a02b516a05ec59c3aa16a8eb05ac3ba16e8eb85ae75317b000035e24603680e007830901209045f8243,
0x436a13b01b05145dc23f17c800068824601e8be860c13b182890804814301c090424845003795501e434c03596201f64850218c6460610717e8c6861024518380d800838017a89f00321ad00b1c7c0300070430c445f430f03311ec17031302b0c5c09617600785cc04c17101991fc08c37b01392cc03c175022122c0a2387,
0x404e4b300f0dfc04a4b700e0e1c0744bf01f89f003217917389cc5d037700912bc00407100406b402c0a40038ac800c2af0068ab40182a70048aa40142ab0058ac402203d17d091c5e023f17c89245e47bb1680ad45a875317b0ea85aa3ba16e8ec85b23ae16b800035e3440368c140061410fc04fc2e013d086850c57e448,
0x400c31218a0c3c20e308007000c16c00509900240b641f0319060216413020841860600700d800063231b38f0c586243141870c1c00614308105042b613f0ad04f43c81451771d4c5ec00001e04e848230601209040d2245056890c0d454f077956c37455307880e06123470588d4c24e34b041960c38458f0e3161c28e37b,
0x400e01b087804ce3e0ff0bb0bd090802f03500140da3050388020148007159001855e00d156803054e009154802855600b1c00bd456201109d81e88920ed0a28bb8ea62f63dd8b4056a2d40378b3476e2db1d50b547642d91d80b6075c2d700006bc6880391218c2401c00509900244ca00305a10602164170f9104c082000,
0x462605624087108fe1442c20498b040b118b812c6901b61a304f49061460868b1c2162c622607e88940da2c3020c2780031a503c42860d20a0840427e1002a901a86f602725980786fa11c25a82f06fe02525b80704f80190bc8b9c4e62e81bb804895e0020d6805807a2fa1238bc063004318d00e490c0731c100b4974020,
0x435a423185001c03610f009884c03400038f043063c32018b0c3c20c30c00a842c2c2109085000021c10c083104c61601508587dc2121f600004382181062118c2802a10904c042c132417098906c266000087043062c106189001460e00e00483ac00a13100182d08361f320b026082610a084005420e3081870c1c62a177,
0x47742dd1d90b640001af1a200e461c00e00286bc0060b6004816c84816820f818c8260410000c6c00c320187041c61800e00286bc0120eb00182d084816820d858c8260410830c3000e01b0001c7821831e1900c5861e30d01888341c820b11a884424620f07294581d4529136149c26e51f09a001001c00305a104c616009,
0x44f80190bc8b9c4e62e81bb804895e0020d6805863004318d00e490c0731c100b4974020003806c21e0131098068e3e0ff0bb0bd090802f03500140da3050388020148007159001855e00d156803054e009154802855600b1c00bd45620110a28bb8ea62f611f8be44922f23dd8b4056a2d40378b3476e2db1d50b547782de,
0x420e30c1878c3462e04b2418518b0c0831a503c064221918f845821a2c8227027891a2892458a1c27c0032c80954b1c12709e81546a82761a906e88a01b80a1840c28215c2ae0908ab40ad2aa82b04880241218c2448230609d81e88920ed1bf809496e01c1c380e897e03f1c488b898229401e8be848e2f01a601acb10148,
0x41a424108105085f603600200e461c06a00281b460a03d17d091c5e0071004029000e2b20030abc01a2ad0060ac40222a70048aa40142ab00588fc5f22491791d4c5ec03b17681bc59a7bb1680ad45a80000d78d105bc031108848c41e0e529384dca3e134002003841a1e000184d40121ad105877c83a0782118c28210302,
0x40244af00106b402c37900e92c4028071004029000e2b20030abc01a2ad0060ac40222a70048aa40142ab00595380d25500cc00ec5da7bb1680ad45a806f1668eb05ac75317b0ea85aa3b716d8ec05b03ae16b800035e24612080f05f4024122840c4860d2120840847e2f91248bc8ea62f600009182862f00120914206243,
0x40ac30e17e920438847f0a2041802a584093160816210d084842c1ac10906a8d204e234607784e860c0380020dec04e4b300f0df42384b505e0c680724860398e0805a4ba010001c10c31105091f428610f0099c7c1fe17617a121005e38017a80dc5f614317801a800a06d028160009a34416f09f003217917389cc5d0377,
0x425659c0e601a800a06d028160009a34416f0de403a4b100a0e504664cc04809f003217917389cc5d037700912bc00407100406b402c0a40038ac800c2af0068ab40182a70048aa40142ab0058ac402214317805145dc23f17c9d4c5ec7bb1680ad45a83aa16a8f245c806f1668eb05ac0000d789184823021840c542ee313,
0x40100a40038ac800c2af0068ab40182b10088a9c0122a90050aac01624118105145dc75317b00ec5da7bb1680ad45a806f1668eb05ac3aa16a8efc5be3c5171000035e2461218c1400613f0b904f40ea46107a04ec06c14517708fc5f20001ae850848014001e8be81b613c00191944fc13b01b00f05f41410ad84fc2b4360,
0x459a3ac16b0ea85aa3b716d800035e24601e0c2000613b0ff84f421a45a13c112036813f08000e000803d17d050420255f073153432635c0421660118390040132011c356094164838e38a054130809203717d850c5e006a00281b40a05800268d105bc27c00c85e45ce2731740ddc0244af00106b402c37900e92c4028071,
0x40d858a0a48e0805a4ba01000dc5f614317801a800a06d028160009a34416f09f003217917389cc5d037700912bc0041ad00b0de403a4b100a01c40100a40038ac800c2af0068ab40182b10088a9c0122a90050aac01654d0ca155c338244012090c60a24118105145dc75317b00ec5da24917908fc5f27bb1680ad45a806f,
0x40da0502c001346882de1bc80749620141c8020099008e13e00642f22e71398ba06ee01225780080e20080d68058148007159001855e00d156803054e009154802855600b1588044f762d015a8b50ea62f61d50b5478a2e20378b347582d600006bc48c2fb00184ec08413f0b804f421a45213991203681410ae00e000834e,
0x40da0502c001346882de13e00642f22e71398ba06ee012257800835a0161bc80749620140388020148007159001855e00d156803054e009154802855600b1c00bd45620113dd8b4056a2d40378b347582d63a98bd87542d51e28b880001af0a100f46041730a00be88c20f401e0c204823020a18bc06b80842cc02300d4005,
0x44e62e81bb804895e0020d680586f201d25880500e2008052001c564006157803455a00c153802455200a155802c7002f51588044f762d015a8b500de2cd1d60b58ea62f61d50b5476e2db00006bc62c10717d0be82820971ae0210b3008c1c8020099008e120849048a0ac2aa066c48c2fb18c010c2ec2f424200bc0d4005,
0x400e2b20030abc01a2ad0060ac40222a70048aa40142ab00589185f67bb1680ad45a806f1668eb05ac75317b0ea85aa0000d780e460a00e00483ac00a12f00182d061c2fd20d858c828077209810463403924301cc70402d25d008000e08618882848fa1430bb0bd090802f03500140da0502c001346882de13e00642f22e7,
0x40040a40038ac800c38017a8ac40222af0068ab40182ab0058aa40142a700480ec5da06f1669d4c5ec3c51710eb05ac3aa16a9eec5a02b516a000035e2ec0580d0827657f176152810430e180841c5f431717f81a800a06d028160009a34416f09f003217917389cc5d037700912bc0041ad00b0de403a4b100a01c40100a4,
0x45aa0a3169000013c03d1a116c835a2de15f1e1c5981af17600005642d40ba050860446107a00f000803918280dc4dc54d0ca89185f63110508ca02fe17617a0d7010847d0a19250394484017966011806a00281b40a05800268d105bc27c00c85e45ce2731740e4010037900e8ddc0241ad00b01c40104c804712c40284af,
0x407a2e917482800021aa00002940041a300812b85e81ad16f06a45e20a316906bc5d81b1169869c5de1a517c0ea85aa00004f0c3c07a3422d90bd40284b001602900021a200002840a41ab11086a45e23ac16b028c5a41af17606c45a61a717786945f03aa16a800013c30f2d906b095c2f402902800024af01182940c43aa,
0x459c0000358d086ee2f516589e806e17600789f433e27905789dc1d027505709cc1ce17503f05cc0fa17105005bc0f857e07a91e80e037601416c85ea34309e11181b214200184f40ea13f03b050412e17917584ec06c241055090c102245034152810475317b09fc59e17b1670ac85a814517708fc5f200004f091c0d630f,
0x41462d21d50b5400009e187850806e5b22570bec11e5d017b82800021ad01182940041a91788f245c81a517c069c5de1af176028c5a43aa16a800013c3422d90a9895e2fa06989e806e17600789f433e27905789dc1d027505709cc1ce07107b05e440e17503f05cc0fa17105005bc0f857e07a91e80e078716609fc59e17b,
0x45781aa0000a985f41ad011868c0204ae17d96cc05037717a86a45e27bb16806bc5d81b1169869c5de1a517c0ac85a800004f01ac61e14201b8d085fe00309f827c2760420a0819427a05522d03cc8a405d22801bc6ac0a71a703846980a6261012497402025c011c1480010d60bd01420520a28bb877e2df1db8b6c76a2da,
0x496e01c25c011c76a2da1d90b6475c2d70001c7861c10605286ac5f40000d5838035a0230d1804035e2ec0d88b4c34e2ef0d28be00001a81870d0895e2e917d00d800814301800f45d203b1769d4c5ec00004f091c07006b1878bfc00614104e84fc13813d03c84ec1364460270d085fe14517700000d630f04f050806e2fa,
0x40de3560538d381c234c05306b00001ab17d068c0584c202492e80404b802392c40280a400082840a44af17496cc05037717a8d0c0521a917885145dc1af17606c45a61a717786945f03bf16f8edc5b63b516d0eb05ac0a31690ea85aa2b216a000013c71e0358c38a941060a100dc60230318c08a462e228189889896601e,
0x43501ac2d9028461000f0bb85d82ea07e0b981f42e20a00b781f02f62ce0000c382f047b182800c27e09f0a0819427a05522d04fc8a003c1ab838869a034261830897201f050000414a06209d80d828a2ee1df8b7c76a2da0518b4847e2f9000027828403d0d68c0800614103284ec08413f04f84f40aa45a07991480ba450,
0x413c71e1870418b641ac180800034602c0d58be896201405200041423082d980a06ee07023d8c1435a3020bc8bac07800401b8c043522f10d78bb03622d30d38bbc34a2f81d60b581462d21590b500762ed0000278e3c0380358c38a941060a10bdc5ee2a7130174411e5bd03a06945f01a717786bc5d83c91720ed45b4000,
0x48a003c1a680d097201f1d90b6475c2d71590b5076a2da0001c780d630e083050c07a1ad05085bc5e63041888bcc68a1821ca8214ba208f1590b507922e40000c3848024212200f46863760d6828463232d2580be80001a301606ac5f44b100a02900020a118406a45e21af17606c45a61a717786945f03ac16b028c5a4000,
0x497c29325902ecb8612e2db816470e1c51bd83dc91621723f883400e01b0048b0863003822800f069a03425c807c7742dd1d70b5c5642d41da8b6800071e0358c3820c14301e86b41421731820c0c62e064189815089e05c225813c6940571a3013096c0bf25902ecb760452db81646fe0f81bd83dc90621023f8830630038,
0x489e05c225813c6940571a3013096c0bf25902ecb760452db81646fe0f81bd83dc90621223f883863003822800f069a03425c807c7642d91d70b5c5642d41da8b6800071e0358c3820c14301e86b414217517f003800a1370018998a4c12328f864442030018b0c0c2122fe18f87f862605422b84f889604f1a9047868c04c,
0x45642d41d70b5c00006b0d682844fa34618481646f61c12db02ecb061a0259813068e04f225015062430318b819089e05c1a5015c96c0bf2dd81146fe0f813e0b289062110bc8bac63003822800f069a03425c807c5642d41d70b5c7642d93a98bd876a2da0001c780d630e083050c07a1ad05085c460030318b8190626054,
0x42ec00f0b88c002ea2fe0b98c102de2f318c00e08a003c1a680d097201f050000414a0620d60c04b660281398ba00e20711bb81c08f63050bc8bac0780300a10bdce3e0602a582ac61e2ff1590b507642d913f8b3cf0e2cc0bd8b3876a2da0518b48ea62f6000027848e03803584186180591bd8704b6c0bb2c1868096604c,
0x407800401b80a468402325701486ee1a81a680d097201f1a7819c9760481b0816099a0533a98bd80762ed1d50b545642d41e48b9076e2db1da8b6800009e00300e061c54a08386b41425b217981146fe2812dd02fcb0e24f25b815c69605c227019062c303189815089604f1a30c244f803713d834c4f22b313b8ac84ea1e7,
0x4a960ab0830c30b660281bb8bdc61e2ff0a28bb80762ed3a98bd877e2df1db8b6c76a2da0518b485642d4000027848e03803586b45f42e7139839c2f030503883d8afc0f523d01c000006b1870ddc5ee0ee1a2046889010e2580be86202fd19605d463407b18c00e048a103121834848210223206f88a408a22800f0284302,
0x45f45b30140ddc5ee1061860c3c5fe1a9178801c03671f03006bc5d81b1169869c5de1a517c0edc5b63ac16b028c5a42b216a000013c24701c01ac5e600309f827c2760420a0819427a05522d03cc8a405d22801bc06c0040a180c06ac0a71a703846980a601e818898404925d008097004705200041422f3003806ce3e060,
0x40762ed3a98bd877e2df1db8b6c76a2da000091c0701ad0528bf85fa31108c8c683181aa000068c0584ba01012c40280a400084186020a118406a45e200700d86bc5d81b1169869c5de1a517c0edc5b63ac16b028c5a400004f1c78b6430e0d60be85fa31108c8c683181aa000068c0584ba01012c40280a400082846101ad,
0x4b7a07425c807c1400010528bf83582fa2a582ace3e0600358bcc4e62e81bb86a00de2cd01d8bb45642d41d50b547922e41db8b6c76a2da0518b4800009e12380e0b6430e17f800c27e09f09d810828206509e81548b40f322901748a006f01b00102860301ab029c69c0e11a6029807a062261012497402025c011c28a2ee,
0x41400010528bf861c2ff0a28bb80762ed3a98bd87542d50518b4800009e12380e0b641ad180036488e13c0a10c0800009e18786b468603d174037c2e02d10bb85e090e08b24283e80d800503881c463003823d8c148a003c0a10c082f22eb01e001006e0291a1008c72a0851c1816870206e1a680d095c0522e8823cb7e0c1,
0x411e06f1668ac85a83c91720edc5b63b516d00000d40a113905d80e0300000828403e0a506a12e00fe0a31690ed45b400004f0a983462ff00082940040a118412b85e81ad1800c385fe1a9178828c5a43aa16a800013c24701c16c85d00030a0827427e09c09e81e427609b223013806c0040a180c007a2e81a1008c95c052,
0x40e82b216a0ed45b400003502846981761390c0401e17308b85d41461710bf123851848407e125039616f03081c060038103716f40e838b074971c3a239105997343a617b1670ac85a83c51710efc5be3b516d00000d40a113905e02ec2d106f85c05a248704592141f406c0028e040dc5bd03a0e0c0b45bf0608e5410a5d1,
0x43622d30d38bbc34a2f81d60b5800030e04f029435830418584342c4412075041c60810f009945c61021300d0000e3c0080028c3c612031108848841e12110683904161900000848a2e308018884424420f09088341c8516075082c2aa413020884c03400038f002000a30f0838c1042848407e05e05a20701800e040dc5bd,
0x46180030a0881027e09e09d843c27a0da22f89e889e0f022686d889613d0a180c06b611f1a584746921851a3846c07a0620d60c1098e15325b807096a0bc259807828a2ee3a98bd87842e11d90b647602d81d70b5c00030e12382780720a517d058055e25e0d50000b642fa38f806000e03b0d48bc434602c258805035e2ec,
0x428a2ee11f8be400030e1a1090807a30d001850c2ea14104b84fc0ec13d03a919037c13b01b05145dc23f17c800065824212009106c003d17d000035a0580d5838c34607f266814c97201f050000414a2fa1b006f4ad02ea0d48bc435e2ec0d88b4c34e2ef0d28be07922e41da8b681462d21248bc800030e196891c13c039,
0x4e3e0210518b4877e2df1d90b647922e400006ac65810b188005421a16e08585b421216c0838c388621b118780b821e01329a0b94a2e308109806800071e196000c61e00e00186c401205b21805ac82604100280d4a682e51098068e3e01800380ec00030e196041c61c0030a185bc28209d09e81e488c1b209f81d8276036,
0x413e0ba25c062496622518c04d86261aa20e81e082c098052824099a0a9004003800630f00280d4a682e5109806800e01b38f80841462d21da8b6875c2d71e48b900001ab1960424622001050830813e0bd26108bc96e22719104e462e1ab213835c834099052824099a0a9004003800630f00280d4a682e5109806800e01b,
0x412000501a933415200700d843c026534172884c03471f010828c5a43b716d8eb05ac3c9172000035632c189800413e152050807c97e22d25c062463e1ae18c04d884416720e87d414a09026682a401000e0018c3c00a03529a0b9442601a003806ce3e0210518b487742dd1da8b687922e400006ac65810d189000414201f,
0x47542d50518b48f762d000006ac65a312007000c05c005184801c036517184084c03400904490c062010f0099c7c04232c189800035630f188805421a16e08585b421216c08385ac00010e2180c400020a1024027c0be4ba11512c430231a0440c4426041f03190500ee10600a8434624109188842c620008007000c61e0a5,
0x448a0ac1208bf0abc1bb2aa03c806c00401c8c4447e2f91248bc80762ed00000f068c3481a50d6869a3570a10918624024122891048606a12081a4ac627b2a983c4a9e0ef11f8be44922f20000d1869435a12300e46223121960c4c0001ab1680af455c1600d60c1014800104f808895e0e01878c44142053266038c7922e4,
0x437a14517700ec5da00004f15a435a3600a10bf0624143178091c5f83560538d3014c35b08f8d2c23a3490c28d1c23603d03106b06084c70a993080924b802392dc0384b505e12cc03c3c21708efc5be3b516d0ec85b23b016c0eb85ae000187027865a0a517f0bf807230c0d60c1000030e04f0cb414a24717e00904860e6,
0x400030e1960ba806003d18689185e024306905085f83430528d840b01ac000068c0fe4cd02992e403e0a000082945fc56817506a45e209f0111d4c5ec1af17606ac5a01b1169869c5de1a517c0f245c83b516d028c5a42491790ea85aa00018712b865a304001850422613f08904f41b613b08891944fa03600200f4604039,
0x464417118c00e08b413f22800f06ae0e21a680d09860c225c807c21e01338f806000e03b0d600003460100d4805c95c3041960ba877e2df1da8b6834a2f80d38bbc3622d30d58b4035e2ec0000c38006106086050c07a0a117e0c2c21a162209016c01000e0838c3800630f00280d421e01329a0b9442601a38f806000e03b,
0x45f01a717786c45a61ab16806bc5d8000187000c20c10c123850c61800f0b980982ee0430ba828c2e20a224183e42de06124203f02f62ce00005e06fe3181c009c80e230b16485b801e27d05805dc2ba17508305cc20a17108215fc1ce75317b05ec59c78716600006861430bc09cc5fc015085835c21207821304e0838135,
0x407845101c0c646063170320c4c0a844f02e112c09e06b17b8df808a34a02b8d1809837601416e817c4b605e92c81745b201582780020a117e11ec60a17917580f006071f00c001c0760a50010d085d21ac000068c0201a900b92b860832c17509fc59e06f1668ac85a83b516d0ec85b23ae16b8ea85aa0a31691d4c5ec1a5,
0x43622d30d58b4035e2ec0000c38006106086091c60600309f827827a0da227817089604f1a5015c68c04c25b02f49640ba0a0825c13c30209d80d828a2ee1d90b6475c2d711f8be40001ad122050807a2fc01b89ec33c27905789d415c27d12909dc4a057e0df962450606c00281c461627317f0e040dc5bd14812e006834c,
0x40f213c001890460c14317808fc5f224917900ec5da145177000068624601e04f828013a185000c28209d09f827027a07909d826c88c02a01c001007a2fc0a18c3048a0ad01b80a4ab61252a582ac6842e90d600003460100d4805c95c3041960ba863e26b2118c2821e01338f806000e03b0a28bb80762ed0d28be034e2ef,
0x405454b03400e000824401200dc09c243080111c13813e185050461a24118300ec5da23f17c89245e475317b000068624609d00f061c024122857048610111f8be44922f23a98bd800024601e090028230d00a84241aa10b06b043c0261431780000e3c106086091827630c01209140d0243040952805403800200dc09c447,
0x402671f00c001c07600018704346060030a0844027e07609e81d48ae13e12181a84820691a90478aa61992a7865897c1521220bf013c30201e0c3827630c0a18bc048e30338f806000e03b1a10ba43580000d180403520172570c106582ea0a28bb87742dd0d28be034e2ef0d88b4c3562d00d78bb000030e0018418218306,
0x47602d81db8b6c34a2f80d38bbc3622d30d58b4035e2ec1d50b540004af18d0c5407a2fc001850422013f03b04f40ea45709f090c0d42410348d4823c5530cc953c32c4be0a909105f809e18104ec06c1451770ee85ba23f17c800035a03d0a10c280622110f1883c2b020d0ab882c2ac21300d002411232c17510c062010f,
0x46242f60a185bc00030e2238c3c04824705589140d0243040890415423f17c89245e4000187152c61a0030a0827427e09c09e81e427609b0a28bb80001422238bd80602461781d4c5ec00001e050c60400104f873814204825a86109740671a486dc69c08a22607ec8a607b0a10c2814a0020d600003460100d4805c1462d2,
0x406e0292a58c346842e90d600003460100d4805c14a0022570c106582ea0bd8b380de2cd1590b507542d50518b4876e2db0d28be034e2ef0d88b4c3562d00d78bb00762ed1df8b7c7642d90000c380063191c00c4c01e1750bd05c41be1770bc05cc1bc16f06e923c39048704592141f417b16700002f03821c50c6470006d,
0x42e60260bb80e42ea0a30b882889060f90b7818490c14a24203f00e00050368c484e62fe0bc8bac6fc0452dd02f870605a2df85447160e92e387409840e21ab04fc8b617119184e084e1690358bdc6ec0282d900ac13c00105081209740671a702288a607b0a10c286360b620f818c20c3060868c0c07800401c80a888e30f,
0x45fc1791758de80b25b60a78e0c0b45bf0a882780020a102402940044ba0338d3811445303d850861403c00200e405444718780dc05254b1868d085d21ac000068c0201a900b92b860832c17505ec59c2b216a06945f01a717786c45a61ab16806bc5d803b1768edc5b63aa16a828c5a43ae16b800061c31a1c081c462800f,
0x461e037014952c61a3421748dd80505b20158e0c0b45bf0a882780020a102402940044ba03386b00001a300806a402e4ae1820cb05d427f1678ac85a81a517c069c5de1b116986ac5a01af1760edc5b63aa16a828c5a403b176800061c34f0368c5401e17101985cc1bc17701c85d442a47f0e185bc0c24851421218294273,
0x43460100bc8bac07800401c80a888e30f01b80a4a9630d1a10ba43520172570c106582ea0378b345642d41d90b647542d50518b4876e2db01d8bb434a2f80d38bbc3622d30d58b4035e2ec0000c3800631601b89f44a627b0cf09e415e27707409d415c58b14295f837e47b18289cc5fc14218505e45d603c00200e4054447,
0x461e037014952c61a34217486a402e4ae182001001c00318b002411232c17510c062010f0099c7c03000701d80ec5da0001870c6860c31318c0c2c70231403800140da3150358bdc6fc0451bb00a0b740be2d900ac13c00105081209740671a702288a607b18d82d883e0630830c1814a0020868c0c4e62fe0a10c28358000,
0x45fc14218506b00001a300801ac5ee37603891ec60a17917580f0008039015111c61e037014952c61a34217486a402e4ae1820cb05d42b216a0eb05ac0a316900ec5da1a517c069c5de1b116986ac5a01af1760ea85aa00018701c462230b085841802a419099042c2ca1090b20c545f841f134843460603c00200e4054447,
0x46141ac000068c02006b17b8dd80e247b18285e45d603c00200e405444718780dc05254b1868d085d21a900b92b860832c1750ac85a83b216c828c5a403b17686945f01a717786c45a61ab16806bc5d83aa16a800061c07118b8c4c38037803691f01425b40e685d85a20a0000827c0be4b108d0d141dc4480870294004273,
0x4a9630d1a10ba43580000d180403520172570c1000800e0018c580120891960ba8860310087804ce3e01800380ec6343061da8b681462d21d70b5c34a2f80d38bbc3622d30d58b4035e2ec01d8bb47542d50000c380e22f707c8df808a48202596e817e176168828000209f05e92dc0ae34b02e11380c80a500109cc5fc142,
0x45de1b116986ac5a01af1760ea85aa000187027860a03c22880e069a03418c89a097201f290864814000110800c413e0ba106878083a07825981302100151a3813c41e0e5085826489405428f84d08361331890c1c62e31310588d0a322640838bf462230b109806814a0020868c0c28430a01e001007202a2238c3c06e029,
0x45da1af17606ac5a01b1169869c5de1a517c000061c2d104592182f238302d01b000a17616896fc18206b17982800020a500109185e027317f05086141ac000068c02017917580f0008039015111c61e037014952c61a34217486a402e4ae1820cb05d431a18301c45ee2b216a01bc59a3b716d828c5a403b17686945f01a7,
0x45fa1061838c5c0c831302a0c4421c44f02e112c09e4490770d280ae3460260d102344b605e92c81744b002f827860a31a183001001c00318b050861403c00200e405444718780dc05254b18684346061ac0000d085d21a900b868c0204ae182002411232c17510c062010f0099c7c03000701d8ec85b23ae16b8eb05ac03b,
0x40300070438c385a217b16700007003821c50e4872817818d01b45e6015086859c21616508485908461ae20f89a800031b18f843820c009175803801213000283a8828077209810400602e1870b44000311003145820e2ea0bc921c11617618001b000a38302d16fc18206f1668ac85a83b716d80000e00a118d89c80d42e9,
0x4e3e018003821c61c2d10000c680d617718989f420c0391c50e5027a2e600a842c1ae10903c0434134107084109827241c09b107811020b173002001c00501a8cb414832b10d0c8c2f817600785d42f417106f85cc1bc16f06e926429a497147123c39048704592141f4319189043c026534172800c05c517184084c03471f,
0x47822e01d50b547602d801d8bb434a2f80d38bbc3622d30d58b4035e2ec1d60b5861c2d1000027c63406b0bb89f472813b17b8054212098085835c21a09a20b86a884c13920f022001000e00280d465a0a419185f09320fe2478a28b380b22c909586c005e1ab09dc8c80db22d080021e01329a0b9400602e28b8c2042601a,
0x4b380b22cc04a49901202ca068498818e1b001786b81401ac06f08c811123008148b8201087804ca682e500180b820e2ea18803708f80721bc01b4b6808d28b8c2042601a38f806000e08701c001006e04e2238bd82863021a1008c3580000d1804035201701e8bf062811424005146f812d2dc054095c0221590b5078a2e2,
0x46f812d2dc054095c0221590b5078a2e21e08b807542d51d80b600762ed0d28be034e2ef0d88b4c3562d00d78bb07582d61870b4400009f18d01ac2ee27d1ca05045fa015085843021a09a084836085013a20f02208580ec004003865211819285f400a03524a85309221c919682907220b31c686a49320fe2e68550b921d2,
0x47220b31c686a49320fe2e68550b921d22ce02c8b301292640480b281a126206386c005e1ae05006b01bc232044c8c017322e080c21e01329a0b9400602e0838ba86200dc23e01c86f006d2da0234a2e3081098068e3e018003821c07000401b813888e2f60a18c086840230d600003460100d4805c07a2fc18a0450900145,
0x462811424005146f812d2dc054095c0221590b5078a2e21dc8b7028a2ee1d50b547602d801d8bb434a2f80d38bbc3622d30d58b4035e2ec1d60b587642d91d70b5c61c2d1000027c63406b0bb89f4714394170005421610c08682682120d821404e883c08821603b001000e194846064a17d00280d492a14c248872465a0a4,
0x46c005e1ae05006a027423204488c017222a07f427c0030a08bf42762f709e8b9821e01329a0b9400602e189083c8fc0f71bd0164b6c14f18b084c9040f81bf0114b740be0838ba86200dc23e01c86f006d2da0234a2e3081098068e3e018003821c07000401b813888e2f60a18c086840230d600003460100d4805c07a2fc,
0x410a1ac000068c0201a900b92b80443c91720ac85a83aa16a86945f01a717786c45a61ab16806bc5d800004f81ac4fa39516c0054216099084836021a16620d86ac8580ec21006b001000e194846063a21600280d492a14c2448a1865a0a41c882cc70a26124c83f8b9a1542e08a44b380b22cc04a49901202c6095097822c,
0x45c039516c09f006e27b06985d801e27905789dc1d027505705d40fc17303e85c414016f03e15f81ea47a0380dd80505b201586b00001a300806a402e4ae01105e45ce3bf16f8ac85a827f1679e1c59817b1670ea85aa1a517c069c5de1b116986ac5a01af17600000e009f18d09c80d62dc02c0d802564cd0ea96703985d0,
0x45ca0030a0844c27e11209e836c2761110a28bb80001422320b8801c005184800c05c517184084c03471f00c0c385a200000300205c030e01e8c2827630c0a18bc06840230d600003460100d4805c20e063086826834a2f80d38bbc3622d30d58b4035e2ec00012bce3c41f1230b601c4356094130c3a05920e397181d238a,
0x45da0001a18cb04802421220d8059e0d313d00dc2ec00f13e82c84f21a313b86884ea12a0ba86002e621d0b888702de21b2ce853893214d1ca8214ba21d526601603580000d1804035201725700882f22e73c38b304fe2cf0bd8b385642d41e48b907542d50d28be034e2ef0d88b4c3562d00d78bb000007004f89c80da361,
0x459e0050368b940d62dc1b00b3c48a06812182044820aa2a5020848c2d820f022065a0890040b80860310087804ce3e018003821c6840230d600003460100d4805c95c0220378b347542d50d28be034e2ef0d88b4c3562d00d78bb061c2d100001c013e31a1390b9800803902f00dc09c464171111c5ec14318100f45f403b,
0x45de1a517c0ac85a83ba16e8eb05ac3aa16a80000e009f177036428430a22384f06840230d600003460100d4805c61c2d10d28be034e2ef0d88b4c3562d00d78bb00004af01e8b7009c44717b00d800814318100ec5da0001a180e00782d800785bc3ca17908385dc2ba17508305cc20a17108205ec59c78716600000e0273,
0x403648a0e291f00e447a0381c7c0c006a002891804806d17289140d0243040890415436002f1528054464171111c5ec03816c050c60403d16e0c685cc34201186b00003860970de00da37601406a402e1a3008170839e5b404696c80564ae01105e45ce27316785ec59c06f16688fc5f224917906bc5d81ab16806c45a61a7,
0x488e26d2a584ec6860a52578b8061c2d11e48b901462d21d70b5c7642d91e10b8400009e01c86b45ca05e1b081608c82e2266814c286302050000407a2dc05280087922e40518b487542d500002780721ad2578b805d61071750c7843031006e05d801e17105005d40fc51718400205c017303e85bc0f821300d043c026007,
0x40020a3169000013c0a40500b3400a06f16680000e006a0360b8800803b176800007003c01b0b842585b217a0a985fe4af00806880001a91788c385a21af17606ac5a01b1169869c5de1a517c000013c1ac1700c446b611f1a5847468e11b263854c96e01c2598078148001050814c9980581b001788c82e20a1836448e082,
0x470c2ef02d0ac85a80001c196f85da06e1590b500005bc1c08bb008a2b216a0000b7637e17581645642d400016dc6f42ea0368ac85a80002da8de05cc0281590b500005b31bb0b4c0cc30e16880002ee47a168000034a2f80d38bbc3622d30d58b4035e2ec00006a03441ac167003c2f62ce00005e02dc1740b905c02ec2d2,
0x4b7e0a116d01d076a2da00016f41422f700f8ed45b400025c82845b20be1d90b640005ba04f8b5c29e3ae16b8000b6c09f16b02347582d600016d013e2d50158ea85aa0002d9027c5ec0221d50b540004ae04f8b5010a2b216a0000ba039517a09885642d40000e4cb9c2f20748ac85a80001c597185e212e1590b500005c3,
0x45c009f17700000e03422d98b445f630e168800013c14225716c806e2cc0839e1c59800013985e45f41063c38b300002730ba8be420a78716600004e617317c0410f0e2cc00009cc2e22e40478f245c80002e882845c62981e38b8c0005cf0508b7c3a23bf16f8000b8e0a116e873c7742dd000170813e2db0608edc5b6000,
0x468402301e8b7095c2cf01c8b943582e004f8bb80000701688b3006c2e10a18bc007a2de1238ba0b662d11a182940722e50d60b8013e2ee00001c095c2cf1798e545e83931790e2c5e23831768e045d831b17497445c65cf16f971c5ba5bf16d16f45ee0a016681b05c40a500b01ac5ea2b10d38dd85a617917389cc59e1ac,
0x48f60f60358bd45621a71bb0b4c13e2d41a1829495e2cf0380b440001ad2d98b545a417502205cc04c17101985bc06417910405dc5a048b144120c1f247f0e191f438047b07b0e185de37e1758de85d43781730dd85a65c216d96e85ae5b616b16d05aa5b217b02785ca03816c0d0804603d16e01c05a20000d692bc59e2d8,
0x4598000167805c95c2cf00006a45a00102570b3c0001a31660b5013c2cc00012b859e2e00d68b3400009e1660b3006c2e10a18bc007a2de1238ba0b662d501c8b946860a504f8b5095e2cf00006b459a2d20b784542f22fa0ba8be42e62f80b88b9090c14a1390c047062ed1a680d0b7e2da25c8b641402cd0bb8b4014a016,
0x459c1ad16686a45a01a3]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 5 ≤ t :=
  size_of_unsat2 4 4 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 6 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 1) (rowVec 5 9) (by decide) (by decide)
    (rowVec 4 5) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 9) (rowVec 6 13) (by decide) (by decide)
    (rowVec 5 5) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 17) (rowVec 7 21) (by decide) (by decide)
    (rowVec 6 13) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [4, 6], Gate.mk GateOp.or [4, 5], Gate.mk GateOp.and [0, 8], Gate.mk GateOp.and [1, 7], Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [9, 10], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96282__k8

theorem PEqualNP.Outside.V_meta_96282__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758184393293413387881059272171192319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22758184393293413387881059272171192319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96282__k8.upper, PEqualNP.Outside.V_meta_96282__k8.lower_0⟩
