import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_97363__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (22685497307859241782356010876467617631 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1970354902217527 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (117901111 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (1847 : ℕ).testBit (tableIndex x)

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
0x400000000000001521ec00000002f812806c80003d629205407a800000014885ec14e29006c000000028f00005e851c00000000002f228d0f4835c00000000000002f00000000298000000000035814a000093800051828b02d8a280002890f40a2009c0000bb84981481250bb00e407a02e00a000c0160040030004014008,
0x41c0000000000025c29c14d80000000000000a685320000c100000000ae0fa037c25a0ad00000000000000f980003e4000000000053006714b80000001f106f04b01580ab0c080003e02960c003740b80dc00005fc52a1ef0bf07b8154000095800010e12a043036c00017d0948a501b4000000000000029300000000001ed,
0x40442010c400000000000708800000000153000000000015284cc3fe1fe15207f4264000000061c160186023814009e046000000000018509887f03f600000000000001fa151800000000015100003f20000fc00000001f70fb07d40ee2a100000005400af0c20224110000098000025e29f0c18a780000000000a74000000,
0x400000015d064c3241910c8000000000015c8ae00f000002b0adc0ba20300000000000e3000000056c00007100000000000c78ad456818e0c686300000001598ac800000000000000000001588ac055e0690c58ab855a068000000000018a000000000000000000000000001560aac55408a1548aa0000189153880805e03e,
0x4024028046065c166043021065832a00003d80001160411640650000000020000000003b0000b1c0742c6059000000000001f80000f4000000007c1c806a09b84d826a13400000000002040000b145882c3161000000000016080005800000000afc00000000000000002be15e8af000000000000005760b10000000060079,
0x403a000105017859a2cc0000000000000000008c00013b165882400000000000000000000ce000041019b0cd0664000000000000000000000004e80000b500000000000000000000000032024066027220700004e000000000002d00002060000b280000000000000000000018800040a07c0000b240000000000000000000,
0x400000000002dc34000000000002822d20cf8b44000140000000033c00009f8848422210000000000006016802d859e0000000000000000000000041e00009f0000000000000000000000000004f400013c0000000000000000000000003302f867441c0000000000000000000000011a049000039841a0e51670830416000,
0x45ba0e80d3051411c000000000034a21b10d000034800010c839c28821810b88580002dc16d8b685b200000000000000000000000000000000000000000000000000001a316c0b5c0000000d1000042a000000050c5ac0000d080002840000000000000000000000000000016a80000002d400000005a60000000000428213,
0x40002260000ba4000000000000044a0000a38ba04482e7000088c00009011100000000000000b9828c00000000000000000000884000000000005800022000c0b94000000000087c0002e417180000000001710b8435021e00000000002e000000001d200000000000001a710e887000000000001f45be06b0478b78000000,
0x40000000d681b045a00017e06b000000000003a8000000000000000000000000002942fb0000be80002f9000000000022c01b0be045600017b88a835600004988a40002f60000bd44502f400005245e60000000bc85e22f000000002900920d5089c10007f03f02440002ef00006a45dc2ed17600005d60001750000000000,
0x400000000006dc36c1b50da000060a000000000000000011a8000000304000000000000000000004680000d9853060623311906c800000000003b00c230211886c46023000a580001021b017f80000002fe00006bc0000eb0000000000000000000000000011808bc35c2fd000000000000000008b80000000000000000000,
0x40c40000000000000000000000000000000000000000000000000000000000000000000000002e0000000000000000000000000000000290000c2c614309000000000000000000000000940000000000000000000000000000000000ae0000000000000000000000000000018400900003070000c1847223811b88d800014d,
0x40000630000000000000000000000000000000001720000000000000000000000000000000001b46263121888c4000000000000000000000000160000000000000000000000000000000001878000000000000000000000000000000000ed1870c3400030c0000000000000000053800000000000000000000000000000000,
0x447a23c000000000000018e06ec00000000003c00000000000000636000000000029e0980778c6800000000001b837409700000000000000dc800063231807706e00003170000258000316000000005602a04a800047600002882ec00002511d0c540003140000000000000000000017400000000000000000000000000000,
0x465400000000000000000000000000329000000000000000000006500000e080000000000000000000154120070000000019386fc37c3260000c9447e000000054c17a32400000000001bd11f0c8c1780f119100000001521908000000151000000000000000006f00000000000c800000000000c7c2a031e000000063a000,
0x40003310e30cc000032f038000065c0000e289382b615a00000000000000ac893465a00000003d8000000126000038832c125800049406f07a870c4920c0124014c48e0bf0ac00001e824604d000048a1c204c8910000157000090c00000012105581e60001208cac0000000aa83c800000000000000a400005f0000000000,
0x408804a00000000000001a0057c13a0000000000000000000000067e255000000000033e000000000033d0e5800000033c06080006761ca19d07240002540af0ce400000004e05741362530e403e400000000005701f033819b894866c000000000066a0f719a000000025100000004a01c712780006660000000cc8000000,
0x40000000ea00006982600e98d2c00034a00000004be0001a480000000000b200003a41d112f00002c604c00000000000000e80d204ba0000000970000000000073c1fe3471a305880000fe07e87381f80c2000012c04c25b000000068a0fb1a207344b43430b0800000000000007304b234207d02784b000012b89582c0341,
0x4000000000040408a0540000000140000000000009a0131348d5c000000061859c2cc00000000006ac000000076c4d0000000000000035500000003b4267000000000000013300006a81d91a980004ca03700009900001d800005946a426313104000000001a8875c1041d61a80d3c00000000000004c209f0ea800069c34d,
0x41940c900d8000000358000000000000000002840000000000000000000064031c00000000000000000c60b4800000000001000000000c501c05a00000000388000000000000000000000000000d00000001360000000000135841400000c08200000b202c0620000000015000000020600000000004d405500c8000000102,
0x4000271000000000000000000000002700000000000000000000021e10e000000000010d086042c21410900009bc0000000420190198000000000000000000005b02d626e000000000000000000002d41080ee000000000001680000000cb0390000000000000020c00000013680d420e00000000700000000830000000000,
0x40000001b00000000000000000000035f000000000000000009cc00000000000000000000000d7800000000000000000001ae8000000000000000000035c000000000000000000006b6000000000000000000009c800000000000000000001ad000000000000000000003590000000000000000000019a1120888440000000,
0x423616d0f10dcc4f41e11b907806e2370000000000000000004684f227813b89d83be1de08c84604ea36f08b8db80ca36d013828800036c0ee8dac6d436908b00144e80ce1b400000001151b38d986ca0000000450042009003805c000113008000801c0001b200786c6362000000000000000000000003610000000000000,
0x4034385068000000000000000000000000000a080220661c20e0c7043810000e00000000000000000000000000000000001bf8df86fa0001be0dec00037a00000000000000000000000000007879050228013f878c0e827e0b709f419e37913e0de04f60000000ddc0003761ba8000000000000000000011d01e01cc238374,
0x40000000000a1824400000000000000000000e38000000000000000000000000000000000000000000121000000000000000000000000000000e340000000000e3000038b1c50000000000006848050a0d31c483480000001c4079c00038714207980001720b885c023e11e042800050607603a83442de0001c3079414605a,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a05cc24600000000000000000000a1c00000000000000000000000000000000,
0x400000000000000003911c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e3c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x4724000000000000000000000000000000000000000000000000000000000000001aa1750ba049000000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x45061a30f292d00160a4002827c0985b311c0ab02ea1af08b0acc6dc1ad0320ac46da1ab0130abc6d83aa08686c419a2b51399eec2280a30818ec4198628084188c21e314077001803a71e002189422034807a00e822475208a989c22237c07e01b822662b087187421461b084988421861f0858000f0e0a01530aa0554392,
0x434a2830d1879496800b052001413e04c0d48df8b662371550e4835e1160d681903560261d504343620cd3dd84501461031d88330c50108311843c6280ee0030074e3c00431284406900f401d0448ea411531384446f80fc037044cc5610e30e8428c361093108430c3e10b0001e1c1402a61540e4c0261a9021069c70c1a5,
0x434a03f0d18794966014052001413e04c0d48df434e37b2d988d85503930d7845835a0640d5809875410d1d709c03620cd3dd84501461031d88330c50108311843c6280ee0030074e3c00431284406900f401d0448ea411531384446f80fc037044cc5610e30e8428c361093108430c3e10b0001e1c1402a61c9004c34e041,
0x4f0e39200c12c007c0a4002868802609f02606a46f81a71bd06946f25b311a8a987241af08b06b40c81ab0130ea821a3ac13786c419a7bb08a028c2063b106618a02106230878c501dc00600e9c780086250880d201e803a0891d4822a6270888df01f806e08998ac21c61d085186c212621086187c2160003c38280726013,
0x42f63941b21e1c7240000378e4c0261a9072069c26e1a50ca868c3284c501a12ec06e4b501582807261b10669eec2280a30818f044e43b71388ec4198628084188c21e31407718942201ab013001803a34807a189c2221ad0321c7800803a0890df01f81af08b1d4822a06e089987c216621086186c21261d08518ac21c000,
0x476e3a11ac98a072e0001da0e806b06281cb800076439f06618a072e0001d88e784e06281cb800075c39d13798a072e0001d60e7021a6281cb800075439b1399eec72c00015a8e6819a7bb1cb00003623991b39eec72c0000518e606c47bb1cb0000c503971b41e1c7240003dd8e586cc7871c900004fe3951b29e1c724000,
0x400071e1950c3c00820b1d580b44222db1078b6841a2d91058b6000021229a0e5c6c26281cb80007923aa1b018a072e0001e38ea46be6281cb800078a3a81af18a072e0001e18e9c4e46281cb80007823a61ae98a072e0001df0e946b86281cb80007783a41ad98a072e0001dd0e8c6b46281cb80007723a213898a072e000,
0x42f610702c84241444280df802000e00302804344f0517108801c01a10f0008000e3c324187801041420c1078eb40061090f6041c0b242c194002000e00302804344ee10b0ef145c420007006843c00200038f0ca061e00410508347583292178a48010007083000c00605008689d82161dd084845ca2e20f003803421e001,
0x42f210702c842c3c81090511080376008003800c0a051709f084005a20f1d6883475820b1d580140a230e0348cb416a32b09e8ca42763250728c741684ae04f93340c64cb0b5132420e4c501a12f418a007006843c0025341cb884c01e71f0130ea87363c91d50f1c7523c51d40f0474c3b91d10000b641ab0508eb800610b,
0x44f827f1ca9e1c72400013e09e84ec2720bb8ec800006b0b281c410849816081b418406f1c9800072859d13905bc76235524b8af80e00000b700080d62590bc87882ee0ce0ba89e82e63760b88dd4b062f30378e4c2f63943c38e480003921bd81b04e63b018a0d8059e2b01c393304dc3c91d50000ba01ad0528ebc00610d,
0x47240001bb0e50b3a16f1db00082ea0460b88aec8f425724a0d502e611e03800000d616524c0ecc0da0c20bd8e500de3930000dd87283902ce85d82f02760b70ed40041750b785c423a27917889d45de17b1ca00002ec1780b701c42e45811da00082ea2c40b98b0c2e22c20bd8e500001760bc05b89303b301c09e44fa275,
0x477003c1238bb848a1a81218bb44822ec11f8bac00024819695a076c0fd03800389022a63c38e480003481be09f42f23b500105cc31e17108e92404c627511381c000017513d960c5e806b0b289d876a4981d981b418416f1db05ec72806f1c99e1c7240001bb0e507183902ce85d82f03b71ba01c44ae2721d891ec08a787,
0x4ab4017000091428013a2248ee801413f03a04f41a013b0b708fc34654d10d090411a54f0d2890c43655310e051401014301d9d4c02c24900a956802e000122850007a3b9002828405609f06312d004e4bf0cd0d200dc35312800f0234456096913425675300b092402a55a00b828c7303b11cf0ee874600012286b4148141,
0x474c00012286b42800a11dc011096203904f001468a15605080d08923ba26201202760db1ac026c8940f301c002407a3b90a08ee014a01401b891096408a2a68868a9e1a52b0023c0760063a980584920152ad005c75839c0518e607823a61d70e740002450d68d1c77600a09f85f427a1ed0a2802028603b3a98058492015,
0x400a0a11dc00f477255103500ec00c75300b092402a55a00b827c0a84b30200d1c7763ba1d18ec473c0a31cc0eb873a00012286b42803ba00504fc3e813d04404ec10e45f0e4117413403600480e413635b02f0d640904c70389314068560047958828c03b003051401014301d9d4c02c24900a956802e03d1dc8f0c74e3c1,
0x435875215809f077800003689540d62622bf051cb2a0600378e4c0003431ac0e340e037613e8eec00e00518b0024144415143800c62a51909f883433c51b0a00000622006108842477415701e046889617f0a00ee868e3bb3a980584920152ad005c0002450d68ee00120390e300dc0a43531038d201164bf05012d00160a4,
0x47823a61d88e7875c39d1d60e7075439b00009142820a51df0ef04fa3bb1bb81e40e200c158804071808c0d68ee06840f222382186b215d22e02b807811a3a980584920152ad005c95e0532620208f763961e08e9875439b00009142820a50d78ef407027b0f189e450027713f89d44fc2730f105e07087871c909fc72a000,
0x40e03bb2ca81804f83bc1bb8c1c7282391c60c485623102d98c14ba03132e40c3c61e0e31960b3864820c1570798354013159006435e3bd0d4810834e0410d280fc34603e26609b898808225a002c966014258806095e0530d68ee06840f222382186b215d22e02b807811a3a980584920152ad005c3623993c38e487923aa,
0x42f200e0388ef44f62fe035874864820c1910b2c71a06c1c303b0354013159006434e2cd0bd8e500de3933c38e4836239900006b007a27d2c09638b2427213b1314b864c32e406883481a80d70ed076817906905dc2e017308f05bc10800001e96044e427613d01c477a3b324c89a02f20d20bb85c02de08413d8c044e614a,
0x4566281157819435c3b415688e055623715488d854e2350d484d834a1340d184ccb921062610320b840c72d9013095c01204f001414203415a8e68f763961e08e9877c3a51dd0e8c75439b0518e600001ac01e82904fa5812c716484e4276158131477e0020bb86482ea1900b986342e218c0b7862c922164245074c0d8000,
0x40123c100184342f210702c842c3c84200dd802000e20f109082c33a003028042477451f109946427e51709f000061e0060870c446380041088f000483940b31744196498101933016a3c91d500005661ab04f81b42ee32d1cd05d4566281157819455a3831558e085523811538e0056a39a3dd8e580000a415806bc768175,
0x4a68397109803ce3e0261dc8e8876e3a10bd8e500de3933c38e487743a31d70e7475839c00000f44fa5812c7162cb1a27213b0acc3563241878e3013e3c300184342ec10b092841c24841205d000800e0091e0800064830f00304386340041080420784003083835821617b0868e1483c14f21406fc0003240870c68420108,
0x478800700482580060ba20b01688260a30840f084223c0002814465a39a18e82d063613825e85a09761670bb0008b8014d2df01842ea1900b986342e218c0b7862c70825e1c10740922164245074c0d80000bc80380e23bd03587484f61ad1c303b063c198189064c6200b12e1031c97c0c62590150960044003803421e001,
0x44163ab0388ef400a05103683ec4f622a1bb008c65a0b519584f465213b18e82d06fa02818a8658b643ae266818c99616a264841c97a0c52dc816096a02b003803421e00129a0e5c42600f38f809875839c0bd8e500de3933c38e487923aa1e38ea478a3a81dc8e8876239e00000f44fa5812c289c84ec2b30d58c9061e0a1,
0x44141a510586a41c82b200c8f1c7523c51d40f247543b91d105ec72806f1c99e1c7243ba1d18eb07380a31cc06c47320000d600f414827d2ca1604b1c5852c596344ec4c40d712bc78a0562da04046f20f925882c48fa1fe1888f002ec00210800b42ea0460b9813c2e204e0b7811441e3ad23d012441a3ac03500002f200e,
0x416849615f925057a3940b312f42d017400112607665c00a685dc3221730c685c431816f0c58e104bc4900eb92283a606c00005e401c0711de89ec35a06b1310e181d831e0cc0c4016238c1e1970818e4be06312c008809e00282847885341cb884c01e10f000801c01a30e0348c941ca71f01306a80261a709a89cc2941a3,
0x435e3b40d4839034a20b0d1882898a3bf13985282f63940378e4cf0e3920d88e6475439b1db8e8476239e0518e600001ac01e82904fa5942bf9604b1c5852c59634b242761580f0c75a20e01688347582111e0082c75632b09e8ca4276005028932c4da4c90ed8cb416a5ce05c97300c44cd0658e484ce390133174004831d,
0x44920152ad005c35a3b800009142823c4002827c18e0a102c170c6185b8185028c7303ba1d18ec473c0001a48d481482b11df80082ee1850ba81182e604f0b881382de04523d01240d40000bc80380e23bd13d889861e0e30d5004c0da0fb1bb008c34e1371be80a0b6409f25d80dcb72058050001413e0122578f14564019,
0x44e427413c0d20afc2762cb967435c0a11df0f0c4ee1b12c986bcb1822d2c506b0b0822b2c788b8b001482bf051cb2e14b2ca81804f83bc1588efc14a3be1a2090c6b633b1ac85746ae0f81a989406a03311a701bc69006e1a103c807811a22f07d48b80ae22d04b88ac12d22a8a648a61f322684ac8921ee2238218ea6016,
0x42de17108e85dc2e017308f01c000006b0218dd804627b11916c875c32710685bc76206d0ec06a80261791da8e5404838f05c06a41c81a709b8df40501a50ca868c3285d1041972c1944c703893140684bb01b96e40b04b50158ac803217b1ca01bc7261b11cc8f247543c31d38f0474c3b71d08ec473c7871c9000035827d,
0x40a010b143042477451709f001c01a10f00084341a613e00504f411013b043917413403600480e413603b00300f47721411e2158011e145004050c07675300b092402a55a00b800048c2451ac1c7861e31100208284223bf00105d42de17108e85dc2e017308f05bc10817b1ca00004e427413c09d84f41780388ec4004175,
0x4b980620ba81182e604f0b881382de0451c907687201d923d09580d80000388ec40d60431bb008cb6404c18802c496004413d86a461c0692570048a68397109803ce3e0261e08e9878e3a91e28ea02f63940378e4c75439b1d60e7000024612289c84e82781ac15f84ec5992cd8acc13e1ab0bc0ee80b20080038418006003,
0x4b280a40d70efc00610b146842424e10706c108463e4290df000021c10c18e0c9000a3ad003802412c00305d10580b441305184207840001878c4c00c10e18d0c904200041cd01b07181642e4841892019226203946483ad10700b44223bf1068eb04163ab002814465613d19484ec65a39a26589b49921db0bb0008b9c0b9,
0x4b303031ae07288c01f82b20ba0b343041af09508c41f92b30ba4b3814c1b002708c813009f002827a0880a180ec27608722e826828a00801b002407209b1ac83acac008f01d8018ea60161248054ab401701e8ee42823c42b406a07823a61dc8e8876e3a13c38e483623991d70e7475839c1d50e6c146398000091848a27d,
0x421a0d3087800400e00d189064c6200b118701a4e3e0260d5004c3521360d384d434a1340d184cc964054258011095c01204f00141423be159006435a3b813985284ea2ff13c86c06920522a881a869e15a2ab869c6a232f2ac8b8cafe0911a18550a9614313b8be0b0e2fa1a58928aa621c2cb06c86b41c822f07d0ac4146,
0x405a51c0368834230002003802405420b08b904c146007014884c01e0001871c7862a210002042477e3b4158804035c3bf3dd8e5800024513e8918b280a41dd0e684223c00028eb464a0e518e82d0636138262841897a16825d859cb9006c2e00534b7c0611c6098c7083491c1058c0e000e2488ae49122b22438abc2f03ba,
0x44fa5940d78f1805a20f169082c34020d10a148463652905d94ac2a40041e1884c01e0001871c7862a3181900c8863610c1080f1400610b148841c3d242611f002000e0031e1042477e007014843c0020001871c7862a32218d84304200041e1800c20e0d6085829083c23b20c06e400031518d84382181080018f0833e20e,
0x401413d044050c07613b043917413403600480e413603b00300f47721411e20d641d6560047851401075300b092402a55a00b92bc0a64b100c12d00164b701992e40e04ba00f92fc1404c100d130c0360a41dd05ec72806f1c99e1c7243be1d28ef07483ba1d18edc7423b41d00ec873e3b11cf0eb07383aa1cd800048c245,
0x41c431f0c70c643123140171c7c3b830f05785d800417304485bc26217502a85c40b84860e8920039a48d04f122c6964851a3920c1fc47d0e591ec2be48f04081b000006b02505e401c38b00e0e240443870cd8e080623810598dfc06037c0088de407437703c81c401858501a8d240a4551035162c0d634f0ad155c34e13e,
0x428603b3a980584920152ad005c35a3b801e8ee42823c40d88e6477c3a51de0e907743a31db8e847683a01d88e7875c39d1d60e7075439b000091848a27d2ca0f1c00610702c842414400800380142a0003036883433c20b0ce842c50c5260a0947416c51b0a0146427e2101e284341a610f000801c05231a0340c8c0ee321,
0x4a3a0b61080f1421a0d300380346462cc190882063e19918d08186322c918a02c861e0e30048a10e3e0260d5004c35e3c60d4810834e0410d280fc34603e261806c98201a25f828097401f25c81c096800b2598050962018257814c1483ba09f002827a08809d821c8ba09a01b002407209b1ac83acac008f01d801828a008,
0x43560b20d4810834e0410d280fc34603e25b80cc96800b25980509620180378e4c3623991d90e7c76239e1d70e7475839c00006b06285842c3829478a00308685d82161e408381642120a220900a821e00138f807400e0291058674a3213f1068678a361401078848a3e2130000c384220091dd001c00a15000181b4a4c141,
0x40120370e3917430645206f11380cc44d055912c1b8447094952c28654f0d295440d455e0a2958828c5680d400ec00c75300b092402a55a00b86b477003d1dc85047881b11cc8ea87360a31cc000048a27d13b0d6461c31409f8ed07682b10081eec72c00005206bc78c00003687380d604a1bf80c06f8011038803035c013,
0x414203704f804897413725784d41463981db8e8475439b000029034e3be00986ac0d21a909b069c26a1a509a068c2664ae009027800a0a11df06bc78c0a51e289e45f62730d709d444e57f048961829258501a962835859c0a61658364592040160c4503431200d283863490e10d3838836019f8d683923560ad8d1c1e6038,
0x43463c50d38ef835e3c60518e607823a61d50e6c36239900006b061c3250520f2800a0a101a027c0244c407212bc26c0a31cc0f0474c3aa1cd80001481a91e4801414202b04f804896819525784d01463981d88e7875439b000029034a3c8002828405609f00912d03284af099828c7303b11cf0ea8736000052068c78a005,
0x416c17b1ca01bc7267871c906c47323c31d38ef874a3bc1d20edc7423b21cf8ec473c3ae1ce8eb07380000d609f461c211001841c7980020bb83882e60890b784c42ea0550b8817091a09e24183f88fa1cb24782042f63940000c846f037e1c40e282f006d1e5801414203404f80489880e525781a43540130d48f2434a3c8,
0x405c17501e85cc04249201b121809648001281a800006d1e585e401c38e0190e2c0383890110e0806237f0180df002237901d01c40181ae00986ac1641a9021069c0821a501f868c07c4c6016130c0364c100d12e803e4b701992d00164b300a12c40300a41e50c9037a32019090a01b042405314a028452c0d10c540da51d,
0x435a3b801e8ee42823c413b8c006b00602ca0f1c21e00128e82d8a581a208684640123ba38f807400e0290378e4cf763960d88e6477c3a51d88e7875c39d1d60e7000024612289f461c2110018f3801413d14284ec242145004050c07675300b092402a55a00b85047880001230914e3c13e0858f3400417101785bc0ce177,
0x46f8011038803055e0652cb06c8b240800d7004c6b41c91ab056c3560b20d4810834e0410d280fc34603e01c002498601b25a002c966014258806006e38d0520f2827800a193854c6481bd09d84808560a8214049c2100030858f3420e3cc09f8ed062a06d2af0514ac414601d801828a0080a180ecea60161248054ab4017,
0x4648326002001c0063ce0048ee8a581a22940508a4c1412a881a80760063a980584920152ad005c35a3b801e8ee42823c400380a42f63940378e4cf0e3920d88e647863a71df0e947783a41dd0e8c76e3a11d90e7c76239e1d70e7475839c000091848a27d187084476802e24000942ec0cf03500004f6232036875871601c,
0x42e202f0b7819c6900350ba80f42e602124900d890c04b2c2012890002503500000da3cb0bc803871c0321c580707120221c3866c7040311bf80c06f80111bc80e80e200c0d7004c3561990d4810834e0410d280fc34603e26300b098601b260806897e0a025d007c96e03325a002c96601425880601483ca18f05406400bb,
0x402c24900a956802e03d1dc850478810f0009c7c03a007014884476837c00892d001638201892e803e389011130403438b00e130c03638e019131805817900701c40180a41e305ec7287871c90f0c74e3be1d28ef07483b71d08ec473c00012309144fa30e0d781ac77422f1a90718b1e25f01c002491418e01b81482ec002,
0x478610d0b90c841c432303b84f001410b1e692343a848f0ea84ec15813f05596401d4592040114865a44c0e10d506683560ad80e001231a0340c5005c03702905d80041710178d380d616f0338d2006a17501e85cc04249201b16282c4486025961009448001295440d45570d3957044055e0a280ec00c145004050c076753,
0x466e45c0e380d80120390ad8d541d435704016444c05930eb01b000006b1dd0e2c03838901101c40184c300d93040340a41e3157044055e0a280ec00c145004050c07675300b092402a55a00b80f47721411e20d600c05941e381bc7263be1d28ef074800012309144fa30e0d78f30006107053042414e425078109c178004,
0x435830e0d7043062a32028e001479e275085000c41c02d08382982120a700480a84161a0106885084a0f021382f082623a29482eca561520020f0c21e001109803c21a3ba38f807400e0290000c3842031b18a8c806443ce016883c4f020d13b882c4ec2130078000e3c2100868ee801413b06f84f430413f0c1916466645b,
0x40100070848efc00a3cf00181b421e0010868ee8e3e01d00380a40001ac187084035c3151900828a383d000986a40841a702086ac58e1a501f868c07c4b400592cc0284b100c02907943240df0c4837042809390580b4108001842c1481070531060632425078043c00271f00e801c0521b11cc8ec473c3ae1ce8eb0738000,
0x46363151900f4000610908c041c14c00901510941e041311d00107a210b0ef083005a20f0cf94707a010f000884c01e10d1dd1c7c03a007014800035830e10806b863631519008287a4059004001c20c0030018f082123bf087800421a3ba38f807400e0290000c3842031b18a88282140041e8800c216125083816482402a,
0x478451c036882c4e8002003802405442806c104c24810f000884c01e10d1dd042477e71f00e801c0521b11cc8edc7423b11cf0eb873a3ac1ce000035830e10806b862a0040838f44054413092002000e106001801417600311e042c3ba10908b94a034052316988287a410f000843477471f00e801c0520000d60c384201ae,
0x46481be18802540083d1214036082804d0d88e6476239e1d70e7475839c00006b061c2100d70c5420e3d313a883805a00901508343bc20b0ee904c24a2130079c7c03a007014800061c2100858f480261ab10306a40841a7020869407e1a301f12e803e4b400592cc0284b100c02907943240de94b05ac20c016883c33e31b,
0x47323b11cf0eb873a3ac1ce00003581ae18a02947a02d52940c8841c02d1900f4041a11818d0c7001202a0020efc41611721285e883c1e8209828c2100030838f4c21e001109803c21a3ba38f807400e0290858f480001ac187084035c3151e8804c3520420d3810434a03f0d58b1434603e25a002c96601425880601483ca,
0x47a410d1dd06bc7982111da14d072e213007843c00271f00e801c0521ad1dc0f247543b91d10edc7420a31cc0ea87361b11cc800048c24513e8c387a800700182f401202a2180a4c8260a329a0e5c42600f38f807400e0290000c386580040848f4c0261ab05906a40841a7020869407e1a301f12d00164b300a12c40301b1,
0x429e311076907c1ac414026828c7303b71d08eb07380000d582900121071da000c216125083849000010e08604208263ad05e800800e43006c802478210600184247a60051d68cb416a31d05a0c6c2704cd03192f418a4bb01b8c947940a0002827c0244af03486a80261a91e486947901a31e2869c77c0a51e80c547a210b,
0x474e0a31cc00001481ab086002475a3ad084828c00010e086104c79402d10884f841e211106884041620f0000848a2e3b4002827c2080a101592dc5904b40cb0c5c1de31404b906814a41905204280061071da043c00271f013028c7303b21cf8ec473c0000d582902181080048f0400a0a101b827c0884ba09c12c416231a,
0x427a17209d84882183c138f809828a0080a180ecea60161248054ab40170a08f100002461228c3c3563cc1d6802000e00504a104c794007006843c0020a502992b81c6003028145c7682130079c7c04c3aa1cd800061e1ab0860f0400a0a1038827c0a84c610692cc3263260e00c4c12c42b05410580b41081e08eb873a3c3,
0x40060ba2098f2821e0010868f5461c3d400380340de3933dd8e587823a61d50e6c00024612289f4e3c1071df004c3523c90d28f203463c50d38ef835e3c60d88e640001ac0d502907ac00a09f834c27a17209d8488e3e3630878a3c8440d70a2802028603b3a980584920152ad005c2823c4000091848a10d1ea802827e0d3,
0x40de39300009182845950d50ab80e03781bf0e2071438d0bc1c780121091e280000d6261036857c92219123d02bc2ec0cf038803055e0651c602306ee0790d70f404f623019288fc62a14e21403608301260a180ecea60161248054ab40172ca0f1c95e05326202081483d60d58f3035a3b8004001c00a09428b8ed042600f,
0x41184c404105e401c07100606b80261a9021068c07c4b100c069407e4b300a069c0824b400582907ac1ab1e60c387a81ad1dc01bc7267871c90ec473c3ae1ce86c47323ac1ce0f0474c3be1d28ef07483b21cf9eec72c00012309144fa71e1e406449202610bb033c0d400013d88c00da3cb19288fc6401bc214049c84a17a,
0x40000370e381b479645d0c191341563200de04f879a42514804280061091e2841c77c008003801412800305d145c7684131e5084c01e10f000801c01a55103500ec00c14301d9d4c02c24900a956802e03d1dc850478810d1ea8d600c05941e38abc0ca37901d0df002237f01812dc066389011130403438b00e130c03638c,
0x406037c0088de407407100606b80261a9021069c0821a501f868c07c4c6016130c0364c100d12e803e4b701992d00164b300a12c40300a41eb06ac79830e1ea06b477017b1ca01bc7267871c906c47323c31d38ef874a3bc1d20edc7423b21cf8ec473c3ae1ce8eb073800012309144fa3be01a8d2438458402500e001206a,
0x4f763960001540ab61ac01e0ac414a39900986a40841a7020869407e1a301f12d00164b300a12c40300a41eb06c47323b11cf0eb873a3ac1ce00003581ae0d50f1c00417101785bc0ce17501e85cc04249201b121809648001281a800006d1e58c8047a1770ee001803a71e1e405e401c38e0190e2c0383890110e0806237f,
0x40d230f1e086a878e1af0080ac077827d1df04347aa03d1dc85047881ad1dc00ec00c75300b092402a560047956802e551035152c2863c11d3028c7303aa1cd9eec72c000123091479000901c871806e0521a98c346903092e18c2cb7030818f86646283d0157079897e0a001d8018ea601612480543543c70d780407743a3,
0x413e39929a0e5c42600f38f80987923aa0518e600001ab052043077203c121885c48221611f885448a3c8000091849054b1d704640121511080ee88440d70860f0463c19818701a497c0c62570048e3e0261dd0e8c75439b00006ac13e39900480dc2a803904d8d0860c35918896c875c5c9136028000a0a51cc827c0244af,
0x45084c100d12d00164af029829075a0070069c7c04c7bb1cb0ef07483b11cf0ea87360000d58e6423200904b884077441906a84307723150cb12d40560a00029c7c04c09f1cc8ec473c0a31cc00003560a41d6800c21612808383648620bd001001c2123d30048eb461e3c1003803421e001002814465a0b5266818c140005,
0x46ee07903880305620100d70f1c35a11f1ac85746840f201e077c8b8088223821427800a09d8e3028611b0a0878427e1e0257814c9880820a28020ea60043dd8e583563991e08e9875439b000091814a71e108841c4823ad003801479e003036843423251d05b08407a21af03286b46fe3211040c5016430f0718ab83cc009,
0x400058501a81b479617900709f077838b00e0e2404437f0180df002237901d01c40182b100806b878e1ad04592c40304b400592dc0664c100d130c03606f1c99e1c7247bb1cb06ac7323be1d28ef07483b21cf8ec473c3ac1ce000014a7521908d2077600901c890006e15400000e8a9444601e0d0c7723bb13e0ef071808c,
0x47423b11cf028c7303aa1cd86ac73200001d155c89a45301e0d081483be1df05046e413f1b88000ea403c11f8eb400610b090842424013a00504f43be1071d6850c2361410f084fc3c010f0008514010753002000048c0a50861c7842203c1208f0401413b1b7850c6e613d1b805140100003a904f828003c11f8ef809406a,
0x445c27c1de0d4c66438b00e0df00220710060ac40202af03280d80121ae1e380e417e1ad04580ec00c55b172050c0e475300212d00164c300d81bc7261ab1cc9eec72c3be1d28ec473c0001231c7848644d01e029463e3231a40f1001203712680e417e34f0238d2404e4bb01b92d40560a0002827c0244af00f06b07ac3b7,
0x40182b10080abc0ca1ae1e386b411434604c80e00120370290d2078832211f0c786403150a7109c3d2423147106024c03b003154411c1430391d4c0084b300a12d001606f1c986ac7327bb1cb0ec473c3ae1ce800048c71e121912c89a03c1a1029401230f0838f2410248e03b81b000017606781ac09427b0d6961406a58f,
0x40760062a882382860723a980108263ca0878004962018259805096e033260806898601b26202083563993c38e48f763961e08e9877c3a51de0e9076439f1d70e7475839c0000918e3c24322591348ba03c08504306840a50048f1004a48101701a800017606781b41f427b0d4960812457f04889f077837c0088dec0f4071,
0x47403b11cf0eb873a00038f155489610a08602940100391e4801c00615300286e08560a820b01680000060040c4864e1091e28f14b280eb0bc80384f83bc1c6023071601c1c480886fe0301bc80e80e200c158804055e0650d70f1c35a08a1a302646b015c01c002406e0521a40eec6401bc21285e82100030838f2461c02a,
0x407a17301092144b847f0e6124806c486025920004a06a00001b41f4588074960812417900709f077838e0190e080623810598df002237b03d01c40182b100806b878e1ad0450d302b034604c801c01a10f0009d4c0084b300a12d00164b903812e803e4c601605ec72806f1c99e1c7247bb1cb06ac7323c31d38edc7423b4,
0x400203b003152c75c249010154411c554074155843a561110850c0e475300205ec72806f1c99e1c7247bb1cb06ac7323c31d38f0474c3be1d28ef07483b11cf0eb873a3ac1ce000048c71e120090c27a3cc0dd001000e41c0bb800c784106001842478a3260580c680d03140170c6431231307005d800417101785bc0ce175,
0x406a17900709f077838e0190e3011838b00e0e2404437c0088dec0f437901d01c40182b100806b878e1ad0458d644a435b1298d240a403600480e47920091e213180584c4041130c0364c100d12d00164b300a12c40300a41df0d0c77210d0b9042c50a03d068117c0ec45c044114825844c05511280b6447042801c01a10f,
0x435a08b1a7856469205225a002c97401f0378e4cf763960d58e6476e3a11d88e780007522a8114814a48601b8f1000e0030a9801412a42b0f5905009a106001842478a3110990c9816031307005d80041730c785bc1c217502a85c40b84921a991fc68647d0e592403ae48d04f123c10206c00001ac0945970a596540c0585,
0x40d80002c403a40d604b13e0ef07040311c082cc0e200c158804035c3c70d684e86981581aa03d807000901b8f100760062a88238aa80e825c81c097401f26080680de3933dd8e583563991de0e9076e3a11da0e8000075212180f08a4459052921879a1d10360000b1606b035812c4f83bc1c100c40e200c158804035c3c7,
0x46882421a605606a80f60ba86282de06701c002490c3cd01e85b88b00df22982b08900a9003803421e00101d8018aa208e2aa03a02860723a9801047e1a32a6886496201825a002c972070260806898c02c0bd8e500de3933c38e48f763960d58e647863a71de0e907683a01d88e7875839c0001c784860a501b04ec7881cf,
0x476239e1d70e7400071e121829406c03c1e6801c01214e002825483012620a01340063c2083000c21a122085848421212012381f062213218a00b86340680bb00082e202f0b980848fa25824900d890002503500000da1cf2c00520b100e90bc80384f83bc1c700c87020b31be00446f203a03880305620100d70f1c35a13a,
0x471c0321c100c46f80111bd81e80e200c158804035c3c718a81f068c0990d6881448c3cc225016c69815809e002807000909f89e40760060a28020aa208e2aa03a028216c0a181c8ea60041208234a9e144259805096800b25c81c097401f26300b02763c40bd8e500de3933c38e48f763960d58e647863a71db8e847683a0,
0x406237b03d01c40182b100804f80141ae1e384f41a01ad08f80f079a13b1e205140101410b6050c0e4753002090411a54f0a212cc0284ba00f81bc7267bb1cb06ac7323b71d08eb873a00038f090c14a0361e780082e202f0b7819c2ee02e0ba80f42e602124900d890c04b24000940d400003683e8b040920bc80384f83bc,
0x41044c300d93040344b903812dc0664b40058514010551047154843655407415844421410b6050c0e4753002090411a54f0a205ec72806f1c99e1c7247bb1cb06ac7323c11d30ef874a3bc1d20ed07403b21cf8ec473c00038f090c14a3c400001b41f406b0b1160812458b0358d3c65c3460ab89f077845206f112c1b8382,
0x401424703e04ec3e213f0330c5005c451196113c65617600105cc31e34d0748d2c29216f07085d40aa17102e120039a4900eb962439e5870e7123413c48f04081b000006b02516540c058501a85e401c27c1de0e3011838b00e0e240443810598dfc06037c00881c40182b100806b878e1ad0458d644a434902900d879e4c4,
0x40f63480370d2c1ea03c13c91380cc44d05586b07ac0a31cc0ec473c3b21cf86ac7320003a9090c14813f1e6802827618109f837827a12c22a87148a624d1a884e469e04725e8314976037050001413e01225780786861540d60f587723a21db8e841463981d50e6c3563990000510a945572ac85002840a401b8f3079813c,
0x41b413a00504f479e13f1e680dc7981ac1eb029478824104688fc34614303905042d856217395605c455610e953c28854d10c952c42e03b00305140107530020f0c74e0a31cc0ea87361ab1cc8000e3c2431e80ef86863b901e83408a412c22602a888e08500000e8a94557120029027a3cf002828405609f08212d004e4b7,
0x472831b13e01b47623b30bb8ab82de20224c859890e25d2470d400d80000388ec44f622c13b86ac4f21b013a88a44e61aa035810cb1606b2c986bcb2a0602c280d4afe0910bc8ed40de3930000d0869037c1a70e086b03941bb8d5871631b13e8f100e20a000293180bc09f0090d683924af00f00e00123431dc80f42dc447,
0x469c3821ac0e487283771ab0c506f638b18d8f3c00417701705cc04217502a85c40b848007e923c1fe1790b885bc10817b1ca00006f83141c589f04e40711e680082ee1850bc86182ea0460b9813c2e204e0b781142f63940000d0861c47b1e600e04f622c13c86d84ee1b513a86d04e61b32c58740b3a0c213f8e54000382,
0x44ea07d13982400e209d0bc86182ea0460b9813c2e204e0b78114afc04323d0124f0e39213f8e542f63940000d086ee06b1e201cc4f40380bb00084f207f13b81f84ea07d0bc86182ea0460b9813c2e204e0b78114afc04323d01240d40000388f344e63b00368ec44fa3c43c38e484fe3950bd8e500de3930000d0869037c,
0x400e2101cd082c7560030280c483fe30e1e611f868847a12b160c45057f0488cac58027c1d9125c4ce27b03981b000007107e920405c2770b689cc19c007006843c0025171da084c01e06b1e21e1c72406f1c98000e3c3421be0e486ee3460020ca064831c18a0dec6341771e881cc4f40380bb00084fa09113c81fc4ee07e,
0x44f80711ea00082ea16f0b984782e211d0b782100e00000368f304ee1ab13c86c04ea22913986a8b1606b2ca8180b0a0350bc8ed42f63940378e4c0003481be0d386b039403505d84fa3b31d985bc30e4990b312041820001be0e502ec1780368f3000610b0f384342f0109051105036e41e0a7841c0b23111e00834758008,
0x45640190d78f1848a3b80d60f588960db22606008a818122d8a748b808723007dc8c81fa11f8eb4ea600413f8e54f0e3920378e4c77c3a51d70e7475439b1e48ea878e3a91e28ea07823a61dc8e8876e3a11d88e781463980d58e6400071e05204ec0783421ea8ec00da3cc1390f342f21710000df072439418a0dec716176,
0x4ad209c2b287286ae2512ac871468e1c12b08268aa224701b00240720bf1bb008c72a0241b0817c7260b91ae84f06b20481a884e47060611a7811c6fa0281a4809cb6409f2e8820c99a0632e785ac99210726280d097a0c52df83109760372dc816096a02b050001413e0122578078a68397109803c07600612480804863d0,
0x47260001a48de46ae38b1ca0df00d41761e606202f03cc24083040003491ca0df02ec06d1e780e04f61e313c86d84ee1b513a86d04e61b30bc0f30b3a0c203600000e23d413e8ecc2ee3d10358f106363cf1c5015c6f409318a81f063a21e19288886522250028144b8c1052db040848c03c1968ed898605d25981004822dd,
0x4f0e3920001c786c23511ac8c3c7283841c60c4c0d647d03809c84ec1771e605304f83b22ce83084f607303600000e209d23d02bc4ee16d13983382ec3cc3c38e480de3930000d8469230f1bb8de46ae38b1ca0df00d43cf15c05e000416f09885cc04217502a85c40b847d0b012001fa48f07f81c000006d1e785ec72806f,
0x47543be1d28eb873a3ac1ce0ea87360a31cc0f147501ab1cc8000e3c0a409d80f07340030858a302121e8083813483e31e20a83b463439a0868ee80100071088f0000a05118e8ac465a203192864891234824c85949223512c608b4b3814c2ca03ac4f83b213d81cc6201fe003803421e00129a0e5c00605028b8ed042600f,
0x42005b2026027800a0a108393100904b401392f02724cc02f932027830e0730d602b834805f8d406603600af0d706782461d700e001254a1dc80dc1e23421ea80ec00c2490101d4c0081ac1eb0ac80321af1e3111c1b444b06d91303004540c0917010e4600fb91903f427f1ca9e1c72417b1ca0f0474c3b11cf0ee47443c9,
0x473200038f02902763c001c09f401c27b0f185e00041771e609e40fe27703f09d40fa27304801c413a17502305cc09e17102705bc08a47c07c95f808647a02481a879e31207395381e638d0360df40503850a68e5404838a02b8d580ba3460200de00ac376011972420c5b906197042d05d106597181924c206412c80a85b4,
0x49002010378e4c00037c18a8de462206a0bb8f3076427b03989cc19c17600105bc2460710b005e45481750fe85cc5461710fe09f45e427717811f01f25801a09e1c72417b1ca0000ea41431a20de40d639a002827c0880a101b92c40724ba0238d1413034e03780f073445305611201521ac1eb028c7303ac1ce0edc7421ab,
0x40ac44812196d02023451630df40505b902c0e0c0c25bf0620d640904c501a0e540485d10418ac80321af1e30c501ba44c0370d2404e4b50158c6815a4520378d3c08e4bb01b86b07ac17b1ca01bc7263ac1ce06ac7323b71d08ec473c7871c90f247543c11d30000ea40a401e82842864b01e880000e216003683048f8132,
0x478c3ae1ce9e1c7241ab1cc800014803d050850c2ee0711898f540041710b985d41a81730ba05bc24617906901c000006d1d889f476631a05691480de17b1ca01bc7260003a900f469037c1a70e086b03940a181a82ec39a00105c42e617506a05cc2e816f09185e41a407000001b476227d1d985dc79806b1cd0c40528378,
0x47323c31d38edc7423b11cf1e1c7243c91d50f0474c00038f029007a0a10350f6079441204a0c387a410a001884434210d0f514ac2a442705e043c0025171da084c01e00038f042000a1061910f081aa10c1e110603720000870c546361080018f5c2045b704992cc08037b12d0d1c17c47e07011283de1ac1eb0ac80321af,
0x40505b902c0e0c0c25bf0620d640904c501a0e540485d10418ac80321af1e30c501ba44c0370d2404e4b50158c6815a4520378d3c08e4bb01b8c983ec0090688c442fc44904c0d100724b01e8850801413d03b117818035b02f131c0e213f03a090c7a014103a89147701ac1eb04ec7801450041d4c0083be1d281bc7261ab,
0x435e27717e89cc35c48e1a7164869e38a02b971820a4c302e86b07ac2b200c86bc78c17b1ca0ef874a7871c906ac7320003a9029014214312381ac6ac39a082971c0ae4c302e8e2c1fe35707c12380ee45a0978c88784107026905412a004003800c7ae1091e28c4c7aa07000001b418248010085d8734007006843c00237d,
0x469202726381c497603725a80ac00e00d0a28020ea600409d8f002820751228ee03583d609f81d04863d01e18e9c76e3a11d88e783563990001c7814803d0508f6409a1061e1105412a004003800c7ae007006843c00200038f0c546360081880c882103d51c889e876417600105c42e617506a05e456e17315b05bc40427d,
0x42ee18503882742ea0460b9813c2e204e0b78114afc04323d0124f0e39213f8e542f63940000ddc61c06b1cd001c00615300282f08560a8213029c2103d519184bc8b60f81ab0e680d43d818885f88920981a200e49603d1004834448c28219307d86340ad18a037428400a09e81d88bc0c022901bc89806e1ad817869e047,
0x46923901be0e304f81761ea80082e62bc0ba86402f21880b888002de18724a899892216424083042f63940000d2472037c1c605d80da3bd1de81c00002730d709ec45406d07d89dc5ec5800a4164810058411581bc72600001e8d146ae06a18a0d246f827d1e880384f80380bc00084f622613c81fc4ee07e13a81f44e6090,
0x40804b202a027800a0a11ec84fc0e82431e805040ea2451dc06b07ac13b1e00514010753002001c01a7871c909fc72a3c11d30ec473c3c51d406ac7323ae1ce828c7303aa1cd8ef874a3ac1ce0000e3c0a401e80102123bd00105c42e617506a05cc2e816f09185e41a407000001b477a17b1ca01bc7260003a900f428606a,
0x40dc325192932027844d06e94b45ae35c19e8c5477e20e01691845422110d08ca464e52b191883423020b08b90b43d8426053884c01e34401c92c008838a02b9718192323097916c1f035602e930819006b1cd0c3c2544470aa8d0803c4ae0090dd80465b20260ac80321af1e3000800e009068850801413d02d912c17c346,
0x42aa34200f12b80241ac1eb0dd80465b20260ac80321af1e31e1c72417b1ca0ec473c3aa1cd86ac73206f1c98ef874a3ac1ce0000ea40a401e827c2860702260efc0e627a01c01c479a27913e89dc2da27513e09cc19c1761ea89f47a238d036172420c37d01413100905b90618d6067039103112d004e45d14f97343b6348,
0x4008007006842477a7871c905ec7283b71d081bc7261ab1cc8eb873a0a31cc0ea873600038f029007a0040380f3476427b03989dc2da17600105d41a81730ba05e431017110005bc30e2730d5120418258507d89f47a237d01416e41864b40138d200dc3150f80d100724b00220d580ba4c206401b000006b1cd0c3c254447,
0x43582770d5921c4ba58b0e80e0c0c25bf0b392e808e34e037914c15a31b1eb8c501ba44c1df81b000010f00081ac73430f095111c2aa34200f12b802437601196c80982b200c86bc78c00200380241a214200504f40b644b05f0d180804b202a027800a0a11ec84fc0e82431e805040ea2451dc06b07ac13b1e00514010753,
0x48a60ad0d60f582ec0020b881702de13123e85806f00562da04002e6089241896c6fc0b72dd09a82f20d20ba815491e0ff1c5015cb8c0c9159006435e3c61db8e842f63943c38e4877c3a51d90e7c75839c0d58e640000a401e827c28607118d0e6876427b03989cc19c17600105d41a816f09185e456017315685c455827d,
0x447631a1cd01c079a1091de800800e007006843c0020090688c3c25414200504f40b644b05f0d180804b202a04fc0e82431e805040ea2451dc04ec7801450041d4c0084470aa8d0803c4ae009027800a0a11ec86b07ac1ab1cc8ea87360a31cc0eb873a00038f029007a0041d9059cb7c06125d011c7041631a701bc90e068,
0x412a0041d90c8c25e3130f78c442fc14200504f40b645b07c112c17c44904c0d580ba3460200d100724c206412c80a84b0022027800a0a11ec84fc0e814103a8514010753002090c7a02451dc06b07ac13b1e00ef874a3ae1ce8eb07380a31cc06ac73200038f029007a39a1e9042800621116a04342f010706b148847841e,
0x47543be1d28ee87463b21cf8eb873a3ac1ce0ea87361ab1cc8000e3c0a409f827c7943ca08685d800010e2098efc01413d0ef85043c213f0f005140100003a904e80781421208ef407824708e0904236249010090c7a02451dc06b07ac23f1d680f473475300206ac73200038f02902863b21e104240b4107026905c370415,
0x404634200f17181924c206412f818c5ba13512c80a85b408012c00885b202612b8024007006945c76821300780ec00c4131df843c0022b200c86bc78c24601e090477a1431d904ec78023f1d680f47342451dc06b07ac2431e80924040753002111c2524490be912c1b845714d91902607871c905ec72827f1ca8ec473c3c9,
0x41864b40138d2049055003e0c5c1de31404b906814a419052042800610902d04341ae107026905c12c4230a890541da008003801412839501217441963120738c7843e3100d213300be54e079956849e54c0ab0d802bc00302800e001230e07300dc1e254a1dc8e280ae35602e8d4833437e05b8d1808037802b0d10072376,
0x476239e0001c7814813f1878f4407027b17b89d446827311989e44622770d896141f659b0ed16643b25970ec09fc72a0001be0e3872039218a89f00da3cd00705e000427c01c05dc55427b17c89e40fe27703f09d40fa27304801c413a17502305cc09e17102705bc08a4820b0961868a57e02191e809206a1e78df40505b9,
0x498605d1ab89448b629e0358f106ec0232d9027c95e01e159006435e3c61a183c406c00901c871069e04725d80dc14000504f8f283583d622903780760063a9801007a39a22384a42f63940378e4c76439f0d58e6476e3a10518e60f0e3921d50e6c77c3a51d70e7475839c1e48ea878e3a91e28ea07723a21e18e9c7823a6,
0x497a0c51948894aca1ca23007e06ba13c264841c6562ea2b389506be20e26585a88c41f912300f04823bd0a18ec82763c011f8eb448a3b81218f4000a0511968ed8ad209c23204c06c205f266818c49202029a0e5c42600f1bc0158b6810125880e468a24122485f46f40932db04089660401a387048960dc1c5015cb8c105,
0x44fa3b32a986982ee3cc18b83bc62809718806dc8340a520c829082a1e7085000c21a17908482888401bb083816441a3ac004001c4163ab001814000e00d0878004a2e3b41a4809c96a02b1be80a0b720581ac812098a0341c782e0b960ca1c88188b9a1691c982e4b9e16b1ca8090ba208318e8878ab21c522a0a606a2139,
0x46c205f1a7811c99a06325d80dc14000504f8f288c8130229037800e00d29a0e5c42600f01d80184920203a980108263bf08780043583d601e8e687923aa1db8e841463980d58e6400071e05204fc7440020b982242ea0550b88e382de084241896c91e0ff0bc85c44e63b003800000da3cd1bf02dcb7426b25b81ec69624a,
0x40760062098efc21e00112300f04823bd0a18ec82763c011f8eb407a39a1228ee03583d61218f404920203a9801088e08622e02b88c81841e48ea87823a60518e6075439b0d58e6400071e05205040100041d5800c21a17c08584a020e0d921882f40040070848f4c01202a1878f4400a0511968ed8ad209c01b00240721c4,
0x47701ac1eb090c7a02490101d4c008447043117015c4640c20f247543c11d3028c7303aa1cd86ac73200038f02902820051d6000c21a17c08584a020e0d90848f4c8620bd1968ed8ad209c01b002407215c1b0817c6b2048266818c98a034050001413e01225780786863b92a5839861e0ba001001c00e00d29a0e5c42600f,
0x473a3ac1ce0ea87360a31cc0f0c74e1ab1cc800021c0a4123912089444e22d917c8ca00901c8f2801203704e00e42b836102f8d640904cd03193140680a0002827c0244af00f0d0c77254b07315a076c30f04a0cb00a25341cb945c76821300780ec00c4131df843c00224601e090477a1431d904ec78023f1d680f4734245,
0x449654e07995302ac3950120e280ae3860760d280f63460200de00ac34401c8dd80465d106597181925c206392d82084b202a16d02004b002216c809809e00282840e24cc02f93180bc35607b8d802bc35a19c86b07ac2b200c86bc78c30e015104c77e7871c909fc72a17b1ca0ec473c3c91d50ef874a3ba1d18ec873e3ae,
0x42823d100709f007017800105dc56827b17e09e40fe27703f09d40fa27304801c413a17502305cc09e17102705bc08a48a1a516383a457e02191e809206a1e78df40505b906192d004e34812415400f831f0a88c5012e42206b90641aa10c001842c14a10902d041c09a41b077905c12c4150768c5834c3120738c40348552,
0x415c45a097114c3e644f14b913425644b0bf91243dc447043043c00203b0030ac80321af1e309180782411de850c76413b1e008fc75a03d1cd09147701ac1eb090c7a02490101d4c00817b1ca01bc7263ae1ce8eb07383aa1cd8f247543c71d48f147503c31d38f0474c3b71d08ec473c0a31cc06ac7327871c90000e3c0a4,
0x413437a0498de00ac3760118e5404839305c8e440c438f05c0d6c0bc3590240e0c0c237d01416d82045b408096c813e5d1041973c2d65cd0b4972c1944c703893140685bf06216e40b00a0002827c0244b302012c40724af00f0d3c2b23470e08d144823491230d0c1e203600480e47940081d580147584640c211783ea45c,
0x472400038f02900120371d60f504fa3b30bb8e200000091a70d206f83581c90e500d43141bd8e2c0e23ab0c505d00041731c805c471e16f04212182c61790b889cc76007000001b479a27d1d985dc79831404b8c4036e41906a905451010c00184241501070f5842c2f642a0e010a037e3271120c9444406b1e2158c390561,
0x40245571df12bc03c343078843c00203b0030ac80321af1e309180782411de88fc75a03d1cd09147701ac1eb090c7a0249010111c10a44c055114825813c00505047a21431d904fc74413b1e0051401075300209fc72a06f1c98ef874a3ae1ce8ea87363c91d50f1c7523c51d40f0c74e3c11d30ec473c0a31cc06ac732787,
0x408035719b0d1c48855f172953c1ce3260e00c8c64831304b10ac15042605390580b4108001842c14841804b8c540f806b1e2154448e3760118e5404839305c8e440c438f05c0d6409037d0140d2404e10d0bc041c1ac5b204f97441065cf0b597342d25cb06513140685b902c12d405641e0a7828000a31b1708d3c2b409f,
0x474413b1e005140107530021e1c72417b1ca09fc72a3b11cf0f247543be1d28ee87463b21cf8eb873a3ac1ce0ea87360a31cc0f1c7521ab1cc8000e3c0a40048eac76627c01c09d446827311985dc57427b18109e44622770d8966c3b45990ec924c6a45970ec01b00000711d58e280ae37a049971820a5b6081130c0ba4b3,
0x44d25b408012c00885b2026027800a0a10b512d004e4cc02f932841c35607b8d2017e3600af0d7867c03800480dc75830e01500ec00c4131df843c0022b200c86bc78c24601e090477a23f1d680f47342451dc06b07ac2431e809240404490f6913015444f14b115c53445a0c111885444640fd84f00141411e8850c76413f,
0x414a10702689e40fe27703f09d40fa27304801c413a17502305cc09e17102705bc08a4230a8906c1de41507691f868458212c95f808647a0248c7843e3160d30c4034806a1e7956849e55212595302ac37d0140e5404838a02b8d4833434a03d8de812637802b0d1007237601196e41865d106597181924be06312d82085b6,
0x407a39a09d8f0048a3b80d60f5800e00d0878004a68397109803c0760060a280204920203a980104863d01e48ea876239e0518e6075439b0d58e6400071e0520eb000e00504a000c0a0007006945c768213007904c77e10f0008000e3c0081878ea401c17800109f00701770ff89ec5ea31304b10580b410800184341ae10b,
0x44a64520ac913048c0000a20d2469e35b0a100dc72e00308685f021612808383648620bd001001c2123d3002814465a3b62b4827006c00901c82fc6c205f1a4809c99a06325a80ac14000504f804895e01e1a18ee4a960e61878ea40123ab23207ec8980aa223821427800a0a08f4427e3a212300f04823bd0a18ec847e3ad,
0x425a13f0f904ec3e244b04c915c49c45112600e00120371cb850c23835a0ce0d4c40e34e0cb8d3440a3480458d1c11403d08f80ec00c1450041d4c0084b300a12d00164b903812e803e4bf05013180580a41d60f0c74e3ba1d18edc7423b41d00ec473c3ae1ce8000e3c2470d68e6801413d03b04ec15814109584fc15645e,
0x407a17301091fc398486025924806c48001281a800006d07d001c01a10f0008dec0f44b300a0df00224b40058e080624ba00f8e380644c601605e401c27c1de0ac402075300201c40181ae1e3829075817b1ca01bc7261ab1cc9e1c7247bb1cb0f0c74e3b71d08ec473c3ae1ce8000e3c0080d6000cb063a200504f40b6141,
0x42e6021243012c924036240009400e00d08780046f801125a002c70403125d007c71c03226300b02f200e13e0ef05620103a980100e200c0d70f1c1483ac0bd8e503563993c38e48f763961e18e9c76e3a11d88e7800071e00406b00063120358eac78a1081eb8c5005c3260580c680d031307005d800417101785bc0f0175,
0x407a15709e816c0760060a280200007521a30d586943540a100d88943b40ab912c52a03c08e0000ea42471a30c482863b208c083005a108001884428020f168882c5a010d145842c514107144946863041618b843c0022130078000e3c0080018c4c7603c50840f5c62802e19302c06340680bb00082e202f0b781e02ea03d,
0x40083be01a961039a349029120405c55116f000048e37d13e81b42ee03718a0ee800610b1e9043477410f0008000e3c30e08404184203b806800f001213c00500e41321410bf84fc1b813b06d912876803b00305140100003a90d184803561a50d502840361db00282760df09f819828212e22c83d889e1c322d83dc070009,
0x448208d0358eaca9e0e71898ec068e0922c18e88004007003803461e3a91be004496800b1bf80c096e0331c100c497401f1c4808898201a1c5807098601b0bc80384f83bc1588040ea6004038803035c3c70d68e681483ac0bd8e500de3930d58e64f0e3923dd8e5877c3a51de0e9076e3a11d90e7c76239e0001c78010247,
0x46423cb24682789060fe24782042f63940001c7861c3781bf0e2071417800281b475606b2c5074469e15a24381a0aae2e018d8f0c4220b60868354a3806d20c06e46283ba01b0ed82863b219181dc2ec0021aa83a82de0e10b982246961491ab82002ea0550b88170b2226024682789060fe2c38738b261d624782040d8000,
0x47863a70d58e640de3931d60e7076439f1de0e9077c3a53c38e48f763961d88e787683a00001c7801024701c842027e3b200505040ea13b0b704f41a013f03a0514010753002090c7a000038f091047c2400a100f47600a721382f02103b819181dc42214208382982ec00229482ec84a0f00b783842e60890ba81542e205c,
0x469824c1a5070c8a01f2227019821e0011c082cc9720700bb00082ea03d0b781e02e602124000946f801125a002c2e202f24900d80d40000368eac0083be0bc80384f83bc1588040ea60041c5807098601b1c4808898201a1bf80c096e0331bc80e89620181878ea40e200c1c700c835c3c70d68e6898c02c0520eb02f6394,
0x471038a13e80140d617718a8c6c0721411db0ee04221420838134a520bb20a82546420e218884c891a1d423e8960b200ea2c005206a80f61a209088b00df22402a400071e1870de071027d00281ac2ee03908404ec740119086000c4203b808385dc2160a520e86e883631a18c862462e2ab24289709063462c403a4b0c149,
0x473e3bc1d20ef874a7871c91eec72c17b1ca0ec473c3ae1ce8000e3c00812380e427a3ba049160c39834612291f81c054e16e000048e37a13e81ac2ee0391898ee02822101e7149c2a032303b8c841c431f0c7123c3aa48d0ea122c4be59204016401d458e1178d581ee35407b0d4849c45a0971160538456096800061c386,
0x40f44b300a0c9816017600105d407a16f03c05cc0424800128df00224b400585c405e49201b01a800006d1d5801077c17900709f07782b10081d4c00838b00e130c036389011130403437f01812dc06637901d12c403030f1d481c401838e01906b878e1ad1cd13180580a41d6001c01a3c31d386ac73206f1c98eb07383b2,
0x435c3c70d68e6898c02c0520eb07863a70d58e640de3931d60e7076439f1de0e9077c3a53c38e48f763960bd8e5076239e1db8e847743a31d70e7400071e004091c2843c016f95547923180dd042c7a441c0bb884434210d0f5041878452b0a9109c17832303b923c3aa5920400d581ee45a0c111280b61091e28c4c77037b,
0x4b1416218d01a090c04b1c100c497401f12281a8aa007c18a00b847e2e6120888cac422419302c02ec0020ba80f42de0780b980849000251be004496800b0b880bc92403603500000da3ab0020ef82f200e13e0ef05620103a9801071601c261806c71202226080686fe03025b80cc6f203a258806061e3a9038803071c032,
0x498601b26300b01483ac1878ea42f63940378e4cf0e3923dd8e583563991e18e9c77c3a51de0e9076439f1d88e7875839c0001c780102471d000282763a009e8ee827e3b20848f146263b80a08ed807000901e8ec006e39700380340760060a280206f607a259805070e19b25f82806900352c201286b414b2cb099069c06b,
0x427a0aa09d860000014409f050028444c1d4892407811c22607c02843c018a00b82ec0020b880bc2de0781a400d42ea03d0b980849240362c2012890002503500000da3ab0020ef82f200e13e0ef071c0321c580707120221bf80c06f80111bc80e80e200c158804035c3c70d68e68ea6004258806096800b25b80cc98201a,
0x47323c31d38000e3c0081d4802827a08509d836888c0f21a1851cafe25503600000d604a2c280d46922492260ea44f83bc1be00446ee07903880305620100d70f1c2862820a081d427e0740d6847c28a0083a980104863d0257814c96800b0520eb048a3c80378e4cf763960d58e6476239e1d50e6c00071e12300f475600a,
0x41242b1008160c7441ae1e386b43383461228d6c674038004800800e0371c5001471220c016882c4e820f1c584180062111e0843424410b090842424045f15004e877a14308d958c44654e046890007823f1d680f47562451e4091c740007006843c00221300780ec00c2490101d4c0082431e813180580a41d61eec72c1ab,
0x40a64b4005829075830e01500207524131df843c00223f1d69d4c00806f1c986ac7327bb1cb0ec473c3aa1cd8000e3c03c1230e887680370ac8d5c41235509d0d3832e34b1020d1c11475300212cc0284b701992e803e4c100d130c0360a41d60ef874a3bc1d20edc7423b21cf8eb873a00038f05088944520d68e8077827d,
0x47423b11cf0ea873600038f00f00d63a000001ac04a06d0af920405c47a05785d819e27b0d495fc12227c1de0df002237703c81c40182b10080abc0ca1ae1e386b47403150a7106024c1060018d0c77210d091042c242109090114c15844b06d911c1b413a1de850c23624001e152c75c2451e400ec00c249010090c7a04af,
0x40f034801a85d407a17301096282c4596132124806c584025120004a03b003051401054a10c0c380540081d4904c77e10f000850c23837703c92bc0a637c00892d001638201892e803e38e019131805817900709f07782b10081d4c00807100606b878e1ad1cd09187440a41d605ec7281ab1cc9e1c7247bb1cb0f0c74e3b7,
0x47120221bf80c06ee07903880305620100d70f1c35a39a1230e88ea6004257814c96e033260806898601b0520eb061c02a0040ea48263bf08780042f63940378e4cf0e3923dd8e583563991df0e947783a41d90e7c75439b0001c780783ad0a38d0865457f1a000e001247a05780dc72e1760010d380d635a0a585c405e16f,
0x4e3c39600005dc75236a38f0e580002471d10da4e3c396000050c74001d38f0e580000061cd0ec048a143120885847e2152a508602860d11230eac0783ad18700a80103a92098efc21e0010001c7872c0020b783842e60890bb82bc2ea0550b8817091a09e24183f88f615f24782040d80000358e802f200e13e0ef071601c,
0x414a3af050832813e2692e888e4b940b82db824c3583c715900641463981e18e9c75c39d0d58e64f0e3920000de871e3940d70eb475a14104300002884471d8002827e12909e82142760da0a18e800001440a0111c75a3c81238e880002451cd08f400c39a0000c8075831d0030e6800031a1cb0dace3c39600009ec7561dc,
0x42e83b2005050c7400000a2050027c13c09d0e6000a0a31cc00001480a004f0e4c00006f1c980000d40700360e8c00a09f06382841885c307616f80c23871a60e082c64870c512285660a31cc0ee87463b71d080002ea2b305201c475a00c0520f1835c3ad1ca89a071c2651bd89688fc2a524980bc0004990b881c475e005,
0x473c00025a828473a0141d70e740004b30528ee80a83ae1ce800096409f1ce006075839c00012c414a3b80808eb07380002580284b683b60220eb0738000258027c73609f1d50e6c0004ae05096c87560121d50e6c0004ae04f8e5407027f1ca89ec75600013909d84e827c13c0e5000417b1ca05dc7520000bc05c02dc172,
0x40004c30528e900343bc1d200009820a51e10d5c7783a400002849805c41d0807c76e3a100012e814a3c10620edc7420002df82847800371db8e840004bb0508e7c0663b21cf800096e0a51df89ac76439f00016e81424b61df041076439f00012d813e39e0058ec473c00025a029477a0581d88e780005b90508ef00563b1,
0x400017503809e479427b3c38e480002770ba8f246ee7871c900004ea1751e409e8f0e39200009cc2ea3aa0418f247540002e882847501691e28ea00005cd0508e9c0583c31d3800098c0a51e283287863a7000172c1423c40388f0c74e000263828474c26c1e08e980005c90508f0c0683c11d3000098a0a11d2806c77c3a5,
0x43580a41e58f2c6403ac00005e06f037e1c501b47103b71db85dc7520001bb0e507181781c816747340751228e6800003d0a08e480327871c900005641ae1e88038f0e39200009f40e01791e80a00f0e39200009e42f23cf13f9e1c72400013b85e479c27e3c38e480002750bc8f343c47871c900004e61791e60de0f0e392,
0x488e3b00a280200007520d6827c7403b40a18e800007521a30d586a834a22500d872e3970a18e800001441a48d3c6b60371d48ecc2ee3a90000d2069c27d1ca01a86b037c1cb0ec46343960000e504f83820368eb07763201d60000ea40a51a40e8875c2471d1000049054b1cc8f1c35639900006b035c3d21eb06ac732000,
0x472c3961ca80906b20481a7811c6fa0281a4809cba23a82628e9497639f2dc8ef096a39d0500e4c13e3a01590f443583cb0d78f18ea60a100009f40d40a41ca8e6027e06609e816c2760a90a08e4889e0f522582f889209801e0ee469407b1a301006880391a1007896c39e2590e7096039b2570e540760062a58e64492020,
0x476e1791e801b074638b00e0e2404437f0180de407407100606b87a41ad1cb130c7484c11e112dc77e4b11dc029072a75305080004fa06a1cb826489439701c002406e3a91ad06706ae2091aa84e869c1971a5881068e08a01e847c0760060a280209663ba25b8efc9743c12608f089863a42630f146903a20001d4814a1ad,
0x409c03b003152c732249010111c76014500401a872e2b21e886bc78c35b02f131c74c0a01c9827c74075305086b07960a51ca80004fa1711cd8ec82e202f0b7819c2ea03d0b98084924036243012c9000250bc8f4071c0321c100c46f8011038803035c3d20d68e5898c3c525d0f049683bd3a982840d439700009f414a395,
0x4a96399124808088e3b00a280200d43971590f4435e3c61ad817898e3a60500e4c13e3a03a982843583cb0528e5400027d0ba8e7073013d03b04fc0cc13b05491781801411c9113c1ea44904c00f077234a03d8d1007234200f12d877c4b01db12b87565bb05b96d40ac5b30118dfc2c237907c8ddc09248315411f43f847b,
0x401006a1cb8ac87a21af1e30d3c08e4bb1cf8d6c0bc4c71d3028072609f1d01d4c1421ac1e5829472a00013e85bc73c39809e81d827e06609d82a48bc0c00a08e4889e0f522482600783b91a501ec6880391a1007896c3be2580ed895c3ab2dd82dcb6a0562d9808c6fe1611bc83e46ee0492418aa48fa1fd23d8118076006,
0x47784b51ce828072609f1d00ac87a21ac1e586bc78c0a51ca81a872e4471d8152c732249010051401003b0031d4c14200013e8e7c73013d03b04ec15813f0331178180452037850472444f07a80f077234a03d8d0803c4b61df12b87565bb05b96cc04637f0b08ddc09248315391ec08a03b003152c732249010111c760145,
0x40c80000d681ac2f02791ca8e504f23ca13b8f244ea3c81398ea84fa39f00001c02ea3921cc04f40ec13f05584ec1be45e06011300dc1411c9116466a03c1dc8d5059434200f13007424ae1d5971461c5b30118e2469a377024923456a47b02785c876416f1cf05d47381711cd85e476a35b02f0df4050349013931c74c5b9,
0x478c0a51cb1d4c0c80000d681ac2f02731cc0e686ee0432ce06d4afe07e1c681b0b923c31c88188b9a3a71ca8090ba23a80500e4c13e3a01590f4435e3c60528e58ea606400006b40d617813b8e5c734377021967036c57f03f8e340d85c91e18e440c45cd1d38e540485d11d4028072609f1d00ac87a21af1e3029472c753,
0x479827d1cf80002f23951cd0ddc08659c0da15fc0fa2741ca09cc7302771cb89e472a38d0361724786391031173474e39501217447500a01c9827c7402b21e886bc78c0a51cb1d4c0c827d1cf800035a06b0bc0e64734377021967036657f0480e340d85c91e18e440c45cd1d38e540485d11d4028072609f1d00ac87a21af,
0x40001ae1cb0f2c35a39300002907283943a981900001ad1c98ec82e60210b781e02ea3ad0b88ebc9000fd24c0d589242650380e8c0d63990368eb072a0241c782e07060611be80a05643d12e88ea0b963c42df8f00b723bc0d78f181403930528e5813e3a013e8e7c2f23950001d4835a3941ca09e479e2771e709d479a273,
0x473003025b8e6035c3960000dfc72e01125a0e5c35c3960000df072603a2588e4c35c3960000de472800c0520e5035c39600001c473a3c50520e500004c61ce0e90148394000130c7363c20520e500004c11cd0f0414839400012e87323bf0520e500004b71cc0ef414839400012d072e3b80520e500004b11c98f4835a393,
0x40004921cb812c7043980350e500004861c980946f83930350e500004801c90e8c0e239d0368e4800006a1ca0edc2f23951bc8e506fe3971c58e6871239900001b47243920388e740001751cb00c898c39c0d70e5800038e1cd807098639b0d70e5800038b1cd008898239a0d70e580003891cc80c49743990d70e58000382,
0x11d905e472a1751cb05cc7281711c985bc7240001cb80bc92439700005c47260672430e4c00016f1c9008490039200005cc7280361c70e6c0d4394]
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
    (rowVec 5 4) (rowVec 5 12) (by decide) (by decide)
    (rowVec 4 3) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 2) (rowVec 6 6) (by decide) (by decide)
    (rowVec 5 3) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨1, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 12) (rowVec 7 14) (by decide) (by decide)
    (rowVec 6 3) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [5, 6], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.and [7, 8], Gate.mk GateOp.or [2, 10], Gate.mk GateOp.or [0, 9], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_97363__k8

theorem PEqualNP.Outside.V_meta_97363__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685497307859241782356010876467617631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685497307859241782356010876467617631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_97363__k8.upper, PEqualNP.Outside.V_meta_97363__k8.lower_0⟩
