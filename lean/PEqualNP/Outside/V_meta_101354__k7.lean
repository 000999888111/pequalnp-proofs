import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_101354__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282365732516025472708382285526728704 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18445899635893993472 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4278123520 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (61120 : ℕ).testBit (tableIndex x)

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

def F : List (List ℕ) := enc2 4 3 (rowFun 4 fn3) rows

def c_Kw_0 : List Nat := [
0x4000000000000000000000001400700000000000000000000000000000007000000000df03f800000000006f0000000000000000000007e00000001ba00006e00001b60000000368000000000000000000000000001b20d800000000000d7000000000000003e835800000000000001aa04f0080074002008001800800e00a,
0x40a80eb029800000000000003a80000000000000000000000000000001e00003a4000086029014410a000000000000008400003a00000000000000076000000000000000000000001060e7000000000000000000e8000000073039410408104000e400000000003901c60e2070800000000000000000000000000000000000,
0x407a0000000000000000000000000001f077800000008d00000000000ee02a8050000000000023000000004583b41d808a044822010e00000000000000000000000000000000000000000000000000000000000000000000000000000000001e00000000000000000000000000000000000000000000000000000000000000,
0x400000000000000000000000000000000000000000000000000000ac000000000000000007c00001ee00c00003d81ea00000000000000400000248000000000000012200007a024000000000000000000f3000023c0160f200000001e2000000000007e0000000000000000000000000003e078000011c0000000000000000,
0x400009300000000000000000000000000000040400000002b8000000000000040000000007f800000000000000000000fe00000000000fd00000001f800007d83e8000000000000000000007c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044000000,
0x400000004c00000000000000000000109000000000000000000000000000000000000000000025c000000000000000000004b0104210107083025400010500000000000000820000000000000000000000000000000000000000000000000000040c0000000000000000000000000000000000000000000000000250204000,
0x400005808c846022e000000000000000008b000022a114089844800000000000000000000000000000000000000000000000004440000990000000000000000000000000000000000000000000000220000000000000010f0000438000000000043400010c0000000000000000000000000000000000000000858428000000,
0x4000124000048c244000000016c0000000000000000000000000024205a0000480000000000000000009e00b000013a11f000000013800001000000000000000000000000000011023c11d000000000000000000000b20000000000000000000000000004308e046c000000000000000000000a810813609a000000000011a,
0x4000000000000025600000004a825200004f84a00001270110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000170000000000000000000000000000000000000000000000000000000000024c0000000000000000000000024a021,
0x40000000000000000000000000026e000000000026c000000000014605c00004d40000000510000000000000028400000000000000000000000000268000000000000000000001142660000990000000131098000000000000000000000000978000000000000000000000000004b81400000000000000000000000025a12c,
0x4000000030000000000009d8000000000054817c00000000002a027400005382980bc000052800000005d0118000000000000000014800000004e40000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000270000000000000000000000000000000000000000000,
0x42880000000000000000000000000000000000000000000000000000000000050c000142000000028200005900002800b1000000000000005804fc00000000002bc00000000000000c6000000000015c13e00000000000ad00002b015600000000000000aa031000000000009e800000000009e01840000000000000000000,
0x400014a000000016c04805a800000000000000000000000a4819c000000000052000000005a011c0cc0000000000026000000009408c147000000000000d01200000ca146000000000000000000000001450000000000000000000000000000000000000000000000000000000000000000000000000000000000000166064,
0x4000000000000000000000000000000000a681b004e0000000000000000000000000000000000000000000000530000000000000017a0bc0000000176000000000004c00f00000000000000a5812417400000001ac000000000000000000003502e40d200000001a0000000000006401c000000000000000005c02dc000000,
0x40000000000000000152000000000000000001b800000000000001820000000000000151000000000002f036800000002e0000540000000000000018000000000b429e00000000000000bf00000000580be000000005601a01500a405014e00000000000000000000000000000000000000000000000000000000000000000,
0x40001650b2058c2c40c7063031418807503a01cc0960c3039058400000000000000000000b0057c2bc15d03881c00de035000057006815b002012800015a019830803815900000000641580ab855800000001880c000c009000000003615500005500000000000000000000000000000000000000002a60000000000000000,
0x40000d20000000000000000000000000000000000000000000000000000000000000000003d800000000000000dc00016d03d0130000000068834019e079000000019c07801b00482d80000000000000000000000000a077066833019616b03b00000000000b500002d216806500002ce0c90b303200000000000000000000,
0x103e01381a8000000000000000000000002e000000000000000000000000000000000000000004d0698000000000000000000000000005bc0000000b700000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x40005ad0fb07e00d017100004d41121330b604c40f212f0258e1801806c000819c03045b08f07f009c13901988042b613700187fc2b42ca03604ec036203060977c06206b0118afc0324be01392ec05025a010801803457a01912f405228c01100e00604c101712d40564b301512e405a4b70160000b5a1f60fc01a03f4170,
0x405228c01100e00604c101712d40564b301512e405a4b70160000b5a0690b8000026608809881e425e04b1c300300d8001033809426a16823084883f417009c80cc26e00316801b427601b2ef80c40d602315f806497c02725d80a04b40210030068af403225e80a451802201c00c098202e25a80ac96602a25c80b496e02c,
0x497602812d008400c01a2bd00c897a029146008807003003485c098202e25a80ac96602a25c80b496e02c00016b43ec17200004d412213304684c411812f0458e5c09038f0238e2c08c38902284e40661370018b0417a2c305f0b1c17e2cf06004ec0365df01881ac0462bf00c92f804e4bb014096804200600d15e80644bd,
0x427601b2ef80c40d602316501b057e01925f009c97602812d008497a02909b800c00c01a14600882720332bd00c807003025b80b097202d25980a896a02b26080b80005ad0b88000262087097812c70c00c03600040ce02509a859c26616623084843f017109c80cc26e00316801b427601b2ef80c40d602315f806497c027,
0x40002c10bd006497c1750000afc2f20c12ef85d00002030bc006cbbe17400004ec2ee1582ef85d000006b0bb0550bbe17400012f82ea1592d685c40005df0ba055cb5a171000073c2e61562d685c40001070b90554b5a17100000e42e000c1c382180d800109700000ce01809a83242660c8098831c8b609b0fb05c80d2170,
0x459417f16085e8bbe17400007dc2ea15325f05d40002dc0c2854897c1750000b5c30815125f05d40002d20c181b497c1750000b403040c025f05d40002cf0c0854097c1750000b3030006c25f05d40002ca0bf853c97c1750000b242fc0bf25f05d40002c70be853897c1750000b142f80be25f05d40002c30bd82f497c175,
0x42f2000099862000206700701a408c06d03c8e641e838a04601ac2ec2d00c10b0c2f60000fc04c430e00103380340d2045036812c7260f01c4022c0d617616505fc58217a0fb85d400012f0c3003070e086036000425c00003380600d202409c85a826e16909a83242660c8098831c8b609b228046457e17903585d8276177,
0x400e105063040c0e810102503fc0e25ad0b8841c2e4000147871431600f0e684543961140e4844c38e1120e2844439e17300009e487418a00081a409006700681b40183960488e4c1e238704481ac2ec2cf0c08b282fe2bf0bc800026a189000819c01c06902381b401839907a8e3811a38704401ac2ec2d00c10b1c2fa2bf,
0x40181f80c38e1c10e5df0ba0afc2f2000098863815a3600740a6002a26600504d800045a00c0e4801a139002019800206d0c604ec2ee1330c404bc30c1350c48b282fe5df0ba01ac2ec00010084140761fe03404c031a00009c81e826e03609d85dc266188097861826a18900000ec3fc130036863014e03a0b00d580700fc,
0x438c1c408200ec31a18f01d0590b5a17100007344021050c386343fe09903480908a001414704e46ae0e412e861c58217a098863800020108280ec31e05409b000071204509c80100d018d03686303fe09a228810451e0a71ab03942761770988638266188097861826a18916085e8bbe174000080420a03b12e861c2ca06d,
0x419a04f06580d467401700400240060a200284b01a215e06781c07fa1011f703f000e008069801400057a13689784e41920ca864002e33b01b80200120ca001000c08800509483442ba0cf03783340683f702b0fb01f2007004034c00a0002bd09704ce2720c9863c00e103068040419e0ff06703f40f01070b900003941c8,
0x419e0cd06681dc19603519604c401000900282840060441fd02487ee1000cc007032e1910ca864032618f00380201a60050cd80bc00057a12e099c4da26412f09884d42720c9000819e0dd06681dc19603519904d0010009001828800a12e068857c7fa0931f903f800e008069801400057a13689884d41920ca065c322002,
0x459217e168060859417f03585d80001cd10089700d01fe01b916426e196021915c16829409d8e3807a4240840b1c2fa0000e6880406e137033898c32a05a22f82e45380af1cb00fc85810c16786040001cd10080dc26e067135865002c2a4059119c04c4340880e780202d70c2000039a20101b84dc0ce2730c980081a20da,
0x400c03505207fc13228e02081a404835e0738d8803a41f0200b303005df0ba04ec2ee1310c704cc31012f0c304d43120390b80b042f40000e688040740fd12e114432e04214802a08a6065210025871401e12f06484c619513586504e619313280f84d800b13300287220b61cc003872400d03300040da0362bd812458617b,
0x439a25c01d00dc8a2199003840c10210104003fc0fe35605300d800c0fd0cb80d414845000a0a381da03b03d0e2002406c002041430e20002707fc0ec1fd06607ec1961f9065107c0801070b900e42e02c10bd177c2e82030bc07dc2ea0000e689702721980350e5012006c00204e00001370cb116003e29a0310a580c2036,
0x472400d22c86580cc00103482ccaf604910000443fe075036804871201309b000027219816185ec5a018216505fc0d617609a862425e186099862026218e09d85dcbbe17416085e8b5a17100007344b8037229865c00e10304084041000ff03f8d5814c0fd0cb8a3808241f020041430e20000884e43301070b916b42e2000,
0x44b803a01b866c32c06905a916003e4560218a580c22940300d7810635c01d08000221ff03a81b402438900984d80001390cc0b1c2fa1350c484bc30c1330c404c431c13b0bb977c2e82c10bd16b42e20000e6897006e1010cd025c4c819221382a44be01e136002c4cc00a14b807c71606513186544d6194139864c73000e,
0x40cc00103485288bc05a14e04f86c80e9081001c20219a07f80e44be0961ac81788420a814881088a619707e80e06ae05d14780508a21992bd812420a18710000443fe075036804871201309b0000272198168060859417f03585d859e18108385c826a189097861826618809886382761772ef85d058217a2d685c40001cd,
0x40002d00c104d431212f0c304cc3101310c704ec2ee5ad0b8800039a13801a81a44d819400384041d40ff029040c10a0fd0420d981603600550a7804029800a918004a45a00c041c2e42d00c10b282fe000100841006a0670c9825c84e0a913206484d800b133002852e01f13186544d6194139864c73000e1c900348b2196,
0x407c26301e897c03c39f0358e5c09039105b8e3c08e38b02301a00020670c995ec0921050c3880002206d0090e2402613600004e43302ca0bf8b5c3082cf0c08b242fc2c70be8b0c2f606b0bb0b042f41350c484bc30c1330c404c431c13b0bb96b42e20000e6897006a195010118017429f09f8e6401642f0870800022136,
0x40a610102883fc0a03670a08d8415a29e0100a6002a460012916803006600081a40c844e02b8a300b83550ca03f40f01070b90b403042ca0bf81ac2ec2bf0bc800038820108201b0076196003840c1c610107103fc1c21070b900002080fc1aa865002a45a0338a6415639300510a42142670c909b032827300809ac07e265,
0x46aa19802a0e2408a13600001a00021390020b042f413b0bb84c431c1330c404bc30c1350c481ac2ec5df0ba00004ba20103301b032a00601b866c07619601a86540da0121c4804c20a18709b000040001109c866038a09420f8100b5a17109a862425e186099862026218e09d85dc58217a01c85c00001cd12e065c00e103,
0x43340541c4851826c0000330004272004034809058217a09d85dc26218e099862025e18609a86240d61762ef85d000025d10091440d819908b89681d61fe01b04d8000139045113c23028d0518e1801806c0ca819c3263550cc04ec2ee1310c704cc31012f0c304d43122bf0bc80004ba20108200d432819407e8380000104,
0x420e17209d85dc26218e099862025e18609a86245a0182166060059417f00007344020370cd801c20605307e807420205107f81406ce0b11b181886c20ac14f849053612014c82748c212322e847c8b609c13683d84d20f313382383fc0361c981a072a06a1cc82ec20e172168060859818016505fc00020108200dc0da137,
0x400c0370cd80d43283550cc041430e1c7082872420c1cb083907812a25c0cb8b3030006b0bb04c431c2bf0bc841c2e40390b8000039a2010ce001c20605307e807420205107f81406ce0b11b181886c20ac14f83dc53609014c83c827000009b86687320bb1ca81a872606803606648a0014147029483c09512e065c20a187,
0x46c60ae0e2065820e1722d685c440018700001b053610401d85e03382000c3800039a17502707fc0ec1fd06607ec1961f906504e00222030bc07dc2ea5df0ba16b42e2000100061c0d206600091740b206d0c60a6c15c06903207fc22c36200e896c20844e02b83f000e41d0818a300b8103068040419e0ff067071031a03a,
0x42fe00009b89740ce10401d07101fe197004800c26400504f8cbc1b632806b800000c267130002019619600103340ee0cb01a80001a40ce06806483280090c6805c6760370040024194002001811000a12d06680d07ee0561f803f400e008069801400057a13383381a0260139064c31800707e807420607408081281fe071,
0x416443404c098407825f00f072801e38d0330e2c0ca1c908691500b045202110b828029202f8a400bc0d1026833c0981c70610d9c0a435a0410d60072007004034c00a57b001899801439200689b00163980070a7804046001280d800c0350ca0b5c3082000c387342ea1cf0b98b142f82c30bd96b42e20390b80b403042ca,
0x40de0cd01a0fdc0ac3f407f801c0100d30028000af426706809904e41930c6863419e0cd004002400a0a100182787f40921f683ec33001c0cb864400e008069801433602f00015e84ba26d06809884d41940c90630012005095800c24e32606b0c940f80cc001032c32c0090c686543201930c609cc02039f013119802c2a4,
0x46b803a00380201a60052bd800c4cc00a1c900344d800b1cc003806c00601a865059e181100061c5ae18416485f858e17d0e685d439e1732d685c4072170168060859417f00004dc4ba06708200e83881010c8800819a04f06580d467401700003481a02720c9033801219000b8cec06e008004832800400302200142600cf,
0x426218e09d85dcbbe17400001b04ba1040c6036419400219684bc19a06e0020024012190001827819e0701f683e832818c0c986344d603f1cb82e48bc05a13980404ca03e13180f45380af1cf80987220b61c782d085810b23300588b001f22b010c39400f152018c52c06114a01801a207b0e481cc38e0721b600ec6bc083,
0x43961630e4858838e1610e2831839a1750e785ccb5a171000041431a00f0e583143920c40e3830c20400708086441fe19707e80e038a0941ab817483e0a501b001807617801a865026c00009c801051e014228866453405922e01a40cc1950e685d439e1732d685c420e17201c85c0400187166060026a1890978618266188,
0x41cc33003e83280040cd068833c1a40d1069834c00a57b00184d80001390020b142f82cc0c00b282fe06b0bb0b042f42000c384d431212f0c304cc3101310c704ec2ee5df0ba07342ea1050c680000d80fd01b865c01e1cb06287241881c706187140e81cd0ba873c2e65ad0b880000741030ca866020a18d0000d5432200f,
0x400e0080698014af600309b000027200416505fc58a17c15f85e440018703585d820a18d01c85c039a17508385c826a189097861826618809886382761772ef85d000006c08003f80741980cb002414026101e09a011e2660050e340cc39405c0e4801a06600081a404845402c114002829202f8a380ba0070040d5807035a,
0x400006c1378020196178000819c0d206903211740b244e02b8a6c2f028c02e01ac2ec2cc0c00afc2f22000c3841431a3550c880000d803b0ca865801212613300284c203c12d83b07240671c6852070e14522d80540d000114c82a80ce19301a001806e1971918350194002068834c19e0d206683446c208407e001c206195,
0x42ea1350c484bc30c1330c404c431c13b0bb880030e5df0ba0b483060390b80b0c2f61cf0b996b42e22ca0bf8b242fc2d70c20b3c3022c70be8b4030400003603fc0d20080cb002400613600284a066e0df192035400e0082bd800c26c00009c80104ba18c082863426a18909786182661880988638276177100061cbbe174,
0x42964630928a84284431087872001e1cb08490a015629800a91680ce393005099c32426c0058e601744610100a7c160367029098c07a38f02389ac07e397024097c03c38b02309cc02039f035899407c39105b897431857b00187140e21c706100d000c03702f0a440844530598d6007203b0ca84d8000139002041431a1cd,
0x467617e068813419e04c0698014af600309b000027200416606000d617616b861026a18909786182661880988638276177100061cbbe1740e685d420a18d00001b01fe0090c0800819a04f06580dc0000d2067034067617e00e06642dc1970b686540dc19301a03300040cb0bc034c00a19b017833c0980d102689b80aa39a,
0x40020690cb00243020d1026833c09835a041001c0100d300295ec00613600004e400803b0ca8b142f82000c380e42e01050c68b483062d00c101ac2ec1cd0ba84d431212f0c304cc3101310c704ec2ee5df0ba00000d80ff0bf023c4d20a01ca02e066007d033000419400203481ac19a07c1cf004064812a139005c4ba18c,
0x41fe17e01d865466a07e0c980d032a06e2bd800c26c00009c80105ae184100061c07217008286345a018209a862425e186099862026218e09d85dcbbe17400001b00100cd03385f013e004004898407800302d8e340cc33503f0ca01b045402c033000429202f832c2f003600309b80aa26c00580d432639a05e0e6001c066,
0x429845705a8d7007436c01d90d01301ca00787240e61c5025071c0e41000cc03fc2fc03b0ca80e42e02000c38b5c3082c70be873c2e61cd0ba96b42e200003601a430010220184dc33001c139804032e0931cf80987f81352330058008009152018c00605b01b00184d800b01a864c73000e003802033602f1b600ec200198,
0x40e01930378cd41bc007004066c05e57b001872801e1c903987140941c703904003300ff0bf00ec32a26c0058e6001c06600081a430013600004e40081050c687342ea1350c484bc30c1330c404c431c13b0bb880030e5df0ba0b4030406b0bb073c2e65ad0b880000d8008067860400c0350a180dc0c02a500b0a54086467,
0x4266188097861826a1892ef85d000006c0b98008196178067860419a17c06980141a207b08006601fe17e01d8654af600313701547340bc03300040d218009b000027200409a862425e186099862026218e09d85dc4001872ef85d05a418303585d839a175082863400006c00405c42de004004866003800302d865c2b8195,
0x40003880bb003057e17903605cc0003860b8864019e0dc0c9863c65e13300405c44e60101cf80988cc016152018c06c006133002806a1931c900340cc00103486001a207b1b600ec20019807f85f807619512e86301a60052bd800c26c00009c80105ae184100061c072170082863459417f03585d839a17509d85dc26218e,
0x4af416b15583e051808a01d81e83fe07609c00000721701aa864439a175082863474a17b1c305c40d81732ef85d02761770988638266188097861826a18900004d82f814d16e06140d81730000e942f606816505fc0d81730000e4c2f414916385f40d81730000e382f214716185ec0d81730000e282f001216085e80d8173,
0x440018712e05cc0000350bc82684b81730ff05c40004500bc023872617a09b05f00002670bb83bc71c17909b05f00002620bb03b871417809b05f000025e0ba804c71017609b05f000025c0b9866840018708286340d817309b05f00000370ba00d80d817309b05f00001fe0b8862887614413c04e006c006003006806a0a3,
0x40003590b8862c51c17100007142ea09d100061c8b61760000a642e811d100061c8ac1750000a502e611b100061c8a41730000a402e000601b85d007217001a85e400003a0bb810440018722805e000028e0b882703fc17113385dc00045b0bb04703fc17113105d80004560ba84683fc17112f05d40004520b9865020a18d,
0x400e1070b903fc2ea1050c6840c2e01010b883f42e80000b982146c0173000040c2e003a1ae85c00001010b880e46b217100003fc2ea07801d05dc38a17500003f42e813d01d05dc5321740000d802e613c01d05dc5281730000d742e013a01d05dc520170]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn2 fn3
    (by decide)
    (rowVec 5 8) (rowVec 5 10) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 6) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 18) (rowVec 6 19) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 10) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 36) (rowVec 7 37) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 19) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [1, 6], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.and [2, 8], Gate.mk GateOp.or [3, 9], Gate.mk GateOp.or [4, 10], Gate.mk GateOp.or [5, 6], Gate.mk GateOp.and [11, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_101354__k7

theorem PEqualNP.Outside.V_meta_101354__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516025472708382285526728704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516025472708382285526728704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101354__k7.upper, PEqualNP.Outside.V_meta_101354__k7.lower_0⟩
