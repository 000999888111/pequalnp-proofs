import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_75654__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 6 → Bool) : Bool := (17215835209785330888 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 5 → Bool) : Bool := (3941133000 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 4 → Bool) : Bool := (59592 : ℕ).testBit (tableIndex x)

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
0x44e00000c005fc4de1e300009b800000000000004da0000bf078800000000000002fa0000f080004d8000000000000000000000004d626a000029000026906100001d200013407804ce1df000050c2f811208889982840e80a08500000000000000022000013285ec27e0c10ef005c038014006801400c009004001c050002,
0x40fa000000000000000013f8000000000000000000000000000004fc0000f504504fa07c00000004f80000a489ec052000000000000007b13d000000000013c852014a14706180004f01e913b89d80f41e800000004ea274139879c082000000060828c14508983a80002720f30794302000000000000000000009c43c8144,
0x40560640c5000000000006406243e81f30150a1800000000006203e428500000000fc0000f8831c3e004b06303ac18a0c400007bc0001ee0c3852822a00000000005080000000000000283000061830a0420f680000002820c202980000000000000000183140800000000000000003d8000140000000000000007ac000000,
0x40000000000a3831a18c0fc8000000000000000029628d0778a3019428b00000000001f8000045c000000077000000000000007dc1da00000000000000000000000000000000000000000000000005140c908b062c00004c00000000000a900007d815028904680000000000fa8a2050e0650000000000000000029c1d802c,
0x400029402a000001c0ae056800000000000002b00fe2930088a480000000fe0000000000066014c0000ab00000000000000fd800000004306582a80d209001a80d0076026000053000008f1488000000000000000000000000000000000000000a400000f114784640d004d03380400cc00000000002301fa0780238000000,
0x400014d0350a642340000000000530000000000000008000000b40000000000000000000000033452e000000000040200000000000000000000000000000000000000000000000001e80000c7815400005b00000000000f3000000031c044100004c00000000000003fe00000002bc1e42960ff0a540001fd0000000000091,
0x4000000000065832a2a00000a7c40a29e0580a7400029c00000003280000c9864832220400002040001900678a6c29c0000000000000000000000000000000000000000000000000000203000080808a00000600000000ce00000000000000490000030000000000000000000003d800029a07a800005c0000000000000000,
0x423e20c157854423c2ae000066055a2ac0000aac554000000082c55211d1540a9c0002a61528a905460000000000000000000000000020a00000001ee15000000000002a2000000000000008e000032e000000053c0000001048000000000000000000000000000000000001040000000207000000012600008d8000542206,
0x40002bd0588af041c15200000002440000680834000000000000033c2bb0000ae800000015c800057000015b80000002b60000674000000000000000000015a80000000000000000000000000000000000015a06703362b31590ac40000f900000001280000cd0000000000000048400000000000001f01990900ac0000000,
0x4000000167820c42e1580ab800059c06c000011859a1a700000002ac00016600002aa21610a8b2c5941a60000b24000214041000034a06b059000000000009185504262c81638b182a62c500003445881a416180000002c20d180005822120000b003441a10d0067c0002bf000084442020f15f00000000000000000000000,
0x45b800000005742b815b0ad00000002db000000000000000000000002da03700001f800000001700000000368b641f600010e000000000000000005b000016b80005ac00000000001a42d510d88680002d41698b480000fa0000864000159000000000000016880005a000010c000000000000000000000000000000000000,
0x444803c00006ac00000000000000002e600000644460fe000000000000000000000000000378b9444400000000000002e4000000000022100e80003540000000b8c5c400000000000ac1a91100b845c0000000000043e000000011c00021e000000000000000000005be00002e80005bc21d0000b741aa0d406983f40001a8,
0x40001ae0090ba416600000006b4358124113800005e0001130000000000000000000000000000001ac0000000000000000000000000000001e8ba044a0000000000000000000000000004e0000000000000000000000000000000002bc00000000000000001738000000000000000000000000000000000000000000000000,
0x43661280000bd400000005a02585e80000000bcc45a2f20000bc45e000000000001b022c17780000002ee17686c824e22b09300000000d70d880005d82eb115000000000011486c0000000000000003c1af02b8000000000092808400000004a8000450000000000000000000000000002ea00000000000000000000000000,
0x40000000000000000000000000036a302180800000000000008c436800018000000000b50948bfc0002fe17e800000000017e000000000000000005f600000003fc2c00000000be800000000000002be23017c800000022f17c00000000000000000000000000000000000000000000000000000bdc45c00017b0000000000,
0x4000000000000000012d187000037623900000003740db18688e0000000043013c1b400000008dc46c00000005881b230c000000020430b18506e461230800002142c21b80db800060e10108008d436c00018308d0000000119816060a0000000000258304181800000000009582d800000011900001080000950000000000,
0x43840500b28c680000000e08c642c80000000c600000000000000000000000000047a317000058c3801bf000037410e31618a80000000b706e06f80000000de800000031411e000000023b0000c4c00000000008e80e0312000000000000000000006220970de0000000000188000000030f00000000000000000000000000,
0x400000000009282d2249000092000000000000000000000000000000247123000048a322122000006e0361218c8400000004481c80e20001210904000000000072420a12e19009001101c800005a063e10400000c00341c70b38000000103024059847e1c6000000000000005c026038a31e0e2070c07c31d18e0c6c47c000,
0x41be09a03a00000000000078cb0000073030000000000006f00000000000e684c865632a1948000000000194000000000000000000701cc000026464e13100000880360000e5800000013005d017c00024f1270000000326000093400024c0b5892c64a00019205a80bc1ca1918000000000000000020c0b90978000000000,
0x40000000000000000000084818414000000000001c200000004cc3a00000000000000000000000000000000000000000bb000000039e000000000009203f00005b400000004f80e8062000000000013c00000002742101ce000000007200000005b0000000000007c02a00004e0000000107011826c0000000000380000000,
0x40000000000000674339000000000033819b8cd80000000000cd466800000000006662501990cc466032f0310000000000000000000007705e0000000000000000000000019700002de000000016800000000000c802c00000000000000a102001d8000000071800000032d00000000000e202c800026a00000004d02dc075,
0x40060331a48d204a200a000801000034709b0d1800034500000000000001a200000000000000000686000000000000034200000000000000000000682000000000000034000000000000000000cfc000000000000000033e00000000000000000000000000000000000033d00000000000000000cf0000000000000000033b,
0x421a10c08583984ba25c0eb896c3ac1d512d09644b035f000000000000000000006bc35d1ae0d6c3a81d305f05cc4ae0bd09c07481ca1d11ad000000000000000002e425612a89506b225312901e02e210a1ac05c06ae0511ab002c6aa354072009404e3531a904dc0483511a80d3c0000001a70d3469834b0000000694020,
0x40000a309e028811607904500006de13b0bc05dc21c13a0000db80000000000984000000130076c2ec36d12f8000000000000000000000000000000c61391b60dac6d43691b400006ce0000000d9800000000000000000000000d946c83630000d886c20001b00000000000000000000000000007682ea25e0ec85d03b0052,
0x4000000000000000000000004f8000000000000000000000000000000000000000000000000000000000000000006e80e700000000000000000000000000131000000037300000000000000000000000000060000000000000000000000000000000000372000000000037100000006e000000001281181dc09e82fc2f2000,
0x400000000000000000000000000000000000043c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x46ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001320dd44c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f41dd0000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x46ee0001d68df049e6281bb800075637b1a81eec6ec00015a8de869e7bb1bb00003623791a71eec6ec0000518de068a7bb1bb0000c50377197988865c30e0d7189466000609a8d086066271989c7804603a1280dd86386291279d4826c06e1a48ea86567861a8828869a61b199187466861f19b188466e62b19c8000f76376,
0x46ee0001e40e246866281bb800078c3881a118a06ee0001e20e1c6826281bb80007863861a018a06ee0001e00e1467e6281bb800077e38419f18a06ee0001de8e0c67a6281bb800077638219e18a06ee0001db0e046766281bb800076a38019d18a06ee0001d98dfc6706281bb800076037e19a98a06ee0001d78df4666628,
0x443c1af0b786b40a01ab0051c7804675209b0a9c6ee1b11bc8eac6f60a31bc0f1070e3af1be9eec6ec0003c38aa471400e25780941480070d1003013e04805083783523620d38d8034a35f2df8b94b682de0d785bc35a0500d58028e3c0233a904d875637b0518de03623791db0e0475a37c3dd8dd80007871538ddc688628,
0x476037e15a8de80007871c6003034e0330d281e03460892570038148007050827013e01e0d48d90b742e32dc8b8435e16f0d6814035600a38f008cea41361538ddc55238a0d88de475637b0518de076637f1d80df8f763760001e1c55638b00606940741a304492b801c0a4003827c0620a108306a46c61a71b097342465b6,
0x4f763763c38e300002b21c68d30f0e38c00009fc71634b3c38e3000017b1c50d28f0e38c00001bc6ee00c0d480d034e08a0d281e0346089257003814800705084c813e01e2e10b98b722e2156077455638b1548e2854e3771578d5435600a1588d5835a05038f008c5663570d785bcea41360d88de475637b0518de0776382,
0x42e827213a09d84f071f1bd00102ea0c50b983a82e20c40b7830c8f404f03500180da1cc2ce0de82ee0240bc8d4ce3c0230bd8e280de3770000ddc0e03943a98e3802c2790ae09dc2b62750ad09cc2b227d1aa09ec1c671e01189fc7160003a996706f41dd15884e055e36b1568da85563691548da054e3670d70db056a37a,
0x420c008001849021a253085894421217028b880c00e003087800000071e1878c4400820b1c8804c4222a51078a9041a2a31058a8800021229a0e4002c27d0ec89ec2e82730cf09d433e2770d009e434227f1c59e1c71800003815fc2f238f0ec89f002c17800209ec1c61770121e1c71827f1c585ec71400003805b82e0172,
0x42f638a0378ddc0003770380de46f637f1c38e50b3a394004042c3be1070ba84243b441b179002000200309204344aa5170c8801c00610f0000000e3c30f18b801041420c1078e4c0101090a0041c2ea417115002000200309204344a810b129145c320007001843c00000038f0c3c626004105083472422920a043c010001,
0x484622e004000400612428b86484200131078e4c41a3921058e4400a08329a0e4065a08e18f07d862c28718906206201f118701282ec0040bc8e3c426009087800000e00338f8de84f21a113b86804ea19f13986782ea0c50b983a82e20c40b7830c93232a245091c90423f23f07148f81c32bf07048f404f03500180da1cc,
0x48f61771c880180d6247036840c9161f6240029863e22e18a08ac8441e020c850821800808385d42121da085897c0e20491be824096a0381c3033097c0e0052018841619328c8a6c41a0af28d881041e20528f8a800de3773dd8dd856438d1dd8e0876037e00006bc21c2110bb802471e008086878020e175084876821625f,
0x420606b02792000c647b06201bc6ee0001bb81c06f81711cb00180da103035813c90018923d830c0de3770000ddc0e037c0b78e5402c27d0ec89ec2e827f1c59e1c71800003809c84e827613c05e472600808585e821213e083830082405608685c40080010048e3c006124187012800e0030878000a2e19200006bce3c211,
0x498a0e2052018800e0030878000a6839010980240de3773dd8dd856438d1e00e1476c3811d80df87903891dd8e0876637f1d78df475a37c0bd8e280001af1bb9c7842239900301b449806b027924031647b06281bc6ee0001bb81c07181751cc00180da243035813c90c18a23d83a80de3770000ddc0e03820b98e5c00c06d,
0x40040010028bec65a08e1928a3493213124889300d8006035813c21a17123d8e4401238f2960a842ec0040bc8e4c4e615913a85684ee15b13c8570b3a3941bc032c9600df1bd02ac96409b1bf02b896c09d1c3033097c0e01ca820099a0610b78e542e23961be824096a0380b98e5c7060f325d82e82ea398038812471a0f5,
0x46ee0000380de47041770838024736013107895441a254105894c4260090001c7842010d1cd000400612900480748601e420984f800e003002820ca68390109802400071e1870cb0212391000800c25200900e90c0300413060001c00600504194d07202130048000e3c30e196041c71e00808587942121e40838600862129,
0x46ee0701ca05dca6a1070018e4872400502b0c4831030e02511f838a47a02781a800c06d081920014c3141ce147053e5170c8001c00606f1bb80006ee0701bd8df02ee71e209106401020a1068e7400200317600145da000003106401051d18a0e7000c06b0e181b448647d0f892185123111148c6845a414087907c14606f,
0x44060001090840a2e39200301ac09e06d09891ec0944980470c3c0ac32c04180100020031c9145c32220e009883473a20b0848024736418088104c18000700194d072021300481bc6ee0001bb81c06f237b1be0e0872817738f084020e39c00301ac09e06d09891ec0944980470c3c04032c094904c1804300c001bc6ee000,
0x401010d132042c2f410909f000020c10e2098e7401010b0bd042427c41202b145c72430e02511e809e06a003043473406d09888447323950400dd80844cd03092b801c0a4031043c0004980470cb01065341c8084c01271f01201bc6ee3c81c48eac6f67bb1bb0ac871a00008305dc0e00050d78e6c02620f0c8883432020b,
0x471638c1ca05d87400040b782302e60640ba83b82e20290bc87c090a242241890091e24a23f87188f61c20bd8e280003431bb8dec6fe3811c585d80e239f0d48ac014434914986b00181ab09d86a41421a704506940f01a304492d40701b11bc8ec06fc0000d70a985502aa1560ab8b720a51c90e484221920000848a2e39e,
0x46320a818b87d064614a189831c90a242241890091e24a23f87180e000603684c493008e196020c21e00029a0e404260090378ddc00071e1bd8dfc70238b1ca05dc0d40051cf8e4c4f215c13b856c4ea15a13985642f00042ce8e502ea3980b98e5c2e23960b78e540e239f0bd8e280003431be0ddc6f237b1bf8e04704387,
0x41121af02493242dc4bb05d029000e002000827c0ec0051cf97441282a707e0aa41a42ab0698ab41a80a1039001c00610f0001c7c04800905f0ac871a1b11bc8f1070e3b61c0828c6f03c81c48eac6f60002d985dc0e206a1570dec70237f1c58e5074200808383a02161df08689b021214020e82548362ef213857c82e1b0,
0x40040010848e4420e38f002820c00e0030878000a68390109802400071e0040c386583a2004042428610705190b036641e0938ca00ce31a064043428410b0bd9250396486122906024c3910d68e0c44631407597341645bf0d5120038e2b00510d7440234f0c70df44401ac00616e47241ab09d86a41421a704506940f01a3,
0x43460890d7812498413425c05b096c09d259026c14800704f81d8ba20941ca837493008e1960e8855e2dc18787bc0d604f23d87080120be15383f05520d2155834c55a0d405081c8b6405c38f809056438d0d88de477e3841da8e0076637f1d78df41463781e40e2475637b0000ddc2ee0711c7802021a2710858794862129,
0x47003b01bf1eec6ec2b21c6828c6f000038f00201403120d616f4b8e0a41d08020212143083828c21a14208585ec8581b320f049c830126000043862a31b194800c7221a81bd8e84b6c21f1c00888b780fd1bf0b907142e72dd0884b8c22415802886ac2981a607fc6942951a30a4835800c0d584ec3520a10d3822834a078,
0x400017700402800da3120d60290b7a3a3009884423620f049082c23420d05794ac1fc521059946c1ac004000800c7223280058c8c23231a02d0c6402431400686a80181a514b868c3fc1a9056869c1584c800a930c0e84ba01f12e40604b400a06bc0c409e003801c00610f000084c0121b11bc8f1070e3bf1c20ed87023b5,
0x441e092105846841a0af29583f8a420b328d83580080010018e4465000b18d016863201218a003464614a0d5003091e05d0d187f871603c25c80c0b8e3a1003800c21e0001098024e3e0240d7818897403e0d382b03520ad25a005034a0cd264005413c0070d88de456438d1da8e001463781e20e1c76037e1db0e04f76376,
0x43623791e20e1c76c3811d80df80003480d506b813e3a7003827c0280a102f92d401a4ae03402943b60a31bc0ec06fc3ab1bd800001230f18a06ac74c00509d8dc02861d30a0895827e1d109e874028a0023a9808c00071e083883c48c23f1d2806c48e2be122884048620f120883847e2bd000092065a5681d2004c42211b,
0x475637b000091847e14209d80f4e3c3a900606a44001a70fe06943f61a30fd06b41944bf0e792dc20e4b301112c41324af02f828000e09f1d386bc0c41b11bc8eec7043b31bf8ebc6fa3ad1be0eac6f60a31bc1eec6ec2b21c680006863480d5029075000c0d283343460f20d6814c3520ad0d382b099001525d00f8968014,
0x49760ba25c05b096c09d25a80e096409b258037c95c00e0520ea03563a618a835c61c01d00404244140131068dbc41e3a51088dc4830110209830020c00808684f42160e608482fc426009087800068412b22383a469210122603083623791e40e247803851df8e107763821db0e0476a3801d98dfc76037e1d78df475a37c,
0x428a0020d88de47903891e00e1477e3841dd8e0876c3811da8e0076637f1d80df875e37d1d68df075637b0001d4848c23f1d28e702ec3a01c683d470c0cc1c183cc70018d1bf02b86fa0901bb01086f00cb1bd02ac71414c1ca82000e20490d700303520340d380cc34a03a0d1809435a08b266818498a0e226104d097c0e0,
0x470018d1bf02b86fa0901bb01086f00cb1bd02ac71414c1ca820035c00c0d480d034e0330d280e83460250d6822c99a061262838898413425f03809760ba25c05b096c09d25a80e096409b258037c95c00e0520ea035600a0bb8090e3c3a91a4840468412b01e0d648980c222383a42740050a1874c28225609f874427a1d0,
0x47043b61c08ecc6fe3b01bf0ebc6fa3ad1be00003540a51a400f47500060368c840d631d2c50b38b022c31a70c3468a30522981ec8900400378ddc00003d0380de470427d09d8e9800c06d19301ac47c59816c960c2a635c18b0d1c36e46102091280f206f1bb800007a0701bd8e404fa13d1d00e8071a0f51c303307060f3,
0x41e637e0570df41203760210de019637a0558e541000710248ac42701ae006050428e13f05206b411644c18512c01be4b204d92d40704b604e92ec1744be07013141c44c90b713340c21a301286940741a701986a40684ae007051400475312800ec61206f1bb85ec7147bb1bb06c46f23ab1bd8f207123c41c38f0070a3bb,
0x46b423f0e9892403e00001e1d4828639b02511e809e30f01001a800c06d081800800248005300242f031413c050800a13b1d304f47400051cd904c73a1071ce084473210f000001c00617600209f04bc71f1bd05e47262790ae09dc2b62750ad09cc2b21751cc05cc72e1711cb05bc72a59d1ca0e4440438d07a8e18198383,
0x40760320a2800828639b00000f0ea43601228ea400a13d0a484ec2284650b180d804e0390e004fc17814105e95a041e03b01905140041431cd80000787521b0090c74c163232045006c02709d00140721c009e839028217209f84dcad020e01d80c828a0020a18e6c00003c3a90d804823a000d891c6ba2451ae090c6b6241,
0x432a20f0ca14c046051c0d880080020050d7882c212414087801c0062130048000e3c3151948c400101071d60e4c4f225d13b87604ea173139875cf0e38c00001c02f23ab00301ac38206d0e615fc42259c0d381bc6ee0000380ddc7283611a109f475400509f861827a14909d84508ca16301b009c0721c00a08748ad0210,
0x400010e1890c6862a0091d88e7420e0c000004388263b000404342fe10b06090ac25041d04a8010002003093106475c1091d6841c758007001843c00000038f0c4862a32918c0c986200081d7802021a14208585ec00010e08304208323ae000800c3660050d810b42864160a0000000c31219480202123ad0098834412211,
0x428a002124807c2f21740878000e3e0e31be0070b7001e1c100ecb7c0481ae01109900150b880a48fe0471898848b061021d68df056438d1e18e1876a3801d98dfc2f638a1e20e1c76c3811d80df8f0e38c0001d484f627c0bb01b40721ad04f85b86f458a1d90020212111085839c21a26a083828c8320d720b049483c22d,
0x4ac816212083908c204109e001448a0cf09d80a047e19901e88d427e07a1218480ac60b62288138aaa0852278360aa61611ad824469a0431a583c498e07525c80c096e1cd2e500b8b780182dd01b86281a41c702e47000711bf0410b081670a18dd428226324902349080a7241019090202a0b900102ea1152430910636216,
0x4b760a01b08d2c35a3b40b8884002610c004083c12420b08d042c182107074148416641d04a843c0002130048000e3c00808400144183181d9802021a17f085830420e0e821584a083a095000043821031819300147620732580148b680461a208c86f00b72a6065cb001a31880ebc0123b119384846320f819402c048c01b,
0x48ca16422e86f08a612c22684040001441a48d3c6b236119680f476e00509e810427e0a40a087a427607b2300218898160229036806c0270a18e6c0760320a280080007521a48d3c6ba03801e0ed816435d1008ac01444c90b70f1070e0002e686b414a3b5003827c39a0a503092d81e24cc0c7828c6f03b31bf8f20712000,
0x47342110b88000e3c0080868eec40e21000994885ea20b084907c1462130048000e3c00818d801441c20c0838ee8212106004082802610d0bf88441ec42b09414bc16810f000084c01200038f002000a10a10704204183261dc80142821eb09e89fc0001440a104e827c45a1dc001428218209e85182760c20a187b827e113,
0x435e0ab0d1809434a0780d4828434e08a259026c95c00e15488786f60550d88de475e37d1d58dec56438d0000ab05545b60d6029477a00c0d781083460250d584ec35a0a20d4828434e08a0d281e095c00e0d88de475637b0000dd85502b01570aa85580a51de004c41e3581068948416251109802400071e004084021639a,
0x47020182de827871e02e2e58280626010259808864e01726380fc6220aa258826463201225c80e428a002124807c01201d18781a095e05f2098ec021e0000a18e6cea602338f802856438d1e20e1c76037e1d58dec76a3801d68df07863861d78df476637f00001ac1421ab13e80e40781731df0b7c62429115704ec35400c,
0x46ba1622cc0084aca0b01c8004448c01b2e601644820e4230810499200b09e00146523af0a0860c48a0cf09d80a047e19909f81e848612018a00348be0db2b182d88a204e2aa821489e0d82a9858496816b1ad81b069a0451a58550b7201c2cb8178b120702c384b46fa01924902349080a7241019090202a1bf81b8b7609c,
0x471a3c41c38ed47003ad1be0eac6f600003585dc64c1ab189028478201c1be8064b7016b24083ac96a00d1590e3476037e00001ac2ee1ab0508c507800a509f0ee027607c22f836c8b606f22c82586b606c1ab83446aa0f92cb8178b261c92c884b89240ef24703b891811600001ac71038a1c705104fa0390a105d477e06d,
0x40483c41c38ed87023b01bf028c6f000003585dc64c0a40d58c487723b908585f841e14f10682bc85612829782d0a360d600200042123ad003800c00071e1930c486520020040ebc02239100d17300b249503393240163291d78c5078000900e8c640243110550c3c0d04b901c92c41324af02f904c76010f0001c7c0482b2,
0x44fa09f0d68d1c7720552db82686f416504f001cb04122050808868c10023f031c9640102a704786243b91590e3475e37d0518de000006b01c85dc4fa32612382903563c0004042422210d0a0842c1ce10709f90641ae416092802075e0031c88ca001631a02d0c5001a4c800a92e807c4b400a027800e0a11e0843c00071f,
0x49261f90018e4421e00018a03ac9000191be0070b7001e194019c92801a1c80044b9803118d032090c0351c100ecb7c0480a18e6cea602338f809056438d1da8e0076c3811e20e1c76037e3c38e304fe38b00005dc64c06b04f86b407803912304f04863c202a96dc13437a0b292c80fc5820910ac871a3af1be80008fe06b,
0x47883871e00e1476c3811d80df8f0e38c13f8e2c0001770d50c4c64c06b0d7027c7863b100200046320a8004835c90a07020c04407020180830020b7a03008684f42120bf08583989700432c401142740051a6021427e0bc0a082f4aa8093003800c28a00213e00584ea10a13983944ee10b13c84304f6051038872871e24e,
0x40703b60a18e6c07a3b71960a406c00ce1ae01106b00f41a701509303280d600307280940d283343460f20d482b434e0ac1a40e9cba007626602ec990015262016097403e25a005028a002124807cea602338f80908fc0c713e00584ea10a13983944ee10b13c84304f6051038872871e24e24987e43623791590e34790389,
0x47720a31bc0ed87023b31bf800049009e01c890048c23e0d68f0800e0a5071028439e4c414c92f852c35811d8d4861c56015d15685680a31bc0f0070a3bb1c1000013c0390d6891477200509d81ec27e0a422906e88981b80a08748aae19a2a8866048801b1218f0847e3a509e81e448e11e12084748960ff2a7840068e3b9,
0x427e18609e85242761142328c6028a00200000e4ea43601e200303522000d387f034a1fb0d187e897e1cf25b841c96602225882641400070d781883623791dd8e0876637f1d78df475a37c0518de0f763761590e340001aa04f06b01483b900382941740a108392e831c4b60788d3847034a0b095585645520900908036245,
0x478e1a901a069c0661a501d068c04a4cd03092b801c1b11bc8f207123ab1bd80006c234213e86b014a3aa1d50dd808439504001c40924ae00713340c23c81c48eac6f60001b08d084fa0a50d78f1c0362450e9090c17a7531a4000048c24011f09200781411e30e6c07a36d0000918ea41431e28e6c28400501e8c642821ed,
0x42801440a112c84f80a11e48f2056221f0d681f800075225909f0b6c3471c98e4c0e236e13c89744ee1d813a85cc4e61d70bc0978f0e38c00006b0ea42b013e0f202801081d8905c3600001930c4863010e0028f1c002005041800c0405341c8104c760213004843c0000070018cb453430e04780243b671f00506a80181af,
0x440e107051948836441e093843c00010d1dd8000e3c00800184206363ca1c88ca001631a02d0c5001a4c800a92e807c4b400a043c00071f0050f1070e3b61c08ec06fc0000d5800c13e3931e406b40a42b110e8d100ae44802004e800a13d03c912c1fe3471c996dc20c5b506f12c41327531a38ebc6fa3ad1be000007213e,
0x407227d01e04ec0e03cb004042c2fc1070be10ac5fc42517c14b81ec5280a7084079620d10494c04601091d68434776002000801c0060051e3843c00000038f0c4863032019300206523cc0490838026521179882c21241c074041801010b1cd043c000213004843477600038f0c6001000308408304203cb1cd0428010211,
0x40244b901c8c840584c1030002403a32700b931c07e1431cd9d4c0465880228d3009c45001401b416e37902316d41bc0a0003827c7260a500712bc11e30f010104c76010f0001c7c0145800680d100ae44802005ec71406f1bb8eac6f60a31bc0eb46f82b21c68f0c70c3bd1c18ed47003af1be8f1070e3bf1c20000356003,
0x475637b0518de07863861de8e0c76a3801d78df47883871590e3475a37c00006ac00603913e84f00782742268f3400817100785bc11849400d05d477e48503805dc7821731df01a800c1791d5851400438100c16f413c389026971421038b01e171c26638f017172c14039000897300b24c90058ca479831300812cc044319,
0x4b000d01ae06f868805713c81a84ee0b123007b08900402c2084c2740051a40c1c28214709f829028a00218882a89620991c80044b98059264802c6523cc189804096602218c804897203919080b0982060004807464e01726380fc14000704f8e4c14a00e257823c61e0202098ec021e0000a18e6cea602338f80282f638a,
0x479a17b1c501bc6ee3ab1bd828c6f03c31c30ef47063b51c00ebc6fa3c41c38ac871a3bf1c2000035600301c89f427803c13a04f879c0040bc83c02ea04c0b784e42e617624a80dc2e210d0bb84e82f638a0000e444e835d13909d84f40711e580102f20f00b781942ea1770b985d892a0370b884342ee13a0380f2c4f62c2,
0x412c356037918030a4580f511687701400028514004389026971421032308c930c2da38b01e171c26638f017172c14039000897300b24c90058ca479831300812cc04431900912e407232101613040c000900e8c9c02e4c701f828000e09f1c9829401c4af0478c3c0404131d8043c0001431cd9d4c04671f00504ec18444d,
0x48263b0087800028639b3a9808ce3e00a0bd8e280de3771d58dec1463781e18e1877a3831da8e0075e37d1e20e1c56438d1df8e100001ab00180e44fa03c2c481b00e03cd00205bc1da171007923425c49400d05d477e1771e085cc77c06a00305e47560711e581b42d227b10c89dc5a627316896401f25920688d7037c354,
0x407227d2250d1879e0040b8803c2de08c24a00682ea3bf24281c02ee3c10b98ef80d40060bc8eac28a0021c08060b7a09e1c48134b8a1081c580f0b8e1331c780b8b960a01c80044b98059264802c6523cc189804096602218c804897203919080b0982060004807464e01726380fc14000704f8e4c14a00e257823c61e020,
0x436c5830a98c5c3fa4b70838dfc0dc5bb04e0e400225cc02c93240163291e60c4c0204b30110c640244b901c8c840584c1030002403a32700b931c07e0a0003827c7260a500712bc11e30f010104c76010f0001c7c01413d03c85ec7143ab1bd828c6f03c31c30ef47063b51c00ebc6fa3c41c38ac871a3b31bf8000356003,
0x400e09f1c9829401c4af0478c3c0404131d8043c0003601e21d4c04671f0050eac6f60a31bc0ebc6fa0000d5800c07227d2250f4000817907805cc0cc1750bb85bc27249501b85c421a17709d01c079a06d0e409ec59427916489cc59058802296182a835c0df0d3009c34a06c11803084500a411380f413e1e709d42a403d,
0x43ac1730ea16640b617b1c501bc6ee7871c6000070039113901b04ea3ce068160458234402b89d079c44802000f476e13a0028d6047634e11c0d206101410b904fc26e56015c955856255015789000361431e2891c416245157090c2a023f156953860c3461e784f40f2145001092403e32c1d1002403a31300812cc0440a0,
0x47003af1be8f1070e2b21c68efc7080000d5800c07227d1e8882848c01b2a50c0848a2bb12188346840c62b286fc2f00040b985d82ea1771ae8f2c2de13923d00f42e210d0bb84e82f638a000092061c3761c880e488c23e12009c84ec27813d09d00e23cf00205c451016f09c921064007000301ac0421790b985dc214175,
0x40b85b30390dec0aa5b70830e040305bd04f0e2409a5c50840e2c0785c70998e3c05c5cb0500e400225cc02c93240163291e60c4c0204b30110c640244b901c8c840584c1030002403a32700b931c07e0a0003827c7260a500712bc11e30f010104c76010f0001c7c01417b1c501bc6ee3ab1bd828c6f03c31c30ef47063b5,
0x41da24304995902c416e002155410a35c03685c405234d02296600421751df91fc2ca1771e085cc77c5891e681a800c1791d581c479e2751e701b420427b16389e458c27716289cc58824107208fc3a0461020911c22403d0db960824413c0028d181fe1430f405044ec13f13a84ec3ce44a1e8051400424900f9d4c046377,
0x479e02e2e581d471c12f2630244b2c06c1590e3478638600009f413e1ad0368d6c79a01b1228aa048611c000092048c23e120152c77e077106004ce3e346084002042629e108881041e29d1058a7001222a087899421a141085839c20e13f28d0bac82c2ea000000c6263be188157033835507c8910036591097091c16048c,
0x400817709d05d42ee1730bb05c421a16f09c85e427817b1c5000007a27213a09d84f027a0388efc77e247105090454e23f153000049030e2a58f1c78e32700b8c64024313008000021c00525912e098c1ab1e802883583aa052001c6861f005081c88f61c22d901701463781d58dec56438d00009f46c207104f05e4560377,
0x456438d1da8e0075e37d0001d483580a10d5800c7223431e980102ea0ec0b981902de07d245892090612d23e8710b1c2d02c30550b000d01a90c3c6942351a208cc8ae27e22789e48921e61bc8118b6a0de1bf81b8b7609c1c38574b861320bd8e287763821590e3476637f1d68df00000a113e80f42f006b0bb05c027a3d2,
0x4b300210bb8f040d40060bc8eac0e23bf0368c684f62bf13c86844ee1a013a867c4e619e01e009cafc2c001c8f444f83c801b84a85622dd01d80c828a00218980409660221bb8170b6607218c80489720391c08060b7a09e193805c98e03f1c780b8b960a02a58f1c49201f18781a095e05f0bd8e280de3771d58dec786386,
0x4972039259808895e05f0a2800800e0032098ec021e00038f802856438d1e20e1c7863861de8e0c76a3801d78df475637b00000f4ea41ab0d6028478e0040ba83bc2e60a70b7823092605e24281c0b2c06c2c401146b43141a608dc8be28122889ec28400509d87b027a3d20a0861427e18423088f02e200f1ae01b492801a,
0x421c3151928ca40123d400080140ac0030100c3811e0090ed92b801c007001904c76010f000145c73c2130049c7c0143ab1bd80003560a51e900142861810a0851427e14409e84482760e922304ac6863d31c80044b98059264802c0040011948f3001201d0028f4064e01719080b0632012189804061e06826380fc982060,
0x46fc10403600180d6019194002c64802d1be007062800d0018e4c9900152620160b7001e25a005090202a24101909080a7249023400e003087800042600938f802876a3801e18e1876637f1590e340de3771e20e1c7803851d80df80000700b986ac13e3d5004042c3c610d136842422210708810b436842917e10641ae000,
0x48941b622408cc68e07e18882a868a0520d60f1c966022258826414000704f8f5414a3d20a2800875e37d1d68df014637800001c007a7520b986ac7ac01310883d841a07710585c041e20529782d02103b128f8bc00080010048f50632012193805c62e1fd25c80c098e07525b8734b780182e500b8b7406e1c001c471c0b9,
0x407a1730d502947b00560020004a2e39e2098ec00063be109802421e000003800c61c18118907a001217838f8d482840050a0851427e14409e84482760e922506d888c12b1a381f86860ca259808895e05f050001c3583b91d78df475637b0518de000003d0a206a813c0a41eb80142761e70a189d028227309f89c827a1e6,
0x41e41a9056869c1583481d393301764c800a93100b04ba01f12d002809e1eb86bc0c40a51ec06ac7ac14500106c46f23c81c48f1070e3c01c28ed87023b01bf1eec6ec2b21c680000e003d3a905cc7b23971c183cc6ec0420d700303520340d380cc34a03a0d1809435a08b25d82e895c00e0d88de476c3811d58dec000070,
0x498805825d00f89680140d88de4f763761590e3476037e1e40e247883871e00e1476c38100000f42881aa04f8f58002005041800c0405341c8104c76030e1d1084c01210f00000242f071f09a850800a007118850430413f0898cb476e45d0de114c2583600670d601e834e02a04f428c13b06106b001844d080869419a1a3,
0x43623791e00e1475637b00001c007a1440ba86a8720001002820c00602029a0e408263b01870e88426009087800001217838f84d428400500388c428218209f844c27a14609d830865a3b722e86f08a612c22684046c00ce1ac03d069c0541a40e9c35800c0d7818834a0cd0d183c814a0380d482b434e0ac26602ec990015,
0x47863861df8e1056438d0378ddc7883871e00e1476037e0518de000007001e9d482ea3c7002850c3021410a284fc28813d08904ec1d24460958d0c19430f03406b078e4af02f85140043ab1bd800007a7520d5828474e3981c683d46ec0420d700303520340d380cc34a03a0d1809435a08b262838895c00e0520f5c13e3d6,
0x464202c193805c646119260827c98e07526181d0b8804d2e500b8b8c03c1c402e071c0b91c5017400800103600180123d4035806465000b19200b46f801c18a003400639326400549880582dc007896801404f001c1423a7109802421e000003800c14a3d238f802835439024903bc91c0ee246045890202b0a2800877a383,
0x41480a0194802000a06d0d60c487b42b31230e94aae2b00001d4863623f1ec00142861ee0a087b427e18609e8524276114000051065a4641db8edc6c02db1ac0b5c69c0821a40204b383292ca092cb140362c200bc00003d0a209f46fa3831c68cb472a06b1c8004c416208107853c42211b1068658a5215e29782d0a560fe,
0x413c0070508e9c14a3d20a2800800e0030878000e3e02413e00584ea10a13983944ee10b13c84304f60511590e3475e37d0378ddc7903891e20e1c7803851db0e0476037e0518de0f0e38c13f8e2c00007001e9d482ee1ab1d181c49080a81c080606303b310682bcb7a3a30848eb4a360d6003800ce3e0241590e34000177,
0x47083b31bf8ec06fc3af1be8eac6f627f1c59e1c71800003800f4ea41771c80154b6e09a1bd011c96401023f031c6243da0d683386c21642320edc0d80060358e400080010048f50728094196053465000b1c6035464802d1c100ec6f801c18a00340063932e801d89980bb2640054b900e12620160b7c0482dc0078968014,
0x431058618f964864458211f11f838a06a00301b463c37e0570df412037a0558e2829813d0a304ec1841ae006161042644d08086a40681a701986940741a30128d207501ad04593082684b604e92d40704b204d92b801c0a41eb827c7ac1ab1d189f002c27b02889e421827708589d4214273072851400406f1bb86c46f23bf,
0x40de3771e40e247883871e00e1476c3811d80df814637800001c007a7520b88f6c72c37d0480dd80841ae00606a40681a701986940741a301286b41164b501c12b801c0a41eb827c7ac1b11bc8ec06fc3ab1bd80000e003d0a205c43543a300284fc0f41410f5850c4ee44f11b116c62444b0db8d2842a35616a0d182a6312,
0x4b8c03c2db015435a0ce158889cb300981c501746f40471b085900d800609d89808c83b703580680123d411f8f6065814d1c8004465000b19200b463405a18a0034ba007626602ecb98031264005498805825d00f896801404f001c21e0000508e9c14a3d238f80283543a324a803c91c0c923f00a428a0021590e3475e37d,
0x465a5be02412e807c09e003828474e0a51e90514004487025925c51e16e00205cc7b21791d585d478e1771c805c47b606f1bb8ac871a3c81c48f187103b61c0828c6f017b1c500000e003d3a906ac7462371a681148a227a2c482202780051c080602862820a0861427e1842de8e848c223c18980406b806d25982684f83c8,
0x40081711ed85dc7201751e385cc7b214500105e47561b11bc8ec06fc3ab1bd85ec71400003800f4ea4388002850450614313e84fc22613d13e118c62e4530960d785b434e04109f07901ad0670ac444e59a19396284883610b201b000c13b130119076e06b01a88fc7b032c0a68e485d238201d8c680b45d003b13301765ce,
0x47883871db0e0476037e3dd8dd856438d00001c0ea638e1c70dd808439504006b80181a901a069c0661a501d068c04a4cd03092b801c1ad02806ac01471e01186c46f23c81c48eac6f60000381d4c14a3901ca8df412037602106b80181a901a069c0661a501d068c04a1ad04592d40704ae00702907ae09f1eb06ac74616e,
0x471a3af1be80004900390d6827c48c23e03689f474600c0d283343460f20d482b434e0ac264005497403e25a005013c3b90d781883623791e20e1c76c3811d80df8f763761590e340001aa05206b072000c0d283343460f20d482b434e0ac264005497403e25a005013c3b90d7818814a3900d5802835a05038f008c362379,
0x41dc5bd018123c0ba4b80218e2c07834c027171c0e845001413080d213a0028d5847213d07205042e413f09b957856c145001050c73617b1c50ac871a3b51c00efc7080000bc1d480780390d6827c2ec16e03685c04823b902a96dc13437a08112c80fc5820910d1820054e08e8900036245067890c41856305b0d6c79a2b2,
0x400007013d09f02ea3db00b09e44b827712d89cc4b417400205cc78e2750a905c405258308111fc08e1791d585dc04827b07189fc7167871c605ec7140000380df4e3e16e03689f06f43d903509e002c5840b389dc3aa27312c920405427f1c59e1c7180000380df44f406d13e09d02e63c705392140e21720020e04030175,
0x404813d03c912c1fe1411e300f471024108e953c20034703f12cc1345b602a8de87b237c00e16e003c1751ed89ec1c627d1d1892403e23f1d29d4c71c24701309fc7162b21c68ef47063b51c01e1c71817b1c50ec06fc3af1be80000e00390d6827ce3e16e03689d07b801613c89704ee25b13a87584e625a13f8e2cf0e38c,
0x47b81751ed89f47461791d5892403e17701209ec1c623f1d29d4c71c24701305ec7147871c600000e00390d6827ce3e16e0368f6402c2790ac09dc2aa59108296241103890268e040305c504f96f40604c003f92e008635404b0d3009c45803e114005013a00284fc2f227312b85c00081731e385e4756145001050c736177,
0x449201f0a18e6c07a3883a98e3870403b2df012075a37c1590e340de3771db0e0400007001c86b413e71f1ec80102ea02b0b980a82e200f240006492801a03500180da3d90bc8eac6f801c2dc00787200112e600c42ee0240bd8e280de3771e20e1c56438d1d80df800007001c86b413e71f0b70f7000817112c05cc3a8274,
0x409a5bc00c16d008c38805c0e000e237804b92301da48404611f00fa1450010ac871a3bf1c20ef47063b51c00eb46f80000bc1d482840390d6827c0da16f1d1815c68a052224010096207309d0014b680460a0898827e1dc09e84386f009713e8e8c0d800603580d490e04b23e01f42dc3dc11f8e9448e0260bc8eac28a002,
0x41b635b1e68ac871a3ad1be000028814201c86b413e06d13e8f740785c703a0e282d24c203496481a22b21c68efc7080000d6827c0da27d1ab8f700785c703a0e282d24c203496481a227c0870d580de13c00291687701410f504fc29013b020116412c45102711240ae35503f8d34086345029130413e4b901812c40e65c4,
0x491a0b81c48134b8a09f26001fc6a809622c01f063419b2ab06e869c05425d00f88a607b1d78df456438d0bd8e284fe38b1db0e0477a3831da8e0075a37c1e20e1c00017801c86b413e71e03685b84f813b1238c9864438b2c90f3408c5b50398de016e4b002916001a034402b912008013a1dc116c0de3571ee04fc14a45f,
0x462611e2a7840068e07e25982686500fb2db0154b300981bd011c92a00f23f00a42e000419088606321a60bb8a304f40162470c8c4ea2d21c80044b9803108780004e61a22c082dc6f20462da81cc9600521a2015c8900400b9829c90a07113b8554b120881c08060b7a03025c010c69804e22800a04f21582c884142ea116,
0x44f838b09d89ec6525921e681d4b9402e263024471c12f1ad02d8b2c0fa2b1048464c3cd19188687863861590e3400017801c86b40da09f38f05b84f838b09d89ecb242471ef00102e22580bb84282f23ab0bd8e28f0e38c00001c02dc1720ba09d47b800808589a421a26808489b820e1e220f8bd88382f42150bfc0103cc,
0x43c2414087841801010b073042417e10d09e891c7bc32310d001c00610f0000c4434658105b8de408c5b503992c00a434402b91200803190d3162411038100c16f40604b80218d3009c4500140c844305910828e2409a5c504f93000fe35404b11600f83bd1c18ac871a3b51c00eb46f80000bc05080721ad036827ce3c16e,
0x48b606f2af88e46ae06926181d0b8c03c2cc026071405d09f85e44e625724a803c91c0c90b78e8c4fa3dd0a280087200112e600c400e00308780004fe38b1590e3477a3831da8e0075a37c1df8e10f0e38c1e20e1c0001783a905080721ad036827ce3c2740b88f7879832717e8c4c77c00200080245f40050d790ac3c4427,
0x42e81721e680040121b40018be400a1af21609bc84e1e120a043c20c00808583982120bf08684f448e2b81910864b243cd19403ec6221a313d00584f215813b8554b221052c48220b020b71c481347020181bc8118b8a09f2de80c0b6a07326001fc97004325801486a80961a6013868805722c01f08a002822401002743b8,
0x40884c800a801c00610f0001c7c7b22b21c68ebc6fa3c31c30ed47003b31bf9e1c7183c41c38f0070a3b01bf00000e00390d681b413e1731ef00584f605113c84304ee10b13983942ec0040b88f784ea3dc38f8f642de3a30bc8eac4fa3dd0a2800828639b01e8e20ea638e13f8e2cf0e38c0bd8e2800007001c86b40da09f,
0x47724c703a92e406034b1da0284138177028972805c32416b16f00305ba0370c5034827a1e38e381725941928e000e237e08216102ce17101485044c62750ea124811a4910fc121014e482032120405447f0f9092403e3601e205bc7461791d589f47ba145001050c73603d1c41d4c71c37c00e16e003c38c06a97201c235c,
0x471c3c31c30efc7083bd1c18ac871a00003800e435a06d04f8e8c7941091d6800875e31a0ab8c4c42458a1d9160c20437b02a80247a85b704d0ca01604b203f15902c434607f918408244a03c8c9c24213c002891803624506784ec05023f0cc958c16c451027155410a13f03d090c24035b0488d3408644f06c154c2c2241,
0x40ae3570348d2c1e2345029130c2da4b708392c41323bf1c20ecc6fe3ad1be000028814201c86b41423b21dc04fc14a13b03e117c1b645b037916412c35b0488d5c0d235503f931c0ea4c303a130413e5ca01717180785c40268e3817238a02e8e2017049207792381dc48c08b05d079a1731ef05140041431cd80f4710753,
0x4ea605011f8aa456438d1e18e184fe38b3c38e302f638a0378ddc77e3841e20e1c7803851db0e0476037e00006b413e0390a100f027413e12115300d80701e38390278005120006c282183122833c8be0db2b182d828a002124807c00075201c850807813a09f090847c2461ad0ee477013f03d04ec08045b037913c1b0449,
0x464818c194019c6340c813d81442ec00413a816c4e606b0b7812c4f206a13b82c42ea02b0b980a82e200f2cc0084b1403624300d4b0802f24805a890001924a006821e000003800c0d400638f8f642f23ab1be0070b7001e1c100ecb7c0481c60354b900e11c80044b980311c580f0b8e07426101a46ac06f22d0ee028a002,
0x409817314585bc51449906e920410e49501b923864817b1c500006fa35d1c88e547140711dd00b8b960751c7017898c0912cb01b06b43b9249045c64c0b4297053c48e1971070ee86203ac083002021639a08485f442211b106865884e15f29583f864614a24787240080010868eecb240d10018e440123d413e00586280eb,
0x4ba00761c580f0b8e07426101a46ac06f22d0ee028a0023a9814056438d1d68df077e3841e40e247883871d80df80de3771db0e042f638a3c38e304fe38b00006b413e0390a100f027413e1210f3400200502b000c0405171cf104c76030e1d1084c01210f000001c00632d047002417c71f01205d800817103185e41e0175,
0x4b6a07325801486882321228aac4822aa2a60f1c49201f13e00584ee0b113981acb1403613c81a8b0802f13a816cb3002113d814447e3d818d03202ec0040b7812c90c0351c100ecb7c0480bc8eac2ea02b0b980a89000190b8803c92801a03500180da3a30388ee86f801c2dc00786b804426400547200112e600c4728094,
0x49840691ab01bc8b43b80a28008ea60501be0070b7001e1c100ecb7c0481c60354b900e11ae01109900151c80044b980311ca0250ba00761590e3476a38013f8e2cf0e38c0bd8e280de3771df8e107903891e20e1c7803851db0e0476037e00006b413e0390a100f027413e1e3861c6202ac23e871048c01b2c003406f2046,
0x4a560fe1210f3464614a24787240080012c903440063910048f504f801618a03ac64818c194019c6340c813d81442ec00413a816c4e606b0b7812c4f206a13b82c42ea02b0b980a82e200f2cc0084b1403624300d4b0802f24805a890001924a006821e000003800c0d40060368e8ce3e3d90bc8eac0e23ba1c580f0b8e074,
0x40d40060bc8eac6f801c2dc007870403b2df01207200112e600c435e06205280e096801408780004fe38b3c38e302f638a0378ddc76037e3dd8dd856438d1e20e1c76c381000027c69635b25b8df8e3c3151928e380d80701dd0060b7a0301c001c09080a825c010cb1004518c0ecc69808508485f441a1962aa024c84e15f,
0x42ea04c0b981982de065240821c92a0370bd8e2800037d1ae8e4462a0711e18ebc6263c30d58a5064e11718b87d092605e24184b4b2c06c2c305500063910048f504f8016194019c6340c813d81442ec00413a816c4e606b0b7812c4f206a13b82c42ea02b0b980a82e200f2cc0084b1403624300d4b0802f240006492801a,
0x433035a06d958062634a06c154037024305e090426e23f0e8917814a45d14011380f444d052092403e7530280d200a64b400a0df00385b800f0d601e84c402c0d700884c800a8e400225cc0188d8019c4cc05d8ac871a3c31c30f207123c41c38f0070a3b01bf000035a09f01c828007813f1e680102ee0a60b8818c2f20f0,
0x4b7001e1a7015097403e1c100ecb7c0481c60354b900e11ae01109900151c80044b980311590e3477a3831da8e0075a37c13f8e2cf0e38c0bd8e280de3771e20e1c7803851db0e0476037e00006b413e06c0380ed077406d1d181c478638f0170c9033a31407b9c7c04c5cb03a8dfc0dc24600d93181225bb1da12d81e2245,
0x489004018a03ac64818c194019c6340c813d81442743c70bb0010426009087800000e00309f8f344ea05b13981ac2de04b13c81a84ee0b10ba80ac2e602a0b8803ce3e3d90508ec8b300212c500d890c0352c200bc92016a240006492801a01c0ed828639b035001807a3880bc8eac28a0023a9814069005325a00506f801c,
0x4418013084002042214e10782482160c1105864ca5215e29082cc83a09528c88a020e3ac19087dc6320a8188861c91a12e24281c08fa1c41c481347020181bc8118b8a09f2de80c0b6a07326001fc97004325801480080010868eecb200f92c00340b100451aa025869804e1a2015c0063910048f504f801622c01f08a0028,
0x40624c800a92e807c5b800f12d00287530280ac871a3c81c48f1070e3b61c08ec06fc0000d6827c744001002815800602028b8e788263b01870e88426009087800065a08e00482f8e3e1350bb001000e2ee0b8818c2f20f00ba81302e60660b7819462a3c324c837490208724a80dc2f638a0000df46ba3911ca81c4774077,
0x476637f1d78df475a37c1d58dec14637800006b40da0701c88f1c77013f05284ec0f845f0de916c6224590dd958819e55e15b95703380000a205086a83561ad00dc48a3b400d891433024308f800049024012308f8aa23a31d180e076c06c1da00f47100711dd0e501283900088d7008834e02a0df003834802997400ec5cc,
0x47020181a6810c6fe06e1bd81546f20461bb81700723b22e5828098e03f26185b4b8a1082608180b861322de82789720392dd8270b6e1062da8378b66072050001c14a3b52e606b40760320a2800849201f04f8e882f23ab0a18e6c07a3883a981404fe38b3c38e302f638a1590e347863861df8e1077a3831dd8e0876a380,
0x401201d2098ec04f8016087800064e11719087dc6320a8189831c61e1ef13d8144e3e37a0bb00104f22170ba83b04ee1a50b981904ea1520b880a42de07d13986889260b924682e0b1e24924585a090a0712c387209061042c184088fe04723e825cb020b723d88f406c0271c780b86b60911ab81a471204d1aa81fc70e15d,
0x42ea04c0b981982de06523d00f490208724a80dc8263b00878000a2e39e1098024e3e1350bd8e280003421bb0df47220060388f3407a0701e391ec47a0000d68dd872206d1bd00a0274005228836427e0bc2aa024c48401b1228ed02823c611f8e9448e0b0120854427a0412b203708c00861ae01b4b3009824a819c6523cc,
0x40d40060bc8eac4fe38b3c38e302f638a0378ddc0007521a40df427a39103601c079a10e0b700104fa0810ba80ac2e602a0bb819c2e200f2c200bc90001924a00680d40060bc8eac0e23cd0038c002f638a0378ddc0007521a10d206ec37d09e8e440d83281ec000400a056001808061c04a00482f82ec0040bc83182e2063,
0x46fe3ab1bd828c6f00003a905084860370d68f6000817906305c40c617708c05d409817303305bc0ca47a01e920410e49501b81c079a3281ec05ec7140001a10d206ec37d09e9d4872206c1ec80584f605113983942ec0040b784384ea05b13e82044f206a13b82c42ea02b0b980a82e200f2cc0084b0802f240006492801a,
0x40e249423d8f647b206d1bd0e400225cc02c932408835d043118408213c00284ec05013f03d11441b244f1858df003834d0218d2c1e237702e16e02d64b901c92dc20e5b3039028000e0a500712d40a64af054827c7441450011548240554049850417a343095152c238349042154423e2b21c68f1070e3b01bf0ed47003b3,
0x42f00040b884344ea1522c1854c4f83c815888702ee38f2d901706ec03d23d8f642ea04c0b981982de0651590e347903890bd8e280007521218d0868c1ac03892507ba001002815800602028b8e788263b0109802421e000003800c61c04a00482f8e3e0240bb00102f20c60b883102de0650b981982ea04c0bd8e28000342,
0x42ea0c50b983a82de0c323d00f46ee05c2d98f3c13e0312e680447220370b8803c9283dd0bd8e2856438d1e20e1c0007521218d0868c3480d601c47503a601e8ea06c23aa0d58f484f83c8052001c56221c05081c81463781d58dec0007521218d086901ac04f16cc79e0942e801d872a0dd04f0f3c93014b1b00e9807a13c,
0x475637b00006b06ec5cc0528f747983280058c9c02e3210160c6402431300813200b24c701f93040c04b901c92cc0440a000386a87203c41c38f0c70c3bd1c18ed47003af1be828c6f00000d60278b9800838f0290754001002815800602028b8e788263b0109802421e000003800c61c04a00482f8e3e0240bb00102f20c6,
0x46f23ab1bd800035837615402947be05f25701a01400070d50e4075637b0518de00001ac04f0c3c1483dd00e904c76030f034002075410f00012bc0be71f005028000e1aa1c802947ba3ab1bd828c6f00000d60dd813c5cc1ef003035e0420d280e83520a10d382283460890d58f4895c00e15388985561ab15686b0362379,
0x420c3e2009883c6e421113088340ee20b0b8042001010b1b9843c0002130048434776000123050848603738f002020c13d1f0801427a04109d80a08c008622883646b80b21a683f40001440a1155428003709f1734b782b11ce8e7420e0c000004388263e000606bc0841a901a069c0661a301286940f01ab1e912b801c1b1,
0x471a3b61c08f0c70c3bd1c18eec7043b51c00ecc6fe3af1be8eb46f80a31bc0000ea424612180dc6ec09e1f180180d60360368220b160822c4011469e0da1a603648a607b22800a00de377000155406e0701c009f470613b1f080202160e608482fc27400509e8f8421e0000868eec000144123050848614001b84f8e3c008,
0x40aa3130080de408c10f000001c35c4c701f93040c05c309916f413c4b901c96ec1385b708312cc0445b506f1c7c01430f1ee828000e1aa1c802947be3900088aa42465cc1ef0514004554049850417a1791d584fc17803d1c401c4750343095152c2383470da953c2a0349042154423e1ad1ec050c78a17b1c501bc6ee2b2,
0x448603704f8e7400817703385d41d817303205c405216f03e925013048b0b4120c20847f02391f412e06c00301ac0425990368d7410c46102084f000a13b1f08e080765be0e712ec0b431b093907c1461061f109f07902b11ce8ca4798002000802403a4131f00c9c02e3210160e1c2ba38100c00147a03190090dfc0dc37b,
0x401427c1e406a87203900088e080762b10d48df00380a501c17300624c800a93100b05be02416e003c4b400a0514004554049850417a1791d584fc17803d1c401c4750343095152c2383470da953c2a0349042154423e1ad1ec050c78a17b1c50ac871a3b51c00eb46f806f1bb8ec06fc3c41c38f0070a3b61c08000ea4246,
0x456438d0001d4848c24301b8ea00da59804c0d7410c495007918408217000204f000a1770c385bc0fa13b1f091f412e38100c0de408c5bd01816d40e64b800905d40564b00550c6012a4800b38c4075841c07401b000c1061f1001000206b01780247a810f000001c0065850408ca00163240168c5001a0031c985cc7aa71f,
0x4b6c3bd0d4828434e08a0d1822434a0780d58f4899a06125f038096c09d258037c14800705081c855a0d4155834c5520d215383f0b6405c3dd8dd856438d0d88de47903891dd8e0876637f1d68df01463781d58dec00075212186b013c3771ce81706ec3e32d98f3c13e39d0d68f606920841a184a82863c52a58470aa211f,
0x404e13f05e043c0000070d7131c07e4b901c92cc04403d1d39c7c01430f1ee828000e1aa1c802947be2a909197307bc3771ce80ec064145001050417a3c31c30ed47003af1be828c6f00003a905084860360d6027874c1a71b00e98b3a39401e8e204f83c81c303306fc0ae1bc032c72a08003881245621381bd06a035c00c,
0x40063930048f5021e00038f802862800d19200b4988058194002c9900150d50e4014a03825a005013c3a60a18f1406e3a81d80df87883871e00e14000752123090c35827d18c0f247a04c701f92e40724b3011043c00071f0050f0c70c3b51c00ebc6fa0000d5801414239d00e80200020031e889f07924131d800147a0038,
0x44ea2cd13d83e84f221b1398b2c4ee1a52c58208b2e2d82c48b30b0e2151a784b00e03881ad8c5469a30c1a588d80780bc22f02948a4113228052089c07a09f001464c0b409e8984a5c0f6108004c2760bf10681dc210008107824841611a085830420e0e829082cc83a0950a280082820bd109802421a3bb002000400e003,
0x42e63d50388f0c6f801c2dc007862800d0d50e4014a03825a00507200112e600c413c3a60a18f1406e3a81ae06fcac820d0bd8e280de3771590e3476a3801e20e1c76037e1db0e04000752123090c35803913e8f3c00817702505d418a17307505c418816f06191e807a17909e01c071017b1c50000ea430e1bb00f477e3bf,
0x464802d262016065000b264005435439005280e096801404f0e982863c501b8ea07863861da8e0076037e1e20e1c7803850001d4848c2430d600e47920040bb82a02de04b0ba80ac2e200f24281c090c035240006492801a03500180da0882c401147020182de80c097001218c0f2470403b2df01206980852aa024c2f23ab,
0x474c03b019050c78a0371d405ec7142b21c68ec06fc3c41c38f0070a0003a909184861ac1e7804c4220f610681dc41e0921058468a5e0b40840ec4a420b3193805c63201226381d49720302e50894b780fd1580f204fa3cf1ad02d86980852aa024cac420c1098024008001003800c0063930048f5021e00038f802862800d,
0x474a0a31bc0000ea42461218e9800817103185d409817303305bc0ca481043925406e1771c78dd877e17909e01c071003c01380e479230f02b00100025171cf104c7600091ea084c01210f000001c0063280058c9005a314006800c72671f00506a87203900088df00380a501c17300624c800a93100b05b800f12d002809e,
0x40905b800f12d002809e003828474e0a51e905e42780701c405ec7142b21c68f0070a3b61c08ec06fc0a31bc0000ea403d0d58efc74e1aa1eb828000e0a5045827c744145001028c6f00003a900f435a3a8003828474e1aa1eb829411603c01380e478409f1d106b079e0371d4090423a54f0a800ec064145001092403e23f,
0x448a3a91208e8049201f01e8e9c47e3a51218e980007521230d8071000c0d480d034e0330d280e83460250d7812495c00e0520f5c13e3d60d58efc35a3a80380e2028a0020d88de475637b0001d4807a3a700205d43161730c505dc14c17103185bc312491126921c48c4810438e301aa38201d8df003831400697201c25be,
0x4f0e38c00001c04e827c13909e02ee3940d3967472827c1e40e1819837e0570dd80843780658de815639504001c40922b109c06b80181ad0c786a40681a701986940741a301293340c24be07012d813a4b204d92c01be4ae0071eec6ec1b11bc8f207123bb1c10ecc6fe3af1be8eb46f83ab1bd8000ea43610d5029474001b,
0x46321a618b88504f40162cb8178b120702c384b44ee1d524902349080a724101902e40040bb8e504f215613981ac2ea1150b7812c4fa06d13a816c2e200f2c500d890c0352cc008492801a03500182f23ab13f8e2cf0e38c0bd8e280de377000091828437e1c00e386b813b1c881b07060701d400584f605113b842c4fe38b,
0x42da4c103016f413c5bb04e16cc0e44af02f80ec064145001092403e03d1d388fc74a1431e2890c74c2b21c68ed87023c41c38f0c70c3bf1c20ef47063b51c00ecc6fe3ab1bd8000ea42460d68284752001001849c01222c20f828c8361de083002000a3b108684f42160e608482fc21e0000038bc463415738f838c64e0fa,
0x47200a51d00d807100a31bc0000ea42460d50ea07b249501b91e807a0701d40e080765be0e701b46f44bb02a0e4002234f06d17300b245303d932408813a0028d741b813d07205042e413f09b95942a224000d89147680360138e3c05c35b0488d5c0d235503f8e0403037f0370ddc0b834306500e47645cb050131c07e4c3,
0x40e006a0360f2400817703385d41d817303205c405216f03e925013048b0b4120c20847f02391f412e06c00301ac0421791d585ec71406f1bb80006f037a1bf0e1865039103816607843d924a80dc8f403d0000dd87223420388ea400e0a11d4827c7440a51e906a87500a31bc0000ea42460d68efc00e09f1d102847521ac,
0x400037c2dc8f5c0aa2b21c68000b6c37b1eb06a056438d0000de8b6e3d00230ac871a0002da0de479e05c1590e340005b21bb8e2c02c27f1c580004f427413c09d84e427c1bc803036237900006b83501a60d106a83481ac1c500102f638a00005e02e01740b705c82ec378003828c6f0000052027814037700301bc6ee000,
0x471a0002e50e3c7d20d51590e3400038c2e48fa00782b21c68000b8c38b1f3813456438d00017107123e60ae8ac871a0002e10e1c7ca2231590e340005be1c18f900762b21c680007045bf1f1806056438d00016f07023e21110ac871a0002de8e007c006e1590e340005ba1bf8f644402b21c68000b7037d1ec007056438d,
0x400009f25996dc6f80df1d68df00004b00528fc41bc3ad1be00001425b51f8026475a37c00002849623ef0398eb46f800004f92c4b6a37b0070eac6f600025702947dc0721d58dec0000a12d98fb40be3ab1bd80001424af1c6825056438d0000e50ba23ec0d68ac871a0002e60e447d60111590e340003902e68fa805c2b2,
0x41424b91fc80c076a380000027c9725bd1bf827476637f00012d814a3f804e0ecc6fe00005096ec6fc0381d80df80004b50528fdc2d63b01bf00001425b825a0fd803c3b01bf0000b7009f1fa805076037e00012d013e37d04d8ebc6fa00025902947e81061d78df40000a12db8fcc0443af1be80001424b31f9026875e37d,
0x49863830840ef470600005097148000601de8e0c0000a12608ffc13e3bd1c1800013e5c52608e082643bb1c100001425c31c082e876c38100012ec14a3fe0e70ed870200005096f89743fd0240ed87020002df027c7f803e1db0e040004ba04f8e002d83b51c000009700a51fd827876a3800000284b7a3fa01c8ed4700000,
0x402a3c41c3800099009f1c302807863860000284b9640701f8f0c70c000050931c80c0751e18e1800009f263972c70a0e21e00e140004c505290146583c01c280001424c42e410101c23c01c28000b9009f2018160780385000131013e38409a0efc70800026102948041331df8e100000a12e390040e83bf1c2000013e5c7,
0x471800013985dc8201d63c38e300002750ba903c3aa7871c600000e02770b990384b27871c600004e61732068d78f0e38c00001c04e616f1c48184790389000133414a40c03b0f207120002e8027c8160bb1e40e240004cc04f8e1c2dc3c41c380009920a520501647883870000284b984c820480c4788387000173013e408,
0x46f037e1c309d04f427c036906079027d0368ac41640003a906b0b9a5991ae0dd82707bb1bb00005621af20b8d98f763760000abc35a4161b29eec6ec00015486b47181743c38e3000027b0bc90543b07871c600004ee17920a05ccf0e38c00009d42f24130eb9e1c71800013985e482410c3c38e300002790bb90441ca787,
0x46f227320d09e483206a1e481b48301751ed85e47560001bc0df87003861c40e380e027413d05c02ec27c1c48de02de3890b990342f23ab00001c02e01760ba09cc8343780b982342de0ed249817891a12e2cb086cb201580000e2071c1780b805d82e806b13c90646f22770d289e442e2730d1161c39058f124960416e000,
0x476010f0001c7c01430f1ee82947a41aa1d406b477e0003a9091813c27d206804c41a077105881842219510786502103ca29106c8a381b118d016862800d25d0ff49683f62df8f8cb723d71c180d86fa02f1098024004001003800ce3e00a0028e740001ab0508020b0858a0358f6c11816e1bc12140e017320716202aa276,
0x474a1431e2890c74c3891f3171480038b1f3971c80238f1f4972c80e35c1bb16607843791e796d47e037b1eb16dc7e637f1ec96ec6fc3871f2970c7023291e60c640244b91fc8c4c0204b31f90c9c02e4c72030c840584c11ff81c47523771c596cc7da3431e98e407d45cc1d50008002007001801473a0a01bb802403a413,
0x47e64b31f916d47e05b31f68c3c7ba0a01bb82947a4007001904c76010f0001c7c0141aa1d406b477e0003a9091813c3b41da0d6c0d83570688d541f2597097964c2d259108281b079206b1ed962c10434f0dc96141025570cd0d2410824400d95447462410a895901b803601380e47a203b019051400424900f80f474e23f,
0x40d63aa1c485c401e1771e0925003406a1e481b483027d20689ec1f627502d96607840711d48d0c7a63901f50ca4798002000973075438f1f48c9c02e3891f30c840583871f28e047c43190090dfc7b237b1eb0c4c0203791e78ddc71600900e801473a5cb203931c80c5c520013047fe5c31c096f47f44b91fc96ec6fc5b7,
0x42e63d50388f0c6f83d72dc0fd462800d0d50ea096837d1c80fa86b80b22e6102013c3b41580f2035a3bf0001d4848c27c0b78f046f01771ca09cc0d616f02589e40d417501589d40b6171007962806c48601a961005e48000c966004249400d0df07ae5b81fa8e087c65be1fe0e407d45cc20405e475600004f89f00e0172,
0x40060031c980247a810f0001c7c01431400692d06fa328005932070c32401693107080000d5827c0da1751ed8eb06220aa083002096237b08583982120bf2da0f3c2740051bc025c28226209e843827e1dc23e01f428a0020a18f1421a3bb0048f5021e00038f802865000b2640e1864802d2620e102f23ab0360f240d63aa,
0x40e23c31be0f5cb703f518a00343543a825a0df47203ea1ae02c8b9840804f0ed05603c80d68efc00075212309f02e240d004042c2fc1090be841c2f842b094109c2be4251178c9c02e32308c8c840584c71c2930c7064c11c117287d25c61f397107cc38e05c8e280ba38805c12481de48e077123022c10d1dd8010002007,
0x4b96385228813898c0171a683f464c3af2de8e846260102598df0b8c3e72db0f5871405d1bd011c27e17924703248fc02911f8e942863c51218e9814a3d20508e74008001003800c0063930048f5021e00038f802865000b2640e1864802d2620e100703b61a406a407a3a71a706a8b7c3fc0bc8eac0d83c90358ea82e63d5,
0x4e3e00a18a003496837d194002c99038619200b498838400006ac35809f03685dc7823dc13a0e504f241113990402ec3780b890342ea3db0b78f040d83c90358ea82e63d50bc8eac0e23c31ae02c85603c80d68efc62800d0d50ea096837d1be0f5cb703f51c80fa8b9840804f0ed000075212309f081c3b91ad8894276028,
0x401a4b41be8ca00164c81c30c9005a4c41c209f081c1751ed85dc7821aa1d406b477e09e1da0000ea42460368c487723b909d80a027e0a522881388be0db01e8e9c47e3a50a18f144863a60001d4848c35a1a600e47863d61bd011cb6e37c23f031c9640101890f6814a3d20508e74008001003800c0063930048f5021e000,
0x41921701bc0d3408a16f04605e475658904412140e235b03601c43941730468e047c4597097924c1725bd1bf8e3c7d24b8009172c70a3181d9931802e20d057842475a3261d7946c1ac03b019051400424900f80f474e23f1d2850c78a2431d30e407d45cc2040434776004000801c0060031c980247a810f0001c7c014314,
0x405a1aa1d4131070809e1da0000ea42460368e0c00a13f05284ec0f845f0de9164376562067957033824400d850478c2410a884f408256406e118010c03601380e478635507c964420a3891f317147044c00160c8045e4240be041801010b1cd084423652b07f0c8c2324c31c18d706ec5c61f3966013038a02e925401e48e,
0x402431105513047044b91bf92c46f65c41f316f07c45b41e78e201703800388de012e48c076921011847c03e85b86f01731ea85e47560710b305c405247f0238dec7ac5b71be12c80203121dc85dc7821751ed884c0121ad1df8434776004000801c0060031c980247a810f0001c7c01431400692d06fa328005932070c324,
0x477e37c1eb96e07ea3901f5173081027c20705bc7343821f196f87f806d1c18dec7ac5b71be02787684b200806a87500003a909186261740b901c07723c903580d40e2166243812c8fe2850000e0c0d837a0b78e680ee20c00984200102110a7083c12410b060882c3265290af148416641d04a841c7585191140c84058319,
0x40201aa1d40000ea424618985d02e43a303d84e800a4520dd04fc1485570cd113037024400d95447461411e304f40f224108e912c1fe54f0800d1c2445830b291f818e0381db05d86f034e0410d2010235c1bb05c401e58a01b161005e598010925003406a1e485e4756145001092403e03d1d388fc74a1431e2890c74c1ad,
0x4b6e37c25900403543a81be0f5cb703f504f0ed00da3830001d4848c3131d305980e03d523f87c80001ab04f8de82e63a51bc05e429617103185dc23049906e920410e49501b81c07723601c40df07ae5b81fa8ca00164c81c30e407d45cc2040e507d85d020585bc7343821f196f87f806d1c18dec7ac5b71be02787684b2,
0x4b9840813e10380da3831c78fa4b96385263005c64c3af1c08f88b7a37f25c00486303b30848eb441a0af28d8358008001003800c0063930048f5021e00038f802862800d25a0df465000b2640e1864802d0d50ea098838404f0ed06263a60001d4848c0701d18f240d6019038859890202b23f87cc2e83a30b98e946f63d6,
0x48165cc204132070c5b81fa82787681aa1d40d807100003a909187063c31a681146b606c2c481c0b2e05e24202a092411701c0ed82ec3781a702082de04b1a402042ea02b1ae0dd82e200f2c500d890c0352c200bc9000192cc008492801a0350f242e63d50bc8eac07a3a70d68efc6f83d72dc0fd47043e32df0ff07203ea,
0x49020870d50e407283ec1c80fa86f83d70528fdc35a3a22e8102c9983872e610209903862dc0fd496837d01d80c828a002124807c07a3a71230e2000075203885d02e409f1c18e0c0007521230e206f01790a585c40c617708c05d409817303305bc0ca49906e920410e49501b81c07463941f60e407d43280058df07ae5d0,
0x464202c18c80486260101bb8e2c61e0680028e7498e4062608ffc9723f92598fc8b663ed2578e341403770528f4800e0032098ec021e00038f809848c38804f8e0c00075203885d02e41ab1c3858c06c0271b0852c0721bf0bc0de08c83b72b40e90ac82bc0bb82982e20630b7862465814d194002c62800d24c83746ba3ba,
0x44e641213a904c4ee41413d905400007104f06a82f23911d28ea46ee38b1a18328b663ed2578e34140377052828800007104f0e445601ad1d201e034838a0520e400001aa154068834c1a80d706b07463d30d683287203ea1a10318b984090bc0de099200b0bb81282e20c40b7830c0040011948f308f403d004807464e017,
0x47da4af1c682806ee0a505106b07482b11740d7051c4940e597347d43911d2800013c0710d505e47463a315483483520a10d382283460890d78124b6438b0520e406ec3de15388985561ab15686b000007104f06a8b981ac1d20e8c3520340d380cc3460250d7812495c3ee0520e4035a3a415882c85521231ae8f2cb983eb,
0x471e001002815800602018701288f403d1bb8e3c0120be003800c8263b00878000a2e39e109802400071e03885dc74c3bd0d68ed41483770508fb455a0d4155834cb983eb2db8f40b6438b1c8072c6f61c61bb00f492a00f23f00a48f60c400001c413c1711d18e8c00007104f06a82f23a501e91ec18c3771c58d0c1945b3,
0x4b7e3e32dc0f60b6438b1c880dc7062461be071c6ec03d24a019890c18a24080a88f60ea00001c42e63830d50d3c31c2b005112ec7fc0a41bb86b07480a11f697347d45be1f216c871639101b8e0848a37601e92500ca48702591ec18616e1bc05e474a1711d186ac70e09f1c185dc74c71f01309187100003a901c42e8172,
0x43583a41570e4835e0490d58f4814837704f900c1423ed15683505560d3154834854e0fc2e68fa8b923e82dc0f60b6438b1c880dc71a24d1be071c6ec03d24a013092018b24080ac8f60c50ba0e3c00075203885c870e4160d60e9055c3920d781243563d20520ddc13e3fc0508fb455a0d4155834c5520d215383f0b9a3ea,
0x49140ec00005d41481ab0368e0c7b609e1bb86a87200a51c186b478e39009801b07920a11f68ab41a82ab0698aa41a42a707e0e3073006b02796c871647b062925009800003805d46ee3871c506bc1ea1a503c06a41421a7045068c1121ab1e9131480a0001c68a985502aa15606b014a3831c385cc7060003a901c471e416,
0x43281081e5148836451c0d88c680b4314006800800200900e92e87fa4b41fb001473a30f1ee82806ee09f1fa96fc7c65b91eb8e0c06a37d00c81a879206d1c186a87200a51ef801c006213004904c76010f0001c7c04c2461c4120405648708a8ddc70e0711c78000ea417515406b07163810500ddcb843e504f8f6c70c168,
0x40420391d9172c80e5c5200170c7024b31f901a87920a01bb81b46f40a51da827c7441ac1c58aa42465cc1f580ec064145001050c73603d1d3843c00071f013091871047d142120405648314312143ea48708a92281d849207789d481e17101491fc3e63771c381c471e0003a905d472238300988340ee20b103084432a20f,
0x423c54f11a000c72244a03c8ca01f632707d0c7c59e13c00289e871217705304ec0f631a0cd89f40da1410a384fc14831407b91481b45560dc8d7476c44c0b0154010834e02a0d200a64ba1fe92d07ec59702f163c4905bf1f196e47ae0360138e3c7d23891f30e1c7ca34703f0e0448237f11f8de438638301a8df4032598,
0x40e238f0001d482ea38b1db0d380a83480298d700884ba1fe92d07ec4c820480e4764145001050c73603d1d386b07bc3771c3827c8105cd1f516e47ae37d00c92040565bf1f18e0c06a48708a81a87920711c781b42604940260e447060003a905d414237a00404244d610d0a0842c1ce10709f90885ee416092802075e313,
0x479216f1cd05e47560711c785d47160003a90de82823481be8e0c0d8383002850428a13f0a204f422413b07485140041431cd80f474e0003a9111c6f40fd1a607fc5603bc25c0fec1483770508de8b7a3e01c0890455e4161548e300d43c90d60f7813e40815686b05561ab03684c0b9a3ea1c88e0c6ee38724a013090a1f5,
0x40da38c1bc05dc23017303305bc0ca4950980ca016056406e0d700884c82048e447d62461c405e47560711c785d471617101491fc08e37b1eb16dc7e60a01bb827c7440a51f712bc15234305a911c6f40003a906b406e06d2e60e1c6f01771ca05c46e82751ee09cc0d627d04089e40d4173015162806c584017920003206a,
0x47440a51f712bc15234305a911c6f44c90220d7410c4610208000ea41ad01b84f46903831c18e087c637c1eb96f87fa5b81fb12ec0a84b50298d3c1b43490b0114c3d244d0a38dec7ac5b71f982806ee09f1d102947dc4af0548d0c16a4471bd01b47180003a906b406e1411c38fa87223c72e60e1c0e238f0001d4835a037,
0x475e32707d0c5c4280031c8965c0bc5870968c682ae32807d924811a48203209e87121721bc05dc7282790ab09cc0d610f0001c7c04c2461c405e47560711c785d471627502d8000ea43781bf0e0070c3881c701ac6245990b809f02dc3152c58e487ae5b81fb0df479a4b502981c471e06d1c60e407d45cc20482806ee09f,
0x46fe3d92dd8df87023e22de8fe870e3e52e18e047123e62e2900071e3e92e5901c14037704f8e8814a3ee25782a46860b52238de80d43c90388e3c0da38c0001d4835a03709e8e2472827920889cc8201761c480007103801c709d02e00701bc0e186fc27c13d0e6001010b07384344ce109133041c3bc4160929068458008,
0x488e37a25d815069e0da22981ec0007520d680dc2763911c18e604f621618d066caac1b91a701509743fd2df8f8c7060362c58e486280f72a802106903830b784384fa06d13a816c2e200f2cc008492801a1c80fa8b98409264811062611e1ae8218a9e23423081048940791230e202f23ab1bc8f3cb6a3f01a381f89663f2,
0x442600938f80982f23ab0ba8e2c6f23cf2da8fc06fe3d92dd8df87023e22de8fe870e3e52e18e047123e62e2900071e3e92e5901c6320f81230e20aaa0d91a6810c9723f922800a02de39a1bd8f58b6e3f313981ac4f215613e8208b140360350f240e238f0368e307043e32df0ff414037704f8e8814a3ee25782a46860b5,
0x40040081c9004c41a07710585c04220f6107853c2103b129782d00080010048f5000639119206746280f72b008e8aa00841ac03d069005326210109683f619383e8b923e82dc8f5cb2e05e1c685a86fa01924902349221f824080a863415719403ec2e437813d0e602ee3940b8803c4ea3ce2cc008492801a003800c21e000,
0x44ee39203b8830026108004083c12410b060884429c20b104148416641d04a94a42bc10f000084c01210d1dd8000e3c318190002020c0051c8802021211108685042160e708384fc8320d720b04940103920018e4421e0000001c7863032918d8c4862a398057883076651b06b042475a004000801c00600038f0c60652312,
0x40040010028e4420e3ac003800c21e0000001c786203181900ca462a0081cf0eb82123ad20c04986263be001000400a3910838eb00123d419206746280f72b008e8aa00841ac03d069005326210109683f62e48fa0b723d71c6892c6fa02f2ca8b54b0a0b1003800c21e00038f80980002470d680dc14206b1880c60640329,
0x4e3e0261230e202ea38b1a281489623ef1bd8f58b6e3f31a6810c9723f91aa81fc9823ff0500ddc13e3a20528fb895e0a91a182d488e37a0350f240e238f0368e300007520d680dc27639e00404344e010b0f1842422210708810b436841906b802073c10f0000000e3c31018c0c806523151c88eb82123ad20c04986263be,
0x435a0371bc8de44ea3dc13d86902e602a2c200bc9000191be0f5cb703f625a814c6920842a883dc62a39113b8e486500b02b203706b80442641024b9a3ea1c88e0c4fa08213c85584e606b2c500d82de39a1c10f8cb7c3fd1908ad497605418c83e06221972ae86ec69e0da2aa8364a9a30422c01f08a607b22800a0890040,
0x40041431cd80f474e0003a906b470639413990404ea3dc0bb0de02de1dc0b885e44fa08113c81a82e602a2c200bc9000191be0f5cb703f625a814c692160226829027c00509d8e7827a3890a08e1c0d43c90368e301403770528fb895e0a91a182d428a0020a18e6c07a3a70bc8eac0e238f0ba8e2c88e37a04f8e88000752,
0x49241172b1048498c0171930f002ec3780b8803c2de04b24a006890c03513e0ea848c3880bc8eac2ea38b0b98f543543900d68e0c14a3791b00f100e238f1c10f8cb7c3fc1c80fa8b984080001d4807209f0358e1c7401ab1e90000ea43610528de48180a41bb933031e0a11d90d8078803801380dc6f209f1d100ec064145,
0x47023e218c0e60b7a3a1189804096637c2e30f9cb6c3d61c501746f404724703248fc02918d01689743800048f5021e00038f809848c38818a003496837d194002c99038619200b43543900d68e0c9883840360f240e238f0358e1c13c3770528de46c03c40001d480720a013e85c471205e2cb01b071e3e91ad02d8b96385,
0x421e00038f809848c3880bc8eac0e238f0ba8e2c3543900d68e0c14a3791b00f1000075201c82806f639119080b063201218882a898238225c8dfc96237b2e20f98b783e22da0f3c7100b81c001c46f009724603b490808c23e01f462800d25a0df465000b2640e1800071e0d5827c0da16f1c601146980852c48220aa80f8,
0x474e007001904c76010f0001c7c04c2461c406b47060003a900e46fe0852aa03e069a0fd18c0e60b7a3a1189804096637c2e30f9cb6c3d61580f2071405d1bd011c4fa38924703248fc0290b80de02de38c0bb8f040d83c90358e1c0123d4194002c64802d18d016862800d0b98f549903862620e1097438025a0df413c377,
0x47e04af1c6904c76010f0001c7c04c2461c401c471e1ad1c180d804e03d1d380ec0640391bf8000ea41ab0508de477013f03d04ec08045b037913c1b044902b8d5c44834b1108d1443a2b01e409f47a2002000802403a30f034171c8025bb1bf16d47e04af1c6801473a0a01bd86a87200a51bc8d80788145001050c73603d,
0x42ee3c138f809848c3880bc8eac2ea38b0b98f540e238f04f0ddc1423790d50e4035a3830001d4814837a0368dec7845991bb0e407d435d06e173081256505813240163291e6002403a32700b8c840583871f28c6402437f1ec8dec7ac3130080de479e30f034131c80c4c11ff970c7024b91fc96ec6fc5b71f992cc7e45b5,
0x404c2461c405e47560711c785d47161ad1c180d804e03d1d380ec0640391bf8000ea40a41c08ed86b83761a702086900812cc0084b140362c200bc4f83aa01e8e9c07237f0b98f540e238f1be0f5cb703f51c10f8cb7c3fc1c80fa8b9840804f0ddc1423790d50e4035a3830001d4814806b1bf00a42e037823f811c2de38c,
0x47305bd1d0953c41635c1bb17187ce313008166013038a02e92cc6f849500792381925b61eb05c06f037a1bd85bc7181771e081b079206b1bf00247a83901f50ca00163240168e087c631a02d0c5001a0031c985cc7aa5cc204132070c4c41c216f87f84ba1c012d06fa09e1bb82846f21aa1c805140041431cd843c00071f,
0x470234305a80d804e0391bf86b47064471bd05d47161791d581c471e4131d8043c0000070019c7c04c2461c400f474e03b0190000ea43760c1917c37a1400028d6c0d813f0a4165c25e45106c84ec7c238f1f48d3408a27c1e4172c70a5890440ac45c013d02095882424c600b95501f03811f10d1c36a4600430c9875e318,
0x42060051cf81b07921071ce01ac3821761bc15fc4221731cb85c472c16f1ca89f07902111cc8e444043830798e0031a37e0570df41203760210de019637a0558e282983950400ac482e1ae1c506a40681a701986940741a301286ac7a44cd20613248144c220112ec7fc4b81fd92d87f04b51fb92c87e84b01f892b87dc0a4,
0x46f40000d28de404a4ae1bd000034637702481c06f20a41bb800035e37b1f702906ee0002570de87201ad1bc06ac6ec0000520ddc01471e1bb80003563761c71d486ec0000380de40a07521bb000035a3780119d486ec00038f0ddc75c1090a1906045642c18080200020030100c3809432908c0c5414c47a18d9254260481,
0x8e283563760d48df434e37c0d68de03463770d78dec34a3790000de80684ae1bd000035237d01992b86f40000d38df00744ae]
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
    (rowVec 5 1) (rowVec 5 9) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 3) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 fn0 t → 7 ≤ t :=
  essential_drop ⟨2, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 6 2) (rowVec 6 6) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 3) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [2, 3], Gate.mk GateOp.and [1, 6], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.or [1, 4], Gate.mk GateOp.and [5, 6], Gate.mk GateOp.or [9, 10], Gate.mk GateOp.and [8, 11]] 12

theorem upper : HasCircuitSize 6 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide⟩

end PEqualNP.Outside.V_meta_75654__k7

theorem PEqualNP.Outside.V_meta_75654__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835209785330888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215835209785330888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_75654__k7.upper, PEqualNP.Outside.V_meta_75654__k7.lower_0⟩
