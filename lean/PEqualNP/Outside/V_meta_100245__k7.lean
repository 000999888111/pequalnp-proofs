import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_100245__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340266789792674744604894675253682241536 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18374403900821209088 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4008624128 : ℕ).testBit (tableIndex x)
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
0x4000000000000000000005400000000000000000000000000000014e000053000000007102602940000000000000000000000000014804b00000000e00a303780000000a2000012800000001d0284140000000000013e06e0000000000030000000000000000000e400009e01600e005e06d00780ac0020070028010018002,
0x40f003c01d800000000000002b40000000000000000000000000000007700002b000005303b01d4062000000000000007400002ac00000000000000a4000000000000000000000000e60aa00000000000000000144000000000000000000000001c8000000054814009e04e026800000000000000000000000000000000000,
0x40a800000000000000000000000000032000000000001a000000000000001e8000000000000006400000005800500300130090044020000057800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c00003c8000000000,
0x4000000000000000000000000000000000000000000000000000004a000000000000000005b000000001500001f40f800000000000000b500000700000000000000168000059809000000000000000000b200002c401007b00000000f400000000000aa0000000000000000000000000002300000000360000000000000000,
0x40000bd0000000000000000000000000000002f000000000000000000bb000000000000005d000000000000000000000000000000000000000000000000000000000000b9000000000000005c000000003e00000000000000000000000000000000000000000000000000000000000000000000000000000000002dc000000,
0x40fc000000000000000000000000000c8000000000000000000000000000000000000000000031c0000000000000000000063000000000000000000000c500003101860c2060800000000000000000000000000000000000000000000000000003000000000000000000000000000000000005f8000000000000000017c000,
0x40000260000000000000000000000000000000001a60d2068834000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf0000000100000000000019c0cd000000019800000000000000cb0000000000000000000000000000000000000ca06481fc000000,
0x400000000003701b60000000204000000000036800000000000000000d90000000000000000000000000000500000000d800000001ae00002c00000000000000000000000000010000000000000001ac00000000000ae0000000000000000000000000003f0000000000000000035400000002b000000000000000000000d4,
0x40000000000000000000000000008400000000000000280058374000000000000003a0000000104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b200000000000000000000000000027,
0x40000000000000000000000039410c00000000001c8000000000000004500000000000000718000000000000021400000000000001c4000000000010800000000000000e1000038010600000000000000df0220000000000000020800000006f010c000000000000000000000000000b400000000000000000000000000033,
0x400000002e800000000000000000000000760170000000000000000000000003ac10e000000000000005b07500001d200000003a01ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000073000000000000000000000000000000000000,
0x4000000000000000000000000000000000000000000000000000000000000003dc0c00f6000000000000007a80001e8034000000000000007983c800000000003c400000000000001e0000000000011000000000000000ef00003b805a000000000000000002f8000000000000000000000007681780000000000000000000,
0x4000000000000011a0200318000000000000000000000000001880000000000000000000046007c0c20000000000000000000022c03c08a000000000000607d80001120fa01a80000000f900000000000f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x40000000000000000000000000000000000004000000000000000000000000000000000000000000000000000198000000000000008c0ff00000001fc0000000000044017000000000000004800841fa000000023c000000000000000000007e00a411c0000000194000000000003402c00000000000000000000190000000,
0x400000000000000001130000000000000000044800000000000002220000000000000110000000000010f087000000010d0000430000000000000021600000004282120000000000000108000000020e106000000020a091082040c20410100000000000000000000090047000000000000000000000000000000000000000,
0x400003703581a80d206804d8268132098094049c24c1250000000000000000000000009704b025412812409184881260670000484092092001800000012001b047c23c11d000000023811b08d046400000008c00b801202a000000022e11600004540000000000000000000000000000000000000002280000000000000000,
0x400013e0000000000000000000000000000000000000000000000000000000000000000009e84f000000000004ec00013a04e01b000000009c84e026e136000000000000000004d40000000000000000000000000001c13409984c82621300978000000000000000025c12d096000025612a00004a40000000000000000000,
0x10a105042800000000000000000000000000000000000000000000000000000000000000000009d09f80000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x420e4be0a1800058614908292f828600016085201204be0a1800057e14708f177c284000101851823a5df0a1000027614508e177c284000035851022a5df0a1000097c14308112e820225a00512f420600608b0a301d24bf04815e806a03808b8af81f45ac08f81a82364b308212d420c4b708492e42184c10870000bbe142,
0x4af403515f851c0d614409d851459414d1608520bbe14200016b43ee14308a12f828600016e054c2264be0a180005ae15208912f828600016905442224be0a180005a015008812f8286000167853c21e4be0a1800059814e08692f828600016505342164be0a1800059214c08512f8286000163852c2104be0a1800058a14a,
0x458e14b2ef85080005ad0fd855400013100804bc0d638600281b000606701081a411613509604cc25446106d11481a813902404dc00457a01a87dc28613b0a28afc28e06b0a20b402a02c30a4977c2840002d687e42a80051c3803c0d800309700000ce00c034822826a12b09984a426212822d83588a00d309c812026e002,
0x40ce00c22f03648b60d70fe01b03f61550fc85503ee1430ff824426e00210084802720482bd00d427614515f851c0d6144167853c59414d10185180005ad0ab0000266011098826c25e06b1c300140d800303380840d208c09a84b48c20db22b035427204809b8008af40350fb850c3f215409d851457e14703585105a0150,
0x42aa1070aa000051a03a01a856001c1cb06907241a21c7068071419e1cf0aa800039843a0a301b03fe1330fe84c83f61310fc84c03ee12f09c04d04061462ef8508b5a15600008002ae11a2d685580001cf0aa8464b5a156000041c2a81182d685580000390a1800026a01209984e426209b09781ac70c005036000c0d208f,
0x46c20ee01b002c06a15815582dc53e0b514d82cc5320b101d84f074a1001cc83f872a08e1c982345180af0360034b5a156083855007214316e054c5a0150166053859414d2ef85084001570000e1c27215901b073001c104003072c1861c9061071c1821c5060040c09e10102703fc09a0fd02610701ce35407316b42ac1cf,
0x40fc1c503e907018842e06690c019c428064841c2a80390a180004b628c1338a644da29f13789e45561cd0ad001820613808084dc1fe13607e84d420e15400007103941c80e3041007615807c00e806c37205716b42ac00013c8aac39a1050a300d82080060e6051820607707e81d820207507f81d08760f71b383d06c60ef,
0x407032301700d80160ca00200d40580d109f833c27c0cd09e8d84060356038801c0520d300415ec00429800491680182680118e500502c10a408002ae0390a18b3029c2ca0a6800026e25b033873020803a07e851800c10101d83fc07410302903f40603660198d8005803400580ec2b01050a300dc1d01c706587240fe1cb,
0x400601c19401b464602e12d005c00e0292bd800826c000099804426201009a804825e00f09c85642761450000e1c4c000806585700080cd051832c09400006903381a03300ad801019604a0668288662084197820c0000d213389a419c0d0004856007825c0208e2411200400091400aa009042000c03828e0430cc0094324,
0x44b4017146809489e034133001c72401514c00248b400c136005073001614f00988c0021137009073404513c00f426c000099804426201009a804825e00f09c856474804615501008d8047161852458a14a100055c07214316e054c27614516905445a0150165053457e147166053800038703384100740ff0ae800400a059,
0x400413600004cc02213100804d402412f00784e42b213b0a2800070e26400403342b800100280c800601c19300bc646037066001019615c00485604be031130814c7160601c681848a403e22a015852005b149017006c00b01a80cc1a214006782706ce03a1ad01c86b005000380a41a60082bd80084d00231ca00a039a15a,
0x400038703384100741010ae000400a043001807065804919180b8194004066857001215812d005c00e0290698020af600209b0000266011098804026a012097803c27215909d851400038713389a41a0264067057805419905c065c1743ea06e0fd41bc004000800c038195049064c0cc32301b896802e007014866c05a57b,
0x400e0292bd80084d00231ca00a039a15a12d005c51a02522780d04cc0071c9005453000922d00304d80141cc005853c02623000844dc0241cd01144f003d09b0000266011098804026a012097803c2721591d20118554040236011c58e14b164853040015701c850c5b815309d85145a4151168054059414d15f851c59814e,
0x401e1390ac8e9008c2aa02011b008e1cf0aa96b42ac1070aa0b702a62000ab84ec28a2d20a88b402a02ca0a68afc28e0001c3819c20803a0af0004012083002810800601c19701bc65403919180ac19c15e13180884ca0541c7818872206322b00fc8b005714a017452c05e01b002c06a03306885046ce03b1af01cc6b8051,
0x409a0fd0260d500b403a0af0a3404a44f01a041c2a82bf0a388002ae0001c3819c208146007072c1341c904c871c1301c504b840800c1010ae03fc2ba0fd0a307342b425a00b8a3404a44f01a099800e39200a8a6001245a00609b002839800b0a7804c46001089b804839a02289e007a13600004cc02213100804d402412f,
0x44dc02414f00984d801414c00244cc00714680948d80471d20118734045230008473001622d003072401522780d00cc00303684e84b401709b000027215903483e426a0120998044262010097803c39e1552d6855840015716e054c5a4151168054059414d15f851c0d614409d85140001fe1c3857000c103027840409c0ff,
0x42ac1cf0aa977c2840001c304142a600713382ac26c0001b0821c26607c09881ec53000909a81e825e0791cc00588b400c1c900540740360e6003838a0670e381a03920690e581a8276145100055c5a01501650534b5a1560e78554000138082819c28c00e0e581a83920690e381a038a067082051839a15a15501004f003d,
0x420604f08081381fe04d07e813020e15400004106aa14600989681501360000d500b413500d84cc03413100c84bc03028d0128e5c04038f00f8e2c03c38900e913c110068001819c28c03a01b073001c1cb03507240d21c703407140ce13900681b400a13b0a288002ae2cf0a78b1c2962c30a48b042902bf0a381ac2885ad,
0x400a042004809c66a07019500e464602b003802800025a136898819e146003040c0ee0fd03b04040ea0ff03a0d9c1ea3630780d8410e29e0130a681b0298004918004245c07d916801806600181a411044e0128a300b406d0028d5428c1050a9841c2a82000ab8b402a02cc0a70b2829a06b0a20afc28e0001c300ec2b4006,
0x42a02cc0a70b2829a00003384dc4b403707e858012c198015002404e19704a86541281930498c8c13a19b01680004b457a068857c0080cd04f032c09232902c8cb4086004000800c2ba0090ac00004ce26913680181a426013203381a015e00203340960cb0370cd008832e04100004ce26d06903381a00030ae8004006044,
0x41960a4069802033602d00015e84da0d0067001433019619a057800200302200140860090138cd40e032c0508c8c0560ce0af09940a82610298e440c638d03091600ae45402b0a580bc29202e0d7815435a054899800e39200a89a004639401409b002839800b001c0140d300403442be57b0010b242982c50a508002ae2d0,
0x459414d000019c26e25a0e680dc2c803f14a03b08ae062212031c71c022100055c58e14b000019c26e1cd01b898c2c603e14803ac8a60602100318714031100055c586149000019c26e1cd01b897c2c4055228822451c0ea1c400f083c0c5100055c582148000019c26e1cd01b89742c202a0c9819832a0bd06600107f80e3,
0x41fe03a08181481fa0301b300cc6c002c14c00248b400c14f00988c002108385505a0150100055c59414d00004100ce0350b0801019a02f06580e064e0321928104008001001857401215806785184c616312f85884ba161133001c724015134008c728028136005073001600380281a6008068857caf6002168054059814e,
0x400245402b114807c0030ae80242b029202e0a400b60cf04e0d680e4358028099800e39200a89a004639401409b002839800b034c01057b0010b142942c30a488002ae2d00a80b3029c2ca0a6800020806709b80181a00370e603fc2c600e0e582683920990e3826038a0970e78554b5a15600000e83981030b1001820203b,
0x4af600212d804c26c00009981f026207b09a81e825e0791cc00587280281c9005427200d036801420a15301d856859e14f100055c59214c163852c39e1552d6855820e15401c850c276145168054059814e165053457e1472ef850800038603385280080cb036833405e32902c8c9c064261029897c06238d0308e2c0c0004,
0x465a0431f983747f60e200200044d60b400185740121581cb83f019e14622f02004ca05413180885380f21c8818c71e06221603288b005722b00fc39400e14b017852805d0e4849c38e1260e284946bc0731ae014420000607f858c2061620e685901fa16001b002c06a161068857c1a600800380284d8014134008c4cc007,
0x428a0001c3099c19614c003040c15810102883fc0a00fd0388d941e235d02e8d640b635704304142a628f02a914411429101f114c11629501f915c11829d040117c11e06800181b400a0670a5041c2a806b0a20afc28e2cf0a788002ae2c70a58b0c2922c10a4000070c0370a3012c19800419a05781960490cb82e43320bc,
0x42902cf0a7977c2842c70a584ec28a2ca0a6800070c0fd066856000200304100140820090138cbc0dc32401c0c8c05c25d01e001c01425b00984d800013300d0e3c03e13900684d403639701004bc03038900e84c403238b00f01a000606d002819c29406b0a20afc28e2c30a48b042902cf0a7977c2842000ab8b1c29613b,
0x405e32301b897c062007005096c02619b01695ec0042660038e480c845b0048a6405836101809b804813600004cc03438f00f84e401a13500d8e5c04012f00c0e2403a13100c8e2c03c39a03281a000606d002819c29446302c0a840be03400580ec2b40370a30da40f00390a188002ae06b0a20afc28e2d20a88b0c2922c1,
0x426601a1c7807c27200d09a806c72e020097806071201d098806471601e034000c0da005033852806800b01d856806e146169054459414d100055c072143035851057e1471618524582148167853cbbe142163852c2761450000e181fa15d015065c17c19905d8ff81c83f606f80080021950490014064009013864c0cc326,
0x429406b0a20afc28e2c30a48b042902cf0a7977c2842000ab8b1c29613b0a28b5c2a40001c3033c2b0001001821400a042004809c66e0a619500e464602b067001019a15806585304dc024133001c7340651c901908c605822d802454205f14c80b06d20781b080c04c602200380281a6008068857c4b60132bd800826c000,
0x4582148167853cbbe142100055c58e14b09d8514000386195854817e4030728660054002000865c246005021002404e195091064c24233a0538ca8072323015898c04427305b0e7c1fe007005096c02619b01695ec00413600004cc03438f00f84e401a13500d8e5c04012f00c0e2403a13100c8e2c03c06800181b400a067,
0x42aa1070aa08002ae2d20a88b2829a06b0a20afc28e2c30a48b042902cf0a7977c2842c70a584ec28a0390a1800070c0cb0af001019a0a0065827c1a6008068857c4b60132bd800826c000099806871e01f09c803426a01b1cb808025e0181c480742620191c580780d000303680140ce14a06785600d614415f851c586149,
0x40a446203290a01da3600160e6c04829800489bc10a45a032000800239300380140822670a60cdc14a32401c04142a625d01e001c01425b00980d001603b0ad00dc28c0fd0ae802410226301104d800013300d0e3c03e13900684d403639701004bc03038900e84c403238b00f01a000606d002819c29432b0a916b42ac1cf,
0x400013500d84cc03413100c84bc0303970100e3c03e38b00f0e2403a068001819c29403b0ad04142a613900681b400a1070aa08002ae2d00a800e428613b0a28b3c29e2c70a58b0c2922c10a401ac2885df0a10afc28e0001c305302481c600703f800c1c903f840415a43007b0da00be2a002c07341901cb03f07140fa103,
0x40223860a600002661460080e18298000098851001e3860a6000025e1430b1040800c1cd06604040760ff01d10b81e63660198a7804c46007e8e6402826d02200080020050190cd409632601783300080cb0af002410232b0a9033c2b00fd0ae80d00160370a303442be0d3004001c014263011097c06257b001096c026136,
0x401057b0a180001a614701495ec286000003851827606c0a284d8294000004850825c1fe0a4977c2841360a500000d814500b8e182981360a500004b414404887f82920002bd850c00013b0a284cc28c1390a404d428e12f0a184c428800009b05282b83860a600003fc1490ac8e1829800009c85200243860a6000026a147,
0x432a0940c9824c3361482bd850c012142000034428e00406680dc19602e1910070004001002838466015b134852400e14600485084b4144069851c0000ce06805281641360a50e5429600013485241601360a50e4c292000133851411c2cc0a701b028a0001ca852c11a2ca0a681b028a0001c9852405a57b0a18000336148,
0x40020070a300242840050a2000c2860000a283804ce14519705200000050a200704b4144191851c0000030a181bc19c1430000cb829002b067050c0003230a385281a2147000033828602a0cc825832e095]
def c_P : List Nat := c_P_0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F c_K 13 c_P (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 fn3 t → 4 ≤ t :=
  size_of_unsat2 4 3 fn3 rows (by decide) unsat

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 fn2 t → 5 ≤ t :=
  essential_drop ⟨2, by decide⟩ true fn2 fn3
    (by decide)
    (rowVec 5 10) (rowVec 5 14) (by decide) (by decide)
    (rowVec 4 0) (rowVec 4 6) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨1, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 24) (rowVec 6 26) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 14) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 50) (rowVec 7 51) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 26) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [2, 3], Gate.mk GateOp.or [0, 7], Gate.mk GateOp.or [1, 7], Gate.mk GateOp.and [5, 8], Gate.mk GateOp.and [4, 10], Gate.mk GateOp.or [6, 11], Gate.mk GateOp.and [9, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_100245__k7

theorem PEqualNP.Outside.V_meta_100245__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674744604894675253682241536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266789792674744604894675253682241536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100245__k7.upper, PEqualNP.Outside.V_meta_100245__k7.lower_0⟩
