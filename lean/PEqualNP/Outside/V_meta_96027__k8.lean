import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_96027__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (25707454011224022775725454816429154143 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (1374463283923456799 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (320017183 : ℕ).testBit (tableIndex x)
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
0x400000000000000000000000000000000000000000007a00003a800000000000001d20000b400000000000000000000000000000000000000002a00000e800001e4000000000015800000000000000000e70b380000000000b3000000000000000002ca1640b181e01cc0a7053007401c018001001c00a01c0020004006013,
0x41560000bb00001000000000000000000000000000000000000000000aa07703b42ea01e00005d00fe05b054807c0fc0000b9800000005a0000000000172000000000017107600000000000b805bc0b2000000000000000000000000fa00000003ac0b007c02b81ec00016e0b685b02d600000005a82d20000000000000000,
0x4000000000000000000000005fc000000056800000000000000002fc00000000001ec00007a83d010217d02f02b00ba05c00005f00000f307903c41e0000000000000000000000000000000000000000000000000000000000005ec0000000000000000000000000000000000000002f402d0bc83bc00017800005dc000000,
0x40000000000000000000000000000000000000003120ff07f03f400000000000000000b20000000000000000000000000000006201f8187000000000000000000000000000000000000000000000030c0820c283ec1f40b1000000000018402403e40000f807b8000000000058060c3040af0c0860000000000002b8000000,
0x4000000085064400000000000000000000418000094190000063c00000000a00000000b500002d01660000c7000000000000b00000be000024842400018d084041c20c105000000031810408184083161010800000000000000000000000000000000000000000000000000000000000000000000003140000000000000000,
0x4000030087019034019f0cf000000000000002dc0000630ce86700000000000000000000031000007210d000066c000000000000000000000000000000000000000000000000000000004b086018433419900000003300000000000040060017865c32c0150ca8000328000013800005c10b0c9864800001700000000000b6,
0x4000000000000000000000000000001a30000000000000000000000000005c044434400000000002200280000684000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021e00000000000000000000000000000000000000000000000000000000000000000000,
0x40001b10d806bc0620000000000000000000000000000000006b822a11408984480001ad0d606ac35400000006a40000000000000000000000000035000000000000000000000000000000000069c00000000002140000000d3000034a000000000000000000000000000000420000000000000000000000000000000001a4,
0x40000000000000000000000000000000000006d4000000000000000000000000000000000000000000066000000000011a0000464000000000000000000003280000000000000000000000000000000000000002e810e00000000000001b408c06cc3640b900000000000000000218000000000045c0000000000458000000,
0x40000000e20224000000000000038600000007080d600000007043801bf00000000d400000000000001be00000000000bc0de8000000000000000000000008f8000000000000000037800000004780000000000000000000000000006411d0dd82ec0d206803382200001ba00006e43701b70db0000238000000000000011b,
0x411400000007283921c8000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000004c00000000001c700000000000be0e30000000000000000000000005e80000000000e2800000000000000000000000000000000000,
0x40660000000000000000000000000000000000a400000000000000000000000000000000000022c000000000000000000000000000000000930000000000000000000000000000000000bf00000000000000000000000000000000024a0000000000000000000000000000001d013400006c000073024812309104840001cb,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000270000000000000000000000000000000000000e68000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000,
0x411a12900004a03b200000000000000000938760000000000075c1180000000000000000000000000006e00000000001d6000000000000000000003aa0000ea0000000000000000000000000000003a61d2060800000000000001b400004f000000000000000007443a01cf0e7000000000000000000000000000000000000,
0x400000000000003c01df00000000000000000000000000000000000000000000000001de000000000000000000000000000000000000000000000025600000000000000000ee830800000000000000de12a00000000001dc00000000001db00000000000000000000000000000000000000000000003b40000000000000000,
0x4000000000000000000003880002680000f700000e002409983183da1320f607ac0000c501084c4000000000024011e00000000003d4000000000026012f0f480000001e80970000000050062079c0000000618000000000000079800000000000000321e50f200000000000f182383c40000f0800025a0000960000000000,
0x419405101e000000000009b824c1240000000000000000000000000000000000000000000000000000000000000000000000000000001f40f980000000000000000000000000000000000000000003e40000f880003e000004880ec3de00000000001920c809b0000000135000000000007206380000000000000000000000,
0x400000000002584000000000510000000000000000000000000000000000a1800028414106900001a20d000005003fe0cf09f833800009502904f800000000001cc19a1fe00004f43fa00000000003f813c09d87ec00013a00000000000cc0fd00000001f90fc000000000009c87dc0000000fb025004a00006584e03ea000,
0x400000000005201300340000000418000000000005400c000082c0000000a3825c00020a104800000000000000000000000000000000000000000000000000000000000000000000000208000081c00000000000000000000000000000000000000040c0000a300001a600003a081440800000000004060000a28808000201,
0x400000001b00000002120000000000000108809800000010800000000000a7853800000000000000000000000000000000011000000003e04d083c000000000002441c00001a80f429a0000000028000000106800000000006a8530132000000052c000000000000029400d000000000000000000001a81490090000000000,
0x400021b0000000000000000000000021a00000000000000000000432218000000000021710b0854428213000054400000002000fc1ac0000000000000000000000000000000000000000000000000000000000000000015000000000000000000000000000000000000000000000000000000000000034000000014c136000,
0x400000000000000000000000000000000112800000000000000000000000000000000000000089000000000000000000001118000000000000000000022200000000000000000000000000000000000000000008840000000000000000152110087c43c000000000043a000000000000000000000004380000000000000000,
0x42b20da04f08f813a0d911e88f047623a000000000000000008e447023711b011008604206c056046a15704e0558058155015800000023411985502a623202a008c462230117800000022e11688b045600000008a8016008008000000022901c010406e000114035c44e226000000000000000000000000000000000000000,
0x449c15a00000000000000000000000000000001802224d126092c494249000000000000000000000000000000000000000124091c48c00012289100002430000000000000000000000000002302901bc0dd06e028c0aa0a203b81d80ea0000000000484000000090400024011f80000000000000000000045050828013e0db,
0x400000000005781ca00000000000000000000000000000000000000000012b0000000000000000000025500000000000000000000000000000000000000000000000000000000000000000007806c1c8254129894800000002389444a015d07182940000000ae03882b60e10700000000000000093c1be0000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095c00000000000000000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
0x42c41610b0057c00000000000000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x44b00001d6097442e62812c000075425c1181eec4ae00015a896c45e7bb12b800036225a1171eec4ae000051896444c7bb12b8000c5025810e98884243180ec189443c00606b0d303d862710f9c7804403a1140e003fc6290a89d480a606e1148ed041a786118828845a61b109987442861f10a988442c62b10c0000f76257,
0x4566156158855455e15438f0088ea405315a896c0007872e8096044a62812c000079226711218a04b00001e1099844662812c000077e26511118a04b00001de099044262812c000077426311018a04b00001db89882a262812c000076a26110e18a04b00001d9098043662812c000076025f10d18a04b00001d70978432628,
0x414203f2e8096054e2680d8896875c25e051896475425c3dd895c7922670001e1c55226900892c002a0a4001868800209f01486a448a1a712186944845b309006bc1361ad01586ac05471e0111d480a60a101f97404b03ac12e828c4b21b112d0ea84b87bb12b8f244ce0003c38a9c4d00a515687405561cf154873854e1cd,
0x40021a700b06941c41a305212dc0120a4001827c0521a912396cc2441af04d86b40561ab0151c78044752029828407e5d012c0a9c4d02a913486c44b43b2130028c4b23aa12e1eec4ae3c91338000f0e2ab135000434a0130d1829096600c052000c13e0290d4891834e2442d9848435e09b0d680ac35602a38f0088ea4053,
0x445878713580004fe2691159e1c4d60000bd89a045478713580000de25800086a40281a70ae06941c41a305212e00100a4001827c0525b30918ab014a2ab1350aa44d22a7134028407e5d012c0abc2a81ab0150ac42aa1ad0159c780442b30ab06bc13675202986c44b43b5130828c4b23aa12e0ad44b63c91338000f0e26b,
0x405e4c200c829000a06f12c1eec4ae2b21350efc4ca3b2130000035e27713600000d6094036832cb121be2c106ec0e200e1bd820896600c1c0007c97000805200140de2583dd895c56426a1da898475c25e00006bc4ea25b0528ac40202af1260ab44962ab1250aa44922a712406b849a2b512d9eec4ae787135800056426a,
0x44e026e00001c04e626f00305e414417703a05d448217312005c447e16f11f1e1c4d617b13400000e027313700000da0950358250b1c1c42c487000e200e1c0007c9700081c3818497e02505200140de2583dd895c56426a1dd098c76a26100006bc4f226d00001ac0e606d039164c38c5860de81c401c37f01312dc01238a,
0x476a2611d709780001af0b889b000006b06781b43ec48705811f01ea0710070de41684b10088e080944ba010829000a06f12c1eec4ae2b21350edc4c43ac12e800035e16f12d8564ea60220bc828ce3e23313d007035a04613a896c4ee26c13c89b44e626f03880381480053c389ac4fe2693dd895c56426a0000ac035e27c,
0x41480050378960f7625715909a87742631da89840001af0ba89bc00006b10201b419848f07e120815c0710070dfc04c4b70048e2805e4c200c829000a06f12c1eec4ae2b21350efc4ca3b2130000035e17313680000d605103687e490a0f723f02b00e200e1bd820896600c1c0007c97000805200140de2583dd895c56426a,
0x42a04af019829000a06f12c0f244ce3aa12e1eec4ae2b21350000afe0702ce06bc4e601801e08e488e07a09d00102860da0a088f427e23c09e88e828a0070001d4868423f139003448e1b912286e04861b712086d847e1b5000092065a56813880000da1ff03581449140fb24283e00e200e1c0007c9700081c3818497e025,
0x44b8000052069c4ee003050826413e00b25d065c95e105051896476e2621d509700000a40d289d80060a101e027c0164b80c992bc2080a312c8ed44c23aa12e00001481a313a80043562500d6811835224f0d3857034a0e20d1829036225a00006b85602a61540ab85542ac05289d000006b10481b426e3940878ddc0bc4cc,
0x428445022389ec08803d062891801a45103f091414024304f890413c23f06d09240140003a90c6069814313d00182ee17c0ba81742e60ab0b881702de05b0bd89a000030e0bc11ec4f2003050826813e00b261067495e107051896477e2651d509700000a40d489e00060a101e027c0164b80ca12bc20c0a312c8ed44c23aa,
0x400071e1050c3c21200813f805c4221ac10786ac41a1aa10586a400021229a09f81d613a00211343d014104e84fc1b055008a84f40b0240006912c3cc2450d7890c35c14500389240140003a908f868c3480a1091806e54f13e80080721e301b878800003a01e1118a9434313e001028205709e815827607d09f82a0000144,
0x428448409f8e2c09a3830190e040505c702916fc07a5bd01a05ec4d02b21350efc4ca3b71310ed44c20000bc01c42ec0a1140800435e0050d6842014a0330d4841c34e1060d284143461040d88968f7625715909a875425c0000d083544af140005c4220b71078440a2c0c0002004841a0d700380d842603700181b08260e5,
0x497609925c80f000e03629a09f84260372180a0c21e04038f80a87922671df899476e2621da89840001ab0508a1003610d0b6842c2d81090b5841c2d400008710c050601b085815420e164084859421a16720d875c82a1d320b87548461db0000c4462631718f843801228200305cc1f816f05805d41f017107b923840a486,
0x400a10b143005c4220b7107844041a1a128b030041623420982984260370001c7861e008002841c4fc01200184ac00a12c00380d8a6827e10980dc860283087810000071e0040cb050a01b08581e420e0a7086839c21207821304a883c1d920e049c01001200184ac00a12c196868064619f18d866463219626680f898609a,
0x406c10f0201c7c0543ba1318ec84c03ae12f0eb04ba3aa12e000035609f13f004800606c00289f88260a600380d800071e187802020e27f13f882c2ae00038f0c3c010109144005c42223810788dc41a23610588d44260370001c7801010d14382dc42001728b030041e043106810841604120981dc4260370001c7861e008,
0x4514012001830400a08b21381e483405500380d8e3e02a004838c62e19225b802464419e26100641480030508a1013e27e051896477e2651d909800001ab0858a24024003036001450c41303b842803610713f842451010d143802450431e0cd0c583223120c70c4031a30e0c612f829a4b60a592c82904b004b92b8016007,
0x451410b144843450e31a0cc0c6032a00907192e80424b8004029000609f13f028450810f020001c06c71f0150edc4c43b5130828c4b20000d58a2c036109073041c1d0419036909425210f0200c543204b504c0c843364c101a843450e71f01500241c60a4001828450809f13f042c5120a312c8ef04c83b012f8000356005,
0x40d62b002316c80721ac0008dd80481af00701c008a27c00e09ec14627906e89dc1b827506d89cc14447b079868c02a4b100886940264b3006069c02c4b700486a40284b80040ac84d41ab14586c44b478713589fc4d23b51308ec84c03ae12f0eb04ba0000528d082f227e00d841c14e10903c107825041c0930008024005,
0x469e3571a680dc4e8274157872c56206b156848c556122154848454e1200d78178b6403915909a800030e257029468437714481ac5600462d900e43580011bb009035e00e0d180549620110d2804c96600c0d3805896e0090d4805097000815909a835628b0d8896876a2611d9098075c25e1d609740000a51a111e80e2284,
0x469e3441a30d286a43571a68a300882460068508008245032090c10a13f02c890406013b03e156c0e2553047913c11c54f02791243ca03800100f426414102d04f403c03b007851400e2490050000ea423e1a20d186943521a680d88a228a00204fc05814305484ec03a14102d04f403c45a01d1148046450010000028831a,
0x41d414102b84fc0f613d02b111803013b06f000028830e1a108f807a27b00689140c8241018091c3662430d8956c0e254f02795543d60001240c6447c3461a90d3007227400205040fe13d02c115c18c44b06180e000403d00c111c4f61430b984fc15013b03e914451403713a00ec01e14500388fc4e40003a90c68632342,
0x44d816f12d89f02b21ae00086b408c03b00789240144b504c12e80424bf01293080321a300a92c40221a500992cc0181a700b12dc0121a900a12e001023f13905e44fc06f12c05ec4d01ab14586c44b43b51308ec84c03ae12f0eb04ba3bf1328ee84c63b71310ec04be0003a90c686443190528d080e003c1580a34008143,
0x44fa243032850c15224705c891410c55e048114804655603780d800403913a0d345183560258d4c17834b0348d2417634708f0d1423a34e044164828a58f04a961c0e45850fd960c19658109c162828206c00001ac19e48f07f121c1021760030e2805e3820250df416a37b0410e1c0c237f0130de416817513785cc4da171,
0x405c34b0168d141661ac00086bc0202b014680f44f607114211ec4f217913f08fc4e414500392e80424bf01293080321a300a92c40221a500992cc0181a700b12dc0121a900a12e00101ab14586c44b47bb12b8ed44c23b21300eb84bc3ac12e8efc4ca3ba1318edc4c40003a90c3863432218c8294684274018090001a54f,
0x401c17513785cc4da17113605bc4b627c1380ac40201ae00086b409034213a06a40281a700b06940261a300a92e80424b800412dc0124b300612c402206f12c05ec4d07871359eec4ae1ab14586c44b43b71310ed44c23b21300eb84bc3ac12e8000ea430e18d0c886324ae05289f45183470248d580c635301c0d380c034c,
0x407c1ac00082800061a913c069c4ee1a513b068c4ea1af002827c0160a513a12bc5003c913386ac5161b112d028c4b27bb12b8ac84d43aa12e0000ea430e18d0c886323611a10a300081430bd85041e413f07884f41e013b077800065a1442320a1019e48704081a800017600301b426e17902295f80623820250ddc0bc071,
0x414203c259863c97005f0d600043522780d389dc34a2760d189d435e005051896475c25e1da898435628b0d88968f7625715909a80003461a682904f600201c84d807a27b1b08a3047e27201d803c28a0070001d48ad230e18d0c886320361a10a3401a2470d68914228243089890422423f088800049030e2a589d004e4cd,
0x421a4b70850d583e234b098116c05844e02c86b00021a913c069c4ee1a513b068c4ea1af002828c4b23bf1328ec84c07bb12b8ac84d41ab14586c44b400005200f427e27b02c04f000844b0f384fc15034613d91442640000a2029007a13a0a1050069a27d13e92bc0663aa12e0000ea430e18d0c886320a5146000c13e148,
0x469e3771c111e80e027d00f114018a13c0020d344fa13f13d850451c0000a2029007a13a0a10a3c00609f0a682840784bf08612e00be35309a0d3018a45603f91440b41ac00086a44f01a713b86944ec1a313a86bc00a0a312c8ee84c63b51309eec4ae2b213506ac5161b112d000014803d0a08a380060a104d027c2964c2,
0x44b80a312c9eec4ae1ab14586c44b40000a20c386340a401e8a4851e14305484ec03a0000a20c6814803d2298a4408a27c00e01c44a627b05189e41ba27706e09d41b62730511e1c4d627f134800007a17914800704fa1c313d82e84f206813b819c4ea0662c58500afc0ca03600004e626e03581404fe269037896000030e,
0x40f40000a20c3888e27d00305cc15c17105605dc1021750c205bc16048309e91fc2724860a101c04fa3830190df811437a05f0dd80985bf10716e81a85b606996c805209e00182841324ba0858d380e045314891ec4f217914806b00021a913c069c4ee1a513b068c4ea1af00285ec4d02b21350edc4c43b21300eb84bc3aa,
0x400e54b13a092401406f12c05ec4d07bb12b86ac5161b112d0ed44c23b21300eb84bc3ac12e8000ea45691870c6864403c227829406c29308592ec1321ac00082800061a913c069c4ee1a513b068c4ea1af0028edc4c41ab14586c44b40a312c9eec4ae2b2135000013c34f0520a4400814307505040ae13f03d84f40ac13b,
0x400024818d08f84802422ab8a340a206a000121408e06d03905d800c5860348e0003e37f01305d44de17313685c44d816f12d89f04e02b100806b80021ad0168d2811c0380010c6451a1a300a92c40221a500992cc0181a700b12dc0121a900a12e001007101211ec4f217913f0ddc5124af1400d0c4f803b007911c4fa145,
0x450006f12c05ec4d07bb12b86ac5161b112d0edc4c43b51308ec84c03ae12f0eb04ba0001870c6868434e0528a4c526037037829052209f00592bc50044e02c955c51a23f1390d0c4f803b007911c4fa145003952c4e824900509041b024304e06ac5163aa12e0000ea45691870c6864403c09f8d3c52800d12382e448a086,
0x435628b0d889681462593dd895c56426a1d509700007522b4919461c31a19100f027e2950a081b000048704081ac1a0176003162c11038202505d44de17313685c44d816f12d89f04e02b100806b800207101211ec4f21ad03006a40281a700b06940261a300a8ddc51217913f12e80424b800412dc0124b300612c40224af,
0x434e2770d289d83462750d780147922671df899435628b0d889681462593dd895c56426a00000e8ad246501e02788b60a414a009c99a03e0d600041400030d489e034e2770d289d83462750d7801414a2931b0024406c00201c87b469e29422903b013e00b2578a0068627c01d803c88e27d0a2801ca962741248028792267,
0x49644b90bc0c603441a60380d1c52e00201c84cc06e0231a70a4c1482942ab8a344860d912082748b417922983b447e27204f802c95e2801a189f007600f22389f428a0072a589d049200a0d58a2c75425c0001d48ad24651870c6807814114b000806e09101c87bc6c20271ab843499a03e2618268358001050000c352278,
0x40de2580bd89a0f762570d58a2c36225a1df899476a2611d9098075c25e1d6097475425c0001d48ad24651870c6864403c09e8a600a206a000121408e06d06585d800c58208f0dec10438000f85d44de17313685c44d816f12d89f04e02b100806b80021ad02486940261a900a01bc4b017b1341eec4ae1ab14586c44b4000,
0x46ae0900d70004abe0650d680b848428d1a68080aac06f01b00080720c31a38a5c0e202423d89e43520140d3805834a0130d1805469c29318c8a306ee2890bc89f898401925c002096e00925980309620110520a5048223b22d05e08a201e225016047e27204f802c95e2801a189f007600f22389f428a0072a589d049200a,
0x468627c01d803c88e27d0a2801ca9627412480288a601d22c02a88b60ee0378960f762570d58a2c36225a1e1099877e2651de099076a2611d9098075c25e1d609740007521870c6864403c09d82945280ce036000090a04703581cc2ec0062c481a8b2604b1c500bc70001f0ba89bc2e626d0b889b02de25b13e09c0562010,
0x4b2604b2cb047c71402f1c784384f827015880406b41f31ab87c035c0012b106d0abe0650d6818848428d12080c06a80c72ab04cca9e04f01c000868e29701b808c0e202423d89e43520140d3805834a0130d1805469c29318c8a306ee2890bc89f898e14f261006498203525c002096e009259803096201111f89c895e280,
0x400403704880e43d43610138d340be4cd01f12e40781ac00082800061a913c069c4ee1a513b068c4ea1af002829452845003e827c0164af1400d0c4f803b007911c4fa145003952c4e82490050f244ce3b513086ac5161b112d028c4b27bb12b8ac84d43aa12e0000ea45692328c3863432201e04ec51800003581cc0da207,
0x484e0e920f829cad027112480288c82841960a1428a0073a98088f762570d58a2c36225a1da89847642601d7097875825d000002000671e0838a3001a247022091414024304f890413c14200204ec51813d14c050452c13f14a88fc4e434313e00ec01e54b13a092401444713e851400e0003a915a48ca30e18d0c8807828d,
0x49620110520a486c203b1a1006088e27d3dd895c35628b0d8896876a2611d9098075c25e1d609740001442328c3863403d14a09ccb3a0892bf00c40e200e13e09c05620100d700043520140d3805834a0130d1805435a01a25c002096e00925980309620110520a486c203b1a1006007828d22389f46460c118d84a061e27f,
0x448400d12082e027601d0a181f827a01e12382e448a0862aa03108a40232280080aac06f0a2801c49200a0001d4863031a01e050047c34f1a680dc53000201b824407213600000e8ad246501e0d8052a2732ce8224afc03103880384f8270158804035c0010d4805034e0160d2804c3460150d6806897000825b802496600c,
0x407000201b8a6069806a1a982f06960691a28474b100ce2c78254b0e0722c084e00d8000035814490a0470bb001870001f1c381846fe0261bc82d02ea26f0b989b42e226c0b7896c4f8270158804007600f12480280de2580bd89a0f762570001d4863031a01e050047c4b025b12e497c1781a781c068c1af14c827027c004,
0x434a0130d1805469c2931bb8a242f227e25f809497000825b802496600c258804447e2722578a0068627c01d803c88e27d0a2801ca96274124802835628b0d889687742631da89847642601d7097875825d0001d4861c31818d00f02800a514d003448e117122819048608512080c0aa81312ad81c4aa608f2a7813c8a228a,
0x452803b007952c4e8249005111c4fa1450038f244ce1ab14586c44b40a312c9eec4ae2b21350ea84b80003a915a48ca30e18c0c6853000d123845c48a06412182144820302aa04c4ab60712a9823ca9e04f2288a2807000201b8a606a60381a580b468a0b31a600b83580010d78a6468e29703880908f62790d4805034e016,
0x400e2490050000ea403c11f0d186943521aa0500072299013933407c1ac00082800061a913c069c4ee1a513b068c4ea1af0028f244ce1ab14586c44b40a312c9eec4ae2b213500006c209e0520a5804e4cd01f06b00020a000186a44f01a713b86944ec1a313a86bc00a0a514d0d8052a09f00592bc50014114b0d0c4f803d,
0x407823e25b12e49764be260130c68c1ad14d801027e02c09d807428607e09e80788b403a229008c8a002001b000807229901d803c28a0070001d4863003c11f0d1869a3571a78d286a43540a00a680882460068508008245032090c10a24101804f40b013b05504fc0b255b038954c11e54f027912c186459063913c11c145,
0x44d07bb12b86ac5161b112d0efc4ca3bc1320ee84c63b71310ed44c23b21300eb84bc3ac12e8ea84b80003a915a48ca30e18c0c8807829c00100e418c03701011580fe45102d000007403c1a90d3428229a00100e418c03701011580fe45102d05005343550310d4c07034b0168d380c03560318d3005c03b0078000ea4318,
0x40c237f01305d44de17313685c44d816f12d89f04e02b100806b80021ad14d8d1c52e07101211ec4f21a900a069c02c1a5009868c02a37714485e44fc4c200c930406a4bf01292e80424b800412dc0124b300612c40220a414b027c0164af14008fc4e436014a8d0c4f803b007952c4e8249005111c4fa14500381bc4b017b,
0x465603d0a004f828429d0d809184aa54e018090049c00038f042441e31201e850827a29b00204fc05813b077050c0fc13d00f116807445001000d800403914c850453434c0350d5417a35305e0d2c0d2356025962019c591101163c12a587039164828a06c00001ac0a248f07f121408e1760030e2805e38000f8e2416c387,
0x436225a0d58a2c0001ac0d7069834427600086a44f01a513b06ac5161b112d000035c1ac0d3068814829714b92e00104b30060ed44c23ae12f00006301781a3869834407005289cc4e6071007029000a7bb12b8ac84d40002bf967035e29b08d159823623e06f09184a813a00204f45361450039d4c04400038f042441e312,
0x44e60872c40704b3a0892bf00c48f62790bc8a402f6268037896056426a1da898475425c051896434e2750d189d800030e01e8d0c6c034d13e89dc0120a413b92d802c3b2130000034e27500882904ea4b000a8eb04ba0000d189d84ec0000d706b034c1a212d00043520140d2804c97000825980301482971d7097876a261,
0x463003d1b0050c52e05f25c853035825a04f000c35e00505080d076a2610d189d834e2750518964f7625715909a800034d2de82904f00060bb856c2ea0e10b985682e20e00b7837c0e000003684f80d60501c080a06ec04c2de8530b6402904f000c14203c25c017c14a01a0d6096835e29b13d82e84f206813b819c4ea066,
0x425a0a413d912c2dc179148068c4ec1a713a800063003d09f89dc4b41af00706b40340a413c16f005038009f81c00a827a00e121408e27905089dc0ec27503a89cc0e817600305d42c21730b005c42be16f0af09f44ee34c13d0d0803044713e851400e179148068c4ec1a713a8ac84d478713589fc4d217b1340000ea430e,
0x42f22901b080ec07829c19507786461dc1898750a641a82958698a361a2107005c422083291023063429818c849861e288106835c41615721705a083a078084006c20e28c2320a10ad0271124802828a0070868a1c6582853a9808842603708781003462760d389d4000008085000ce3c27812d06bc01c07013986b4034346,
0x44c03ae12f0ea84b800038f82944b60450bc00184f827003880382ea26f0b989b42e226c0b7896c5620103c389ac2f62683dd895c00017605286bc4e6273000002021400313b81b0826163187074421c2270030358e3c2780000020214003139896835e00e03809cc35a01a1a304b414828e22585bc28029d09f89dc286297,
0x410c55e048155018855603780d800403914c850453424900508fc4e403b0f20d540c435301c0d2c05a3470248d380c03560318d3005c03d00d1d4c05634302406b04b41af13993080324c101a92fc04a4ba01092e00104b700492cc0184af019891c2a6177119068c4ec1a713a8efc4ca3bc1320ee84c63b71310ed44c23b2,
0x44d811111f09b000071f2a589004de00409f81ec27a05609d81e82861520a2801cea602b0d6096835e005052896cf7625715909a83462760d389d400071f0a0111c4da00d1228450486113123854c49200a3a980ac35825a0d7801414a25b3dd895c56426a0d189d834e2750001c7c47c2402a589b001a2430328904170245,
0x44b41af00282944b632c0f000181ac3aa12e06ac5161a313b069c4ea7bb12b8ac84d400038f89e012e09e14892c416434e0380d1418445300e91200f813a147850c2a41450039d4c0561ac12d06bc00a0a512d8eb04ba7bb12b8ac84d41a313b069c4ea00038f80f44da26d0a0815c00071f22389bc4de2410890000e3e54b,
0x435a28e0051d4c4de0001248a3000e753137800028a2830079d4c4de00001d89ec50610f136000086027a0111c7c4f00003a989bc06e71f13c000042626d0201c7c4f000008789b006c71f13c000000e25b00592bc50009e14b0d0c4f836014a80f44da447137952c4d85681389190508249005051400e03b0079d4c0561ac,
0x4f762570d189d834e2751db898876025f0000c5447c03c05284ec52e01b084839820e16608789b000010c085106051428a01b808c6a60381a7018069802e1a580b468e0491a282cc962011259803096e00925c002097402125f80948a007d2298074ea626f1dd098c76e2621da89847642601d7097875825d00008f814a13b,
0x41b224104e80e000414000200dc04613f07604f42e82491461d4c4de03b13d851450600018a88f807813a0a10d3c69045214c000807212e01b808c6920bb1a70220b0a13a2c503400d400003684ec9000ad13e09c02ec2731c101286fa0b503880385620100d7096835a28e22980748980eb25a826097402101d89ec0de258,
0x423059608f96180d22440068d683e434a047090c13845e0bd11380b213e002091c22c24108a84f42e0551097913425c314036801002400313b906051410d1439c7c4f0213136843c4d82491461d4c4de145141801c4b6000004042847c03c09d05086fc3881c705dc4fa06b1a4050007229c08b091801a55109789142b0243,
0x44ee418145043450e14514180ec4f606f12c1eec4ae71f13c001c4b63c21330efc4ca3bc1320edc4c43b51308ec84c03b012f800001010a11f00f014a1420d78a741ae20c00b842003620b0d2841c1d05290371094252321058884434e20f0d1923428852f0ee947c3ac59005e8c9c3123170578d50190493103120c3fa55c,
0x403c45a01d114004003600100e4538141076914853034905d8d5809634e0440d300d458509d16480e658a068162012806a00001b427648005689f04e01761398e2805e38f0870e2416c3820250dfc04c37d05a8e0003e0710070ac40204b504c12dc0124b800412e80424c101a93080324c70a784ec52e3140368010024003,
0x46ac0631aa81886a60381a600b869602d1a3812435825a0d78a7496600c25b802497000825f8094982035261006427629718a01b400801200189dc83028a0868a1c28a28301d89ecea626f0d189d834e27538f89e000e25b1df89947782641dd098c76a2611d9098075c25e000002021423e01e029428426600204fc05813d,
0x401010a1878a5c52e0a414b0d8052a46414215a04e232c14288fc4e409f00592bc50003b13d86ac5163aa12e1d4c4de2491461c7c4f0145141800001010a1a100f04cc00d123811048a0a0121827c48209e0a10998ea626f1248a3000010a11f00200780a514b801027e02c09e80788b403a228008006c00201c8a6428229a,
0x44be0a312c8ac84d43c91338efc4ca3b71310ed44c20001968c3868634813e8a6000006d04b01c42b649808181bc4b00001968e504f406a0bb8a2053659d04495f806227c1380ac40207bb12b80006863600d7899803003c133111c4fa30f14b8514506000004042868427f00d841c4fe109144043450e10f1361c7c4f0000,
0x41a4485066921c1a206c00001c450217714401ac3f427b05d161437857e01885e452038101416f406838301916fc07a38b026971c0a4395027174407e37c09296e02940a0001829403409f0a492d42121ac12d06bc4cc36101d919050803c13e111c4fa54b13a05ec4d006f12c092451814514180ec4f61a313b069c4ea3b0,
0x42be16f0af09f453037c09296e02940a0001827c2924b50848d243d244c0b885e45200a500d06b04b41af1330d8407646414200f04f844713e952c4e878713589fc4d217b1341d4c4de2b21350ec04be0a312c892451814514180ec4f61a313b069c4ea0001968c5461c3430a18a2000c17507e85bc1ec17307d05c41f248f,
0x427428f0a18a2014a01a0d6096835e2661b080ec07827c1a109fc88e27d2a589d061e29718a01b483028a00200480062770868a1c8c82841960a1475825d0a28a0c3462760d389d407627b1248a3000e25b38f89e0000008085097c0a80710fe09e803848005689e414227703b09d40ea27303a05d800c1750b085cc2c0171,
0x47003821c505d80da2870e2964040227c00e01a800027b02a01c440606d04b123016249808189e414227703b09d40ea27303a09fc4d206f12c1e1c4d60001968c846a83941c485dc4fe11a2b3046c47c0de123039027428f38f89e028a283000042c07a0a419585084ee09704f0a449620b21a701c068a0c2229807489007c,
0x4a50084108005c416041106810841e043085097ca9627422389f42f6268037896056426a1dd098c7642601de09907922671df899476e2621da8984146259003896c3462760d389d428a28301d89ec49228c38f89e042626d000002061c34314400182ea0fd0b783d82e60fa0b883e491e0d2242833490e0d10bd89a0000178,
0x47020282e1083cb7420c2e20844ba203f2e38148b7e03d2de80d014000304f884097e10c25b842898219c1a984d06961301aa87b88ac17522705c88b01770a109dc64006e18f07686541df18b022c14a01a002004835825a001823035e26618d0a502f22901b080ec07827c2320a1065828520d015485c169291820ca4c1a4,
0x405c34b0168d1c09213b14712cc0184b700492e00104bf012930406a4c200c9d4c4de249146051450603b13d8efc4ca3bc1320ee84c63b51308ec84c03ae12f000047c03c05286b44cc0060b986182ea1810b886002de17f245050c90413c03500000da2870388a042ee27f1c302fc6fc08a1c4073072a04e1c58134706032,
0x403044713e8d0c51010a12f9c7c4f003b13d8514506753137884c4da0000040c386a824612289fc01a247022091414024304f890413c2491461d4c4de00011f00f0286277022091801a142002090c0ca13f016091436424105c04f403c55e0481168074554062114004003600100e453214114d0d580c63550310d4c07034c,
0x448628a12289fc2760e409e857421425f0a189dc47e27201e806088e27d1a18a2028a2833a989bc49228c38f89e00000081870d5048c28e00204fc13814106c8514506753137800007814209e04e848628a12b00d800413e00200e41901410ac157023021000b882c08220d021083c08613d0ae84ec1c814313b88fc4e403d,
0x452655d09a8d3c04603600100e418e458055114c03a52304194a010821000b882c08220d021083c08610a12f829052c09f00592bc50036014a95a04e24641420cb050a03d00c111c4fa343144091851c00712d80ec4f61451419c7c4f024914606ac5163aa12e084c4da0000040c386a813b13f801028209d09f836048000d,
0x400813f01604f403c45a01d11400401410bb116426a145141800028434d1ab8d5027455d01b8a3451a31b0460c8c18246414215a04e232c142909c0f2523041884002e20b020883408420f02184284be03d00c111c4fa3431441d4c4de1451419c7c4f021313689245180000040c3800628a00900140dc0030460c8423231a,
0x401248205785d84e61ae12d06b44cc23f139029052c09f00592bc50036014a95a04e24641420cb050a03d00c111c4fa3431440c5811641a02a84284be004009000c51403b13d801c4b61451419c7c4f024914606ac5163aa12e1d4c4de1a313b069c4ea3b213001bc4b03bf1329eec4ae3b5130884c4da0000040c386a8290,
0x475425c0d58a2cea626f0a28a0ce3e27810989b449228c000002061c27f00100e4190037146957023213b13f891851c14313b8c800dc528042084002e20b020883408420f0218d300d458804a0e0003e4b80040d5809627c1380ac40205920398e2805e4c200c81a800007101211ec4f217913f0ddc51206d0660dfc04c4b7,
0x44f82700bb09cc7120b61bf80985620100d7096835a26603880908f62791bb8a242f227e26080d496e0090520a586c029504f802c07a0182578a0047e2721a18a2088e27d2320a10ad02711960a148340552940210420017105810441a042107810c21425f037896000e25b3dd895c3462760d389d47782641d9098007627b,
0x4b6c0d31bf0228b740d41c302fcb8414e08789b0010264037896077426315909a87642601d7097875825d000027c0d817712f878486027a004099000032d12d804800a28600181b061c27f20981dc21425f003896ce3e27800000204c80bd2c885106a829003500000da0cc24602c49040af19001b862c08b002004800628a,
0x40985b201489cc10e27903415f806217b1340ea84b82b213500004fa27413b027c68606c13800182ea05d0b982ac2e205c0b7816c8f405003500002f20450bd89a00de2583c389ac00027d1bb81b02ec0701368a0862417e18805f463c18718b06088fc1f823e07d491414324104f00d400003889486f01242da051c6f40be,
0x428a28300005088c827002717441aa3940a3133004e59c0e50d8012403800100dc11a06c1380d082104ae0058ac84d43c913380ec4f63aa12e000007844613e89d04ec1ad232827c4da0040a0815c27e07b09e815827607a0a28a0c000142223897c00c17907a05d41c21730ad05c41c016f06f91ec12607013685dc4be376,
0x40001420d696c807827a0468d0850003600112b8416039049028000636114b111c4be464138027c0521ab14580ec4f63aa12e028c4b20000a116c80780a413c86202ec28724783480001781c00e0864638a03689e003827b05189e41ba27305109fc4d278713580004f827413b05e44e20040a083c827e0f109e83c02760ef,
0x44f61ab1458ec84c03aa12e0000906499223119435a06a01e027c4f209704f0a449620b21a701c068a0c2229807489007c09d0a3c14a01a1d6097428a283000050835a03d13900748a407009d0a3c69e291052806807827a04f80a428a2831d509700001420d696c84cc2721a1812047c26625780cc1482793a989bc75425c,
0x47060322df80f471604d2e381480de2581df899456426a1db898876a26100001a82ec0a10bc09e80d63430240ac008c1ac12d06bc4e64af019868c4ec1a713a8ea84b80002d985d814a26006a974009c4cc0138e5012c36004901b000003800101c427a0370468df811434214016e81a84ae0058f244ce2b213501bc4b003b,
0x414000324c89f8b6403901d89ec28a28313f89a449228c3c389ac0de25815909a87922671df899476e2621da898414625900002786ee06a23d02904fe27113e8114f0e26b00001c04e82760bc89e831617813d0d8452c0a000182944c0177081028c4b232d12d800013c5b303512644fc28703600000e22811c080a0b7a034,
0x40bc17613012bc0660a413f96c80721a313b069c4ea3aa12e0ac84d400004f0ddc0d447a137047068627c01e8a484f801c22389f4a9627418d86144f605418782002ec2870bc89e84f21c913b87204ea1c72bf0328b3a14624383440d800013989b80e220a1ca813871604d1c180c87020282e880fcb8e0522df80f4b7a034,
0x42543190c18c8c4f017913d09dc0ec27503a8e0c0645bf01e8e2c09a5c7029121419a38101416f406810f13600204c87871358ed44c22b21350efc4ca3b7131000014207003685dc4e806b1a181205600460d6096835e05e25780ccb640390d189d834e2751d5097056426a0000ddc14a2600240d085121ac12d0c3c1001af,
0x468614212c89c44fa04513a87084ee1bf0bc0018b161402c484f82ee27403600000e209323d09b82ea1010b884002de0ff24c89f8b640391c080a0b7a0341c180c8b7e03d050000c14a2603c389ac2f626803789601462591db898856426a1da898400017204f0ddc0d426500d84341ce10903c042c0f2107074907024e426,
0x421e26c000104c4de0c90350994afe11c1bb01306862592d9099835825a1b08a5835e00515909a82862610d189d834e2753dd895c00017204f09f414826e138050c4c2000232097c4be143130800088e26213b80f44a223f06d00204c8753137800028626100100e412403704680f44e4464138111c4be03b13d80006c01ad,
0x43462760d7896c0001ac12b801456426a3dd895c14a26400006bc4b600003687d00d620823d02009321020bb09cc72810f038803835c25a0d68998b6604c1bb8980998150037896061c26c196896c3462760d389d428626115909a879226700002944c81d2004099082626f0000c384d801b0868588216077084839420e0a6,
0x403817600309e40d027703389d40cc27304385e41e607104985d40ba17102e05bc0b657e06491e80a006a1328d0c4b227d1370d8452c78713589fc4d217b1340dd84c01ac12b850c4c20a513200002e409e133013056426a2d9096800037613009c82862610d6095c00003d12d89982862610d6095c0005b212d096834e275,
0x41aa4cc0138d804b234214012b801609e13305ec4d006f12c0c384d837613009fc4d23aa12e06ac51614313086b04ae3c91338ac84d40000b909f0afe26e00305d420217108005bc1fe17b13400002e41780bb12604ca0540bb00180e20930ba81742e205c0b7816cf0e26b0bd89a06ec26000005c82f027b23d89900a827a,
0x4684280257002c6f01242da051c6f40be2db034c70c0bf2e1053813c26603583242f626803789606ec2601dd098c56426a1d7097875825d1d5097035628b00005c8afc17623d096400c17507085c41c016f06f81c000006d04b12604ca17704001ac0a047b13209e803817913889e40d027703389d40cc2730438e5409c5d1,
0x42e427c12c80704f20a113b81d84ea07513981d02ec25d13d86e8afe26e18709b0f0e26b13f89a400017213e096000c17502e85c40b816f02d91e84b257f13705e44b017b13400002e427c0bb09744e227706e09d41b678713580004f817912c00182ea0fb0b882b02de0f524588008fe13923e87dc0e000003683282f20f4,
0x400025713c81ac4b048212e111c4c446412f86b04ae03d12d92604ba00004f89640a037613011ec4b2000035896031417212c000093025d05705c84b0000241097015617212c00008f625913689dc0ce27503315f806227c12c8d085004ae00582784cc46412f86b04ae44713100f44b61ab1458ea84b80000b909604b0000,
0x227e24c0974b6425a04f89640d6258]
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
    (rowVec 5 2) (rowVec 5 10) (by decide) (by decide)
    (rowVec 4 5) (rowVec 4 0) (by decide)
    5 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 7 ≤ t :=
  essential_drop ⟨3, by decide⟩ false fn1 fn2
    (by decide)
    (rowVec 6 2) (rowVec 6 10) (by decide) (by decide)
    (rowVec 5 5) (rowVec 5 0) (by decide)
    6 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 8 ≤ t :=
  essential_drop ⟨3, by decide⟩ true fn0 fn1
    (by decide)
    (rowVec 7 6) (rowVec 7 14) (by decide) (by decide)
    (rowVec 6 5) (rowVec 6 0) (by decide)
    7 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [5, 6], Gate.mk GateOp.or [4, 7], Gate.mk GateOp.and [1, 8], Gate.mk GateOp.and [1, 3], Gate.mk GateOp.or [2, 9], Gate.mk GateOp.or [0, 10], Gate.mk GateOp.and [11, 12], Gate.mk GateOp.not [13]] 14

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 8 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_96027__k8

theorem PEqualNP.Outside.V_meta_96027__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224022775725454816429154143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (25707454011224022775725454816429154143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96027__k8.upper, PEqualNP.Outside.V_meta_96027__k8.lower_0⟩
