import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_104232__k7
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn0 (x : Fin 7 → Bool) : Bool := (340282365732516021045272784160665667584 : ℕ).testBit (tableIndex x)
def fn1 (x : Fin 6 → Bool) : Bool := (18445899584068386816 : ℕ).testBit (tableIndex x)
def fn2 (x : Fin 5 → Bool) : Bool := (4277992960 : ℕ).testBit (tableIndex x)
def fn3 (x : Fin 4 → Bool) : Bool := (60640 : ℕ).testBit (tableIndex x)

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
0x4000000000000000000000000000000000000000000000000000012800006b00000000d5000016c0000d40000000000000000000000000000000000000d304980001a4092014810400000002d034400000000000001a009100000000000590000000000000000016000005702b033c08009000780740060070050008008006,
0x41b40000000364000000000025c0000000000000000000000000000000000000000000d8000010c0680000000000066042015018c00000000000000c40000000000000000000000012c0d7000000000000000001840000000000000000000000018000000004a817c0bc05d02e000000000000000000000000000000000000,
0x4058000000000000000000000000000350000000000065000000000000001580000000000000190000000070004004401a00c806002e00006f80000000de000000000000000000000000000000000000000000000000000000000000000dd04c000000000000000000000000000000000000000011004200006e00001b6000,
0x40000000000000000000000000000000000000000000e4000026802a000036000000000000000000480e30000000000000000000000004500001ac0000000000000000000000000000000000000000000e2000026401a00000000000d400007080000d200803400000ce000000000000002300000000cc0000000000000000,
0x40000e900000000000000000000000000000000000000000000001d000000000000000000738000000000000000000000000000000000000000000000000000000000000007300000000000728000000046000000000000000000000000000000000000000000000000000000000000000000000000000000000026c000000,
0x41e400007882841e0000077800000000000000001dc0000000000000000000000000000000000000000000000000000000000000000000000000000000a0000027c1da0ec04f000000000000000000000000000000000000000000000000000003ac1d400000000000000000000000000000000000000000004e800000009c,
0x400001605301b80000ff07f03f41f800000000001f60fa07c83e000000000000000000000000000000000000000000000000000000000f70000000000000000000000000000000000000f6000000014a00000000000da00005203d41e800000000000000000000000000000000000000000000000000000f30518288000000,
0x420e000000000000000000002a400000000004180000000000000000000000000000000000000000000a8008800014e000000000020a00003980240000720820000206000000011c000000000000020400000000000e2000000000000000000000000000700000000000000000040400000003780000000000000000000100,
0x4000000000000000000000000000ea000000000000002e0098428000000000000009000000000d8000000000000000000000000000000000000000000000000000000000000000000000000000000000074000000000000000000000000000000000000000000000000000000002ac0240000550000212000000000005a108,
0x4000000000000000000000000000f2000000000000004903c00000001120000000000000088844000000000000000000000000000000000000000021e0000000000000000000000015a0250000000000000000000021c037000043400000008601dc000000000000000000000000000ec000000000021600000000000000ac,
0x400000003e0000000000000000000000000001ec000000000000000000000000000f4000000000000002608b000022a00000004502260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015c000000000000000000000000000000000000000000,
0x423a00000000000000000000000000000000000016e11c00000000000b6000046c04e11a000000000004a05a8000000000000000000000000002d000000000000000000000000000000000000000016611900000000000b200002c407007f058000023000003f000015e01e000000000000008b81f40000000000000000000,
0x4000000000000017c03b025800000000000000000000000408200000000000000000000005e80e8178000000000000000000002ec0600ba0000000000005090000005e11f01c80000000b9000000000011e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b8,
0x4000000000000000000000000000000000918000182000000000000000000000000000000000000108000000020c0000000000070036000091000000000006000c4000000000000000000005f80f02420000000000000000000000000000000000001040000000138000000000007c02804d0000000098000000000001c00b,
0x40000000000000000135000000000000009a000000000000004cc00000000000000000000000000000132000000000000009884c0000000097800025c00000004b4258000000000000012b000000025412900000002500c2093849824a1240000000000000000000007a04f000000000000000000000000000000000000000,
0x400003f02a014c0a40510a4852028e0c8046022c1140c7044851800000000000000000c60628310186088043821810a14500005100a0143000800000014201f050428013f000000027c13d09e04ec00000009d0080018028000000027213800004dc00000000000000000000000000000000000000026c0000000000000000,
0x40000cb000000000000000000000000000000000000000000000000000000000000000000650000000000000023c2b60c9047015400015a0ac85602ae15600000000000000000554000000000000000000000000000641540a985482a21500468000000000000000029e14e0a6800029814b00005280000000000000000000,
0x10ae857019c000000000000000000000000000000000000000000000000000000000000000000cd06600000000000000000000000000000000000000000000000000000000000000]
def c_Kw : List Nat := c_Kw_0

noncomputable def c_K : List Nat := unpack 13 c_Kw

def c_P_0 : List Nat := [
0x42544be0af000058616409412f82bc000160858c1824be0af000057e1620a0177c2ba000101858427e5df0ae800027616009f177c2ba000035857c26e5df0ae800097c15e09292e824825a00912f424c00609c0a3022a4bf06095e807a03809c8af823e5ac0a081a827a4b309392d42524b709612e425c4c10980000bbe15d,
0x48a00ff09c813c26e0002bd00f457e162035857c27616016505a05821632ef85740005ad0fb857826c4be0af00005b816d09a92f82bc00016b85b02684be0af00005a416b09992f82bc00016885a82644be0af000059e16909892f82bc00016505a025e4be0af000059016709692f82bc00016385982564be0af000058a165,
0x457e162035857c5a416b1638598bbe15d00016b43f616f00104c402e12f02a0e1800806c000819c01a06905e04d429a1330a5916420445208004e409e13700015e807a1f70af04ec2c02bf0b101ac2be2c80b38b0c2c85df0ae8000b5a1f90b7001070e016036000425c00203380780d20ba09a853026614a09885248b6104,
0x470c00403600040d20be03380348bc10522c840c3f808f0fd85bc3f216e0fb85783fe14209b800040214309c813caf403d09d858057e162035857c59e169164059c40616100016b42e0002099806026208d097815070c00403600040ce01b03482f426a14e23184208ac10109c813c26e0002bd00f43ee15e0fc85b8276160,
0x422635408916b42e01cf0b7841c2dc00014680e806a172007072c1f41c907c871c1f01c507b873c2de0000e610e82c208f0ff854c3fa1520fd85443f21500fb853c2701541018584bbe15d2d685c00002000b884f0b5a170000073c2de13b2d685c00001070b704e8b5a17000000e42bc00209a80642660c8098823425e054,
0x487611d1b482d46c20b11af81f406c00301a85c85560e4150838c5320e114b83800760c91d2848c7360831c9820472204c146037c0d80312d685c020e16e01c85785b816d16905ac594168164059cbbe15d10005c400038709c85cc07c1cc007041000c1cb04f07241d81c7075871413a10302f04040ba0ff02e03f40b641c,
0x438e0ee0e482903960a10e283c483809f21303c08600f521403c820e16e01c857800025b146099452e26714c89bc54227915587342ea006081856020215707f85581fa15508385b80001c40e5072038c10401d85d017003a01f0dc81bc5ad0b800004f22ab0e684142c203e0820018398161081810c1fe04208081041fa062,
0x4658040192015c64603f01b000c19400901a80dc1a20cd067832c19a0ca1b080cc6ac05f003809c1a600b2bd80004c80071c8002853001022d007858216310005c407215e16505a059016700004dc4b60670e604100740fd0bb001820202007e80cc20603207f80a46d00261b000dc6bc01d01a000c076174082858406e114,
0x404e0d300595ec0002640038e40014296004116001a2c70b308002e22c30b20b142ca1cf0b780e42bc5ad0b80b202ce00009b896c0ce1cc08200e81fe17800280242180050558cac1a032602c033001200301b032c08000000303484ca0ce06809784c432c0bb80a84b80741c482e400800522801b8012024001811c51c079,
0x427217309d8580000387136002019617900280140ea0030238ca012032301f8328012009012033405032c0bb898c04438f025115808c29408b097c06826101590901da38b05d8e340fe1c800711480de454038072c1de29003d0a480f642608b80d800603500e83442b60cf066071c18c1c50440d7c05235a04a8d600c0007,
0x470e06708200e820217900280140ec0030238ca80b232302a83380120cb0bc80240480cd0140968042007013834c01657b00004d800413300c04c402e13500c84bc02c1390b984ec2c00001c389941a02621360cb42f400500281dc00604719a016864603f12d008400e0272bd800026c002099806026201709a806425e016,
0x40001cd0ba896804228d00a913c0702640038e40014296004116001a2660060e48026298008116803c26e00a0e680342a0008918803627802284d800413300c04c402e13500c84bc02c1390b98e9009c2aa01a91b00782d10b50b1c2cc2000b880e42bc1cf0b796b42e02dc0b684ec2c02d20b58b282d02c80b38afc2c4000,
0x407417a00e065c1ca19904e0fa82123fd024001000a19504200242141930a20c980b0323067033001225e0bb800c06c0cf048832c08032d0bd09b40462630110e6406038f02511800584560230a7809229403e10b8146036001872801c03501303442b81c9045871c1141c50448da404035c030801c04e0d3005866c03e57b,
0x41fa1760e685d44b4021146805489e038132001c72000a14b00208b000d133003072401314c00408b401e137005073401a15000448c401b13c011426c002099806026201709a806425e01609c85cc74804e15500d48d803c0e785bcb5a17008385b85b816d10005c427616016905ac594168164059c57e1620000e1c0ce104,
0x42e606908f04d403213300c04c402e12f00b073c2de5ad0b808002e22dc0b68b482d62ca0b40b202ce2bf0b101ac2be13b0b000003fc3870bc001820605e08081741fe05c07e816c6a802501d05e851a01522780e020e16e15f85884001710000e1c0ce1040bb00383961480e4851c38e1460e2831c20400608085e41fe178,
0x42c02000b88b702da2d20b58b282d02c80b396b42e01cf0b7800027010503385d401c1cb02987240a41c702887140a01040bb07342ea2aa01a89e008a2a000889b80282980080998018296004099000e28d00a91b00783a4027118803639a00d116803c392009916001a390005113c07006600081b411c25a01084d8004139,
0x407403e0e600383960530e4814838e0510e28140272031036801027616010005c459e1691638598586164160858c57e162035857cb5a1700e785bcbbe15d0000e1820a16102289e42c21360010aa806a13303584bc0d213503384c40cc46c01e0e9009c39a00d0e48026390005073001c1c5028071c0a21c9029072c0a613b,
0x44b80061338020196177002801421e0090168cc81a632302b03402ee00301b033c12200700900004b425e13109a81a426519605d800c10302f04040ba0ff02e03f40b61070b700002083550ba803c4b409409b00086a802509a81a8266065098819025e063146805472e03b1c780e87160391c480bc89e02e03400040ce175,
0x40be3610198da41b62000b88b202ce2d20b58b282d00390af04ec2c02cf0b48b1c2cc2c30b20b042c62bf0b1177c2ba0001c303f40d217a002800c0f000503b0cdc12632a02c83380120cb0bb80240480d1068833405032c0bb001c02400012d09704bc26213503484ce26f13285e400a00305600140e832f0490c900ae000,
0x409639100389942f226e00a099801839a0410e4809a463008916c0200d3005801c0242a10130a6406e26b022098c04425f01a097405457b000096c01e03400184d800403703c80ec04a13503504cc0ca1310320a3c0dc12f0318a3402a39701d8e3c07438b01c9144174389017913c05c13901881b40083550ba84142c2356,
0x410a3370498c8c0aa007009066c03e00012d15e84de26c06785dc00a00301b00140ea32d0140ca019e0cc004832c2ee0090bc80004ca26700303484b826006803382f60090668348196040197843865a02400009944ce0d2068033801217901680202ee32301f83280120d1066833c1960cd06507341404260570a58010458,
0x452c00809a819c2620661cd00688b401e1c9004c8b000d1c800280cc00103485e86cc0d81b080cc6bc0621ad03586ac05f09c80c40da00416885a858a165160858c40017101c857827616016905ac594168164059c0d615f15f8588bbe15d0000e181fa17c04e0ff409019800e001000a197043800c0f0009016865410c193,
0x433601f0000968af40d10bd031433001c00480b432e0c40ca830c3260c219181581a017b06785dc4da02313080ac4ba02a1cc80c071a07f1c482e48c002c22a01c08a006e14f02d052407b14701e433601f069802c00e01201b000c4dc01413300304c80072bd80004b600f01a80dc07607e09b000826606b14c004025e069,
0x419c0030bf801400a11000184347f40e81fa839c00000613280204d41990bf000c06e0b401d82d806a01d14f80b054001114b00208c2030231006c8b000d03300040d20bf1af80c86cc0d91b4010c07215e10005c45a216a16905ac590167035857c00006c0818e642fa0c50cc007001202d0cb831032a0c30c98308646056,
0x416c0cf0bb80d403a2a000889b80282660060a58010264003918803639a00d0e480264580068e4001435f0190d9012c3680218db01b8007009034c01619b00f83442f457b0000b3c2d22d70b608002e20390af0b482d62ca0b40b202ce00008184dc4b426c03386000120cd014032c12432c01b0cb815800006903404ca267,
0x41ae36404b0e642fa06d0020b282d02c80b388002e20390af0b3c2d22c70b30b142ca2c30b20b042c62bf0b101ac2be0001c3040c26e181042033001219400e032c0b4197074864c13633503b900c15a3fd024001000a0030bf86642fc26b02209cc1343970900e7c18045e05411980e629c0598a9016e0090bc80d800603b,
0x42f632c0bb09980182640038e4809a390025916c0204590040a6406e29700e80d000603705980ec04a29d05409ac088263011098405625f01a097405428d00a917c17c39701d8e3c07438d0400e2c072389017913c05c068000819c30026d01183442f419b00f834c01600700915ec00025b0078d542ea1050b08d7c064361,
0x40d21350338e4802639000504e40621330be84c430013b0b00b282d02c80b3977c2ba2000b880000d8136033860800206700501a40723910330e280c806b0af8b202ce2c30b200000d81310c000040ce01a03480e873606b1c701940d615f16905ac58e16600001b026617d00e06642fc197043865410c19304280240480ce,
0x42de2ca0b40b202ce0390af16b42e02cf0b48b1c2cc2c50b28b0c2c82c10b18afc2c40001c303fc0d218000e065c10e195043064c10a19b00f8000af40080cc033c2fa00209a81a825e0631cb80ec71202f03400040ce18209c80c426617d098860027616016785a4582163035857cbbe15d10005c400006c09b060c00412f,
0x40480cd0140cb02ec2640038e400964590040a5c03a034001871c18c03703d00ec04a26b022098c0442610158a440de25f01a097405428d00a8e5c07638f01d0e3410045305e0e2c072389017913c05c3550ba84142c2007009034c0160d10bd096c01e57b00004d830606d0020d600c035f01487141102000b88b482d61cf,
0x406a01d1af80a452c00822c00340cc00103680100d2180035857c57e162164059c40017101c8578594168161859058a1650000e181fe00806705a42342a000890c4148462041072001c39b00a07341441cb05089bc0f0428058000800a29800800140e845a0268cdc1aa32402b8e4c0180ca004899c2f60cf0be86642fc009,
0x457e162164059c07215e16505a05a416b0000e181fe0cf0b20024196090066816065207519382ac00800500185fc00e012069802c1a217a12d803caf6000132001c72000a133003072401313080ac71a07f22a01c052407b1ad02544be03409b060c7160bb22901bc52007a1ac018006c00301d82c86c004214c00408b401e,
0x40160d10bd096c01e57b00004d830606d0020b282d02c80b381ac2be2bf0b1000070c0ff0bb00b053c04923080c085c06c1cc008c4d81770e6033020a16112d803caf6000137005026c1831cd006806c00301d82c86c004214c00408b401e01a80746be02914b00208b000d03300040da004034860040017116885a80d615f,
0x42c20fd0be040c3021360c181b40080ff0bb0a8002246200d8b482d62000b88afc2c41070b700e42bc2c80b38b5c2d82ca0b40b1c2cc0001c3002019c06713605a405829e024918406042e0360e600462000b88b442d400009b819c06e1cd13685902d20090bc833c2c8266006099000e3920098e4001406600081a43000d3,
0x40380cb02d064c13633503b8ff409019b00f865c1cc3f3085898c04438f025115808c29403e0d700c2199075100c15a004002801c0240030bf834c0160d10bd096c01e57b000099000e390005099801839200989cc13439f06011980e62a405b8db012e03600180ec0fc35e0208a5801045800680d404c369010040000c105,
0x453e02c0e500388c20300e6859073002313605a406c0030e4822c06a02601d81f854001114b00208c401b22c00346bc0411b4808038a0890e3822820000608285841fa17c081860426c18303680101fe17610005c439e16f16885a807215e2d685c05a416b164059c57e16208385b800038600403380ce17d0420330012194,
0x41fa17c082858471a0801c480bc89e02e1c385e00d00010ff82300da1211cc838800e027069802caf600010005c459016716905ac07215e08385b858a165160858c57e162035857cbbe15d16885a800013703300d839a26c0b480405320b022d01348520a21c9803040017116505a00001370e681a406a2660b2012485c0a3,
0x417e42e0360e6004626c0b48b442d406b0af8afc2c42000b880000cc13701b07342c817201a000c07215e00000d851a03a0b1802052e0ae22c012c84e0a01c8801c4ca17b133059019e1771370050734082231804454202601a000c6d202001d80941a217a08000186aa17513080ac4ba02a146805420618112d803c1fe176,
0x44ce09813281a03fc08e1cd820c7260811c8813020a159036000439a16508385b840017116905ac594168164059c0d615f00000d807606809b81982c816400004dc0cc0360e685941b436708c84102e803a0b1872c13c1c504e8a3014a29e083907013e44e036918020c25a01087f811c38600201b00021c907a071c1e6069,
0x41fa1f907e07dc1f613b0b0000006c03b22785901ba37305c040000c2aa01a840c3020ff0bb03f42f81050b091b007838701c01982c8069017041c2dc2000b88b702da2bf0b1000006c03b22784dc2d200608080801fa03308180c81fe0291b4046c6c01181af02bc5420aa14c829c52e07223182a48b60a622c81c44de099,
0x41120ff04403f428a1050b4841c2dc5ad0b800000741c50b5003839a03e0e5814c3920520e3814438a0500e785bcb5a17000000e820a1690b4800006c03b0b201b43fc17812d025070c16108205d46a8025146805489e16410005c400003601d85a400413906484d42b413306404c411a12f02a01b03061370b487f41fc1fb,
0x411436c04b8da4040100003040c3021360c183fc2ec0fd0be01b40083870b687142d41050b4913c14a28d0b180d00060390af0afc2c41070b716b42e02d20b581ac2be2d70b608002e21cf0b7800006c03a0b900844b606d09b00083fc17809c85cc26a01909980602620170978058276160000113870e16d003040c18e101,
0x45a416b035857c40017101b057820e16e15f85880000fc1c305902f20080be834c0160d10bd15ec00025b007899000e39000509980181360c181b40083920098b282d02bf0b10b202ce0001c3019c19c1630b900ec2c800001b05781ec43508e072801c2a503987342ca46709101a000206700d918c0222a101307241161c7,
0x425e0161c3059020e16e01b057840017116905ac594168164059cbbe15d09d85800000fc0af801400611100281d801202d13605dc66a0d41950164646055067058c4c6022137005071e04a1cd00680cc00103482f48ac04614a01f06b8061080001800e02708186044b600f2bd800026c18307f85d820a161036801058e166,
0x400012f0af01f406c15e1af05840002960af85f01f815f0000e182c406207e057c00035e0b0801820a169081810c1fe04201d82bc2020411b482d46c20b11af81f45420aa14c829c52e07223182a48b60a622c81c44de09913382604ca0681cd820c7260811c881300d808c09b00083fc17809c85cc26a0190998060262017,
0x40003910b001c43fc16622c05880002640ae823026c15f2ef85743fc16600001b02bc00209d858026616309c859425e15e098858426a16400004d82be07210005c452c15f00011602c41781c305880001fe0b305cc70c16200004e42ca0191c305880001350b2006070c16200004cc2c60171c305880001310b0805870c162,
0x40d01360af8e442c02640ae80002bc04c164059c0d815e]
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
    (rowVec 4 0) (rowVec 4 5) (by decide)
    4 lower_3

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 fn1 t → 6 ≤ t :=
  essential_drop ⟨0, by decide⟩ true fn1 fn2
    (by decide)
    (rowVec 6 20) (rowVec 6 21) (by decide) (by decide)
    (rowVec 5 0) (rowVec 5 9) (by decide)
    5 lower_2

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 fn0 t → 7 ≤ t :=
  essential_drop ⟨0, by decide⟩ false fn0 fn1
    (by decide)
    (rowVec 7 10) (rowVec 7 11) (by decide) (by decide)
    (rowVec 6 0) (rowVec 6 18) (by decide)
    6 lower_1

def wit : PEqualNP.CircuitLowerBounds.Circuit := PEqualNP.CircuitLowerBounds.Circuit.mk [Gate.mk GateOp.or [0, 5], Gate.mk GateOp.and [1, 7], Gate.mk GateOp.and [2, 5], Gate.mk GateOp.or [3, 4], Gate.mk GateOp.or [6, 8], Gate.mk GateOp.and [10, 11], Gate.mk GateOp.or [9, 12]] 13

set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 fn0 7 :=
  ⟨wit, by simp [wit, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_104232__k7

theorem PEqualNP.Outside.V_meta_104232__k7 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516021045272784160665667584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516021045272784160665667584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 7 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104232__k7.upper, PEqualNP.Outside.V_meta_104232__k7.lower_0⟩
