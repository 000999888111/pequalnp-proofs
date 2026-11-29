import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Tower
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace PEqualNP.Outside.L_meta_60896_aux

namespace L29768

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

private def nonlinear (g : Gate) : Bool :=
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))

private def depths (width : ℕ) (C : Circuit) : List ℕ :=
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)

private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem b2z_inj {a b : Bool} (h : b2z a = b2z b) : a = b := by
  cases a <;> cases b <;> revert h <;> decide

private theorem zmod2_add_self (t : ZMod 2) : t + t = 0 := by
  revert t
  decide

private theorem zmod2_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  revert t
  decide

private theorem b2z_decide_eq_one (t : ZMod 2) : b2z (decide (t = 1)) = t := by
  revert t
  decide

private theorem gate_eval_one_affine (op : GateOp) :
    ∃ c0 c1 : ZMod 2, ∀ x : Bool, b2z (op.eval [x]) = c0 + c1 * b2z x := by
  refine ⟨b2z (op.eval [false]), b2z (op.eval [true]) + b2z (op.eval [false]), fun x => ?_⟩
  cases x
  · simp [b2z]
  · simp only [b2z, ↓reduceIte, mul_one]
    generalize op.eval [false] = a
    generalize op.eval [true] = b
    cases a <;> cases b <;> decide

private theorem gate_eval_two_poly (op : GateOp) :
    ∃ c0 c1 c2 : ZMod 2, ∀ x y : Bool,
      b2z (op.eval [x, y]) = c0 + c1 * b2z x + c2 * b2z y +
        b2z (xor (xor (op.eval [false, false]) (op.eval [false, true]))
                 (xor (op.eval [true, false]) (op.eval [true, true]))) * (b2z x * b2z y) := by
  refine ⟨b2z (op.eval [false, false]),
    b2z (op.eval [true, false]) + b2z (op.eval [false, false]),
    b2z (op.eval [false, true]) + b2z (op.eval [false, false]), fun x y => ?_⟩
  cases x <;> cases y <;>
  · generalize op.eval [false, false] = a
    generalize op.eval [false, true] = b
    generalize op.eval [true, false] = c
    generalize op.eval [true, true] = d
    cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem foldr_max_le_iff (l : List ℕ) (k : ℕ) :
    l.foldr max 0 ≤ k ↔ ∀ a ∈ l, a ≤ k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

private theorem mem_le_foldr_max {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldr max 0 :=
  (foldr_max_le_iff l (l.foldr max 0)).1 (le_refl _) a ha

private def runFold {α : Type} (step : List α → Gate → α) (init : List α) (gs : List Gate) : List α :=
  gs.foldl (fun l g => l ++ [step l g]) init

private theorem runFold_length {α : Type} (step : List α → Gate → α) (init : List α) (gs : List Gate) :
    (runFold step init gs).length = init.length + gs.length := by
  unfold runFold
  induction gs generalizing init with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private theorem runFold_append {α : Type} (step : List α → Gate → α) (init : List α)
    (gs1 gs2 : List Gate) :
    runFold step init (gs1 ++ gs2) = runFold step (runFold step init gs1) gs2 := by
  unfold runFold
  exact List.foldl_append

private theorem getD_append_left {α : Type} (l1 l2 : List α) (i : ℕ) (d0 : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d0 = l1.getD i d0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_of_ge {α : Type} (l : List α) (i : ℕ) (d0 : α) (hi : l.length ≤ i) :
    l.getD i d0 = d0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private theorem runFold_getD_prefix {α : Type} (step : List α → Gate → α) (init : List α)
    (gs : List Gate) (w : ℕ) (d0 : α) (hw : w < init.length) :
    (runFold step init gs).getD w d0 = init.getD w d0 := by
  unfold runFold
  induction gs generalizing init with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.foldl_cons]
    have hw' : w < (init ++ [step init g]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih (init ++ [step init g]) hw', getD_append_left _ _ _ _ hw]

private theorem runFold_getD_gate {α : Type} (step : List α → Gate → α) (init : List α)
    (gs : List Gate) (idx : ℕ) (hidx : idx < gs.length) (d0 : α) :
    (runFold step init gs).getD (init.length + idx) d0 =
      step (runFold step init (gs.take idx)) (gs[idx]) := by
  have hsplit : gs = gs.take idx ++ [gs[idx]] ++ gs.drop (idx + 1) := by
    conv_lhs => rw [← List.take_append_drop idx gs]
    rw [List.append_assoc, List.singleton_append]
    congr 1
    exact (List.cons_getElem_drop_succ (h := hidx)).symm
  conv_lhs => rw [hsplit]
  rw [runFold_append, runFold_append]
  have hlen_take : (runFold step init (gs.take idx)).length = init.length + idx := by
    rw [runFold_length, List.length_take, min_eq_left (le_of_lt hidx)]
  have hlen1 : init.length + idx < (runFold step (runFold step init (gs.take idx)) [gs[idx]]).length := by
    rw [runFold_length, hlen_take, List.length_singleton]; omega
  rw [runFold_getD_prefix step _ (gs.drop (idx + 1)) (init.length + idx) d0 hlen1]
  unfold runFold
  simp only [List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD]
  have heq : init.length + idx = (gs.take idx |>.foldl (fun l g => l ++ [step l g]) init).length :=
    hlen_take.symm
  rw [List.getElem?_append_right (le_of_eq heq.symm), Nat.sub_eq_zero_of_le (le_of_eq heq)]
  rfl

private theorem wires_eq_runFold (C : Circuit) (x : List Bool) :
    C.wires x = runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false)) x C.gates :=
  rfl

private theorem depths_eq_runFold (width : ℕ) (C : Circuit) :
    depths width C = runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate width 0) C.gates :=
  rfl

private theorem oneEach_length {n m : ℕ} (a : Fin n) (b : Fin m) :
    (oneEach a b).length = n + m := by
  simp [oneEach]

private theorem oneEach_getD_left {n m : ℕ} (a : Fin n) (b : Fin m) (w : ℕ) (hw : w < n) :
    (oneEach a b).getD w false = decide ((⟨w, hw⟩ : Fin n) = a) := by
  unfold oneEach
  rw [getD_append_left _ _ _ _ (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem oneEach_getD_right {n m : ℕ} (a : Fin n) (b : Fin m) (w : ℕ)
    (hlo : n ≤ w) (hhi : w < n + m) :
    (oneEach a b).getD w false = decide ((⟨w - n, by omega⟩ : Fin m) = b) := by
  unfold oneEach
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [hlo])]
  simp only [List.length_ofFn]
  have hlt : w - n < m := by omega
  simp [hlt]

private theorem gateAt_eq_getElem (C : Circuit) (idx : ℕ) (hidx : idx < C.gates.length) :
    gateAt C idx = C.gates[idx] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hidx]

private theorem wires_getD_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n + m) C)
    (a : Fin n) (b : Fin m) (idx : ℕ) (hidx : idx < C.gates.length) :
    (C.wires (oneEach a b)).getD (n + m + idx) false =
      C.gates[idx].op.eval (C.gates[idx].inputs.map fun i => (C.wires (oneEach a b)).getD i false) := by
  rw [wires_eq_runFold]
  have hlen : (oneEach a b).length = n + m := oneEach_length a b
  have h1 := runFold_getD_gate (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
    (oneEach a b) C.gates idx hidx false
  rw [hlen] at h1
  rw [h1]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have hlt : i < n + m + idx := by
    have hrb := hRB idx hidx i
    rw [gateAt_eq_getElem C idx hidx] at hrb
    exact hrb hi
  have htake : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  conv_rhs => rw [htake, runFold_append]
  have hlt2 : i < (runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (oneEach a b) (C.gates.take idx)).length := by
    rw [runFold_length, hlen, List.length_take, min_eq_left (le_of_lt hidx)]
    exact hlt
  exact (runFold_getD_prefix _ _ (C.gates.drop idx) i false hlt2).symm

private theorem depths_getD_gate {n m : ℕ} (C : Circuit) (hRB : ReadsBack (n + m) C)
    (idx : ℕ) (hidx : idx < C.gates.length) :
    (depths (n + m) C).getD (n + m + idx) 0 =
      (C.gates[idx].inputs.map fun i => (depths (n + m) C).getD i 0).foldr max 0 +
        (nonlinear C.gates[idx]).toNat := by
  rw [depths_eq_runFold]
  have hlen : (List.replicate (n + m) 0).length = n + m := List.length_replicate
  have h1 := runFold_getD_gate (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
    (List.replicate (n + m) 0) C.gates idx hidx 0
  rw [hlen] at h1
  rw [h1]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hlt : i < n + m + idx := by
    have hrb := hRB idx hidx i
    rw [gateAt_eq_getElem C idx hidx] at hrb
    exact hrb hi
  have htake : C.gates = C.gates.take idx ++ C.gates.drop idx := (List.take_append_drop idx C.gates).symm
  conv_rhs => rw [htake, runFold_append]
  have hlt2 : i < (runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate (n + m) 0) (C.gates.take idx)).length := by
    rw [runFold_length, hlen, List.length_take, min_eq_left (le_of_lt hidx)]
    exact hlt
  exact (runFold_getD_prefix _ _ (C.gates.drop idx) i 0 hlt2).symm

private theorem depths_getD_input (width : ℕ) (C : Circuit) (w : ℕ) (hw : w < width) :
    (depths width C).getD w 0 = 0 := by
  rw [depths_eq_runFold, runFold_getD_prefix _ _ _ w 0 (by simp [hw])]
  simp [List.getD_eq_getElem?_getD, hw]

private theorem depths_getD_oob (width : ℕ) (C : Circuit) (w : ℕ) (hw : width + C.gates.length ≤ w) :
    (depths width C).getD w 0 = 0 := by
  rw [depths_eq_runFold, getD_of_ge _ w 0]
  rw [runFold_length, List.length_replicate]
  exact hw

private theorem matrix_rank_zero {n m : ℕ} :
    (0 : Matrix (Fin n) (Fin m) (ZMod 2)).rank = 0 := by
  simp [Matrix.rank]

private theorem matrix_rank_add_le {n m : ℕ} (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  have hle : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro y ⟨x, rfl⟩
    have hsum : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hmono : Module.finrank (ZMod 2) (LinearMap.range (A + B).mulVecLin) ≤
      Module.finrank (ZMod 2) ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin) :=
    Submodule.finrank_mono hle
  omega

private theorem matrix_rank_sum_le {ι : Type} [DecidableEq ι] {n m : ℕ}
    (S : Finset ι) (f : ι → Matrix (Fin n) (Fin m) (ZMod 2)) :
    (∑ i ∈ S, f i).rank ≤ ∑ i ∈ S, (f i).rank := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (matrix_rank_add_le _ _) (Nat.add_le_add_left ih _)

private theorem matrix_rank_decomp {n m : ℕ} (B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    ∃ (a : Fin B.rank → Fin n → ZMod 2) (b : Fin B.rank → Fin m → ZMod 2),
      B = ∑ k : Fin B.rank, Matrix.vecMulVec (a k) (b k) := by
  let bas := Module.finBasis (ZMod 2) (LinearMap.range B.mulVecLin)
  let a : Fin B.rank → Fin n → ZMod 2 := fun k => (bas k).1
  let b : Fin B.rank → Fin m → ZMod 2 := fun k j =>
    bas.repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k
  refine ⟨a, b, ?_⟩
  ext i j
  have hcol : B.mulVecLin (Pi.single j 1) = ∑ k : Fin B.rank, (b k j) • (a k) := by
    have h1 := bas.sum_repr ⟨B.mulVecLin (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
    have h2 := congrArg Subtype.val h1
    rw [Submodule.coe_sum] at h2
    exact h2.symm
  have hi := congrFun hcol i
  have hlhs : B.mulVecLin (Pi.single j 1) i = B i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hi
  rw [hi, Matrix.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Matrix.vecMulVec_apply, mul_comm]

private def anchor {n m : ℕ} (u : Fin n) (v : Fin m)
    (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Matrix (Fin n) (Fin m) (ZMod 2) :=
  fun a b => M a b + M a v + M u b + M u v

private theorem anchor_zero {n m : ℕ} (u : Fin n) (v : Fin m) :
    anchor u v (0 : Matrix (Fin n) (Fin m) (ZMod 2)) = 0 := by
  ext a b; simp [anchor]

private theorem anchor_add {n m : ℕ} (u : Fin n) (v : Fin m)
    (A B : Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (A + B) = anchor u v A + anchor u v B := by
  ext a b; simp only [anchor, Matrix.add_apply]; ring

private theorem anchor_smul {n m : ℕ} (u : Fin n) (v : Fin m) (c : ZMod 2)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (c • A) = c • anchor u v A := by
  ext a b; simp only [anchor, Matrix.smul_apply, smul_eq_mul]; ring

private def IsSep {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod 2)) : Prop :=
  ∃ (α : Fin n → ZMod 2) (β : Fin m → ZMod 2), ∀ a b, M a b = α a + β b

private theorem anchor_of_isSep {n m : ℕ} (u : Fin n) (v : Fin m)
    {M : Matrix (Fin n) (Fin m) (ZMod 2)} (hM : IsSep M) :
    anchor u v M = 0 := by
  obtain ⟨α, β, h⟩ := hM
  ext a b
  simp only [anchor, h, Matrix.zero_apply]
  calc α a + β b + (α a + β v) + (α u + β b) + (α u + β v)
      = (α a + α a) + (α u + α u) + (β b + β b) + (β v + β v) := by ring
    _ = 0 := by simp [zmod2_add_self]

private theorem isSep_const {n m : ℕ} (c : ZMod 2) :
    IsSep (Matrix.of (fun (_ : Fin n) (_ : Fin m) => c)) :=
  ⟨fun _ => c, fun _ => 0, fun _ _ => by simp⟩

private theorem isSep_add {n m : ℕ} {A B : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : IsSep A) (hB : IsSep B) : IsSep (A + B) := by
  obtain ⟨α1, β1, h1⟩ := hA
  obtain ⟨α2, β2, h2⟩ := hB
  refine ⟨fun a => α1 a + α2 a, fun b => β1 b + β2 b, fun a b => ?_⟩
  simp only [Matrix.add_apply, h1, h2]
  ring

private theorem isSep_smul {n m : ℕ} (c : ZMod 2) {A : Matrix (Fin n) (Fin m) (ZMod 2)}
    (hA : IsSep A) : IsSep (c • A) := by
  obtain ⟨α, β, h⟩ := hA
  refine ⟨fun a => c * α a, fun b => c * β b, fun a b => ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, h]
  ring

private theorem anchor_vecMulVec_rank_le_one {n m : ℕ} (u : Fin n) (v : Fin m)
    (α : Fin n → ZMod 2) (β : Fin m → ZMod 2) :
    (anchor u v (Matrix.vecMulVec α β)).rank ≤ 1 := by
  have heq : anchor u v (Matrix.vecMulVec α β) =
      Matrix.vecMulVec (fun a => α a + α u) (fun b => β b + β v) := by
    ext a b
    simp only [anchor, Matrix.vecMulVec_apply]
    ring
  rw [heq]
  exact Matrix.rank_vecMulVec_le _ _

private theorem countP_eq_card_filter {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = ((Finset.univ : Finset (Fin l.length)).filter (fun idx => p l[idx.val] = true)).card := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih, Finset.card_filter, Finset.card_filter]
    have hs : ∑ idx : Fin (xs.length + 1), (if p (x :: xs)[idx.val] = true then 1 else 0) =
        (if p x = true then 1 else 0) + ∑ idx : Fin xs.length, (if p xs[idx.val] = true then 1 else 0) :=
      Fin.sum_univ_succ (fun idx : Fin (xs.length + 1) => if p (x :: xs)[idx.val] = true then 1 else 0)
    change (∑ idx : Fin xs.length, if p xs[idx.val] = true then 1 else 0) +
        (if p x = true then 1 else 0) =
      ∑ idx : Fin (xs.length + 1), if p (x :: xs)[idx.val] = true then 1 else 0
    rw [hs, Nat.add_comm]

private theorem forward_aux {n m q : ℕ} (G : Fin q → Fin n → Fin m → Bool)
    (u : Fin n) (v : Fin m) (t : ℕ)
    (C : Circuit) (tap : Fin q → ℕ)
    (hRB : ReadsBack (n + m) C)
    (hfan : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (hcnt : C.gates.countP nonlinear ≤ t)
    (htap : ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates, tap j⟩) :
    let F := ZMod 2
    let Mask := Fin q → F
    let Mat := Matrix (Fin n) (Fin m) F
    let entry := fun j a b => if G j a b then (1 : F) else 0
    let anchored : Fin q → Mat := fun j a b =>
      entry j a b + entry j a v + entry j u b + entry j u v
    ∃ blocks : Mask → Mat,
      (∀ j : Fin q, anchored j = ∑ h : Mask, (h j) • blocks h) ∧
      (∑ h : Mask, ((blocks h).rank + 1) / 2) ≤ t := by
  intro F Mask Mat entry anchored
  let N := C.gates.length
  let val : ℕ → Mat := fun w a b => b2z ((C.wires (oneEach a b)).getD w false)
  let dep : ℕ → ℕ := fun w => (depths (n + m) C).getD w 0
  have hval_in_left : ∀ w < n, IsSep (val w) := by
    intro w hw
    refine ⟨fun a => b2z (decide ((⟨w, hw⟩ : Fin n) = a)), fun _ => 0, fun a b => ?_⟩
    simp only [val, wires_eq_runFold]
    rw [runFold_getD_prefix _ _ _ w false (by rw [oneEach_length]; omega),
      oneEach_getD_left a b w hw, add_zero]
  have hval_in_right : ∀ w, n ≤ w → w < n + m → IsSep (val w) := by
    intro w hlo hhi
    refine ⟨fun _ => 0, fun b => b2z (decide ((⟨w - n, by omega⟩ : Fin m) = b)), fun a b => ?_⟩
    simp only [val, wires_eq_runFold]
    rw [runFold_getD_prefix _ _ _ w false (by rw [oneEach_length]; omega),
      oneEach_getD_right a b w hlo hhi, zero_add]
  have hval_oob : ∀ w, n + m + N ≤ w → val w = 0 := by
    intro w hw
    ext a b
    simp only [val, wires_eq_runFold]
    rw [getD_of_ge _ w false (by rw [runFold_length, oneEach_length]; exact hw)]
    rfl
  have hdep0_sep : ∀ w : ℕ, dep w = 0 → IsSep (val w) := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hdep0
      by_cases hlt1 : w < n
      · exact hval_in_left w hlt1
      · by_cases hlt2 : w < n + m
        · exact hval_in_right w (by omega) hlt2
        · by_cases hlt3 : w < n + m + N
          · let idx := w - (n + m)
            have hidx : idx < C.gates.length := by omega
            have hw_eq : w = n + m + idx := by omega
            set g := C.gates[idx]
            have hdep_g : dep w = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat := by
              rw [hw_eq]
              exact depths_getD_gate C hRB idx hidx
            rw [hdep0] at hdep_g
            have hnl0 : (nonlinear g).toNat = 0 := by omega
            have hnl_false : nonlinear g = false := by
              cases h : nonlinear g
              · rfl
              · simp [h] at hnl0
            have hmax0 : (g.inputs.map dep).foldr max 0 = 0 := by omega
            have hin_dep0 : ∀ i ∈ g.inputs, dep i = 0 := by
              intro i hi
              have hle : dep i ≤ 0 := by
                rw [← hmax0]
                exact mem_le_foldr_max (List.mem_map_of_mem hi)
              exact Nat.eq_zero_of_le_zero hle
            have hin_lt : ∀ i ∈ g.inputs, i < w := by
              intro i hi
              have hrb := hRB idx hidx i
              rw [gateAt_eq_getElem C idx hidx] at hrb
              have := hrb hi
              omega
            have hglen : g.inputs.length ≤ 2 := hfan g (List.getElem_mem hidx)
            have hval_g : ∀ a b, val w a b =
                b2z (g.op.eval (g.inputs.map fun i => (C.wires (oneEach a b)).getD i false)) := by
              intro a b
              simp only [val]
              rw [hw_eq, wires_getD_gate C hRB a b idx hidx]
            rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
            · refine ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun a b => ?_⟩
              rw [hval_g a b, hlist]; simp
            · obtain ⟨c0, c1, haff⟩ := gate_eval_one_affine g.op
              have hi1_sep : IsSep (val i1) :=
                ih i1 (hin_lt i1 (by simp [hlist])) (hin_dep0 i1 (by simp [hlist]))
              have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 := by
                ext a b
                rw [hval_g a b, hlist]
                exact haff ((C.wires (oneEach a b)).getD i1 false)
              rw [hcomb]
              exact isSep_add (isSep_const c0) (isSep_smul c1 hi1_sep)
            · have hrest : rest = [] := by
                rw [hlist] at hglen
                cases rest with
                | nil => rfl
                | cons _ _ => simp at hglen
              subst hrest
              obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
              have hxor_false : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                  (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
                unfold nonlinear at hnl_false
                rw [hlist] at hnl_false
                simpa using hnl_false
              have hi1_sep : IsSep (val i1) :=
                ih i1 (hin_lt i1 (by simp [hlist])) (hin_dep0 i1 (by simp [hlist]))
              have hi2_sep : IsSep (val i2) :=
                ih i2 (hin_lt i2 (by simp [hlist])) (hin_dep0 i2 (by simp [hlist]))
              have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 + c2 • val i2 := by
                ext a b
                rw [hval_g a b, hlist]
                have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
                  ((C.wires (oneEach a b)).getD i2 false)
                rw [hxor_false] at hp
                simp only [b2z, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hp
                exact hp
              rw [hcomb]
              exact isSep_add (isSep_add (isSep_const c0) (isSep_smul c1 hi1_sep)) (isSep_smul c2 hi2_sep)
          · rw [hval_oob w (by omega)]
            exact isSep_const 0
  let NL1 : Finset (Fin N) :=
    Finset.univ.filter (fun idx => nonlinear C.gates[idx.val] = true ∧ dep (n + m + idx.val) = 1)
  have hNL1_le : NL1.card ≤ t := by
    have hsub : NL1 ⊆ Finset.univ.filter (fun idx : Fin N => nonlinear C.gates[idx.val] = true) := by
      intro idx hidx
      simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      exact hidx.1
    calc NL1.card
        ≤ (Finset.univ.filter (fun idx : Fin N => nonlinear C.gates[idx.val] = true)).card :=
          Finset.card_le_card hsub
      _ = C.gates.countP nonlinear := (countP_eq_card_filter nonlinear C.gates).symm
      _ ≤ t := hcnt
  let Mgate : Fin N → Mat := fun idx => anchor u v (val (n + m + idx.val))
  have hMgate_rank : ∀ idx ∈ NL1, (Mgate idx).rank ≤ 2 := by
    intro idx hidx
    simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    obtain ⟨hnl, hdep1⟩ := hidx
    set g := C.gates[idx.val]
    have hlen2 : g.inputs.length = 2 := by
      unfold nonlinear at hnl
      simp only [Bool.and_eq_true, beq_iff_eq] at hnl
      exact hnl.1
    have hxor_true : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = true := by
      unfold nonlinear at hnl
      simp only [Bool.and_eq_true, beq_iff_eq] at hnl
      exact hnl.2
    rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, _ | ⟨_, _⟩⟩⟩
    · simp [hlist] at hlen2
    · simp [hlist] at hlen2
    · have hdep_g : dep (n + m + idx.val) = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat :=
        depths_getD_gate C hRB idx.val idx.isLt
      rw [hdep1, hnl, hlist] at hdep_g
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_true] at hdep_g
      have hdi1 : dep i1 = 0 := by omega
      have hdi2 : dep i2 = 0 := by omega
      obtain ⟨α1, β1, h1⟩ := hdep0_sep i1 hdi1
      obtain ⟨α2, β2, h2⟩ := hdep0_sep i2 hdi2
      obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
      have hdecomp : Mgate idx =
          anchor u v (Matrix.vecMulVec α1 β2) + anchor u v (Matrix.vecMulVec α2 β1) := by
        have hsep_part : IsSep (Matrix.of fun (a : Fin n) (b : Fin m) =>
            c0 + c1 * (α1 a + β1 b) + c2 * (α2 a + β2 b) + (α1 a * α2 a + β1 b * β2 b)) := by
          refine ⟨fun a => c0 + c1 * α1 a + c2 * α2 a + α1 a * α2 a,
            fun b => c1 * β1 b + c2 * β2 b + β1 b * β2 b, fun a b => ?_⟩
          simp only [Matrix.of_apply]
          ring
        have hval_eq : val (n + m + idx.val) =
            (Matrix.vecMulVec α1 β2 + Matrix.vecMulVec α2 β1) +
            (Matrix.of fun (a : Fin n) (b : Fin m) =>
              c0 + c1 * (α1 a + β1 b) + c2 * (α2 a + β2 b) + (α1 a * α2 a + β1 b * β2 b)) := by
          ext a b
          have hw := wires_getD_gate C hRB a b idx.val idx.isLt
          have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
            ((C.wires (oneEach a b)).getD i2 false)
          rw [hxor_true] at hp
          have hv1 : b2z ((C.wires (oneEach a b)).getD i1 false) = α1 a + β1 b := h1 a b
          have hv2 : b2z ((C.wires (oneEach a b)).getD i2 false) = α2 a + β2 b := h2 a b
          change b2z ((C.wires (oneEach a b)).getD (n + m + idx.val) false) = _
          rw [hw, show C.gates[idx.val] = g from rfl, hlist]
          simp only [List.map_cons, List.map_nil]
          rw [hp, hv1, hv2]
          simp only [b2z, ↓reduceIte, one_mul, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.of_apply]
          ring
        change anchor u v (val (n + m + idx.val)) = _
        rw [hval_eq, anchor_add, anchor_add, anchor_of_isSep u v hsep_part, add_zero]
      rw [hdecomp]
      calc (anchor u v (Matrix.vecMulVec α1 β2) + anchor u v (Matrix.vecMulVec α2 β1)).rank
          ≤ (anchor u v (Matrix.vecMulVec α1 β2)).rank + (anchor u v (Matrix.vecMulVec α2 β1)).rank :=
            matrix_rank_add_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (anchor_vecMulVec_rank_le_one u v α1 β2)
            (anchor_vecMulVec_rank_le_one u v α2 β1)
        _ = 2 := rfl
    · simp [hlist] at hlen2
  have hdep1_span : ∀ w : ℕ, dep w ≤ 1 →
      ∃ coeff : Fin N → F, anchor u v (val w) = ∑ idx ∈ NL1, coeff idx • Mgate idx := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro hdw
      by_cases h0 : dep w = 0
      · refine ⟨0, ?_⟩
        rw [anchor_of_isSep u v (hdep0_sep w h0)]
        simp
      · have hdw1 : dep w = 1 := by omega
        have hge : n + m ≤ w := by
          by_contra hlt
          have := depths_getD_input (n + m) C w (by omega)
          exact h0 this
        have hlt : w < n + m + N := by
          by_contra hge2
          have := depths_getD_oob (n + m) C w (by omega)
          exact h0 this
        let idx : Fin N := ⟨w - (n + m), by omega⟩
        have hw_eq : w = n + m + idx.val := by simp [idx]; omega
        set g := C.gates[idx.val]
        by_cases hnl : nonlinear g = true
        · have hmem : idx ∈ NL1 := by
            simp only [NL1, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hnl, by rw [← hw_eq]; exact hdw1⟩
          refine ⟨fun k => if k = idx then 1 else 0, ?_⟩
          rw [Finset.sum_eq_single idx]
          · simp [Mgate, hw_eq]
          · intro k _ hne; simp [hne]
          · intro hnot; exact False.elim (hnot hmem)
        · have hnl_false : nonlinear g = false := Bool.eq_false_iff.2 hnl
          have hdep_g : dep w = (g.inputs.map dep).foldr max 0 + (nonlinear g).toNat := by
            rw [hw_eq]; exact depths_getD_gate C hRB idx.val idx.isLt
          have hin_le1 : ∀ i ∈ g.inputs, dep i ≤ 1 := by
            intro i hi
            have hle := mem_le_foldr_max (List.mem_map_of_mem (f := dep) hi)
            omega
          have hin_lt : ∀ i ∈ g.inputs, i < w := by
            intro i hi
            have hrb := hRB idx.val idx.isLt i
            rw [gateAt_eq_getElem C idx.val idx.isLt] at hrb
            have := hrb hi
            omega
          have hglen : g.inputs.length ≤ 2 := hfan g (List.getElem_mem idx.isLt)
          have hval_g : ∀ a b, val w a b =
              b2z (g.op.eval (g.inputs.map fun i => (C.wires (oneEach a b)).getD i false)) := by
            intro a b
            simp only [val]
            rw [hw_eq, wires_getD_gate C hRB a b idx.val idx.isLt]
          rcases hlist : g.inputs with _ | ⟨i1, _ | ⟨i2, rest⟩⟩
          · refine ⟨0, ?_⟩
            have hsep : IsSep (val w) := ⟨fun _ => b2z (g.op.eval []), fun _ => 0, fun a b => by
              rw [hval_g a b, hlist]; simp⟩
            rw [anchor_of_isSep u v hsep]; simp
          · obtain ⟨c0, c1, haff⟩ := gate_eval_one_affine g.op
            obtain ⟨cf1, hcf1⟩ := ih i1 (hin_lt i1 (by simp [hlist])) (hin_le1 i1 (by simp [hlist]))
            refine ⟨fun k => c1 * cf1 k, ?_⟩
            have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 := by
              ext a b; rw [hval_g a b, hlist]
              exact haff ((C.wires (oneEach a b)).getD i1 false)
            rw [hcomb, anchor_add, anchor_of_isSep u v (isSep_const c0), zero_add,
              anchor_smul, hcf1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul]
          · have hrest : rest = [] := by
              rw [hlist] at hglen
              cases rest with
              | nil => rfl
              | cons _ _ => simp at hglen
            subst hrest
            obtain ⟨c0, c1, c2, hpoly⟩ := gate_eval_two_poly g.op
            have hxor_false : xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
                (xor (g.op.eval [true, false]) (g.op.eval [true, true])) = false := by
              unfold nonlinear at hnl_false
              rw [hlist] at hnl_false
              simpa using hnl_false
            obtain ⟨cf1, hcf1⟩ := ih i1 (hin_lt i1 (by simp [hlist])) (hin_le1 i1 (by simp [hlist]))
            obtain ⟨cf2, hcf2⟩ := ih i2 (hin_lt i2 (by simp [hlist])) (hin_le1 i2 (by simp [hlist]))
            refine ⟨fun k => c1 * cf1 k + c2 * cf2 k, ?_⟩
            have hcomb : val w = Matrix.of (fun (_ : Fin n) (_ : Fin m) => c0) + c1 • val i1 + c2 • val i2 := by
              ext a b; rw [hval_g a b, hlist]
              have hp := hpoly ((C.wires (oneEach a b)).getD i1 false)
                ((C.wires (oneEach a b)).getD i2 false)
              rw [hxor_false] at hp
              simp only [b2z, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at hp
              exact hp
            rw [hcomb, anchor_add, anchor_add, anchor_of_isSep u v (isSep_const c0), zero_add,
              anchor_smul, anchor_smul, hcf1, hcf2, Finset.smul_sum, Finset.smul_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [add_smul, smul_smul, smul_smul]
  have hrep_j : ∀ j : Fin q, ∃ coeff : Fin N → F,
      anchored j = ∑ idx ∈ NL1, coeff idx • Mgate idx := by
    intro j
    obtain ⟨hdep_j, hrepr_j⟩ := htap j
    obtain ⟨coeff, hcoeff⟩ := hdep1_span (tap j) hdep_j
    refine ⟨coeff, ?_⟩
    have hval_j : val (tap j) = entry j := by
      ext a b
      have hr := hrepr_j a b
      change (C.wires (oneEach a b)).getD (tap j) false = G j a b at hr
      simp only [val, entry, b2z, hr]
    change anchor u v (entry j) = _
    rw [← hval_j]
    exact hcoeff
  choose coeff hcoeff using hrep_j
  let maskOf : Fin N → Mask := fun idx j => coeff j idx
  let blocks : Mask → Mat := fun h => ∑ idx ∈ NL1.filter (fun idx => maskOf idx = h), Mgate idx
  refine ⟨blocks, ?_, ?_⟩
  · intro j
    rw [hcoeff j]
    have hpart : ∀ idx ∈ NL1, coeff j idx • Mgate idx = (maskOf idx j) • Mgate idx := fun _ _ => rfl
    calc ∑ idx ∈ NL1, coeff j idx • Mgate idx
        = ∑ h : Mask, ∑ idx ∈ NL1.filter (fun idx => maskOf idx = h), coeff j idx • Mgate idx := by
          rw [Finset.sum_fiberwise_of_maps_to (fun idx _ => Finset.mem_univ (maskOf idx))]
      _ = ∑ h : Mask, (h j) • blocks h := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hm : maskOf idx = h := (Finset.mem_filter.1 hidx).2
          rw [← hm]
  · have hstep : ∀ h : Mask, ((blocks h).rank + 1) / 2 ≤
        (NL1.filter (fun idx => maskOf idx = h)).card := by
      intro h
      let Sh := NL1.filter (fun idx => maskOf idx = h)
      have hrank_le : (blocks h).rank ≤ 2 * Sh.card := by
        calc (blocks h).rank
            ≤ ∑ idx ∈ Sh, (Mgate idx).rank := matrix_rank_sum_le Sh Mgate
          _ ≤ ∑ _idx ∈ Sh, 2 := Finset.sum_le_sum fun idx hidx =>
              hMgate_rank idx (Finset.mem_filter.1 hidx).1
          _ = 2 * Sh.card := by simp [Nat.mul_comm]
      change ((blocks h).rank + 1) / 2 ≤ Sh.card
      omega
    calc ∑ h : Mask, ((blocks h).rank + 1) / 2
        ≤ ∑ h : Mask, (NL1.filter (fun idx => maskOf idx = h)).card :=
          Finset.sum_le_sum fun h _ => hstep h
      _ = NL1.card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := maskOf) (t := Finset.univ)
            (fun idx _ => Finset.mem_univ (maskOf idx))]
      _ ≤ t := hNL1_le

private def GoodCirc (n m : ℕ) (gs : List Gate) : Prop :=
  ReadsBack (n + m) ⟨gs, 0⟩ ∧ ∀ g ∈ gs, g.inputs.length ≤ 2

private def valOf {n m : ℕ} (gs : List Gate) (w : ℕ) (a : Fin n) (b : Fin m) : ZMod 2 :=
  b2z (((Circuit.mk gs 0).wires (oneEach a b)).getD w false)

private def depOf (n m : ℕ) (gs : List Gate) (w : ℕ) : ℕ :=
  (depths (n + m) ⟨gs, 0⟩).getD w 0

private theorem valOf_append_prefix {n m : ℕ} (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < n + m + gs1.length) (a : Fin n) (b : Fin m) :
    valOf (gs1 ++ gs2) w a b = valOf gs1 w a b := by
  simp only [valOf, wires_eq_runFold]
  rw [runFold_append]
  have hlen : w < (runFold (fun w g => g.op.eval (g.inputs.map fun i => w.getD i false))
      (oneEach a b) gs1).length := by
    rw [runFold_length, oneEach_length]; exact hw
  rw [runFold_getD_prefix _ _ gs2 w false hlen]

private theorem depOf_append_prefix (n m : ℕ) (gs1 gs2 : List Gate) (w : ℕ)
    (hw : w < n + m + gs1.length) :
    depOf n m (gs1 ++ gs2) w = depOf n m gs1 w := by
  simp only [depOf, depths_eq_runFold]
  rw [runFold_append]
  have hlen : w < (runFold (fun ds g =>
      (g.inputs.map fun a => ds.getD a 0).foldr max 0 + (nonlinear g).toNat)
      (List.replicate (n + m) 0) gs1).length := by
    rw [runFold_length, List.length_replicate]; exact hw
  rw [runFold_getD_prefix _ _ gs2 w 0 hlen]

private theorem goodCirc_append_gate {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (g : Gate) (hlen : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + m + gs.length) :
    GoodCirc n m (gs ++ [g]) := by
  refine ⟨?_, ?_⟩
  · intro j hj i hi
    rw [gateAt_eq_getElem ⟨gs ++ [g], 0⟩ j hj] at hi
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · rw [List.getElem_append_left hlt] at hi
      have hrb := hgs.1 j hlt i
      rw [gateAt_eq_getElem ⟨gs, 0⟩ j hlt] at hrb
      exact hrb hi
    · have hjeq : j = gs.length := by omega
      subst hjeq
      rw [List.getElem_append_right (le_refl _)] at hi
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi
      exact hin i hi
  · intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h2
    · exact hgs.2 g' h1
    · simp only [List.mem_singleton] at h2
      rw [h2]; exact hlen

private theorem append_gate_eval {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (g : Gate) (hlen : g.inputs.length ≤ 2) (hin : ∀ i ∈ g.inputs, i < n + m + gs.length) :
    let gs' := gs ++ [g]
    let w := n + m + gs.length
    GoodCirc n m gs' ∧
    w < n + m + gs'.length ∧
    gs'.countP nonlinear = gs.countP nonlinear + (nonlinear g).toNat ∧
    depOf n m gs' w = (g.inputs.map (depOf n m gs)).foldr max 0 + (nonlinear g).toNat ∧
    ∀ (a : Fin n) (b : Fin m),
      valOf gs' w a b = b2z (g.op.eval (g.inputs.map fun i => ((Circuit.mk gs 0).wires (oneEach a b)).getD i false)) := by
  intro gs' w
  have hgood' : GoodCirc n m gs' := goodCirc_append_gate gs hgs g hlen hin
  have hidx : gs.length < gs'.length := by simp [gs']
  have hget : gs'[gs.length] = g := by simp [gs']
  refine ⟨hgood', by simp [w, gs'], ?_, ?_, ?_⟩
  · simp only [gs', List.countP_append, List.countP_cons, List.countP_nil]
    cases nonlinear g <;> simp
  · have hd := depths_getD_gate ⟨gs', 0⟩ hgood'.1 gs.length hidx
    change (depths (n + m) ⟨gs', 0⟩).getD (n + m + gs.length) 0 = _
    rw [hd, hget]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    exact depOf_append_prefix n m gs [g] i (hin i hi)
  · intro a b
    have hw := wires_getD_gate ⟨gs', 0⟩ hgood'.1 a b gs.length hidx
    change b2z (((Circuit.mk gs' 0).wires (oneEach a b)).getD w false) = _
    rw [hw, hget]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    have hpre := valOf_append_prefix gs [g] i (hin i hi) a b
    exact b2z_inj hpre

private theorem buildConst0 {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = 0 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = 0 := by
  let g : Gate := ⟨GateOp.or, []⟩
  have hnl : nonlinear g = false := by decide
  obtain ⟨hgood', hwlt, hcnt, hdep, hval⟩ := append_gate_eval gs hgs g (by decide) (by simp [g])
  refine ⟨[g], n + m + gs.length, hgood', hwlt, ?_, ?_, ?_⟩
  · rw [hcnt, hnl]; simp
  · rw [hdep, hnl]; simp [g]
  · intro a b; rw [hval a b]; rfl

private theorem buildXor {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (x y : ℕ) (hx : x < n + m + gs.length) (hy : y < n + m + gs.length) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = max (depOf n m gs x) (depOf n m gs y) ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = valOf gs x a b + valOf gs y a b := by
  let g1 : Gate := ⟨GateOp.mod 2, [x, y]⟩
  have hnl1 : nonlinear g1 = false := rfl
  obtain ⟨hgood1, hw1lt, hcnt1, hdep1, hval1⟩ := append_gate_eval gs hgs g1 (by simp [g1]) (by
    intro i hi; simp only [g1, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  set gs1 := gs ++ [g1]
  set w1 := n + m + gs.length
  let g2 : Gate := ⟨GateOp.not, [w1]⟩
  have hnl2 : nonlinear g2 = false := rfl
  obtain ⟨hgood2, hw2lt, hcnt2, hdep2, hval2⟩ := append_gate_eval gs1 hgood1 g2 (by simp [g2]) (by
    intro i hi; simp only [g2, List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [hi]; exact hw1lt)
  refine ⟨[g1, g2], n + m + gs1.length, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gs1, List.append_assoc] using hgood2
  · simp [gs1]
  · have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hcnt2, hcnt1, hnl1, hnl2]; simp
  · have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hdep2, hnl2]
    simp only [g2, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Bool.toNat_false,
      Nat.max_zero, add_zero]
    rw [hdep1, hnl1]
    simp [g1]
  · intro a b
    have hEq : gs ++ [g1, g2] = gs1 ++ [g2] := by simp [gs1, List.append_assoc]
    rw [hEq, hval2 a b]
    have hv1 := hval1 a b
    have hbit1 : ((Circuit.mk gs1 0).wires (oneEach a b)).getD w1 false =
        g1.op.eval [((Circuit.mk gs 0).wires (oneEach a b)).getD x false,
                    ((Circuit.mk gs 0).wires (oneEach a b)).getD y false] :=
      b2z_inj hv1
    simp only [g1, g2, List.map_cons, List.map_nil, hbit1, valOf]
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD x false = bx
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD y false = by_
    cases bx <;> cases by_ <;> decide

private theorem buildAnd {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (x y : ℕ) (hx : x < n + m + gs.length) (hy : y < n + m + gs.length) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear + 1 ∧
      depOf n m gs' w = max (depOf n m gs x) (depOf n m gs y) + 1 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = valOf gs x a b * valOf gs y a b := by
  let g : Gate := ⟨GateOp.and, [x, y]⟩
  have hnl : nonlinear g = true := rfl
  obtain ⟨hgood', hwlt, hcnt, hdep, hval⟩ := append_gate_eval gs hgs g (by simp [g]) (by
    intro i hi; simp only [g, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption)
  refine ⟨[g], n + m + gs.length, hgood', hwlt, ?_, ?_, ?_⟩
  · rw [hcnt, hnl]; simp
  · rw [hdep, hnl]; simp [g]
  · intro a b
    rw [hval a b]
    simp only [g, List.map_cons, List.map_nil, valOf]
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD x false = bx
    generalize ((Circuit.mk gs 0).wires (oneEach a b)).getD y false = by_
    cases bx <;> cases by_ <;> decide

private theorem buildXorList {n m : ℕ} (ws : List ℕ) (dmax : ℕ) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      (∀ i ∈ ws, i < n + m + gs.length ∧ depOf n m gs i ≤ dmax) →
      ∃ (extra : List Gate) (w : ℕ),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
        gs'.countP nonlinear = gs.countP nonlinear ∧
        depOf n m gs' w ≤ dmax ∧
        ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = (ws.map (fun i => valOf gs i a b)).sum := by
  induction ws with
  | nil =>
    intro gs hgs _
    obtain ⟨extra, w, hgood', hwlt, hcnt, hdep, hval⟩ := buildConst0 gs hgs
    exact ⟨extra, w, hgood', hwlt, hcnt, by omega, fun a b => by simpa using hval a b⟩
  | cons x rest ih =>
    intro gs hgs hws
    obtain ⟨hx_lt, hx_dep⟩ := hws x (by simp)
    obtain ⟨extra1, w1, hgood1, hw1lt, hcnt1, hdep1, hval1⟩ :=
      ih gs hgs (fun i hi => hws i (by simp [hi]))
    set gs1 := gs ++ extra1
    have hx_lt1 : x < n + m + gs1.length := by
      simp only [gs1, List.length_append]; omega
    obtain ⟨extra2, w2, hgood2, hw2lt, hcnt2, hdep2, hval2⟩ :=
      buildXor gs1 hgood1 x w1 hx_lt1 hw1lt
    refine ⟨extra1 ++ extra2, w2, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [gs1, List.append_assoc] using hgood2
    · simpa [gs1, List.append_assoc] using hw2lt
    · rw [← List.append_assoc, hcnt2, hcnt1]
    · rw [← List.append_assoc, hdep2, depOf_append_prefix n m gs extra1 x hx_lt]
      exact max_le hx_dep hdep1
    · intro a b
      rw [← List.append_assoc, hval2 a b, valOf_append_prefix gs extra1 x hx_lt a b, hval1 a b]
      rfl

private theorem buildSep {n m : ℕ} (gs : List Gate) (hgs : GoodCirc n m gs)
    (α : Fin n → ZMod 2) (β : Fin m → ZMod 2) :
    ∃ (extra : List Gate) (w : ℕ),
      let gs' := gs ++ extra
      GoodCirc n m gs' ∧ w < n + m + gs'.length ∧
      gs'.countP nonlinear = gs.countP nonlinear ∧
      depOf n m gs' w = 0 ∧
      ∀ (a : Fin n) (b : Fin m), valOf gs' w a b = α a + β b := by
  let wsL : List ℕ := ((List.finRange n).filter (fun i => decide (α i = 1))).map Fin.val
  let wsR : List ℕ := ((List.finRange m).filter (fun j => decide (β j = 1))).map (fun j => n + j.val)
  let ws : List ℕ := wsL ++ wsR
  have hws : ∀ i ∈ ws, i < n + m + gs.length ∧ depOf n m gs i ≤ 0 := by
    intro i hi
    rcases List.mem_append.1 hi with hL | hR
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hL
      exact ⟨by omega, by rw [depOf, depths_getD_input (n + m) ⟨gs, 0⟩ k.val (by omega)]⟩
    · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hR
      exact ⟨by omega, by rw [depOf, depths_getD_input (n + m) ⟨gs, 0⟩ (n + k.val) (by omega)]⟩
  obtain ⟨extra, w, hgood', hwlt, hcnt, hdep, hval⟩ := buildXorList ws 0 gs hgs hws
  refine ⟨extra, w, hgood', hwlt, hcnt, Nat.eq_zero_of_le_zero hdep, fun a b => ?_⟩
  rw [hval a b]
  simp only [ws, List.map_append, List.sum_append]
  have hLsum : (wsL.map (fun i => valOf gs i a b)).sum = α a := by
    have hmap : wsL.map (fun i => valOf gs i a b) =
        ((List.finRange n).filter (fun i => decide (α i = 1))).map
          (fun i => b2z (decide (i = a))) := by
      simp only [wsL, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp_apply, valOf, wires_eq_runFold]
      rw [runFold_getD_prefix _ _ _ i.val false (by rw [oneEach_length]; omega),
        oneEach_getD_left a b i.val i.isLt]
    rw [hmap]
    have hnodup : ((List.finRange n).filter (fun i => decide (α i = 1))).Nodup :=
      (List.nodup_finRange n).filter _
    have hsum_fin : (((List.finRange n).filter (fun i => decide (α i = 1))).map
        (fun i => b2z (decide (i = a)))).sum =
        ∑ i ∈ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset,
          b2z (decide (i = a)) := by
      rw [← List.sum_toFinset _ hnodup]
    rw [hsum_fin]
    by_cases ha : α a = 1
    · have hmem : a ∈ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset := by
        simp [ha]
      rw [Finset.sum_eq_single a]
      · simp [b2z, ha]
      · intro i _ hne; simp [b2z, hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have ha0 : α a = 0 := by rcases zmod2_cases (α a) with h | h; exact h; exact False.elim (ha h)
      have hnot : a ∉ ((List.finRange n).filter (fun i => decide (α i = 1))).toFinset := by
        simp [ha]
      rw [Finset.sum_eq_zero]
      · exact ha0.symm
      · intro i hi
        have hne : i ≠ a := fun heq => hnot (heq ▸ hi)
        simp [b2z, hne]
  have hRsum : (wsR.map (fun i => valOf gs i a b)).sum = β b := by
    have hmap : wsR.map (fun i => valOf gs i a b) =
        ((List.finRange m).filter (fun j => decide (β j = 1))).map
          (fun j => b2z (decide (j = b))) := by
      simp only [wsR, List.map_map]
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, valOf, wires_eq_runFold]
      rw [runFold_getD_prefix _ _ _ (n + j.val) false (by rw [oneEach_length]; omega),
        oneEach_getD_right a b (n + j.val) (by omega) (by omega)]
      have hfin : (⟨n + j.val - n, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left n j.val)
      rw [hfin]
    rw [hmap]
    have hnodup : ((List.finRange m).filter (fun j => decide (β j = 1))).Nodup :=
      (List.nodup_finRange m).filter _
    have hsum_fin : (((List.finRange m).filter (fun j => decide (β j = 1))).map
        (fun j => b2z (decide (j = b)))).sum =
        ∑ j ∈ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset,
          b2z (decide (j = b)) := by
      rw [← List.sum_toFinset _ hnodup]
    rw [hsum_fin]
    by_cases hb : β b = 1
    · have hmem : b ∈ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset := by
        simp [hb]
      rw [Finset.sum_eq_single b]
      · simp [b2z, hb]
      · intro j _ hne; simp [b2z, hne]
      · intro hnot; exact False.elim (hnot hmem)
    · have hb0 : β b = 0 := by rcases zmod2_cases (β b) with h | h; exact h; exact False.elim (hb h)
      have hnot : b ∉ ((List.finRange m).filter (fun j => decide (β j = 1))).toFinset := by
        simp [hb]
      rw [Finset.sum_eq_zero]
      · exact hb0.symm
      · intro j hj
        have hne : j ≠ b := fun heq => hnot (heq ▸ hj)
        simp [b2z, hne]
  rw [hLsum, hRsum]

private abbrev PairItem (n m q : ℕ) : Type :=
  (Fin q → ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) × (Fin m → ZMod 2)

private def PairItem.mask {n m q : ℕ} (p : PairItem n m q) : Fin q → ZMod 2 := p.1
private def PairItem.a1 {n m q : ℕ} (p : PairItem n m q) : Fin n → ZMod 2 := p.2.1
private def PairItem.b1 {n m q : ℕ} (p : PairItem n m q) : Fin m → ZMod 2 := p.2.2.1
private def PairItem.a2 {n m q : ℕ} (p : PairItem n m q) : Fin n → ZMod 2 := p.2.2.2.1
private def PairItem.b2 {n m q : ℕ} (p : PairItem n m q) : Fin m → ZMod 2 := p.2.2.2.2

private theorem buildPairs {n m q : ℕ} (ps : List (PairItem n m q)) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      ∃ (extra : List Gate) (ws : List (PairItem n m q × ℕ)),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧
        gs'.countP nonlinear = gs.countP nonlinear + ps.length ∧
        ws.map Prod.fst = ps ∧
        ∀ pw ∈ ws, pw.2 < n + m + gs'.length ∧ depOf n m gs' pw.2 = 1 ∧
          ∀ (a : Fin n) (b : Fin m),
            valOf gs' pw.2 a b = (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b) := by
  induction ps with
  | nil =>
    intro gs hgs
    exact ⟨[], [], by simpa using hgs, by simp, rfl, fun _ h => by simp at h⟩
  | cons p rest ih =>
    intro gs hgs
    obtain ⟨ex1, w1, hgood1, hw1lt, hcnt1, hdep1, hval1⟩ := buildSep gs hgs p.a1 p.b2
    set gs1 := gs ++ ex1
    obtain ⟨ex2, w2, hgood2, hw2lt, hcnt2, hdep2, hval2⟩ := buildSep gs1 hgood1 p.a2 p.b1
    set gs2 := gs1 ++ ex2
    have hw1lt2 : w1 < n + m + gs2.length := by simp only [gs2, List.length_append]; omega
    obtain ⟨ex3, w3, hgood3, hw3lt, hcnt3, hdep3, hval3⟩ := buildAnd gs2 hgood2 w1 w2 hw1lt2 hw2lt
    set gs3 := gs2 ++ ex3
    obtain ⟨ex4, ws4, hgood4, hcnt4, hmap4, hprop4⟩ := ih gs3 hgood3
    refine ⟨ex1 ++ ex2 ++ ex3 ++ ex4, (p, w3) :: ws4, ?_, ?_, ?_, ?_⟩
    · simpa [gs3, gs2, gs1, List.append_assoc] using hgood4
    · have hEq : gs ++ (ex1 ++ ex2 ++ ex3 ++ ex4) = gs3 ++ ex4 := by
        simp [gs3, gs2, gs1, List.append_assoc]
      rw [hEq, hcnt4, hcnt3, hcnt2, hcnt1]
      simp only [List.length_cons]
      omega
    · simp [hmap4]
    · intro pw hpw
      have hEq : gs ++ (ex1 ++ ex2 ++ ex3 ++ ex4) = gs3 ++ ex4 := by
        simp [gs3, gs2, gs1, List.append_assoc]
      rw [hEq]
      rcases List.mem_cons.1 hpw with rfl | hrest
      · refine ⟨by simp only [List.length_append]; omega, ?_, ?_⟩
        · rw [depOf_append_prefix n m gs3 ex4 w3 hw3lt, hdep3,
            depOf_append_prefix n m gs1 ex2 w1 hw1lt, hdep1, hdep2]
          rfl
        · intro a b
          rw [valOf_append_prefix gs3 ex4 w3 hw3lt a b, hval3 a b,
            valOf_append_prefix gs1 ex2 w1 hw1lt a b, hval1 a b, hval2 a b]
      · exact hprop4 pw hrest

private theorem buildOutputs {n m q : ℕ}
    (ws : List (PairItem n m q × ℕ)) (α : Fin q → Fin n → ZMod 2) (β : Fin q → Fin m → ZMod 2)
    (js : List (Fin q)) :
    ∀ (gs : List Gate), GoodCirc n m gs →
      (∀ pw ∈ ws, pw.2 < n + m + gs.length ∧ depOf n m gs pw.2 ≤ 1) →
      ∃ (extra : List Gate) (taps : Fin q → ℕ),
        let gs' := gs ++ extra
        GoodCirc n m gs' ∧
        gs'.countP nonlinear = gs.countP nonlinear ∧
        ∀ j ∈ js,
          taps j < n + m + gs'.length ∧ depOf n m gs' (taps j) ≤ 1 ∧
          ∀ (a : Fin n) (b : Fin m),
            valOf gs' (taps j) a b = α j a + β j b +
              ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
                (fun pw => valOf gs pw.2 a b)).sum := by
  induction js with
  | nil =>
    intro gs hgs _
    exact ⟨[], fun _ => 0, by simpa using hgs, by simp, fun _ h => by simp at h⟩
  | cons j0 rest ih =>
    intro gs hgs hws
    obtain ⟨ex1, wsep, hgood1, hwseplt, hcnt1, hdep1, hval1⟩ := buildSep gs hgs (α j0) (β j0)
    set gs1 := gs ++ ex1
    let sel := (ws.filter (fun pw => decide (pw.1.mask j0 = 1))).map Prod.snd
    have hlist : ∀ i ∈ wsep :: sel, i < n + m + gs1.length ∧ depOf n m gs1 i ≤ 1 := by
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hsel
      · exact ⟨hwseplt, by omega⟩
      · obtain ⟨pw, hpwf, rfl⟩ := List.mem_map.1 hsel
        have hpw := (List.mem_filter.1 hpwf).1
        obtain ⟨hlt, hdep⟩ := hws pw hpw
        exact ⟨by simp only [gs1, List.length_append]; omega,
          by rw [depOf_append_prefix n m gs ex1 pw.2 hlt]; exact hdep⟩
    obtain ⟨ex2, wout, hgood2, hwoutlt, hcnt2, hdep2, hval2⟩ :=
      buildXorList (wsep :: sel) 1 gs1 hgood1 hlist
    set gs2 := gs1 ++ ex2
    have hws2 : ∀ pw ∈ ws, pw.2 < n + m + gs2.length ∧ depOf n m gs2 pw.2 ≤ 1 := by
      intro pw hpw
      obtain ⟨hlt, hdep⟩ := hws pw hpw
      have hEq : gs2 = gs ++ (ex1 ++ ex2) := by simp [gs2, gs1, List.append_assoc]
      exact ⟨by rw [hEq, List.length_append]; omega,
        by rw [hEq, depOf_append_prefix n m gs (ex1 ++ ex2) pw.2 hlt]; exact hdep⟩
    obtain ⟨ex3, taps3, hgood3, hcnt3, htaps3⟩ := ih gs2 hgood2 hws2
    let taps : Fin q → ℕ := fun j => if j = j0 then wout else taps3 j
    refine ⟨ex1 ++ ex2 ++ ex3, taps, ?_, ?_, ?_⟩
    · simpa [gs2, gs1, List.append_assoc] using hgood3
    · have hEq : gs ++ (ex1 ++ ex2 ++ ex3) = gs2 ++ ex3 := by simp [gs2, gs1, List.append_assoc]
      rw [hEq, hcnt3, hcnt2, hcnt1]
    · intro j hj
      have hEq : gs ++ (ex1 ++ ex2 ++ ex3) = gs2 ++ ex3 := by simp [gs2, gs1, List.append_assoc]
      rw [hEq]
      by_cases hjj0 : j = j0
      · subst hjj0
        simp only [taps, ↓reduceIte]
        refine ⟨by simp only [List.length_append]; omega,
          by rw [depOf_append_prefix n m gs2 ex3 wout hwoutlt]; exact hdep2, fun a b => ?_⟩
        rw [valOf_append_prefix gs2 ex3 wout hwoutlt a b, hval2 a b]
        simp only [List.map_cons, List.sum_cons, sel, List.map_map]
        have h1 : valOf gs1 wsep a b = α j a + β j b := hval1 a b
        have hmap_eq : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
            ((fun i => valOf gs1 i a b) ∘ Prod.snd)) =
            ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
              (fun pw => valOf gs pw.2 a b)) := by
          refine List.map_congr_left fun pw hpw => ?_
          have hpw_mem := (List.mem_filter.1 hpw).1
          exact valOf_append_prefix gs ex1 pw.2 (hws pw hpw_mem).1 a b
        rw [h1, hmap_eq]
      · have hjrest : j ∈ rest := by
          rcases List.mem_cons.1 hj with rfl | hr
          · exact False.elim (hjj0 rfl)
          · exact hr
        simp only [taps, hjj0, ↓reduceIte]
        obtain ⟨hlt3, hdep3, hval3⟩ := htaps3 j hjrest
        refine ⟨hlt3, hdep3, fun a b => ?_⟩
        rw [hval3 a b]
        congr 1
        refine congrArg List.sum (List.map_congr_left fun pw hpw => ?_)
        have hpw_mem := (List.mem_filter.1 hpw).1
        have hEq2 : gs2 = gs ++ (ex1 ++ ex2) := by simp [gs2, gs1, List.append_assoc]
        rw [hEq2]
        exact valOf_append_prefix gs (ex1 ++ ex2) pw.2 (hws pw hpw_mem).1 a b

private theorem list_sum_flatMap {α β : Type} [AddCommMonoid β] (f : α → List β) (L : List α) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem backward_aux {n m q : ℕ} (G : Fin q → Fin n → Fin m → Bool)
    (u : Fin n) (v : Fin m) (t : ℕ)
    (blocks : (Fin q → ZMod 2) → Matrix (Fin n) (Fin m) (ZMod 2))
    (hsum : ∀ j : Fin q,
      (fun a b => (if G j a b then (1 : ZMod 2) else 0) +
        (if G j a v then (1 : ZMod 2) else 0) +
        (if G j u b then (1 : ZMod 2) else 0) +
        (if G j u v then (1 : ZMod 2) else 0)) =
      ∑ h : Fin q → ZMod 2, (h j) • blocks h)
    (hrank : (∑ h : Fin q → ZMod 2, ((blocks h).rank + 1) / 2) ≤ t) :
    ∃ (C : Circuit) (tap : Fin q → ℕ),
      ReadsBack (n + m) C ∧
      (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧
      C.gates.countP nonlinear ≤ t ∧
      ∀ j : Fin q, (depths (n + m) C).getD (tap j) 0 ≤ 1 ∧ Represents (G j) ⟨C.gates, tap j⟩ := by
  let F := ZMod 2
  let Mask := Fin q → F
  let entry : Fin q → Fin n → Fin m → F := fun j a b => if G j a b then 1 else 0
  let anchored : Fin q → Matrix (Fin n) (Fin m) F := fun j a b =>
    entry j a b + entry j a v + entry j u b + entry j u v
  have hdec : ∀ h : Mask, ∃ (a : Fin (blocks h).rank → Fin n → F)
      (b : Fin (blocks h).rank → Fin m → F),
      blocks h = ∑ k : Fin (blocks h).rank, Matrix.vecMulVec (a k) (b k) :=
    fun h => matrix_rank_decomp (blocks h)
  choose ra rb hrab using hdec
  let mkPairs : Mask → List (PairItem n m q) := fun h =>
    let r := (blocks h).rank
    let p := (r + 1) / 2
    let getA : ℕ → Fin n → F := fun k => if hk : k < r then ra h ⟨k, hk⟩ else 0
    let getB : ℕ → Fin m → F := fun k => if hk : k < r then rb h ⟨k, hk⟩ else 0
    (List.finRange p).map fun k =>
      ⟨h, getA (2 * k.val), getB (2 * k.val), getA (2 * k.val + 1), getB (2 * k.val + 1)⟩
  have hmkPairs_len : ∀ h : Mask, (mkPairs h).length = ((blocks h).rank + 1) / 2 := by
    intro h; simp [mkPairs]
  have hmkPairs_mask : ∀ h : Mask, ∀ item ∈ mkPairs h, item.mask = h := by
    intro h item hmem
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hmem
    rfl
  have hmkPairs_sum : ∀ (h : Mask) (a : Fin n) (b : Fin m),
      ((mkPairs h).map fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b).sum = blocks h a b := by
    intro h a b
    let r := (blocks h).rank
    let p := (r + 1) / 2
    let getA : ℕ → Fin n → F := fun k => if hk : k < r then ra h ⟨k, hk⟩ else 0
    let getB : ℕ → Fin m → F := fun k => if hk : k < r then rb h ⟨k, hk⟩ else 0
    have h1 : ((mkPairs h).map fun it => it.a1 a * it.b1 b + it.a2 a * it.b2 b).sum =
        ∑ k ∈ Finset.range p, (getA (2 * k) a * getB (2 * k) b +
          getA (2 * k + 1) a * getB (2 * k + 1) b) := by
      simp only [mkPairs, List.map_map]
      have hfin : ((List.finRange p).map ((fun it : PairItem n m q => it.a1 a * it.b1 b + it.a2 a * it.b2 b) ∘
          fun k => ⟨h, getA (2 * k.val), getB (2 * k.val), getA (2 * k.val + 1), getB (2 * k.val + 1)⟩)).sum =
          ∑ k : Fin p, (getA (2 * k.val) a * getB (2 * k.val) b +
            getA (2 * k.val + 1) a * getB (2 * k.val + 1) b) := by
        rw [← List.sum_toFinset _ (List.nodup_finRange p)]
        have hto : (List.finRange p).toFinset = Finset.univ := by ext x; simp
        rw [hto]
        rfl
      rw [hfin]
      exact Fin.sum_univ_eq_sum_range (fun k => getA (2 * k) a * getB (2 * k) b +
        getA (2 * k + 1) a * getB (2 * k + 1) b) p
    have h2 : ∑ k ∈ Finset.range p, (getA (2 * k) a * getB (2 * k) b +
          getA (2 * k + 1) a * getB (2 * k + 1) b) =
        ∑ k ∈ Finset.range (2 * p), getA k a * getB k b := by
      clear h1
      induction p with
      | zero => simp
      | succ p0 ihp =>
        rw [Finset.sum_range_succ, ihp, show 2 * (p0 + 1) = 2 * p0 + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have h3 : ∑ k ∈ Finset.range (2 * p), getA k a * getB k b =
        ∑ k ∈ Finset.range r, getA k a * getB k b := by
      have hle : r ≤ 2 * p := by omega
      symm
      refine Finset.sum_subset (Finset.range_mono hle) fun k hk hnot => ?_
      have hge : ¬ k < r := by simp only [Finset.mem_range] at hnot; exact hnot
      simp [getA, hge]
    have h4 : ∑ k ∈ Finset.range r, getA k a * getB k b = blocks h a b := by
      rw [← Fin.sum_univ_eq_sum_range]
      rw [hrab h, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [getA, getB, k.isLt, Matrix.vecMulVec_apply]
    rw [h1, h2, h3, h4]
  let masksList : List Mask := (Finset.univ : Finset Mask).toList
  let ps : List (PairItem n m q) := masksList.flatMap mkPairs
  have hps_len : ps.length ≤ t := by
    have hlen : ps.length = ∑ h : Mask, ((blocks h).rank + 1) / 2 := by
      simp only [ps, List.length_flatMap, masksList]
      have hmap : (Finset.univ : Finset Mask).toList.map (fun h => (mkPairs h).length) =
          (Finset.univ : Finset Mask).toList.map (fun h => ((blocks h).rank + 1) / 2) :=
        List.map_congr_left fun h _ => hmkPairs_len h
      rw [hmap, ← List.sum_toFinset _ (Finset.nodup_toList (Finset.univ : Finset Mask))]
      have hto : (Finset.univ : Finset Mask).toList.toFinset = Finset.univ := by ext h; simp
      rw [hto]
    rw [hlen]; exact hrank
  have hps_sum : ∀ (j : Fin q) (a : Fin n) (b : Fin m),
      ((ps.filter (fun p => decide (p.mask j = 1))).map
        (fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b)).sum = anchored j a b := by
    intro j a b
    have hfilt : ps.filter (fun p => decide (p.mask j = 1)) =
        (masksList.filter (fun h => decide (h j = 1))).flatMap mkPairs := by
      simp only [ps, List.filter_flatMap]
      have h1 : ∀ (L : List Mask),
          (L.flatMap (fun h => (mkPairs h).filter (fun p => decide (p.mask j = 1)))) =
          (L.filter (fun h => decide (h j = 1))).flatMap mkPairs := by
        intro L
        induction L with
        | nil => simp
        | cons h rest ihL =>
          simp only [List.flatMap_cons, List.filter_cons]
          by_cases hhj : h j = 1
          · have hfilt_all : (mkPairs h).filter (fun p => decide (p.mask j = 1)) = mkPairs h :=
              List.filter_eq_self.2 fun item hitem => by simp [hmkPairs_mask h item hitem, hhj]
            simp [hhj, hfilt_all, ihL]
          · have hfilt_nil : (mkPairs h).filter (fun p => decide (p.mask j = 1)) = [] :=
              List.filter_eq_nil_iff.2 fun item hitem => by simp [hmkPairs_mask h item hitem, hhj]
            simp [hhj, hfilt_nil, ihL]
      exact h1 masksList
    rw [hfilt, List.map_flatMap, list_sum_flatMap]
    have hmap2 : ((masksList.filter (fun h => decide (h j = 1))).map
        (fun h => ((mkPairs h).map fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b).sum)) =
        (masksList.filter (fun h => decide (h j = 1))).map (fun h => blocks h a b) :=
      List.map_congr_left fun h _ => hmkPairs_sum h a b
    rw [hmap2]
    have hnd : (masksList.filter (fun h => decide (h j = 1))).Nodup :=
      (Finset.nodup_toList _).filter _
    rw [← List.sum_toFinset _ hnd]
    have hto : (masksList.filter (fun h => decide (h j = 1))).toFinset =
        (Finset.univ : Finset Mask).filter (fun h => h j = 1) := by
      ext h; simp [masksList]
    rw [hto]
    have hs := congrFun (congrFun (hsum j) a) b
    change anchored j a b = (∑ h : Mask, (h j) • blocks h) a b at hs
    rw [hs, Matrix.sum_apply]
    symm
    calc ∑ h : Mask, ((h j) • blocks h) a b
        = ∑ h ∈ (Finset.univ : Finset Mask).filter (fun h => h j = 1), ((h j) • blocks h) a b := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot => ?_
          have hne : h j ≠ 1 := by simpa using hnot
          have h0 : h j = 0 := by rcases zmod2_cases (h j) with h0 | h1; exact h0; exact False.elim (hne h1)
          simp [h0]
      _ = ∑ h ∈ (Finset.univ : Finset Mask).filter (fun h => h j = 1), blocks h a b := by
          refine Finset.sum_congr rfl fun h hh => ?_
          have h1 : h j = 1 := (Finset.mem_filter.1 hh).2
          simp [h1]
  have hgood0 : GoodCirc n m [] := ⟨fun j hj => by simp at hj, fun _ h => by simp at h⟩
  obtain ⟨ex1, ws, hgood1, hcnt1, hmap1, hprop1⟩ := buildPairs ps [] hgood0
  set gs1 := [] ++ ex1
  let α : Fin q → Fin n → F := fun j a =>
    entry j a v + ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.a1 a * p.a2 a)).sum
  let β : Fin q → Fin m → F := fun j b =>
    entry j u b + entry j u v +
      ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.b1 b * p.b2 b)).sum
  have hws1 : ∀ pw ∈ ws, pw.2 < n + m + gs1.length ∧ depOf n m gs1 pw.2 ≤ 1 := by
    intro pw hpw
    obtain ⟨hlt, hdep, _⟩ := hprop1 pw hpw
    exact ⟨hlt, by omega⟩
  obtain ⟨ex2, taps, hgood2, hcnt2, htaps2⟩ := buildOutputs ws α β (List.finRange q) gs1 hgood1 hws1
  set gs2 := gs1 ++ ex2
  refine ⟨⟨gs2, 0⟩, taps, hgood2.1, hgood2.2, ?_, ?_⟩
  · rw [hcnt2, hcnt1]; simp; exact hps_len
  · intro j
    obtain ⟨_, hdepj, hvalj⟩ := htaps2 j (List.mem_finRange j)
    refine ⟨hdepj, fun a b => ?_⟩
    apply b2z_inj
    change valOf gs2 (taps j) a b = entry j a b
    rw [hvalj a b]
    have hws_sum : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
        (fun pw => valOf gs1 pw.2 a b)).sum =
        ((ps.filter (fun p => decide (p.mask j = 1))).map
          (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b))).sum := by
      have h1 : ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
          (fun pw => valOf gs1 pw.2 a b)) =
          ((ws.filter (fun pw => decide (pw.1.mask j = 1))).map
            (fun pw => (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b))) := by
        refine List.map_congr_left fun pw hpw => ?_
        exact (hprop1 pw (List.mem_filter.1 hpw).1).2.2 a b
      rw [h1]
      have h2 : (ws.filter (fun pw => decide (pw.1.mask j = 1))).map
          (fun pw => (pw.1.a1 a + pw.1.b2 b) * (pw.1.a2 a + pw.1.b1 b)) =
          ((ws.map Prod.fst).filter (fun p => decide (p.mask j = 1))).map
            (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b)) := by
        rw [List.filter_map, List.map_map]
        rfl
      rw [h2, hmap1]
    rw [hws_sum]
    have hsplit_sum : ∀ (L : List (PairItem n m q)),
        (L.map (fun p => (p.a1 a + p.b2 b) * (p.a2 a + p.b1 b))).sum =
        (L.map (fun p => p.a1 a * p.b1 b + p.a2 a * p.b2 b)).sum +
        (L.map (fun p => p.a1 a * p.a2 a)).sum +
        (L.map (fun p => p.b1 b * p.b2 b)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons p rest ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        ring
    rw [hsplit_sum, hps_sum j a b]
    dsimp only [α, β, anchored]
    set sA := ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.a1 a * p.a2 a)).sum
    set sB := ((ps.filter (fun p => decide (p.mask j = 1))).map (fun p => p.b1 b * p.b2 b)).sum
    have hz : ∀ t : F, t + t = 0 := zmod2_add_self
    calc entry j a v + sA + (entry j u b + entry j u v + sB) +
          (entry j a b + entry j a v + entry j u b + entry j u v + sA + sB)
        = entry j a b + (entry j a v + entry j a v) + (entry j u b + entry j u b) +
          (entry j u v + entry j u v) + (sA + sA) + (sB + sB) := by ring
      _ = entry j a b := by simp only [hz, add_zero]

private theorem main_aux :
    let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
      (g.inputs.length == 2) &&
      xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
          (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
    let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      C.gates.foldl (fun (ds : List ℕ) g =>
        ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
        (List.replicate width 0)
    let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
      ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
        PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
        (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
        ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
          PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩
    ∀ (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (u : Fin n) (v : Fin m) (t : ℕ),
      let F := ZMod 2
      let Mask := Fin q → F
      let Mat := Matrix (Fin n) (Fin m) F
      let entry := fun j a b => if G j a b then (1 : F) else 0
      let anchored : Fin q → Mat := fun j a b =>
        entry j a b + entry j a v + entry j u b + entry j u v
      fits n m q G t ↔
        ∃ blocks : Mask → Mat,
          (∀ j : Fin q, anchored j = ∑ h : Mask, (h j) • blocks h) ∧
          (∑ h : Mask, ((blocks h).rank + 1) / 2) ≤ t := by
  intro nl dp ft n m q G u v t F Mask Mat entry anchored
  constructor
  · rintro ⟨C, tap, hRB, hfan, hcnt, htap⟩
    exact forward_aux G u v t C tap hRB hfan hcnt htap
  · rintro ⟨blocks, hsum, hrank⟩
    exact backward_aux G u v t blocks hsum hrank

section Pairing

open Module

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {k : ℕ}

private noncomputable def pairCoordinates (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) :
    K →ₗ[F] (Fin k → F) :=
  LinearMap.pi fun i => bit.comp (LinearMap.mulLeft F (b i))

private theorem pairCoordinates_apply (b : Basis (Fin k) F K)
    (bit : K →ₗ[F] F) (x : K) (i : Fin k) :
    pairCoordinates b bit x i = bit (b i * x) := rfl

private noncomputable def pairEquiv (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0) :
    K ≃ₗ[F] (Fin k → F) := by
  letI : FiniteDimensional F K := b.finiteDimensional_of_finite
  have dim : finrank F K = finrank F (Fin k → F) := by
    simp [Module.finrank_eq_card_basis b]
  have hinj : Function.Injective (pairCoordinates b bit) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have hz : bit.comp (LinearMap.mulLeft F x) = 0 := by
      apply b.ext
      intro i
      have hi := congrFun (LinearMap.mem_ker.mp hx) i
      simpa [pairCoordinates_apply, mul_comm x (b i)] using hi
    apply hbit
    ext y
    have hy := DFunLike.congr_fun hz (x⁻¹ * y)
    simpa [← mul_assoc, mul_inv_cancel₀ hn] using hy
  exact LinearEquiv.ofBijective (pairCoordinates b bit)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hinj⟩

private noncomputable def pairMatrix (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (C : K →ₗ[F] K) : Matrix (Fin k) (Fin k) F :=
  fun i j => bit (b i * C (b j))

private noncomputable def pairMap (b : Basis (Fin k) F K) (bit : K →ₗ[F] F) (hbit : bit ≠ 0)
    (A : Matrix (Fin k) (Fin k) F) : K →ₗ[F] K :=
  (pairEquiv b bit hbit).symm.toLinearMap.comp (Matrix.toLin b (Pi.basisFun F _) A)

private theorem pair_toLin_entry (b : Basis (Fin k) F K) (A : Matrix (Fin k) (Fin k) F)
    (i j : Fin k) : Matrix.toLin b (Pi.basisFun F _) A (b j) i = A i j := by
  rw [Matrix.toLin_self]
  simp [Pi.single_apply, mul_ite]

private theorem pairMatrix_pairMap (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (A : Matrix (Fin k) (Fin k) F) :
    pairMatrix b bit (pairMap b bit hbit A) = A := by
  ext i j
  change pairEquiv b bit hbit ((pairEquiv b bit hbit).symm
    (Matrix.toLin b (Pi.basisFun F _) A (b j))) i = A i j
  rw [LinearEquiv.apply_symm_apply, pair_toLin_entry]

private theorem pairMatrix_injective (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) : Function.Injective (pairMatrix b bit) := by
  intro C D h
  apply b.ext
  intro j
  apply (pairEquiv b bit hbit).injective
  funext i
  exact congrFun (congrFun h i) j

private theorem rank_pairMatrix (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (C : K →ₗ[F] K) :
    (pairMatrix b bit C).rank = finrank F (LinearMap.range C) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ (Pi.basisFun F _) b]
  have h : Matrix.toLin b (Pi.basisFun F _) (pairMatrix b bit C) =
      (pairEquiv b bit hbit).toLinearMap.comp C := by
    apply b.ext
    intro j
    funext i
    rw [pair_toLin_entry]
    rfl
  rw [h, LinearMap.range_comp, LinearEquiv.finrank_map_eq]

private noncomputable def pairAnchor (A : Matrix (Fin k) (Fin k) F) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  fun i j => Fin.cases 0 (fun i => Fin.cases 0 (A i) j) i

@[local simp] private theorem pairAnchor_zero_left (A : Matrix (Fin k) (Fin k) F) (j : Fin (k + 1)) :
    pairAnchor A 0 j = 0 := rfl

@[local simp] private theorem pairAnchor_zero_right (A : Matrix (Fin k) (Fin k) F) (i : Fin (k + 1)) :
    pairAnchor A i 0 = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

@[local simp] private theorem pairAnchor_succ_succ (A : Matrix (Fin k) (Fin k) F) (i j : Fin k) :
    pairAnchor A i.succ j.succ = A i j := rfl

private theorem pairAnchor_submatrix (A : Matrix (Fin (k + 1)) (Fin (k + 1)) F)
    (hrow : ∀ j, A 0 j = 0) (hcol : ∀ i, A i 0 = 0) :
    pairAnchor (A.submatrix Fin.succ Fin.succ) = A := by
  ext i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · exact (hrow j).symm
  · exact (hcol i.succ).symm
  · rfl

private theorem rank_pairAnchor (A : Matrix (Fin k) (Fin k) F) : (pairAnchor A).rank = A.rank := by
  classical
  let e : (Fin k → F) →ₗ[F] (Fin (k + 1) → F) :=
    { toFun := Fin.cases 0
      map_add' := by
        intro x y
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simp
      map_smul' := by
        intro a x
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simp }
  let p : (Fin (k + 1) → F) →ₗ[F] (Fin k → F) :=
    { toFun := fun x i => x i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := fun _ _ h => funext fun i => congrFun h i.succ
  have hp : LinearMap.range p = ⊤ :=
    LinearMap.range_eq_top.mpr (fun x => ⟨e x, rfl⟩)
  have heq : (pairAnchor A).mulVecLin = e.comp (A.mulVecLin.comp p) := by
    ext x i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [e, Matrix.mulVec, dotProduct]
    · simp [e, p, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [Matrix.rank, Matrix.rank, heq, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ hp]
  exact (Submodule.equivMapOfInjective e he _).finrank_eq.symm

private theorem rank_pairAnchor_pairMatrix (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (hbit : bit ≠ 0) (C : K →ₗ[F] K) :
    (pairAnchor (pairMatrix b bit C)).rank = finrank F (LinearMap.range C) :=
  (rank_pairAnchor _).trans (rank_pairMatrix b bit hbit C)

private theorem pair_add_lmul (bit : K →ₗ[F] F) (C : K →ₗ[F] K) (t x y : K) :
    bit (x * (C + LinearMap.mulLeft F t) y) = bit (x * C y) + bit (t * x * y) := by
  change bit (x * (C y + t * y)) = _
  rw [mul_add, map_add, ← mul_assoc, mul_comm x t]

private theorem pairAnchor_pairMatrix_apply (b : Basis (Fin k) F K) (bit : K →ₗ[F] F)
    (C : K →ₗ[F] K) (i j : Fin (k + 1)) :
    pairAnchor (pairMatrix b bit C) i j =
      bit (Fin.cases 0 b i * C (Fin.cases 0 b j)) := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · simp
  · simp
  · rfl

end Pairing

section Core

open Module

private theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by
  cases a <;> cases b <;> decide

private theorem b2z_ne (a : ZMod 2) : b2z (decide (a ≠ 0)) = a := by
  revert a
  decide

private theorem parity_sum {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → Bool) :
    b2z (((S.filter (fun i => f i)).card % 2) == 1) = ∑ i ∈ S, b2z (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [b2z]
  | @insert i S hi ih =>
    by_cases h : f i = true
    · have h' : i ∉ S.filter (fun i => f i = true) := fun hh => hi (Finset.mem_filter.mp hh).1
      simp only [Finset.filter_insert, h, ite_true,Finset.card_insert_of_notMem h', Finset.sum_insert hi]
      rw [←ih]
      let k := (S.filter (fun i => f i = true)).card
      change b2z (((k+1)%2)==1) = 1+b2z ((k%2)==1)
      by_cases e : k%2=0
      · have e' : (k+1)%2=1 := by omega
        rw [e,e']; decide
      · have e' : (k+1)%2=0 := by omega
        have e1 : k%2=1 := by omega
        rw [e1,e']; decide
    · have h' : f i = false := Bool.eq_false_iff.mpr h
      simpa [Finset.filter_insert,h',hi,b2z] using ih

private def Fits (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) : Prop :=
  let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
    (g.inputs.length == 2) &&
    xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
        (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
  let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    C.gates.foldl (fun (ds : List ℕ) g =>
      ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
      (List.replicate width 0)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

private theorem fits_iff (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (u : Fin n) (v : Fin m)
    (t : ℕ) :
    Fits n m q G t ↔
      ∃ blocks : (Fin q → ZMod 2) → Matrix (Fin n) (Fin m) (ZMod 2),
        (∀ j : Fin q, anchor u v (Matrix.of fun a b => b2z (G j a b)) = ∑ h, (h j) • blocks h) ∧
        (∑ h, ((blocks h).rank + 1) / 2) ≤ t :=
  main_aux n m q G u v t

private theorem mask1_sum {β : Type} [AddCommMonoid β] (g : (Fin 1 → ZMod 2) → β)
    (h0 : ∀ h, h 0 = 0 → g h = 0) : ∑ h, g h = g (fun _ => 1) := by
  apply Finset.sum_eq_single
  · intro h _ hne
    apply h0
    rcases zmod2_cases (h 0) with e | e
    · exact e
    · exfalso
      apply hne
      funext i
      rw [Fin.fin_one_eq_zero i]
      exact e
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem fits_one {n m : ℕ} (Q : Fin n → Fin m → Bool) (u : Fin n) (v : Fin m) (t : ℕ) :
    Fits n m 1 (fun _ => Q) t ↔ (anchor u v (Matrix.of fun a b => b2z (Q a b))).rank ≤ 2 * t := by
  rw [fits_iff n m 1 _ u v t]
  constructor
  · rintro ⟨blocks, hsum, hcost⟩
    have h1 := hsum 0
    rw [mask1_sum _ (fun h e => by rw [e, zero_smul])] at h1
    have h2 := Finset.single_le_sum (f := fun h : Fin 1 → ZMod 2 => ((blocks h).rank + 1) / 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (fun _ => (1 : ZMod 2)))
    rw [h1, one_smul]
    omega
  · intro hr
    refine ⟨fun h => h 0 • anchor u v (Matrix.of fun a b => b2z (Q a b)), ?_, ?_⟩
    · intro j
      rw [Fin.fin_one_eq_zero j, mask1_sum _ (fun h e => by rw [e, zero_smul])]
      simp
    · rw [mask1_sum _ (fun h e => by
        beta_reduce
        rw [e, zero_smul, matrix_rank_zero]
        rfl)]
      beta_reduce
      rw [one_smul]
      omega

end Core

section Minors

private theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (1 + M).det = ∑ J : Finset ι,
      (M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det := by
  have h := (Matrix.detRowAlternating (R := ZMod 2) (n := ι)).toMultilinearMap.map_add_univ M (1 : Matrix ι ι (ZMod 2))
  rw [add_comm]
  have h' : (M + 1).det = ∑ J : Finset ι, (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))).det := h
  refine h'.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ J)]
  · have h1 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => i ∈ J) =
        M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val) := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2]
    have h2 : Matrix.toSquareBlockProp (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => ¬ i ∈ J) = 1 := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2, Matrix.one_apply,
        Subtype.ext_iff]
    rw [h1, h2, Matrix.det_one, mul_one]
    convert rfl
  · intro i hi j hj
    have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [Finset.piecewise, hi, hne]

private def restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2)) (R : Finset ι) :
    Matrix ι ι (ZMod 2) :=
  fun i j => if j ∈ R then H i j else 0

private theorem det_sub_restr {ι : Type} [DecidableEq ι] (H : Matrix ι ι (ZMod 2))
    (R J : Finset ι) :
    ((restr H R).submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det =
      if J ⊆ R then (H.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det else 0 := by
  split_ifs with h
  · congr 1
    ext i j
    simp [restr, h j.2]
  · obtain ⟨j, hjJ, hjR⟩ := Finset.not_subset.mp h
    exact Matrix.det_eq_zero_of_column_eq_zero ⟨j, hjJ⟩ (fun i => by simp [restr, hjR])

private def minorSum {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) : ZMod 2 :=
  ∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
    (fun J => J.image Prod.fst = U)),
    Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))

private theorem minorSum_empty {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2)) :
    minorSum H ∅ = 1 := by
  have hf : ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ∅)) = {∅} := by
    ext J
    simp [Finset.image_eq_empty]
  rw [minorSum, hf, Finset.sum_singleton]
  exact Matrix.det_isEmpty

private theorem compress {s : ℕ} (H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) (ZMod 2))
    (U : Finset (Fin s)) :
    (1 + restr H (U ×ˢ (Finset.univ : Finset (Fin 2)))).det =
      ∑ U' ∈ U.powerset, minorSum H U' := by
  rw [det_one_add]
  simp only [det_sub_restr]
  rw [← Finset.sum_filter]
  have hmaps : ∀ J ∈ (Finset.univ : Finset (Finset (Fin s × Fin 2))).filter
      (fun J => J ⊆ U ×ˢ (Finset.univ : Finset (Fin 2))),
      J.image Prod.fst ∈ U.powerset := by
    intro J hJ
    rw [Finset.mem_powerset]
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp ((Finset.mem_filter.mp hJ).2 hx)).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun U' hU' => ?_
  rw [minorSum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
    Finset.subset_univ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro x hx
    rw [Finset.mem_product]
    refine ⟨Finset.mem_powerset.mp hU' ?_, Finset.mem_univ _⟩
    rw [← h]
    exact Finset.mem_image_of_mem _ hx

private theorem comb {s : ℕ} (mf : Finset (Fin s) → ZMod 2) (h0 : mf ∅ = 1) :
    (∃ U : Finset (Fin s), ∑ U' ∈ U.powerset, mf U' = 0) ↔
      ∃ U : Finset (Fin s), U.Nonempty ∧ mf U ≠ 0 := by
  constructor
  · rintro ⟨U, hU⟩
    by_contra hne
    push Not at hne
    have hs : ∑ U' ∈ U.powerset, mf U' = mf ∅ :=
      Finset.sum_eq_single ∅
        (fun U' _ hU' => hne U' (Finset.nonempty_iff_ne_empty.mpr hU'))
        (fun h => absurd (Finset.empty_mem_powerset U) h)
    rw [hs, h0] at hU
    exact one_ne_zero hU
  · intro hex
    have hex' : ∃ c : ℕ, ∃ U : Finset (Fin s), U.Nonempty ∧ mf U ≠ 0 ∧ U.card = c := by
      obtain ⟨U, h1, h2⟩ := hex
      exact ⟨U.card, U, h1, h2, rfl⟩
    classical
    obtain ⟨U, hne, hU, hc⟩ := Nat.find_spec hex'
    have hmin := fun c (hlt : c < Nat.find hex') => Nat.find_min hex' hlt
    refine ⟨U, ?_⟩
    have hUe : (∅ : Finset (Fin s)) ≠ U := fun e => Finset.not_nonempty_empty (e ▸ hne)
    rw [Finset.sum_eq_add_of_mem ∅ U (Finset.empty_mem_powerset U)
      (Finset.mem_powerset.mpr (Finset.Subset.refl U)) hUe]
    · rw [h0]
      rcases zmod2_cases (mf U) with e | e
      · exact absurd e hU
      · rw [e]
        decide
    · intro c hcU hcne
      by_contra hmc
      have hsub : c ⊆ U := Finset.mem_powerset.mp hcU
      have hlt : c.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hcne.2⟩)
      exact hmin c.card (hc ▸ hlt)
        ⟨c, Finset.nonempty_iff_ne_empty.mpr hcne.1, hmc, rfl⟩

end Minors

section Singular

open Module

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}

private noncomputable def Lmap {ι : Type} (z : K) (u : ι → K) (f : ι → (K →ₗ[ZMod 2] ZMod 2))
    (R : Finset ι) : K →ₗ[ZMod 2] K :=
  LinearMap.mulLeft (ZMod 2) z + ∑ j ∈ R, (f j).smulRight (u j)

private theorem Lmap_apply {ι : Type} (z : K) (u : ι → K) (f : ι → (K →ₗ[ZMod 2] ZMod 2))
    (R : Finset ι) (b : K) : Lmap z u f R b = z * b + ∑ j ∈ R, f j b • u j := by
  simp [Lmap, LinearMap.sum_apply]

private theorem Lmap_entry {ι : Type} (bit : K →ₗ[ZMod 2] ZMod 2) (z : K) (u : ι → K)
    (f : ι → (K →ₗ[ZMod 2] ZMod 2)) (R : Finset ι) (x y : K) :
    bit (x * Lmap z u f R y) = bit (z * x * y) + ∑ j ∈ R, bit (u j * x) * f j y := by
  rw [Lmap_apply, mul_add, map_add, Finset.mul_sum, map_sum]
  congr 1
  · congr 1
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm x, mul_comm]

private theorem char_two (x : K) : x + x = 0 := by
  have h : (1 + 1 : ZMod 2) • x = 0 := by
    rw [show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]
  simpa [add_smul] using h

private theorem sing_iff {ι : Type} [Fintype ι] [DecidableEq ι] (z : K) (hz : z ≠ 0)
    (u : ι → K) (f : ι → (K →ₗ[ZMod 2] ZMod 2)) (R : Finset ι) :
    (∃ b : K, b ≠ 0 ∧ Lmap z u f R b = 0) ↔
      (1 + restr (Matrix.of fun i j => f i (z⁻¹ * u j)) R).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hmv : ∀ (v : ι → ZMod 2) (i : ι),
      ((1 + restr (Matrix.of fun i j => f i (z⁻¹ * u j)) R).mulVec v) i =
        v i + ∑ j ∈ R, f i (z⁻¹ * u j) * v j := by
    intro v i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, restr, Matrix.of_apply, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  constructor
  · rintro ⟨b, hb, hL⟩
    refine ⟨fun j => f j b, ?_, ?_⟩
    · intro hv
      apply hb
      have hv' : ∀ j, f j b = 0 := congrFun hv
      rw [Lmap_apply] at hL
      simp only [hv', zero_smul, Finset.sum_const_zero, add_zero] at hL
      exact (mul_eq_zero.mp hL).resolve_left hz
    · funext i
      rw [hmv]
      have hh : f i (z⁻¹ * Lmap z u f R b) = f i b + ∑ j ∈ R, f i (z⁻¹ * u j) * f j b := by
        rw [Lmap_apply, mul_add, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, map_add,
          Finset.mul_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
      rw [← hh, hL, mul_zero, map_zero]
      rfl
  · rintro ⟨v, hv, hmul⟩
    have hfix : ∀ i, ∑ j ∈ R, f i (z⁻¹ * u j) * v j = v i := by
      intro i
      have h1 := congrFun hmul i
      rw [hmv] at h1
      have h2 := zmod2_add_self (v i)
      have h3 : (0 : ι → ZMod 2) i = 0 := rfl
      rw [h3] at h1
      linear_combination h1 - h2
    have hfb : ∀ i, f i (∑ j ∈ R, v j • (z⁻¹ * u j)) = v i := by
      intro i
      simp only [map_sum, map_smul, smul_eq_mul]
      rw [← hfix i]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    refine ⟨∑ j ∈ R, v j • (z⁻¹ * u j), ?_, ?_⟩
    · intro hb0
      apply hv
      funext i
      rw [← hfb i, hb0, map_zero]
      rfl
    · rw [Lmap_apply]
      simp only [hfb]
      have hzb : z * ∑ j ∈ R, v j • (z⁻¹ * u j) = ∑ j ∈ R, v j • u j := by
        simp only [Finset.mul_sum, mul_smul_comm, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [hzb]
      exact char_two _

private theorem rank_iff (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (L : K →ₗ[ZMod 2] K) :
    (pairAnchor (pairMatrix basis bit L)).rank ≤ 2 * (k / 2) ↔ ∃ b : K, b ≠ 0 ∧ L b = 0 := by
  rw [rank_pairAnchor_pairMatrix basis bit hbit L]
  have : FiniteDimensional (ZMod 2) K := basis.finiteDimensional_of_finite
  have dims := L.finrank_range_add_finrank_ker
  rw [Module.finrank_eq_card_basis basis, Fintype.card_fin] at dims
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hker : LinearMap.ker L = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      by_contra hx0
      exact hne x hx0 (LinearMap.mem_ker.mp hx)
    rw [hker, finrank_bot] at dims
    omega
  · rintro ⟨x, hx, h0⟩
    have : Nontrivial (LinearMap.ker L) :=
      ⟨⟨⟨x, LinearMap.mem_ker.mpr h0⟩, 0, fun e => hx (congrArg Subtype.val e)⟩⟩
    have kerpos : 0 < finrank (ZMod 2) (LinearMap.ker L) := Module.finrank_pos
    omega

end Singular

section Pieces

private theorem pair_sum {β : Type} [AddCommMonoid β] (D : ℕ → β) (N : ℕ) :
    ∑ x : Fin N, (D (2 * x.val) + D (2 * x.val + 1)) = ∑ j ∈ Finset.range (2 * N), D j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc, show 2 * (N + 1) = 2 * N + 1 + 1 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih, add_assoc]
    rfl

private theorem split {M : Type} [Fintype M] [DecidableEq M] {n m s : ℕ}
    (blocks : M → Matrix (Fin n) (Fin m) (ZMod 2))
    (hcost : ∑ h, ((blocks h).rank + 1) / 2 ≤ s) :
    ∃ (α : Fin s × Fin 2 → Fin n → ZMod 2) (β : Fin s × Fin 2 → Fin m → ZMod 2),
      ∀ Hs : Finset M, ∃ U : Finset (Fin s),
        ∑ h ∈ Hs, blocks h =
          ∑ j ∈ U ×ˢ (Finset.univ : Finset (Fin 2)), Matrix.vecMulVec (α j) (β j) := by
  classical
  choose ra rb hrab using fun h => matrix_rank_decomp (blocks h)
  have hcard : Fintype.card (Σ h : M, Fin (((blocks h).rank + 1) / 2)) ≤ Fintype.card (Fin s) := by
    simpa using hcost
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let getA : M → ℕ → Fin n → ZMod 2 := fun h j =>
    if hj : j < (blocks h).rank then ra h ⟨j, hj⟩ else 0
  let getB : M → ℕ → Fin m → ZMod 2 := fun h j =>
    if hj : j < (blocks h).rank then rb h ⟨j, hj⟩ else 0
  let g : Fin s → Option (Σ h : M, Fin (((blocks h).rank + 1) / 2)) := fun i =>
    if hx : ∃ x, e x = i then some (Classical.choose hx) else none
  have hg : ∀ x, g (e x) = some x := by
    intro x
    have hx : ∃ y, e y = e x := ⟨x, rfl⟩
    simp only [g, dite_eq_left hx]
    exact congrArg some (e.injective (Classical.choose_spec hx))
  let α : Fin s × Fin 2 → Fin n → ZMod 2 := fun j =>
    (g j.1).elim 0 (fun x => getA x.1 (2 * x.2.val + j.2.val))
  let β : Fin s × Fin 2 → Fin m → ZMod 2 := fun j =>
    (g j.1).elim 0 (fun x => getB x.1 (2 * x.2.val + j.2.val))
  have hα : ∀ x c, α (e x, c) = getA x.1 (2 * x.2.val + c.val) := by
    intro x c
    simp only [α, hg]
    rfl
  have hβ : ∀ x c, β (e x, c) = getB x.1 (2 * x.2.val + c.val) := by
    intro x c
    simp only [β, hg]
    rfl
  refine ⟨α, β, fun Hs => ⟨(Hs.sigma (fun _ => Finset.univ)).map e, ?_⟩⟩
  rw [Finset.sum_product, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [hα, hβ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero]
  rw [pair_sum (fun j => Matrix.vecMulVec (getA h j) (getB h j))]
  have hsub : Finset.range (blocks h).rank ⊆ Finset.range (2 * (((blocks h).rank + 1) / 2)) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_range]
    conv_lhs => rw [hrab h]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [getA, getB, dite_eq_left j.2]
  · intro j _ hj
    have hj' : ¬ j < (blocks h).rank := fun h' => hj (Finset.mem_range.mpr h')
    simp only [getA, dite_eq_right hj']
    ext a b
    simp [Matrix.vecMulVec_apply]

private theorem single_eq {s : ℕ} (i i0 : Fin s) :
    (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 ↔ i = i0 := by
  constructor
  · intro h
    by_contra hne
    have h1 := congrFun h i0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (fun e => hne e.symm)] at h1
    exact one_ne_zero h1
  · intro h
    rw [h]

private theorem pieces_fit {n m s : ℕ} (u : Fin n) (v : Fin m)
    (P : Fin s → Matrix (Fin n) (Fin m) (ZMod 2)) (hr : ∀ i, (P i).rank ≤ 2)
    (hu : ∀ i y, P i u y = 0) (hv : ∀ i x, P i x v = 0) :
    Fits n m s (fun i x y => decide (P i x y ≠ 0)) s := by
  classical
  rw [fits_iff n m s _ u v s]
  refine ⟨fun h => ∑ i, if h = Pi.single i 1 then P i else 0, ?_, ?_⟩
  · intro j
    have hanch : anchor u v (Matrix.of fun a b => b2z (decide (P j a b ≠ 0))) = P j := by
      ext a b
      simp only [anchor, Matrix.of_apply, b2z_ne, hu, hv, add_zero]
    rw [hanch]
    simp only [Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [Pi.single_apply, ite_smul]
  · have hper : ∀ h : Fin s → ZMod 2,
        ((∑ i, if h = Pi.single i 1 then P i else 0).rank + 1) / 2 ≤
          ∑ i : Fin s, if h = Pi.single i 1 then 1 else 0 := by
      intro h
      by_cases hh : ∃ i0, h = Pi.single i0 1
      · obtain ⟨i0, rfl⟩ := hh
        have hb : (∑ i, if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 then P i else 0)
            = P i0 := by
          simp only [single_eq]
          simp
        rw [hb]
        have h1 : (if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i0 1 then 1 else 0) ≤
            ∑ i : Fin s, if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 then 1 else 0 :=
          Finset.single_le_sum (f := fun i : Fin s =>
            if (Pi.single i0 1 : Fin s → ZMod 2) = Pi.single i 1 then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        rw [ite_eq_left rfl] at h1
        have h2 := hr i0
        omega
      · push Not at hh
        have hb : (∑ i, if h = Pi.single i 1 then P i else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => ite_eq_right (hh i)
        rw [hb, matrix_rank_zero]
        exact Nat.zero_le _
    refine (Finset.sum_le_sum fun h _ => hper h).trans ?_
    rw [Finset.sum_comm]
    simp

end Pieces

section Assembly

open Module

variable {K : Type} [Field K] [Algebra (ZMod 2) K] {k : ℕ}

private noncomputable def pt (basis : Basis (Fin k) (ZMod 2) K) : Fin (k + 1) → K := Fin.cases 0 basis

private noncomputable def resid {g : ℕ} (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (T : Fin g → Fin (k + 1) → Fin (k + 1) → Bool) (S : Finset (Fin g)) (z : K)
    (x y : Fin (k + 1)) : Bool :=
  xor (decide (bit (z * pt basis x * pt basis y) ≠ 0))
    (((S.filter (fun i => T i x y)).card % 2) == 1)

private theorem anchor_sum {ι : Type} {n m : ℕ} (u : Fin n) (v : Fin m) (S : Finset ι)
    (A : ι → Matrix (Fin n) (Fin m) (ZMod 2)) :
    anchor u v (∑ i ∈ S, A i) = ∑ i ∈ S, anchor u v (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [anchor_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, anchor_add, ih]

private theorem anchor_row {n m : ℕ} (u : Fin n) (v : Fin m)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (y : Fin m) : anchor u v A u y = 0 := by
  have h := zmod2_add_self (A u y + A u v)
  simp only [anchor]
  rw [← h]
  ring

private theorem anchor_col {n m : ℕ} (u : Fin n) (v : Fin m)
    (A : Matrix (Fin n) (Fin m) (ZMod 2)) (x : Fin n) : anchor u v A x v = 0 := by
  have h := zmod2_add_self (A x v + A u v)
  simp only [anchor]
  rw [← h]
  ring

private theorem resid_matrix {g : ℕ} (basis : Basis (Fin k) (ZMod 2) K)
    (bit : K →ₗ[ZMod 2] ZMod 2) (T : Fin g → Fin (k + 1) → Fin (k + 1) → Bool)
    (S : Finset (Fin g)) (z : K) :
    anchor 0 0 (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) +
        ∑ i ∈ S, anchor 0 0 (Matrix.of fun a b => b2z (T i a b)) := by
  have h1 : (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) +
        ∑ i ∈ S, (Matrix.of fun a b => b2z (T i a b)) := by
    ext a b
    simp only [resid, b2z_xor, b2z_ne, parity_sum, Matrix.add_apply, Matrix.sum_apply,
      Matrix.of_apply]
  have h2 : anchor 0 0 (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) := by
    ext a b
    simp [anchor, pt]
  rw [h1, anchor_add, anchor_sum, h2]

private theorem forward (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (s : ℕ) (Z : Finset K) (hZ : (0 : K) ∉ Z)
    (hex : ∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
      Fits (k + 1) (k + 1) p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        Fits (k + 1) (k + 1) 1 (fun _ => resid basis bit T S z) (k / 2)) :
    ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
        minorSum (Matrix.of fun i j => f i (z⁻¹ * u j)) U ≠ 0 := by
  obtain ⟨p, T, hT, hres⟩ := hex
  obtain ⟨blocks, hsum, hcost⟩ := (fits_iff _ _ p T 0 0 s).mp hT
  obtain ⟨α, β, hsplit⟩ := split blocks hcost
  let u : Fin s × Fin 2 → K := fun j => (pairEquiv basis bit hbit).symm (fun x => α j x.succ)
  let f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun j =>
    basis.constr (ZMod 2) (fun y => β j y.succ)
  have hu : ∀ j x, bit (u j * basis x) = α j x.succ := by
    intro j x
    have h := congrFun ((pairEquiv basis bit hbit).apply_symm_apply (fun x => α j x.succ)) x
    rw [mul_comm]
    exact h
  have hf : ∀ j y, f j (basis y) = β j y.succ := by
    intro j y
    simp [f]
  refine ⟨u, f, fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => hZ (h ▸ hz)
  obtain ⟨S, hS⟩ := hres z hz
  have hrank := (fits_one _ 0 0 (k / 2)).mp hS
  obtain ⟨U, hU⟩ := hsplit (Finset.univ.filter (fun h => ∑ i ∈ S, h i = 1))
  have hA : anchor 0 0 (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      (Matrix.of fun x y => bit (z * pt basis x * pt basis y)) +
        ∑ j ∈ U ×ˢ (Finset.univ : Finset (Fin 2)), Matrix.vecMulVec (α j) (β j) := by
    rw [resid_matrix, ← hU]
    congr 1
    simp only [hsum]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_smul]
    rcases zmod2_cases (∑ i ∈ S, h i) with e | e <;> simp [e]
  have hmat : anchor 0 0 (Matrix.of fun a b => b2z (resid basis bit T S z a b)) =
      pairAnchor (pairMatrix basis bit (Lmap z u f (U ×ˢ (Finset.univ : Finset (Fin 2))))) := by
    ext x y
    refine Fin.cases ?_ (fun x => Fin.cases ?_ (fun y => ?_) y) x
    · rw [anchor_row]
      rfl
    · rw [anchor_col, pairAnchor_zero_right]
    · rw [hA, pairAnchor_succ_succ, pairMatrix, Lmap_entry]
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.vecMulVec_apply,
        hu, hf, pt, Fin.cases_succ]
  rw [hmat, rank_iff basis bit hbit odd, sing_iff z hz0] at hrank
  rw [compress] at hrank
  exact (comb _ (minorSum_empty _)).mp ⟨U, hrank⟩

private theorem backward (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (s : ℕ) (Z : Finset K) (hZ : (0 : K) ∉ Z)
    (hex : ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
        minorSum (Matrix.of fun i j => f i (z⁻¹ * u j)) U ≠ 0) :
    ∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
      Fits (k + 1) (k + 1) p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        Fits (k + 1) (k + 1) 1 (fun _ => resid basis bit T S z) (k / 2) := by
  obtain ⟨u, f, hyp⟩ := hex
  let P : Fin s → Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) := fun i =>
    ∑ c : Fin 2, Matrix.vecMulVec (fun x => bit (u (i, c) * pt basis x))
      (fun y => f (i, c) (pt basis y))
  have hP0 : ∀ i y, P i 0 y = 0 := by
    intro i y
    simp [P, Matrix.vecMulVec_apply, pt]
  have hP0' : ∀ i x, P i x 0 = 0 := by
    intro i x
    simp [P, Matrix.vecMulVec_apply, pt]
  have hPr : ∀ i, (P i).rank ≤ 2 := by
    intro i
    refine (matrix_rank_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => Matrix.rank_vecMulVec_le _ _).trans ?_
    simp
  refine ⟨s, fun i x y => decide (P i x y ≠ 0), pieces_fit 0 0 P hPr hP0 hP0', fun z hz => ?_⟩
  have hz0 : z ≠ 0 := fun h => hZ (h ▸ hz)
  obtain ⟨U, hU⟩ := (comb _ (minorSum_empty (Matrix.of fun i j => f i (z⁻¹ * u j)))).mpr (hyp z hz)
  rw [← compress, ← sing_iff z hz0, ← rank_iff basis bit hbit odd] at hU
  refine ⟨U, (fits_one _ 0 0 (k / 2)).mpr ?_⟩
  have hmat : anchor 0 0 (Matrix.of fun a b =>
      b2z (resid basis bit (fun i x y => decide (P i x y ≠ 0)) U z a b)) =
      pairAnchor (pairMatrix basis bit (Lmap z u f (U ×ˢ (Finset.univ : Finset (Fin 2))))) := by
    have hanch : ∀ i, anchor 0 0 (Matrix.of fun a b => b2z (decide (P i a b ≠ 0))) = P i := by
      intro i
      ext a b
      simp only [anchor, Matrix.of_apply, b2z_ne, hP0, hP0', add_zero]
    rw [resid_matrix]
    simp only [hanch]
    ext x y
    rw [pairAnchor_pairMatrix_apply, Lmap_entry, Finset.sum_product]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.vecMulVec_apply, P, pt]
  rw [hmat]
  exact hU

private theorem final (basis : Basis (Fin k) (ZMod 2) K) (bit : K →ₗ[ZMod 2] ZMod 2)
    (hbit : bit ≠ 0) (odd : k % 2 = 1) (s : ℕ) (Z : Finset K) (hZ : (0 : K) ∉ Z) :
    (∃ (p : ℕ) (T : Fin p → Fin (k + 1) → Fin (k + 1) → Bool),
      Fits (k + 1) (k + 1) p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        Fits (k + 1) (k + 1) 1 (fun _ => resid basis bit T S z) (k / 2)) ↔
    ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ Z, ∃ U : Finset (Fin s), U.Nonempty ∧
        minorSum (Matrix.of fun i j => f i (z⁻¹ * u j)) U ≠ 0 :=
  ⟨forward basis bit hbit odd s Z hZ, backward basis bit hbit odd s Z hZ⟩

end Assembly

end L29768

private theorem bridge_29768 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
∀ (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    (k : ℕ) (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
  let n := k+1
  let point : Fin n → K := Fin.cases 0 basis
  let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)

  k % 2 = 1 → ∀ (s : ℕ) (Z : Finset K), (0 : K) ∉ Z →
    ((∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T s ∧ ∀ z ∈ Z, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)) ↔
    ∃ (u : Fin s × Fin 2 → K) (f : Fin s × Fin 2 → (K →ₗ[F] F)),
      ∀ z ∈ Z,
        let H : Matrix (Fin s × Fin 2) (Fin s × Fin 2) F := fun i j => f i (z⁻¹ * u j)
        let sub := fun (J : Finset (Fin s × Fin 2)) =>
          Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
        ∃ U : Finset (Fin s), U.Nonempty ∧
          (∑ J ∈ ((Finset.univ : Finset (Fin s × Fin 2)).powerset.filter
            (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0)
) := by
  intro nonlinear depths fits F K _ _ _ k basis bit hbit n point mult residual odd s Z hZ
  exact L29768.final basis bit hbit odd s Z hZ

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents Module Matrix

abbrev F : Type := ZMod 2
abbrev V : Type := Fin 4 → ZMod 2
abbrev QCol : Type := ZMod 2 × ZMod 2

def qForm (x : V) : ZMod 2 := x 0 + x 3 + x 0 * x 3 + x 1 * x 2
def bilForm (x y : V) : ZMod 2 := x 0 * y 3 + x 3 * y 0 + x 1 * y 2 + x 2 * y 1
def pt : Fin 5 → V := ![![0,0,1,0], ![0,1,0,0], ![1,1,1,0], ![0,1,1,1], ![1,1,1,1]]

def coords : V →ₗ[ZMod 2] (Fin 5 → ZMod 2) where
  toFun v := ![v 1, v 2, v 1 + v 2 + v 3, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

def coordsInv : (Fin 5 → ZMod 2) →ₗ[ZMod 2] V where
  toFun c := ![c 3 + c 0 + c 1, c 0, c 1, c 2 + c 0 + c 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

def permLinFun (f : Fin 5 → Fin 5) : V →ₗ[ZMod 2] V :=
  coordsInv.comp ((LinearMap.funLeft (ZMod 2) (ZMod 2) f).comp coords)

def permMatFun (f : Fin 5 → Fin 5) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  fun i j => permLinFun f (Pi.single j 1) i

def cosetVecFun (f : Fin 5 → Fin 5) (j : Fin 4) : ZMod 2 :=
  permMatFun f 0 j * permMatFun f 3 j + permMatFun f 1 j * permMatFun f 2 j

def permLin (π : Equiv.Perm (Fin 5)) : V →ₗ[ZMod 2] V :=
  permLinFun (⇑π⁻¹)

def permMat (π : Equiv.Perm (Fin 5)) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  permMatFun (⇑π⁻¹)

def cosetVec (π : Equiv.Perm (Fin 5)) (j : Fin 4) : ZMod 2 :=
  cosetVecFun (⇑π⁻¹) j

def w1Vec : V := ![0, 1, 1, 0]
def w2Vec : V := ![1, 0, 1, 0]
def zShifts : Fin 4 → V := ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]
def s1Shifts : Fin 4 → V := ![![0, 0, 1, 1], ![0, 1, 0, 1], ![1, 0, 1, 0], ![1, 0, 1, 1]]
def s2Shifts : Fin 4 → V := ![![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 1, 0], ![1, 0, 0, 1]]
def s12Shifts : Fin 2 → V := ![![0, 0, 0, 1], ![0, 1, 0, 1]]

lemma qForm_zero : qForm 0 = 0 := by decide
lemma qForm_polar : ∀ x y : V, qForm (x + y) + qForm x + qForm y = bilForm x y := by decide +kernel
lemma bilForm_nondeg : ∀ x : V, (∀ y : V, bilForm x y = 0) → x = 0 := by decide +kernel
lemma bilForm_sep : ∀ x y : V, (∀ z : V, bilForm x z = bilForm y z) → x = y := by decide +kernel
lemma coords_bil : ∀ (v : V) (i : Fin 5), coords v i = bilForm (pt i) v := by decide +kernel
lemma coords_inj : ∀ x y : V, coords x = coords y → x = y := by decide +kernel
lemma coords_sum : ∀ v : V, ∑ i, coords v i = 0 := by decide +kernel
lemma coords_inv_left : ∀ v : V, coordsInv (coords v) = v := by decide +kernel
lemma coords_inv_right : ∀ c : Fin 5 → ZMod 2, ∑ i, c i = 0 → coords (coordsInv c) = c := by decide +kernel
lemma qForm_coords : ∀ v : V,
    qForm v = if (Finset.univ.filter (fun i => coords v i = 1)).card = 2 then 1 else 0 := by
  decide +kernel
lemma pt_ne : ∀ i, pt i ≠ 0 := by decide +kernel
lemma pt_sing : ∀ i, qForm (pt i) = 0 := by decide +kernel
lemma sing_pt : ∀ x : V, x ≠ 0 → qForm x = 0 → ∃ j, x = pt j := by decide +kernel
lemma pt_inj : ∀ i j, pt i = pt j → i = j := by decide +kernel
lemma plane_hits : ∀ x y : V, x ≠ 0 → y ≠ 0 → x ≠ y →
    qForm x = 1 ∨ qForm y = 1 ∨ qForm (x + y) = 1 := by decide +kernel
lemma dot4_blind : ∀ a : V, a ≠ 0 →
    ∃ x : V, x ≠ 0 ∧ (a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 = 0) ∧ qForm x = 0 := by
  decide +kernel
lemma card_qForm_one : (Finset.univ.filter (fun v : V => qForm v = 1)).card = 10 := by decide +kernel
lemma z2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
lemma z2_eq (a b : ZMod 2) (h : a = 1 ↔ b = 1) : a = b := by revert h a b; decide

lemma permLin_coords (π : Equiv.Perm (Fin 5)) (v : V) (i : Fin 5) :
    coords (permLin π v) i = coords v (π⁻¹ i) := by
  have hsum : ∑ j, coords v (π⁻¹ j) = 0 := by
    rw [Equiv.sum_comp π⁻¹ (fun j => coords v j)]
    exact coords_sum v
  have h := coords_inv_right (fun j => coords v (π⁻¹ j)) hsum
  exact congrFun h i

lemma permLin_qForm (π : Equiv.Perm (Fin 5)) (v : V) :
    qForm (permLin π v) = qForm v := by
  rw [qForm_coords, qForm_coords]
  have hcard : (Finset.univ.filter (fun i => coords (permLin π v) i = 1)).card =
      (Finset.univ.filter (fun i => coords v i = 1)).card := by
    apply Finset.card_equiv π⁻¹
    intro i
    simp [permLin_coords]
  rw [hcard]

lemma permLin_apply (π : Equiv.Perm (Fin 5)) (v : V) :
    permLin π v = Matrix.mulVec (permMat π) v := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hv : v = ∑ j : Fin 4, v j • Pi.single j (1 : ZMod 2) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp [permMat, permMatFun, permLin, mul_comm]

lemma permLin_one (v : V) : permLin 1 v = v := by
  apply coords_inj; ext i; simp [permLin_coords]

lemma permLin_mul (π₁ π₂ : Equiv.Perm (Fin 5)) (v : V) :
    permLin (π₁ * π₂) v = permLin π₁ (permLin π₂ v) := by
  have hinv : (π₁ * π₂)⁻¹ = π₂⁻¹ * π₁⁻¹ := by
    exact inv_eq_of_mul_eq_one_right (by rw [mul_assoc, mul_inv_cancel_left, mul_inv_cancel])
  apply coords_inj; ext i; simp [permLin_coords, hinv]

lemma permLin_inj (π : Equiv.Perm (Fin 5)) : Function.Injective (permLin π) := by
  intro x y h
  have := congrArg (permLin π⁻¹) h
  rw [← permLin_mul, ← permLin_mul, inv_mul_cancel, permLin_one, permLin_one] at this
  exact this

lemma permMat_mul (π₁ π₂ : Equiv.Perm (Fin 5)) :
    permMat (π₁ * π₂) = permMat π₁ * permMat π₂ := by
  ext i j
  have h := congrFun (permLin_mul π₁ π₂ (Pi.single j 1)) i
  rw [permLin_apply, permLin_apply, permLin_apply, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single] using h

lemma permMat_one : permMat 1 = 1 := by
  ext i j
  have h := congrFun (permLin_one (Pi.single j 1)) i
  rw [permLin_apply] at h
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

lemma permMat_inj : Function.Injective permMat := by
  intro π₁ π₂ h
  have hl : ∀ v, permLin π₁ v = permLin π₂ v := fun v => by rw [permLin_apply, permLin_apply, h]
  have hpt0 : ∀ a : Fin 5, coords (pt a) a = 0 := by decide +kernel
  have hpt' : ∀ a b : Fin 5, coords (pt a) b = 0 → a = b := by decide +kernel
  have hc : ∀ i : Fin 5, π₁⁻¹ i = π₂⁻¹ i := by
    intro i
    have hpt : coords (permLin π₁ (pt (π₁⁻¹ i))) i = 0 := by
      rw [permLin_coords]; exact hpt0 (π₁⁻¹ i)
    rw [hl, permLin_coords] at hpt
    exact hpt' (π₁⁻¹ i) (π₂⁻¹ i) hpt
  have hinv : π₁⁻¹ = π₂⁻¹ := Equiv.ext hc
  exact inv_injective hinv

lemma permMatFun_cross : ∀ (f : Fin 5 → Fin 5), (∀ a b, f a = f b → a = b) →
    ∀ (j k : Fin 4), j < k →
    permMatFun f 0 j * permMatFun f 3 k + permMatFun f 0 k * permMatFun f 3 j +
    permMatFun f 1 j * permMatFun f 2 k + permMatFun f 1 k * permMatFun f 2 j =
    if (j = 0 ∧ k = 3) ∨ (j = 1 ∧ k = 2) then 1 else 0 := by decide +kernel

lemma permMat_cross (π : Equiv.Perm (Fin 5)) (j k : Fin 4) (hjk : j < k) :
    permMat π 0 j * permMat π 3 k + permMat π 0 k * permMat π 3 j +
    permMat π 1 j * permMat π 2 k + permMat π 1 k * permMat π 2 j =
    if (j = 0 ∧ k = 3) ∨ (j = 1 ∧ k = 2) then 1 else 0 :=
  permMatFun_cross (⇑π⁻¹) (fun _ _ h => π⁻¹.injective h) j k hjk

lemma card_cosetVecFun_zero :
    (Finset.univ.filter (fun f : Fin 5 → Fin 5 =>
      (∀ a b, f a = f b → a = b) ∧ cosetVecFun f = 0)).card = 12 := by
  decide +kernel

lemma card_cosetVec_zero :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cosetVec π = 0)).card = 12 := by
  rw [← card_cosetVecFun_zero]
  refine Finset.card_bij (fun π _ => ⇑π⁻¹) ?_ ?_ ?_
  · intro π hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h => π⁻¹.injective h, (Finset.mem_filter.mp hπ).2⟩
  · intro π₁ _ π₂ _ h
    exact inv_injective (Equiv.ext (congrFun h))
  · intro f hf
    have ⟨hinj, hc0⟩ := (Finset.mem_filter.mp hf).2
    let e : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ h => hinj _ _ h)
    refine ⟨e⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · change cosetVecFun (⇑(e⁻¹)⁻¹) = 0; rw [inv_inv]; exact hc0
    · change ⇑(e⁻¹)⁻¹ = f; rw [inv_inv]; rfl

lemma zShifts_inj : Function.Injective zShifts := by decide
lemma s1Shifts_inj : Function.Injective s1Shifts := by decide
lemma s2Shifts_inj : Function.Injective s2Shifts := by decide
lemma s12Shifts_inj : Function.Injective s12Shifts := by decide

lemma zShifts_spec : ∀ x : V, (∀ j : Fin 4, qForm (x + zShifts j) = 1) ↔ x = 0 := by decide +kernel

lemma bitPair_spec : ∀ x y : V,
    ((∀ j : Fin 4, qForm (x + s1Shifts j) = 1) ∧
     (∀ j : Fin 4, qForm (y + s2Shifts j) = 1) ∧
     (∀ j : Fin 2, qForm (x + y + s12Shifts j) = 1)) ↔
    ∃ c : ZMod 2, x = c • w1Vec ∧ y = c • w2Vec := by decide +kernel

lemma color_plane_spec : ∀ r : QCol,
    qForm (r.1 • w1Vec + r.2 • w2Vec) = 1 ↔ r ≠ (0, 0) := by decide +kernel

lemma color_plane_inj : Function.Injective (fun r : QCol => r.1 • w1Vec + r.2 • w2Vec) := by decide

def permQ_b0 (π : Equiv.Perm QCol) : ZMod 2 := (π (0, 0)).1
def permQ_b1 (π : Equiv.Perm QCol) : ZMod 2 := (π (0, 0)).2
def permQ_A00 (π : Equiv.Perm QCol) : ZMod 2 := (π (1, 0)).1 + permQ_b0 π
def permQ_A10 (π : Equiv.Perm QCol) : ZMod 2 := (π (1, 0)).2 + permQ_b1 π
def permQ_A01 (π : Equiv.Perm QCol) : ZMod 2 := (π (0, 1)).1 + permQ_b0 π
def permQ_A11 (π : Equiv.Perm QCol) : ZMod 2 := (π (0, 1)).2 + permQ_b1 π

lemma permQ_fun_affine : ∀ (f : QCol → QCol), (∀ a b, f a = f b → a = b) → ∀ c : QCol,
    f c = (((f (1, 0)).1 + (f (0, 0)).1) * c.1 + ((f (0, 1)).1 + (f (0, 0)).1) * c.2 + (f (0, 0)).1,
           ((f (1, 0)).2 + (f (0, 0)).2) * c.1 + ((f (0, 1)).2 + (f (0, 0)).2) * c.2 + (f (0, 0)).2) := by
  decide +kernel

lemma permQ_fun_det : ∀ (f : QCol → QCol), (∀ a b, f a = f b → a = b) →
    ((f (1, 0)).1 + (f (0, 0)).1) * ((f (0, 1)).2 + (f (0, 0)).2) +
    ((f (0, 1)).1 + (f (0, 0)).1) * ((f (1, 0)).2 + (f (0, 0)).2) = 1 := by
  decide +kernel

lemma permQ_affine (π : Equiv.Perm QCol) (c : QCol) :
    π c = (permQ_A00 π * c.1 + permQ_A01 π * c.2 + permQ_b0 π,
           permQ_A10 π * c.1 + permQ_A11 π * c.2 + permQ_b1 π) :=
  permQ_fun_affine ⇑π (fun _ _ h => π.injective h) c

lemma permQ_det (π : Equiv.Perm QCol) :
    permQ_A00 π * permQ_A11 π + permQ_A01 π * permQ_A10 π = 1 :=
  permQ_fun_det ⇑π (fun _ _ h => π.injective h)

lemma permQ_ext_affine (π₁ π₂ : Equiv.Perm QCol)
    (h1 : permQ_A00 π₁ = permQ_A00 π₂) (h2 : permQ_A01 π₁ = permQ_A01 π₂)
    (h3 : permQ_A10 π₁ = permQ_A10 π₂) (h4 : permQ_A11 π₁ = permQ_A11 π₂)
    (h5 : permQ_b0 π₁ = permQ_b0 π₂) (h6 : permQ_b1 π₁ = permQ_b1 π₂) : π₁ = π₂ := by
  ext c
  · have e1 := congrArg Prod.fst (permQ_affine π₁ c)
    have e2 := congrArg Prod.fst (permQ_affine π₂ c)
    rw [e1, e2, h1, h2, h5]
  · have e1 := congrArg Prod.snd (permQ_affine π₁ c)
    have e2 := congrArg Prod.snd (permQ_affine π₂ c)
    rw [e1, e2, h3, h4, h6]

def Delta {R : Type*} [CommRing R] (a : Fin 4 → R) : R :=
  a 0 * a 3 + a 1 * a 2

def actPerm {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (π : Equiv.Perm (Fin 5)) (a : Fin 4 → R) : Fin 4 → R :=
  fun i => ∑ j : Fin 4, (permMat π i j) • a j

lemma actPerm_one {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (a : Fin 4 → R) :
    actPerm 1 a = a := by
  funext i
  simp only [actPerm, permMat_one, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma actPerm_mul {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (π₁ π₂ : Equiv.Perm (Fin 5)) (a : Fin 4 → R) :
    actPerm (π₁ * π₂) a = actPerm π₁ (actPerm π₂ a) := by
  funext i
  simp only [actPerm, permMat_mul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

lemma char2_add_self {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x : R) : x + x = 0 := by
  have h1 : x + x = (algebraMap (ZMod 2) R 2) * x := by
    have : (2 : ZMod 2) = 1 + 1 := by decide
    rw [this, map_add, map_one, add_mul, one_mul]
  rw [h1, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul]

lemma zmod2_sq (c : ZMod 2) : c * c = c := by revert c; decide

lemma Delta_actPerm {R : Type*} [CommRing R] [Algebra (ZMod 2) R]
    (π : Equiv.Perm (Fin 5)) (a : Fin 4 → R) :
    Delta (actPerm π a) = Delta a + (∑ j : Fin 4, cosetVec π j • a j) ^ 2 := by
  have h2 : ∀ x : R, x + x = 0 := char2_add_self
  have hsq : ∀ x y : R, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
      _ = x ^ 2 + 0 + y ^ 2 := by rw [h2]
      _ = x ^ 2 + y ^ 2 := by ring
  have hsmul_mul : ∀ (c d : ZMod 2) (x y : R), (c • x) * (d • y) = (c * d) • (x * y) := by
    intro c d x y
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, map_mul]; ring
  have hsmul_sq : ∀ (c : ZMod 2) (x : R), (c • x) ^ 2 = c • (x ^ 2) := by
    intro c x
    rw [sq, sq, hsmul_mul, zmod2_sq]
  have hcross := permMat_cross π
  have h01 : permMat π 0 0 * permMat π 3 1 + permMat π 0 1 * permMat π 3 0 +
      permMat π 1 0 * permMat π 2 1 + permMat π 1 1 * permMat π 2 0 = 0 := by
    simpa using hcross 0 1 (by decide)
  have h02 : permMat π 0 0 * permMat π 3 2 + permMat π 0 2 * permMat π 3 0 +
      permMat π 1 0 * permMat π 2 2 + permMat π 1 2 * permMat π 2 0 = 0 := by
    simpa using hcross 0 2 (by decide)
  have h03 : permMat π 0 0 * permMat π 3 3 + permMat π 0 3 * permMat π 3 0 +
      permMat π 1 0 * permMat π 2 3 + permMat π 1 3 * permMat π 2 0 = 1 := by
    simpa using hcross 0 3 (by decide)
  have h12 : permMat π 0 1 * permMat π 3 2 + permMat π 0 2 * permMat π 3 1 +
      permMat π 1 1 * permMat π 2 2 + permMat π 1 2 * permMat π 2 1 = 1 := by
    simpa using hcross 1 2 (by decide)
  have h13 : permMat π 0 1 * permMat π 3 3 + permMat π 0 3 * permMat π 3 1 +
      permMat π 1 1 * permMat π 2 3 + permMat π 1 3 * permMat π 2 1 = 0 := by
    simpa using hcross 1 3 (by decide)
  have h23 : permMat π 0 2 * permMat π 3 3 + permMat π 0 3 * permMat π 3 2 +
      permMat π 1 2 * permMat π 2 3 + permMat π 1 3 * permMat π 2 2 = 0 := by
    simpa using hcross 2 3 (by decide)
  simp only [Delta, actPerm, Fin.sum_univ_four, cosetVec, cosetVecFun]
  change (permMat π 0 0 • a 0 + permMat π 0 1 • a 1 + permMat π 0 2 • a 2 + permMat π 0 3 • a 3) *
      (permMat π 3 0 • a 0 + permMat π 3 1 • a 1 + permMat π 3 2 • a 2 + permMat π 3 3 • a 3) +
      (permMat π 1 0 • a 0 + permMat π 1 1 • a 1 + permMat π 1 2 • a 2 + permMat π 1 3 • a 3) *
      (permMat π 2 0 • a 0 + permMat π 2 1 • a 1 + permMat π 2 2 • a 2 + permMat π 2 3 • a 3) =
      a 0 * a 3 + a 1 * a 2 +
      ((permMat π 0 0 * permMat π 3 0 + permMat π 1 0 * permMat π 2 0) • a 0 +
       (permMat π 0 1 * permMat π 3 1 + permMat π 1 1 * permMat π 2 1) • a 1 +
       (permMat π 0 2 * permMat π 3 2 + permMat π 1 2 * permMat π 2 2) • a 2 +
       (permMat π 0 3 * permMat π 3 3 + permMat π 1 3 * permMat π 2 3) • a 3) ^ 2
  rw [hsq, hsq, hsq, hsmul_sq, hsmul_sq, hsmul_sq, hsmul_sq]
  have hexp :
      (permMat π 0 0 • a 0 + permMat π 0 1 • a 1 + permMat π 0 2 • a 2 + permMat π 0 3 • a 3) *
      (permMat π 3 0 • a 0 + permMat π 3 1 • a 1 + permMat π 3 2 • a 2 + permMat π 3 3 • a 3) +
      (permMat π 1 0 • a 0 + permMat π 1 1 • a 1 + permMat π 1 2 • a 2 + permMat π 1 3 • a 3) *
      (permMat π 2 0 • a 0 + permMat π 2 1 • a 1 + permMat π 2 2 • a 2 + permMat π 2 3 • a 3) =
      (permMat π 0 0 * permMat π 3 0 + permMat π 1 0 * permMat π 2 0) • (a 0 ^ 2) +
      (permMat π 0 1 * permMat π 3 1 + permMat π 1 1 * permMat π 2 1) • (a 1 ^ 2) +
      (permMat π 0 2 * permMat π 3 2 + permMat π 1 2 * permMat π 2 2) • (a 2 ^ 2) +
      (permMat π 0 3 * permMat π 3 3 + permMat π 1 3 * permMat π 2 3) • (a 3 ^ 2) +
      (permMat π 0 0 * permMat π 3 1 + permMat π 0 1 * permMat π 3 0 +
       permMat π 1 0 * permMat π 2 1 + permMat π 1 1 * permMat π 2 0) • (a 0 * a 1) +
      (permMat π 0 0 * permMat π 3 2 + permMat π 0 2 * permMat π 3 0 +
       permMat π 1 0 * permMat π 2 2 + permMat π 1 2 * permMat π 2 0) • (a 0 * a 2) +
      (permMat π 0 0 * permMat π 3 3 + permMat π 0 3 * permMat π 3 0 +
       permMat π 1 0 * permMat π 2 3 + permMat π 1 3 * permMat π 2 0) • (a 0 * a 3) +
      (permMat π 0 1 * permMat π 3 2 + permMat π 0 2 * permMat π 3 1 +
       permMat π 1 1 * permMat π 2 2 + permMat π 1 2 * permMat π 2 1) • (a 1 * a 2) +
      (permMat π 0 1 * permMat π 3 3 + permMat π 0 3 * permMat π 3 1 +
       permMat π 1 1 * permMat π 2 3 + permMat π 1 3 * permMat π 2 1) • (a 1 * a 3) +
      (permMat π 0 2 * permMat π 3 3 + permMat π 0 3 * permMat π 3 2 +
       permMat π 1 2 * permMat π 2 3 + permMat π 1 3 * permMat π 2 2) • (a 2 * a 3) := by
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  rw [hexp, h01, h02, h03, h12, h13, h23]
  simp only [zero_smul, one_smul]
  ring

lemma uniform_count {M D : Type} [AddCommGroup M] [AddCommGroup D]
    [Module (ZMod 2) M] [Module (ZMod 2) D] [Fintype M] [Fintype D] [DecidableEq D]
    (f : M →ₗ[ZMod 2] D) (hf : Function.Surjective f) (S : Finset D) :
    (Finset.univ.filter (fun x => f x ∈ S)).card * Fintype.card D = Fintype.card M * S.card := by
  classical
  let c := (Finset.univ.filter (fun x => f x = 0)).card
  have he (y : D) : (Finset.univ.filter (fun x => f x = y)).card = c := by
    obtain ⟨x0, rfl⟩ := hf y
    refine Finset.card_bij (fun x _ => x - x0) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, sub_self]
    · intro a _ b _ h; exact sub_left_inj.mp h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨z + x0, ?_, by abel⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_add, hz, zero_add]
  have hc (T : Finset D) : (Finset.univ.filter (fun x => f x ∈ T)).card = T.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ.filter (fun x => f x ∈ T)) (t := T)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    have hterm : ∀ y ∈ T, (Finset.univ.filter (fun x => f x ∈ T) |>.filter (fun x => f x = y)).card = c := by
      intro y hy
      rw [← he y]
      congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hy, h⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have ht := hc Finset.univ
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] at ht
  rw [hc, ht]
  ring

lemma maximal_zero {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]
    (d d' : M →ₗ[ZMod 2] V) (hd : Function.Surjective d)
    (h : ∀ x, qForm (d x) = 1 → qForm (d' x) = 1) :
    ∀ x, qForm (d' x) = 1 → qForm (d x) = 1 := by
  classical
  letI : Finite M := Module.finite_of_finite (ZMod 2)
  letI := Fintype.ofFinite M
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  have kerd := d.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hd, finrank_top, h4] at kerd
  by_cases hd' : Function.Surjective d'
  · have c1 := uniform_count d hd (Finset.univ.filter (fun v : V => qForm v = 1))
    have c2 := uniform_count d' hd' (Finset.univ.filter (fun v : V => qForm v = 1))
    have hV : Fintype.card V = 16 := by decide
    rw [card_qForm_one, hV] at c1 c2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at c1 c2
    have hsub : Finset.univ.filter (fun x => qForm (d x) = 1) ⊆
        Finset.univ.filter (fun x => qForm (d' x) = 1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact h x hx
    have he := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    have : x ∈ Finset.univ.filter (fun x => qForm (d' x) = 1) := by simpa using hx
    rw [← he] at this
    simpa using this
  · exfalso
    have kerd' := d'.finrank_range_add_finrank_ker
    have hlt : LinearMap.range d' < ⊤ :=
      lt_top_iff_ne_top.mpr (fun e => hd' (LinearMap.range_eq_top.mp e))
    have hr := Submodule.finrank_lt (lt_top_iff_ne_top.mp hlt)
    rw [h4] at hr
    have hL : ∃ L : Submodule (ZMod 2) M, Module.finrank (ZMod 2) M - 2 ≤ Module.finrank (ZMod 2) L
        ∧ ∀ x ∈ L, qForm (d' x) = 0 := by
      by_cases h2 : Module.finrank (ZMod 2) (LinearMap.range d') ≤ 2
      · refine ⟨LinearMap.ker d', by omega, fun x hx => ?_⟩
        rw [LinearMap.mem_ker.mp hx, qForm_zero]
      · have hr3 : Module.finrank (ZMod 2) (LinearMap.range d') = 3 := by omega
        obtain ⟨a, ha0, ha⟩ : ∃ a : V, a ≠ 0 ∧ ∀ y ∈ LinearMap.range d',
            a 0 * y 0 + a 1 * y 1 + a 2 * y 2 + a 3 * y 3 = 0 := by
          let dot : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
            { toFun := fun a =>
                { toFun := fun y => a 0 * y 0 + a 1 * y 1 + a 2 * y 2 + a 3 * y 3
                  map_add' := fun y z => by simp; ring
                  map_smul' := fun c y => by simp; ring }
              map_add' := fun a b => by ext y; simp; ring
              map_smul' := fun c a => by ext y; simp; ring }
          let restr : V →ₗ[ZMod 2] (LinearMap.range d' →ₗ[ZMod 2] ZMod 2) :=
            { toFun := fun a => (dot a).comp (LinearMap.range d').subtype
              map_add' := fun a b => by ext y; simp
              map_smul' := fun c a => by ext y; simp }
          have hkr := restr.finrank_range_add_finrank_ker
          have hdual : Module.finrank (ZMod 2) (LinearMap.range d' →ₗ[ZMod 2] ZMod 2) = 3 := by
            rw [Subspace.dual_finrank_eq, hr3]
          have hle : Module.finrank (ZMod 2) (LinearMap.range restr) ≤ 3 :=
            hdual ▸ Submodule.finrank_le _
          rw [h4] at hkr
          have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker restr) := by omega
          have hne : LinearMap.ker restr ≠ ⊥ := by
            intro hbot; rw [hbot, finrank_bot] at hpos; omega
          obtain ⟨a, ha_mem, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
          refine ⟨a, ha_ne, fun y hy => ?_⟩
          have := LinearMap.congr_fun (LinearMap.mem_ker.mp ha_mem) ⟨y, hy⟩
          simpa [restr, dot] using this
        obtain ⟨v0, hv0_ne, hv0_dot, hv0_q⟩ := dot4_blind a ha0
        have hv0_mem : v0 ∈ LinearMap.range d' := by
          let l : V →ₗ[ZMod 2] ZMod 2 :=
            { toFun := fun y => a 0 * y 0 + a 1 * y 1 + a 2 * y 2 + a 3 * y 3
              map_add' := fun y z => by simp; ring
              map_smul' := fun c y => by simp; ring }
          have hl_ne : l ≠ 0 := by
            intro hl0
            apply ha0; ext i
            have := LinearMap.congr_fun hl0 (Pi.single i 1)
            fin_cases i <;> simpa [l] using this
          have hsurj_l : Function.Surjective l := by
            obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
              by_contra hall; push Not at hall; exact hl_ne (LinearMap.ext hall)
            have hy1 : l y = 1 := by rcases z2_cases (l y) with h0 | h1; exact (hy h0).elim; exact h1
            intro c; rcases z2_cases c with rfl | rfl
            · exact ⟨0, map_zero l⟩
            · exact ⟨y, hy1⟩
          have hkl := l.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr hsurj_l, finrank_top, Module.finrank_self, h4] at hkl
          have hsub_l : LinearMap.range d' ≤ LinearMap.ker l := fun y hy => ha y hy
          have heq_l : LinearMap.range d' = LinearMap.ker l :=
            Submodule.eq_of_le_of_finrank_eq hsub_l (by omega)
          rw [heq_l]
          exact hv0_dot
        let S : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {v0}
        let L : Submodule (ZMod 2) M := S.comap d'
        refine ⟨L, ?_, fun x hx => ?_⟩
        · have hS1 : Module.finrank (ZMod 2) S = 1 := finrank_span_singleton hv0_ne
          let f : L →ₗ[ZMod 2] S := LinearMap.codRestrict S (d'.domRestrict L) (fun x => x.2)
          have hf_surj : Function.Surjective f := by
            rintro ⟨y, hy⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
            obtain ⟨x0, hx0⟩ := hv0_mem
            refine ⟨⟨c • x0, ?_⟩, ?_⟩
            · change d' (c • x0) ∈ S; rw [map_smul, hx0]; exact Submodule.smul_mem S c (Submodule.subset_span rfl)
            · apply Subtype.ext; change d' (c • x0) = c • v0; rw [map_smul, hx0]
          have hker_f : Module.finrank (ZMod 2) (LinearMap.ker d') ≤ Module.finrank (ZMod 2) (LinearMap.ker f) := by
            let j : LinearMap.ker d' →ₗ[ZMod 2] LinearMap.ker f :=
              { toFun := fun x => ⟨⟨x.1, by change d' x.1 ∈ S; rw [LinearMap.mem_ker.mp x.2]; exact S.zero_mem⟩,
                  by rw [LinearMap.mem_ker]; apply Subtype.ext; exact LinearMap.mem_ker.mp x.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            exact LinearMap.finrank_le_finrank_of_injective (f := j) (fun a b hab => Subtype.ext (congrArg (fun z => z.1.1) hab))
          have hf_rn := f.finrank_range_add_finrank_ker
          rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, hS1] at hf_rn
          omega
        · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
          rw [← hc]
          rcases z2_cases c with rfl | rfl
          · rw [zero_smul, qForm_zero]
          · rw [one_smul, hv0_q]
    obtain ⟨L, hdim, hz⟩ := hL
    let r := d.domRestrict L
    have hr2 := r.finrank_range_add_finrank_ker
    have hker : Module.finrank (ZMod 2) (LinearMap.ker r) ≤
        Module.finrank (ZMod 2) (LinearMap.ker d) := by
      let i : LinearMap.ker r →ₗ[ZMod 2] LinearMap.ker d :=
        LinearMap.codRestrict _ (L.subtype.comp (LinearMap.ker r).subtype) (fun x => x.2)
      refine LinearMap.finrank_le_finrank_of_injective (f := i) (fun a b e => ?_)
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun z : LinearMap.ker d => (z : M)) e
    have hk4 : 4 ≤ Module.finrank (ZMod 2) M := by omega
    have hrange2 : 2 ≤ Module.finrank (ZMod 2) (LinearMap.range r) := by omega
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ZMod 2)
      (M := LinearMap.range r) (n := 2) hrange2
    let w : Fin 2 → V := fun i => (v i).val
    have hw : LinearIndependent (ZMod 2) w := hv.map' _ (Submodule.ker_subtype _)
    have hxy : w 0 ≠ w 1 := fun e => (by decide : (0 : Fin 2) ≠ 1) (hw.injective e)
    have hzero : ∀ y ∈ LinearMap.range r, qForm y ≠ 1 := by
      rintro y ⟨x, rfl⟩ e
      have := h x.val e
      rw [hz x.val x.2] at this
      exact zero_ne_one this
    rcases plane_hits _ _ (hw.ne_zero 0) (hw.ne_zero 1) hxy with e | e | e
    · exact hzero _ (v 0).2 e
    · exact hzero _ (v 1).2 e
    · exact hzero _ (Submodule.add_mem _ (v 0).2 (v 1).2) e

lemma same_form {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [FiniteDimensional (ZMod 2) M]
    (α β : M →ₗ[ZMod 2] V) (hα : Function.Surjective α)
    (h : ∀ x, qForm (β x) = qForm (α x)) :
    Function.Surjective β ∧ ∃ π : Equiv.Perm (Fin 5), ∀ x, β x = permLin π (α x) := by
  have hb (x y : M) : bilForm (β x) (β y) = bilForm (α x) (α y) := by
    rw [← qForm_polar, ← qForm_polar, ← map_add, ← map_add, h, h, h]
  have hker : LinearMap.ker β ≤ LinearMap.ker α := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply bilForm_nondeg
    intro y
    obtain ⟨y', rfl⟩ := hα y
    rw [← hb, LinearMap.mem_ker.mp hx]
    simp [bilForm]
  have h1 := α.finrank_range_add_finrank_ker
  have h2 := β.finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono hker
  have h4 : Module.finrank (ZMod 2) V = 4 := by simp [V]
  rw [LinearMap.range_eq_top.mpr hα, finrank_top] at h1
  have hβ : Function.Surjective β := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range β)
    omega
  refine ⟨hβ, ?_⟩
  obtain ⟨s, hs⟩ := α.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hα)
  have hs' (v : V) : α (s v) = v := DFunLike.congr_fun hs v
  let σ : V →ₗ[ZMod 2] V := β.comp s
  have hker_eq : LinearMap.ker α = LinearMap.ker β :=
    Submodule.eq_of_le_of_finrank_eq (by
      intro x hx
      apply LinearMap.mem_ker.mpr
      apply bilForm_nondeg
      intro y
      obtain ⟨y', rfl⟩ := hβ y
      rw [hb, LinearMap.mem_ker.mp hx]
      simp [bilForm]) (by
        rw [LinearMap.range_eq_top.mpr hβ, finrank_top] at h2; omega)
  have hσ (x : M) : σ (α x) = β x := by
    have : s (α x) - x ∈ LinearMap.ker α := by
      rw [LinearMap.mem_ker, map_sub, hs', sub_self]
    rw [hker_eq] at this
    have := LinearMap.mem_ker.mp this
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hq (v : V) : qForm (σ v) = qForm v := by
    change qForm (β (s v)) = qForm v
    rw [h, hs']
  have hsurj : Function.Surjective σ := by
    intro v
    obtain ⟨x, rfl⟩ := hβ v
    exact ⟨α x, hσ x⟩
  have hpre : ∀ i, ∃ j, σ (pt j) = pt i := by
    intro i
    obtain ⟨v, hv⟩ := hsurj (pt i)
    have hv0 : v ≠ 0 := by
      intro e; rw [e, map_zero] at hv; exact pt_ne i hv.symm
    obtain ⟨j, hj⟩ := sing_pt v hv0 (by rw [← hq, hv, pt_sing])
    exact ⟨j, hj ▸ hv⟩
  choose π0 hπ0 using hpre
  have π0inj : Function.Injective π0 := by
    intro a b e; apply pt_inj; rw [← hπ0 a, ← hπ0 b, e]
  let πinv : Equiv.Perm (Fin 5) := Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp π0inj)
  refine ⟨πinv⁻¹, fun x => ?_⟩
  apply coords_inj; ext i
  rw [permLin_coords, inv_inv, ← hσ x]
  change coords (σ (α x)) i = coords (α x) (π0 i)
  rw [coords_bil, coords_bil, ← hπ0 i, ← qForm_polar, ← qForm_polar, ← map_add, hq, hq, hq]

section FieldDuality

variable {J : Type} [Field J] [DecidableEq J] [Algebra F J] [FiniteDimensional F J]

noncomputable def dualEquiv (bit : J →ₗ[F] F) (hbit : bit ≠ 0) : J ≃ₗ[F] (J →ₗ[F] F) := by
  let L : J →ₗ[F] (J →ₗ[F] F) :=
    { toFun := fun a =>
        { toFun := fun x => bit (a * x)
          map_add' := fun x y => by rw [mul_add, map_add]
          map_smul' := fun c x => by rw [mul_smul_comm, map_smul]; rfl }
      map_add' := fun a b => by ext x; simp [add_mul]
      map_smul' := fun c a => by ext x; simp [smul_mul_assoc] }
  have hinj : Function.Injective L := by
    intro a b hab
    by_contra hne
    have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hne
    apply hbit
    ext y
    have h0 := LinearMap.congr_fun hab ((a - b)⁻¹ * y)
    change bit (a * ((a - b)⁻¹ * y)) = bit (b * ((a - b)⁻¹ * y)) at h0
    have hsub : bit ((a - b) * ((a - b)⁻¹ * y)) = 0 := by
      rw [sub_mul, map_sub, h0, sub_self]
    rwa [← mul_assoc, mul_inv_cancel₀ hdiff, one_mul] at hsub
  have hfin : Module.finrank F (J →ₗ[F] F) = Module.finrank F J := Subspace.dual_finrank_eq
  exact LinearEquiv.ofBijective L
    ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm |>.mp hinj⟩

lemma dualEquiv_apply (bit : J →ₗ[F] F) (hbit : bit ≠ 0) (a x : J) :
    dualEquiv bit hbit a x = bit (a * x) := rfl

def Phi (bit : J →ₗ[F] F) (a : Fin 4 → J) : J →ₗ[F] V where
  toFun x i := bit (a i * x)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_smul_comm]

lemma Phi_apply (bit : J →ₗ[F] F) (a : Fin 4 → J) (x : J) (i : Fin 4) :
    Phi bit a x i = bit (a i * x) := rfl

lemma Phi_actPerm (bit : J →ₗ[F] F) (π : Equiv.Perm (Fin 5)) (a : Fin 4 → J) (x : J) :
    Phi bit (actPerm π a) x = permLin π (Phi bit a x) := by
  rw [permLin_apply]
  ext i
  simp only [Phi_apply, actPerm, Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum,
    smul_mul_assoc, map_smul, smul_eq_mul]

lemma Phi_surj_iff_linIndep (bit : J →ₗ[F] F) (hbit : bit ≠ 0) (a : Fin 4 → J) :
    Function.Surjective (Phi bit a) ↔ LinearIndependent F a := by
  classical
  let e : J ≃ₗ[F] (J →ₗ[F] F) := dualEquiv bit hbit
  constructor
  · intro hsurj
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    have hnotall : ∃ j, c j ≠ 0 := by
      by_contra h; push Not at h; exact hne h
    obtain ⟨j0, hj0⟩ := hnotall
    obtain ⟨x, hx⟩ := hsurj (Pi.single j0 1)
    have hsum0 : ∑ j : Fin 4, c j * Phi bit a x j = 0 := by
      have h1 : ∑ j : Fin 4, c j • (a j * x) = 0 := by
        have h2 : (∑ j : Fin 4, c j • a j) * x = 0 := by rw [hc, zero_mul]
        simpa [Finset.sum_mul, smul_mul_assoc] using h2
      have h2 := congrArg bit h1
      rw [map_sum, map_zero] at h2
      simpa [Phi_apply, map_smul, smul_eq_mul] using h2
    rw [hx] at hsum0
    rw [Finset.sum_eq_single j0] at hsum0
    · simp only [Pi.single_eq_same, mul_one] at hsum0
      exact hj0 hsum0
    · intro j _ hne'; simp [Pi.single_eq_of_ne hne']
    · intro h; exact absurd (Finset.mem_univ j0) h
  · intro hli
    have hli_dual : LinearIndependent F (fun i : Fin 4 => e (a i)) :=
      hli.map' e.toLinearMap e.ker
    let dualMap : (V →ₗ[F] F) →ₗ[F] (J →ₗ[F] F) :=
      { toFun := fun l => l.comp (Phi bit a)
        map_add' := fun _ _ => by ext x; simp
        map_smul' := fun _ _ => by ext x; simp }
    have hdual_inj : Function.Injective dualMap := by
      rw [injective_iff_map_eq_zero]
      intro l hl
      have hl' : ∑ i : Fin 4, l (Pi.single i 1) • e (a i) = 0 := by
        ext x
        have hx := LinearMap.congr_fun hl x
        change l (Phi bit a x) = 0 at hx
        have hdecomp : Phi bit a x = ∑ i : Fin 4, Phi bit a x i • Pi.single i (1 : ZMod 2) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hdecomp, map_sum] at hx
        simpa [LinearMap.sum_apply, LinearMap.smul_apply, e, dualEquiv_apply, Phi_apply,
          map_smul, smul_eq_mul, mul_comm] using hx
      have hcoeff := Fintype.linearIndependent_iff.mp hli_dual _ hl'
      apply LinearMap.ext; intro v
      have hv : v = ∑ i : Fin 4, v i • Pi.single i (1 : ZMod 2) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [map_smul, hcoeff]

    by_contra hnsurj
    have hlt : LinearMap.range (Phi bit a) < ⊤ :=
      lt_top_iff_ne_top.mpr fun h => hnsurj (LinearMap.range_eq_top.mp h)
    obtain ⟨v0, hv0⟩ : ∃ v0 : V, v0 ∉ LinearMap.range (Phi bit a) := by
      by_contra hall; push Not at hall
      exact hnsurj (fun v => by simpa using hall v)
    let Q := V ⧸ LinearMap.range (Phi bit a)
    let mk := Submodule.mkQ (LinearMap.range (Phi bit a))
    have hq0 : mk v0 ≠ 0 := by
      intro h0; exact hv0 ((Submodule.Quotient.mk_eq_zero _).mp h0)
    let ι : F →ₗ[F] Q := LinearMap.toSpanSingleton F Q (mk v0)
    have hker_ι : LinearMap.ker ι = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro c hc
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hc
      rcases smul_eq_zero.mp hc with h | h
      · exact h
      · exact (hq0 h).elim
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective ι hker_ι
    let l : V →ₗ[F] F := ψ.comp mk
    have hl0 : dualMap l = 0 := by
      ext x
      change ψ (mk (Phi bit a x)) = 0
      have : mk (Phi bit a x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      rw [this, map_zero]
    have hl_zero : l = 0 := hdual_inj (by rw [hl0, map_zero])
    have hv0_1 : l v0 = 1 := by
      have h1 := LinearMap.congr_fun hψ 1
      simpa [l, ι] using h1
    rw [hl_zero] at hv0_1
    exact zero_ne_one hv0_1

lemma minorSum_one_iff_abcd : ∀ a b c d : F,
    (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})),
      Matrix.det (Matrix.submatrix (fun i j : Fin 1 × Fin 2 =>
        if i.2 = 0 then (if j.2 = 0 then a else b) else (if j.2 = 0 then c else d))
        (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0 ↔
    qForm ![a, b, c, d] = 1 := by decide +kernel

lemma minorSum_one_iff (M : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix M (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    qForm ![M (0, 0) (0, 0), M (0, 0) (0, 1), M (0, 1) (0, 0), M (0, 1) (0, 1)] = 1 := by
  have hU_only : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U; constructor
    · intro ⟨x, hx⟩; ext y; have : y = 0 := Subsingleton.elim _ _; subst this
      have : x = 0 := Subsingleton.elim _ _; subst this; simp [hx]
    · rintro rfl; exact ⟨0, by simp⟩
  have hiff : (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix M (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = {0})),
        Matrix.det (Matrix.submatrix M (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0 := by
    constructor
    · rintro ⟨U, hU, hne⟩; rwa [(hU_only U).mp hU] at hne
    · intro hne; exact ⟨{0}, ⟨0, by simp⟩, hne⟩
  rw [hiff]
  have hM : M = fun i j =>
      if i.2 = 0 then (if j.2 = 0 then M (0, 0) (0, 0) else M (0, 0) (0, 1))
      else (if j.2 = 0 then M (0, 1) (0, 0) else M (0, 1) (0, 1)) := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    have hi1 : i1 = 0 := Subsingleton.elim _ _
    have hj1 : j1 = 0 := Subsingleton.elim _ _
    subst hi1; subst hj1
    fin_cases i2 <;> fin_cases j2 <;> rfl
  conv_lhs => rw [hM]
  exact minorSum_one_iff_abcd (M (0, 0) (0, 0)) (M (0, 0) (0, 1)) (M (0, 1) (0, 0)) (M (0, 1) (0, 1))

def servesJ (J : Type) [Field J] [DecidableEq J] [Algebra F J] [FiniteDimensional F J]
    (basis : Module.Basis (Fin (Module.finrank F J)) F J) (bit : J →ₗ[F] F) (Y : Finset J) : Prop :=
  let k := Module.finrank F J
  let n := k + 1
  let point : Fin n → J := Fin.cases 0 basis
  let mult := fun (z : J) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
  let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
      (z : J) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
  ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
    L29768.Fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
      L29768.Fits n n 1 (fun _ => residual T S z) (k / 2)

lemma servesJ_iff_Delta_zero
    (basis : Module.Basis (Fin (Module.finrank F J)) F J) (bit : J →ₗ[F] F) (hbit : bit ≠ 0)
    (hodd : Module.finrank F J % 2 = 1) (Y : Finset J) (hY0 : (0 : J) ∉ Y) :
    servesJ J basis bit Y ↔
      ∃ a : Fin 4 → J, Delta a = 0 ∧ ∀ z ∈ Y, qForm (Phi bit a z⁻¹) = 1 := by
  have h29 := bridge_29768 J (Module.finrank F J) basis bit hbit hodd 1 Y hY0
  change servesJ J basis bit Y ↔ _
  have heq_serves : servesJ J basis bit Y ↔
      ∃ (u : Fin 1 × Fin 2 → J) (f : Fin 1 × Fin 2 → (J →ₗ[F] F)),
        ∀ z ∈ Y, qForm ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
                         f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = 1 := by
    rw [show servesJ J basis bit Y ↔ _ from h29]
    constructor <;> rintro ⟨u, f, h⟩ <;> refine ⟨u, f, fun z hz => ?_⟩
    · exact (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mp (h z hz)
    · exact (minorSum_one_iff (fun i j => f i (z⁻¹ * u j))).mpr (h z hz)
  rw [heq_serves]
  let e := dualEquiv bit hbit
  constructor
  · rintro ⟨u, f, h⟩
    let c0 := e.symm (f (0, 0))
    let c1 := e.symm (f (0, 1))
    let a : Fin 4 → J := ![c0 * u (0, 0), c0 * u (0, 1), c1 * u (0, 0), c1 * u (0, 1)]
    refine ⟨a, ?_, fun z hz => ?_⟩
    · simp only [Delta, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have : c0 * u (0, 0) * (c1 * u (0, 1)) = c0 * u (0, 1) * (c1 * u (0, 0)) := by ring
      rw [this, char2_add_self]
    · have hvec : Phi bit a z⁻¹ =
          ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
            f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] := by
        ext i
        have hf0 : ∀ x, f (0, 0) x = bit (c0 * x) := fun x =>
          (LinearMap.congr_fun (e.apply_symm_apply (f (0, 0))) x).symm
        have hf1 : ∀ x, f (0, 1) x = bit (c1 * x) := fun x =>
          (LinearMap.congr_fun (e.apply_symm_apply (f (0, 1))) x).symm
        fin_cases i
        · simp [Phi_apply, a, hf0, mul_comm, mul_assoc]
        · simp [Phi_apply, a, hf0, mul_comm, mul_assoc]
        · simp [Phi_apply, a, hf1, mul_comm, mul_assoc]
        · simp [Phi_apply, a, hf1, mul_comm, mul_assoc]
      rw [hvec]; exact h z hz
  · rintro ⟨a, hΔ, ha⟩
    by_cases ha0 : a 0 ≠ 0
    · let u : Fin 1 × Fin 2 → J := fun p => if p.2 = 0 then 1 else a 1 * (a 0)⁻¹
      let f : Fin 1 × Fin 2 → (J →ₗ[F] F) := fun p => if p.2 = 0 then e (a 0) else e (a 2)
      refine ⟨u, f, fun z hz => ?_⟩
      have ha3 : a 2 * (a 1 * (a 0)⁻¹) = a 3 := by
        have h1 : a 0 * a 3 = a 1 * a 2 := by
          have h2 : a 0 * a 3 + a 1 * a 2 = 0 := hΔ
          have h3 := congrArg (· + a 1 * a 2) h2
          rw [add_assoc, char2_add_self, add_zero, zero_add] at h3
          exact h3
        calc a 2 * (a 1 * (a 0)⁻¹) = (a 1 * a 2) * (a 0)⁻¹ := by ring
          _ = (a 0 * a 3) * (a 0)⁻¹ := by rw [h1]
          _ = a 3 := by rw [mul_comm (a 0), mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      have hvec : ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
                    f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = Phi bit a z⁻¹ := by
        ext i; fin_cases i
        · simp [f, u, e, dualEquiv_apply, Phi_apply]
        · change bit (a 0 * (z⁻¹ * (a 1 * (a 0)⁻¹))) = bit (a 1 * z⁻¹)
          congr 1
          calc a 0 * (z⁻¹ * (a 1 * (a 0)⁻¹)) = a 1 * z⁻¹ * (a 0 * (a 0)⁻¹) := by ring
            _ = a 1 * z⁻¹ := by rw [mul_inv_cancel₀ ha0, mul_one]
        · simp [f, u, e, dualEquiv_apply, Phi_apply]
        · change bit (a 2 * (z⁻¹ * (a 1 * (a 0)⁻¹))) = bit (a 3 * z⁻¹)
          congr 1
          calc a 2 * (z⁻¹ * (a 1 * (a 0)⁻¹)) = (a 2 * (a 1 * (a 0)⁻¹)) * z⁻¹ := by ring
            _ = a 3 * z⁻¹ := by rw [ha3]
      rw [hvec]; exact ha z hz
    · push Not at ha0
      have hprod : a 1 * a 2 = 0 := by simpa [Delta, ha0] using hΔ
      rcases mul_eq_zero.mp hprod with ha1 | ha2
      · let u : Fin 1 × Fin 2 → J := fun p => if p.2 = 0 then a 2 else a 3
        let f : Fin 1 × Fin 2 → (J →ₗ[F] F) := fun p => if p.2 = 0 then 0 else bit
        refine ⟨u, f, fun z hz => ?_⟩
        have hvec : ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
                      f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = Phi bit a z⁻¹ := by
          ext i; fin_cases i
          · simp [f, u, Phi_apply, ha0]
          · simp [f, u, Phi_apply, ha1]
          · simp [f, u, Phi_apply, mul_comm]
          · simp [f, u, Phi_apply, mul_comm]
        rw [hvec]; exact ha z hz
      · let u : Fin 1 × Fin 2 → J := fun p => if p.2 = 0 then 0 else 1
        let f : Fin 1 × Fin 2 → (J →ₗ[F] F) := fun p => if p.2 = 0 then e (a 1) else e (a 3)
        refine ⟨u, f, fun z hz => ?_⟩
        have hvec : ![f (0, 0) (z⁻¹ * u (0, 0)), f (0, 0) (z⁻¹ * u (0, 1)),
                      f (0, 1) (z⁻¹ * u (0, 0)), f (0, 1) (z⁻¹ * u (0, 1))] = Phi bit a z⁻¹ := by
          ext i; fin_cases i
          · simp [f, u, e, dualEquiv_apply, Phi_apply, ha0]
          · simp [f, u, e, dualEquiv_apply, Phi_apply]
          · simp [f, u, e, dualEquiv_apply, Phi_apply, ha2]
          · simp [f, u, e, dualEquiv_apply, Phi_apply]
        rw [hvec]; exact ha z hz

end FieldDuality

section GadgetAndProb

variable {E : Type} [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]

noncomputable def ancVec {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E) (v : V) : E :=
  ∑ r : Fin 4, v r • B ⟨r.val, by omega⟩

lemma repr_ancVec {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E) (v : V) (k : Fin d) :
    B.repr (ancVec hd B v) k = if h : k.val < 4 then v ⟨k.val, h⟩ else 0 := by
  simp only [ancVec, map_sum, map_smul, Module.Basis.repr_self]
  have hsum : ∀ s : Finset (Fin 4),
      (∑ r ∈ s, v r • Finsupp.single (⟨r.val, by omega⟩ : Fin d) (1 : F)) k =
      ∑ r ∈ s, (v r • Finsupp.single (⟨r.val, by omega⟩ : Fin d) (1 : F)) k := fun s => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, Finsupp.add_apply, ih]
  rw [hsum]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hk : k.val < 4
  · rw [dif_pos hk]
    rw [Finset.sum_eq_single ⟨k.val, hk⟩]
    · simp
    · intro r _ hr
      have hne : (⟨r.val, by omega⟩ : Fin d) ≠ k :=
        fun h => hr (Fin.ext (by simpa using congrArg Fin.val h))
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hk]
    apply Finset.sum_eq_zero
    intro r _
    have hne : (⟨r.val, by omega⟩ : Fin d) ≠ k := fun h => hk (by have := congrArg Fin.val h; dsimp at this; omega)
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]

lemma ancVec_inj {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E) :
    Function.Injective (ancVec hd B) := by
  intro v₁ v₂ h
  ext r
  have hr := congrArg (fun x => B.repr x ⟨r.val, by omega⟩) h
  rw [repr_ancVec, repr_ancVec] at hr
  simpa [r.isLt] using hr

lemma repr_basis_eq {d : ℕ} (B : Module.Basis (Fin d) F E) (a k : Fin d) :
    B.repr (B a) k = if a = k then 1 else 0 := by
  rw [Basis.repr_self, Finsupp.single_apply]

def idxA0 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (i : Fin n) : Fin d := ⟨4 + 4 * i.val, by omega⟩
def idxB0 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (i : Fin n) : Fin d := ⟨4 + 4 * i.val + 1, by omega⟩
def idxA1 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (i : Fin n) : Fin d := ⟨4 + 4 * i.val + 2, by omega⟩
def idxB1 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (i : Fin n) : Fin d := ⟨4 + 4 * i.val + 3, by omega⟩
def idxSp {d n : ℕ} (hd : 4 * n + 5 ≤ d) (s : Fin (d - (4 + 4 * n))) : Fin d :=
  ⟨4 + 4 * n + s.val, by omega⟩

noncomputable def cRaw {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E) : Finset E :=
  let hd4 : 4 ≤ d := by omega
  let S_anc : Finset E := (Finset.univ.filter (fun v : V => qForm v = 1)).image (ancVec hd4 B)
  let S_a0 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxA0 hd p.1) + ancVec hd4 B (s1Shifts p.2))
  let S_b0 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxB0 hd p.1) + ancVec hd4 B (s2Shifts p.2))
  let S_ab0 : Finset E := (Finset.univ : Finset (Fin n × Fin 2)).image
    (fun p => B (idxA0 hd p.1) + B (idxB0 hd p.1) + ancVec hd4 B (s12Shifts p.2))
  let S_a1 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxA1 hd p.1) + ancVec hd4 B (s1Shifts p.2))
  let S_b1 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxB1 hd p.1) + ancVec hd4 B (s2Shifts p.2))
  let S_ab1 : Finset E := (Finset.univ : Finset (Fin n × Fin 2)).image
    (fun p => B (idxA1 hd p.1) + B (idxB1 hd p.1) + ancVec hd4 B (s12Shifts p.2))
  let S_sp : Finset E := (Finset.univ : Finset (Fin (d - (4 + 4 * n)) × Fin 4)).image
    (fun p => B (idxSp hd p.1) + ancVec hd4 B (zShifts p.2))
  S_anc ∪ S_a0 ∪ S_b0 ∪ S_ab0 ∪ S_a1 ∪ S_b1 ∪ S_ab1 ∪ S_sp

noncomputable def unaryRaw {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (p : Fin n × QCol) : E :=
  B (idxA0 hd p.1) + B (idxB1 hd p.1) +
    ancVec (by omega) B (p.2.1 • w1Vec + p.2.2 • w2Vec)

noncomputable def edgeRaw {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm QCol) : E :=
  let i := e.1.val.1
  let j := e.1.val.2
  let π := e.2
  B (idxA0 hd j) + B (idxB1 hd j) +
    permQ_A00 π • B (idxA0 hd i) + permQ_A01 π • B (idxA1 hd i) +
    permQ_A10 π • B (idxB0 hd i) + permQ_A11 π • B (idxB1 hd i) +
    ancVec (by omega) B (permQ_b0 π • w1Vec + permQ_b1 π • w2Vec)

lemma repr_ge4_single {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E)
    (a k : Fin d) (v : V) (hk : 4 ≤ k.val) :
    B.repr (B a + ancVec hd B v) k = if a = k then 1 else 0 := by
  rw [map_add, Finsupp.add_apply, repr_basis_eq, repr_ancVec, dif_neg (by omega), add_zero]

lemma repr_lt4_single {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E)
    (a : Fin d) (ha : 4 ≤ a.val) (v : V) (r : Fin 4) :
    B.repr (B a + ancVec hd B v) ⟨r.val, by omega⟩ = v r := by
  rw [map_add, Finsupp.add_apply, repr_basis_eq, repr_ancVec, dif_pos r.isLt]
  have hne : a ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  simp [hne]

lemma repr_ge4_pair {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E)
    (a b k : Fin d) (hab : a ≠ b) (v : V) (hk : 4 ≤ k.val) :
    B.repr (B a + B b + ancVec hd B v) k = if a = k ∨ b = k then 1 else 0 := by
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, repr_basis_eq, repr_basis_eq,
    repr_ancVec, dif_neg (by omega), add_zero]
  by_cases ha : a = k
  · subst ha; simp [Ne.symm hab]
  · by_cases hb : b = k
    · subst hb; simp [ha]
    · simp [ha, hb]

lemma repr_lt4_pair {d : ℕ} (hd : 4 ≤ d) (B : Module.Basis (Fin d) F E)
    (a b : Fin d) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (v : V) (r : Fin 4) :
    B.repr (B a + B b + ancVec hd B v) ⟨r.val, by omega⟩ = v r := by
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, repr_basis_eq, repr_basis_eq,
    repr_ancVec, dif_pos r.isLt]
  have h1 : a ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have h2 : b ≠ ⟨r.val, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  simp [h1, h2]

lemma cRaw_props {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E) :
    (cRaw hd B).card = 10 + 20 * n + 4 * (d - (4 + 4 * n)) ∧
    (0 : E) ∉ cRaw hd B ∧
    Function.Injective (unaryRaw hd B) ∧
    Function.Injective (edgeRaw hd B) ∧
    (∀ p, unaryRaw hd B p ≠ 0 ∧ unaryRaw hd B p ∉ cRaw hd B) ∧
    (∀ e, edgeRaw hd B e ≠ 0 ∧ edgeRaw hd B e ∉ cRaw hd B ∧ ∀ p, edgeRaw hd B e ≠ unaryRaw hd B p) := by
  have hd4 : 4 ≤ d := by omega
  let S_anc : Finset E := (Finset.univ.filter (fun v : V => qForm v = 1)).image (ancVec hd4 B)
  let S_a0 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxA0 hd p.1) + ancVec hd4 B (s1Shifts p.2))
  let S_b0 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxB0 hd p.1) + ancVec hd4 B (s2Shifts p.2))
  let S_ab0 : Finset E := (Finset.univ : Finset (Fin n × Fin 2)).image
    (fun p => B (idxA0 hd p.1) + B (idxB0 hd p.1) + ancVec hd4 B (s12Shifts p.2))
  let S_a1 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxA1 hd p.1) + ancVec hd4 B (s1Shifts p.2))
  let S_b1 : Finset E := (Finset.univ : Finset (Fin n × Fin 4)).image
    (fun p => B (idxB1 hd p.1) + ancVec hd4 B (s2Shifts p.2))
  let S_ab1 : Finset E := (Finset.univ : Finset (Fin n × Fin 2)).image
    (fun p => B (idxA1 hd p.1) + B (idxB1 hd p.1) + ancVec hd4 B (s12Shifts p.2))
  let S_sp : Finset E := (Finset.univ : Finset (Fin (d - (4 + 4 * n)) × Fin 4)).image
    (fun p => B (idxSp hd p.1) + ancVec hd4 B (zShifts p.2))
  let suppGe4 : E → Finset (Fin d) := fun x =>
    Finset.univ.filter (fun k : Fin d => 4 ≤ k.val ∧ B.repr x k ≠ 0)
  have hsupp_anc : ∀ x ∈ S_anc, suppGe4 x = ∅ := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨v, _, rfl⟩
    ext k; simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hk; rw [repr_ancVec, dif_neg (by omega)]; exact not_not.mpr rfl
  have hsupp_single : ∀ (a : Fin d) (ha : 4 ≤ a.val) (v : V), suppGe4 (B a + ancVec hd4 B v) = {a} := by
    intro a ha v; ext k
    simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ⟨hk, hne⟩; rw [repr_ge4_single hd4 B a k v hk] at hne
      by_cases h : a = k; exact h.symm; simp [h] at hne
    · rintro rfl; refine ⟨ha, ?_⟩; rw [repr_ge4_single hd4 B k k v ha]; simp
  have hsupp_pair : ∀ (a b : Fin d) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) (hab : a ≠ b) (v : V),
      suppGe4 (B a + B b + ancVec hd4 B v) = {a, b} := by
    intro a b ha hb hab v; ext k
    simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hk, hne⟩; rw [repr_ge4_pair hd4 B a b k hab v hk] at hne
      by_cases h : a = k ∨ b = k
      · rcases h with rfl | rfl; left; rfl; right; rfl
      · simp [h] at hne
    · rintro (rfl | rfl)
      · refine ⟨ha, ?_⟩; rw [repr_ge4_pair hd4 B k b k hab v ha]; simp
      · refine ⟨hb, ?_⟩; rw [repr_ge4_pair hd4 B a k k hab v hb]; simp
  have hsupp_a0 : ∀ x ∈ S_a0, ∃ i, suppGe4 x = {idxA0 hd i} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_single _ (by simp [idxA0]) _⟩
  have hsupp_b0 : ∀ x ∈ S_b0, ∃ i, suppGe4 x = {idxB0 hd i} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_single _ (by simp [idxB0]; omega) _⟩
  have hsupp_ab0 : ∀ x ∈ S_ab0, ∃ i, suppGe4 x = {idxA0 hd i, idxB0 hd i} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_pair _ _ (by simp [idxA0]) (by simp [idxB0]; omega) (by intro h; have := congrArg Fin.val h; simp [idxA0, idxB0] at this) _⟩
  have hsupp_a1 : ∀ x ∈ S_a1, ∃ i, suppGe4 x = {idxA1 hd i} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_single _ (by simp [idxA1]; omega) _⟩
  have hsupp_b1 : ∀ x ∈ S_b1, ∃ i, suppGe4 x = {idxB1 hd i} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_single _ (by simp [idxB1]; omega) _⟩
  have hsupp_ab1 : ∀ x ∈ S_ab1, ∃ i, suppGe4 x = {idxA1 hd i, idxB1 hd i} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_pair _ _ (by simp [idxA1]; omega) (by simp [idxB1]; omega) (by intro h; have := congrArg Fin.val h; simp [idxA1, idxB1] at this) _⟩
  have hsupp_sp : ∀ x ∈ S_sp, ∃ s, suppGe4 x = {idxSp hd s} := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
    exact ⟨p.1, hsupp_single _ (by simp [idxSp]; omega) _⟩
  have hsupp_unary : ∀ p, suppGe4 (unaryRaw hd B p) = {idxA0 hd p.1, idxB1 hd p.1} := by
    intro p; exact hsupp_pair _ _ (by simp [idxA0]) (by simp [idxB1]; omega)
      (by intro h; have := congrArg Fin.val h; simp [idxA0, idxB1] at this) _

  have hcard_anc : S_anc.card = 10 := by
    rw [Finset.card_image_of_injective _ (ancVec_inj hd4 B), card_qForm_one]
  have hinj_single : ∀ {α β : Type} (idx : α → Fin d) (hidx_ge : ∀ a, 4 ≤ (idx a).val)
      (hidx_inj : Function.Injective idx) (sh : β → V) (hsh : Function.Injective sh),
      Function.Injective (fun p : α × β => B (idx p.1) + ancVec hd4 B (sh p.2)) := by
    intro α β idx hidx_ge hidx_inj sh hsh p₁ p₂ heq
    have hs := congrArg suppGe4 heq
    rw [hsupp_single _ (hidx_ge p₁.1), hsupp_single _ (hidx_ge p₂.1)] at hs
    have h1 : p₁.1 = p₂.1 := hidx_inj (Finset.singleton_injective hs)
    have h2 : sh p₁.2 = sh p₂.2 := by
      ext r
      have hr := congrArg (fun x => B.repr x ⟨r.val, by omega⟩) heq
      rw [repr_lt4_single hd4 B _ (hidx_ge p₁.1), repr_lt4_single hd4 B _ (hidx_ge p₂.1)] at hr
      exact hr
    exact Prod.ext h1 (hsh h2)
  have hinj_pair : ∀ {α β : Type} (idx1 idx2 : α → Fin d)
      (h1 : ∀ a, 4 ≤ (idx1 a).val) (h2 : ∀ a, 4 ≤ (idx2 a).val)
      (hne : ∀ a, idx1 a ≠ idx2 a)
      (hrec : ∀ a₁ a₂, ({idx1 a₁, idx2 a₁} : Finset (Fin d)) = {idx1 a₂, idx2 a₂} → a₁ = a₂)
      (sh : β → V) (hsh : Function.Injective sh),
      Function.Injective (fun p : α × β => B (idx1 p.1) + B (idx2 p.1) + ancVec hd4 B (sh p.2)) := by
    intro α β idx1 idx2 h1 h2 hne hrec sh hsh p₁ p₂ heq
    have hs := congrArg suppGe4 heq
    rw [hsupp_pair _ _ (h1 p₁.1) (h2 p₁.1) (hne p₁.1), hsupp_pair _ _ (h1 p₂.1) (h2 p₂.1) (hne p₂.1)] at hs
    have ha : p₁.1 = p₂.1 := hrec p₁.1 p₂.1 hs
    have hb : sh p₁.2 = sh p₂.2 := by
      ext r
      have hr := congrArg (fun x => B.repr x ⟨r.val, by omega⟩) heq
      rw [repr_lt4_pair hd4 B _ _ (h1 p₁.1) (h2 p₁.1), repr_lt4_pair hd4 B _ _ (h1 p₂.1) (h2 p₂.1)] at hr
      exact hr
    exact Prod.ext ha (hsh hb)
  have hcard_a0 : S_a0.card = 4 * n := by
    rw [Finset.card_image_of_injective _ (hinj_single (idxA0 hd) (fun _ => by simp [idxA0])
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [idxA0] at this; omega))
      s1Shifts s1Shifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_b0 : S_b0.card = 4 * n := by
    rw [Finset.card_image_of_injective _ (hinj_single (idxB0 hd) (fun _ => by simp [idxB0]; omega)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [idxB0] at this; omega))
      s2Shifts s2Shifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_a1 : S_a1.card = 4 * n := by
    rw [Finset.card_image_of_injective _ (hinj_single (idxA1 hd) (fun _ => by simp [idxA1]; omega)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [idxA1] at this; omega))
      s1Shifts s1Shifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_b1 : S_b1.card = 4 * n := by
    rw [Finset.card_image_of_injective _ (hinj_single (idxB1 hd) (fun _ => by simp [idxB1]; omega)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [idxB1] at this; omega))
      s2Shifts s2Shifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_ab0 : S_ab0.card = 2 * n := by
    rw [Finset.card_image_of_injective _ (hinj_pair (idxA0 hd) (idxB0 hd)
      (fun _ => by simp [idxA0]) (fun _ => by simp [idxB0]; omega)
      (fun _ h => by have := congrArg Fin.val h; simp [idxA0, idxB0] at this)
      (fun a₁ a₂ h => by
        have hm : idxA0 hd a₁ ∈ ({idxA0 hd a₂, idxB0 hd a₂} : Finset (Fin d)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm <;> (have := congrArg Fin.val hm; simp [idxA0, idxB0] at this; ext; omega))
      s12Shifts s12Shifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_ab1 : S_ab1.card = 2 * n := by
    rw [Finset.card_image_of_injective _ (hinj_pair (idxA1 hd) (idxB1 hd)
      (fun _ => by simp [idxA1]; omega) (fun _ => by simp [idxB1]; omega)
      (fun _ h => by have := congrArg Fin.val h; simp [idxA1, idxB1] at this)
      (fun a₁ a₂ h => by
        have hm : idxA1 hd a₁ ∈ ({idxA1 hd a₂, idxB1 hd a₂} : Finset (Fin d)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm <;> (have := congrArg Fin.val hm; simp [idxA1, idxB1] at this; ext; omega))
      s12Shifts s12Shifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hcard_sp : S_sp.card = 4 * (d - (4 + 4 * n)) := by
    rw [Finset.card_image_of_injective _ (hinj_single (idxSp hd) (fun _ => by simp [idxSp]; omega)
      (fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [idxSp] at this; omega))
      zShifts zShifts_inj), Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring

  have hcls : ∀ x ∈ cRaw hd B,
      suppGe4 x = ∅ ∨
      (∃ i, suppGe4 x = {idxA0 hd i}) ∨ (∃ i, suppGe4 x = {idxB0 hd i}) ∨
      (∃ i, suppGe4 x = {idxA0 hd i, idxB0 hd i}) ∨
      (∃ i, suppGe4 x = {idxA1 hd i}) ∨ (∃ i, suppGe4 x = {idxB1 hd i}) ∨
      (∃ i, suppGe4 x = {idxA1 hd i, idxB1 hd i}) ∨
      (∃ s, suppGe4 x = {idxSp hd s}) := by
    intro x hx
    simp only [cRaw, Finset.mem_union] at hx
    rcases hx with ((((((h | h) | h) | h) | h) | h) | h) | h
    · exact Or.inl (hsupp_anc x h)
    · exact Or.inr (Or.inl (hsupp_a0 x h))
    · exact Or.inr (Or.inr (Or.inl (hsupp_b0 x h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hsupp_ab0 x h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsupp_a1 x h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsupp_b1 x h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hsupp_ab1 x h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hsupp_sp x h)))))))

  have hdisj_supp : ∀ (A C : Finset E),
      (∀ x ∈ A, ∀ y ∈ C, suppGe4 x ≠ suppGe4 y) → Disjoint A C := by
    intro A C h; rw [Finset.disjoint_left]; intro x hxA hxC; exact h x hxA x hxC rfl
  have hne_pair_sing : ∀ {a b c : Fin d}, a ≠ b → ({a, b} : Finset (Fin d)) ≠ {c} := by
    intro a b c hab h
    have ha : a ∈ ({c} : Finset (Fin d)) := h ▸ Finset.mem_insert_self a {b}
    have hb : b ∈ ({c} : Finset (Fin d)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    rw [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
  have hne_sing : ∀ {a b : Fin d}, a.val ≠ b.val → ({a} : Finset (Fin d)) ≠ {b} := by
    intro a b h heq; exact h (congrArg Fin.val (Finset.singleton_injective heq))
  have hne_empty_sing : ∀ {a : Fin d}, (∅ : Finset (Fin d)) ≠ {a} := by
    intro a h; exact Finset.notMem_empty a (h ▸ Finset.mem_singleton_self a)
  have hne_empty_pair : ∀ {a b : Fin d}, (∅ : Finset (Fin d)) ≠ {a, b} := by
    intro a b h; exact Finset.notMem_empty a (h ▸ Finset.mem_insert_self a {b})
  have hcard_cRaw : (cRaw hd B).card = 10 + 20 * n + 4 * (d - (4 + 4 * n)) := by
    change (S_anc ∪ S_a0 ∪ S_b0 ∪ S_ab0 ∪ S_a1 ∪ S_b1 ∪ S_ab1 ∪ S_sp).card = _
    have hd1 : Disjoint S_anc S_a0 := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨i, hi⟩ := hsupp_a0 y hy; rw [hsupp_anc x hx, hi]; exact hne_empty_sing
    have hd2 : Disjoint (S_anc ∪ S_a0) S_b0 := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨j, hj⟩ := hsupp_b0 y hy; rw [hj]
      rcases Finset.mem_union.mp hx with hx | hx
      · rw [hsupp_anc x hx]; exact hne_empty_sing
      · obtain ⟨i, hi⟩ := hsupp_a0 x hx; rw [hi]; exact hne_sing (by simp [idxA0, idxB0]; omega)
    have hd3 : Disjoint (S_anc ∪ S_a0 ∪ S_b0) S_ab0 := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨j, hj⟩ := hsupp_ab0 y hy; rw [hj]
      have hab : idxA0 hd j ≠ idxB0 hd j := fun h => by have := congrArg Fin.val h; simp [idxA0, idxB0] at this
      simp only [Finset.mem_union] at hx
      rcases hx with (hx | hx) | hx
      · rw [hsupp_anc x hx]; exact hne_empty_pair
      · obtain ⟨i, hi⟩ := hsupp_a0 x hx; rw [hi]; exact (hne_pair_sing hab).symm
      · obtain ⟨i, hi⟩ := hsupp_b0 x hx; rw [hi]; exact (hne_pair_sing hab).symm
    have hd4' : Disjoint (S_anc ∪ S_a0 ∪ S_b0 ∪ S_ab0) S_a1 := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨j, hj⟩ := hsupp_a1 y hy; rw [hj]
      simp only [Finset.mem_union] at hx
      rcases hx with ((hx | hx) | hx) | hx
      · rw [hsupp_anc x hx]; exact hne_empty_sing
      · obtain ⟨i, hi⟩ := hsupp_a0 x hx; rw [hi]; exact hne_sing (by simp [idxA0, idxA1]; omega)
      · obtain ⟨i, hi⟩ := hsupp_b0 x hx; rw [hi]; exact hne_sing (by simp [idxB0, idxA1]; omega)
      · obtain ⟨i, hi⟩ := hsupp_ab0 x hx; rw [hi]
        exact hne_pair_sing (fun h => by have := congrArg Fin.val h; simp [idxA0, idxB0] at this)
    have hd5 : Disjoint (S_anc ∪ S_a0 ∪ S_b0 ∪ S_ab0 ∪ S_a1) S_b1 := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨j, hj⟩ := hsupp_b1 y hy; rw [hj]
      simp only [Finset.mem_union] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · rw [hsupp_anc x hx]; exact hne_empty_sing
      · obtain ⟨i, hi⟩ := hsupp_a0 x hx; rw [hi]; exact hne_sing (by simp [idxA0, idxB1]; omega)
      · obtain ⟨i, hi⟩ := hsupp_b0 x hx; rw [hi]; exact hne_sing (by simp [idxB0, idxB1]; omega)
      · obtain ⟨i, hi⟩ := hsupp_ab0 x hx; rw [hi]
        exact hne_pair_sing (fun h => by have := congrArg Fin.val h; simp [idxA0, idxB0] at this)
      · obtain ⟨i, hi⟩ := hsupp_a1 x hx; rw [hi]; exact hne_sing (by simp [idxA1, idxB1]; omega)
    have hd6 : Disjoint (S_anc ∪ S_a0 ∪ S_b0 ∪ S_ab0 ∪ S_a1 ∪ S_b1) S_ab1 := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨j, hj⟩ := hsupp_ab1 y hy; rw [hj]
      have hab : idxA1 hd j ≠ idxB1 hd j := fun h => by have := congrArg Fin.val h; simp [idxA1, idxB1] at this
      simp only [Finset.mem_union] at hx
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · rw [hsupp_anc x hx]; exact hne_empty_pair
      · obtain ⟨i, hi⟩ := hsupp_a0 x hx; rw [hi]; exact (hne_pair_sing hab).symm
      · obtain ⟨i, hi⟩ := hsupp_b0 x hx; rw [hi]; exact (hne_pair_sing hab).symm
      · obtain ⟨i, hi⟩ := hsupp_ab0 x hx; rw [hi]
        intro heq
        have hm : idxA0 hd i ∈ ({idxA1 hd j, idxB1 hd j} : Finset (Fin d)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm <;> (have := congrArg Fin.val hm; simp [idxA0, idxA1, idxB1] at this; omega)
      · obtain ⟨i, hi⟩ := hsupp_a1 x hx; rw [hi]; exact (hne_pair_sing hab).symm
      · obtain ⟨i, hi⟩ := hsupp_b1 x hx; rw [hi]; exact (hne_pair_sing hab).symm
    have hd7 : Disjoint (S_anc ∪ S_a0 ∪ S_b0 ∪ S_ab0 ∪ S_a1 ∪ S_b1 ∪ S_ab1) S_sp := hdisj_supp _ _ fun x hx y hy => by
      obtain ⟨s, hs⟩ := hsupp_sp y hy; rw [hs]
      simp only [Finset.mem_union] at hx
      rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
      · rw [hsupp_anc x hx]; exact hne_empty_sing
      · obtain ⟨i, hi⟩ := hsupp_a0 x hx; rw [hi]; exact hne_sing (by simp [idxA0, idxSp]; omega)
      · obtain ⟨i, hi⟩ := hsupp_b0 x hx; rw [hi]; exact hne_sing (by simp [idxB0, idxSp]; omega)
      · obtain ⟨i, hi⟩ := hsupp_ab0 x hx; rw [hi]
        exact hne_pair_sing (fun h => by have := congrArg Fin.val h; simp [idxA0, idxB0] at this)
      · obtain ⟨i, hi⟩ := hsupp_a1 x hx; rw [hi]; exact hne_sing (by simp [idxA1, idxSp]; omega)
      · obtain ⟨i, hi⟩ := hsupp_b1 x hx; rw [hi]; exact hne_sing (by simp [idxB1, idxSp]; omega)
      · obtain ⟨i, hi⟩ := hsupp_ab1 x hx; rw [hi]
        exact hne_pair_sing (fun h => by have := congrArg Fin.val h; simp [idxA1, idxB1] at this)
    rw [Finset.card_union_of_disjoint hd7, Finset.card_union_of_disjoint hd6,
        Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4',
        Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1,
        hcard_anc, hcard_a0, hcard_b0, hcard_ab0, hcard_a1, hcard_b1, hcard_ab1, hcard_sp]
    omega
  have h0_not_c : (0 : E) ∉ cRaw hd B := by
    intro h0
    have hsupp0 : suppGe4 0 = ∅ := by ext k; simp [suppGe4]
    simp only [cRaw, Finset.mem_union] at h0
    rcases h0 with ((((((h | h) | h) | h) | h) | h) | h) | h
    · rcases Finset.mem_image.mp h with ⟨v, hv, hv0⟩
      have hv_eq : v = 0 := ancVec_inj hd4 B (hv0.trans (by simp [ancVec]))
      have hq := (Finset.mem_filter.mp hv).2
      rw [hv_eq, qForm_zero] at hq; exact zero_ne_one hq
    · obtain ⟨i, hi⟩ := hsupp_a0 0 h; exact hne_empty_sing (hsupp0.symm.trans hi)
    · obtain ⟨i, hi⟩ := hsupp_b0 0 h; exact hne_empty_sing (hsupp0.symm.trans hi)
    · obtain ⟨i, hi⟩ := hsupp_ab0 0 h; exact hne_empty_pair (hsupp0.symm.trans hi)
    · obtain ⟨i, hi⟩ := hsupp_a1 0 h; exact hne_empty_sing (hsupp0.symm.trans hi)
    · obtain ⟨i, hi⟩ := hsupp_b1 0 h; exact hne_empty_sing (hsupp0.symm.trans hi)
    · obtain ⟨i, hi⟩ := hsupp_ab1 0 h; exact hne_empty_pair (hsupp0.symm.trans hi)
    · obtain ⟨s, hs⟩ := hsupp_sp 0 h; exact hne_empty_sing (hsupp0.symm.trans hs)
  have hunary_inj : Function.Injective (unaryRaw hd B) :=
    hinj_pair (idxA0 hd) (idxB1 hd) (fun _ => by simp [idxA0]) (fun _ => by simp [idxB1]; omega)
      (fun _ h => by have := congrArg Fin.val h; simp [idxA0, idxB1] at this)
      (fun a₁ a₂ h => by
        have hm : idxA0 hd a₁ ∈ ({idxA0 hd a₂, idxB1 hd a₂} : Finset (Fin d)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm <;> (have := congrArg Fin.val hm; simp [idxA0, idxB1] at this; ext; omega))
      (fun r : QCol => r.1 • w1Vec + r.2 • w2Vec) color_plane_inj
  have hunary_ne0_notC : ∀ p, unaryRaw hd B p ≠ 0 ∧ unaryRaw hd B p ∉ cRaw hd B := by
    intro p
    have hsu := hsupp_unary p
    have hab : idxA0 hd p.1 ≠ idxB1 hd p.1 := fun h => by have := congrArg Fin.val h; simp [idxA0, idxB1] at this
    refine ⟨fun h0 => ?_, fun hC => ?_⟩
    · have : suppGe4 0 = ∅ := by ext k; simp [suppGe4]
      rw [h0, this] at hsu; exact hne_empty_pair hsu
    · rcases hcls _ hC with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨s, h⟩
      · exact hne_empty_pair (h.symm.trans hsu)
      · exact hne_pair_sing hab (hsu.symm.trans h)
      · exact hne_pair_sing hab (hsu.symm.trans h)
      · have hm : idxB1 hd p.1 ∈ ({idxA0 hd i, idxB0 hd i} : Finset (Fin d)) := by
          rw [← h, hsu]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm <;> (have := congrArg Fin.val hm; simp [idxA0, idxB0, idxB1] at this; omega)
      · exact hne_pair_sing hab (hsu.symm.trans h)
      · exact hne_pair_sing hab (hsu.symm.trans h)
      · have hm : idxA0 hd p.1 ∈ ({idxA1 hd i, idxB1 hd i} : Finset (Fin d)) := by
          rw [← h, hsu]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hm | hm <;> (have := congrArg Fin.val hm; simp [idxA0, idxA1, idxB1] at this; omega)
      · exact hne_pair_sing hab (hsu.symm.trans h)

  have hedge_repr : ∀ (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm QCol) (k : Fin d),
      B.repr (edgeRaw hd B e) k =
        (if idxA0 hd e.1.val.2 = k then 1 else 0) +
        (if idxB1 hd e.1.val.2 = k then 1 else 0) +
        (if idxA0 hd e.1.val.1 = k then permQ_A00 e.2 else 0) +
        (if idxA1 hd e.1.val.1 = k then permQ_A01 e.2 else 0) +
        (if idxB0 hd e.1.val.1 = k then permQ_A10 e.2 else 0) +
        (if idxB1 hd e.1.val.1 = k then permQ_A11 e.2 else 0) +
        (if h : k.val < 4 then (permQ_b0 e.2 • w1Vec + permQ_b1 e.2 • w2Vec) ⟨k.val, h⟩ else 0) := by
    intro e k
    simp only [edgeRaw, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      repr_basis_eq, repr_ancVec, mul_ite, mul_one, mul_zero]
  have hedge_supp_card : ∀ e, 4 ≤ (suppGe4 (edgeRaw hd B e)).card := by
    intro ⟨⟨⟨i, j⟩, hij⟩, π⟩
    have hdet := permQ_det π
    have hcol0 : permQ_A00 π ≠ 0 ∨ permQ_A10 π ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
    have hcol1 : permQ_A01 π ≠ 0 ∨ permQ_A11 π ≠ 0 := by
      by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
    let k1 : Fin d := if permQ_A00 π ≠ 0 then idxA0 hd i else idxB0 hd i
    let k2 : Fin d := if permQ_A01 π ≠ 0 then idxA1 hd i else idxB1 hd i
    let k3 : Fin d := idxA0 hd j
    let k4 : Fin d := idxB1 hd j
    have hij_val : i.val < j.val := hij
    have hk_sub : ({k1, k2, k3, k4} : Finset (Fin d)) ⊆ suppGe4 (edgeRaw hd B (⟨(i, j), hij⟩, π)) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and]
      have hne_fin : ∀ {a b : Fin d}, a.val ≠ b.val → a ≠ b := fun h h' => h (congrArg Fin.val h')
      rcases hk with rfl | rfl | rfl | rfl
      · dsimp only [k1]; split_ifs with h0
        · refine ⟨by simp [idxA0], ?_⟩; rw [hedge_repr]
          rw [if_neg (hne_fin (by simp [idxA0] <;> omega)), if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)),
              if_pos rfl, if_neg (hne_fin (by simp [idxA0, idxA1] <;> omega)),
              if_neg (hne_fin (by simp [idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)),
              dif_neg (by simp [idxA0])]
          simpa using h0
        · have h1 : permQ_A10 π ≠ 0 := hcol0.resolve_left h0
          refine ⟨by simp [idxB0] <;> omega, ?_⟩; rw [hedge_repr]
          rw [if_neg (hne_fin (by simp [idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [idxB0, idxB1] <;> omega)),
              if_neg (hne_fin (by simp [idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [idxA1, idxB0] <;> omega)),
              if_pos rfl, if_neg (hne_fin (by simp [idxB0, idxB1] <;> omega)),
              dif_neg (by simp [idxB0] <;> omega)]
          simpa using h1
      · dsimp only [k2]; split_ifs with h0
        · refine ⟨by simp [idxA1] <;> omega, ?_⟩; rw [hedge_repr]
          rw [if_neg (hne_fin (by simp [idxA0, idxA1] <;> omega)), if_neg (hne_fin (by simp [idxA1, idxB1] <;> omega)),
              if_neg (hne_fin (by simp [idxA0, idxA1] <;> omega)), if_pos rfl,
              if_neg (hne_fin (by simp [idxB0, idxA1] <;> omega)), if_neg (hne_fin (by simp [idxB1, idxA1] <;> omega)),
              dif_neg (by simp [idxA1] <;> omega)]
          simpa using h0
        · have h1 : permQ_A11 π ≠ 0 := hcol1.resolve_left h0
          refine ⟨by simp [idxB1] <;> omega, ?_⟩; rw [hedge_repr]
          rw [if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)), if_neg (hne_fin (by simp [idxB1] <;> omega)),
              if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)), if_neg (hne_fin (by simp [idxA1, idxB1] <;> omega)),
              if_neg (hne_fin (by simp [idxB0, idxB1] <;> omega)), if_pos rfl,
              dif_neg (by simp [idxB1] <;> omega)]
          simpa using h1
      · refine ⟨by simp [k3, idxA0], ?_⟩; rw [hedge_repr]
        rw [if_pos rfl, if_neg (hne_fin (by simp [k3, idxA0, idxB1] <;> omega)),
            if_neg (hne_fin (by simp [k3, idxA0] <;> omega)), if_neg (hne_fin (by simp [k3, idxA0, idxA1] <;> omega)),
            if_neg (hne_fin (by simp [k3, idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [k3, idxA0, idxB1] <;> omega)),
            dif_neg (by simp [k3, idxA0])]
        simp
      · refine ⟨by simp [k4, idxB1] <;> omega, ?_⟩; rw [hedge_repr]
        rw [if_neg (hne_fin (by simp [k4, idxA0, idxB1] <;> omega)), if_pos rfl,
            if_neg (hne_fin (by simp [k4, idxA0, idxB1] <;> omega)), if_neg (hne_fin (by simp [k4, idxA1, idxB1] <;> omega)),
            if_neg (hne_fin (by simp [k4, idxB0, idxB1] <;> omega)), if_neg (hne_fin (by simp [k4, idxB1] <;> omega)),
            dif_neg (by simp [k4, idxB1] <;> omega)]
        simp
    have hcard4 : ({k1, k2, k3, k4} : Finset (Fin d)).card = 4 := by
      have h12 : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp only [k1, k2] at this; split_ifs at this <;> simp [idxA0, idxB0, idxA1, idxB1] at this <;> omega
      have h13 : k1 ≠ k3 := by intro h; have := congrArg Fin.val h; dsimp only [k1, k3] at this; split_ifs at this <;> simp [idxA0, idxB0] at this <;> omega
      have h14 : k1 ≠ k4 := by intro h; have := congrArg Fin.val h; dsimp only [k1, k4] at this; split_ifs at this <;> simp [idxA0, idxB0, idxB1] at this <;> omega
      have h23 : k2 ≠ k3 := by intro h; have := congrArg Fin.val h; dsimp only [k2, k3] at this; split_ifs at this <;> simp [idxA0, idxA1, idxB1] at this <;> omega
      have h24 : k2 ≠ k4 := by intro h; have := congrArg Fin.val h; dsimp only [k2, k4] at this; split_ifs at this <;> simp [idxA1, idxB1] at this <;> omega
      have h34 : k3 ≠ k4 := by intro h; have := congrArg Fin.val h; simp [k3, k4, idxA0, idxB1] at this
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    exact hcard4 ▸ Finset.card_le_card hk_sub
  have hedge_inj : Function.Injective (edgeRaw hd B) := by
    rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, π₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, π₂⟩ heq
    have hij1' : i₁.val < j₁.val := hij₁
    have hij2' : i₂.val < j₂.val := hij₂

    have hj_mem : ∀ (i j : Fin n) (hij : i < j) (π : Equiv.Perm QCol) (k : Fin d),
        k ∈ suppGe4 (edgeRaw hd B (⟨(i, j), hij⟩, π)) → k.val ≤ 4 + 4 * j.val + 3 := by
      intro i j hij π k hk
      have hne := (Finset.mem_filter.mp hk).2.2
      rw [hedge_repr] at hne
      by_contra hgt; push Not at hgt
      have : i.val < j.val := hij
      simp [idxA0, idxB0, idxA1, idxB1, Fin.ext_iff, show ¬(k.val < 4) by omega,
        show 4 + 4 * j.val ≠ k.val by omega, show 4 + 4 * j.val + 3 ≠ k.val by omega,
        show 4 + 4 * i.val ≠ k.val by omega, show 4 + 4 * i.val + 2 ≠ k.val by omega,
        show 4 + 4 * i.val + 1 ≠ k.val by omega, show 4 + 4 * i.val + 3 ≠ k.val by omega] at hne
    have hne_fin : ∀ {a b : Fin d}, a.val ≠ b.val → a ≠ b := fun h h' => h (congrArg Fin.val h')
    have hj_in : ∀ (i j : Fin n) (hij : i < j) (π : Equiv.Perm QCol),
        idxB1 hd j ∈ suppGe4 (edgeRaw hd B (⟨(i, j), hij⟩, π)) := by
      intro i j hij π
      have : i.val < j.val := hij
      simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [idxB1] <;> omega, ?_⟩; rw [hedge_repr]
      rw [if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)), if_pos rfl,
          if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)), if_neg (hne_fin (by simp [idxA1, idxB1] <;> omega)),
          if_neg (hne_fin (by simp [idxB0, idxB1] <;> omega)), if_neg (hne_fin (by simp [idxB1] <;> omega)),
          dif_neg (by simp [idxB1] <;> omega)]
      simp
    have hj1_le := hj_mem i₂ j₂ hij₂ π₂ (idxB1 hd j₁) (heq ▸ hj_in i₁ j₁ hij₁ π₁)
    have hj2_le := hj_mem i₁ j₁ hij₁ π₁ (idxB1 hd j₂) (heq.symm ▸ hj_in i₂ j₂ hij₂ π₂)
    simp only [idxB1] at hj1_le hj2_le
    have hj_eq : j₁ = j₂ := Fin.ext (by omega)
    subst hj_eq

    have hi_mem : ∀ (i j : Fin n) (hij : i < j) (π : Equiv.Perm QCol) (k : Fin d),
        k ∈ suppGe4 (edgeRaw hd B (⟨(i, j), hij⟩, π)) → 4 + 4 * i.val ≤ k.val := by
      intro i j hij π k hk
      have hk4 : 4 ≤ k.val := (Finset.mem_filter.mp hk).2.1
      have hne := (Finset.mem_filter.mp hk).2.2
      rw [hedge_repr] at hne
      by_contra hlt; push Not at hlt
      have : i.val < j.val := hij
      rw [if_neg (hne_fin (by simp [idxA0]; omega)), if_neg (hne_fin (by simp [idxB1]; omega)),
          if_neg (hne_fin (by simp [idxA0]; omega)), if_neg (hne_fin (by simp [idxA1]; omega)),
          if_neg (hne_fin (by simp [idxB0]; omega)), if_neg (hne_fin (by simp [idxB1]; omega)),
          dif_neg (by omega)] at hne
      simp at hne
    have hi_in : ∀ (i j : Fin n) (hij : i < j) (π : Equiv.Perm QCol),
        ∃ k ∈ suppGe4 (edgeRaw hd B (⟨(i, j), hij⟩, π)), k.val ≤ 4 + 4 * i.val + 3 := by
      intro i j hij π
      have hdet := permQ_det π
      have hcol0 : permQ_A00 π ≠ 0 ∨ permQ_A10 π ≠ 0 := by
        by_contra h; push Not at h; rw [h.1, h.2] at hdet; simp at hdet
      have : i.val < j.val := hij
      rcases hcol0 with h0 | h1
      · refine ⟨idxA0 hd i, ?_, by simp [idxA0]⟩
        simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [idxA0], ?_⟩; rw [hedge_repr]
        rw [if_neg (hne_fin (by simp [idxA0] <;> omega)), if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)),
            if_pos rfl, if_neg (hne_fin (by simp [idxA0, idxA1] <;> omega)),
            if_neg (hne_fin (by simp [idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [idxA0, idxB1] <;> omega)),
            dif_neg (by simp [idxA0])]
        simpa using h0
      · refine ⟨idxB0 hd i, ?_, by simp [idxB0]⟩
        simp only [suppGe4, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by simp [idxB0] <;> omega, ?_⟩; rw [hedge_repr]
        rw [if_neg (hne_fin (by simp [idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [idxB0, idxB1] <;> omega)),
            if_neg (hne_fin (by simp [idxA0, idxB0] <;> omega)), if_neg (hne_fin (by simp [idxA1, idxB0] <;> omega)),
            if_pos rfl, if_neg (hne_fin (by simp [idxB0, idxB1] <;> omega)),
            dif_neg (by simp [idxB0] <;> omega)]
        simpa using h1
    obtain ⟨k1, hk1_in, hk1_le⟩ := hi_in i₁ j₁ hij₁ π₁
    obtain ⟨k2, hk2_in, hk2_le⟩ := hi_in i₂ j₁ hij₂ π₂
    have hi2_le := hi_mem i₂ j₁ hij₂ π₂ k1 (heq ▸ hk1_in)
    have hi1_le := hi_mem i₁ j₁ hij₁ π₁ k2 (heq.symm ▸ hk2_in)
    have hi_eq : i₁ = i₂ := Fin.ext (by omega)
    subst hi_eq

    have hA00 : permQ_A00 π₁ = permQ_A00 π₂ := by
      have hr := congrArg (fun x => B.repr x (idxA0 hd i₁)) heq
      rw [hedge_repr, hedge_repr] at hr
      simpa [idxA0, idxB0, idxA1, idxB1, Fin.ext_iff, show ¬(4 + 4 * i₁.val < 4) by omega,
        show 4 + 4 * j₁.val ≠ 4 + 4 * i₁.val by omega, show 4 + 4 * j₁.val + 3 ≠ 4 + 4 * i₁.val by omega,
        show 4 + 4 * i₁.val + 2 ≠ 4 + 4 * i₁.val by omega, show 4 + 4 * i₁.val + 1 ≠ 4 + 4 * i₁.val by omega,
        show 4 + 4 * i₁.val + 3 ≠ 4 + 4 * i₁.val by omega] using hr
    have hA01 : permQ_A01 π₁ = permQ_A01 π₂ := by
      have hr := congrArg (fun x => B.repr x (idxA1 hd i₁)) heq
      rw [hedge_repr, hedge_repr] at hr
      simpa [idxA0, idxB0, idxA1, idxB1, Fin.ext_iff, show ¬(4 + 4 * i₁.val + 2 < 4) by omega,
        show 4 + 4 * j₁.val ≠ 4 + 4 * i₁.val + 2 by omega, show 4 + 4 * j₁.val + 3 ≠ 4 + 4 * i₁.val + 2 by omega,
        show 4 + 4 * i₁.val ≠ 4 + 4 * i₁.val + 2 by omega, show 4 + 4 * i₁.val + 1 ≠ 4 + 4 * i₁.val + 2 by omega,
        show 4 + 4 * i₁.val + 3 ≠ 4 + 4 * i₁.val + 2 by omega] using hr
    have hA10 : permQ_A10 π₁ = permQ_A10 π₂ := by
      have hr := congrArg (fun x => B.repr x (idxB0 hd i₁)) heq
      rw [hedge_repr, hedge_repr] at hr
      simpa [idxA0, idxB0, idxA1, idxB1, Fin.ext_iff, show ¬(4 + 4 * i₁.val + 1 < 4) by omega,
        show 4 + 4 * j₁.val ≠ 4 + 4 * i₁.val + 1 by omega, show 4 + 4 * j₁.val + 3 ≠ 4 + 4 * i₁.val + 1 by omega,
        show 4 + 4 * i₁.val ≠ 4 + 4 * i₁.val + 1 by omega, show 4 + 4 * i₁.val + 2 ≠ 4 + 4 * i₁.val + 1 by omega,
        show 4 + 4 * i₁.val + 3 ≠ 4 + 4 * i₁.val + 1 by omega] using hr
    have hA11 : permQ_A11 π₁ = permQ_A11 π₂ := by
      have hr := congrArg (fun x => B.repr x (idxB1 hd i₁)) heq
      rw [hedge_repr, hedge_repr] at hr
      simpa [idxA0, idxB0, idxA1, idxB1, Fin.ext_iff, show ¬(4 + 4 * i₁.val + 3 < 4) by omega,
        show 4 + 4 * j₁.val ≠ 4 + 4 * i₁.val + 3 by omega, show 4 + 4 * j₁.val + 3 ≠ 4 + 4 * i₁.val + 3 by omega,
        show 4 + 4 * i₁.val ≠ 4 + 4 * i₁.val + 3 by omega, show 4 + 4 * i₁.val + 2 ≠ 4 + 4 * i₁.val + 3 by omega,
        show 4 + 4 * i₁.val + 1 ≠ 4 + 4 * i₁.val + 3 by omega] using hr
    have hb_vec : permQ_b0 π₁ • w1Vec + permQ_b1 π₁ • w2Vec = permQ_b0 π₂ • w1Vec + permQ_b1 π₂ • w2Vec := by
      ext r
      have hr := congrArg (fun x => B.repr x ⟨r.val, by omega⟩) heq
      rw [hedge_repr, hedge_repr] at hr
      simpa [idxA0, idxB0, idxA1, idxB1, Fin.ext_iff, r.isLt,
        show 4 + 4 * j₁.val ≠ r.val by omega, show 4 + 4 * j₁.val + 3 ≠ r.val by omega,
        show 4 + 4 * i₁.val ≠ r.val by omega, show 4 + 4 * i₁.val + 2 ≠ r.val by omega,
        show 4 + 4 * i₁.val + 1 ≠ r.val by omega, show 4 + 4 * i₁.val + 3 ≠ r.val by omega] using hr
    have hb_eq : (permQ_b0 π₁, permQ_b1 π₁) = (permQ_b0 π₂, permQ_b1 π₂) := color_plane_inj hb_vec
    have hπ : π₁ = π₂ := permQ_ext_affine π₁ π₂ hA00 hA01 hA10 hA11
      (congrArg Prod.fst hb_eq) (congrArg Prod.snd hb_eq)
    subst hπ; rfl
  have hedge_disj : ∀ e, edgeRaw hd B e ≠ 0 ∧ edgeRaw hd B e ∉ cRaw hd B ∧ ∀ p, edgeRaw hd B e ≠ unaryRaw hd B p := by
    intro e
    have h4 := hedge_supp_card e
    refine ⟨fun h0 => ?_, fun hC => ?_, fun p hp => ?_⟩
    · have : (suppGe4 0).card = 0 := by simp [suppGe4]
      rw [h0, this] at h4; omega
    · have hle2 : (suppGe4 (edgeRaw hd B e)).card ≤ 2 := by
        rcases hcls _ hC with h | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | ⟨s, h⟩
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; exact Finset.card_le_two
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]; exact Finset.card_le_two
        · rw [h]; simp
      omega
    · have hle2 : (suppGe4 (edgeRaw hd B e)).card ≤ 2 := by
        rw [hp, hsupp_unary p]; exact Finset.card_le_two
      omega
  exact ⟨hcard_cRaw, h0_not_c, hunary_inj, hedge_inj, hunary_ne0_notC, hedge_disj⟩

noncomputable def phiStd {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) : E →ₗ[F] V :=
  B.constr F fun k =>
    if h0 : k.val < 4 then Pi.single ⟨k.val, h0⟩ (1 : ZMod 2)
    else if h1 : k.val < 4 + 4 * n then
      let i : Fin n := ⟨(k.val - 4) / 4, by omega⟩
      let r := (k.val - 4) % 4
      if r = 0 then (f i).1 • w1Vec
      else if r = 1 then (f i).1 • w2Vec
      else if r = 2 then (f i).2 • w1Vec
      else (f i).2 • w2Vec
    else 0

lemma phiStd_ancVec {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (v : V) :
    phiStd hd B f (ancVec (by omega) B v) = v := by
  simp only [ancVec, map_sum, map_smul, phiStd, Basis.constr_basis]
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [k.isLt]
  · intro r _ hrk
    simp [r.isLt, Pi.single_eq_of_ne (Ne.symm hrk)]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma phiStd_surj {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) : Function.Surjective (phiStd hd B f) :=
  fun v => ⟨ancVec (by omega) B v, phiStd_ancVec hd B f v⟩

lemma phiStd_idxA0 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (i : Fin n) :
    phiStd hd B f (B (idxA0 hd i)) = (f i).1 • w1Vec := by
  simp only [phiStd, idxA0, Basis.constr_basis]
  rw [dif_neg (by omega), dif_pos (by omega)]
  have h1 : (4 + 4 * i.val - 4) / 4 = i.val := by omega
  have h2 : (4 + 4 * i.val - 4) % 4 = 0 := by omega
  simp [h1, h2]

lemma phiStd_idxB0 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (i : Fin n) :
    phiStd hd B f (B (idxB0 hd i)) = (f i).1 • w2Vec := by
  simp only [phiStd, idxB0, Basis.constr_basis]
  rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega), if_pos (by omega)]
  exact congrArg (fun j : Fin n => (f j).1 • w2Vec) (Fin.ext (by dsimp; omega))

lemma phiStd_idxA1 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (i : Fin n) :
    phiStd hd B f (B (idxA1 hd i)) = (f i).2 • w1Vec := by
  simp only [phiStd, idxA1, Basis.constr_basis]
  rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  exact congrArg (fun j : Fin n => (f j).2 • w1Vec) (Fin.ext (by dsimp; omega))

lemma phiStd_idxB1 {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (i : Fin n) :
    phiStd hd B f (B (idxB1 hd i)) = (f i).2 • w2Vec := by
  simp only [phiStd, idxB1, Basis.constr_basis]
  rw [dif_neg (by omega), dif_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact congrArg (fun j : Fin n => (f j).2 • w2Vec) (Fin.ext (by dsimp; omega))

lemma phiStd_idxSp {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (s : Fin (d - (4 + 4 * n))) :
    phiStd hd B f (B (idxSp hd s)) = 0 := by
  simp only [phiStd, idxSp, Basis.constr_basis]
  rw [dif_neg (by omega), dif_neg (by omega)]

lemma phiStd_sat_cRaw {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (x : E) (hx : x ∈ cRaw hd B) :
    qForm (phiStd hd B f x) = 1 := by
  simp only [cRaw, Finset.mem_union] at hx
  rcases hx with ((((((h | h) | h) | h) | h) | h) | h) | h
  · rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rw [phiStd_ancVec]; exact (Finset.mem_filter.mp hv).2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, phiStd_idxA0, phiStd_ancVec]
    exact ((bitPair_spec _ _).mpr ⟨(f p.1).1, rfl, rfl⟩).1 p.2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, phiStd_idxB0, phiStd_ancVec]
    exact ((bitPair_spec _ _).mpr ⟨(f p.1).1, rfl, rfl⟩).2.1 p.2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, map_add, phiStd_idxA0, phiStd_idxB0, phiStd_ancVec]
    exact ((bitPair_spec _ _).mpr ⟨(f p.1).1, rfl, rfl⟩).2.2 p.2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, phiStd_idxA1, phiStd_ancVec]
    exact ((bitPair_spec _ _).mpr ⟨(f p.1).2, rfl, rfl⟩).1 p.2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, phiStd_idxB1, phiStd_ancVec]
    exact ((bitPair_spec _ _).mpr ⟨(f p.1).2, rfl, rfl⟩).2.1 p.2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, map_add, phiStd_idxA1, phiStd_idxB1, phiStd_ancVec]
    exact ((bitPair_spec _ _).mpr ⟨(f p.1).2, rfl, rfl⟩).2.2 p.2
  · rcases Finset.mem_image.mp h with ⟨p, _, rfl⟩
    rw [map_add, phiStd_idxSp, phiStd_ancVec]
    exact (zShifts_spec 0).mpr rfl p.2

lemma phiStd_unary_iff {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (p : Fin n × QCol) :
    qForm (phiStd hd B f (unaryRaw hd B p)) = 1 ↔ f p.1 ≠ p.2 := by
  simp only [unaryRaw, map_add, phiStd_idxA0, phiStd_idxB1, phiStd_ancVec]
  have heq : (f p.1).1 • w1Vec + (f p.1).2 • w2Vec + (p.2.1 • w1Vec + p.2.2 • w2Vec) =
      ((f p.1).1 + p.2.1) • w1Vec + ((f p.1).2 + p.2.2) • w2Vec := by
    rw [add_smul, add_smul]; abel
  rw [heq, color_plane_spec ((f p.1).1 + p.2.1, (f p.1).2 + p.2.2)]
  constructor
  · intro h hfp; apply h; rw [hfp]; ext <;> exact char2_add_self _
  · intro h h0; apply h
    have h1 : (f p.1).1 + p.2.1 = 0 := congrArg Prod.fst h0
    have h2 : (f p.1).2 + p.2.2 = 0 := congrArg Prod.snd h0
    ext
    · have := congrArg (· + p.2.1) h1; rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
    · have := congrArg (· + p.2.2) h2; rwa [add_assoc, char2_add_self, add_zero, zero_add] at this

lemma phiStd_edge_iff {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (f : Fin n → QCol) (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm QCol) :
    qForm (phiStd hd B f (edgeRaw hd B e)) = 1 ↔ f e.1.val.2 ≠ e.2 (f e.1.val.1) := by
  rcases e with ⟨⟨⟨i, j⟩, hij⟩, π⟩
  simp only [edgeRaw, map_add, map_smul, phiStd_idxA0, phiStd_idxB0, phiStd_idxA1, phiStd_idxB1,
    phiStd_ancVec, smul_smul]
  let c0 := (f j).1 + (permQ_A00 π * (f i).1 + permQ_A01 π * (f i).2 + permQ_b0 π)
  let c1 := (f j).2 + (permQ_A10 π * (f i).1 + permQ_A11 π * (f i).2 + permQ_b1 π)
  have heq : (f j).1 • w1Vec + (f j).2 • w2Vec +
      (permQ_A00 π * (f i).1) • w1Vec + (permQ_A01 π * (f i).2) • w1Vec +
      (permQ_A10 π * (f i).1) • w2Vec + (permQ_A11 π * (f i).2) • w2Vec +
      (permQ_b0 π • w1Vec + permQ_b1 π • w2Vec) = c0 • w1Vec + c1 • w2Vec := by
    simp only [c0, c1, add_smul]; abel
  rw [heq, color_plane_spec (c0, c1), permQ_affine π (f i)]
  constructor
  · intro h hfe; apply h; dsimp only [c0, c1]; rw [hfe]; ext <;> exact char2_add_self _
  · intro h h0; apply h
    have h1 : c0 = 0 := congrArg Prod.fst h0
    have h2 : c1 = 0 := congrArg Prod.snd h0
    ext
    · have := congrArg (· + (permQ_A00 π * (f i).1 + permQ_A01 π * (f i).2 + permQ_b0 π)) h1
      dsimp only [c0] at this
      rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
    · have := congrArg (· + (permQ_A10 π * (f i).1 + permQ_A11 π * (f i).2 + permQ_b1 π)) h2
      dsimp only [c1] at this
      rwa [add_assoc, char2_add_self, add_zero, zero_add] at this

lemma classify_sat_cRaw {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    (φ : E →ₗ[F] V) (hφ : ∀ x ∈ cRaw hd B, qForm (φ x) = 1) :
    ∃ (f : Fin n → QCol) (π : Equiv.Perm (Fin 5)), φ = (permLin π).comp (phiStd hd B f) := by
  have hd4 : 4 ≤ d := by omega
  let ancMap : V →ₗ[F] E :=
    { toFun := ancVec hd4 B
      map_add' := fun u v => by simp [ancVec, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by simp [ancVec, smul_smul, Finset.smul_sum] }
  let M : V →ₗ[F] V := φ.comp ancMap
  have hM_q : ∀ v : V, qForm v = 1 → qForm (M v) = 1 := by
    intro v hv
    apply hφ
    simp only [cRaw, Finset.mem_union]
    left; left; left; left; left; left; left
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hM_iff : ∀ v : V, qForm (M v) = qForm v := fun v =>
    z2_eq _ _ ⟨maximal_zero LinearMap.id M Function.surjective_id hM_q v, hM_q v⟩
  obtain ⟨_, π, hπ⟩ := same_form LinearMap.id M Function.surjective_id hM_iff
  let ψ : E →ₗ[F] V := (permLin π⁻¹).comp φ
  have hψ_q : ∀ x ∈ cRaw hd B, qForm (ψ x) = 1 := fun x hx => by
    change qForm (permLin π⁻¹ (φ x)) = 1
    rw [permLin_qForm]; exact hφ x hx
  have hψ_anc : ∀ v : V, ψ (ancVec hd4 B v) = v := fun v => by
    change permLin π⁻¹ (M v) = v
    rw [hπ v, ← permLin_mul, inv_mul_cancel, permLin_one]; rfl

  have hbit0 : ∀ i : Fin n, ∃ c : ZMod 2,
      ψ (B (idxA0 hd i)) = c • w1Vec ∧ ψ (B (idxB0 hd i)) = c • w2Vec := by
    intro i
    rw [← bitPair_spec]
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · have hmem : B (idxA0 hd i) + ancVec hd4 B (s1Shifts j) ∈ cRaw hd B := by
        simp only [cRaw, Finset.mem_union]
        left; left; left; left; left; left; right
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa [map_add, hψ_anc] using hψ_q _ hmem
    · have hmem : B (idxB0 hd i) + ancVec hd4 B (s2Shifts j) ∈ cRaw hd B := by
        simp only [cRaw, Finset.mem_union]
        left; left; left; left; left; right
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa [map_add, hψ_anc] using hψ_q _ hmem
    · have hmem : B (idxA0 hd i) + B (idxB0 hd i) + ancVec hd4 B (s12Shifts j) ∈ cRaw hd B := by
        simp only [cRaw, Finset.mem_union]
        left; left; left; left; right
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa [map_add, hψ_anc] using hψ_q _ hmem
  have hbit1 : ∀ i : Fin n, ∃ c : ZMod 2,
      ψ (B (idxA1 hd i)) = c • w1Vec ∧ ψ (B (idxB1 hd i)) = c • w2Vec := by
    intro i
    rw [← bitPair_spec]
    refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
    · have hmem : B (idxA1 hd i) + ancVec hd4 B (s1Shifts j) ∈ cRaw hd B := by
        simp only [cRaw, Finset.mem_union]
        left; left; left; right
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa [map_add, hψ_anc] using hψ_q _ hmem
    · have hmem : B (idxB1 hd i) + ancVec hd4 B (s2Shifts j) ∈ cRaw hd B := by
        simp only [cRaw, Finset.mem_union]
        left; left; right
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa [map_add, hψ_anc] using hψ_q _ hmem
    · have hmem : B (idxA1 hd i) + B (idxB1 hd i) + ancVec hd4 B (s12Shifts j) ∈ cRaw hd B := by
        simp only [cRaw, Finset.mem_union]
        left; right
        exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
      simpa [map_add, hψ_anc] using hψ_q _ hmem
  have hsp0 : ∀ s : Fin (d - (4 + 4 * n)), ψ (B (idxSp hd s)) = 0 := by
    intro s
    rw [← zShifts_spec]
    intro j
    have hmem : B (idxSp hd s) + ancVec hd4 B (zShifts j) ∈ cRaw hd B := by
      simp only [cRaw, Finset.mem_union]
      right
      exact Finset.mem_image.mpr ⟨(s, j), Finset.mem_univ _, rfl⟩
    simpa [map_add, hψ_anc] using hψ_q _ hmem
  choose f0 hf0 using hbit0
  choose f1 hf1 using hbit1
  let f : Fin n → QCol := fun i => (f0 i, f1 i)
  have hψ_eq : ψ = phiStd hd B f := by
    apply B.ext
    intro k
    by_cases h0 : k.val < 4
    · have hk : B k = ancVec hd4 B (Pi.single ⟨k.val, h0⟩ 1) := by
        simp only [ancVec]
        rw [Finset.sum_eq_single ⟨k.val, h0⟩]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hk, hψ_anc, phiStd_ancVec]
    · by_cases h1 : k.val < 4 + 4 * n
      · let i : Fin n := ⟨(k.val - 4) / 4, by omega⟩
        have hrem : (k.val - 4) % 4 = 0 ∨ (k.val - 4) % 4 = 1 ∨
            (k.val - 4) % 4 = 2 ∨ (k.val - 4) % 4 = 3 := by omega
        rcases hrem with hr | hr | hr | hr
        · have hk : k = idxA0 hd i := Fin.ext (by simp [idxA0, i]; omega)
          rw [hk, phiStd_idxA0]; exact (hf0 i).1
        · have hk : k = idxB0 hd i := Fin.ext (by simp [idxB0, i]; omega)
          rw [hk, phiStd_idxB0]; exact (hf0 i).2
        · have hk : k = idxA1 hd i := Fin.ext (by simp [idxA1, i]; omega)
          rw [hk, phiStd_idxA1]; exact (hf1 i).1
        · have hk : k = idxB1 hd i := Fin.ext (by simp [idxB1, i]; omega)
          rw [hk, phiStd_idxB1]; exact (hf1 i).2
      · let s : Fin (d - (4 + 4 * n)) := ⟨k.val - (4 + 4 * n), by omega⟩
        have hk : k = idxSp hd s := Fin.ext (by simp [idxSp, s]; omega)
        rw [hk, phiStd_idxSp, hsp0 s]
  refine ⟨f, π, ?_⟩
  apply LinearMap.ext; intro x
  change φ x = permLin π (phiStd hd B f x)
  rw [← hψ_eq]
  change φ x = permLin π (permLin π⁻¹ (φ x))
  rw [← permLin_mul, mul_inv_cancel, permLin_one]

lemma phiStd_orbit_inj {d n : ℕ} (hd : 4 * n + 5 ≤ d) (B : Module.Basis (Fin d) F E)
    {f₁ f₂ : Fin n → QCol} {π₁ π₂ : Equiv.Perm (Fin 5)}
    (h : (permLin π₁).comp (phiStd hd B f₁) = (permLin π₂).comp (phiStd hd B f₂)) :
    f₁ = f₂ ∧ π₁ = π₂ := by
  have hπ_eq : ∀ v : V, permLin π₁ v = permLin π₂ v := by
    intro v
    have hv := LinearMap.congr_fun h (ancVec (by omega) B v)
    simpa [phiStd_ancVec] using hv
  have hπ : π₁ = π₂ := permMat_inj (by
    ext i j
    have := congrFun (hπ_eq (Pi.single j 1)) i
    rw [permLin_apply, permLin_apply] at this
    simpa [Matrix.mulVec_single] using this)
  subst hπ
  refine ⟨?_, rfl⟩
  funext i
  have ha0 : (f₁ i).1 • w1Vec = (f₂ i).1 • w1Vec := by
    have hv := LinearMap.congr_fun h (B (idxA0 hd i))
    have := permLin_inj π₁ hv
    simpa [phiStd_idxA0] using this
  have ha1 : (f₁ i).2 • w1Vec = (f₂ i).2 • w1Vec := by
    have hv := LinearMap.congr_fun h (B (idxA1 hd i))
    have := permLin_inj π₁ hv
    simpa [phiStd_idxA1] using this
  have hw1 : w1Vec ≠ 0 := by decide
  ext
  · by_contra hne
    have h1 := congrArg (fun v => v + (f₂ i).1 • w1Vec) ha0
    rw [char2_add_self, ← add_smul] at h1
    rcases smul_eq_zero.mp h1 with hc | hw
    · exact hne (by have := congrArg (· + (f₂ i).1) hc; rwa [add_assoc, char2_add_self, add_zero, zero_add] at this)
    · exact hw1 hw
  · by_contra hne
    have h1 := congrArg (fun v => v + (f₂ i).2 • w1Vec) ha1
    rw [char2_add_self, ← add_smul] at h1
    rcases smul_eq_zero.mp h1 with hc | hw
    · exact hne (by have := congrArg (· + (f₂ i).2) hc; rwa [add_assoc, char2_add_self, add_zero, zero_add] at this)
    · exact hw1 hw

end GadgetAndProb

section ProbAndExtensions

lemma card_fintype_finrank {V' : Type*} [AddCommGroup V'] [Module F V']
    [FiniteDimensional F V'] [Fintype V'] :
    Fintype.card V' = 2 ^ Module.finrank F V' := by
  simpa [F, ZMod.card] using Module.card_eq_pow_finrank (K := F) (V := V')

lemma card_linIndep {E : Type} [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Fintype E] : ∀ (r : ℕ) [DecidablePred (fun v : Fin r → E => LinearIndependent F v)],
    r ≤ Module.finrank F E →
    (Finset.univ.filter (fun v : Fin r → E => LinearIndependent F v)).card =
      ∏ j : Fin r, (2 ^ Module.finrank F E - 2 ^ j.val) := by
  intro r
  induction r with
  | zero =>
    intro _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Finset.card_eq_one]
    refine ⟨Fin.elim0, ?_⟩
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ linearIndependent_empty_type⟩
  | succ r ih =>
    intro _ hr
    classical
    have hq : Fintype.card E = 2 ^ Module.finrank F E := card_fintype_finrank
    let S_prev : Finset (Fin r → E) := Finset.univ.filter (fun w => LinearIndependent F w)
    let S_curr : Finset (Fin (r + 1) → E) := Finset.univ.filter (fun v => LinearIndependent F v)
    have hsplit : ∀ v : Fin (r + 1) → E, LinearIndependent F v ↔
        LinearIndependent F (v ∘ Fin.castSucc) ∧
        v (Fin.last r) ∉ Submodule.span F (Set.range (v ∘ Fin.castSucc)) := by
      intro v
      constructor
      · intro hv
        refine ⟨hv.comp Fin.castSucc (Fin.castSucc_injective r), ?_⟩
        intro hmem
        have hnot := hv.notMem_span_image (x := Fin.last r) (s := Set.range Fin.castSucc)
          (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj)
        apply hnot
        have hrg : Set.range (v ∘ Fin.castSucc) = v '' Set.range Fin.castSucc :=
          Set.range_comp v Fin.castSucc
        rwa [← hrg]
      · rintro ⟨hw, hnot⟩
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        have hc_last : c (Fin.last r) = 0 := by
          by_contra hne
          have h1 : c (Fin.last r) = 1 := by
            rcases z2_cases (c (Fin.last r)) with h0 | h1; exact (hne h0).elim; exact h1
          rw [h1, one_smul] at hc
          have hsum_eq : v (Fin.last r) = ∑ i : Fin r, c i.castSucc • v i.castSucc := by
            have := congrArg (· + ∑ i : Fin r, c i.castSucc • v i.castSucc) hc
            rw [add_assoc, add_comm (v (Fin.last r)), ← add_assoc, char2_add_self, zero_add, zero_add] at this
            exact this
          apply hnot
          rw [hsum_eq]
          exact Submodule.sum_mem _ fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [hc_last, zero_smul, add_zero] at hc
        have hrest := Fintype.linearIndependent_iff.mp hw (fun i => c i.castSucc) hc
        intro j
        refine Fin.lastCases hc_last hrest j
    have hfiber : ∀ w ∈ S_prev,
        (S_curr.filter (fun v => v ∘ Fin.castSucc = w)).card = 2 ^ Module.finrank F E - 2 ^ r := by
      intro w hw
      have hli : LinearIndependent F w := (Finset.mem_filter.mp hw).2
      let W : Submodule F E := Submodule.span F (Set.range w)
      have hWdim : Module.finrank F W = r := by
        have h := finrank_span_eq_card hli
        simpa [W, Fintype.card_fin] using h
      letI : Fintype W := Fintype.ofFinite W
      have hWcard : (Finset.univ.filter (fun x : E => x ∈ W)).card = 2 ^ r := by
        have hbij : (Finset.univ.filter (fun x : E => x ∈ W)).card = Fintype.card W := by
          refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) ?_
          intro ⟨x, hx⟩ _
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        rw [hbij, card_fintype_finrank, hWdim]
      have hbij2 : (S_curr.filter (fun v => v ∘ Fin.castSucc = w)).card =
          (Finset.univ.filter (fun x : E => x ∉ W)).card := by
        refine Finset.card_bij (fun v _ => v (Fin.last r)) ?_ ?_ ?_
        · intro v hv
          simp only [Finset.mem_filter, S_curr, Finset.mem_univ, true_and] at hv
          have ⟨_, hnot⟩ := (hsplit v).mp hv.1
          rw [hv.2] at hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        · intro v₁ hv₁ v₂ hv₂ hlast
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          funext j
          refine Fin.lastCases hlast (fun i => ?_) j
          exact (congrFun h1 i).trans (congrFun h2 i).symm
        · intro x hx
          have hxnot : x ∉ W := (Finset.mem_filter.mp hx).2
          let v : Fin (r + 1) → E := Fin.snoc w x
          have hv_cast : v ∘ Fin.castSucc = w := by funext i; simp [v]
          have hv_last : v (Fin.last r) = x := by simp [v]
          refine ⟨v, ?_, hv_last⟩
          simp only [Finset.mem_filter, S_curr, Finset.mem_univ, true_and]
          refine ⟨(hsplit v).mpr ⟨hv_cast ▸ hli, by rwa [hv_cast, hv_last]⟩, hv_cast⟩
      rw [hbij2]
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset E)) (p := fun x => x ∈ W)
      rw [Finset.card_univ, hq, hWcard] at hsum
      omega
    have hmap : ∀ v ∈ S_curr, v ∘ Fin.castSucc ∈ S_prev := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hsplit v).mp (Finset.mem_filter.mp hv).2).1⟩
    have heq_curr : Finset.univ.filter (fun v : Fin (r + 1) → E => LinearIndependent F v) = S_curr := by
      ext v; simp [S_curr]
    rw [heq_curr, Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_congr rfl hfiber,
        Finset.sum_const, smul_eq_mul, ih (by omega), Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]

lemma card_linIndep4 {E : Type} [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Fintype E] [DecidablePred (fun v : Fin 4 → E => LinearIndependent F v)]
    (hd : 4 ≤ Module.finrank F E) :
    (Finset.univ.filter (fun v : Fin 4 → E => LinearIndependent F v)).card =
      (2 ^ Module.finrank F E - 1) * (2 ^ Module.finrank F E - 2) *
      (2 ^ Module.finrank F E - 4) * (2 ^ Module.finrank F E - 8) := by
  rw [card_linIndep 4 hd, Fin.prod_univ_four]
  norm_num

lemma card_sing_linIndep4_le {E : Type} [Field E] [DecidableEq E] [Algebra F E]
    [FiniteDimensional F E] [Fintype E]
    [DecidablePred (fun v : Fin 4 → E => LinearIndependent F v ∧ Delta v = 0)]
    (hd : 4 ≤ Module.finrank F E) :
    (Finset.univ.filter (fun v : Fin 4 → E => LinearIndependent F v ∧ Delta v = 0)).card ≤
      (2 ^ Module.finrank F E - 1) * (2 ^ Module.finrank F E - 2) *
      (2 ^ Module.finrank F E - 4) := by
  classical
  let S3 := Finset.univ.filter (fun w : Fin 3 → E => LinearIndependent F w)
  let Sing := Finset.univ.filter (fun v : Fin 4 → E => LinearIndependent F v ∧ Delta v = 0)
  have hS3 : S3.card = (2 ^ Module.finrank F E - 1) * (2 ^ Module.finrank F E - 2) *
      (2 ^ Module.finrank F E - 4) := by
    rw [card_linIndep 3 (by omega), Fin.prod_univ_three]; norm_num
  rw [← hS3]
  refine Finset.card_le_card_of_injOn (fun v => fun i : Fin 3 => v i.castSucc) ?_ ?_
  · intro v hv
    have hli := (Finset.mem_filter.mp hv).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli.comp Fin.castSucc (Fin.castSucc_injective 3)⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    have ⟨hli1, hΔ1⟩ := (Finset.mem_filter.mp hv₁).2
    have ⟨hli2, hΔ2⟩ := (Finset.mem_filter.mp hv₂).2
    have h0 : v₁ 0 = v₂ 0 := congrFun heq 0
    have h1 : v₁ 1 = v₂ 1 := congrFun heq 1
    have h2 : v₁ 2 = v₂ 2 := congrFun heq 2
    have hv0_ne : v₁ 0 ≠ 0 := hli1.ne_zero 0
    have h3 : v₁ 3 = v₂ 3 := by
      have e1 : v₁ 0 * v₁ 3 = v₁ 1 * v₁ 2 := by
        have := congrArg (· + v₁ 1 * v₁ 2) hΔ1
        simp only [Delta] at this
        rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
      have e2 : v₁ 0 * v₂ 3 = v₁ 1 * v₁ 2 := by
        have := congrArg (· + v₂ 1 * v₂ 2) hΔ2
        simp only [Delta] at this
        rw [add_assoc, char2_add_self, add_zero, zero_add, ← h0, ← h1, ← h2] at this
        exact this
      exact mul_left_cancel₀ hv0_ne (e1.trans e2.symm)
    funext i; fin_cases i <;> assumption

lemma exists_linearEquiv_comp_eq {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    (ψ₁ ψ₂ : E →ₗ[F] V) (h₁ : Function.Surjective ψ₁) (h₂ : Function.Surjective ψ₂) :
    ∃ g : E ≃ₗ[F] E, ψ₁.comp g.toLinearMap = ψ₂ := by
  obtain ⟨s₁, hs₁⟩ := ψ₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h₁)
  obtain ⟨s₂, hs₂⟩ := ψ₂.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h₂)
  have hs₁' : ∀ v, ψ₁ (s₁ v) = v := fun v => LinearMap.congr_fun hs₁ v
  have hs₂' : ∀ v, ψ₂ (s₂ v) = v := fun v => LinearMap.congr_fun hs₂ v
  have hker_dim : Module.finrank F (LinearMap.ker ψ₁) = Module.finrank F (LinearMap.ker ψ₂) := by
    have hk1 := ψ₁.finrank_range_add_finrank_ker
    have hk2 := ψ₂.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr h₁, finrank_top] at hk1
    rw [LinearMap.range_eq_top.mpr h₂, finrank_top] at hk2
    omega
  let eker : LinearMap.ker ψ₂ ≃ₗ[F] LinearMap.ker ψ₁ := LinearEquiv.ofFinrankEq _ _ hker_dim.symm
  let split2 : E →ₗ[F] LinearMap.ker ψ₂ :=
    { toFun := fun x => ⟨x - s₂ (ψ₂ x), by rw [LinearMap.mem_ker, map_sub, hs₂', sub_self]⟩
      map_add' := fun x y => by ext; simp [map_add]; abel
      map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
  let split1 : E →ₗ[F] LinearMap.ker ψ₁ :=
    { toFun := fun x => ⟨x - s₁ (ψ₁ x), by rw [LinearMap.mem_ker, map_sub, hs₁', sub_self]⟩
      map_add' := fun x y => by ext; simp [map_add]; abel
      map_smul' := fun c x => by ext; simp [map_smul, smul_sub] }
  let gFun : E →ₗ[F] E := s₁.comp ψ₂ + (LinearMap.ker ψ₁).subtype.comp (eker.toLinearMap.comp split2)
  let gInv : E →ₗ[F] E := s₂.comp ψ₁ + (LinearMap.ker ψ₂).subtype.comp (eker.symm.toLinearMap.comp split1)
  have hψ1_g : ψ₁.comp gFun = ψ₂ := by
    apply LinearMap.ext; intro x
    change ψ₁ (s₁ (ψ₂ x) + (eker (split2 x)).1) = ψ₂ x
    rw [map_add, hs₁', LinearMap.mem_ker.mp (eker (split2 x)).2, add_zero]
  have hψ2_gi : ψ₂.comp gInv = ψ₁ := by
    apply LinearMap.ext; intro x
    change ψ₂ (s₂ (ψ₁ x) + (eker.symm (split1 x)).1) = ψ₁ x
    rw [map_add, hs₂', LinearMap.mem_ker.mp (eker.symm (split1 x)).2, add_zero]
  have hleft : ∀ x, gInv (gFun x) = x := by
    intro x
    have hg1 : ψ₁ (gFun x) = ψ₂ x := LinearMap.congr_fun hψ1_g x
    have hsp1 : split1 (gFun x) = eker (split2 x) := by
      ext; change (s₁ (ψ₂ x) + (eker (split2 x)).1) - s₁ (ψ₁ (gFun x)) = (eker (split2 x)).1
      rw [hg1]; abel
    change s₂ (ψ₁ (gFun x)) + (eker.symm (split1 (gFun x))).1 = x
    rw [hg1, hsp1, eker.symm_apply_apply]
    change s₂ (ψ₂ x) + (x - s₂ (ψ₂ x)) = x; abel
  have hright : ∀ x, gFun (gInv x) = x := by
    intro x
    have hg2 : ψ₂ (gInv x) = ψ₁ x := LinearMap.congr_fun hψ2_gi x
    have hsp2 : split2 (gInv x) = eker.symm (split1 x) := by
      ext; change (s₂ (ψ₁ x) + (eker.symm (split1 x)).1) - s₂ (ψ₂ (gInv x)) = (eker.symm (split1 x)).1
      rw [hg2]; abel
    change s₁ (ψ₂ (gInv x)) + (eker (split2 (gInv x))).1 = x
    rw [hg2, hsp2, eker.apply_symm_apply]
    change s₁ (ψ₁ x) + (x - s₁ (ψ₁ x)) = x; abel
  exact ⟨LinearEquiv.ofLinear gFun gInv (LinearMap.ext hright) (LinearMap.ext hleft), hψ1_g⟩

lemma pow_ineq_prob (n d : ℕ) (hd : 4 * n + 5 ≤ d) : 4 ^ n * 10 < 2 ^ d - 8 := by
  have h1 : 10 * 4 ^ n + 8 < 2 ^ (4 * n + 5) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hstep : 2 ^ (4 * (n + 1) + 5) = 16 * 2 ^ (4 * n + 5) := by
        rw [show 4 * (n + 1) + 5 = 4 * n + 5 + 4 by omega, pow_add]; ring
      have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
      rw [hstep, h4]; omega
  have h2 : 2 ^ (4 * n + 5) ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  omega

lemma exists_good_basis {E : Type} [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    (n : ℕ) (hd : 4 * n + 5 ≤ Module.finrank F E)
    (τ : E →ₗ[F] F) (hτ : τ ≠ 0) :
    ∃ B : Module.Basis (Fin (Module.finrank F E)) F E,
      ∀ (f : Fin n → QCol) (b : Fin 4 → E),
        (∀ x : E, Phi τ b x = phiStd hd B f x) →
        ∀ π : Equiv.Perm (Fin 5), Delta (actPerm π b) ≠ 0 := by
  classical
  let d := Module.finrank F E
  letI : Finite E := Module.finite_of_finite F
  letI : Fintype E := Fintype.ofFinite E
  letI : Finite (E →ₗ[F] V) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  letI : Finite (E ≃ₗ[F] E) := Finite.of_injective (fun e : E ≃ₗ[F] E => (e : E → E)) DFunLike.coe_injective
  letI : Fintype (E ≃ₗ[F] E) := Fintype.ofFinite (E ≃ₗ[F] E)
  letI : Fintype (E →ₗ[F] V) := Fintype.ofFinite (E →ₗ[F] V)
  let eB : Module.Basis (Fin d) F E := Module.finBasis F E
  let q : ℕ := 2 ^ d
  have hq_ge : 32 ≤ q := by
    have : 2 ^ 5 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [q] using this

  let PhiEquiv : (Fin 4 → E) ≃ (E →ₗ[F] V) :=
    { toFun := Phi τ
      invFun := fun ψ i => (dualEquiv τ hτ).symm ((LinearMap.proj i).comp ψ)
      left_inv := fun b => by
        funext i
        apply (dualEquiv τ hτ).injective
        rw [(dualEquiv τ hτ).apply_symm_apply]
        ext x; rfl
      right_inv := fun ψ => by
        ext x i
        change τ ((dualEquiv τ hτ).symm ((LinearMap.proj i).comp ψ) * x) = ψ x i
        rw [← dualEquiv_apply τ hτ, (dualEquiv τ hτ).apply_symm_apply]; rfl }
  let Indep4 : Finset (Fin 4 → E) := Finset.univ.filter (fun b => LinearIndependent F b)
  let Bad4 : Finset (Fin 4 → E) := Indep4.filter (fun b => ∃ π : Equiv.Perm (Fin 5), Delta (actPerm π b) = 0)
  have hIndep4_card : Indep4.card = (q - 1) * (q - 2) * (q - 4) * (q - 8) :=
    card_linIndep4 (by omega)
  have hIndep4_pos : 0 < Indep4.card := by
    rw [hIndep4_card]
    have : 0 < q - 1 := by omega
    have : 0 < q - 2 := by omega
    have : 0 < q - 4 := by omega
    have : 0 < q - 8 := by omega
    positivity

  have hact_mem : ∀ (π : Equiv.Perm (Fin 5)) (b : Fin 4 → E),
      b ∈ Indep4 → actPerm π b ∈ Indep4 := by
    intro π b hb
    have hli : LinearIndependent F b := (Finset.mem_filter.mp hb).2
    have hsurj : Function.Surjective (Phi τ b) := (Phi_surj_iff_linIndep τ hτ b).mpr hli
    have hsurj' : Function.Surjective (Phi τ (actPerm π b)) := by
      intro v
      obtain ⟨x, hx⟩ := hsurj (permLin π⁻¹ v)
      refine ⟨x, ?_⟩
      rw [Phi_actPerm, hx, ← permLin_mul, mul_inv_cancel, permLin_one]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Phi_surj_iff_linIndep τ hτ _).mp hsurj'⟩
  have hBad4_le : Bad4.card ≤ 10 * ((q - 1) * (q - 2) * (q - 4)) := by
    let P := (Finset.univ : Finset (Equiv.Perm (Fin 5) × (Fin 4 → E))).filter
      (fun p => p.2 ∈ Indep4 ∧ Delta (actPerm p.1 p.2) = 0)
    have hP_upper : P.card ≤ 120 * ((q - 1) * (q - 2) * (q - 4)) := by
      have hsum : P.card = ∑ π : Equiv.Perm (Fin 5),
          (Indep4.filter (fun b => Delta (actPerm π b) = 0)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun π _ => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact Finset.mem_filter.mpr ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
        · intro p₁ hp₁ p₂ hp₂ h2
          exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
        · intro b hb
          rcases Finset.mem_filter.mp hb with ⟨hbI, hΔ⟩
          exact ⟨(π, b), by simp [P, hbI, hΔ], rfl⟩
      rw [hsum]
      have hterm : ∀ π : Equiv.Perm (Fin 5),
          (Indep4.filter (fun b => Delta (actPerm π b) = 0)).card ≤
            (q - 1) * (q - 2) * (q - 4) := by
        intro π
        have hbij : (Indep4.filter (fun b => Delta (actPerm π b) = 0)).card =
            (Finset.univ.filter (fun v : Fin 4 → E => LinearIndependent F v ∧ Delta v = 0)).card := by
          refine Finset.card_bij (fun b _ => actPerm π b) ?_ ?_ ?_
          · intro b hb
            rcases Finset.mem_filter.mp hb with ⟨hbI, hΔ⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hact_mem π b hbI)).2, hΔ⟩
          · intro b₁ _ b₂ _ h
            have := congrArg (actPerm π⁻¹) h
            rwa [← actPerm_mul, ← actPerm_mul, inv_mul_cancel, actPerm_one, actPerm_one] at this
          · intro v hv
            rcases Finset.mem_filter.mp hv with ⟨_, hli, hΔ⟩
            have hvI : v ∈ Indep4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩
            refine ⟨actPerm π⁻¹ v, Finset.mem_filter.mpr ⟨hact_mem π⁻¹ v hvI, ?_⟩, ?_⟩
            · rwa [← actPerm_mul, mul_inv_cancel, actPerm_one]
            · rw [← actPerm_mul, mul_inv_cancel, actPerm_one]
        rw [hbij]
        exact card_sing_linIndep4_le (by omega)
      calc ∑ π : Equiv.Perm (Fin 5), (Indep4.filter (fun b => Delta (actPerm π b) = 0)).card
          ≤ ∑ _π : Equiv.Perm (Fin 5), ((q - 1) * (q - 2) * (q - 4)) := Finset.sum_le_sum fun π _ => hterm π
        _ = 120 * ((q - 1) * (q - 2) * (q - 4)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
            simp [Nat.factorial]
    have hP_lower : 12 * Bad4.card ≤ P.card := by
      have hsum : ∑ b ∈ Bad4, (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => Delta (actPerm π b) = 0)).card ≤ P.card := by
        have hbij : (P.filter (fun p => p.2 ∈ Bad4)).card =
            ∑ b ∈ Bad4, (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => Delta (actPerm π b) = 0)).card := by
          have hfib := Finset.card_eq_sum_card_fiberwise (s := P.filter (fun p => p.2 ∈ Bad4))
            (f := Prod.snd) (t := Bad4) (fun p hp => (Finset.mem_filter.mp hp).2)
          rw [hfib]
          refine Finset.sum_congr rfl fun b hb => ?_
          have hbI : b ∈ Indep4 := (Finset.mem_filter.mp hb).1
          refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2 ▸ hp.1.1.2⟩
          · intro p₁ hp₁ p₂ hp₂ h1
            exact Prod.ext h1 ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          · intro π hπ
            have hΔ := (Finset.mem_filter.mp hπ).2
            exact ⟨(π, b), by simp [P, hb, hbI, hΔ], rfl⟩
        rw [← hbij]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      have h12 : ∀ b ∈ Bad4, 12 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => Delta (actPerm π b) = 0)).card := by
        intro b hb
        obtain ⟨π0, hπ0⟩ := (Finset.mem_filter.mp hb).2
        rw [← card_cosetVec_zero]
        refine Finset.card_le_card_of_injOn (fun σ => σ * π0) ?_ ?_
        · intro σ hσ
          have hc0 : cosetVec σ = 0 := (Finset.mem_filter.mp hσ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [actPerm_mul, Delta_actPerm, hπ0, zero_add]
          have : ∑ j : Fin 4, cosetVec σ j • actPerm π0 b j = 0 := by simp [hc0]
          rw [this]; ring
        · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
      calc 12 * Bad4.card = ∑ _b ∈ Bad4, 12 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ Bad4, (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => Delta (actPerm π b) = 0)).card :=
            Finset.sum_le_sum h12
        _ ≤ P.card := hsum
    omega

  let SurjEV : Finset (E →ₗ[F] V) := Finset.univ.filter (fun ψ => Function.Surjective ψ)
  have hSurj_card : SurjEV.card = Indep4.card := by
    refine Finset.card_bij (fun ψ _ => PhiEquiv.symm ψ) ?_ ?_ ?_
    · intro ψ hψ
      have hs : Function.Surjective ψ := (Finset.mem_filter.mp hψ).2
      have hs' : Function.Surjective (Phi τ (PhiEquiv.symm ψ)) := by
        have hpe : Phi τ (PhiEquiv.symm ψ) = ψ := PhiEquiv.apply_symm_apply ψ
        rwa [hpe]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Phi_surj_iff_linIndep τ hτ _).mp hs'⟩
    · intro ψ₁ _ ψ₂ _ h; exact PhiEquiv.symm.injective h
    · intro b hb
      have hs : Function.Surjective (Phi τ b) := (Phi_surj_iff_linIndep τ hτ b).mpr (Finset.mem_filter.mp hb).2
      exact ⟨Phi τ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, PhiEquiv.symm_apply_apply b⟩
  have hGL_unif : ∀ (f : Fin n → QCol),
      (Finset.univ.filter (fun T : E ≃ₗ[F] E =>
        PhiEquiv.symm ((phiStd hd eB f).comp T.symm.toLinearMap) ∈ Bad4)).card * Indep4.card =
      Bad4.card * Fintype.card (E ≃ₗ[F] E) := by
    intro f
    let φ0 : E →ₗ[F] V := phiStd hd eB f
    have hφ0 : Function.Surjective φ0 := phiStd_surj hd eB f
    let actGL : (E ≃ₗ[F] E) → (E →ₗ[F] V) := fun T => φ0.comp T.symm.toLinearMap
    have hfib_eq : ∀ ψ₁ ∈ SurjEV, ∀ ψ₂ ∈ SurjEV,
        (Finset.univ.filter (fun T : E ≃ₗ[F] E => actGL T = ψ₁)).card =
        (Finset.univ.filter (fun T : E ≃ₗ[F] E => actGL T = ψ₂)).card := by
      intro ψ₁ hψ₁ ψ₂ hψ₂
      obtain ⟨g, hg⟩ := exists_linearEquiv_comp_eq ψ₁ ψ₂ (Finset.mem_filter.mp hψ₁).2 (Finset.mem_filter.mp hψ₂).2
      refine Finset.card_bij (fun T _ => T.trans g.symm) ?_ ?_ ?_
      · intro T hT
        have h1 : φ0.comp T.symm.toLinearMap = ψ₁ := (Finset.mem_filter.mp hT).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply LinearMap.ext; intro x
        change φ0 (T.symm (g x)) = ψ₂ x
        have : φ0 (T.symm (g x)) = ψ₁ (g x) := LinearMap.congr_fun h1 (g x)
        rw [this]; exact LinearMap.congr_fun hg x
      · intro T₁ _ T₂ _ heq
        ext x
        have := congrArg (fun S : E ≃ₗ[F] E => g (S x)) heq
        simpa using this
      · intro T hT
        have h2 : φ0.comp T.symm.toLinearMap = ψ₂ := (Finset.mem_filter.mp hT).2
        refine ⟨T.trans g, ?_, by ext x; simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        apply LinearMap.ext; intro x
        change φ0 (T.symm (g.symm x)) = ψ₁ x
        have : φ0 (T.symm (g.symm x)) = ψ₂ (g.symm x) := LinearMap.congr_fun h2 (g.symm x)
        rw [this]
        have := LinearMap.congr_fun hg (g.symm x)
        simpa using this.symm
    let c0 := (Finset.univ.filter (fun T : E ≃ₗ[F] E => actGL T = φ0)).card
    have hφ0_mem : φ0 ∈ SurjEV := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ0⟩
    have hfib_c0 : ∀ ψ ∈ SurjEV, (Finset.univ.filter (fun T : E ≃ₗ[F] E => actGL T = ψ)).card = c0 :=
      fun ψ hψ => hfib_eq ψ hψ φ0 hφ0_mem
    have htot : Fintype.card (E ≃ₗ[F] E) = Indep4.card * c0 := by
      have hmap : ∀ T ∈ (Finset.univ : Finset (E ≃ₗ[F] E)), actGL T ∈ SurjEV := fun T _ =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ0.comp T.symm.surjective⟩
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmap,
          Finset.sum_congr rfl hfib_c0, Finset.sum_const, smul_eq_mul, hSurj_card]
    let BadS : Finset (E →ₗ[F] V) := Bad4.image PhiEquiv
    have hBadS_sub : BadS ⊆ SurjEV := by
      intro ψ hψ
      rcases Finset.mem_image.mp hψ with ⟨b, hb, rfl⟩
      have hbI := (Finset.mem_filter.mp hb).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Phi_surj_iff_linIndep τ hτ b).mpr (Finset.mem_filter.mp hbI).2⟩
    have hBadS_card : BadS.card = Bad4.card :=
      Finset.card_image_of_injective Bad4 PhiEquiv.injective
    have hbad_cnt : (Finset.univ.filter (fun T : E ≃ₗ[F] E => PhiEquiv.symm (actGL T) ∈ Bad4)).card =
        Bad4.card * c0 := by
      have heq_f : Finset.univ.filter (fun T : E ≃ₗ[F] E => PhiEquiv.symm (actGL T) ∈ Bad4) =
          Finset.univ.filter (fun T : E ≃ₗ[F] E => actGL T ∈ BadS) := by
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadS, Finset.mem_image]
        constructor
        · intro h; exact ⟨PhiEquiv.symm (actGL T), h, PhiEquiv.apply_symm_apply _⟩
        · rintro ⟨b, hb, hEq⟩; rwa [← hEq, PhiEquiv.symm_apply_apply]
      have hfib_bad := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun T : E ≃ₗ[F] E => actGL T ∈ BadS))
        (f := actGL) (t := BadS) (fun T hT => (Finset.mem_filter.mp hT).2)
      rw [heq_f, hfib_bad]
      have hterm : ∀ ψ ∈ BadS,
          ((Finset.univ.filter (fun T => actGL T ∈ BadS)).filter (fun T => actGL T = ψ)).card = c0 := by
        intro ψ hψ
        rw [← hfib_c0 ψ (hBadS_sub hψ)]
        congr 1; ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hψ, h⟩⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hBadS_card]
    rw [hbad_cnt, htot]; ring

  have hGL_pos : 0 < Fintype.card (E ≃ₗ[F] E) := Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl F E⟩
  have hQcard : Fintype.card (Fin n → QCol) = 4 ^ n := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hlt_total : (∑ f : Fin n → QCol,
      (Finset.univ.filter (fun T : E ≃ₗ[F] E =>
        PhiEquiv.symm ((phiStd hd eB f).comp T.symm.toLinearMap) ∈ Bad4)).card) <
      Fintype.card (E ≃ₗ[F] E) := by
    have hmul : (∑ f : Fin n → QCol,
        (Finset.univ.filter (fun T : E ≃ₗ[F] E =>
          PhiEquiv.symm ((phiStd hd eB f).comp T.symm.toLinearMap) ∈ Bad4)).card) * Indep4.card <
        Fintype.card (E ≃ₗ[F] E) * Indep4.card := by
      rw [Finset.sum_mul, Finset.sum_congr rfl (fun f _ => hGL_unif f),
          Finset.sum_const, Finset.card_univ, smul_eq_mul, hQcard]
      have hlt_bad : 4 ^ n * Bad4.card < Indep4.card := by
        have h1 : 4 ^ n * 10 < q - 8 := pow_ineq_prob n d hd
        have hpos3 : 0 < (q - 1) * (q - 2) * (q - 4) := by
          have : 0 < q - 1 := by omega
          have : 0 < q - 2 := by omega
          have : 0 < q - 4 := by omega
          positivity
        calc 4 ^ n * Bad4.card
            ≤ 4 ^ n * (10 * ((q - 1) * (q - 2) * (q - 4))) := Nat.mul_le_mul_left _ hBad4_le
          _ = (4 ^ n * 10) * ((q - 1) * (q - 2) * (q - 4)) := by ring
          _ < (q - 8) * ((q - 1) * (q - 2) * (q - 4)) := Nat.mul_lt_mul_of_pos_right h1 hpos3
          _ = Indep4.card := by rw [hIndep4_card]; ring
      calc 4 ^ n * (Bad4.card * Fintype.card (E ≃ₗ[F] E))
          = (4 ^ n * Bad4.card) * Fintype.card (E ≃ₗ[F] E) := by ring
        _ < Indep4.card * Fintype.card (E ≃ₗ[F] E) := Nat.mul_lt_mul_of_pos_right hlt_bad hGL_pos
        _ = Fintype.card (E ≃ₗ[F] E) * Indep4.card := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hex_T : ∃ T : E ≃ₗ[F] E, ∀ f : Fin n → QCol,
      PhiEquiv.symm ((phiStd hd eB f).comp T.symm.toLinearMap) ∉ Bad4 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (E ≃ₗ[F] E)) ⊆
        Finset.univ.biUnion (fun f : Fin n → QCol =>
          Finset.univ.filter (fun T : E ≃ₗ[F] E =>
            PhiEquiv.symm ((phiStd hd eB f).comp T.symm.toLinearMap) ∈ Bad4)) := by
      intro T _
      obtain ⟨f, hf⟩ := hall T
      exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
    have hc := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    rw [Finset.card_univ] at hc
    omega
  obtain ⟨T, hT⟩ := hex_T
  refine ⟨eB.map T, fun f b hb π hΔ => ?_⟩
  have hmap_eq : phiStd hd (eB.map T) f = (phiStd hd eB f).comp T.symm.toLinearMap := by
    apply (eB.map T).ext
    intro k
    rw [phiStd, Basis.constr_basis]
    simp only [LinearMap.comp_apply, Basis.map_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, phiStd, Basis.constr_basis]
  have hb_eq : b = PhiEquiv.symm ((phiStd hd eB f).comp T.symm.toLinearMap) := by
    apply PhiEquiv.injective
    rw [PhiEquiv.apply_symm_apply, ← hmap_eq]
    apply LinearMap.ext; intro x; exact hb x
  have hbI : b ∈ Indep4 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Phi_surj_iff_linIndep τ hτ b).mp ?_⟩
    have : Phi τ b = phiStd hd (eB.map T) f := LinearMap.ext hb
    rw [this]; exact phiStd_surj hd (eB.map T) f
  exact hT f (hb_eq ▸ Finset.mem_filter.mpr ⟨hbI, π, hΔ⟩)

lemma card_extensions_fixed_b
    {E K : Type} [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K]
    [Fintype E] [Fintype K]
    (hm3 : 3 ≤ Module.finrank E K)
    (lam : K →ₗ[E] E) (hlam : lam ≠ 0)
    (b : Fin 4 → E) (hb0 : b 0 ≠ 0) (hΔb : Delta b ≠ 0) :
    (Finset.univ.filter (fun a : Fin 4 → K =>
      Delta a = 0 ∧ ∀ i : Fin 4, lam (a i) = b i)).card =
      (2 ^ Module.finrank F K - 2 ^ Module.finrank F E) *
      (2 ^ Module.finrank F E) ^ (2 * (Module.finrank E K - 2)) := by
  classical
  let d := Module.finrank F E
  let m := Module.finrank E K
  let k := Module.finrank F K
  have hEcard : Fintype.card E = 2 ^ d := card_fintype_finrank
  have hKcard : Fintype.card K = 2 ^ k := card_fintype_finrank
  have hk_eq : k = d * m := (Module.finrank_mul_finrank F E K).symm
  let Esub : Finset K := (Finset.univ : Finset E).image (algebraMap E K)
  have hEsub_card : Esub.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ (algebraMap E K).injective, Finset.card_univ, hEcard]
  let OutE : Finset K := Finset.univ.filter (fun t : K => t ∉ Esub)
  have hOutE_card : OutE.card = 2 ^ k - 2 ^ d := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) (p := fun t => t ∈ Esub)
    have hf1 : (Finset.univ.filter (fun t : K => t ∈ Esub)).card = Esub.card := by
      congr 1; ext t; simp
    rw [hf1, hEsub_card, Finset.card_univ, hKcard] at hsum
    change (Finset.univ.filter (fun t : K => t ∉ Esub)).card = _
    omega
  let Sol := Finset.univ.filter (fun a : Fin 4 → K => Delta a = 0 ∧ ∀ i : Fin 4, lam (a i) = b i)
  have ha0_ne : ∀ a ∈ Sol, a 0 ≠ 0 := by
    intro a ha h0
    have hlam0 := (Finset.mem_filter.mp ha).2.2 0
    rw [h0, map_zero] at hlam0
    exact hb0 hlam0.symm
  have hratio_out : ∀ a ∈ Sol, a 1 * (a 0)⁻¹ ∈ OutE := by
    intro a ha
    have ⟨hΔa, hlama⟩ := (Finset.mem_filter.mp ha).2
    have h0 : a 0 ≠ 0 := ha0_ne a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨e, _, he⟩
    have ha1 : a 1 = e • a 0 := by
      rw [Algebra.smul_def, he, mul_assoc, inv_mul_cancel₀ h0, mul_one]
    have ha3 : a 3 = e • a 2 := by
      have hmul : a 0 * a 3 = a 1 * a 2 := by
        have := congrArg (· + a 1 * a 2) hΔa
        simp only [Delta] at this
        rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
      rw [ha1, Algebra.smul_def] at hmul
      have hmul' : a 0 * a 3 = a 0 * (algebraMap E K e * a 2) := by rw [hmul]; ring
      have := mul_left_cancel₀ h0 hmul'
      rwa [← Algebra.smul_def] at this
    have hb1 : b 1 = e * b 0 := by rw [← hlama 1, ha1, map_smul, smul_eq_mul, hlama 0]
    have hb3 : b 3 = e * b 2 := by rw [← hlama 3, ha3, map_smul, smul_eq_mul, hlama 2]
    apply hΔb
    simp only [Delta, hb1, hb3]
    have : b 0 * (e * b 2) = e * b 0 * b 2 := by ring
    rw [this, char2_add_self]

  have hfib_t : ∀ t ∈ OutE,
      (Sol.filter (fun a => a 1 * (a 0)⁻¹ = t)).card = (2 ^ d) ^ (2 * (m - 2)) := by
    intro t ht
    have ht_not : t ∉ Esub := (Finset.mem_filter.mp ht).2
    let Λ : K →ₗ[E] (E × E) :=
      { toFun := fun x => (lam x, lam (t * x))
        map_add' := fun x y => by simp [mul_add]
        map_smul' := fun e x => by
          have h1 : t * (e • x) = e • (t * x) := by simp only [Algebra.smul_def]; ring
          ext
          · simp
          · change lam (t * (e • x)) = e * lam (t * x)
            rw [h1, map_smul, smul_eq_mul] }
    have hΛ_surj : Function.Surjective Λ := by
      by_contra hnsurj
      have h2 : Module.finrank E (E × E) = 2 := by simp [Module.finrank_prod, Module.finrank_self]
      have hlt : Module.finrank E (LinearMap.range Λ) < 2 := by
        rw [← h2]
        exact Submodule.finrank_lt (fun h => hnsurj (LinearMap.range_eq_top.mp h))

      let dualMap : (E × E →ₗ[E] E) →ₗ[E] (LinearMap.range Λ →ₗ[E] E) :=
        { toFun := fun l => l.comp (LinearMap.range Λ).subtype
          map_add' := fun _ _ => by ext x; simp
          map_smul' := fun _ _ => by ext x; simp }
      have hkr := dualMap.finrank_range_add_finrank_ker
      have hd1 : Module.finrank E (E × E →ₗ[E] E) = 2 := by rw [Subspace.dual_finrank_eq, h2]
      have hd2 : Module.finrank E (LinearMap.range Λ →ₗ[E] E) = Module.finrank E (LinearMap.range Λ) :=
        Subspace.dual_finrank_eq
      have hle : Module.finrank E (LinearMap.range dualMap) ≤ Module.finrank E (LinearMap.range Λ) :=
        hd2 ▸ Submodule.finrank_le _
      rw [hd1] at hkr
      have hpos : 0 < Module.finrank E (LinearMap.ker dualMap) := by omega
      have hne : LinearMap.ker dualMap ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos; omega
      obtain ⟨l, hl_mem, hl_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      let c0 : E := l (1, 0)
      let c1 : E := l (0, 1)
      have hc_ne : c0 ≠ 0 ∨ c1 ≠ 0 := by
        by_contra h; push Not at h
        apply hl_ne; apply LinearMap.ext; intro p
        have hp : p = p.1 • ((1 : E), (0 : E)) + p.2 • ((0 : E), (1 : E)) := by ext <;> simp
        rw [hp, map_add, map_smul, map_smul]
        change p.1 • c0 + p.2 • c1 = 0
        rw [h.1, h.2]; simp
      have hann : ∀ x : K, lam ((algebraMap E K c0 + algebraMap E K c1 * t) * x) = 0 := by
        intro x
        have hx0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hl_mem) ⟨Λ x, ⟨x, rfl⟩⟩
        change l (lam x, lam (t * x)) = 0 at hx0
        have hp : (lam x, lam (t * x)) = lam x • ((1 : E), (0 : E)) + lam (t * x) • ((0 : E), (1 : E)) := by
          ext <;> simp
        rw [hp, map_add, map_smul, map_smul] at hx0
        change lam x * c0 + lam (t * x) * c1 = 0 at hx0
        have heq : (algebraMap E K c0 + algebraMap E K c1 * t) * x = c0 • x + c1 • (t * x) := by
          simp only [Algebra.smul_def]; ring
        rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simpa [mul_comm] using hx0
      have hcomb_ne : algebraMap E K c0 + algebraMap E K c1 * t ≠ 0 := by
        intro h0
        by_cases hc1 : c1 = 0
        · rw [hc1, map_zero, zero_mul, add_zero] at h0
          have hc0 : c0 = 0 := (algebraMap E K).injective (by rwa [map_zero])
          exact hc_ne.elim (fun h => h hc0) (fun h => h hc1)
        · apply ht_not
          refine Finset.mem_image.mpr ⟨c0 * c1⁻¹, Finset.mem_univ _, ?_⟩
          have h1 : algebraMap E K c1 * t = algebraMap E K c0 := by
            have := congrArg (· + algebraMap E K c0) h0
            rw [add_comm (algebraMap E K c0), add_assoc, char2_add_self, add_zero, zero_add] at this
            exact this
          have hc1' : algebraMap E K c1 ≠ 0 := fun h => hc1 ((algebraMap E K).injective (by rwa [map_zero]))
          rw [map_mul, map_inv₀, ← h1, mul_comm (algebraMap E K c1), mul_assoc, mul_inv_cancel₀ hc1', mul_one]
      apply hlam; ext y
      have := hann ((algebraMap E K c0 + algebraMap E K c1 * t)⁻¹ * y)
      rwa [← mul_assoc, mul_inv_cancel₀ hcomb_ne, one_mul] at this
    have hfib_Λ : ∀ p : E × E, (Finset.univ.filter (fun x : K => Λ x = p)).card = (2 ^ d) ^ (m - 2) := by
      intro p
      have htot := uniform_count (M := K) (D := E × E)
        { toFun := Λ
          map_add' := Λ.map_add'
          map_smul' := fun c x => by
            have h := Λ.map_smul' (algebraMap F E c) x
            simpa [algebraMap_smul] using h }
        hΛ_surj {p}
      simp only [Finset.mem_singleton, Finset.card_singleton, mul_one, Fintype.card_prod,
        hEcard, hKcard] at htot
      have hpow : 2 ^ k = (2 ^ d) ^ (m - 2) * (2 ^ d * 2 ^ d) := by
        rw [hk_eq, pow_mul, ← sq, ← pow_add]
        congr 1; omega
      rw [hpow] at htot
      have hpos : 0 < 2 ^ d * 2 ^ d := by positivity
      exact Nat.eq_of_mul_eq_mul_right hpos htot

    let F0 := Finset.univ.filter (fun x : K => Λ x = (b 0, b 1))
    let F2 := Finset.univ.filter (fun x : K => Λ x = (b 2, b 3))
    have hbij : (Sol.filter (fun a => a 1 * (a 0)⁻¹ = t)).card = (F0 ×ˢ F2).card := by
      refine Finset.card_bij (fun a _ => (a 0, a 2)) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Sol, Finset.mem_univ, true_and] at ha
        obtain ⟨⟨hΔa, hlama⟩, hrat⟩ := ha
        have h0 : a 0 ≠ 0 := by
          intro h; have h0' := hlama 0; rw [h, map_zero] at h0'; exact hb0 h0'.symm
        have ha1 : a 1 = t * a 0 := by rw [← hrat, mul_assoc, inv_mul_cancel₀ h0, mul_one]
        have ha3 : a 3 = t * a 2 := by
          have hmul : a 0 * a 3 = a 1 * a 2 := by
            have := congrArg (· + a 1 * a 2) hΔa
            simp only [Delta] at this
            rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
          rw [ha1] at hmul
          have hmul' : a 0 * a 3 = a 0 * (t * a 2) := by rw [hmul]; ring
          exact mul_left_cancel₀ h0 hmul'
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [F0, Finset.mem_filter, Finset.mem_univ, true_and, Λ]
          ext <;> simp [← ha1, hlama]
        · simp only [F2, Finset.mem_filter, Finset.mem_univ, true_and, Λ]
          ext <;> simp [← ha3, hlama]
      · intro a₁ ha₁ a₂ ha₂ heq
        have h0 : a₁ 0 = a₂ 0 := congrArg Prod.fst heq
        have h2 : a₁ 2 = a₂ 2 := congrArg Prod.snd heq
        have h1_ne : a₁ 0 ≠ 0 := ha0_ne a₁ (Finset.mem_filter.mp ha₁).1
        have h2_ne : a₂ 0 ≠ 0 := ha0_ne a₂ (Finset.mem_filter.mp ha₂).1
        have hr1 : a₁ 1 = t * a₁ 0 := by
          rw [← (Finset.mem_filter.mp ha₁).2, mul_assoc, inv_mul_cancel₀ h1_ne, mul_one]
        have hr2 : a₂ 1 = t * a₂ 0 := by
          rw [← (Finset.mem_filter.mp ha₂).2, mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]
        have h1 : a₁ 1 = a₂ 1 := by rw [hr1, hr2, h0]
        have h3_1 : a₁ 3 = t * a₁ 2 := by
          have hΔ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2.1
          have hmul : a₁ 0 * a₁ 3 = a₁ 1 * a₁ 2 := by
            have := congrArg (· + a₁ 1 * a₁ 2) hΔ; simp only [Delta] at this
            rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
          rw [hr1] at hmul
          exact mul_left_cancel₀ h1_ne (by rw [hmul]; ring)
        have h3_2 : a₂ 3 = t * a₂ 2 := by
          have hΔ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₂).1).2.1
          have hmul : a₂ 0 * a₂ 3 = a₂ 1 * a₂ 2 := by
            have := congrArg (· + a₂ 1 * a₂ 2) hΔ; simp only [Delta] at this
            rwa [add_assoc, char2_add_self, add_zero, zero_add] at this
          rw [hr2] at hmul
          exact mul_left_cancel₀ h2_ne (by rw [hmul]; ring)
        have h3 : a₁ 3 = a₂ 3 := by rw [h3_1, h3_2, h2]
        funext i; fin_cases i <;> assumption
      · rintro ⟨x0, x2⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hx0, hx2⟩
        have h0_eq := (Finset.mem_filter.mp hx0).2
        have h2_eq := (Finset.mem_filter.mp hx2).2
        have hx0_ne : x0 ≠ 0 := by
          intro h; have := congrArg Prod.fst h0_eq; simp [Λ, h] at this; exact hb0 this.symm
        let a : Fin 4 → K := ![x0, t * x0, x2, t * x2]
        refine ⟨a, ?_, rfl⟩
        simp only [Finset.mem_filter, Sol, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [Delta, a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have : x0 * (t * x2) = t * x0 * x2 := by ring
          rw [this, char2_add_self]
        · intro i; fin_cases i
          · exact congrArg Prod.fst h0_eq
          · exact congrArg Prod.snd h0_eq
          · exact congrArg Prod.fst h2_eq
          · exact congrArg Prod.snd h2_eq
        · simp only [a, Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [mul_assoc, mul_inv_cancel₀ hx0_ne, mul_one]
    rw [hbij, Finset.card_product, hfib_Λ (b 0, b 1), hfib_Λ (b 2, b 3), ← pow_add, two_mul]
  rw [Finset.card_eq_sum_card_fiberwise hratio_out, Finset.sum_congr rfl hfib_t,
      Finset.sum_const, smul_eq_mul, hOutE_card]

theorem main_thm
    (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K]
    (n : ℕ) (hd : 4 * n + 5 ≤ Module.finrank F E)
    (hd_odd : Module.finrank F E % 2 = 1)
    (hm_odd : Module.finrank E K % 2 = 1)
    (hm3 : 3 ≤ Module.finrank E K) :
    let d := Module.finrank F E
    let m := Module.finrank E K
    let k := Module.finrank F K
    let Pair := {e : Fin n × Fin n // e.1 < e.2}
    let Edge := Pair × Equiv.Perm QCol
    let q : ℕ := 2 ^ d
    let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
      (0 : K) ∉ Z ∧ servesJ K basis bit Z ∧
        ∀ z : K, z ≠ 0 → z ∉ Z → ¬ servesJ K basis bit (insert z Z)
    ∃ (C : Finset E) (unary : Fin n × QCol → E) (edge : Edge → E),
      C.card = 10 + 20 * n + 4 * (d - (4 + 4 * n)) ∧ (∀ z ∈ C, z ≠ 0) ∧
      Function.Injective unary ∧ Function.Injective edge ∧
      (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
      (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
      (∀ (eBasis : Module.Basis (Fin d) F E) (eBit : E →ₗ[F] F), eBit ≠ 0 → ¬ servesJ E eBasis eBit C) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ (U : Finset (Fin n × QCol)) (A : Finset Edge),
          let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
          let N := Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S}
          let L := Nat.card {f : Fin n → QCol //
            (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)}
          N = 10 * (2 ^ k - q) * q ^ (2 * (m - 2)) * L := by
  classical
  let d := Module.finrank F E
  let m := Module.finrank E K
  let k := Module.finrank F K
  have hk_eq : k = d * m := (Module.finrank_mul_finrank F E K).symm
  have hk_odd : k % 2 = 1 := by
    rw [hk_eq, Nat.mul_mod, hd_odd, hm_odd]
  letI : Finite E := Module.finite_of_finite F
  letI : Fintype E := Fintype.ofFinite E
  letI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K

  let eB0 : Module.Basis (Fin d) F E := Module.finBasis F E
  let τ : E →ₗ[F] F := (LinearMap.proj (⟨0, by omega⟩ : Fin d)).comp eB0.equivFun.toLinearMap
  have hτ : τ ≠ 0 := by
    intro h0
    have := LinearMap.congr_fun h0 (eB0 ⟨0, by omega⟩)
    simp [τ] at this
  obtain ⟨B, hB_good⟩ := exists_good_basis n hd τ hτ
  obtain ⟨hcard_raw, h0_raw, hu_inj, he_inj, hu_disj, he_disj⟩ := cRaw_props hd B
  let C : Finset E := (cRaw hd B).image Inv.inv
  let unary : Fin n × QCol → E := fun p => (unaryRaw hd B p)⁻¹
  let edge : {e : Fin n × Fin n // e.1 < e.2} × Equiv.Perm QCol → E := fun e => (edgeRaw hd B e)⁻¹
  refine ⟨C, unary, edge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injective _ inv_injective).trans hcard_raw
  · intro z hz; rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    exact inv_ne_zero fun h => h0_raw (h ▸ hx)
  · exact inv_injective.comp hu_inj
  · exact inv_injective.comp he_inj
  · intro p
    refine ⟨inv_ne_zero (hu_disj p).1, fun hmem => ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
    exact (hu_disj p).2 (inv_injective heq ▸ hx)
  · intro e
    refine ⟨inv_ne_zero (he_disj e).1, fun hmem => ?_, fun p heq => (he_disj e).2.2 p (inv_injective heq)⟩
    rcases Finset.mem_image.mp hmem with ⟨x, hx, heq⟩
    exact (he_disj e).2.1 (inv_injective heq ▸ hx)
  ·
    intro eBasis eBit heBit hserv
    have h0C : (0 : E) ∉ C := by
      intro h0; rcases Finset.mem_image.mp h0 with ⟨x, hx, hx0⟩
      exact h0_raw (inv_eq_zero.mp hx0 ▸ hx)
    obtain ⟨b, hΔb, hb_sat⟩ := (servesJ_iff_Delta_zero eBasis eBit heBit hd_odd C h0C).mp hserv
    have hb_raw : ∀ x ∈ cRaw hd B, qForm (Phi eBit b x) = 1 := fun x hx => by
      have := hb_sat x⁻¹ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rwa [inv_inv] at this
    obtain ⟨f, π, hφ⟩ := classify_sat_cRaw hd B (Phi eBit b) hb_raw

    let γ : E := (dualEquiv τ hτ).symm eBit
    have hγ_ne : γ ≠ 0 := fun h0 => heBit (by
      have h := (dualEquiv τ hτ).apply_symm_apply eBit
      change (dualEquiv τ hτ) γ = eBit at h
      rw [h0, map_zero] at h; exact h.symm)
    have heBit_eq : ∀ x : E, eBit x = τ (γ * x) := fun x => by
      change eBit x = (dualEquiv τ hτ) ((dualEquiv τ hτ).symm eBit) x
      rw [(dualEquiv τ hτ).apply_symm_apply]
    let b' : Fin 4 → E := fun i => γ * b i
    have hb'_phi : ∀ x : E, Phi τ b' x = Phi eBit b x := fun x => by
      ext i; simp [Phi_apply, b', heBit_eq, mul_comm, mul_left_comm, mul_assoc]
    have hΔb' : Delta b' = 0 := by
      simp only [Delta, b']
      have : γ * b 0 * (γ * b 3) + γ * b 1 * (γ * b 2) = γ ^ 2 * Delta b := by simp [Delta]; ring
      rw [this, hΔb, mul_zero]
    let b0 : Fin 4 → E := actPerm π⁻¹ b'
    have hb0_phi : ∀ x : E, Phi τ b0 x = phiStd hd B f x := fun x => by
      rw [Phi_actPerm, hb'_phi, LinearMap.congr_fun hφ x]
      change permLin π⁻¹ (permLin π (phiStd hd B f x)) = phiStd hd B f x
      rw [← permLin_mul, inv_mul_cancel, permLin_one]
    have hgood := hB_good f b0 hb0_phi π
    apply hgood
    rwa [← actPerm_mul, mul_inv_cancel, actPerm_one]
  ·
    intro basis bit hbit U A
    let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
    let Legal := Finset.univ.filter (fun f : Fin n → QCol =>
      (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1))
    let MaxSets := Finset.univ.filter (fun S : Finset K =>
      ((0 : K) ∉ S ∧ servesJ K basis bit S ∧
        ∀ z : K, z ≠ 0 → z ∉ S → ¬ servesJ K basis bit (insert z S)) ∧ Y ⊆ S)
    have hN_eq : Nat.card {S : Finset K //
        ((0 : K) ∉ S ∧ servesJ K basis bit S ∧
          ∀ z : K, z ≠ 0 → z ∉ S → ¬ servesJ K basis bit (insert z S)) ∧ Y ⊆ S} = MaxSets.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hL_eq : Nat.card {f : Fin n → QCol //
        (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)} = Legal.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    dsimp only
    rw [hN_eq, hL_eq]

    let lamLin : K → (E →ₗ[F] F) := fun a =>
      { toFun := fun x => bit (algebraMap E K x * a)
        map_add' := fun x y => by rw [map_add, add_mul, map_add]
        map_smul' := fun c x => by
          have h1 : algebraMap E K (c • x) = c • algebraMap E K x := by
            rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F E K]
          rw [h1, smul_mul_assoc, map_smul]; rfl }
    let lam : K →ₗ[E] E :=
      { toFun := fun a => (dualEquiv τ hτ).symm (lamLin a)
        map_add' := fun a₁ a₂ => by
          apply (dualEquiv τ hτ).injective
          rw [map_add, (dualEquiv τ hτ).apply_symm_apply, (dualEquiv τ hτ).apply_symm_apply,
              (dualEquiv τ hτ).apply_symm_apply]
          ext x; simp [lamLin, mul_add]
        map_smul' := fun e a => by
          apply (dualEquiv τ hτ).injective
          rw [(dualEquiv τ hτ).apply_symm_apply]
          ext x
          have h1 := LinearMap.congr_fun ((dualEquiv τ hτ).apply_symm_apply (lamLin a)) (x * e)
          simp only [lamLin, dualEquiv_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
            Algebra.smul_def, map_mul] at h1 ⊢
          rw [show algebraMap E K x * (algebraMap E K e * a) = algebraMap E K x * algebraMap E K e * a by ring,
              ← h1]
          congr 1; simp [RingHom.id_apply]; ring }
    have hlam_spec : ∀ (a : K) (x : E), bit (algebraMap E K x * a) = τ (lam a * x) := fun a x => by
      change lamLin a x = (dualEquiv τ hτ) ((dualEquiv τ hτ).symm (lamLin a)) x
      rw [(dualEquiv τ hτ).apply_symm_apply]
    have hlam_ne : lam ≠ 0 := by
      intro h0
      apply hbit; ext a
      have := hlam_spec a 1
      rw [h0, LinearMap.zero_apply, zero_mul, map_zero, map_one, one_mul] at this
      exact this
    have hPhi_restrict : ∀ (a : Fin 4 → K) (x : E),
        Phi bit a (algebraMap E K x) = Phi τ (fun i => lam (a i)) x := fun a x => by
      ext i; simp only [Phi_apply]; rw [mul_comm (a i), hlam_spec]

    let GoodA := Finset.univ.filter (fun a : Fin 4 → K =>
      Delta a = 0 ∧ ∀ z ∈ Y, qForm (Phi bit a z⁻¹) = 1)
    let setOf : (Fin 4 → K) → Finset K := fun a => Finset.univ.filter (fun z : K => qForm (Phi bit a z⁻¹) = 1)

    have hGoodA_props : ∀ a ∈ GoodA,
        Function.Surjective (Phi bit a) ∧
        LinearIndependent F a ∧
        setOf a ∈ MaxSets ∧
        ∃ f ∈ Legal, ∃ π : Equiv.Perm (Fin 5),
          Phi τ (fun i => lam (a i)) = (permLin π).comp (phiStd hd B f) := by
      intro a ha
      have ⟨hΔa, haY⟩ := (Finset.mem_filter.mp ha).2
      have haC : ∀ x ∈ cRaw hd B, qForm (Phi τ (fun i => lam (a i)) x) = 1 := by
        intro x hx
        rw [← hPhi_restrict]
        have hzY : algebraMap E K x⁻¹ ∈ Y := Finset.mem_image.mpr
          ⟨x⁻¹, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)), rfl⟩
        have h := haY _ hzY
        rwa [← map_inv₀, inv_inv] at h
      obtain ⟨f, π, hφ⟩ := classify_sat_cRaw hd B (Phi τ (fun i => lam (a i))) haC
      have hf_legal : f ∈ Legal := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_, fun e he => ?_⟩
        · rw [← phiStd_unary_iff hd B f p, ← permLin_qForm π]
          change qForm (((permLin π).comp (phiStd hd B f)) (unaryRaw hd B p)) = 1
          rw [← hφ, ← hPhi_restrict]
          have hzY : algebraMap E K (unary p) ∈ Y := Finset.mem_image.mpr
            ⟨unary p, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)), rfl⟩
          have h := haY _ hzY
          simpa [unary, ← map_inv₀] using h
        · rw [← phiStd_edge_iff hd B f e, ← permLin_qForm π]
          change qForm (((permLin π).comp (phiStd hd B f)) (edgeRaw hd B e)) = 1
          rw [← hφ, ← hPhi_restrict]
          have hzY : algebraMap E K (edge e) ∈ Y := Finset.mem_image.mpr
            ⟨edge e, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩), rfl⟩
          have h := haY _ hzY
          simpa [edge, ← map_inv₀] using h
      have hsurj : Function.Surjective (Phi bit a) := by
        intro v
        obtain ⟨x, hx⟩ := (phiStd_surj hd B f) (permLin π⁻¹ v)
        refine ⟨algebraMap E K x, ?_⟩
        rw [hPhi_restrict, LinearMap.congr_fun hφ x]
        change permLin π (phiStd hd B f x) = v
        rw [hx, ← permLin_mul, mul_inv_cancel, permLin_one]
      have hli : LinearIndependent F a := (Phi_surj_iff_linIndep bit hbit a).mp hsurj
      have hmaxS : setOf a ∈ MaxSets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_, ?_⟩, ?_⟩
        · simp [setOf, qForm_zero]
        · exact (servesJ_iff_Delta_zero basis bit hbit hk_odd (setOf a) (by simp [setOf, qForm_zero])).mpr
            ⟨a, hΔa, fun z hz => (Finset.mem_filter.mp hz).2⟩
        · intro z hz0 hznot hserv
          have h0ins : (0 : K) ∉ insert z (setOf a) := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hz0.symm, by simp [setOf, qForm_zero]⟩
          obtain ⟨a', _, ha'⟩ := (servesJ_iff_Delta_zero basis bit hbit hk_odd _ h0ins).mp hserv
          have himp : ∀ x : K, qForm (Phi bit a x) = 1 → qForm (Phi bit a' x) = 1 := by
            intro x hx
            have hx0 : x ≠ 0 := fun h => by rw [h, map_zero, qForm_zero] at hx; exact zero_ne_one hx
            have := ha' x⁻¹ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [inv_inv]⟩))
            rwa [inv_inv] at this
          have hback := maximal_zero (Phi bit a) (Phi bit a') hsurj himp z⁻¹ (ha' z (Finset.mem_insert_self _ _))
          exact hznot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hback⟩)
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, haY z hz⟩
      exact ⟨hsurj, hli, hmaxS, f, hf_legal, π, hφ⟩

    have hGoodA_eq_12N : GoodA.card = 12 * MaxSets.card := by
      have hmap : ∀ a ∈ GoodA, setOf a ∈ MaxSets := fun a ha => (hGoodA_props a ha).2.2.1
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      have hfib12 : ∀ S ∈ MaxSets, (GoodA.filter (fun a => setOf a = S)).card = 12 := by
        intro S hS
        have ⟨⟨h0S, hservS, hmaxS⟩, hYS⟩ := (Finset.mem_filter.mp hS).2
        obtain ⟨a0, hΔ0, ha0S⟩ := (servesJ_iff_Delta_zero basis bit hbit hk_odd S h0S).mp hservS
        have ha0_good : a0 ∈ GoodA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ0, fun z hz => ha0S z (hYS hz)⟩
        have ⟨hsurj0, hli0, _, _, _, _, _⟩ := hGoodA_props a0 ha0_good
        have hS_eq : setOf a0 = S := by
          ext z
          simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hqz
            have hz0 : z ≠ 0 := fun h => by rw [h] at hqz; simp [qForm_zero] at hqz
            by_contra hznot
            apply hmaxS z hz0 hznot
            have h0ins : (0 : K) ∉ insert z S := by simp [hz0.symm, h0S]
            exact (servesJ_iff_Delta_zero basis bit hbit hk_odd _ h0ins).mpr ⟨a0, hΔ0, fun w hw => by
              rcases Finset.mem_insert.mp hw with rfl | hw; exact hqz; exact ha0S w hw⟩
          · exact ha0S z

        rw [← card_cosetVec_zero]
        have hact_bij : (Finset.univ.filter (fun π : Equiv.Perm (Fin 5) => cosetVec π = 0)).card =
            (GoodA.filter (fun a => setOf a = S)).card := by
          refine Finset.card_bij (fun π _ => actPerm π a0) ?_ ?_ ?_
          · intro π hπ
            have hc0 : cosetVec π = 0 := (Finset.mem_filter.mp hπ).2
            have hΔ : Delta (actPerm π a0) = 0 := by
              rw [Delta_actPerm, hΔ0, zero_add]
              have : ∑ j : Fin 4, cosetVec π j • a0 j = 0 := by simp [hc0]
              rw [this]; ring
            have hset : setOf (actPerm π a0) = S := by
              rw [← hS_eq]; ext z
              simp only [setOf, Finset.mem_filter, Finset.mem_univ, true_and, Phi_actPerm, permLin_qForm]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ, fun z hz => ?_⟩, hset⟩
            have := ha0S z (hYS hz)
            rwa [Phi_actPerm, permLin_qForm]
          · intro π₁ _ π₂ _ heq
            have hphi : ∀ x : K, permLin π₁ (Phi bit a0 x) = permLin π₂ (Phi bit a0 x) := fun x => by
              rw [← Phi_actPerm, ← Phi_actPerm, heq]
            exact permMat_inj (by
              ext i j
              obtain ⟨x, hx⟩ := hsurj0 (Pi.single j 1)
              have := congrFun (hphi x) i
              rw [hx, permLin_apply, permLin_apply] at this
              simpa [Matrix.mulVec_single] using this)
          · intro a ha
            have ha_good : a ∈ GoodA := (Finset.mem_filter.mp ha).1
            have hset_a : setOf a = S := (Finset.mem_filter.mp ha).2
            have hΔa : Delta a = 0 := (Finset.mem_filter.mp ha_good).2.1
            have hq_eq : ∀ x : K, qForm (Phi bit a x) = qForm (Phi bit a0 x) := by
              intro x
              by_cases hx0 : x = 0
              · subst hx0; simp [qForm_zero]
              · apply z2_eq
                have h1 : x⁻¹ ∈ setOf a ↔ x⁻¹ ∈ setOf a0 := by rw [hset_a, hS_eq]
                simpa [setOf, inv_inv] using h1
            obtain ⟨_, π, hπ⟩ := same_form (Phi bit a0) (Phi bit a) hsurj0 hq_eq
            have ha_eq : a = actPerm π a0 := by
              funext i
              apply (dualEquiv bit hbit).injective
              ext x
              have := congrFun (hπ x) i
              rw [← Phi_actPerm] at this
              simpa [dualEquiv_apply, Phi_apply] using this
            have hc0 : cosetVec π = 0 := by
              have hsq0 : (∑ j : Fin 4, cosetVec π j • a0 j) ^ 2 = 0 := by
                have h1 := Delta_actPerm π a0
                rw [← ha_eq, hΔa, hΔ0, zero_add] at h1
                exact h1.symm
              have hlin0 : ∑ j : Fin 4, cosetVec π j • a0 j = 0 := by
                rcases mul_eq_zero.mp (by rwa [sq] at hsq0) with h | h <;> exact h
              funext j
              exact Fintype.linearIndependent_iff.mp hli0 (cosetVec π) hlin0 j
            exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0⟩, ha_eq.symm⟩
        exact hact_bij.symm
      rw [Finset.sum_congr rfl hfib12, Finset.sum_const, smul_eq_mul, mul_comm]

    have hGoodA_eq_120 : GoodA.card =
        120 * (2 ^ k - 2 ^ d) * (2 ^ d) ^ (2 * (m - 2)) * Legal.card := by
      let bOf : (Fin n → QCol) → Equiv.Perm (Fin 5) → (Fin 4 → E) := fun f π i =>
        (dualEquiv τ hτ).symm ((LinearMap.proj i).comp ((permLin π).comp (phiStd hd B f)))
      have hbOf_phi : ∀ f π x, Phi τ (bOf f π) x = permLin π (phiStd hd B f x) := fun f π x => by
        ext i
        change (dualEquiv τ hτ) (bOf f π i) x = _
        dsimp only [bOf]
        rw [(dualEquiv τ hτ).apply_symm_apply]
        rfl
      have hbOf_act : ∀ f π, bOf f π = actPerm π (bOf f 1) := fun f π => by
        funext i
        apply (dualEquiv τ hτ).injective
        ext x
        have h1 := congrFun (hbOf_phi f π x) i
        have h2 := congrFun (Phi_actPerm τ π (bOf f 1) x) i
        rw [hbOf_phi, permLin_one] at h2
        simpa [dualEquiv_apply, Phi_apply] using h1.trans h2.symm
      have hbOf_inj : ∀ f₁ π₁ f₂ π₂, bOf f₁ π₁ = bOf f₂ π₂ → f₁ = f₂ ∧ π₁ = π₂ := by
        intro f₁ π₁ f₂ π₂ heq
        apply phiStd_orbit_inj hd B
        apply LinearMap.ext; intro x
        have := hbOf_phi f₁ π₁ x
        rw [heq, hbOf_phi] at this
        exact this.symm
      let Pairs := Legal ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin 5)))
      have hPairs_card : Pairs.card = 120 * Legal.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        have hfac : Nat.factorial 5 = 120 := by decide
        rw [hfac]; ring

      have hex_pair : ∀ a ∈ GoodA, ∃ p ∈ Pairs, (fun i => lam (a i)) = bOf p.1 p.2 := by
        intro a ha
        obtain ⟨_, _, _, f, hf, π, hφ⟩ := hGoodA_props a ha
        refine ⟨(f, π), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, ?_⟩
        funext i
        apply (dualEquiv τ hτ).injective
        ext x
        have h1 := congrFun (LinearMap.congr_fun hφ x) i
        have h2 := congrFun (hbOf_phi f π x) i
        simpa [dualEquiv_apply, Phi_apply] using h1.trans h2.symm

      let Bset : Finset (Fin 4 → E) := Pairs.image (fun p => bOf p.1 p.2)
      have hBset_card : Bset.card = 120 * Legal.card := by
        rw [Finset.card_image_of_injOn, hPairs_card]
        intro p₁ _ p₂ _ h
        have ⟨hf, hπ⟩ := hbOf_inj p₁.1 p₁.2 p₂.1 p₂.2 h
        exact Prod.ext hf hπ
      have hmap : ∀ a ∈ GoodA, (fun i => lam (a i)) ∈ Bset := by
        intro a ha
        obtain ⟨p, hp, heq⟩ := hex_pair a ha
        exact Finset.mem_image.mpr ⟨p, hp, heq.symm⟩
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      have hfib_b : ∀ b ∈ Bset, (GoodA.filter (fun a => (fun i => lam (a i)) = b)).card =
          (2 ^ k - 2 ^ d) * (2 ^ d) ^ (2 * (m - 2)) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨⟨f, π⟩, hp, rfl⟩
        have hf : f ∈ Legal := (Finset.mem_product.mp hp).1
        have ⟨hU_f, hA_f⟩ := (Finset.mem_filter.mp hf).2
        have hsurj_b : Function.Surjective (Phi τ (bOf f π)) := by
          intro v
          obtain ⟨x, hx⟩ := (phiStd_surj hd B f) (permLin π⁻¹ v)
          refine ⟨x, ?_⟩
          rw [hbOf_phi, hx, ← permLin_mul, mul_inv_cancel, permLin_one]
        have hli_b : LinearIndependent F (bOf f π) := (Phi_surj_iff_linIndep τ hτ _).mp hsurj_b
        have hb0_ne : bOf f π 0 ≠ 0 := hli_b.ne_zero 0
        have hΔb_ne : Delta (bOf f π) ≠ 0 := by
          rw [hbOf_act f π]
          exact hB_good f (bOf f 1) (fun x => by rw [hbOf_phi, permLin_one]) π
        have hfilt_eq : GoodA.filter (fun a => (fun i => lam (a i)) = bOf f π) =
            Finset.univ.filter (fun a : Fin 4 → K => Delta a = 0 ∧ ∀ i : Fin 4, lam (a i) = bOf f π i) := by
          ext a
          simp only [GoodA, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]
          constructor
          · rintro ⟨⟨hΔa, _⟩, hlam_a⟩; exact ⟨hΔa, hlam_a⟩
          · rintro ⟨hΔa, hlam_a⟩
            refine ⟨⟨hΔa, fun z hz => ?_⟩, hlam_a⟩
            rcases Finset.mem_image.mp hz with ⟨e, he, rfl⟩
            rw [← map_inv₀, hPhi_restrict]
            have hphi_a : Phi τ (fun i => lam (a i)) e⁻¹ = permLin π (phiStd hd B f e⁻¹) := by
              have : (fun i => lam (a i)) = bOf f π := funext hlam_a
              rw [this, hbOf_phi]
            rw [hphi_a, permLin_qForm]
            simp only [Finset.mem_union] at he
            rcases he with (he | he) | he
            · rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
              rw [inv_inv]; exact phiStd_sat_cRaw hd B f x hx
            · rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
              simp only [unary, inv_inv]
              exact (phiStd_unary_iff hd B f p).mpr (hU_f p hp)
            · rcases Finset.mem_image.mp he with ⟨ed, hed, rfl⟩
              simp only [edge, inv_inv]
              exact (phiStd_edge_iff hd B f ed).mpr (hA_f ed hed)
        rw [hfilt_eq]
        exact card_extensions_fixed_b hm3 lam hlam_ne (bOf f π) hb0_ne hΔb_ne
      rw [Finset.sum_congr rfl hfib_b, Finset.sum_const, smul_eq_mul, hBset_card]
      ring
    rw [hGoodA_eq_12N] at hGoodA_eq_120
    have h12 : 12 * MaxSets.card =
        12 * (10 * (2 ^ k - 2 ^ d) * (2 ^ d) ^ (2 * (m - 2)) * Legal.card) := by
      rw [hGoodA_eq_120]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) h12

end ProbAndExtensions

end PEqualNP.Outside.L_meta_60896_aux

theorem PEqualNP.Outside.L_meta_60896 : (
let nonlinear := fun (g : PEqualNP.CircuitLowerBounds.Gate) =>
  (g.inputs.length == 2) &&
  xor (xor (g.op.eval [false, false]) (g.op.eval [false, true]))
      (xor (g.op.eval [true, false]) (g.op.eval [true, true]))
let depths := fun (width : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
  C.gates.foldl (fun (ds : List ℕ) g =>
    ds ++ [(g.inputs.map (fun a => ds.getD a 0)).foldr max 0 + (nonlinear g).toNat])
    (List.replicate width 0)
let fits := fun (n m q : ℕ) (G : Fin q → Fin n → Fin m → Bool) (t : ℕ) =>
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin q → ℕ),
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (n+m) C ∧
    (∀ g ∈ C.gates, g.inputs.length ≤ 2) ∧ C.gates.countP nonlinear ≤ t ∧
    ∀ j : Fin q, (depths (n+m) C).getD (tap j) 0 ≤ 1 ∧
      PEqualNP.Represents.Represents (G j) ⟨C.gates, tap j⟩

let F := ZMod 2
let serves := fun (J : Type) [Field J] [DecidableEq J] [Algebra F J] [FiniteDimensional F J]
    (basis : Module.Basis (Fin (Module.finrank F J)) F J) (bit : J →ₗ[F] F) (Y : Finset J) =>
    let k := Module.finrank F J
    let n := k+1
    let point : Fin n → J := Fin.cases 0 basis
    let mult := fun (z : J) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : J) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
    (0 : K) ∉ Z ∧ serves K basis bit Z ∧
      ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves K basis bit (insert z Z)
  ∀ (E : Type) [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    [Algebra E K] [IsScalarTower F E K] [FiniteDimensional E K],
    let d := Module.finrank F E
    let m := Module.finrank E K
    ∀ n : ℕ, 4*n+5 ≤ d → d % 2 = 1 → m % 2 = 1 → 3 ≤ m →
      let Q := F × F
      let Pair := {e : Fin n × Fin n // e.1 < e.2}
      let Edge := Pair × Equiv.Perm Q
      let q : ℕ := 2^d
      ∃ (C : Finset E) (unary : Fin n × Q → E) (edge : Edge → E),
        C.card = 10+20*n+4*(d-(4+4*n)) ∧ (∀ z ∈ C, z ≠ 0) ∧
        Function.Injective unary ∧ Function.Injective edge ∧
        (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
        (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
        (∀ (eBasis : Module.Basis (Fin d) F E) (eBit : E →ₗ[F] F), eBit ≠ 0 → ¬ serves E eBasis eBit C) ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
            let Y := (C ∪ U.image unary ∪ A.image edge).image (algebraMap E K)
            let N := Nat.card {S : Finset K // maximal basis bit S ∧ Y ⊆ S}
            let L := Nat.card {f : Fin n → Q //
              (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)}
            N = 10*(2^k-q)*q^(2*(m-2))*L) := by
  intro nonlinear depths fits F serves K _ _ _ _ k maximal E _ _ _ _ _ _ _ d m n hd hd_odd hm_odd hm3 Q Pair Edge q
  exact PEqualNP.Outside.L_meta_60896_aux.main_thm K E n hd hd_odd hm_odd hm3
