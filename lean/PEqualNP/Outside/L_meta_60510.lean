import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60510_aux.M29768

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


theorem bridge_29768 : (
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
  exact final basis bit hbit odd s Z hZ

end PEqualNP.Outside.L_meta_60510_aux.M29768


namespace PEqualNP.Outside.L_meta_60510_aux

open Finset

private abbrev B4 := Bool × Bool × Bool × Bool

private def bZero : B4 := (false, false, false, false)
private def b1 : B4 := (true, false, false, false)
private def b2 : B4 := (false, true, false, false)
private def b3 : B4 := (true, true, false, false)
private def b4 : B4 := (false, false, true, false)
private def b6 : B4 := (false, true, true, false)
private def b8 : B4 := (false, false, false, true)
private def b10 : B4 := (false, true, false, true)

private def badd (x y : B4) : B4 :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2.1 y.2.2.1, xor x.2.2.2 y.2.2.2)

private def bsmul (c : ZMod 2) (x : B4) : B4 :=
  if c = 1 then x else bZero

private def Qb (v : B4) : Bool :=
  xor (xor (xor v.1 v.2.1) (v.1 && v.2.1)) (v.2.2.1 && v.2.2.2)

private def z2b (x : ZMod 2) : Bool := x == 1
private def b2z (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma z2b_add (x y : ZMod 2) : z2b (x + y) = xor (z2b x) (z2b y) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma z2b_b2z (b : Bool) : z2b (b2z b) = b := by
  cases b <;> decide

private lemma z2b_Q (a b c d : ZMod 2) :
    (a + (b + (a * b - c * d)) ≠ 0) ↔ Qb (z2b a, z2b b, z2b c, z2b d) = true := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma badd_zero_left (x : B4) : badd bZero x = x := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma badd_zero_right (x : B4) : badd x bZero = x := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma badd_comm (x y : B4) : badd x y = badd y x := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  simp [badd, Bool.xor_comm]

private lemma badd_assoc (x y z : B4) : badd (badd x y) z = badd x (badd y z) := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  rcases z with ⟨a3, b3, c3, d3⟩
  simp [badd]

private lemma badd_self (x : B4) : badd x x = bZero := by
  rcases x with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma bsmul_add (c1 c2 : ZMod 2) (x : B4) :
    bsmul (c1 + c2) x = badd (bsmul c1 x) (bsmul c2 x) := by
  rcases zmod2_eq_zero_or_one c1 with rfl | rfl <;> rcases zmod2_eq_zero_or_one c2 with rfl | rfl
  · change bsmul 0 x = badd (bsmul 0 x) (bsmul 0 x); simp [bsmul, badd_zero_left]
  · change bsmul 1 x = badd (bsmul 0 x) (bsmul 1 x); simp [bsmul, badd_zero_left]
  · change bsmul 1 x = badd (bsmul 1 x) (bsmul 0 x); simp [bsmul, badd_zero_right]
  · change bsmul 0 x = badd (bsmul 1 x) (bsmul 1 x); simp [bsmul, badd_self]

private lemma badd_ite_xor (p q : Bool) (m : B4) :
    badd (if p then m else bZero) (if q then m else bZero) = if xor p q then m else bZero := by
  cases p <;> cases q <;> simp [badd_zero_left, badd_zero_right, badd_self]

private lemma badd_four_swap (a b c d : B4) :
    badd (badd a b) (badd c d) = badd (badd a c) (badd b d) := by
  rw [badd_assoc, ← badd_assoc b c d, badd_comm b c, badd_assoc, ← badd_assoc]

private def lin4 (m0 m1 m2 m3 : B4) (v : B4) : B4 :=
  badd (badd (if v.1 then m0 else bZero) (if v.2.1 then m1 else bZero))
       (badd (if v.2.2.1 then m2 else bZero) (if v.2.2.2 then m3 else bZero))

private def onesB4 : Finset B4 := Finset.univ.filter (fun b => Qb b = true)
private def shiftsB4 : Finset B4 := {b2, b3, b6, b10}

private lemma onesB4_card : onesB4.card = 10 := by decide
private lemma shiftsB4_card : shiftsB4.card = 4 := by decide
private lemma bZero_notMem_onesB4 : bZero ∉ onesB4 := by decide
private lemma bZero_notMem_shiftsB4 : bZero ∉ shiftsB4 := by decide
private lemma b1_ne_bZero : b1 ≠ bZero := by decide
private lemma b4_ne_bZero : b4 ≠ bZero := by decide
private lemma b1_ne_b4 : b1 ≠ b4 := by decide
private lemma b1_notMem_shiftsB4 : b1 ∉ shiftsB4 := by decide
private lemma b4_notMem_shiftsB4 : b4 ∉ shiftsB4 := by decide
private lemma Qb_bZero : Qb bZero = false := by decide
private lemma Qb_b1 : Qb b1 = true := by decide
private lemma Qb_b4 : Qb b4 = false := by decide
private lemma Qb_b1_b4 : Qb (badd b1 b4) = true := by decide
private lemma Qb_shifts : ∀ s ∈ shiftsB4, Qb s = true ∧ Qb (badd b1 s) = true := by decide

private lemma shifts_pin_set : ∀ y : B4, (∀ s ∈ shiftsB4, Qb (badd y s) = true) → y = bZero ∨ y = b1 := by
  decide

private lemma lin4_zero (m0 m1 m2 m3 : B4) : lin4 m0 m1 m2 m3 bZero = bZero := by
  rfl

private lemma lin4_add (m0 m1 m2 m3 x y : B4) :
    lin4 m0 m1 m2 m3 (badd x y) = badd (lin4 m0 m1 m2 m3 x) (lin4 m0 m1 m2 m3 y) := by
  rcases x with ⟨x0, x1, x2, x3⟩
  rcases y with ⟨y0, y1, y2, y3⟩
  simp only [lin4]
  change badd (badd (if xor x0 y0 then m0 else bZero) (if xor x1 y1 then m1 else bZero))
              (badd (if xor x2 y2 then m2 else bZero) (if xor x3 y3 then m3 else bZero)) = _
  symm
  rw [badd_four_swap]
  congr 1 <;> rw [badd_four_swap, badd_ite_xor, badd_ite_xor]

private lemma lin4_id (v : B4) : lin4 b1 b2 b4 b8 v = v := by
  rcases v with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private lemma lin4_isometry_aux :
    ∀ m0 ∈ onesB4, ∀ m1 ∈ onesB4, Qb (badd m0 m1) = true →
    ∀ m2 : B4, Qb (badd m0 m2) = true → Qb (badd m1 m2) = true → Qb (badd (badd m0 m1) m2) = true →
    ∀ m3 : B4, Qb (badd m0 m3) = true → Qb (badd m1 m3) = true → Qb (badd (badd m0 m1) m3) = true →
      Qb (badd m2 m3) = true →
      (∀ v : B4, Qb (lin4 m0 m1 m2 m3 v) = Qb v) ∧
      (∀ v1 v2 : B4, lin4 m0 m1 m2 m3 v1 = lin4 m0 m1 m2 m3 v2 → v1 = v2) := by
  decide

private lemma lin4_isometry (m0 m1 m2 m3 : B4)
    (h : ∀ v ∈ onesB4, Qb (lin4 m0 m1 m2 m3 v) = true) :
    (∀ v : B4, Qb (lin4 m0 m1 m2 m3 v) = Qb v) ∧
    Function.Bijective (lin4 m0 m1 m2 m3) := by
  have hm0 : m0 ∈ onesB4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lin4, b1, badd_zero_left, badd_zero_right] using h b1 (by decide)⟩
  have hm1 : m1 ∈ onesB4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [lin4, b2, badd_zero_left, badd_zero_right] using h b2 (by decide)⟩
  have hm01 : Qb (badd m0 m1) = true := by simpa [lin4, b3, badd_zero_left, badd_zero_right] using h b3 (by decide)
  have hm02 : Qb (badd m0 m2) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, false, true, false) (by decide)
  have hm12 : Qb (badd m1 m2) = true := by simpa [lin4, b6, badd_zero_left, badd_zero_right] using h b6 (by decide)
  have hm012 : Qb (badd (badd m0 m1) m2) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, true, true, false) (by decide)
  have hm03 : Qb (badd m0 m3) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, false, false, true) (by decide)
  have hm13 : Qb (badd m1 m3) = true := by simpa [lin4, b10, badd_zero_left, badd_zero_right] using h b10 (by decide)
  have hm013 : Qb (badd (badd m0 m1) m3) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (true, true, false, true) (by decide)
  have hm23 : Qb (badd m2 m3) = true := by simpa [lin4, badd_zero_left, badd_zero_right] using h (false, false, true, true) (by decide)
  obtain ⟨hQ, hinj⟩ := lin4_isometry_aux m0 hm0 m1 hm1 hm01 m2 hm02 hm12 hm012 m3 hm03 hm13 hm013 hm23
  exact ⟨hQ, hinj, Finite.injective_iff_surjective.mp hinj⟩

private def J0 : Finset (Fin 1 × Fin 2) := {(0, 0)}
private def J1 : Finset (Fin 1 × Fin 2) := {(0, 1)}
private def J01 : Finset (Fin 1 × Fin 2) := {(0, 0), (0, 1)}

private lemma filter_one :
    ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = ({0} : Finset (Fin 1)))) = {J0, J1, J01} := by
  decide

private lemma det_J0 (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    Matrix.det (Matrix.submatrix H (fun i : ↥J0 => i.val) (fun j : ↥J0 => j.val)) =
      H (0, 0) (0, 0) := by
  let e : ↥J0 ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨(0, 0), by decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        have h : x = (0, 0) := by simpa [J0] using hx
        subst h; rfl
      right_inv := fun i => by fin_cases i; rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
  rfl

private lemma det_J1 (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    Matrix.det (Matrix.submatrix H (fun i : ↥J1 => i.val) (fun j : ↥J1 => j.val)) =
      H (0, 1) (0, 1) := by
  let e : ↥J1 ≃ Fin 1 :=
    { toFun := fun _ => 0
      invFun := fun _ => ⟨(0, 1), by decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        have h : x = (0, 1) := by simpa [J1] using hx
        subst h; rfl
      right_inv := fun i => by fin_cases i; rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
  rfl

private lemma det_J01 (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    Matrix.det (Matrix.submatrix H (fun i : ↥J01 => i.val) (fun j : ↥J01 => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) - H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
  let e : ↥J01 ≃ Fin 2 :=
    { toFun := fun x => x.val.2
      invFun := fun j => ⟨(0, j), by fin_cases j <;> decide⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases x with ⟨a, b⟩
        have ha : a = 0 := Fin.eq_zero a
        subst ha
        fin_cases b <;> rfl
      right_inv := fun j => by fin_cases j <;> rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
  rfl

private lemma minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) (ZMod 2)) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)),
        Matrix.det (Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val))) ≠ 0) ↔
    Qb (z2b (H (0, 0) (0, 0)), z2b (H (0, 1) (0, 1)),
        z2b (H (0, 0) (0, 1)), z2b (H (0, 1) (0, 0))) = true := by
  have hU_eq : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y
      have hx0 : x = 0 := Fin.eq_zero x
      have hy0 : y = 0 := Fin.eq_zero y
      subst hx0; subst hy0
      simp [hx]
    · rintro rfl
      exact ⟨0, by simp⟩
  constructor
  · rintro ⟨U, hU, hne⟩
    rw [(hU_eq U).mp hU, filter_one] at hne
    have h01 : J0 ∉ ({J1, J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    have h12 : J1 ∉ ({J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      det_J0, det_J1, det_J01] at hne
    exact (z2b_Q _ _ _ _).mp hne
  · intro hQ
    refine ⟨{0}, ⟨0, by simp⟩, ?_⟩
    rw [filter_one]
    have h01 : J0 ∉ ({J1, J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    have h12 : J1 ∉ ({J01} : Finset (Finset (Fin 1 × Fin 2))) := by decide
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton,
      det_J0, det_J1, det_J01]
    exact (z2b_Q _ _ _ _).mpr hQ

private def Lmap {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x : K) : B4 :=
  (z2b (f (0, 0) (x * u (0, 0))), z2b (f (0, 1) (x * u (0, 1))),
   z2b (f (0, 0) (x * u (0, 1))), z2b (f (0, 1) (x * u (0, 0))))

private lemma Lmap_zero {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) :
    Lmap u f 0 = bZero := by
  simp [Lmap, bZero, z2b]

private lemma Lmap_add {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (x y : K) :
    Lmap u f (x + y) = badd (Lmap u f x) (Lmap u f y) := by
  simp only [Lmap, badd, add_mul, map_add, z2b_add]

private lemma Lmap_smul {K : Type} [Field K] [Algebra (ZMod 2) K]
    (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)) (c : ZMod 2) (x : K) :
    Lmap u f (c • x) = bsmul c (Lmap u f x) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, Lmap_zero]; rfl
  · rw [one_smul]; rfl

private lemma exists_disjoint_multiplier {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] (k : ℕ) (basis : Module.Basis (Fin k) (ZMod 2) K)
    (m : ℕ) (v : Fin (m + 1) → K) (hm : 2 * (m + 1) ≤ k)
    (hv : LinearIndependent (ZMod 2) v) :
    ∃ u1 : K, LinearIndependent (ZMod 2)
      (Sum.elim (fun i : Fin (m + 1) => v i * (1 : K)) (fun i : Fin (m + 1) => v i * u1)) := by
  haveI : Fintype K := Fintype.ofEquiv (Fin k → ZMod 2) basis.equivFun.symm
  have hcardK : Fintype.card K = 2 ^ k := by
    rw [Fintype.card_congr basis.equivFun.toEquiv]; simp
  let evalV : (Fin (m + 1) → ZMod 2) → K := fun c => ∑ i, c i • v i
  have heval_inj : Function.Injective evalV := by
    intro c1 c2 heq
    have h0 : ∑ i, (c1 i - c2 i) • v i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    funext i
    exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hv) _ h0 i)
  let Vfin : Finset K := Finset.univ.image evalV
  have hVcard : Vfin.card = 2 ^ (m + 1) := by
    rw [Finset.card_image_of_injective _ heval_inj]; simp
  have h0mem : (0 : K) ∈ Vfin := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [evalV]⟩
  let Vnz : Finset K := Vfin.erase 0
  have hVnz : Vnz.card = 2 ^ (m + 1) - 1 := by
    rw [Finset.card_erase_of_mem h0mem, hVcard]
  let Bad : Finset K := insert 0 ((Vnz ×ˢ Vnz).image (fun p => p.1 * p.2⁻¹))
  have hBad_lt : Bad.card < (Finset.univ : Finset K).card := by
    have h1 : Bad.card ≤ 1 + ((Vnz ×ˢ Vnz).image (fun p => p.1 * p.2⁻¹)).card := by
      calc Bad.card ≤ ((Vnz ×ˢ Vnz).image (fun p => p.1 * p.2⁻¹)).card + 1 :=
            Finset.card_insert_le _ _
        _ = 1 + ((Vnz ×ˢ Vnz).image (fun p => p.1 * p.2⁻¹)).card := by omega
    have h2 : ((Vnz ×ˢ Vnz).image (fun p => p.1 * p.2⁻¹)).card ≤ Vnz.card * Vnz.card := by
      calc ((Vnz ×ˢ Vnz).image (fun p => p.1 * p.2⁻¹)).card
          ≤ (Vnz ×ˢ Vnz).card := Finset.card_image_le
        _ = Vnz.card * Vnz.card := Finset.card_product _ _
    have hN : 2 ≤ 2 ^ (m + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hsq : 1 + (2 ^ (m + 1) - 1) * (2 ^ (m + 1) - 1) < 2 ^ (m + 1) * 2 ^ (m + 1) := by
      set N := 2 ^ (m + 1)
      have hNm1 : N = (N - 1) + 1 := by omega
      nlinarith
    have hpow : 2 ^ (m + 1) * 2 ^ (m + 1) ≤ 2 ^ k := by
      rw [← pow_add, show (m + 1) + (m + 1) = 2 * (m + 1) by omega]
      exact Nat.pow_le_pow_right (by norm_num) hm
    rw [hVnz] at h2
    rw [Finset.card_univ, hcardK]
    omega
  obtain ⟨u1, _, hu1⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
  refine ⟨u1, Fintype.linearIndependent_iff.mpr ?_⟩
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  simp only [Sum.elim_inl, Sum.elim_inr, mul_one] at hg
  have hr : ∑ i : Fin (m + 1), g (Sum.inr i) • (v i * u1) =
      (∑ i : Fin (m + 1), g (Sum.inr i) • v i) * u1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => (smul_mul_assoc (g (Sum.inr i)) (v i) u1).symm)
  rw [hr] at hg
  set x : K := evalV (fun i => g (Sum.inl i))
  set y : K := evalV (fun i => g (Sum.inr i))
  have hxy : y * u1 = -x := eq_neg_of_add_eq_zero_right hg
  have hnegx_mem : -x ∈ Vfin := by
    refine Finset.mem_image.mpr ⟨fun i => g (Sum.inl i), Finset.mem_univ _, ?_⟩
    have h2 : x + x = 0 := by
      dsimp only [x, evalV]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [← add_smul]
      have hci : g (Sum.inl i) + g (Sum.inl i) = 0 := by
        rcases zmod2_eq_zero_or_one (g (Sum.inl i)) with h | h <;> rw [h] <;> decide
      rw [hci, zero_smul]
    exact eq_neg_of_add_eq_zero_left h2
  have hy_mem : y ∈ Vfin := Finset.mem_image.mpr ⟨fun i => g (Sum.inr i), Finset.mem_univ _, rfl⟩
  have hy0 : y = 0 := by
    by_contra hyne
    have hy_nz : y ∈ Vnz := Finset.mem_erase.mpr ⟨hyne, hy_mem⟩
    by_cases hx0 : -x = 0
    · rw [hx0] at hxy
      have hu0 : u1 = 0 := (mul_eq_zero.mp hxy).resolve_left hyne
      exact hu1 (hu0 ▸ Finset.mem_insert_self 0 _)
    · have hx_nz : -x ∈ Vnz := Finset.mem_erase.mpr ⟨hx0, hnegx_mem⟩
      have hu_eq : u1 = (-x) * y⁻¹ := by
        calc u1 = y⁻¹ * (y * u1) := by rw [inv_mul_cancel_left₀ hyne]
          _ = y⁻¹ * (-x) := by rw [hxy]
          _ = (-x) * y⁻¹ := mul_comm _ _
      exact hu1 (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(-x, y), Finset.mem_product.mpr ⟨hx_nz, hy_nz⟩, hu_eq.symm⟩))
  have hx0 : x = 0 := by rw [hy0, zero_mul] at hxy; exact neg_eq_zero.mp hxy.symm
  have hgl : ∀ i, g (Sum.inl i) = 0 := (Fintype.linearIndependent_iff.mp hv) _ hx0
  have hgr : ∀ i, g (Sum.inr i) = 0 := (Fintype.linearIndependent_iff.mp hv) _ hy0
  rintro (i | i)
  · exact hgl i
  · exact hgr i

private lemma exists_linear_on_li {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ι : Type*} {w : ι → V} (hw : LinearIndependent (ZMod 2) w) (target : ι → ZMod 2) :
    ∃ φ : V →ₗ[ZMod 2] ZMod 2, ∀ z, φ (w z) = target z := by
  let S := Submodule.span (ZMod 2) (Set.range w)
  let b : Module.Basis ι (ZMod 2) ↥S := Module.Basis.span hw
  let φ0 : ↥S →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) target
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend φ0
  refine ⟨φ, fun z => ?_⟩
  have hmem : w z ∈ S := Submodule.subset_span ⟨z, rfl⟩
  have hb : b z = ⟨w z, hmem⟩ := Module.Basis.span_apply hw z
  calc φ (w z) = (φ.comp S.subtype) ⟨w z, hmem⟩ := rfl
    _ = φ0 ⟨w z, hmem⟩ := by rw [hφ]
    _ = φ0 (b z) := by rw [hb]
    _ = target z := by simp [φ0]


section FourColorEdgePerm

private def b5 : B4 := (true, false, true, false)
private def b9 : B4 := (true, false, false, true)

private def S3 : Finset B4 := {b1, b2, b5, b9}
private def S5 : Finset B4 := {b2, b3, b6, b9}
private def S35 : Finset B4 := {b3, b5}

private lemma S3_card : S3.card = 4 := by decide
private lemma S5_card : S5.card = 4 := by decide
private lemma S35_card : S35.card = 2 := by decide

private lemma S3_pin : ∀ y : B4,
    (∀ s ∈ S3, Qb (badd y s) = true) ↔ (y = bZero ∨ y = b3) := by
  decide

private lemma S5_pin : ∀ y : B4,
    (∀ s ∈ S5, Qb (badd y s) = true) ↔ (y = bZero ∨ y = b5) := by
  decide

private lemma S35_pin (y1 y2 : B4)
    (h1 : y1 = bZero ∨ y1 = b3) (h2 : y2 = bZero ∨ y2 = b5) :
    (∀ s ∈ S35, Qb (badd (badd y1 y2) s) = true) ↔
      ((y1 = bZero ∧ y2 = bZero) ∨ (y1 = b3 ∧ y2 = b5)) := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide

private def encQ (q : ZMod 2 × ZMod 2) : B4 :=
  badd (bsmul q.1 b3) (bsmul q.2 b5)

private lemma encQ_add (p q : ZMod 2 × ZMod 2) :
    encQ (p + q) = badd (encQ p) (encQ q) := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  revert p1 p2 q1 q2; decide

private lemma encQ_inj : Function.Injective encQ := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
  revert p1 p2 q1 q2 h; decide

private lemma Qb_encQ_add (p q : ZMod 2 × ZMod 2) :
    Qb (badd (encQ p) (encQ q)) = true ↔ p ≠ q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  revert p1 p2 q1 q2; decide

private lemma badd_rot7 (a1 a2 a3 a4 a5 a6 a7 : B4) :
    badd a1 (badd a2 (badd a3 (badd a4 (badd a5 (badd a6 a7))))) =
    badd a5 (badd a6 (badd a1 (badd a2 (badd a3 (badd a4 a7))))) := by
  have hmove : ∀ x y z : B4, badd x (badd y z) = badd y (badd x z) := by
    intro x y z; rw [← badd_assoc, badd_comm x y, badd_assoc]
  calc badd a1 (badd a2 (badd a3 (badd a4 (badd a5 (badd a6 a7)))))
      = badd a1 (badd a2 (badd a3 (badd a5 (badd a4 (badd a6 a7))))) := by rw [hmove a4 a5]
    _ = badd a1 (badd a2 (badd a5 (badd a3 (badd a4 (badd a6 a7))))) := by rw [hmove a3 a5]
    _ = badd a1 (badd a5 (badd a2 (badd a3 (badd a4 (badd a6 a7))))) := by rw [hmove a2 a5]
    _ = badd a5 (badd a1 (badd a2 (badd a3 (badd a4 (badd a6 a7))))) := by rw [hmove a1 a5]
    _ = badd a5 (badd a1 (badd a2 (badd a3 (badd a6 (badd a4 a7))))) := by rw [hmove a4 a6]
    _ = badd a5 (badd a1 (badd a2 (badd a6 (badd a3 (badd a4 a7))))) := by rw [hmove a3 a6]
    _ = badd a5 (badd a1 (badd a6 (badd a2 (badd a3 (badd a4 a7))))) := by rw [hmove a2 a6]
    _ = badd a5 (badd a6 (badd a1 (badd a2 (badd a3 (badd a4 a7))))) := by rw [hmove a1 a6]

private lemma zmod2_prod_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  rcases x with ⟨a, b⟩; revert a b; decide

private lemma permQ_sum_zero (σ : Equiv.Perm (ZMod 2 × ZMod 2)) :
    σ (0, 0) + σ (1, 0) + σ (0, 1) + σ (1, 1) = (0, 0) := by
  have hsum_all : ∑ x : ZMod 2 × ZMod 2, x = (0, 0) := by decide
  have hcomp : ∑ x : ZMod 2 × ZMod 2, σ x = (0, 0) := by
    rw [Equiv.sum_comp σ (fun x => x), hsum_all]
  have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by
    decide
  rw [huniv] at hcomp
  have h0 : ((0 : ZMod 2), (0 : ZMod 2)) ∉ ({(1, 0), (0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  have h1 : ((1 : ZMod 2), (0 : ZMod 2)) ∉ ({(0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  have h2 : ((0 : ZMod 2), (1 : ZMod 2)) ∉ ({(1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hcomp
  simpa only [add_assoc] using hcomp

private lemma zmod2_four_solve : ∀ a b c d : ZMod 2,
    a + b + c + d = 0 → d = (b + a) + (c + a) + a := by
  decide

private lemma permQ_affine (σ : Equiv.Perm (ZMod 2 × ZMod 2)) (x : ZMod 2 × ZMod 2) :
    let c := σ (0, 0)
    let m0 := σ (1, 0) + c
    let m1 := σ (0, 1) + c
    σ x = (x.1 * m0.1 + x.2 * m1.1 + c.1, x.1 * m0.2 + x.2 * m1.2 + c.2) := by
  dsimp only
  have hz : ∀ a : ZMod 2, a + a = 0 := by decide
  rcases x with ⟨x0, x1⟩
  rcases zmod2_eq_zero_or_one x0 with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one x1 with rfl | rfl
  · simp
  · ext <;> simp [add_assoc, hz]
  · ext <;> simp [add_assoc, hz]
  · have hsum := permQ_sum_zero σ
    have h1 : (σ (0, 0)).1 + (σ (1, 0)).1 + (σ (0, 1)).1 + (σ (1, 1)).1 = 0 :=
      congrArg Prod.fst hsum
    have h2 : (σ (0, 0)).2 + (σ (1, 0)).2 + (σ (0, 1)).2 + (σ (1, 1)).2 = 0 :=
      congrArg Prod.snd hsum
    ext
    · simp only [one_mul, Prod.fst_add]
      exact zmod2_four_solve _ _ _ _ h1
    · simp only [one_mul, Prod.snd_add]
      exact zmod2_four_solve _ _ _ _ h2

private lemma permQ_m0_ne_zero (σ : Equiv.Perm (ZMod 2 × ZMod 2)) :
    σ (1, 0) + σ (0, 0) ≠ (0, 0) := by
  intro h
  have heq : σ (1, 0) = σ (0, 0) := by
    have h1 := congrArg (fun p => p + σ (0, 0)) h
    simp only [add_assoc, zmod2_prod_add_self, add_zero] at h1
    change σ (1, 0) = (0 : ZMod 2 × ZMod 2) + σ (0, 0) at h1
    rwa [zero_add] at h1
  exact absurd (σ.injective heq) (by decide)

private abbrev Idx (n : ℕ) := Fin 4 ⊕ (Fin n × Fin 2 × Fin 2)

private def eIdx (n : ℕ) : Idx n ≃ Fin (4 + 4 * n) where
  toFun
    | Sum.inl j => ⟨j.val, by omega⟩
    | Sum.inr (v, t, c) => ⟨4 + 4 * v.val + 2 * t.val + c.val, by omega⟩
  invFun i :=
    if h : i.val < 4 then Sum.inl ⟨i.val, h⟩
    else Sum.inr (⟨(i.val - 4) / 4, by omega⟩,
                  ⟨((i.val - 4) % 4) / 2, by omega⟩,
                  ⟨(i.val - 4) % 2, by omega⟩)
  left_inv x := by
    rcases x with j | ⟨v, t, c⟩
    · simp [j.isLt]
    · have hge : ¬ (4 + 4 * v.val + 2 * t.val + c.val < 4) := by omega
      simp only [hge, ↓reduceDIte]
      congr 1
      apply Prod.ext
      · apply Fin.ext; dsimp only; omega
      · apply Prod.ext <;> (apply Fin.ext; dsimp only; omega)
  right_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

private def bCoord (b : B4) : Fin 4 → ZMod 2
  | 0 => b2z b.1
  | 1 => b2z b.2.1
  | 2 => b2z b.2.2.1
  | 3 => b2z b.2.2.2

private lemma bCoord_inj : Function.Injective bCoord := by
  rintro ⟨a1, b1', c1, d1⟩ ⟨a2, b2', c2, d2⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [bCoord] at h0 h1 h2 h3
  cases a1 <;> cases a2 <;> cases b1' <;> cases b2' <;>
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
  simp_all [b2z]

private def ancW (n : ℕ) (b : B4) : Idx n → ZMod 2 :=
  Sum.elim (bCoord b) (fun _ => 0)

private def dirW (n : ℕ) (v : Fin n) (t c : Fin 2) : Idx n → ZMod 2 :=
  Sum.elim (fun _ => 0) (fun p => if p = (v, t, c) then 1 else 0)

private def unaryW (n : ℕ) (p : Fin n × (ZMod 2 × ZMod 2)) : Idx n → ZMod 2 :=
  dirW n p.1 0 0 + dirW n p.1 1 1 + ancW n (encQ p.2)

private def edgeW (n : ℕ) (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)) :
    Idx n → ZMod 2 :=
  let u := e.1.val.1
  let v := e.1.val.2
  let σ := e.2
  let c := σ (0, 0)
  let m0 := σ (1, 0) + c
  let m1 := σ (0, 1) + c
  m0.1 • dirW n u 0 0 + m0.2 • dirW n u 0 1 +
  m1.1 • dirW n u 1 0 + m1.2 • dirW n u 1 1 +
  dirW n v 0 0 + dirW n v 1 1 + ancW n (encQ c)

private def evalC {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (w : Idx n → ZMod 2) : K :=
  ∑ idx : Idx n, w idx • bv idx

private lemma evalC_inj {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv) :
    Function.Injective (evalC bv) := by
  intro w1 w2 h
  have h0 : ∑ idx : Idx n, (w1 idx - w2 idx) • bv idx = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  funext idx
  exact sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hbv) _ h0 idx)

private lemma evalC_zero {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : evalC bv 0 = 0 := by
  simp [evalC]

private lemma inv_evalC_ne_zero {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv)
    {w : Idx n → ZMod 2} (hw : w ≠ 0) : (evalC bv w)⁻¹ ≠ 0 := by
  intro h0
  exact hw (evalC_inj hbv ((inv_eq_zero.mp h0).trans (evalC_zero bv).symm))

private lemma evalC_add {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (w1 w2 : Idx n → ZMod 2) :
    evalC bv (w1 + w2) = evalC bv w1 + evalC bv w2 := by
  dsimp only [evalC]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro idx _; simp [add_smul]

private lemma evalC_smul {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (c : ZMod 2) (w : Idx n → ZMod 2) :
    evalC bv (c • w) = c • evalC bv w := by
  dsimp only [evalC]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro idx _; simp [smul_smul]

private lemma evalC_dir {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (v : Fin n) (t c : Fin 2) :
    evalC bv (dirW n v t c) = bv (Sum.inr (v, t, c)) := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hl : ∑ j : Fin 4, dirW n v t c (Sum.inl j) • bv (Sum.inl j) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp [dirW]
  rw [hl, zero_add]
  rw [Finset.sum_eq_single (v, t, c)]
  · simp [dirW]
  · intro p _ hne; simp [dirW, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma bsmul_b2z' (c : Bool) (m : B4) : bsmul (b2z c) m = if c then m else bZero := by
  cases c <;> rfl

private lemma bsmul_mul_B4 (c d : ZMod 2) (x : B4) :
    bsmul c (bsmul d x) = bsmul (c * d) x := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;>
  rcases zmod2_eq_zero_or_one d with rfl | rfl <;> simp [bsmul]

private lemma L_evalC_anc {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (L : K → B4) (hLadd : ∀ x y, L (x + y) = badd (L x) (L y))
    (hLsmul : ∀ (c : ZMod 2) (x : K), L (c • x) = bsmul c (L x))
    (bv : Idx n → K) (b : B4) :
    L (evalC bv (ancW n b)) =
      lin4 (L (bv (Sum.inl 0))) (L (bv (Sum.inl 1))) (L (bv (Sum.inl 2))) (L (bv (Sum.inl 3))) b := by
  dsimp only [evalC]
  rw [Fintype.sum_sum_type]
  have hr : ∑ p : Fin n × Fin 2 × Fin 2, ancW n b (Sum.inr p) • bv (Sum.inr p) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [ancW]
  rw [hr, add_zero, Fin.sum_univ_four]
  simp only [ancW, Sum.elim_inl, bCoord, hLadd, hLsmul, bsmul_b2z', lin4]
  rw [badd_assoc]

private lemma ancW_inr (n : ℕ) (b : B4) (p : Fin n × Fin 2 × Fin 2) :
    ancW n b (Sum.inr p) = 0 := rfl

private lemma g1_inr (n : ℕ) (v : Fin n) (t : Fin 2) (s : B4) (p : Fin n × Fin 2 × Fin 2) :
    (dirW n v t 0 + ancW n s) (Sum.inr p) = if p = (v, t, 0) then 1 else 0 := by
  simp [dirW, ancW]

private lemma g2_inr (n : ℕ) (v : Fin n) (t : Fin 2) (s : B4) (p : Fin n × Fin 2 × Fin 2) :
    (dirW n v t 1 + ancW n s) (Sum.inr p) = if p = (v, t, 1) then 1 else 0 := by
  simp [dirW, ancW]

private lemma g3_inr (n : ℕ) (v : Fin n) (t : Fin 2) (s : B4) (p : Fin n × Fin 2 × Fin 2) :
    (dirW n v t 0 + dirW n v t 1 + ancW n s) (Sum.inr p) =
      (if p = (v, t, 0) then 1 else 0) + (if p = (v, t, 1) then 1 else 0) := by
  simp [dirW, ancW]

private lemma un_inr (n : ℕ) (p : Fin n × (ZMod 2 × ZMod 2)) (q : Fin n × Fin 2 × Fin 2) :
    unaryW n p (Sum.inr q) =
      (if q = (p.1, 0, 0) then 1 else 0) + (if q = (p.1, 1, 1) then 1 else 0) := by
  simp [unaryW, dirW, ancW]

private lemma ed_inr (n : ℕ)
    (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2))
    (q : Fin n × Fin 2 × Fin 2) :
    let u := e.1.val.1; let v := e.1.val.2; let σ := e.2
    let c := σ (0, 0); let m0 := σ (1, 0) + c; let m1 := σ (0, 1) + c
    edgeW n e (Sum.inr q) =
      m0.1 * (if q = (u, 0, 0) then 1 else 0) + m0.2 * (if q = (u, 0, 1) then 1 else 0) +
      m1.1 * (if q = (u, 1, 0) then 1 else 0) + m1.2 * (if q = (u, 1, 1) then 1 else 0) +
      (if q = (v, 0, 0) then 1 else 0) + (if q = (v, 1, 1) then 1 else 0) := by
  simp [edgeW, dirW, ancW, smul_eq_mul]

private def C_anc {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  onesB4.image (fun b => (evalC bv (ancW n b))⁻¹)

private def C_g1 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ S3).image
    (fun x => (evalC bv (dirW n x.1 x.2.1 0 + ancW n x.2.2))⁻¹)

private def C_g2 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ S5).image
    (fun x => (evalC bv (dirW n x.1 x.2.1 1 + ancW n x.2.2))⁻¹)

private def C_g3 {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin 2)) ×ˢ S35).image
    (fun x => (evalC bv (dirW n x.1 x.2.1 0 + dirW n x.1 x.2.1 1 + ancW n x.2.2))⁻¹)

private def C_all {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) : Finset K :=
  C_anc bv ∪ C_g1 bv ∪ C_g2 bv ∪ C_g3 bv

private def unaryOf {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (p : Fin n × (ZMod 2 × ZMod 2)) : K :=
  (evalC bv (unaryW n p))⁻¹

private def edgeOf {K : Type} [Field K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K) (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)) : K :=
  (evalC bv (edgeW n e))⁻¹

private lemma part_card_nz {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv) :
    (C_all bv).card = 10 + 20 * n ∧ ∀ z ∈ C_all bv, z ≠ 0 := by
  have hinj : Function.Injective (fun w : Idx n → ZMod 2 => (evalC bv w)⁻¹) :=
    inv_injective.comp (evalC_inj hbv)
  have hCanc : (C_anc bv).card = 10 := by
    rw [C_anc, Finset.card_image_of_injective, onesB4_card]
    intro b1 b2 h
    apply bCoord_inj; ext j; exact congrFun (hinj h) (Sum.inl j)
  have hCg1 : (C_g1 bv).card = 8 * n := by
    rw [C_g1, Finset.card_image_of_injective]
    · simp [Finset.card_product, S3_card]; ring
    · rintro ⟨v1, t1, s1⟩ ⟨v2, t2, s2⟩ h
      have hw := hinj h
      have h1 := congrFun hw (Sum.inr (v1, t1, 0))
      rw [g1_inr, g1_inr] at h1
      simp only [↓reduceIte] at h1
      have hvt : (v1, t1, (0 : Fin 2)) = (v2, t2, 0) := by
        by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
      rcases Prod.ext_iff.mp hvt with ⟨rfl, ht0⟩
      have : t1 = t2 := congrArg Prod.fst ht0
      subst this
      have hs : s1 = s2 := by
        apply bCoord_inj; ext j
        have := congrFun hw (Sum.inl j)
        simpa [dirW, ancW] using this
      rw [hs]
  have hCg2 : (C_g2 bv).card = 8 * n := by
    rw [C_g2, Finset.card_image_of_injective]
    · simp [Finset.card_product, S5_card]; ring
    · rintro ⟨v1, t1, s1⟩ ⟨v2, t2, s2⟩ h
      have hw := hinj h
      have h1 := congrFun hw (Sum.inr (v1, t1, 1))
      rw [g2_inr, g2_inr] at h1
      simp only [↓reduceIte] at h1
      have hvt : (v1, t1, (1 : Fin 2)) = (v2, t2, 1) := by
        by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
      rcases Prod.ext_iff.mp hvt with ⟨rfl, ht0⟩
      have : t1 = t2 := congrArg Prod.fst ht0
      subst this
      have hs : s1 = s2 := by
        apply bCoord_inj; ext j
        have := congrFun hw (Sum.inl j)
        simpa [dirW, ancW] using this
      rw [hs]
  have hCg3 : (C_g3 bv).card = 4 * n := by
    rw [C_g3, Finset.card_image_of_injective]
    · simp [Finset.card_product, S35_card]; ring
    · rintro ⟨v1, t1, s1⟩ ⟨v2, t2, s2⟩ h
      have hw := hinj h
      have h1 := congrFun hw (Sum.inr (v1, t1, 0))
      rw [g3_inr, g3_inr] at h1
      simp only [↓reduceIte, Prod.mk.injEq, show (0 : Fin 2) ≠ 1 by decide, and_false, add_zero] at h1
      have hvt : v1 = v2 ∧ t1 = t2 := by
        by_contra hne; simp [hne] at h1
      rcases hvt with ⟨rfl, rfl⟩
      have hs : s1 = s2 := by
        apply bCoord_inj; ext j
        have := congrFun hw (Sum.inl j)
        simpa [dirW, ancW] using this
      rw [hs]
  have hd_anc_g1 : Disjoint (C_anc bv) (C_g1 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v, t, 0))
    rw [g1_inr, ancW_inr] at hw; simp at hw
  have hd_anc_g2 : Disjoint (C_anc bv) (C_g2 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v, t, 1))
    rw [g2_inr, ancW_inr] at hw; simp at hw
  have hd_anc_g3 : Disjoint (C_anc bv) (C_g3 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v, t, 0))
    rw [g3_inr, ancW_inr] at hw; simp at hw
  have hd_g1_g2 : Disjoint (C_g1 bv) (C_g2 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨⟨v1, t1, s1⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, t2, s2⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v1, t1, 0))
    rw [g1_inr, g2_inr] at hw; simp at hw
  have hd_g1_g3 : Disjoint (C_g1 bv) (C_g3 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨⟨v1, t1, s1⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, t2, s2⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v2, t2, 1))
    rw [g1_inr, g3_inr] at hw; simp at hw
  have hd_g2_g3 : Disjoint (C_g2 bv) (C_g3 bv) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    obtain ⟨⟨v1, t1, s1⟩, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨⟨v2, t2, s2⟩, _, heq⟩ := Finset.mem_image.mp h2
    have hw := congrFun (hinj heq) (Sum.inr (v2, t2, 0))
    rw [g2_inr, g3_inr] at hw; simp at hw
  have hd12 : Disjoint (C_anc bv ∪ C_g1 bv) (C_g2 bv) :=
    Finset.disjoint_union_left.mpr ⟨hd_anc_g2, hd_g1_g2⟩
  have hd123 : Disjoint (C_anc bv ∪ C_g1 bv ∪ C_g2 bv) (C_g3 bv) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd_anc_g3, hd_g1_g3⟩, hd_g2_g3⟩
  constructor
  · rw [C_all, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_union_of_disjoint hd_anc_g1, hCanc, hCg1, hCg2, hCg3]
    omega
  · intro z hz
    simp only [C_all, Finset.mem_union] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0
      have hb0 : b = bZero := bCoord_inj (by
        ext j
        have := congrFun h0 (Sum.inl j)
        fin_cases j <;> simpa [ancW, bCoord, bZero, b2z] using this)
      subst hb0; exact bZero_notMem_onesB4 hb
    · obtain ⟨⟨v, t, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (v, t, 0)); rw [g1_inr] at this; simp at this
    · obtain ⟨⟨v, t, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (v, t, 1)); rw [g2_inr] at this; simp at this
    · obtain ⟨⟨v, t, s⟩, _, rfl⟩ := Finset.mem_image.mp hz
      apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (v, t, 0)); rw [g3_inr] at this; simp at this

private lemma part_inj_disj {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv) :
    Function.Injective (unaryOf bv) ∧
    Function.Injective (edgeOf bv) ∧
    (∀ p, unaryOf bv p ≠ 0 ∧ unaryOf bv p ∉ C_all bv) ∧
    (∀ e, edgeOf bv e ≠ 0 ∧ edgeOf bv e ∉ C_all bv ∧ ∀ p, edgeOf bv e ≠ unaryOf bv p) := by
  have hinj : Function.Injective (fun w : Idx n → ZMod 2 => (evalC bv w)⁻¹) :=
    inv_injective.comp (evalC_inj hbv)
  have hedge_supp : ∀ (e : {p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)),
      (∃ t c, edgeW n e (Sum.inr (e.1.val.1, t, c)) ≠ 0) ∧
      edgeW n e (Sum.inr (e.1.val.2, 0, 0)) = 1 ∧
      ∀ w : Fin n, w ≠ e.1.val.1 → w ≠ e.1.val.2 → ∀ t c, edgeW n e (Sum.inr (w, t, c)) = 0 := by
    intro e
    have huv : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    refine ⟨?_, ?_, ?_⟩
    · have hm0 := permQ_m0_ne_zero e.2
      by_cases h1 : (e.2 (1, 0) + e.2 (0, 0)).1 = 1
      · refine ⟨0, 0, ?_⟩
        rw [ed_inr]; simp [huv, h1]
      · have h2 : (e.2 (1, 0) + e.2 (0, 0)).2 = 1 := by
          rcases zmod2_eq_zero_or_one (e.2 (1, 0) + e.2 (0, 0)).1 with ha | ha
          · rcases zmod2_eq_zero_or_one (e.2 (1, 0) + e.2 (0, 0)).2 with hb | hb
            · exfalso; exact hm0 (Prod.ext ha hb)
            · exact hb
          · exact absurd ha h1
        refine ⟨0, 1, ?_⟩
        rw [ed_inr]; simp [huv, h2]
    · rw [ed_inr]; simp [huv.symm]
    · intro w hwu hwv t c
      rw [ed_inr]; simp [hwu, hwv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨v1, q1⟩ ⟨v2, q2⟩ h
    have hw := hinj h
    have h1 := congrFun hw (Sum.inr (v1, 0, 0))
    rw [un_inr, un_inr] at h1
    simp only [↓reduceIte, Prod.mk.injEq, show (0 : Fin 2) ≠ 1 by decide, and_false, add_zero] at h1
    have hv : v1 = v2 := by
      by_contra hne; rw [if_neg (by simp [hne])] at h1; exact absurd h1 (by decide)
    subst hv
    have hq : q1 = q2 := by
      apply encQ_inj; apply bCoord_inj; ext j
      have := congrFun hw (Sum.inl j); simpa [unaryW, dirW, ancW] using this
    rw [hq]
  · intro e1 e2 h
    have hw := hinj h
    rcases hedge_supp e1 with ⟨⟨tu1, cu1, hu1nz⟩, hv1nz, _⟩
    rcases hedge_supp e2 with ⟨_, _, hzero2⟩
    have hu1_in : e1.1.val.1 = e2.1.val.1 ∨ e1.1.val.1 = e2.1.val.2 := by
      by_contra hnot; push Not at hnot
      have h0 := hzero2 e1.1.val.1 hnot.1 hnot.2 tu1 cu1
      rw [← congrFun hw (Sum.inr (e1.1.val.1, tu1, cu1))] at h0
      exact hu1nz h0
    have hv1_in : e1.1.val.2 = e2.1.val.1 ∨ e1.1.val.2 = e2.1.val.2 := by
      by_contra hnot; push Not at hnot
      have h0 := hzero2 e1.1.val.2 hnot.1 hnot.2 0 0
      rw [← congrFun hw (Sum.inr (e1.1.val.2, 0, 0)), hv1nz] at h0
      exact absurd h0 (by decide)
    have hp1 : e1.1 = e2.1 := by
      apply Subtype.ext; apply Prod.ext
      · rcases hu1_in with h1 | h1 <;> rcases hv1_in with h2 | h2
        · exact h1
        · exact h1
        · exfalso; have ha := e1.1.property; have hb := e2.1.property
          rw [h1, h2] at ha; exact lt_asymm ha hb
        · exfalso; have ha := e1.1.property; rw [h1, h2] at ha; exact lt_irrefl _ ha
      · rcases hu1_in with h1 | h1 <;> rcases hv1_in with h2 | h2
        · exfalso; have ha := e1.1.property; rw [h1, h2] at ha; exact lt_irrefl _ ha
        · exact h2
        · exfalso; have ha := e1.1.property; have hb := e2.1.property
          rw [h1, h2] at ha; exact lt_asymm ha hb
        · exact h2
    rcases e1 with ⟨p1, σ1⟩; rcases e2 with ⟨p2, σ2⟩
    dsimp only at hp1; subst hp1
    have huv : p1.val.1 ≠ p1.val.2 := ne_of_lt p1.property
    have hc_eq : σ1 (0, 0) = σ2 (0, 0) := by
      apply encQ_inj; apply bCoord_inj; ext j
      have := congrFun hw (Sum.inl j); simpa [edgeW, dirW, ancW] using this
    have hread : ∀ (σ : Equiv.Perm (ZMod 2 × ZMod 2)),
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 0, 0)) = (σ (1, 0) + σ (0, 0)).1 ∧
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 0, 1)) = (σ (1, 0) + σ (0, 0)).2 ∧
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 1, 0)) = (σ (0, 1) + σ (0, 0)).1 ∧
        edgeW n (p1, σ) (Sum.inr (p1.val.1, 1, 1)) = (σ (0, 1) + σ (0, 0)).2 := by
      intro σ
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [ed_inr]; simp [huv])
    have hm0_eq : σ1 (1, 0) + σ1 (0, 0) = σ2 (1, 0) + σ2 (0, 0) := by
      apply Prod.ext
      · rw [← (hread σ1).1, ← (hread σ2).1]; exact congrFun hw (Sum.inr (p1.val.1, 0, 0))
      · rw [← (hread σ1).2.1, ← (hread σ2).2.1]; exact congrFun hw (Sum.inr (p1.val.1, 0, 1))
    have hm1_eq : σ1 (0, 1) + σ1 (0, 0) = σ2 (0, 1) + σ2 (0, 0) := by
      apply Prod.ext
      · rw [← (hread σ1).2.2.1, ← (hread σ2).2.2.1]; exact congrFun hw (Sum.inr (p1.val.1, 1, 0))
      · rw [← (hread σ1).2.2.2, ← (hread σ2).2.2.2]; exact congrFun hw (Sum.inr (p1.val.1, 1, 1))
    have hσ_eq : σ1 = σ2 := by
      apply Equiv.ext; intro x
      rw [permQ_affine σ1 x, permQ_affine σ2 x, hm0_eq, hm1_eq, hc_eq]
    rw [hσ_eq]
  · intro p
    constructor
    · apply inv_evalC_ne_zero hbv
      intro h0; have := congrFun h0 (Sum.inr (p.1, 0, 0)); rw [un_inr] at this; simp at this
    · intro hmem
      simp only [C_all, Finset.mem_union] at hmem
      rcases hmem with ((hmem | hmem) | hmem) | hmem
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (p.1, 0, 0))
        rw [ancW_inr, un_inr] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (p.1, 1, 1))
        rw [g1_inr, un_inr] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (p.1, 0, 0))
        rw [g2_inr, un_inr] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        have hw0 := congrFun (hinj heq) (Sum.inr (p.1, 0, 0))
        have hw1 := congrFun (hinj heq) (Sum.inr (p.1, 1, 1))
        rw [g3_inr, un_inr] at hw0 hw1
        simp only [↓reduceIte, Prod.mk.injEq, show (0 : Fin 2) ≠ 1 by decide,
          show (1 : Fin 2) ≠ 0 by decide, and_false, add_zero, zero_add] at hw0 hw1
        have ht0 : t = 0 := by
          by_contra hne; simp [Ne.symm hne] at hw0
        have ht1 : t = 1 := by
          by_contra hne; simp [Ne.symm hne] at hw1
        rw [ht0] at ht1; exact absurd ht1 (by decide)
  · intro e
    rcases hedge_supp e with ⟨⟨tu, cu, hunz⟩, hvnz, _⟩
    have huv : e.1.val.1 ≠ e.1.val.2 := ne_of_lt e.1.property
    refine ⟨?_, ?_, ?_⟩
    · apply inv_evalC_ne_zero hbv
      intro h0
      have := congrFun h0 (Sum.inr (e.1.val.2, 0, 0))
      rw [hvnz] at this; simp at this
    · intro hmem
      simp only [C_all, Finset.mem_union] at hmem
      rcases hmem with ((hmem | hmem) | hmem) | hmem
      · obtain ⟨b, _, heq⟩ := Finset.mem_image.mp hmem
        have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
        rw [ancW_inr, hvnz] at hw; simp at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        by_cases hv : v = e.1.val.2
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.1, tu, cu))
          rw [g1_inr] at hw; simp [hv, huv] at hw; exact hunz hw.symm
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
          rw [g1_inr, hvnz] at hw; simp [Ne.symm hv] at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        by_cases hv : v = e.1.val.2
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.1, tu, cu))
          rw [g2_inr] at hw; simp [hv, huv] at hw; exact hunz hw.symm
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
          rw [g2_inr, hvnz] at hw; simp [Ne.symm hv] at hw
      · obtain ⟨⟨v, t, s⟩, _, heq⟩ := Finset.mem_image.mp hmem
        by_cases hv : v = e.1.val.2
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.1, tu, cu))
          rw [g3_inr] at hw; simp [hv, huv] at hw; exact hunz hw.symm
        · have hw := congrFun (hinj heq) (Sum.inr (e.1.val.2, 0, 0))
          rw [g3_inr, hvnz] at hw; simp [Ne.symm hv] at hw
    · intro p heq
      have hw := hinj heq
      by_cases hv : p.1 = e.1.val.2
      · have h1 := congrFun hw (Sum.inr (e.1.val.1, tu, cu))
        rw [un_inr] at h1; simp [hv, huv] at h1; exact hunz h1
      · have h1 := congrFun hw (Sum.inr (e.1.val.2, 0, 0))
        rw [un_inr, hvnz] at h1; simp [Ne.symm hv] at h1

private lemma part_forward {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K] {n : ℕ}
    (bv : Idx n → K)
    (U : Finset (Fin n × (ZMod 2 × ZMod 2)))
    (A : Finset ({p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)))
    (u : Fin 1 × Fin 2 → K) (g : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2))
    (hY : ∀ z ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv),
      Qb (Lmap u g z⁻¹) = true) :
    ∃ f : Fin n → ZMod 2 × ZMod 2,
      (∀ p ∈ U, f p.1 ≠ p.2) ∧ ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1) := by
  let L : K → B4 := Lmap u g
  have hL0 : L 0 = bZero := Lmap_zero u g
  have hLadd : ∀ x y, L (x + y) = badd (L x) (L y) := Lmap_add u g
  have hLsmul : ∀ (c : ZMod 2) (x : K), L (c • x) = bsmul c (L x) := Lmap_smul u g
  let m0 := L (bv (Sum.inl 0))
  let m1 := L (bv (Sum.inl 1))
  let m2 := L (bv (Sum.inl 2))
  let m3 := L (bv (Sum.inl 3))
  have hLanc : ∀ b : B4, L (evalC bv (ancW n b)) = lin4 m0 m1 m2 m3 b :=
    fun b => L_evalC_anc L hLadd hLsmul bv b
  have hones : ∀ b ∈ onesB4, Qb (lin4 m0 m1 m2 m3 b) = true := by
    intro b hb
    rw [← hLanc b]
    have hz : (evalC bv (ancW n b))⁻¹ ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hb)))))
    have hq := hY _ hz
    rwa [inv_inv] at hq
  obtain ⟨hΦQ, hΦbij⟩ := lin4_isometry m0 m1 m2 m3 hones
  let Φe : Equiv.Perm B4 := Equiv.ofBijective (lin4 m0 m1 m2 m3) hΦbij
  let L' : K → B4 := fun x => Φe.symm (L x)
  have hL'Q : ∀ x : K, Qb (L' x) = Qb (L x) := by
    intro x
    have h1 : Φe (L' x) = L x := Φe.apply_symm_apply (L x)
    rw [← h1]; exact (hΦQ (L' x)).symm
  have hL'0 : L' 0 = bZero := by
    apply Φe.injective; rw [Φe.apply_symm_apply, hL0]; exact (lin4_zero m0 m1 m2 m3).symm
  have hL'add : ∀ x y : K, L' (x + y) = badd (L' x) (L' y) := by
    intro x y
    apply Φe.injective
    rw [Φe.apply_symm_apply, hLadd]
    change badd (L x) (L y) = lin4 m0 m1 m2 m3 (badd (L' x) (L' y))
    rw [lin4_add]
    have hx : lin4 m0 m1 m2 m3 (L' x) = L x := Φe.apply_symm_apply (L x)
    have hy : lin4 m0 m1 m2 m3 (L' y) = L y := Φe.apply_symm_apply (L y)
    rw [hx, hy]
  have hL'smul : ∀ (c : ZMod 2) (x : K), L' (c • x) = bsmul c (L' x) := by
    intro c x
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, hL'0]; rfl
    · rw [one_smul]; rfl
  have hL'anc : ∀ b : B4, L' (evalC bv (ancW n b)) = b := by
    intro b; apply Φe.injective; rw [Φe.apply_symm_apply]; exact hLanc b
  have hY' : ∀ z ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv),
      Qb (L' z⁻¹) = true := fun z hz => by rw [hL'Q]; exact hY z hz
  have hpin : ∀ (v : Fin n) (t : Fin 2),
      (L' (bv (Sum.inr (v, t, 0))) = bZero ∧ L' (bv (Sum.inr (v, t, 1))) = bZero) ∨
      (L' (bv (Sum.inr (v, t, 0))) = b3 ∧ L' (bv (Sum.inr (v, t, 1))) = b5) := by
    intro v t
    have h0 : L' (bv (Sum.inr (v, t, 0))) = bZero ∨ L' (bv (Sum.inr (v, t, 0))) = b3 := by
      rw [← S3_pin]
      intro s hs
      have hz : (evalC bv (dirW n v t 0 + ancW n s))⁻¹ ∈
          C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
        exact Finset.mem_image.mpr ⟨(v, t, s),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩
      have hq := hY' _ hz
      rw [inv_inv, evalC_add, hL'add, evalC_dir, hL'anc] at hq
      exact hq
    have h1 : L' (bv (Sum.inr (v, t, 1))) = bZero ∨ L' (bv (Sum.inr (v, t, 1))) = b5 := by
      rw [← S5_pin]
      intro s hs
      have hz : (evalC bv (dirW n v t 1 + ancW n s))⁻¹ ∈
          C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))
        exact Finset.mem_image.mpr ⟨(v, t, s),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩
      have hq := hY' _ hz
      rw [inv_inv, evalC_add, hL'add, evalC_dir, hL'anc] at hq
      exact hq
    rw [← S35_pin _ _ h0 h1]
    intro s hs
    have hz : (evalC bv (dirW n v t 0 + dirW n v t 1 + ancW n s))⁻¹ ∈
        C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) := by
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
      exact Finset.mem_image.mpr ⟨(v, t, s),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩⟩, rfl⟩
    have hq := hY' _ hz
    rw [inv_inv, evalC_add, evalC_add, hL'add, hL'add, evalC_dir, evalC_dir, hL'anc] at hq
    exact hq
  let bitVal : Fin n → Fin 2 → ZMod 2 :=
    fun v t => if L' (bv (Sum.inr (v, t, 0))) = b3 then 1 else 0
  have hdir0 : ∀ v t, L' (bv (Sum.inr (v, t, 0))) = bsmul (bitVal v t) b3 := by
    intro v t
    rcases hpin v t with ⟨h0, _⟩ | ⟨h0, _⟩
    · have hne : bZero ≠ b3 := by decide
      simp [bitVal, h0, hne, bsmul]
    · simp [bitVal, h0, bsmul]
  have hdir1 : ∀ v t, L' (bv (Sum.inr (v, t, 1))) = bsmul (bitVal v t) b5 := by
    intro v t
    rcases hpin v t with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hne : bZero ≠ b3 := by decide
      simp [bitVal, h0, h1, hne, bsmul]
    · simp [bitVal, h0, h1, bsmul]
  let f : Fin n → ZMod 2 × ZMod 2 := fun v => (bitVal v 0, bitVal v 1)
  refine ⟨f, ?_, ?_⟩
  · intro p hp
    have hz : unaryOf bv p ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) :=
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))
    have hq := hY' _ hz
    dsimp only [unaryOf, unaryW] at hq
    rw [inv_inv, evalC_add, evalC_add, hL'add, hL'add, evalC_dir, evalC_dir,
      hL'anc, hdir0, hdir1] at hq
    exact (Qb_encQ_add (f p.1) p.2).mp hq
  · intro e he
    have hz : edgeOf bv e ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv) :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
    have hq := hY' _ hz
    let u0 := e.1.val.1; let v0 := e.1.val.2; let σ := e.2
    let c := σ (0, 0); let m0 := σ (1, 0) + c; let m1 := σ (0, 1) + c
    have hL'edge : L' (evalC bv (edgeW n e)) = badd (encQ (f v0)) (encQ (σ (f u0))) := by
      dsimp only [edgeW]
      simp only [evalC_add, evalC_smul, hL'add, hL'smul, evalC_dir, hL'anc, hdir0, hdir1,
        bsmul_mul_B4]
      have hpart0 : badd (bsmul (m0.1 * bitVal u0 0) b3) (bsmul (m0.2 * bitVal u0 0) b5) =
          encQ (bitVal u0 0 * m0.1, bitVal u0 0 * m0.2) := by
        simp only [encQ, mul_comm]
      have hpart1 : badd (bsmul (m1.1 * bitVal u0 1) b3) (bsmul (m1.2 * bitVal u0 1) b5) =
          encQ (bitVal u0 1 * m1.1, bitVal u0 1 * m1.2) := by
        simp only [encQ, mul_comm]
      have hpartv : badd (bsmul (bitVal v0 0) b3) (bsmul (bitVal v0 1) b5) = encQ (f v0) := rfl
      have hσ_eq : encQ (σ (f u0)) =
          badd (badd (encQ (bitVal u0 0 * m0.1, bitVal u0 0 * m0.2))
                     (encQ (bitVal u0 1 * m1.1, bitVal u0 1 * m1.2)))
               (encQ c) := by
        rw [permQ_affine σ (f u0), ← encQ_add, ← encQ_add]
        rfl
      rw [hσ_eq, ← hpart0, ← hpart1, ← hpartv]
      simp only [badd_assoc]
      exact badd_rot7 _ _ _ _ _ _ _
    dsimp only [edgeOf] at hq
    rw [inv_inv, hL'edge] at hq
    exact (Qb_encQ_add (f v0) (σ (f u0))).mp hq

private lemma part_backward {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod 2) K]
    [FiniteDimensional (ZMod 2) K] {k n : ℕ} (basis : Module.Basis (Fin k) (ZMod 2) K)
    (hkn : 2 * (4 + 4 * n) ≤ k) {bv : Idx n → K} (hbv : LinearIndependent (ZMod 2) bv)
    (U : Finset (Fin n × (ZMod 2 × ZMod 2)))
    (A : Finset ({p : Fin n × Fin n // p.1 < p.2} × Equiv.Perm (ZMod 2 × ZMod 2)))
    (f : Fin n → ZMod 2 × ZMod 2)
    (hU : ∀ p ∈ U, f p.1 ≠ p.2)
    (hA : ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)) :
    ∃ (u : Fin 1 × Fin 2 → K) (g : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2)),
      ∀ z ∈ C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv),
        Qb (Lmap u g z⁻¹) = true := by
  let vVec : Fin (3 + 4 * n + 1) → K :=
    fun i => bv ((eIdx n).symm ⟨i.val, by omega⟩)
  have hvVec_li : LinearIndependent (ZMod 2) vVec := by
    have hinj : Function.Injective (fun i : Fin (3 + 4 * n + 1) => (eIdx n).symm ⟨i.val, by omega⟩) := by
      intro i j h
      have := congrArg (fun x => (eIdx n x).val) h
      simp only [Equiv.apply_symm_apply] at this
      exact Fin.ext this
    exact hbv.comp _ hinj
  obtain ⟨u1, hu1_li⟩ := exists_disjoint_multiplier k basis (3 + 4 * n) vVec (by omega) hvVec_li
  let target : Idx n → B4
    | Sum.inl 0 => b1
    | Sum.inl 1 => b2
    | Sum.inl 2 => b4
    | Sum.inl 3 => b8
    | Sum.inr (v, 0, 0) => bsmul (f v).1 b3
    | Sum.inr (v, 0, 1) => bsmul (f v).1 b5
    | Sum.inr (v, 1, 0) => bsmul (f v).2 b3
    | Sum.inr (v, 1, 1) => bsmul (f v).2 b5
  let t0 : Fin (3 + 4 * n + 1) ⊕ Fin (3 + 4 * n + 1) → ZMod 2 :=
    Sum.elim (fun i => b2z (target ((eIdx n).symm ⟨i.val, by omega⟩)).1)
             (fun i => b2z (target ((eIdx n).symm ⟨i.val, by omega⟩)).2.2.1)
  let t1 : Fin (3 + 4 * n + 1) ⊕ Fin (3 + 4 * n + 1) → ZMod 2 :=
    Sum.elim (fun i => b2z (target ((eIdx n).symm ⟨i.val, by omega⟩)).2.2.2)
             (fun i => b2z (target ((eIdx n).symm ⟨i.val, by omega⟩)).2.1)
  obtain ⟨g0, hg0⟩ := exists_linear_on_li hu1_li t0
  obtain ⟨g1, hg1⟩ := exists_linear_on_li hu1_li t1
  let u : Fin 1 × Fin 2 → K := fun p => if p.2 = 0 then 1 else u1
  let g : Fin 1 × Fin 2 → (K →ₗ[ZMod 2] ZMod 2) := fun p => if p.2 = 0 then g0 else g1
  refine ⟨u, g, ?_⟩
  let L : K → B4 := Lmap u g
  have hLadd : ∀ x y, L (x + y) = badd (L x) (L y) := Lmap_add u g
  have hLsmul : ∀ (c : ZMod 2) (x : K), L (c • x) = bsmul c (L x) := Lmap_smul u g
  have hL_bv : ∀ idx : Idx n, L (bv idx) = target idx := by
    intro idx
    let i : Fin (3 + 4 * n + 1) := ⟨(eIdx n idx).val, by omega⟩
    have hv_eq : vVec i = bv idx := by
      dsimp only [vVec, i]
      have : (⟨(eIdx n idx).val, by omega⟩ : Fin (4 + 4 * n)) = eIdx n idx := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    have hidx_eq : (eIdx n).symm ⟨i.val, by omega⟩ = idx := by
      have : (⟨i.val, by omega⟩ : Fin (4 + 4 * n)) = eIdx n idx := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    have hg0_l : g0 (bv idx * 1) = b2z (target idx).1 := by
      rw [← hv_eq]; simpa [t0, hidx_eq] using hg0 (Sum.inl i)
    have hg0_r : g0 (bv idx * u1) = b2z (target idx).2.2.1 := by
      rw [← hv_eq]; simpa [t0, hidx_eq] using hg0 (Sum.inr i)
    have hg1_l : g1 (bv idx * 1) = b2z (target idx).2.2.2 := by
      rw [← hv_eq]; simpa [t1, hidx_eq] using hg1 (Sum.inl i)
    have hg1_r : g1 (bv idx * u1) = b2z (target idx).2.1 := by
      rw [← hv_eq]; simpa [t1, hidx_eq] using hg1 (Sum.inr i)
    simp only [L, Lmap, u, g, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide,
      hg0_l, hg0_r, hg1_l, hg1_r, z2b_b2z]
  have hL_anc : ∀ b : B4, L (evalC bv (ancW n b)) = b := by
    intro b
    rw [L_evalC_anc L hLadd hLsmul bv b, hL_bv, hL_bv, hL_bv, hL_bv]
    exact lin4_id b
  have hL_dir0 : ∀ v t, L (bv (Sum.inr (v, t, 0))) = bsmul (if t = 0 then (f v).1 else (f v).2) b3 := by
    intro v t; rw [hL_bv]; fin_cases t <;> rfl
  have hL_dir1 : ∀ v t, L (bv (Sum.inr (v, t, 1))) = bsmul (if t = 0 then (f v).1 else (f v).2) b5 := by
    intro v t; rw [hL_bv]; fin_cases t <;> rfl
  intro z hz
  simp only [C_all, C_anc, C_g1, C_g2, C_g3, Finset.mem_union, Finset.mem_image] at hz
  rcases hz with ((((⟨b, hb, rfl⟩ | ⟨⟨v, t, s⟩, hmem, rfl⟩) | ⟨⟨v, t, s⟩, hmem, rfl⟩) |
      ⟨⟨v, t, s⟩, hmem, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨e, he, rfl⟩
  · rw [inv_inv]; change Qb (L (evalC bv (ancW n b))) = true
    rw [hL_anc]; exact (Finset.mem_filter.mp hb).2
  · have hs : s ∈ S3 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    rw [inv_inv]; change Qb (L (evalC bv (dirW n v t 0 + ancW n s))) = true
    rw [evalC_add, hLadd, evalC_dir, hL_anc, hL_dir0]
    have hpin_s : bsmul (if t = 0 then (f v).1 else (f v).2) b3 = bZero ∨
        bsmul (if t = 0 then (f v).1 else (f v).2) b3 = b3 := by
      rcases zmod2_eq_zero_or_one (if t = 0 then (f v).1 else (f v).2) with h | h <;> simp [h, bsmul]
    exact (S3_pin _).mpr hpin_s s hs
  · have hs : s ∈ S5 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    rw [inv_inv]; change Qb (L (evalC bv (dirW n v t 1 + ancW n s))) = true
    rw [evalC_add, hLadd, evalC_dir, hL_anc, hL_dir1]
    have hpin_s : bsmul (if t = 0 then (f v).1 else (f v).2) b5 = bZero ∨
        bsmul (if t = 0 then (f v).1 else (f v).2) b5 = b5 := by
      rcases zmod2_eq_zero_or_one (if t = 0 then (f v).1 else (f v).2) with h | h <;> simp [h, bsmul]
    exact (S5_pin _).mpr hpin_s s hs
  · have hs : s ∈ S35 := (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
    rw [inv_inv]; change Qb (L (evalC bv (dirW n v t 0 + dirW n v t 1 + ancW n s))) = true
    rw [evalC_add, evalC_add, hLadd, hLadd, evalC_dir, evalC_dir, hL_anc, hL_dir0, hL_dir1]
    rcases zmod2_eq_zero_or_one (if t = 0 then (f v).1 else (f v).2) with h | h
    · rw [h]; exact ((S35_pin bZero bZero (Or.inl rfl) (Or.inl rfl)).mpr (Or.inl ⟨rfl, rfl⟩)) s hs
    · rw [h]; exact ((S35_pin b3 b5 (Or.inr rfl) (Or.inr rfl)).mpr (Or.inr ⟨rfl, rfl⟩)) s hs
  · rw [unaryOf, inv_inv]; change Qb (L (evalC bv (unaryW n p))) = true
    dsimp only [unaryW]
    rw [evalC_add, evalC_add, hLadd, hLadd, evalC_dir, evalC_dir, hL_anc, hL_dir0, hL_dir1]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    exact (Qb_encQ_add (f p.1) p.2).mpr (hU p hp)
  · rw [edgeOf, inv_inv]; change Qb (L (evalC bv (edgeW n e))) = true
    let u0 := e.1.val.1; let v0 := e.1.val.2; let σ := e.2
    let c := σ (0, 0); let m0 := σ (1, 0) + c; let m1 := σ (0, 1) + c
    have hLedge : L (evalC bv (edgeW n e)) = badd (encQ (f v0)) (encQ (σ (f u0))) := by
      dsimp only [edgeW]
      simp only [evalC_add, evalC_smul, hLadd, hLsmul, evalC_dir, hL_anc, hL_dir0, hL_dir1,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, bsmul_mul_B4]
      have hpart0 : badd (bsmul (m0.1 * (f u0).1) b3) (bsmul (m0.2 * (f u0).1) b5) =
          encQ ((f u0).1 * m0.1, (f u0).1 * m0.2) := by
        simp only [encQ, mul_comm]
      have hpart1 : badd (bsmul (m1.1 * (f u0).2) b3) (bsmul (m1.2 * (f u0).2) b5) =
          encQ ((f u0).2 * m1.1, (f u0).2 * m1.2) := by
        simp only [encQ, mul_comm]
      have hpartv : badd (bsmul (f v0).1 b3) (bsmul (f v0).2 b5) = encQ (f v0) := rfl
      have hσ_eq : encQ (σ (f u0)) =
          badd (badd (encQ ((f u0).1 * m0.1, (f u0).1 * m0.2))
                     (encQ ((f u0).2 * m1.1, (f u0).2 * m1.2)))
               (encQ c) := by
        rw [permQ_affine σ (f u0), ← encQ_add, ← encQ_add]
        rfl
      rw [hσ_eq, ← hpart0, ← hpart1, ← hpartv]
      simp only [badd_assoc]
      exact badd_rot7 _ _ _ _ _ _ _
    rw [hLedge]
    exact (Qb_encQ_add (f v0) (σ (f u0))).mpr (hA e he)

private theorem main_60510 :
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
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ n : ℕ, 2*(4+4*n) ≤ k →
    let Q := F × F
    let Pair := {e : Fin n × Fin n // e.1 < e.2}
    let Edge := Pair × Equiv.Perm Q
    ∃ (C : Finset K) (unary : Fin n × Q → K) (edge : Edge → K),
      C.card = 10+20*n ∧ (∀ z ∈ C, z ≠ 0) ∧
      Function.Injective unary ∧ Function.Injective edge ∧
      (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
      (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
          (serves basis bit (C ∪ U.image unary ∪ A.image edge) ↔
            ∃ f : Fin n → Q, (∀ p ∈ U, f p.1 ≠ p.2) ∧
              ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)) := by
  intro nonlinear depths fits F K _ _ _ _ k serves hk_odd n hkn Q Pair Edge
  let basis0 : Module.Basis (Fin k) F K := Module.finBasis F K
  have hNk : 4 + 4 * n ≤ k := by omega
  let bv : Idx n → K := fun idx => basis0 ⟨(eIdx n idx).val, lt_of_lt_of_le (eIdx n idx).isLt hNk⟩
  have hbv_li : LinearIndependent F bv := by
    have hinj : Function.Injective
        (fun idx : Idx n => (⟨(eIdx n idx).val, lt_of_lt_of_le (eIdx n idx).isLt hNk⟩ : Fin k)) := by
      intro a b h
      apply (eIdx n).injective
      exact Fin.ext (congrArg (Fin.val (n := k)) h)
    exact basis0.linearIndependent.comp _ hinj
  obtain ⟨hC_card, hC_nz⟩ := part_card_nz hbv_li
  obtain ⟨hun_inj, hed_inj, hun_disj, hed_disj⟩ := part_inj_disj hbv_li
  refine ⟨C_all bv, unaryOf bv, edgeOf bv, hC_card, hC_nz, hun_inj, hed_inj, hun_disj, hed_disj, ?_⟩
  intro basis bit hbit U A
  let Y : Finset K := C_all bv ∪ U.image (unaryOf bv) ∪ A.image (edgeOf bv)
  have h0Y : (0 : K) ∉ Y := by
    intro h0
    simp only [Y, Finset.mem_union, Finset.mem_image] at h0
    rcases h0 with (h0 | ⟨p, _, hp⟩) | ⟨e, _, he⟩
    · exact hC_nz 0 h0 rfl
    · exact (hun_disj p).1 hp
    · exact (hed_disj e).1 he
  have hbridge : serves basis bit Y ↔
      ∃ (u : Fin 1 × Fin 2 → K) (g : Fin 1 × Fin 2 → (K →ₗ[F] F)),
        ∀ z ∈ Y, Qb (Lmap u g z⁻¹) = true := by
    dsimp only [serves]
    rw [M29768.bridge_29768 K k basis bit hbit hk_odd 1 Y h0Y]
    constructor
    · rintro ⟨u, g, h⟩
      exact ⟨u, g, fun z hz => (minorSum_one_iff _).mp (h z hz)⟩
    · rintro ⟨u, g, h⟩
      exact ⟨u, g, fun z hz => (minorSum_one_iff _).mpr (h z hz)⟩
  rw [hbridge]
  constructor
  · rintro ⟨u, g, hY⟩
    exact part_forward bv U A u g hY
  · rintro ⟨f, hU, hA⟩
    exact part_backward basis hkn hbv_li U A f hU hA

end FourColorEdgePerm

end PEqualNP.Outside.L_meta_60510_aux

theorem PEqualNP.Outside.L_meta_60510 :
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
∀ (K : Type) [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K],
  let k := Module.finrank F K
  let serves := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Y : Finset K) =>
    let n := k+1
    let point : Fin n → K := Fin.cases 0 basis
    let mult := fun (z : K) (x y : Fin n) => decide (bit (z * point x * point y) ≠ 0)
    let residual := fun {g : ℕ} (T : Fin g → Fin n → Fin n → Bool) (S : Finset (Fin g))
        (z : K) (x y : Fin n) => xor (mult z x y) (((S.filter (fun i => T i x y)).card % 2) == 1)
    ∃ (p : ℕ) (T : Fin p → Fin n → Fin n → Bool),
      fits n n p T 1 ∧ ∀ z ∈ Y, ∃ S : Finset (Fin p),
        fits n n 1 (fun _ => residual T S z) (k/2)
  k % 2 = 1 → ∀ n : ℕ, 2*(4+4*n) ≤ k →
    let Q := F × F
    let Pair := {e : Fin n × Fin n // e.1 < e.2}
    let Edge := Pair × Equiv.Perm Q
    ∃ (C : Finset K) (unary : Fin n × Q → K) (edge : Edge → K),
      C.card = 10+20*n ∧ (∀ z ∈ C, z ≠ 0) ∧
      Function.Injective unary ∧ Function.Injective edge ∧
      (∀ p, unary p ≠ 0 ∧ unary p ∉ C) ∧
      (∀ e, edge e ≠ 0 ∧ edge e ∉ C ∧ ∀ p, edge e ≠ unary p) ∧
      ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
        ∀ (U : Finset (Fin n × Q)) (A : Finset Edge),
          (serves basis bit (C ∪ U.image unary ∪ A.image edge) ↔
            ∃ f : Fin n → Q, (∀ p ∈ U, f p.1 ≠ p.2) ∧
              ∀ e ∈ A, f e.1.val.2 ≠ e.2 (f e.1.val.1)) :=
  PEqualNP.Outside.L_meta_60510_aux.main_60510
