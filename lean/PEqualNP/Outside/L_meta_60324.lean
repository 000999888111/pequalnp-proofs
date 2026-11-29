import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60324_aux.L29768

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

end PEqualNP.Outside.L_meta_60324_aux.L29768

namespace PEqualNP.Outside.L_meta_60324_aux

lemma L29768_thm : (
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
  exact PEqualNP.Outside.L_meta_60324_aux.L29768.final basis bit hbit odd s Z hZ

end PEqualNP.Outside.L_meta_60324_aux


namespace PEqualNP.Outside.L_meta_60324_aux

noncomputable section

open scoped Classical

abbrev F := ZMod 2

lemma z2_cases (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma z2_mul_self (a : F) : a * a = a := by
  revert a; decide

lemma z2_add_self (a : F) : a + a = 0 := by
  revert a; decide

lemma z2_sub_eq_add (a b : F) : a - b = a + b := by
  revert a b; decide

lemma z2_mul_one_add_ne_zero (a b : F) : a * (1 + b) ≠ 0 ↔ a ≠ 0 ∧ b = 0 := by
  revert a b; decide

lemma minorSum_one_iff (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (let sub := fun (J : Finset (Fin 1 × Fin 2)) =>
      Matrix.submatrix H (fun i : ↥J => i.val) (fun j : ↥J => j.val)
     ∃ U : Finset (Fin 1), U.Nonempty ∧
      (∑ J ∈ ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
        (fun J => J.image Prod.fst = U)), Matrix.det (sub J)) ≠ 0) ↔
    (H (0, 0) (0, 0) + H (0, 1) (0, 1) +
     H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) ≠ 0) := by
  dsimp only
  have hU_eq : ∀ U : Finset (Fin 1), U.Nonempty ↔ U = {0} := by
    intro U
    constructor
    · rintro ⟨x, hx⟩
      ext y; fin_cases x; fin_cases y
      have hx0 : (0 : Fin 1) ∈ U := hx
      simp [hx0]
    · rintro rfl; exact ⟨0, by simp⟩
  have hfilt : ((Finset.univ : Finset (Fin 1 × Fin 2)).powerset.filter
      (fun J => J.image Prod.fst = {0})) =
      ({({(0, 0)} : Finset (Fin 1 × Fin 2)), {(0, 1)}, {(0, 0), (0, 1)}} :
        Finset (Finset (Fin 1 × Fin 2))) := by
    decide
  have hdet_single : ∀ p : Fin 1 × Fin 2,
      Matrix.det (Matrix.submatrix H (fun i : ↥({p} : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥({p} : Finset (Fin 1 × Fin 2)) => j.val)) = H p p := by
    intro p
    let e : Fin 1 ≃ ↥({p} : Finset (Fin 1 × Fin 2)) :=
      { toFun := fun _ => ⟨p, Finset.mem_singleton_self p⟩
        invFun := fun _ => 0
        left_inv := fun i => by fin_cases i; rfl
        right_inv := fun ⟨x, hx⟩ => Subtype.ext (Finset.mem_singleton.mp hx).symm }
    rw [← Matrix.det_reindex_self e.symm]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, e]
  have hdet_pair :
      Matrix.det (Matrix.submatrix H (fun i : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => i.val)
        (fun j : ↥({(0, 0), (0, 1)} : Finset (Fin 1 × Fin 2)) => j.val)) =
      H (0, 0) (0, 0) * H (0, 1) (0, 1) + H (0, 0) (0, 1) * H (0, 1) (0, 0) := by
    let S2 : Finset (Fin 1 × Fin 2) := {(0, 0), (0, 1)}
    let e : Fin 2 ≃ ↥S2 :=
      { toFun := fun i => if i = 0 then ⟨(0, 0), by simp [S2]⟩ else ⟨(0, 1), by simp [S2]⟩
        invFun := fun x => x.val.2
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun ⟨⟨a, b⟩, hx⟩ => by
          apply Subtype.ext; fin_cases a; fin_cases b <;> rfl }
    rw [← Matrix.det_reindex_self e.symm, Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, e,
      Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact z2_sub_eq_add _ _
  have hne1 : ({(0, 0)} : Finset (Fin 1 × Fin 2)) ∉
      ({{(0, 1)}, {(0, 0), (0, 1)}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  have hne2 : ({(0, 1)} : Finset (Fin 1 × Fin 2)) ∉
      ({{(0, 0), (0, 1)}} : Finset (Finset (Fin 1 × Fin 2))) := by decide
  constructor
  · rintro ⟨U, hU, hsum⟩
    rw [(hU_eq U).mp hU, hfilt] at hsum
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        hdet_single (0, 0), hdet_single (0, 1), hdet_pair] at hsum
    simpa [add_assoc] using hsum
  · intro hne
    refine ⟨{0}, ⟨0, by simp⟩, ?_⟩
    rw [hfilt, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton,
        hdet_single (0, 0), hdet_single (0, 1), hdet_pair]
    simpa [add_assoc] using hne

def Q4 {K : Type} [Field K] [Algebra F K] (a b c d : K →ₗ[F] F) (x : K) : F :=
  a x + d x + a x * d x + b x * c x

def mulLin {K : Type} [Field K] [Algebra F K] (u : K) (f : K →ₗ[F] F) : K →ₗ[F] F :=
  { toFun := fun x => f (x * u)
    map_add' := fun x y => by rw [add_mul, map_add]
    map_smul' := fun c x => by simp only [RingHom.id_apply, smul_mul_assoc, map_smul] }

def Q4uf {K : Type} [Field K] [Algebra F K]
    (u₀ u₁ : K) (f₀ f₁ : K →ₗ[F] F) (x : K) : F :=
  Q4 (mulLin u₀ f₀) (mulLin u₁ f₀) (mulLin u₀ f₁) (mulLin u₁ f₁) x

def admissible {K : Type} [Field K] [Algebra F K] (Y : Finset K) : Prop :=
  ∃ (u₀ u₁ : K) (f₀ f₁ : K →ₗ[F] F), ∀ z ∈ Y, Q4uf u₀ u₁ f₀ f₁ z⁻¹ ≠ 0

lemma admissible_mono {K : Type} [Field K] [Algebra F K] {Y₁ Y₂ : Finset K}
    (hsub : Y₁ ⊆ Y₂) (h : admissible Y₂) : admissible Y₁ := by
  rcases h with ⟨u₀, u₁, f₀, f₁, hf⟩
  exact ⟨u₀, u₁, f₀, f₁, fun z hz => hf z (hsub hz)⟩

lemma Q4uf_normalize {K : Type} [Field K] [Algebra F K]
    (u₀ u₁ : K) (f₀ f₁ : K →ₗ[F] F) :
    ∃ (v : K) (g₀ g₁ : K →ₗ[F] F), ∀ x : K, Q4uf u₀ u₁ f₀ f₁ x = Q4uf 1 v g₀ g₁ x := by
  by_cases hu : u₀ = 0
  · subst hu
    refine ⟨0, mulLin u₁ f₁, 0, ?_⟩
    intro x
    simp [Q4uf, Q4, mulLin]
  · refine ⟨u₀⁻¹ * u₁, mulLin u₀ f₀, mulLin u₀ f₁, ?_⟩
    intro x
    have h1 : mulLin 1 (mulLin u₀ f₀) x = mulLin u₀ f₀ x := by simp [mulLin]
    have h2 : mulLin 1 (mulLin u₀ f₁) x = mulLin u₀ f₁ x := by simp [mulLin]
    have h3 : mulLin (u₀⁻¹ * u₁) (mulLin u₀ f₀) x = mulLin u₁ f₀ x := by
      simp only [mulLin, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; field_simp [hu]
    have h4 : mulLin (u₀⁻¹ * u₁) (mulLin u₀ f₁) x = mulLin u₁ f₁ x := by
      simp only [mulLin, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1; field_simp [hu]
    simp only [Q4uf, Q4, h1, h2, h3, h4]

def isMaximal {K : Type} [Field K] [Algebra F K] [DecidableEq K] (S : Finset K) : Prop :=
  (0 : K) ∉ S ∧ admissible S ∧ ∀ z : K, z ≠ 0 → z ∉ S → ¬ admissible (insert z S)

def DegLe {k : ℕ} (d : ℕ) (f : (Fin k → F) → F) : Prop :=
  ∃ c : Finset (Fin k) → F, (∀ s, c s ≠ 0 → s.card ≤ d) ∧
    ∀ x, f x = ∑ s : Finset (Fin k), c s * ∏ i ∈ s, x i

lemma DegLe_mono {k d₁ d₂ : ℕ} {f : (Fin k → F) → F} (hle : d₁ ≤ d₂) (hf : DegLe d₁ f) :
    DegLe d₂ f := by
  rcases hf with ⟨c, hc, hf⟩
  exact ⟨c, fun s hs => (hc s hs).trans hle, hf⟩

lemma DegLe_const {k d : ℕ} (a : F) : DegLe d (fun _ : Fin k → F => a) := by
  refine ⟨fun s => if s = ∅ then a else 0, ?_, ?_⟩
  · intro s hs
    by_cases h0 : s = ∅
    · subst h0; simp
    · simp [h0] at hs
  · intro x
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro s _ hs; simp [hs]
    · intro h; exact absurd (Finset.mem_univ ∅) h

lemma DegLe_add {k d : ℕ} {f g : (Fin k → F) → F} (hf : DegLe d f) (hg : DegLe d g) :
    DegLe d (fun x => f x + g x) := by
  rcases hf with ⟨c₁, hc₁, hf⟩
  rcases hg with ⟨c₂, hc₂, hg⟩
  refine ⟨fun s => c₁ s + c₂ s, ?_, ?_⟩
  · intro s hs
    dsimp only at hs
    by_cases h1 : c₁ s = 0
    · rw [h1, zero_add] at hs; exact hc₂ s hs
    · exact hc₁ s h1
  · intro x
    simp only [hf x, hg x, ← Finset.sum_add_distrib, add_mul]

lemma prod_union_z2 {k : ℕ} (x : Fin k → F) (s t : Finset (Fin k)) :
    (∏ i ∈ s, x i) * (∏ i ∈ t, x i) = ∏ i ∈ s ∪ t, x i := by
  have h1 : (∏ i ∈ s, x i) * (∏ i ∈ t, x i) =
      (∏ i ∈ s ∪ t, x i) * (∏ i ∈ s ∩ t, x i) := (Finset.prod_union_inter).symm
  rw [h1]
  have hsub : s ∩ t ⊆ s ∪ t := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [← Finset.prod_sdiff hsub]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact z2_mul_self (x i)

lemma DegLe_mul {k d₁ d₂ : ℕ} {f g : (Fin k → F) → F} (hf : DegLe d₁ f) (hg : DegLe d₂ g) :
    DegLe (d₁ + d₂) (fun x => f x * g x) := by
  rcases hf with ⟨c₁, hc₁, hf⟩
  rcases hg with ⟨c₂, hc₂, hg⟩
  let c : Finset (Fin k) → F := fun u =>
    ∑ p ∈ (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter (fun p => p.1 ∪ p.2 = u),
      c₁ p.1 * c₂ p.2
  refine ⟨c, ?_, ?_⟩
  · intro u hu
    have hex : ∃ p ∈ (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter (fun p => p.1 ∪ p.2 = u),
        c₁ p.1 * c₂ p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu (Finset.sum_eq_zero hall)
    rcases hex with ⟨⟨s, t⟩, hp, hne⟩
    have hu_eq : s ∪ t = u := (Finset.mem_filter.mp hp).2
    have h1 : c₁ s ≠ 0 := left_ne_zero_of_mul hne
    have h2 : c₂ t ≠ 0 := right_ne_zero_of_mul hne
    calc u.card = (s ∪ t).card := by rw [hu_eq]
      _ ≤ s.card + t.card := Finset.card_union_le s t
      _ ≤ d₁ + d₂ := Nat.add_le_add (hc₁ s h1) (hc₂ t h2)
  · intro x
    dsimp only
    rw [hf x, hg x, Finset.sum_mul_sum]
    have h1 : ∑ s : Finset (Fin k), ∑ t : Finset (Fin k),
        (c₁ s * ∏ i ∈ s, x i) * (c₂ t * ∏ i ∈ t, x i) =
        ∑ p : Finset (Fin k) × Finset (Fin k),
          (c₁ p.1 * c₂ p.2) * ∏ i ∈ p.1 ∪ p.2, x i := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro t _
      calc (c₁ s * ∏ i ∈ s, x i) * (c₂ t * ∏ i ∈ t, x i)
          = (c₁ s * c₂ t) * ((∏ i ∈ s, x i) * (∏ i ∈ t, x i)) := by ring
        _ = (c₁ s * c₂ t) * ∏ i ∈ s ∪ t, x i := by rw [prod_union_z2]
    rw [h1]
    symm
    calc ∑ u : Finset (Fin k), c u * ∏ i ∈ u, x i
        = ∑ u : Finset (Fin k),
            ∑ p ∈ (Finset.univ : Finset (Finset (Fin k) × Finset (Fin k))).filter (fun p => p.1 ∪ p.2 = u),
              (c₁ p.1 * c₂ p.2) * ∏ i ∈ p.1 ∪ p.2, x i := by
          apply Finset.sum_congr rfl; intro u _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p : Finset (Fin k) × Finset (Fin k),
            (c₁ p.1 * c₂ p.2) * ∏ i ∈ p.1 ∪ p.2, x i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Finset (Fin k) × Finset (Fin k) => p.1 ∪ p.2)
            (fun _ _ => Finset.mem_univ _)]

lemma DegLe_linear {k : ℕ} (φ : (Fin k → F) →ₗ[F] F) : DegLe 1 φ := by
  let c : Finset (Fin k) → F := fun s =>
    if h : ∃ i : Fin k, s = {i} then φ (Pi.single (Classical.choose h) 1) else 0
  refine ⟨c, ?_, ?_⟩
  · intro s hs
    by_cases h : ∃ i : Fin k, s = {i}
    · rcases h with ⟨i, rfl⟩; simp
    · simp [c, h] at hs
  · intro x
    have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : F) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hφ : φ x = ∑ i : Fin k, φ (Pi.single i 1) * x i := by
      conv_lhs => rw [hx]
      rw [map_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hφ]
    symm
    have hsupp : ∀ s : Finset (Fin k), s ∉ (Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k))) →
        c s * ∏ j ∈ s, x j = 0 := by
      intro s hs
      have hno : ¬ ∃ i : Fin k, s = {i} := by
        rintro ⟨i, rfl⟩; exact hs (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp [c, hno]
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin k)).image (fun i => ({i} : Finset (Fin k)))))
      (fun s _ hs => hsupp s hs)]
    rw [Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
    apply Finset.sum_congr rfl; intro i _
    have hex : ∃ j : Fin k, ({i} : Finset (Fin k)) = {j} := ⟨i, rfl⟩
    have hch : Classical.choose hex = i :=
      Finset.singleton_injective (Classical.choose_spec hex).symm
    simp only [c, dif_pos hex, hch, Finset.prod_singleton]

lemma prod_cons_zero {k : ℕ} (x' : Fin k → F) (s : Finset (Fin (k + 1))) :
    ∏ i ∈ s, Fin.cons (0 : F) x' i =
      if (0 : Fin (k + 1)) ∈ s then 0
      else ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.succ ∈ s), x' j := by
  by_cases h0 : (0 : Fin (k + 1)) ∈ s
  · rw [if_pos h0]
    exact Finset.prod_eq_zero h0 rfl
  · rw [if_neg h0]
    symm
    apply Finset.prod_bij (fun j _ => j.succ)
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
    · intro i hi
      revert hi
      refine Fin.cases ?_ ?_ i
      · intro hi; exact absurd hi h0
      · intro j hi; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hi⟩, rfl⟩
    · intro j _; rfl

lemma prod_cons_one {k : ℕ} (x' : Fin k → F) (s : Finset (Fin (k + 1))) :
    ∏ i ∈ s, Fin.cons (1 : F) x' i =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.succ ∈ s), x' j := by
  have h1 : ∏ i ∈ s, Fin.cons (1 : F) x' i = ∏ i ∈ s.erase 0, Fin.cons (1 : F) x' i := by
    by_cases h0 : (0 : Fin (k + 1)) ∈ s
    · rw [← Finset.mul_prod_erase s _ h0]; simp
    · rw [Finset.erase_eq_of_notMem h0]
  rw [h1]
  symm
  apply Finset.prod_bij (fun j _ => j.succ)
  · intro j hj
    exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h; exact Fin.succ_injective _ h
  · intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hi0, his⟩
    revert hi0 his
    refine Fin.cases ?_ ?_ i
    · intro hi0 _; exact absurd rfl hi0
    · intro j _ his; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, his⟩, rfl⟩
  · intro j _; rfl

lemma DegLe_cons_zero {k d : ℕ} {P : (Fin (k + 1) → F) → F} (hP : DegLe d P) :
    DegLe d (fun x' => P (Fin.cons 0 x')) := by
  rcases hP with ⟨c, hc, hP⟩
  refine ⟨fun t => c (t.map ⟨Fin.succ, Fin.succ_injective k⟩), ?_, ?_⟩
  · intro t ht
    have := hc _ ht
    simpa using this
  · intro x'
    dsimp only
    rw [hP (Fin.cons 0 x')]
    have hsplit : ∑ s : Finset (Fin (k + 1)), c s * ∏ i ∈ s, Fin.cons (0 : F) x' i =
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (k + 1)) => (0 : Fin (k + 1)) ∉ s),
          c s * ∏ i ∈ s, Fin.cons (0 : F) x' i := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s _ hs
      have h0 : (0 : Fin (k + 1)) ∈ s := by simpa using hs
      rw [prod_cons_zero, if_pos h0, mul_zero]
    rw [hsplit]
    symm
    apply Finset.sum_bij (fun t _ => t.map ⟨Fin.succ, Fin.succ_injective k⟩)
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      rintro ⟨j, _, h⟩; exact Fin.succ_ne_zero j h
    · intro t₁ _ t₂ _ heq
      ext j
      have h := Finset.ext_iff.mp heq j.succ
      simpa using h
    · intro s hs
      have h0 : (0 : Fin (k + 1)) ∉ s := (Finset.mem_filter.mp hs).2
      refine ⟨Finset.univ.filter (fun j : Fin k => j.succ ∈ s), Finset.mem_univ _, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; simp
    · intro t _
      rw [prod_cons_zero]
      have h0 : (0 : Fin (k + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      rw [if_neg h0]
      congr 2
      ext j; simp

lemma DegLe_diff {k d : ℕ} {P : (Fin (k + 1) → F) → F} (hP : DegLe d P) :
    DegLe (d - 1) (fun x' => P (Fin.cons 0 x') + P (Fin.cons 1 x')) ∧
    (d = 0 → ∀ x', P (Fin.cons 0 x') + P (Fin.cons 1 x') = 0) := by
  rcases hP with ⟨c, hc, hP⟩
  have hrew : ∀ x' : Fin k → F, P (Fin.cons 0 x') + P (Fin.cons 1 x') =
      ∑ t : Finset (Fin k), c (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective k⟩)) * ∏ j ∈ t, x' j := by
    intro x'
    rw [hP (Fin.cons 0 x'), hP (Fin.cons 1 x'), ← Finset.sum_add_distrib]
    have hterm : ∀ s : Finset (Fin (k + 1)),
        c s * (∏ i ∈ s, Fin.cons (0 : F) x' i) + c s * (∏ i ∈ s, Fin.cons (1 : F) x' i) =
        if (0 : Fin (k + 1)) ∈ s then
          c s * ∏ j ∈ Finset.univ.filter (fun j : Fin k => j.succ ∈ s), x' j
        else 0 := by
      intro s
      rw [prod_cons_zero, prod_cons_one]
      by_cases h0 : (0 : Fin (k + 1)) ∈ s
      · rw [if_pos h0, if_pos h0, mul_zero, zero_add]
      · rw [if_neg h0, if_neg h0, z2_add_self]
    simp_rw [hterm]
    rw [← Finset.sum_filter (p := fun s : Finset (Fin (k + 1)) => (0 : Fin (k + 1)) ∈ s)]
    symm
    apply Finset.sum_bij (fun t _ => insert 0 (t.map ⟨Fin.succ, Fin.succ_injective k⟩))
    · intro t _; simp
    · intro t₁ _ t₂ _ heq
      ext j
      have h := Finset.ext_iff.mp heq j.succ
      simpa [Fin.succ_ne_zero] using h
    · intro s hs
      have h0 : (0 : Fin (k + 1)) ∈ s := (Finset.mem_filter.mp hs).2
      refine ⟨Finset.univ.filter (fun j : Fin k => j.succ ∈ s), Finset.mem_univ _, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; simp [Fin.succ_ne_zero]
    · intro t _
      congr 2
      ext j; simp [Fin.succ_ne_zero]
  constructor
  · refine ⟨fun t => c (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective k⟩)), ?_, hrew⟩
    intro t ht
    have hcard := hc _ ht
    have hnot : (0 : Fin (k + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
      simp [Fin.succ_ne_zero]
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
    omega
  · intro hd x'
    subst hd
    rw [hrew x']
    apply Finset.sum_eq_zero
    intro t _
    have h0 : c (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective k⟩)) = 0 := by
      by_contra hne
      have hcard := hc _ hne
      have hnot : (0 : Fin (k + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        simp [Fin.succ_ne_zero]
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hcard
      omega
    rw [h0, zero_mul]

lemma reed_muller_dist : ∀ (k d : ℕ) (P : (Fin k → F) → F),
    DegLe d P → (∃ x, P x ≠ 0) →
    2 ^ (k - d) ≤ (Finset.univ.filter (fun x : Fin k → F => P x ≠ 0)).card := by
  intro k
  induction k with
  | zero =>
    intro d P _ ⟨x, hx⟩
    have hpos : 0 < (Finset.univ.filter (fun y : Fin 0 → F => P y ≠ 0)).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    simpa using hpos
  | succ k ih =>
    intro d P hP ⟨x₀, hx₀⟩
    let Q : (Fin k → F) → F := fun x' => P (Fin.cons 0 x')
    let R : (Fin k → F) → F := fun x' => P (Fin.cons 0 x') + P (Fin.cons 1 x')
    have hsplit_wt : (Finset.univ.filter (fun x : Fin (k + 1) → F => P x ≠ 0)).card =
        (Finset.univ.filter (fun x' : Fin k → F => P (Fin.cons 0 x') ≠ 0)).card +
        (Finset.univ.filter (fun x' : Fin k → F => P (Fin.cons 1 x') ≠ 0)).card := by
      let S0 := Finset.univ.filter (fun x : Fin (k + 1) → F => P x ≠ 0 ∧ x 0 = 0)
      let S1 := Finset.univ.filter (fun x : Fin (k + 1) → F => P x ≠ 0 ∧ x 0 = 1)
      have hunion : Finset.univ.filter (fun x : Fin (k + 1) → F => P x ≠ 0) = S0 ∪ S1 := by
        ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases z2_cases (x 0) with h | h <;> simp [h]
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro x h0 h1
        have a := (Finset.mem_filter.mp h0).2.2
        have b := (Finset.mem_filter.mp h1).2.2
        rw [a] at b; exact absurd b (by decide)
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      · apply Finset.card_bij (fun x _ => Fin.tail x)
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hPx, hx0⟩
          have hcons : Fin.cons (0 : F) (Fin.tail x) = x := by rw [← hx0]; exact Fin.cons_self_tail x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons.symm ▸ hPx⟩
        · intro x₁ hx₁ x₂ hx₂ htail
          have a := (Finset.mem_filter.mp hx₁).2.2
          have b := (Finset.mem_filter.mp hx₂).2.2
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, a, b, htail]
        · intro x' hx'
          exact ⟨Fin.cons 0 x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2, rfl⟩,
            by simp⟩
      · apply Finset.card_bij (fun x _ => Fin.tail x)
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨hPx, hx1⟩
          have hcons : Fin.cons (1 : F) (Fin.tail x) = x := by rw [← hx1]; exact Fin.cons_self_tail x
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons.symm ▸ hPx⟩
        · intro x₁ hx₁ x₂ hx₂ htail
          have a := (Finset.mem_filter.mp hx₁).2.2
          have b := (Finset.mem_filter.mp hx₂).2.2
          rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, a, b, htail]
        · intro x' hx'
          exact ⟨Fin.cons 1 x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2, rfl⟩,
            by simp⟩
    rw [hsplit_wt]
    have ⟨hRdeg, hRd0⟩ := DegLe_diff hP
    by_cases hR0 : ∀ x', R x' = 0
    · have hQ1 : ∀ x', P (Fin.cons 1 x') = Q x' := by
        intro x'
        have h := hR0 x'
        dsimp only [R] at h
        have h1 : Q x' + P (Fin.cons 1 x') = 0 := h
        have := congrArg (fun z => Q x' + z) h1
        rw [← add_assoc, z2_add_self, zero_add, add_zero] at this
        exact this
      have hQne : ∃ x', Q x' ≠ 0 := by
        refine ⟨Fin.tail x₀, ?_⟩
        rcases z2_cases (x₀ 0) with h | h
        · have hcons : Fin.cons (0 : F) (Fin.tail x₀) = x₀ := by rw [← h]; exact Fin.cons_self_tail x₀
          simpa [Q, hcons] using hx₀
        · have hcons : Fin.cons (1 : F) (Fin.tail x₀) = x₀ := by rw [← h]; exact Fin.cons_self_tail x₀
          rw [← hQ1]; simpa [hcons] using hx₀
      have hQwt := ih d Q (DegLe_cons_zero hP) hQne
      have heq_f : (Finset.univ.filter (fun x' : Fin k → F => P (Fin.cons 1 x') ≠ 0)).card =
          (Finset.univ.filter (fun x' : Fin k → F => Q x' ≠ 0)).card := by
        congr 1; ext x'; simp [hQ1 x']
      rw [heq_f]
      have hpow : 2 ^ (k + 1 - d) ≤ 2 * 2 ^ (k - d) := by
        by_cases hkd : d ≤ k
        · have : k + 1 - d = (k - d) + 1 := by omega
          rw [this, pow_succ]; omega
        · have h1 : k + 1 - d ≤ 1 := by omega
          have h2 : k - d = 0 := by omega
          rw [h2, pow_zero]
          have : 2 ^ (k + 1 - d) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) h1
          omega
      change 2 ^ (k + 1 - d) ≤ (Finset.univ.filter (fun x' : Fin k → F => Q x' ≠ 0)).card +
          (Finset.univ.filter (fun x' : Fin k → F => Q x' ≠ 0)).card
      omega
    · push Not at hR0
      rcases hR0 with ⟨x', hx'⟩
      have hdpos : 1 ≤ d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        exact hx' (hRd0 hd0 x')
      have hRwt := ih (d - 1) R hRdeg ⟨x', hx'⟩
      have hsub : Finset.univ.filter (fun y : Fin k → F => R y ≠ 0) ⊆
          (Finset.univ.filter (fun y : Fin k → F => P (Fin.cons 0 y) ≠ 0)) ∪
          (Finset.univ.filter (fun y : Fin k → F => P (Fin.cons 1 y) ≠ 0)) := by
        intro y hy
        have hRy : P (Fin.cons 0 y) + P (Fin.cons 1 y) ≠ 0 := (Finset.mem_filter.mp hy).2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2, add_zero] at hRy
        exact hRy rfl
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hkd : k + 1 - d = k - (d - 1) := by omega
      rw [hkd]
      exact hRwt.trans hle

lemma maximal_diff_ge {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    {S₁ S₂ : Finset K} (h₁ : isMaximal S₁) (h₂ : isMaximal S₂) (hne : S₁ ≠ S₂) :
    2 ^ (Module.finrank F K - 4) ≤ (S₁ \ S₂).card := by
  set k := Module.finrank F K
  have hnot_sub : ¬ S₁ ⊆ S₂ := by
    intro hsub
    apply hne
    apply Finset.Subset.antisymm hsub
    intro z hz2
    by_contra hz1
    have hz0 : z ≠ 0 := fun h => h₂.1 (h ▸ hz2)
    have hadm : admissible (insert z S₁) :=
      admissible_mono (Finset.insert_subset hz2 hsub) h₂.2.1
    exact h₁.2.2 z hz0 hz1 hadm
  rcases Finset.not_subset.mp hnot_sub with ⟨z₀, hz₀1, hz₀2⟩
  rcases h₁.2.1 with ⟨u₀, u₁, f₀, f₁, hf₁⟩
  rcases h₂.2.1 with ⟨v₀, v₁, g₀, g₁, hf₂⟩
  have hmem₁ : ∀ z : K, z ∈ S₁ ↔ z ≠ 0 ∧ Q4uf u₀ u₁ f₀ f₁ z⁻¹ ≠ 0 := by
    intro z
    constructor
    · intro hz; exact ⟨fun h => h₁.1 (h ▸ hz), hf₁ z hz⟩
    · rintro ⟨hz0, hq⟩
      by_contra hnot
      apply h₁.2.2 z hz0 hnot
      refine ⟨u₀, u₁, f₀, f₁, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hq
      · exact hf₁ w hw'
  have hmem₂ : ∀ z : K, z ∈ S₂ ↔ z ≠ 0 ∧ Q4uf v₀ v₁ g₀ g₁ z⁻¹ ≠ 0 := by
    intro z
    constructor
    · intro hz; exact ⟨fun h => h₂.1 (h ▸ hz), hf₂ z hz⟩
    · rintro ⟨hz0, hq⟩
      by_contra hnot
      apply h₂.2.2 z hz0 hnot
      refine ⟨v₀, v₁, g₀, g₁, fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hq
      · exact hf₂ w hw'
  let b := Module.finBasis F K
  let e : K ≃ₗ[F] (Fin k → F) := b.equivFun
  let P : (Fin k → F) → F := fun x =>
    Q4uf u₀ u₁ f₀ f₁ (e.symm x) * (1 + Q4uf v₀ v₁ g₀ g₁ (e.symm x))
  have hQdeg : ∀ (a b' c d : K →ₗ[F] F), DegLe 2 (fun x => Q4 a b' c d (e.symm x)) := by
    intro a b' c d
    have ha : DegLe 1 (fun x => a (e.symm x)) := DegLe_linear (a.comp e.symm.toLinearMap)
    have hb : DegLe 1 (fun x => b' (e.symm x)) := DegLe_linear (b'.comp e.symm.toLinearMap)
    have hc : DegLe 1 (fun x => c (e.symm x)) := DegLe_linear (c.comp e.symm.toLinearMap)
    have hd : DegLe 1 (fun x => d (e.symm x)) := DegLe_linear (d.comp e.symm.toLinearMap)
    exact DegLe_add (DegLe_add (DegLe_add (DegLe_mono (by omega) ha) (DegLe_mono (by omega) hd))
      (DegLe_mul ha hd)) (DegLe_mul hb hc)
  have hP1 : DegLe 2 (fun x => Q4uf u₀ u₁ f₀ f₁ (e.symm x)) := hQdeg _ _ _ _
  have hP2 : DegLe 2 (fun x => 1 + Q4uf v₀ v₁ g₀ g₁ (e.symm x)) :=
    DegLe_add (DegLe_const 1) (hQdeg _ _ _ _)
  have hPdeg : DegLe 4 P := DegLe_mul hP1 hP2
  have hPnz : ∃ x, P x ≠ 0 := by
    refine ⟨e z₀⁻¹, ?_⟩
    have h1 := ((hmem₁ z₀).mp hz₀1).2
    have hz0 : z₀ ≠ 0 := ((hmem₁ z₀).mp hz₀1).1
    have h2 : Q4uf v₀ v₁ g₀ g₁ z₀⁻¹ = 0 := by
      by_contra hq; exact hz₀2 ((hmem₂ z₀).mpr ⟨hz0, hq⟩)
    simp only [P, LinearEquiv.symm_apply_apply]
    exact (z2_mul_one_add_ne_zero _ _).mpr ⟨h1, h2⟩
  have hdist := reed_muller_dist k 4 P hPdeg hPnz
  have hcard_eq : (Finset.univ.filter (fun x : Fin k → F => P x ≠ 0)).card = (S₁ \ S₂).card := by
    apply Finset.card_bij (fun x _ => (e.symm x)⁻¹)
    · intro x hx
      have hPx := (Finset.mem_filter.mp hx).2
      rcases (z2_mul_one_add_ne_zero _ _).mp hPx with ⟨h1, h2⟩
      have hne0 : e.symm x ≠ 0 := by
        intro h0; rw [h0] at h1; simp [Q4uf, Q4, mulLin] at h1
      have hinv0 : (e.symm x)⁻¹ ≠ 0 := inv_ne_zero hne0
      rw [Finset.mem_sdiff]
      constructor
      · exact (hmem₁ _).mpr ⟨hinv0, by simpa using h1⟩
      · intro h; exact ((hmem₂ _).mp h).2 (by simpa using h2)
    · intro x₁ _ x₂ _ heq
      exact e.symm.injective (inv_injective heq)
    · intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz1, hz2⟩
      rcases (hmem₁ z).mp hz1 with ⟨hz0, hq1⟩
      have hq2 : Q4uf v₀ v₁ g₀ g₁ z⁻¹ = 0 := by
        by_contra hq; exact hz2 ((hmem₂ z).mpr ⟨hz0, hq⟩)
      refine ⟨e z⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp only [P, LinearEquiv.symm_apply_apply]
        exact (z2_mul_one_add_ne_zero _ _).mpr ⟨hq1, hq2⟩
      · rw [LinearEquiv.symm_apply_apply, inv_inv]
  omega

def dualEquivFun (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K] :
    (K →ₗ[F] F) ≃ (Fin (Module.finrank F K) → F) :=
  let b := Module.finBasis F K
  { toFun := fun f i => f (b i)
    invFun := fun v => b.constr F v
    left_inv := fun f => b.ext (fun i => by simp)
    right_inv := fun v => by funext i; simp }

lemma card_K_and_dual (K : Type) [Field K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] [Fintype (K →ₗ[F] F)] :
    Fintype.card K = 2 ^ Module.finrank F K ∧
    Fintype.card (K →ₗ[F] F) = 2 ^ Module.finrank F K := by
  let b := Module.finBasis F K
  have hK : Fintype.card K = 2 ^ Module.finrank F K := by
    rw [Fintype.card_congr b.equivFun.toEquiv]; simp [F]
  have hD : Fintype.card (K →ₗ[F] F) = 2 ^ Module.finrank F K := by
    rw [Fintype.card_congr (dualEquivFun K)]; simp [F]
  exact ⟨hK, hD⟩

lemma max_card_lt {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    [Fintype K] (hk : 1 ≤ Module.finrank F K) :
    ((Finset.univ : Finset (Finset K)).filter isMaximal).card < 2 ^ (3 * Module.finrank F K) := by
  letI : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
  let M := (Finset.univ : Finset (Finset K)).filter isMaximal
  let K0 : Finset K := Finset.univ.erase 0
  let supp1 : K × (K →ₗ[F] F) × (K →ₗ[F] F) → Finset K := fun p =>
    K0.filter (fun z => Q4uf 1 p.1 p.2.1 p.2.2 z⁻¹ ≠ 0)
  have hMsub : M ⊆ (Finset.univ.erase ((0 : K), (0 : K →ₗ[F] F), (0 : K →ₗ[F] F))).image supp1 := by
    intro S hS
    have hmax : isMaximal S := (Finset.mem_filter.mp hS).2
    rcases hmax.2.1 with ⟨u₀, u₁, f₀, f₁, hf⟩
    rcases Q4uf_normalize u₀ u₁ f₀ f₁ with ⟨v, g₀, g₁, hnorm⟩
    have hSeq : S = supp1 (v, g₀, g₁) := by
      ext z
      simp only [supp1, K0, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hz
        exact ⟨fun h => hmax.1 (h ▸ hz), hnorm z⁻¹ ▸ hf z hz⟩
      · rintro ⟨hz0, hq⟩
        by_contra hnot
        apply hmax.2.2 z hz0 hnot
        refine ⟨1, v, g₀, g₁, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hq
        · exact hnorm w⁻¹ ▸ hf w hw'
    have hne0 : (v, g₀, g₁) ≠ ((0 : K), (0 : K →ₗ[F] F), (0 : K →ₗ[F] F)) := by
      intro heq
      have hSempty : S = ∅ := by
        rw [hSeq, heq]
        ext z; simp [supp1, Q4uf, Q4, mulLin]
      let b := Module.finBasis F K
      let idx : Fin (Module.finrank F K) := ⟨0, hk⟩
      let a : K := b idx
      have ha0 : a ≠ 0 := b.ne_zero idx
      have hainv0 : a⁻¹ ≠ 0 := inv_ne_zero ha0
      have hnot : a⁻¹ ∉ S := by rw [hSempty]; simp
      apply hmax.2.2 a⁻¹ hainv0 hnot
      refine ⟨1, 0, b.coord idx, 0, fun w hw => ?_⟩
      simp only [hSempty, Finset.mem_insert, Finset.notMem_empty, or_false] at hw
      subst hw
      simp [Q4uf, Q4, mulLin, a, inv_inv]
    exact Finset.mem_image.mpr ⟨(v, g₀, g₁), Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩, hSeq.symm⟩
  have hle1 := (Finset.card_le_card hMsub).trans Finset.card_image_le
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hle1
  have ⟨hK, hD⟩ := card_K_and_dual K
  have hcard : Fintype.card (K × (K →ₗ[F] F) × (K →ₗ[F] F)) = 2 ^ (3 * Module.finrank F K) := by
    rw [Fintype.card_prod, Fintype.card_prod, hK, hD]
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [hcard] at hle1
  have hpos : 0 < 2 ^ (3 * Module.finrank F K) := Nat.pos_of_ne_zero (by positivity)
  dsimp only [M] at hle1
  omega

lemma choose_falling_bound (N r : ℕ) (hrN : r ≤ N) :
    ∀ j : ℕ, N ^ j * (if j ≤ r then (N - j).choose (r - j) else 0) ≤ r ^ j * N.choose r := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h1 : j + 1 ≤ r
    · rw [if_pos h1]
      have hjr : j ≤ r := by omega
      rw [if_pos hjr] at ih
      have hstep : N * (N - (j + 1)).choose (r - (j + 1)) ≤ r * (N - j).choose (r - j) := by
        have habs : (N - j) * (N - (j + 1)).choose (r - (j + 1)) =
            (r - j) * (N - j).choose (r - j) := by
          have hN : N - j = (N - (j + 1)) + 1 := by omega
          have hr : r - j = (r - (j + 1)) + 1 := by omega
          rw [hN, hr]
          have := Nat.add_one_mul_choose_eq (N - (j + 1)) (r - (j + 1))
          linarith
        have hmul_le : (N - j) * (N * (N - (j + 1)).choose (r - (j + 1))) ≤
            (N - j) * (r * (N - j).choose (r - j)) := by
          have hLHS : (N - j) * (N * (N - (j + 1)).choose (r - (j + 1))) =
              N * ((N - j) * (N - (j + 1)).choose (r - (j + 1))) := by ring
          rw [hLHS, habs]
          have hNr : N * (r - j) ≤ r * (N - j) := by
            zify [hjr, show j ≤ N by omega]
            nlinarith
          calc N * ((r - j) * (N - j).choose (r - j))
              = (N * (r - j)) * (N - j).choose (r - j) := by ring
            _ ≤ (r * (N - j)) * (N - j).choose (r - j) := Nat.mul_le_mul_right _ hNr
            _ = (N - j) * (r * (N - j).choose (r - j)) := by ring
        exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
      calc N ^ (j + 1) * (N - (j + 1)).choose (r - (j + 1))
          = N ^ j * (N * (N - (j + 1)).choose (r - (j + 1))) := by ring
        _ ≤ N ^ j * (r * (N - j).choose (r - j)) := Nat.mul_le_mul_left _ hstep
        _ = r * (N ^ j * (N - j).choose (r - j)) := by ring
        _ ≤ r * (r ^ j * N.choose r) := Nat.mul_le_mul_left _ ih
        _ = r ^ (j + 1) * N.choose r := by ring
    · rw [if_neg h1, mul_zero]; exact Nat.zero_le _

lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α]
    (U J : Finset α) (hJU : J ⊆ U) (r : ℕ) :
    ((U.powersetCard r).filter (fun O => J ⊆ O)).card =
      if J.card ≤ r then (U.card - J.card).choose (r - J.card) else 0 := by
  by_cases hjr : J.card ≤ r
  · rw [if_pos hjr]
    rw [← Finset.card_sdiff_of_subset hJU, ← Finset.card_powersetCard]
    apply Finset.card_bij (fun O _ => O \ J)
    · intro O hO
      rcases Finset.mem_filter.mp hO with ⟨hOp, hJO⟩
      rcases Finset.mem_powersetCard.mp hOp with ⟨hOU, hOr⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff hOU (Finset.Subset.refl J), ?_⟩
      rw [Finset.card_sdiff_of_subset hJO, hOr]
    · intro O₁ hO₁ O₂ hO₂ heq
      have h1 := (Finset.mem_filter.mp hO₁).2
      have h2 := (Finset.mem_filter.mp hO₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro R hR
      rcases Finset.mem_powersetCard.mp hR with ⟨hRU, hRc⟩
      have hdisj : Disjoint R J := Disjoint.mono_left hRU Finset.sdiff_disjoint
      refine ⟨R ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.subset_union_right⟩, ?_⟩
      · exact Finset.union_subset (hRU.trans Finset.sdiff_subset) hJU
      · rw [Finset.card_union_of_disjoint hdisj, hRc]; omega
      · rw [Finset.union_sdiff_cancel_right hdisj]
  · rw [if_neg hjr]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro O hO
    rcases Finset.mem_filter.mp hO with ⟨hOp, hJO⟩
    have hOr := (Finset.mem_powersetCard.mp hOp).2
    have hle := Finset.card_le_card hJO
    omega

lemma pow_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (x : ℝ) :
    (1 + x) ^ S.card = ∑ J ∈ S.powerset, x ^ J.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.card_insert_of_notMem has, pow_succ, ih, Finset.powerset_insert,
        Finset.sum_union]
    · have himg : ∑ J ∈ s.powerset.image (insert a), x ^ J.card =
          (∑ J ∈ s.powerset, x ^ J.card) * x := by
        rw [Finset.sum_image]
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro J hJ
          have haJ : a ∉ J := fun h => has (Finset.mem_powerset.mp hJ h)
          rw [Finset.card_insert_of_notMem haJ, pow_succ]
        · intro J₁ hJ₁ J₂ hJ₂ heq
          have ha1 : a ∉ J₁ := fun h => has (Finset.mem_powerset.mp hJ₁ h)
          have ha2 : a ∉ J₂ := fun h => has (Finset.mem_powerset.mp hJ₂ h)
          rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq]
      rw [himg]; ring
    · rw [Finset.disjoint_left]
      intro J hJ hJ'
      rcases Finset.mem_image.mp hJ' with ⟨J', _, rfl⟩
      exact has (Finset.mem_powerset.mp hJ (Finset.mem_insert_self a J'))

lemma hypergeom_mgf_bound {α : Type*} [DecidableEq α]
    (U A : Finset α) (hAU : A ⊆ U) (r : ℕ) (hrU : r ≤ U.card) (hUpos : 0 < U.card)
    (x : ℝ) (hx : 0 ≤ x) :
    ∑ O ∈ U.powersetCard r, (1 + x) ^ (O ∩ A).card ≤
      ((U.powersetCard r).card : ℝ) * (1 + x * (r : ℝ) / (U.card : ℝ)) ^ A.card := by
  have h1 : ∑ O ∈ U.powersetCard r, (1 + x) ^ (O ∩ A).card =
      ∑ J ∈ A.powerset, x ^ J.card *
        (((U.powersetCard r).filter (fun O => J ⊆ O)).card : ℝ) := by
    have hstep : ∑ O ∈ U.powersetCard r, (1 + x) ^ (O ∩ A).card =
        ∑ O ∈ U.powersetCard r, ∑ J ∈ A.powerset, if J ⊆ O then x ^ J.card else 0 := by
      apply Finset.sum_congr rfl; intro O _
      rw [pow_one_add_eq_sum_powerset, ← Finset.sum_filter]
      congr 1; ext J
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_inter_iff]
      tauto
    rw [hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro J _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1]
  have hNpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hUpos
  have hcard_le : ∀ J ∈ A.powerset,
      (((U.powersetCard r).filter (fun O => J ⊆ O)).card : ℝ) ≤
        ((r : ℝ) / (U.card : ℝ)) ^ J.card * ((U.powersetCard r).card : ℝ) := by
    intro J hJ
    have hJU : J ⊆ U := (Finset.mem_powerset.mp hJ).trans hAU
    rw [card_powersetCard_filter_subset U J hJU r, Finset.card_powersetCard]
    have hnat := choose_falling_bound U.card r hrU J.card
    have hreal : ((U.card : ℝ) ^ J.card) * ((if J.card ≤ r then (U.card - J.card).choose (r - J.card) else 0 : ℕ) : ℝ) ≤
        ((r : ℝ) ^ J.card) * ((U.card.choose r : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hNpos J.card)]
    linarith
  calc ∑ J ∈ A.powerset, x ^ J.card * (((U.powersetCard r).filter (fun O => J ⊆ O)).card : ℝ)
      ≤ ∑ J ∈ A.powerset, x ^ J.card * (((r : ℝ) / (U.card : ℝ)) ^ J.card * ((U.powersetCard r).card : ℝ)) := by
        apply Finset.sum_le_sum; intro J hJ
        exact mul_le_mul_of_nonneg_left (hcard_le J hJ) (pow_nonneg hx J.card)
    _ = ((U.powersetCard r).card : ℝ) * ∑ J ∈ A.powerset, (x * (r : ℝ) / (U.card : ℝ)) ^ J.card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro J _
        rw [mul_div_assoc, mul_pow]; ring
    _ = ((U.powersetCard r).card : ℝ) * (1 + x * (r : ℝ) / (U.card : ℝ)) ^ A.card := by
        rw [← pow_one_add_eq_sum_powerset]

lemma exp_sub_half_sq_le (x : ℝ) (hx : 0 ≤ x) :
    Real.exp (x - x ^ 2 / 2) ≤ 1 + x := by
  let g : ℝ → ℝ := fun t => (1 + t) * Real.exp (t ^ 2 / 2 - t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 2 * Real.exp (t ^ 2 / 2 - t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s) (t - 1) t := by
      have ha : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        convert ha.div_const 2 using 1; ring
      exact hb.sub (hasDerivAt_id t)
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2 - s))
        (Real.exp (t ^ 2 / 2 - t) * (t - 1)) t := h2.exp
    convert h1.mul h3 using 1; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      exact mul_nonneg (sq_nonneg t) (le_of_lt (Real.exp_pos _))
  have h0x : g 0 ≤ g x := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hg0 : g 0 = 1 := by simp [g]
  rw [hg0] at h0x
  have hpos : 0 < Real.exp (x - x ^ 2 / 2) := Real.exp_pos _
  calc Real.exp (x - x ^ 2 / 2)
      = 1 * Real.exp (x - x ^ 2 / 2) := (one_mul _).symm
    _ ≤ g x * Real.exp (x - x ^ 2 / 2) := mul_le_mul_of_nonneg_right h0x (le_of_lt hpos)
    _ = (1 + x) * (Real.exp (x ^ 2 / 2 - x) * Real.exp (x - x ^ 2 / 2)) := by dsimp [g]; ring
    _ = (1 + x) * Real.exp 0 := by rw [← Real.exp_add]; congr 2; ring
    _ = 1 + x := by simp

lemma chernoff_key_ineq (k b t delta N r : ℕ)
    (hb : 2 ≤ b) (htk : 12 * b ^ 2 * k ≤ t) (hdelta : 0 < delta) (hN : 0 < N)
    (hr_eq : r = ((b - 1) * t * N) / (b * delta)) :
    (2 : ℝ) ^ (6 * k) * (1 + (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ)) ^ delta ≤
      (1 + 1 / (b : ℝ)) ^ t := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hdpos : (0 : ℝ) < (delta : ℝ) := Nat.cast_pos.mpr hdelta
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_le : (r : ℝ) / (N : ℝ) ≤ ((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) * (delta : ℝ)) := by
    have hnat : r * (b * delta) ≤ (b - 1) * t * N := by
      rw [hr_eq]; exact Nat.div_mul_le_self _ _
    have hcast : (r : ℝ) * ((b : ℝ) * (delta : ℝ)) ≤ ((b : ℝ) - 1) * (t : ℝ) * (N : ℝ) := by
      have hb1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := Nat.cast_sub (by omega)
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at this
      rwa [hb1] at this
    rw [div_le_div_iff₀ hNpos (mul_pos hbpos hdpos)]
    linarith
  have hstep1 : (1 + (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ)) ^ delta ≤
      Real.exp (((b : ℝ) - 1) * (t : ℝ) / (b : ℝ) ^ 2) := by
    have hinner : 1 + (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ) ≤
        Real.exp (((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) ^ 2 * (delta : ℝ))) := by
      have h1 : (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ) ≤
          ((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) ^ 2 * (delta : ℝ)) := by
        have hmul : (1 / (b : ℝ)) * ((r : ℝ) / (N : ℝ)) ≤
            (1 / (b : ℝ)) * (((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) * (delta : ℝ))) :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
        have hL : (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ) = (1 / (b : ℝ)) * ((r : ℝ) / (N : ℝ)) := by ring
        have hR : (1 / (b : ℝ)) * (((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) * (delta : ℝ))) =
            ((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) ^ 2 * (delta : ℝ)) := by ring
        linarith
      linarith [Real.add_one_le_exp (((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) ^ 2 * (delta : ℝ)))]
    have hnonneg : 0 ≤ 1 + (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ) := by positivity
    calc (1 + (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ)) ^ delta
        ≤ (Real.exp (((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) ^ 2 * (delta : ℝ)))) ^ delta :=
          pow_le_pow_left₀ hnonneg hinner delta
      _ = Real.exp ((delta : ℝ) * (((b : ℝ) - 1) * (t : ℝ) / ((b : ℝ) ^ 2 * (delta : ℝ)))) :=
          (Real.exp_nat_mul _ delta).symm
      _ = Real.exp (((b : ℝ) - 1) * (t : ℝ) / (b : ℝ) ^ 2) := by
          congr 1; field_simp [ne_of_gt hdpos, ne_of_gt hbpos]
  have hstep2 : (2 : ℝ) ^ (6 * k) ≤ Real.exp ((t : ℝ) / (2 * (b : ℝ) ^ 2)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h6k : ((6 * k : ℕ) : ℝ) ≤ (t : ℝ) / (2 * (b : ℝ) ^ 2) := by
      have hcast : (12 : ℝ) * (b : ℝ) ^ 2 * (k : ℝ) ≤ (t : ℝ) := by exact_mod_cast htk
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (b : ℝ) ^ 2)]
      push_cast; linarith
    calc (2 : ℝ) ^ (6 * k)
        ≤ (Real.exp 1) ^ (6 * k) := pow_le_pow_left₀ (by norm_num) h2e (6 * k)
      _ = Real.exp ((6 * k : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 (6 * k)).symm
      _ = Real.exp ((6 * k : ℕ) : ℝ) := by rw [mul_one]
      _ ≤ Real.exp ((t : ℝ) / (2 * (b : ℝ) ^ 2)) := Real.exp_le_exp.mpr h6k
  have hstep3 : Real.exp ((t : ℝ) * (1 / (b : ℝ) - (1 / (b : ℝ)) ^ 2 / 2)) ≤
      (1 + 1 / (b : ℝ)) ^ t := by
    have hexp := exp_sub_half_sq_le (1 / (b : ℝ)) (by positivity)
    calc Real.exp ((t : ℝ) * (1 / (b : ℝ) - (1 / (b : ℝ)) ^ 2 / 2))
        = (Real.exp (1 / (b : ℝ) - (1 / (b : ℝ)) ^ 2 / 2)) ^ t := Real.exp_nat_mul _ t
      _ ≤ (1 + 1 / (b : ℝ)) ^ t := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp t
  have hcomb : (t : ℝ) / (2 * (b : ℝ) ^ 2) + ((b : ℝ) - 1) * (t : ℝ) / (b : ℝ) ^ 2 =
      (t : ℝ) * (1 / (b : ℝ) - (1 / (b : ℝ)) ^ 2 / 2) := by
    field_simp [ne_of_gt hbpos]; ring
  calc (2 : ℝ) ^ (6 * k) * (1 + (1 / (b : ℝ)) * (r : ℝ) / (N : ℝ)) ^ delta
      ≤ Real.exp ((t : ℝ) / (2 * (b : ℝ) ^ 2)) *
        Real.exp (((b : ℝ) - 1) * (t : ℝ) / (b : ℝ) ^ 2) :=
        mul_le_mul hstep2 hstep1 (by positivity) (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((t : ℝ) / (2 * (b : ℝ) ^ 2) + ((b : ℝ) - 1) * (t : ℝ) / (b : ℝ) ^ 2) :=
        (Real.exp_add _ _).symm
    _ = Real.exp ((t : ℝ) * (1 / (b : ℝ) - (1 / (b : ℝ)) ^ 2 / 2)) := by rw [hcomb]
    _ ≤ (1 + 1 / (b : ℝ)) ^ t := hstep3

lemma exists_good_omission {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (hk : 5 ≤ Module.finrank F K) (b t : ℕ) (hb : 2 ≤ b)
    (htk : 12 * b ^ 2 * Module.finrank F K ≤ t) (htd : t < 2 ^ (Module.finrank F K - 4)) :
    let k := Module.finrank F K
    let delta := 2 ^ (k - 4)
    let r := ((b - 1) * t * (2 ^ k - 1)) / (b * delta)
    ∃ U : Finset K, (0 : K) ∉ U ∧
      U.card + r = 2 ^ k - 1 ∧
      ∀ S₁ S₂ : Finset K, isMaximal S₁ → isMaximal S₂ → S₁ ≠ S₂ →
        delta - t ≤ ((U ∩ S₁) \ S₂).card := by
  intro k delta r
  haveI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = 2 ^ k := by
    letI : Fintype (K →ₗ[F] F) := Fintype.ofEquiv _ (dualEquivFun K).symm
    exact (card_K_and_dual K).1
  let K0 : Finset K := Finset.univ.erase 0
  have hK0card : K0.card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hKcard]
  have hdelta_pos : 0 < delta := Nat.pos_of_ne_zero (by positivity)
  have hNpos : 0 < K0.card := by
    rw [hK0card]
    have : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hrN : r ≤ K0.card := by
    rw [hK0card]
    have hmul : (b - 1) * t < b * delta := by
      calc (b - 1) * t < (b - 1) * delta := Nat.mul_lt_mul_of_pos_left htd (by omega)
        _ ≤ b * delta := Nat.mul_le_mul_right delta (by omega)
    have hmul2 : (b - 1) * t * (2 ^ k - 1) ≤ (2 ^ k - 1) * (b * delta) := by
      have := Nat.mul_le_mul_right (2 ^ k - 1) (le_of_lt hmul)
      linarith
    exact Nat.div_le_of_le_mul (by linarith)
  let M : Finset (Finset K) := Finset.univ.filter isMaximal
  let DP : Finset (Finset K × Finset K) := (M ×ˢ M).filter (fun p => p.1 ≠ p.2)
  have hMlt : M.card < 2 ^ (3 * k) := max_card_lt (by omega)
  have hDPlt : DP.card < 2 ^ (6 * k) := by
    have h1 : DP.card ≤ M.card * M.card := by
      calc DP.card ≤ (M ×ˢ M).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = M.card * M.card := Finset.card_product M M
    have h2 : M.card * M.card < 2 ^ (3 * k) * 2 ^ (3 * k) :=
      Nat.mul_lt_mul'' hMlt hMlt
    have h3 : 2 ^ (3 * k) * 2 ^ (3 * k) = 2 ^ (6 * k) := by
      rw [← pow_add]; congr 1; omega
    omega
  let pickA : Finset K × Finset K → Finset K := fun p =>
    if h : delta ≤ (p.1 \ p.2).card then
      Classical.choose (Finset.exists_subset_card_eq h)
    else ∅
  have hpickA : ∀ p ∈ DP, pickA p ⊆ p.1 \ p.2 ∧ (pickA p).card = delta ∧ pickA p ⊆ K0 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpM, hpne⟩
    rcases Finset.mem_product.mp hpM with ⟨hp1, hp2⟩
    have hm1 : isMaximal p.1 := (Finset.mem_filter.mp hp1).2
    have hm2 : isMaximal p.2 := (Finset.mem_filter.mp hp2).2
    have hge : delta ≤ (p.1 \ p.2).card := maximal_diff_ge hm1 hm2 hpne
    have hspec := Classical.choose_spec (Finset.exists_subset_card_eq hge)
    have hsub : pickA p ⊆ p.1 \ p.2 := by simpa [pickA, dif_pos hge] using hspec.1
    have hcard : (pickA p).card = delta := by simpa [pickA, dif_pos hge] using hspec.2
    have hsubK0 : pickA p ⊆ K0 := by
      intro z hz
      have hz1 : z ∈ p.1 := (Finset.mem_sdiff.mp (hsub hz)).1
      exact Finset.mem_erase.mpr ⟨fun h0 => hm1.1 (h0 ▸ hz1), Finset.mem_univ z⟩
    exact ⟨hsub, hcard, hsubK0⟩
  let Ω : Finset (Finset K) := K0.powersetCard r
  have hΩpos : 0 < Ω.card := by
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hrN
  let Bad : Finset K × Finset K → Finset (Finset K) := fun p =>
    Ω.filter (fun O => t ≤ (O ∩ pickA p).card)
  have hBad_bound : ∀ p ∈ DP, 2 ^ (6 * k) * (Bad p).card ≤ Ω.card := by
    intro p hp
    rcases hpickA p hp with ⟨_, hAcard, hAK0⟩
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have h1b_pos : (0 : ℝ) < (1 + 1 / (b : ℝ)) ^ t := by positivity
    have hmarkov : ((Bad p).card : ℝ) * (1 + 1 / (b : ℝ)) ^ t ≤
        ∑ O ∈ Ω, (1 + 1 / (b : ℝ)) ^ (O ∩ pickA p).card := by
      calc ((Bad p).card : ℝ) * (1 + 1 / (b : ℝ)) ^ t
          = ∑ _O ∈ Bad p, (1 + 1 / (b : ℝ)) ^ t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ O ∈ Bad p, (1 + 1 / (b : ℝ)) ^ (O ∩ pickA p).card := by
            apply Finset.sum_le_sum; intro O hO
            have hle : t ≤ (O ∩ pickA p).card := (Finset.mem_filter.mp hO).2
            exact pow_le_pow_right₀ (by linarith [div_pos one_pos hbpos]) hle
        _ ≤ ∑ O ∈ Ω, (1 + 1 / (b : ℝ)) ^ (O ∩ pickA p).card := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _; positivity
    have hmgf := hypergeom_mgf_bound K0 (pickA p) hAK0 r hrN hNpos (1 / (b : ℝ)) (by positivity)
    rw [hAcard] at hmgf
    have hkey := chernoff_key_ineq k b t delta K0.card r hb htk hdelta_pos hNpos
      (by rw [hK0card])
    have hreal : ((2 ^ (6 * k) * (Bad p).card : ℕ) : ℝ) * (1 + 1 / (b : ℝ)) ^ t ≤
        (Ω.card : ℝ) * (1 + 1 / (b : ℝ)) ^ t := by
      push_cast
      calc (2 : ℝ) ^ (6 * k) * ((Bad p).card : ℝ) * (1 + 1 / (b : ℝ)) ^ t
          = (2 : ℝ) ^ (6 * k) * (((Bad p).card : ℝ) * (1 + 1 / (b : ℝ)) ^ t) := by ring
        _ ≤ (2 : ℝ) ^ (6 * k) * ((Ω.card : ℝ) * (1 + 1 / (b : ℝ) * (r : ℝ) / (K0.card : ℝ)) ^ delta) :=
            mul_le_mul_of_nonneg_left (hmarkov.trans hmgf) (by positivity)
        _ = (Ω.card : ℝ) * ((2 : ℝ) ^ (6 * k) * (1 + 1 / (b : ℝ) * (r : ℝ) / (K0.card : ℝ)) ^ delta) := by ring
        _ ≤ (Ω.card : ℝ) * (1 + 1 / (b : ℝ)) ^ t :=
            mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg _)
    have hreal2 : ((2 ^ (6 * k) * (Bad p).card : ℕ) : ℝ) ≤ (Ω.card : ℝ) :=
      le_of_mul_le_mul_right hreal h1b_pos
    exact_mod_cast hreal2
  have hunion_lt : (DP.biUnion Bad).card < Ω.card := by
    have h1 : 2 ^ (6 * k) * (DP.biUnion Bad).card < 2 ^ (6 * k) * Ω.card := by
      calc 2 ^ (6 * k) * (DP.biUnion Bad).card
          ≤ 2 ^ (6 * k) * ∑ p ∈ DP, (Bad p).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ DP, 2 ^ (6 * k) * (Bad p).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ DP, Ω.card := Finset.sum_le_sum hBad_bound
        _ = DP.card * Ω.card := by simp
        _ < 2 ^ (6 * k) * Ω.card := Nat.mul_lt_mul_of_pos_right hDPlt hΩpos
    exact Nat.lt_of_mul_lt_mul_left h1
  have hgood_ex : ∃ O ∈ Ω, O ∉ DP.biUnion Bad := by
    by_contra hall
    push Not at hall
    have hsub : Ω ⊆ DP.biUnion Bad := fun O hO => hall O hO
    have := Finset.card_le_card hsub
    omega
  rcases hgood_ex with ⟨O, hOΩ, hOgood⟩
  rcases Finset.mem_powersetCard.mp hOΩ with ⟨hOK0, hOcard⟩
  let U : Finset K := K0 \ O
  refine ⟨U, ?_, ?_, ?_⟩
  · intro h0
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h0).1).1 rfl
  · rw [Finset.card_sdiff_of_subset hOK0, hOcard, hK0card]
    have : r ≤ 2 ^ k - 1 := hK0card ▸ hrN
    omega
  · intro S₁ S₂ hm1 hm2 hne
    have hp : (S₁, S₂) ∈ DP := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm2⟩⟩, hne⟩
    have hnotbad : O ∉ Bad (S₁, S₂) := fun h => hOgood (Finset.mem_biUnion.mpr ⟨(S₁, S₂), hp, h⟩)
    have hlt : (O ∩ pickA (S₁, S₂)).card < t := by
      by_contra hge
      push Not at hge
      exact hnotbad (Finset.mem_filter.mpr ⟨hOΩ, hge⟩)
    rcases hpickA (S₁, S₂) hp with ⟨hAsub, hAcard, hAK0⟩
    have hsub2 : pickA (S₁, S₂) \ O ⊆ (U ∩ S₁) \ S₂ := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzO⟩
      rcases Finset.mem_sdiff.mp (hAsub hzA) with ⟨hz1, hz2⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hAK0 hzA, hzO⟩, hz1⟩, hz2⟩
    have hcard_diff : (pickA (S₁, S₂) \ O).card = delta - (O ∩ pickA (S₁, S₂)).card := by
      have h1 := Finset.card_sdiff_add_card_inter (pickA (S₁, S₂)) O
      rw [hAcard, Finset.inter_comm] at h1
      omega
    have hle := Finset.card_le_card hsub2
    rw [hcard_diff] at hle
    omega

lemma exists_maximal_superset {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    {Y : Finset K} (hY0 : (0 : K) ∉ Y) (hYadm : admissible Y) :
    ∃ S : Finset K, isMaximal S ∧ Y ⊆ S := by
  haveI : Finite K := Module.finite_of_finite F
  letI : Fintype K := Fintype.ofFinite K
  let ℱ := (Finset.univ : Finset (Finset K)).filter (fun S => (0 : K) ∉ S ∧ admissible S ∧ Y ⊆ S)
  have hYmem : Y ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY0, hYadm, Finset.Subset.refl Y⟩
  rcases Finset.exists_max_image ℱ Finset.card ⟨Y, hYmem⟩ with ⟨S, hSℱ, hSmax⟩
  rcases (Finset.mem_filter.mp hSℱ).2 with ⟨hS0, hSadm, hYS⟩
  refine ⟨S, ⟨hS0, hSadm, ?_⟩, hYS⟩
  intro z hz0 hzS hadm
  have hins : insert z S ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hadm, hYS.trans (Finset.subset_insert z S)⟩
    intro h0
    rcases Finset.mem_insert.mp h0 with rfl | h
    · exact hz0 rfl
    · exact hS0 h
  have hle := hSmax (insert z S) hins
  rw [Finset.card_insert_of_notMem hzS] at hle
  omega

end

end PEqualNP.Outside.L_meta_60324_aux

theorem PEqualNP.Outside.L_meta_60324 :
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
    let maximal := fun (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F) (Z : Finset K) =>
      (0 : K) ∉ Z ∧ serves basis bit Z ∧
        ∀ z : K, z ≠ 0 → z ∉ Z → ¬ serves basis bit (insert z Z)
    5 ≤ k → k % 2 = 1 → ∀ b t : ℕ, 2 ≤ b → 12*b^2*k ≤ t →
      let delta : ℕ := 2^(k-4)
      let e := delta-1-t
      let robust := fun (U : Finset K) =>
        (0 : K) ∉ U ∧
        ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
          ∀ S : Finset K, maximal basis bit S →
            ∀ E : Finset K, E.card ≤ e → ∀ T : Finset K, (0 : K) ∉ T →
              (serves basis bit (((U ∩ S) \ E) ∪ T) ↔ T ⊆ S)
      t < delta → ∃ U : Finset K, robust U ∧
        U.card + ((b-1)*t*(2^k-1))/(b*delta) = 2^k-1 := by
  intro nonlinear depths fits F K _ _ _ _ k serves maximal hk hodd b t hb htk delta e robust htd
  rcases PEqualNP.Outside.L_meta_60324_aux.exists_good_omission hk b t hb htk htd with
    ⟨U, hU0, hUcard, hUdiff⟩
  refine ⟨U, ⟨hU0, ?_⟩, hUcard⟩
  intro basis bit hbit S hSmax E hEcard T hT0
  have hserves_iff : ∀ Y : Finset K, (0 : K) ∉ Y →
      (serves basis bit Y ↔ PEqualNP.Outside.L_meta_60324_aux.admissible Y) := by
    intro Y hY0
    have h29 := PEqualNP.Outside.L_meta_60324_aux.L29768_thm K k basis bit hbit hodd 1 Y hY0
    change (serves basis bit Y ↔ _) at h29
    rw [h29]
    constructor
    · rintro ⟨u, f, hf⟩
      refine ⟨u (0, 0), u (0, 1), f (0, 0), f (0, 1), fun z hz => ?_⟩
      exact (PEqualNP.Outside.L_meta_60324_aux.minorSum_one_iff
        (fun i j => f i (z⁻¹ * u j))).mp (hf z hz)
    · rintro ⟨u₀, u₁, f₀, f₁, hf⟩
      refine ⟨fun p => if p.2 = 0 then u₀ else u₁, fun p => if p.2 = 0 then f₀ else f₁,
        fun z hz => ?_⟩
      apply (PEqualNP.Outside.L_meta_60324_aux.minorSum_one_iff _).mpr
      simpa [PEqualNP.Outside.L_meta_60324_aux.Q4uf, PEqualNP.Outside.L_meta_60324_aux.Q4,
        PEqualNP.Outside.L_meta_60324_aux.mulLin] using hf z hz
  have hS_isMax : PEqualNP.Outside.L_meta_60324_aux.isMaximal S := by
    refine ⟨hSmax.1, (hserves_iff S hSmax.1).mp hSmax.2.1, fun z hz0 hzS hadm => ?_⟩
    have h0ins : (0 : K) ∉ insert z S := by
      intro h0
      rcases Finset.mem_insert.mp h0 with rfl | h
      · exact hz0 rfl
      · exact hSmax.1 h
    exact hSmax.2.2 z hz0 hzS ((hserves_iff (insert z S) h0ins).mpr hadm)
  have hY0 : (0 : K) ∉ ((U ∩ S) \ E) ∪ T := by
    intro h0
    rcases Finset.mem_union.mp h0 with h1 | h2
    · exact hU0 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h1).1).1
    · exact hT0 h2
  rw [hserves_iff _ hY0]
  constructor
  · intro hadm
    rcases PEqualNP.Outside.L_meta_60324_aux.exists_maximal_superset hY0 hadm with ⟨S', hS'max, hsub⟩
    have hSS' : S = S' := by
      by_contra hne
      have hge := hUdiff S S' hS_isMax hS'max hne
      have hsubE : (U ∩ S) \ S' ⊆ E := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzUS, hzS'⟩
        by_contra hzE
        exact hzS' (hsub (Finset.mem_union_left T (Finset.mem_sdiff.mpr ⟨hzUS, hzE⟩)))
      have hge' : delta - t ≤ ((U ∩ S) \ S').card := hge
      have hle' : ((U ∩ S) \ S').card ≤ delta - 1 - t := (Finset.card_le_card hsubE).trans hEcard
      omega
    subst hSS'
    exact Finset.subset_union_right.trans hsub
  · intro hTS
    have hsub : ((U ∩ S) \ E) ∪ T ⊆ S :=
      Finset.union_subset (Finset.sdiff_subset.trans Finset.inter_subset_right) hTS
    exact PEqualNP.Outside.L_meta_60324_aux.admissible_mono hsub hS_isMax.2.1
