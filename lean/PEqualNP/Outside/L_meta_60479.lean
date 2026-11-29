import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60479_aux.L29768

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

end PEqualNP.Outside.L_meta_60479_aux.L29768

namespace PEqualNP.Outside.L_meta_60479_aux

theorem L29768_thm : (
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
  exact PEqualNP.Outside.L_meta_60479_aux.L29768.final basis bit hbit odd s Z hZ


open Module

private abbrev F := ZMod 2
private abbrev V4 := F × F × F × F

private def q (v : V4) : F := (1 + v.1) * (1 + v.2.1) + v.2.2.1 * v.2.2.2

private def G1 : V4 := (1, 1, 0, 1)
private def G2 : V4 := (1, 1, 1, 0)
private def G3 : V4 := (0, 1, 0, 0)
private def G4 : V4 := (1, 0, 0, 0)

private def z10 : Fin 10 → V4 := ![G1, G2, G3, G4, G1+G2, G1+G3, G1+G4, G2+G3, G2+G4, G3+G4]
private def sh4 : Fin 4 → V4 := ![G2, G1+G2, G3, G4]
private def pinV : Bool → V4 := fun b => if b then G1 + G2 + G3 else G1

private theorem z10_inj : Function.Injective z10 := by decide +kernel
private theorem sh4_inj : Function.Injective sh4 := by decide +kernel
private theorem pinV_inj : Function.Injective pinV := by decide +kernel
private theorem z10_ne : ∀ m, z10 m ≠ 0 := by decide +kernel
private theorem sh4_ne : ∀ m, sh4 m ≠ 0 := by decide +kernel
private theorem pinV_ne : ∀ b, pinV b ≠ 0 := by decide +kernel
private theorem pinV_ne_sh4 : ∀ b m, pinV b ≠ sh4 m := by decide +kernel
private theorem q_zero : q 0 ≠ 0 := by decide +kernel
private theorem zmod2_cases (t : F) : t = 0 ∨ t = 1 := by revert t; decide +kernel
private theorem zmod2_add_self (t : F) : t + t = 0 := by revert t; decide +kernel

private theorem fz1 : ∀ m, q (z10 m) = 0 := by decide +kernel
private theorem fz2 : ∀ m (b : F), q (sh4 m + b • G1) = 0 := by decide +kernel
private theorem fz3 : ∀ (b : Bool), q (pinV b + (if b then (1 : F) else 0) • G1) = 0 := by
  decide +kernel
private theorem fz4 : q G1 = 0 := by decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxHeartbeats 4000000 in
private theorem pin_check :
    ∀ g1 : V4, q g1 = 0 → ∀ g2 : V4, q g2 = 0 → q (g1 + g2) = 0 →
    ∀ g3 : V4, q g3 = 0 → q (g1 + g3) = 0 → q (g2 + g3) = 0 →
    ∀ g4 : V4, q g4 = 0 → q (g1 + g4) = 0 → q (g2 + g4) = 0 → q (g3 + g4) = 0 →
    (∀ t : V4, q (t + g2) = 0 → q (t + (g1 + g2)) = 0 → q (t + g3) = 0 → q (t + g4) = 0 →
      q (t + g1) = 0 → t = 0) ∧
    (∀ t : V4, q (t + g2) = 0 → q (t + (g1 + g2)) = 0 → q (t + g3) = 0 → q (t + g4) = 0 →
      q (t + (g1 + g2 + g3)) = 0 → t = g1) := by
  decide +kernel

private theorem det_one_add {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (ZMod 2)) :
    (1 + M).det = ∑ J : Finset ι,
      (M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val)).det := by
  have h := (Matrix.detRowAlternating (R := ZMod 2) (n := ι)).toMultilinearMap.map_add_univ M
    (1 : Matrix ι ι (ZMod 2))
  rw [add_comm]
  have h' : (M + 1).det =
      ∑ J : Finset ι, (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))).det := h
  refine h'.trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [Matrix.twoBlockTriangular_det _ (fun i => i ∈ J)]
  · have h1 : Matrix.toSquareBlockProp
        (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => i ∈ J) =
        M.submatrix (fun i : ↥J => i.val) (fun j : ↥J => j.val) := by
      ext i j
      simp [Matrix.toSquareBlockProp, Matrix.toBlock, Finset.piecewise, i.2]
    have h2 : Matrix.toSquareBlockProp
        (Matrix.of (J.piecewise M (1 : Matrix ι ι (ZMod 2)))) (fun i => ¬ i ∈ J) = 1 := by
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

private def e2 : Fin 2 ≃ Fin 1 × Fin 2 where
  toFun := fun p => (0, p)
  invFun := fun i => i.2
  left_inv := fun _ => rfl
  right_inv := fun i => Prod.ext (Subsingleton.elim _ _) rfl

private theorem crit (H : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) F) :
    (∃ U : Finset (Fin 1), U.Nonempty ∧ minorSum H U ≠ 0) ↔
      q (H (0, 0) (0, 0), H (0, 1) (0, 1), H (0, 0) (0, 1), H (0, 1) (0, 0)) = 0 := by
  have hc := compress H (Finset.univ : Finset (Fin 1))
  have hr : restr H ((Finset.univ : Finset (Fin 1)) ×ˢ (Finset.univ : Finset (Fin 2))) = H := by
    ext i j
    exact ite_eq_left_iff.mpr fun h => (h (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)).elim
  have hp : (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} := by decide
  rw [hr, hp, Finset.sum_pair (by decide), minorSum_empty] at hc
  have hdet : (1 + H).det = q (H (0, 0) (0, 0), H (0, 1) (0, 1), H (0, 0) (0, 1), H (0, 1) (0, 0)) := by
    rw [← Matrix.det_submatrix_equiv_self e2, Matrix.det_fin_two]
    have h2 : ∀ x y : F, x - y = x + y := by decide
    rw [h2]
    simp [e2, q]
  rw [← hdet, hc]
  constructor
  · rintro ⟨U, hU, hne⟩
    have hUu : U = Finset.univ := by
      obtain ⟨a, ha⟩ := hU
      ext b
      constructor
      · intro _; exact Finset.mem_univ _
      · intro _; rw [Subsingleton.elim b a]; exact ha
    rw [hUu] at hne
    rcases zmod2_cases (minorSum H Finset.univ) with h | h
    · exact absurd h hne
    · rw [h]; decide
  · intro h
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_⟩
    intro h0
    rw [h0] at h
    exact absurd h (by decide)

private theorem realize {K : Type} [Field K] [Algebra F K] [FiniteDimensional F K]
    {N : Type} [AddCommGroup N] [Module F N] [Module.Finite F N]
    (ι : N →ₗ[F] K) (hι : Function.Injective ι)
    (hdim : 2 * finrank F N < finrank F K) (Ψ : N →ₗ[F] V4) :
    ∃ (t : K) (f0 f1 : K →ₗ[F] F), ∀ n,
      (f0 (ι n * 1), f1 (ι n * t), f0 (ι n * t), f1 (ι n * 1)) = Ψ n := by
  have : Finite K := Module.finite_of_finite F
  have : Finite N := Module.finite_of_finite F
  have hcard : Nat.card (N × N) < Nat.card K := by
    rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F) (V := N),
      Module.natCard_eq_pow_finrank (K := F) (V := K), ← pow_add, Nat.card_zmod]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t : K, ∀ x y : N, ι x * (ι y)⁻¹ ≠ t := by
    by_contra hcon
    push Not at hcon
    have hsurj : Function.Surjective (fun p : N × N => ι p.1 * (ι p.2)⁻¹) := fun t => by
      obtain ⟨x, y, h⟩ := hcon t
      exact ⟨(x, y), h⟩
    exact absurd (Nat.card_le_card_of_surjective _ hsurj) (not_le.mpr hcard)
  let T : N × N →ₗ[F] K := ι.coprod ((LinearMap.mulRight F t) ∘ₗ ι)
  have hT : ∀ x y, T (x, y) = ι x + ι y * t := fun x y => by
    simp [T, LinearMap.coprod_apply]
  have hTker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨x, y⟩ h
    rw [hT] at h
    by_cases hy : ι y = 0
    · rw [hy, zero_mul, add_zero] at h
      rw [hι (h.trans (map_zero ι).symm), hι (hy.trans (map_zero ι).symm)]
      rfl
    · exfalso
      apply ht (-x) y
      rw [map_neg, eq_comm]
      field_simp
      linear_combination h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hTker
  have hg' : ∀ p, g (T p) = p := fun p => LinearMap.congr_fun hg p
  refine ⟨t, ((LinearMap.fst F F (F × F × F) ∘ₗ Ψ).coprod (LinearMap.fst F F F ∘ₗ
      LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g,
    ((LinearMap.snd F F F ∘ₗ LinearMap.snd F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ
      Ψ).coprod (LinearMap.fst F F (F × F) ∘ₗ LinearMap.snd F F (F × F × F) ∘ₗ Ψ)) ∘ₗ g, ?_⟩
  intro n
  have e1 : ι n * 1 = T (n, 0) := by rw [hT, map_zero, zero_mul, add_zero, mul_one]
  have e2 : ι n * t = T (0, n) := by rw [hT, map_zero, zero_add]
  rw [e1, e2]
  simp [hg', LinearMap.coprod_apply]

private def dot {r : ℕ} (a x : Fin r → F) : F := ∑ i, a i * x i

private lemma dot_add_left {r : ℕ} (a b x : Fin r → F) : dot (a + b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right {r : ℕ} (a x y : Fin r → F) : dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_smul_left {r : ℕ} (c : F) (a x : Fin r → F) : dot (c • a) x = c * dot a x := by
  simp [dot, mul_assoc, Finset.mul_sum]

private lemma dot_zero_left {r : ℕ} (x : Fin r → F) : dot 0 x = 0 := by
  simp [dot]

private lemma dot_zero_right {r : ℕ} (a : Fin r → F) : dot a 0 = 0 := by
  simp [dot]

private lemma dot_single_left {r : ℕ} (i : Fin r) (x : Fin r → F) :
    dot (Pi.single i 1) x = x i := by
  simp [dot, Pi.single_apply]

private lemma dot_single_right {r : ℕ} (a : Fin r → F) (i : Fin r) :
    dot a (Pi.single i 1) = a i := by
  simp [dot, Pi.single_apply]

private lemma vec_eq_sum_single {r : ℕ} (x : Fin r → F) :
    x = ∑ i : Fin r, x i • Pi.single i (1 : F) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma single_ne {r : ℕ} (i : Fin r) : (Pi.single i 1 : Fin r → F) ≠ 0 := by
  intro h
  have := congrFun h i
  simp at this

private lemma single_inj {r : ℕ} {i i' : Fin r}
    (h : (Pi.single i 1 : Fin r → F) = Pi.single i' 1) : i = i' := by
  have := congrFun h i
  by_contra hne
  simp [Pi.single_apply, hne] at this

private def ptC {r : ℕ} : Fin 10 ⊕ (Fin 4 × Fin r) → V4 × (Fin r → F)
  | .inl m => (z10 m, 0)
  | .inr (m, i) => (sh4 m, Pi.single i 1)

private lemma ptC_inj {r : ℕ} : Function.Injective (@ptC r) := by
  rintro (m | ⟨m, i⟩) (m' | ⟨m', i'⟩) h <;> simp only [ptC, Prod.mk.injEq] at h
  · rw [z10_inj h.1]
  · exact absurd h.2.symm (single_ne i')
  · exact absurd h.2 (single_ne i)
  · rw [sh4_inj h.1, single_inj h.2]

private lemma ptC_fst {r : ℕ} (idx : Fin 10 ⊕ (Fin 4 × Fin r)) : (ptC idx).1 ≠ 0 := by
  rcases idx with m | ⟨m, i⟩
  · exact z10_ne m
  · exact sh4_ne m

private theorem part1_core {K : Type} [Field K] [DecidableEq K] [Algebra F K] [FiniteDimensional F K]
    (odd : finrank F K % 2 = 1) (r : ℕ) (hk : 2 * (r + 4) ≤ finrank F K)
    (ι : (Fin r → F) →ₗ[F] K) (hι : Function.Injective ι) :
    ∃ (C : Finset K) (pin : Fin r × Bool → K),
      C.card = 10 + 4 * r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
      Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
      ∀ Srv : Finset K → Prop,
        (∀ Y : Finset K, (0 : K) ∉ Y → (Srv Y ↔
          ∃ (u : Fin 1 × Fin 2 → K) (f : Fin 1 × Fin 2 → (K →ₗ[F] F)), ∀ z ∈ Y,
            ∃ U : Finset (Fin 1), U.Nonempty ∧
              minorSum (fun i j => f i (z⁻¹ * u j)) U ≠ 0)) →
        ∀ (X : Finset (Fin r → F)), (0 : Fin r → F) ∉ X →
          ∀ (a : Fin r → F) (d : ℕ),
            let Z := X.image (fun x => (ι x)⁻¹)
            let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
            (∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ Srv ((Z \ D) ∪ T)) ↔
              (X.filter (fun x => dot a x = 0)).card ≤ d := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  have hWr : finrank F (LinearMap.range ι) + finrank F W = finrank F K :=
    Submodule.finrank_add_eq_of_isCompl hW
  have hιr : finrank F (LinearMap.range ι) = r := by
    rw [LinearMap.finrank_range_of_inj hι, Module.finrank_fin_fun]
  have hV4 : finrank F V4 = 4 := by simp [Module.finrank_prod]
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F V4 ≤ finrank F W by omega)
  let E : V4 × (Fin r → F) →ₗ[F] K := (W.subtype ∘ₗ j).coprod ι
  have hE_apply : ∀ (w : V4) (x : Fin r → F), E (w, x) = (j w : K) + ι x := fun w x => by
    simp [E, LinearMap.coprod_apply]
  have hE0 : ∀ n, E n = 0 → n = 0 := by
    rintro ⟨w, x⟩ h
    rw [hE_apply] at h
    have hw_mem : (j w : K) ∈ LinearMap.range ι := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact (LinearMap.range ι).neg_mem ⟨x, rfl⟩
    have hw0 : (j w : K) = 0 := by
      have hinf : (j w : K) ∈ LinearMap.range ι ⊓ W := Submodule.mem_inf.mpr ⟨hw_mem, (j w).2⟩
      rw [hW.inf_eq_bot] at hinf
      exact (Submodule.mem_bot F).mp hinf
    have hw : w = 0 := hj (Subtype.ext (by rw [hw0, map_zero]; rfl))
    rw [hw0, zero_add] at h
    have hx : x = 0 := hι (h.trans (map_zero ι).symm)
    rw [hw, hx]; rfl
  have hE : Function.Injective E := (injective_iff_map_eq_zero E).mpr hE0
  have hE_not_range : ∀ (w : V4) (x : Fin r → F), w ≠ 0 → E (w, x) ∉ LinearMap.range ι := by
    intro w x hw hmem
    rw [hE_apply] at hmem
    have hjmem : (j w : K) ∈ LinearMap.range ι := by
      have := (LinearMap.range ι).sub_mem hmem ⟨x, rfl⟩
      simpa using this
    have hj0 : (j w : K) = 0 := by
      have hinf : (j w : K) ∈ LinearMap.range ι ⊓ W := Submodule.mem_inf.mpr ⟨hjmem, (j w).2⟩
      rw [hW.inf_eq_bot] at hinf
      exact (Submodule.mem_bot F).mp hinf
    exact hw (hj (Subtype.ext (by rw [hj0, map_zero]; rfl)))
  have hE_ne_zero : ∀ (w : V4) (x : Fin r → F), w ≠ 0 → E (w, x) ≠ 0 := by
    intro w x hw h0
    exact hw (congrArg Prod.fst (hE0 (w, x) h0))
  have hdim : 2 * finrank F (V4 × (Fin r → F)) < finrank F K := by
    rw [Module.finrank_prod, hV4, Module.finrank_fin_fun]
    omega
  let C : Finset K := Finset.univ.image (fun idx : Fin 10 ⊕ (Fin 4 × Fin r) => (E (ptC idx))⁻¹)
  let pin : Fin r × Bool → K := fun p => (E (pinV p.2, Pi.single p.1 1))⁻¹
  refine ⟨C, pin, ?_, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun idx : Fin 10 ⊕ (Fin 4 × Fin r) => (E (ptC idx))⁻¹) :=
      fun a b h => ptC_inj (hE (inv_injective h))
    rw [Finset.card_image_of_injective _ hinj]
    simp [Fintype.card_sum, Fintype.card_prod]
  · intro z hz
    obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨inv_ne_zero (hE_ne_zero _ _ (ptC_fst idx)), ?_⟩
    rw [inv_inv]
    exact hE_not_range _ _ (ptC_fst idx)
  · intro p1 p2 h
    have heq := hE (inv_injective h)
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (single_inj heq.2) (pinV_inj heq.1)
  · intro p
    refine ⟨inv_ne_zero (hE_ne_zero _ _ (pinV_ne p.2)), ?_, ?_⟩
    · intro hmem
      obtain ⟨idx, -, heq⟩ := Finset.mem_image.mp hmem
      have hpair := hE (inv_injective heq)
      rcases idx with m | ⟨m, i⟩
      · simp only [ptC, Prod.mk.injEq] at hpair
        exact single_ne p.1 hpair.2.symm
      · simp only [ptC, Prod.mk.injEq] at hpair
        exact pinV_ne_sh4 p.2 m hpair.1.symm
    · rw [inv_inv]
      exact hE_not_range _ _ (pinV_ne p.2)
  · intro Srv hSrv X hX0 a d Z T
    have hT0 : (0 : K) ∉ T := by
      intro h0
      rcases Finset.mem_union.mp h0 with hc | hp
      · obtain ⟨idx, -, heq⟩ := Finset.mem_image.mp hc
        exact hE_ne_zero _ _ (ptC_fst idx) (inv_eq_zero.mp heq)
      · obtain ⟨i, -, heq⟩ := Finset.mem_image.mp hp
        exact hE_ne_zero _ _ (pinV_ne _) (inv_eq_zero.mp heq)
    have hsub_char : ∀ X' : Finset (Fin r → F), (0 : Fin r → F) ∉ X' →
        (Srv (X'.image (fun x => (ι x)⁻¹) ∪ T) ↔ ∀ x ∈ X', dot a x = 1) := by
      intro X' hX'0
      have hY0 : (0 : K) ∉ X'.image (fun x => (ι x)⁻¹) ∪ T := by
        intro h0
        rcases Finset.mem_union.mp h0 with hx | ht
        · obtain ⟨x, hx', heq⟩ := Finset.mem_image.mp hx
          have hx0 : ι x = 0 := inv_eq_zero.mp heq
          exact hX'0 (hι (hx0.trans (map_zero ι).symm) ▸ hx')
        · exact hT0 ht
      rw [hSrv _ hY0]
      constructor
      · rintro ⟨u, f, hcr⟩
        let φ : K →ₗ[F] V4 := ((f (0, 0)) ∘ₗ LinearMap.mulRight F (u (0, 0))).prod
          (((f (0, 1)) ∘ₗ LinearMap.mulRight F (u (0, 1))).prod
            (((f (0, 0)) ∘ₗ LinearMap.mulRight F (u (0, 1))).prod
              ((f (0, 1)) ∘ₗ LinearMap.mulRight F (u (0, 0)))))
        let Φ : V4 × (Fin r → F) →ₗ[F] V4 := φ ∘ₗ E
        have hq_mem : ∀ n : V4 × (Fin r → F), (E n)⁻¹ ∈ X'.image (fun x => (ι x)⁻¹) ∪ T →
            q (Φ n) = 0 := by
          intro n hn
          have := (crit (fun i j => f i (((E n)⁻¹)⁻¹ * u j))).mp (hcr _ hn)
          change q (f (0, 0) (E n * u (0, 0)), f (0, 1) (E n * u (0, 1)), f (0, 0) (E n * u (0, 1)), f (0, 1) (E n * u (0, 0))) = 0
          simpa only [inv_inv] using this
        have hC_mem : ∀ idx : Fin 10 ⊕ (Fin 4 × Fin r), q (Φ (ptC idx)) = 0 := fun idx =>
          hq_mem _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_univ idx))))
        have hpin_mem : ∀ i : Fin r, q (Φ (pinV (decide (a i ≠ 0)), Pi.single i 1)) = 0 := fun i =>
          hq_mem _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        have hadd : ∀ u v : V4, Φ (u + v, 0) = Φ (u, 0) + Φ (v, 0) := by
          intro u v; rw [← map_add]; simp
        have hsh : ∀ (u : V4) (i : Fin r), Φ (u, Pi.single i 1) = Φ (0, Pi.single i 1) + Φ (u, 0) := by
          intro u i; rw [← map_add]; simp
        set g1 := Φ (G1, 0)
        set g2 := Φ (G2, 0)
        set g3 := Φ (G3, 0)
        set g4 := Φ (G4, 0)
        obtain ⟨hpin0, hpin1⟩ := pin_check
          g1 (hC_mem (.inl 0))
          g2 (hC_mem (.inl 1)) (by rw [← hadd]; exact hC_mem (.inl 4))
          g3 (hC_mem (.inl 2)) (by rw [← hadd]; exact hC_mem (.inl 5))
            (by rw [← hadd]; exact hC_mem (.inl 7))
          g4 (hC_mem (.inl 3)) (by rw [← hadd]; exact hC_mem (.inl 6))
            (by rw [← hadd]; exact hC_mem (.inl 8)) (by rw [← hadd]; exact hC_mem (.inl 9))
        have hcoord : ∀ i : Fin r, Φ (0, Pi.single i 1) = a i • g1 := by
          intro i
          have s0 : q (Φ (0, Pi.single i 1) + g2) = 0 := by
            rw [← hsh]; exact hC_mem (.inr (0, i))
          have s1 : q (Φ (0, Pi.single i 1) + (g1 + g2)) = 0 := by
            rw [← hadd, ← hsh]; exact hC_mem (.inr (1, i))
          have s2 : q (Φ (0, Pi.single i 1) + g3) = 0 := by
            rw [← hsh]; exact hC_mem (.inr (2, i))
          have s3 : q (Φ (0, Pi.single i 1) + g4) = 0 := by
            rw [← hsh]; exact hC_mem (.inr (3, i))
          have hp := hpin_mem i
          rcases zmod2_cases (a i) with hai | hai
          · rw [hai, zero_smul]
            simp only [hai, ne_eq, not_true_eq_false, decide_false, pinV, Bool.false_eq_true,
              ↓reduceIte] at hp
            rw [hsh] at hp
            exact hpin0 _ s0 s1 s2 s3 hp
          · rw [hai, one_smul]
            have hne1 : (1 : F) ≠ 0 := by decide
            simp only [hai, ne_eq, hne1, not_false_eq_true, decide_true, pinV, ↓reduceIte] at hp
            rw [hsh, hadd, hadd] at hp
            exact hpin1 _ s0 s1 s2 s3 hp
        have hvec : ∀ x : Fin r → F, Φ (0, x) = dot a x • g1 := by
          intro x
          conv_lhs => rw [vec_eq_sum_single x]
          have hpair_sum : (0, ∑ i : Fin r, x i • Pi.single i (1 : F)) =
              ∑ i : Fin r, x i • ((0 : V4), Pi.single i (1 : F)) := by
            apply Prod.ext
            · simp [Prod.fst_sum]
            · simp [Prod.snd_sum]
          rw [hpair_sum, map_sum]
          simp only [map_smul, hcoord, smul_smul, dot, Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm]
        intro x hx
        have hEx : E (0, x) = ι x := by rw [hE_apply, map_zero]; simp
        have hqx : q (Φ (0, x)) = 0 := hq_mem (0, x) (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨x, hx, by rw [hEx]⟩))
        rw [hvec x] at hqx
        rcases zmod2_cases (dot a x) with h0 | h1
        · rw [h0, zero_smul] at hqx
          exact (q_zero hqx).elim
        · exact h1
      · intro hdot
        let dotL : (Fin r → F) →ₗ[F] F :=
          { toFun := fun x => dot a x
            map_add' := fun x y => dot_add_right a x y
            map_smul' := fun c x => by simp [dot, mul_left_comm, Finset.mul_sum] }
        let Ψ : V4 × (Fin r → F) →ₗ[F] V4 :=
          LinearMap.id.coprod ((LinearMap.toSpanSingleton F V4 G1) ∘ₗ dotL)
        have hΨ : ∀ w x, Ψ (w, x) = w + dot a x • G1 := fun w x => by
          simp [Ψ, dotL, LinearMap.coprod_apply]
        obtain ⟨t, f0, f1, hreal⟩ := realize E hE hdim Ψ
        refine ⟨fun p => if p.2 = 0 then 1 else t, fun p => if p.2 = 0 then f0 else f1, ?_⟩
        intro z hz
        refine (crit _).mpr ?_
        have hstep : ∀ n : V4 × (Fin r → F), z = (E n)⁻¹ → q (Ψ n) = 0 →
            q (f0 (z⁻¹ * 1), f1 (z⁻¹ * t), f0 (z⁻¹ * t), f1 (z⁻¹ * 1)) = 0 := by
          intro n rfl hqn
          rw [inv_inv, hreal n]
          exact hqn
        rcases Finset.mem_union.mp hz with hzX | hzT
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzX
          have hEx : E (0, x) = ι x := by rw [hE_apply, map_zero]; simp
          refine hstep (0, x) (by rw [hEx]) ?_
          rw [hΨ, zero_add, hdot x hx, one_smul]
          exact fz4
        · rcases Finset.mem_union.mp hzT with hzC | hzP
          · obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hzC
            refine hstep (ptC idx) rfl ?_
            rcases idx with m | ⟨m, i⟩
            · rw [ptC, hΨ, dot_zero_right, zero_smul, add_zero]
              exact fz1 m
            · rw [ptC, hΨ, dot_single_right]
              exact fz2 m (a i)
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzP
            refine hstep (pinV (decide (a i ≠ 0)), Pi.single i 1) rfl ?_
            rw [hΨ, dot_single_right]
            have hbi : a i • G1 = (if decide (a i ≠ 0) then (1 : F) else 0) • G1 := by
              rcases zmod2_cases (a i) with h | h <;> simp [h]
            rw [hbi]
            exact fz3 (decide (a i ≠ 0))
    have hinj_inv : Function.Injective (fun x : Fin r → F => (ι x)⁻¹) :=
      fun x y h => hι (inv_injective h)
    constructor
    · rintro ⟨D, hDZ, hDd, hsrv⟩
      let X' := X.filter (fun x => (ι x)⁻¹ ∉ D)
      have hX'0 : (0 : Fin r → F) ∉ X' := fun h => hX0 (Finset.mem_filter.mp h).1
      have hZD : Z \ D = X'.image (fun x => (ι x)⁻¹) := by
        ext z
        simp only [Z, X', Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hzD⟩
          exact ⟨x, ⟨hx, hzD⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hzD⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, hzD⟩
      rw [hZD] at hsrv
      have hgood := (hsub_char X' hX'0).mp hsrv
      have hsubD : (X.filter (fun x => dot a x = 0)).image (fun x => (ι x)⁻¹) ⊆ D := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hxX, hx0⟩ := Finset.mem_filter.mp hx
        by_contra hnotD
        have h1 := hgood x (Finset.mem_filter.mpr ⟨hxX, hnotD⟩)
        rw [hx0] at h1
        exact absurd h1 (by decide)
      calc (X.filter (fun x => dot a x = 0)).card
          = ((X.filter (fun x => dot a x = 0)).image (fun x => (ι x)⁻¹)).card :=
            (Finset.card_image_of_injective _ hinj_inv).symm
        _ ≤ D.card := Finset.card_le_card hsubD
        _ ≤ d := hDd
    · intro hle
      let D := (X.filter (fun x => dot a x = 0)).image (fun x => (ι x)⁻¹)
      let X' := X.filter (fun x => dot a x ≠ 0)
      have hX'0 : (0 : Fin r → F) ∉ X' := fun h => hX0 (Finset.mem_filter.mp h).1
      refine ⟨D, ?_, ?_, ?_⟩
      · exact Finset.image_subset_image (Finset.filter_subset _ _)
      · rw [Finset.card_image_of_injective _ hinj_inv]; exact hle
      · have hZD : Z \ D = X'.image (fun x => (ι x)⁻¹) := by
          ext z
          simp only [Z, D, X', Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨⟨x, hx, rfl⟩, hnotD⟩
            refine ⟨x, ⟨hx, fun h0 => hnotD ⟨x, ⟨hx, h0⟩, rfl⟩⟩, rfl⟩
          · rintro ⟨x, ⟨hx, hne0⟩, rfl⟩
            refine ⟨⟨x, hx, rfl⟩, ?_⟩
            rintro ⟨y, ⟨_, hy0⟩, hyx⟩
            exact hne0 (hinj_inv hyx ▸ hy0)
        rw [hZD]
        exact (hsub_char X' hX'0).mpr fun x hx =>
          (zmod2_cases (dot a x)).resolve_left (Finset.mem_filter.mp hx).2

private def price {r : ℕ} (X : Finset (Fin r → F)) (a : Fin r → F) : ℕ :=
  (X.filter (fun x => dot a x = 0)).card

private def isPair {r : ℕ} (X : Finset (Fin r → F)) : Prop :=
  (0 : Fin r → F) ∉ X ∧ X.card = 2

private lemma price_pair {r : ℕ} {x y : Fin r → F} (hne : x ≠ y) (a : Fin r → F) :
    price {x, y} a = (if dot a x = 0 then 1 else 0) + (if dot a y = 0 then 1 else 0) := by
  unfold price
  have hdisj : Disjoint ({x} : Finset _) ({y} : Finset _) := Finset.disjoint_singleton.mpr hne
  have hun : ({x, y} : Finset _) = {x} ∪ {y} := by ext z; simp
  rw [hun, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hdisj)]
  congr 1
  · by_cases h : dot a x = 0 <;> simp [Finset.filter_singleton, h]
  · by_cases h : dot a y = 0 <;> simp [Finset.filter_singleton, h]

private def evalHist {r : ℕ} (next : List ℕ → (Fin r → F)) (X : Finset (Fin r → F)) :
    ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let h := evalHist next X k
    h ++ [price X (next h)]

private lemma evalHist_length {r : ℕ} (next : List ℕ → (Fin r → F)) (X : Finset (Fin r → F))
    (k : ℕ) : (evalHist next X k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [evalHist, ih]

private def nextUpper (r : ℕ) (hr : 3 ≤ r) (hist : List ℕ) : Fin r → F :=
  if h1 : hist.length < r then Pi.single ⟨hist.length, h1⟩ 1
  else if h2 : hist.length < 2 * r - 1 then
    let p : Fin r :=
      ((List.finRange r).find? (fun j : Fin r => decide (hist.getD j.val 0 = 1))).getD
        ⟨0, by omega⟩
    let t := hist.length - r
    let q : Fin r := if t < p.val then ⟨t, by omega⟩ else ⟨t + 1, by omega⟩
    Pi.single p 1 + Pi.single q 1
  else 0

private lemma ofFn_take_evalHist {r m : ℕ} (next : List ℕ → (Fin r → F))
    (X : Finset (Fin r → F)) (k : ℕ) (hk : k ≤ m) :
    (List.ofFn (fun i : Fin m => price X (next (evalHist next X i.val)))).take k =
      evalHist next X k := by
  induction k with
  | zero => simp [evalHist]
  | succ k ih =>
    have hlt : k < (List.ofFn (fun i : Fin m => price X (next (evalHist next X i.val)))).length := by
      simp; omega
    rw [List.take_succ_eq_append_getElem hlt, ih (by omega)]
    simp [evalHist]

private lemma upper_query (r m : ℕ) (hr : 3 ≤ r) (hm : 2 * r - 1 ≤ m) :
    ∃ (next : List ℕ → (Fin r → F)) (trace : Finset (Fin r → F) → Fin m → ℕ),
      (∀ X : Finset (Fin r → F), isPair X → ∀ i : Fin m,
        trace X i = price X (next ((List.ofFn (trace X)).take i.val))) ∧
      ∀ X Y : Finset (Fin r → F), isPair X → isPair Y → trace X = trace Y → X = Y := by
  let next := nextUpper r hr
  let trace : Finset (Fin r → F) → Fin m → ℕ :=
    fun X i => price X (next (evalHist next X i.val))
  refine ⟨next, trace, ?_, ?_⟩
  · intro X _ i
    rw [ofFn_take_evalHist next X i.val (by omega)]
  · intro X Y hX hY htr
    have hhist_eq : ∀ k ≤ m, evalHist next X k = evalHist next Y k := by
      intro k hk
      have h1 := ofFn_take_evalHist next X k hk
      have h2 := ofFn_take_evalHist next Y k hk
      rw [← h1, ← h2]
      exact congrArg (List.take k) (congrArg List.ofFn htr)
    have hcoord_eq : ∀ j : Fin r, price X (Pi.single j 1) = price Y (Pi.single j 1) := by
      intro j
      have hi : trace X ⟨j.val, by omega⟩ = trace Y ⟨j.val, by omega⟩ :=
        congrFun htr ⟨j.val, by omega⟩
      have hlen : (evalHist next X j.val).length = j.val := evalHist_length next X j.val
      have hnx : next (evalHist next X j.val) = Pi.single j 1 := by
        simp only [next, nextUpper, hlen, j.isLt, ↓reduceDIte]
      have hny : next (evalHist next Y j.val) = Pi.single j 1 := by
        rw [← hhist_eq j.val (by omega)]; exact hnx
      simpa only [trace, hnx, hny] using hi
    obtain ⟨x1, x2, hxne, rfl⟩ := Finset.card_eq_two.mp hX.2
    obtain ⟨y1, y2, hyne, rfl⟩ := Finset.card_eq_two.mp hY.2
    have hdiff_ex : ∃ j : Fin r, x1 j ≠ x2 j := by
      by_contra h
      push Not at h
      exact hxne (funext h)
    have hprice_single : ∀ {u v : Fin r → F} (_huv : u ≠ v) (j : Fin r),
        price {u, v} (Pi.single j 1) = (if u j = 0 then 1 else 0) + (if v j = 0 then 1 else 0) := by
      intro u v huv j
      rw [price_pair huv, dot_single_left, dot_single_left]
    have hfind_some : ∀ k, r ≤ k → k < 2 * r - 1 →
        ∃ p : Fin r,
          ((List.finRange r).find? (fun j : Fin r =>
            decide ((evalHist next {x1, x2} k).getD j.val 0 = 1))) = some p ∧
          price {x1, x2} (Pi.single p 1) = 1 ∧
          ∀ k', r ≤ k' → k' < 2 * r - 1 →
            ((List.finRange r).find? (fun j : Fin r =>
              decide ((evalHist next {x1, x2} k').getD j.val 0 = 1))) = some p := by
      have hget_prefix : ∀ k, r ≤ k → k ≤ m → ∀ j : Fin r,
          (evalHist next {x1, x2} k).getD j.val 0 = price {x1, x2} (Pi.single j 1) := by
        intro k hk1 hk2 j
        rw [← ofFn_take_evalHist next {x1, x2} k hk2]
        have hlt : j.val < ((List.ofFn (trace {x1, x2})).take k).length := by simp; omega
        rw [List.getD_eq_getElem _ _ hlt, List.getElem_take, List.getElem_ofFn]
        have hlen : (evalHist next {x1, x2} j.val).length = j.val := evalHist_length next _ j.val
        have hnx : next (evalHist next {x1, x2} j.val) = Pi.single j 1 := by
          simp only [next, nextUpper, hlen, j.isLt, ↓reduceDIte]
        simpa only [trace, hnx]
      have hex_p : ∃ j ∈ List.finRange r,
          decide (price {x1, x2} (Pi.single j 1) = 1) = true := by
        obtain ⟨j0, hj0⟩ := hdiff_ex
        refine ⟨j0, List.mem_finRange j0, ?_⟩
        rw [decide_eq_true_iff, hprice_single hxne]
        rcases zmod2_cases (x1 j0) with h1 | h1 <;> rcases zmod2_cases (x2 j0) with h2 | h2
        · exact absurd (h1.trans h2.symm) hj0
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (h1.trans h2.symm) hj0
      have hne_none : (List.finRange r).find? (fun j : Fin r =>
          decide (price {x1, x2} (Pi.single j 1) = 1)) ≠ none := by
        intro hnone
        obtain ⟨j0, hj0m, hj0p⟩ := hex_p
        exact absurd (List.find?_eq_none.mp hnone j0 hj0m) (by simp [hj0p])
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hne_none
      have hps := List.find?_some hp
      have hp1 : price {x1, x2} (Pi.single p 1) = 1 := of_decide_eq_true hps
      intro k hk1 hk2
      have heq_f : ∀ k', r ≤ k' → k' < 2 * r - 1 →
          (List.finRange r).find? (fun j : Fin r =>
            decide ((evalHist next {x1, x2} k').getD j.val 0 = 1)) = some p := by
        intro k' hk1' hk2'
        rw [← hp]
        congr 1; funext j
        rw [hget_prefix k' hk1' (by omega) j]
      exact ⟨p, heq_f k hk1 hk2, hp1, heq_f⟩
    obtain ⟨p, -, hp1, hfind_all⟩ := hfind_some r (le_refl r) (by omega)
    have hpy1 : price {y1, y2} (Pi.single p 1) = 1 := by rw [← hcoord_eq p]; exact hp1
    have hpx_ne : x1 p ≠ x2 p := by
      rw [hprice_single hxne] at hp1
      rcases zmod2_cases (x1 p) with h1 | h1 <;> rcases zmod2_cases (x2 p) with h2 | h2 <;>
        simp [h1, h2] at hp1 ⊢
    have hpy_ne : y1 p ≠ y2 p := by
      rw [hprice_single hyne] at hpy1
      rcases zmod2_cases (y1 p) with h1 | h1 <;> rcases zmod2_cases (y2 p) with h2 | h2 <;>
        simp [h1, h2] at hpy1 ⊢
    let uX := if x1 p = 0 then x1 else x2
    let vX := if x1 p = 0 then x2 else x1
    let uY := if y1 p = 0 then y1 else y2
    let vY := if y1 p = 0 then y2 else y1
    have hX_uv : ({x1, x2} : Finset _) = {uX, vX} := by
      by_cases h : x1 p = 0 <;> simp [uX, vX, h, Finset.pair_comm]
    have hY_uv : ({y1, y2} : Finset _) = {uY, vY} := by
      by_cases h : y1 p = 0 <;> simp [uY, vY, h, Finset.pair_comm]
    have huX_p : uX p = 0 := by
      by_cases h : x1 p = 0
      · simp [uX, h]
      · simp [uX, h]
        rcases zmod2_cases (x1 p) with h1 | h1
        · exact absurd h1 h
        · rcases zmod2_cases (x2 p) with h2 | h2
          · exact h2
          · exact absurd (h1.trans h2.symm) hpx_ne
    have hvX_p : vX p = 1 := by
      by_cases h : x1 p = 0
      · simp [vX, h]
        rcases zmod2_cases (x2 p) with h2 | h2
        · exact absurd (h.trans h2.symm) hpx_ne
        · exact h2
      · simp [vX, h]
        exact (zmod2_cases (x1 p)).resolve_left h
    have huY_p : uY p = 0 := by
      by_cases h : y1 p = 0
      · simp [uY, h]
      · simp [uY, h]
        rcases zmod2_cases (y1 p) with h1 | h1
        · exact absurd h1 h
        · rcases zmod2_cases (y2 p) with h2 | h2
          · exact h2
          · exact absurd (h1.trans h2.symm) hpy_ne
    have hvY_p : vY p = 1 := by
      by_cases h : y1 p = 0
      · simp [vY, h]
        rcases zmod2_cases (y2 p) with h2 | h2
        · exact absurd (h.trans h2.symm) hpy_ne
        · exact h2
      · simp [vY, h]
        exact (zmod2_cases (y1 p)).resolve_left h
    have huvX_ne : uX ≠ vX := fun h => by have := congrFun h p; rw [huX_p, hvX_p] at this; exact absurd this (by decide)
    have huvY_ne : uY ≠ vY := fun h => by have := congrFun h p; rw [huY_p, hvY_p] at this; exact absurd this (by decide)
    have huv_eq : ∀ j : Fin r, uX j = uY j ∧ vX j = vY j := by
      intro j
      by_cases hjp : j = p
      · subst hjp; exact ⟨huX_p.trans huY_p.symm, hvX_p.trans hvY_p.symm⟩
      · have hcj := hcoord_eq j
        rw [hX_uv, hY_uv, hprice_single huvX_ne j, hprice_single huvY_ne j] at hcj
        by_cases h1 : (if uX j = 0 then 1 else 0) + (if vX j = 0 then 1 else 0) = 1
        · have h1y : (if uY j = 0 then 1 else 0) + (if vY j = 0 then 1 else 0) = 1 := hcj.symm.trans h1
          have hxv : vX j = 1 + uX j := by
            rcases zmod2_cases (uX j) with ha | ha <;> rcases zmod2_cases (vX j) with hb | hb <;>
              (simp [ha, hb] at h1 ⊢; try decide)
          have hyv : vY j = 1 + uY j := by
            rcases zmod2_cases (uY j) with ha | ha <;> rcases zmod2_cases (vY j) with hb | hb <;>
              (simp [ha, hb] at h1y ⊢; try decide)
          let t := if j.val < p.val then j.val else j.val - 1
          have ht_lt : t < r - 1 := by
            have hne_val : j.val ≠ p.val := fun hv => hjp (Fin.ext hv)
            simp only [t]; split_ifs <;> omega
          have hrt_lt : r + t < 2 * r - 1 := by omega
          have hq_eq : (if t < p.val then (⟨t, by omega⟩ : Fin r) else ⟨t + 1, by omega⟩) = j := by
            have hne_val : j.val ≠ p.val := fun hv => hjp (Fin.ext hv)
            by_cases hlt : j.val < p.val
            · have ht1 : t = j.val := by simp [t, hlt]
              have hlt1 : t < p.val := ht1 ▸ hlt
              simp only [hlt1, ↓reduceIte]
              exact Fin.ext ht1
            · have ht2 : t = j.val - 1 := by simp [t, hlt]
              have hnot : ¬ (t < p.val) := by rw [ht2]; omega
              simp only [hnot, ↓reduceIte]
              exact Fin.ext (by dsimp only; rw [ht2]; omega)
          have htr_rt : trace {x1, x2} ⟨r + t, by omega⟩ = trace {y1, y2} ⟨r + t, by omega⟩ :=
            congrFun htr ⟨r + t, by omega⟩
          have hlen_rt : (evalHist next {x1, x2} (r + t)).length = r + t :=
            evalHist_length next _ (r + t)
          have hnx_rt : next (evalHist next {x1, x2} (r + t)) = Pi.single p 1 + Pi.single j 1 := by
            simp only [next, nextUpper, hlen_rt, show ¬ (r + t < r) by omega, hrt_lt, ↓reduceDIte]
            rw [hfind_all (r + t) (by omega) hrt_lt]
            simp only [Option.getD_some, Nat.add_sub_cancel_left]
            rw [hq_eq]
          have hny_rt : next (evalHist next {y1, y2} (r + t)) = Pi.single p 1 + Pi.single j 1 := by
            rw [← hhist_eq (r + t) (by omega)]; exact hnx_rt
          simp only [trace, hnx_rt, hny_rt] at htr_rt
          rw [hX_uv, hY_uv, price_pair huvX_ne, price_pair huvY_ne] at htr_rt
          have hd1 : dot (Pi.single p 1 + Pi.single j 1) uX = uX j := by
            rw [dot_add_left, dot_single_left, dot_single_left, huX_p, zero_add]
          have hd2 : dot (Pi.single p 1 + Pi.single j 1) vX = uX j := by
            rw [dot_add_left, dot_single_left, dot_single_left, hvX_p, hxv, ← add_assoc,
              zmod2_add_self, zero_add]
          have hd3 : dot (Pi.single p 1 + Pi.single j 1) uY = uY j := by
            rw [dot_add_left, dot_single_left, dot_single_left, huY_p, zero_add]
          have hd4 : dot (Pi.single p 1 + Pi.single j 1) vY = uY j := by
            rw [dot_add_left, dot_single_left, dot_single_left, hvY_p, hyv, ← add_assoc,
              zmod2_add_self, zero_add]
          rw [hd1, hd2, hd3, hd4] at htr_rt
          have hu_eq : uX j = uY j := by
            rcases zmod2_cases (uX j) with ha | ha <;> rcases zmod2_cases (uY j) with hb | hb <;>
              simp [ha, hb] at htr_rt ⊢
          exact ⟨hu_eq, by rw [hxv, hyv, hu_eq]⟩
        · rcases zmod2_cases (uX j) with ha | ha <;> rcases zmod2_cases (vX j) with hb | hb <;>
          rcases zmod2_cases (uY j) with hc | hc <;> rcases zmod2_cases (vY j) with hd | hd <;>
            simp [ha, hb, hc, hd] at h1 hcj ⊢
    rw [hX_uv, hY_uv, funext (fun j => (huv_eq j).1), funext (fun j => (huv_eq j).2)]

private lemma exists_orth_of_notMem {r : ℕ} (S : Submodule F (Fin r → F))
    (a : Fin r → F) (ha : a ∉ S) :
    ∃ w : Fin r → F, (∀ v ∈ S, dot v w = 0) ∧ dot a w = 1 := by
  obtain ⟨f, hfa, hS⟩ := Submodule.exists_le_ker_of_notMem ha
  let w : Fin r → F := fun i => f (Pi.single i 1)
  have hfw : ∀ v : Fin r → F, dot v w = f v := by
    intro v
    conv_rhs => rw [vec_eq_sum_single v]
    rw [map_sum]
    simp only [dot, w, map_smul, smul_eq_mul]
  refine ⟨w, fun v hv => ?_, ?_⟩
  · rw [hfw v]; exact hS hv
  · rw [hfw a]; exact (zmod2_cases (f a)).resolve_left hfa

private structure AdvState (r : ℕ) (next : List ℕ → (Fin r → F)) (k : ℕ) where
  M : Submodule F (Fin r → F)
  δ : Fin r → F
  Q : Submodule F (Fin r → F)
  x : Fin r → F
  hist : List ℕ
  hlen : hist.length = k
  hM_pos : M ≠ ⊥ → ∃ v ∈ M, dot v δ = 1
  hQM : Q ≤ M
  hQ_orth : ∀ v ∈ Q, dot v δ = 0
  hQ_pos : Q ≠ ⊥ → ∃ v ∈ Q, dot v x = 1
  hrank : finrank F M + finrank F Q ≤ k
  hcons : ∀ (j : ℕ) (hj : j < k),
    let a := next (hist.take j)
    a ∈ M ∧
    ((hist.getD j 0 = 1 ∧ dot a δ = 1) ∨
     (hist.getD j 0 = 0 ∧ a ∈ Q ∧ dot a δ = 0 ∧ dot a x = 1) ∨
     (hist.getD j 0 = 2 ∧ a ∈ Q ∧ dot a δ = 0 ∧ dot a x = 0))

private lemma finrank_sup_span_le {r : ℕ} (S : Submodule F (Fin r → F)) (a : Fin r → F) :
    finrank F ↥(S ⊔ Submodule.span F ({a} : Set (Fin r → F))) ≤ finrank F S + 1 := by
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span F ({a} : Set (Fin r → F)))
  have h1 : finrank F ↥(Submodule.span F ({a} : Set (Fin r → F))) ≤ 1 :=
    (finrank_span_le_card ({a} : Set (Fin r → F))).trans (by simp)
  omega

private noncomputable def advStep {r k : ℕ} {next : List ℕ → (Fin r → F)}
    (st : AdvState r next k) : AdvState r next (k + 1) := by
  have hst_len : st.hist.length = k := st.hlen
  have hst_rank : finrank F st.M + finrank F st.Q ≤ k := st.hrank
  let a := next st.hist
  by_cases haM : a ∈ st.M
  · by_cases hδa : dot a st.δ = 1
    · refine ⟨st.M, st.δ, st.Q, st.x, st.hist ++ [1], by simp [st.hlen],
        st.hM_pos, st.hQM, st.hQ_orth, st.hQ_pos, by omega, ?_⟩
      intro j hj
      by_cases hjk : j < k
      · have htk : (st.hist ++ [1]).take j = st.hist.take j := by
          rw [List.take_append_of_le_length (by omega)]
        have hgd : (st.hist ++ [1]).getD j 0 = st.hist.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [st.hlen]; omega),
            List.getD_eq_getElem _ _ (by omega),
            List.getElem_append_left (by omega)]
        simpa only [htk, hgd] using st.hcons j hjk
      · have hje : j = k := by omega
        subst j
        have htk : (st.hist ++ [1]).take k = st.hist := by
          exact List.take_left' st.hlen
        have hgd : (st.hist ++ [1]).getD k 0 = 1 := by
          rw [List.getD_eq_getElem _ _ (by simp [st.hlen]), List.getElem_append_right (by omega)]
          simp [st.hlen]
        rw [htk, hgd]
        exact ⟨haM, Or.inl ⟨rfl, hδa⟩⟩
    · have hδa0 : dot a st.δ = 0 := (zmod2_cases (dot a st.δ)).resolve_right hδa
      by_cases haQ : a ∈ st.Q
      · let ans : ℕ := if dot a st.x = 1 then 0 else 2
        refine ⟨st.M, st.δ, st.Q, st.x, st.hist ++ [ans], by simp [st.hlen],
          st.hM_pos, st.hQM, st.hQ_orth, st.hQ_pos, by omega, ?_⟩
        intro j hj
        by_cases hjk : j < k
        · have htk : (st.hist ++ [ans]).take j = st.hist.take j := by
            rw [List.take_append_of_le_length (by omega)]
          have hgd : (st.hist ++ [ans]).getD j 0 = st.hist.getD j 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [st.hlen]; omega),
              List.getD_eq_getElem _ _ (by omega),
              List.getElem_append_left (by omega)]
          simpa only [htk, hgd] using st.hcons j hjk
        · have hje : j = k := by omega
          subst j
          have htk : (st.hist ++ [ans]).take k = st.hist := by
            exact List.take_left' st.hlen
          have hgd : (st.hist ++ [ans]).getD k 0 = ans := by
            rw [List.getD_eq_getElem _ _ (by simp [st.hlen]), List.getElem_append_right (by omega)]
            simp [st.hlen]
          rw [htk, hgd]
          rcases zmod2_cases (dot a st.x) with hx0 | hx1
          · exact ⟨haM, Or.inr (Or.inr ⟨by simp [ans, hx0], haQ, hδa0, hx0⟩)⟩
          · exact ⟨haM, Or.inr (Or.inl ⟨by simp [ans, hx1], haQ, hδa0, hx1⟩)⟩
      · have hexu := exists_orth_of_notMem st.Q a haQ
        let u := Classical.choose hexu
        have hu : (∀ v ∈ st.Q, dot v u = 0) ∧ dot a u = 1 := Classical.choose_spec hexu
        let Q' := st.Q ⊔ Submodule.span F {a}
        let x' := if st.Q = ⊥ then u else if dot a st.x = 0 then st.x else st.x + u
        let ans : ℕ := if st.Q = ⊥ then 0 else 2
        have hx'_Q : ∀ v ∈ st.Q, dot v x' = dot v st.x := by
          intro v hv
          by_cases hQbot : st.Q = ⊥
          · rw [hQbot] at hv
            rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left]
          · simp only [x', hQbot, ↓reduceIte]
            split_ifs
            · rfl
            · rw [dot_add_right, hu.1 v hv, add_zero]
        have hx'_a : dot a x' = if st.Q = ⊥ then 1 else 0 := by
          by_cases hQbot : st.Q = ⊥
          · simp [x', hQbot, hu.2]
          · simp only [x', hQbot, ↓reduceIte]
            split_ifs with h0
            · exact h0
            · have h1 : dot a st.x = 1 := (zmod2_cases _).resolve_left h0
              rw [dot_add_right, h1, hu.2]; decide
        refine ⟨st.M, st.δ, Q', x', st.hist ++ [ans], by simp [st.hlen],
          st.hM_pos, ?_, ?_, ?_, ?_, ?_⟩
        · exact sup_le st.hQM (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haM))
        · intro v hv
          rcases Submodule.mem_sup.mp hv with ⟨q1, hq1, q2, hq2, rfl⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq2
          rw [dot_add_left, st.hQ_orth q1 hq1, dot_smul_left, hδa0, mul_zero, add_zero]
        · intro _
          by_cases hQbot : st.Q = ⊥
          · refine ⟨a, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a)), ?_⟩
            simpa [hQbot] using hx'_a
          · obtain ⟨v, hvQ, hv1⟩ := st.hQ_pos hQbot
            exact ⟨v, Submodule.mem_sup_left hvQ, by rw [hx'_Q v hvQ, hv1]⟩
        · dsimp only [Q']
          have := finrank_sup_span_le st.Q a
          omega
        · intro j hj
          by_cases hjk : j < k
          · have htk : (st.hist ++ [ans]).take j = st.hist.take j := by
              rw [List.take_append_of_le_length (by omega)]
            have hgd : (st.hist ++ [ans]).getD j 0 = st.hist.getD j 0 := by
              rw [List.getD_eq_getElem _ _ (by simp [st.hlen]; omega),
                List.getD_eq_getElem _ _ (by omega),
                List.getElem_append_left (by omega)]
            rw [htk, hgd]
            obtain ⟨hm, hcase⟩ := st.hcons j hjk
            refine ⟨hm, ?_⟩
            rcases hcase with h1 | ⟨h0, hq, hd0, hx1⟩ | ⟨h2, hq, hd0, hx0⟩
            · exact Or.inl h1
            · exact Or.inr (Or.inl ⟨h0, Submodule.mem_sup_left hq, hd0, by rw [hx'_Q _ hq, hx1]⟩)
            · exact Or.inr (Or.inr ⟨h2, Submodule.mem_sup_left hq, hd0, by rw [hx'_Q _ hq, hx0]⟩)
          · have hje : j = k := by omega
            subst j
            have htk : (st.hist ++ [ans]).take k = st.hist := by
              exact List.take_left' st.hlen
            have hgd : (st.hist ++ [ans]).getD k 0 = ans := by
              rw [List.getD_eq_getElem _ _ (by simp [st.hlen]), List.getElem_append_right (by omega)]
              simp [st.hlen]
            rw [htk, hgd]
            have haQ' : a ∈ Q' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a))
            by_cases hQbot : st.Q = ⊥
            · exact ⟨haM, Or.inr (Or.inl ⟨by simp [ans, hQbot], haQ', hδa0, by simpa [hQbot] using hx'_a⟩)⟩
            · exact ⟨haM, Or.inr (Or.inr ⟨by simp [ans, hQbot], haQ', hδa0, by simpa [hQbot] using hx'_a⟩)⟩
  · have hexw := exists_orth_of_notMem st.M a haM
    let w := Classical.choose hexw
    have hw : (∀ v ∈ st.M, dot v w = 0) ∧ dot a w = 1 := Classical.choose_spec hexw
    let M' := st.M ⊔ Submodule.span F {a}
    let δ' := if dot a st.δ = 1 then st.δ else st.δ + w
    have hδ'_M : ∀ v ∈ st.M, dot v δ' = dot v st.δ := by
      intro v hv
      simp only [δ']
      split_ifs
      · rfl
      · rw [dot_add_right, hw.1 v hv, add_zero]
    have hδ'_a : dot a δ' = 1 := by
      simp only [δ']
      split_ifs with h1
      · exact h1
      · have h0 : dot a st.δ = 0 := (zmod2_cases _).resolve_right h1
        rw [dot_add_right, h0, hw.2, zero_add]
    refine ⟨M', δ', st.Q, st.x, st.hist ++ [1], by simp [st.hlen], ?_, ?_, ?_, st.hQ_pos, ?_, ?_⟩
    · intro _
      exact ⟨a, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a)), hδ'_a⟩
    · exact le_trans st.hQM le_sup_left
    · intro v hv
      rw [hδ'_M v (st.hQM hv), st.hQ_orth v hv]
    · dsimp only [M']
      have := finrank_sup_span_le st.M a
      omega
    · intro j hj
      by_cases hjk : j < k
      · have htk : (st.hist ++ [1]).take j = st.hist.take j := by
          rw [List.take_append_of_le_length (by omega)]
        have hgd : (st.hist ++ [1]).getD j 0 = st.hist.getD j 0 := by
          rw [List.getD_eq_getElem _ _ (by simp [st.hlen]; omega),
            List.getD_eq_getElem _ _ (by omega),
            List.getElem_append_left (by omega)]
        rw [htk, hgd]
        obtain ⟨hm, hcase⟩ := st.hcons j hjk
        refine ⟨Submodule.mem_sup_left hm, ?_⟩
        rcases hcase with ⟨h1, hd1⟩ | ⟨h0, hq, hd0, hx1⟩ | ⟨h2, hq, hd0, hx0⟩
        · exact Or.inl ⟨h1, by rw [hδ'_M _ hm, hd1]⟩
        · exact Or.inr (Or.inl ⟨h0, hq, by rw [hδ'_M _ hm, hd0], hx1⟩)
        · exact Or.inr (Or.inr ⟨h2, hq, by rw [hδ'_M _ hm, hd0], hx0⟩)
      · have hje : j = k := by omega
        subst j
        have htk : (st.hist ++ [1]).take k = st.hist := by
          exact List.take_left' st.hlen
        have hgd : (st.hist ++ [1]).getD k 0 = 1 := by
          rw [List.getD_eq_getElem _ _ (by simp [st.hlen]), List.getElem_append_right (by omega)]
          simp [st.hlen]
        rw [htk, hgd]
        exact ⟨Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a)),
          Or.inl ⟨rfl, hδ'_a⟩⟩

private noncomputable def runAdv {r : ℕ} (next : List ℕ → (Fin r → F)) :
    ∀ k : ℕ, AdvState r next k
  | 0 => ⟨⊥, 0, ⊥, 0, [], rfl, fun h => (h rfl).elim, le_refl _, fun _ _ => dot_zero_right _,
      fun h => (h rfl).elim, by simp, fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | k + 1 => advStep (runAdv next k)

private lemma trace_eq_hist_of_agree {r m : ℕ} {next : List ℕ → (Fin r → F)}
    {trace : Finset (Fin r → F) → Fin m → ℕ}
    (htrace : ∀ X : Finset (Fin r → F), isPair X → ∀ i : Fin m,
      trace X i = price X (next ((List.ofFn (trace X)).take i.val)))
    (st : AdvState r next m) (u d : Fin r → F)
    (hu0 : u ≠ 0) (hud0 : u + d ≠ 0) (hd0 : d ≠ 0)
    (hM : ∀ v ∈ st.M, dot v d = dot v st.δ)
    (hQ : ∀ v ∈ st.Q, dot v u = dot v st.x) :
    ∀ i : Fin m, trace {u, u + d} i = st.hist.getD i.val 0 := by
  have hne : u ≠ u + d := fun h => hd0 (by
    have := congrArg (fun z => u + z) h
    simpa [← add_assoc, zmod2_add_self] using this.symm)
  have hpair : isPair ({u, u + d} : Finset (Fin r → F)) := by
    refine ⟨?_, Finset.card_pair hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hu0.symm, hud0.symm⟩
  suffices hstrong : ∀ k ≤ m, ∀ i : Fin m, i.val < k →
      trace {u, u + d} i = st.hist.getD i.val 0 by
    intro i; exact hstrong m (le_refl m) i i.isLt
  intro k
  induction k with
  | zero => intro _ _ hi; omega
  | succ k ih =>
    intro hk i hi
    by_cases hik : i.val < k
    · exact ih (by omega) i hik
    · have hiek : i.val = k := by omega
      have htake : (List.ofFn (trace {u, u + d})).take i.val = st.hist.take i.val := by
        apply List.ext_getElem
        · simp [st.hlen]
        · intro j hj1 hj2
          rw [List.getElem_take, List.getElem_ofFn, List.getElem_take]
          have hltj : j < k := by simp at hj1; omega
          have := ih (by omega) ⟨j, by omega⟩ hltj
          rw [List.getD_eq_getElem _ _ (by rw [st.hlen]; omega)] at this
          exact this
      rw [htrace {u, u + d} hpair i, htake, price_pair hne]
      obtain ⟨haM, hcase⟩ := st.hcons i.val i.isLt
      have hda := hM _ haM
      rcases hcase with ⟨h1, hd1⟩ | ⟨h0, haQ, hd0', hx1⟩ | ⟨h2, haQ, hd0', hx0⟩
      · rw [h1, dot_add_right, hda, hd1]
        rcases zmod2_cases (dot (next (st.hist.take i.val)) u) with h | h <;> simp [h, zmod2_add_self]
      · rw [h0, dot_add_right, hda, hd0', add_zero, hQ _ haQ, hx1]
        simp
      · rw [h2, dot_add_right, hda, hd0', add_zero, hQ _ haQ, hx0]
        simp

private lemma pair_xor_eq {r : ℕ} {u1 d1 u2 d2 : Fin r → F} (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0)
    (heq : ({u1, u1 + d1} : Finset (Fin r → F)) = {u2, u2 + d2}) : d1 = d2 := by
  have hne1 : u1 ≠ u1 + d1 := fun h => hd1 (by
    have := congrArg (fun z => u1 + z) h
    simpa [← add_assoc, zmod2_add_self] using this.symm)
  have hne2 : u2 ≠ u2 + d2 := fun h => hd2 (by
    have := congrArg (fun z => u2 + z) h
    simpa [← add_assoc, zmod2_add_self] using this.symm)
  have hsum := congrArg (fun S : Finset (Fin r → F) => ∑ z ∈ S, z) heq
  rw [Finset.sum_pair hne1, Finset.sum_pair hne2] at hsum
  have hs1 : u1 + (u1 + d1) = d1 := by ext i; simp [← add_assoc, zmod2_add_self]
  have hs2 : u2 + (u2 + d2) = d2 := by ext i; simp [← add_assoc, zmod2_add_self]
  rwa [hs1, hs2] at hsum

private lemma lower_query (r m : ℕ) (hr : 3 ≤ r)
    (next : List ℕ → (Fin r → F)) (trace : Finset (Fin r → F) → Fin m → ℕ)
    (htrace : ∀ X : Finset (Fin r → F), isPair X → ∀ i : Fin m,
      trace X i = price X (next ((List.ofFn (trace X)).take i.val)))
    (hinj : ∀ X Y : Finset (Fin r → F), isPair X → isPair Y → trace X = trace Y → X = Y) :
    2 * r - 1 ≤ m := by
  by_contra hlt
  have hm : m ≤ 2 * r - 2 := by omega
  let st := runAdv next m
  have hcardV : Fintype.card (Fin r → F) = 2 ^ r := by simp [ZMod.card]
  have h2r : 8 ≤ 2 ^ r := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hex_avoid2 : ∀ d : Fin r → F, ∃ u : Fin r → F, u ≠ 0 ∧ u + d ≠ 0 := by
    intro d
    have hlt2 : ({0, d} : Finset (Fin r → F)).card < (Finset.univ : Finset (Fin r → F)).card := by
      have h1 : ({0, d} : Finset (Fin r → F)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, hcardV]; omega
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    refine ⟨u, hu.1, fun h => hu.2 ?_⟩
    have := congrArg (fun z => z + d) h
    ext i; have hi := congrFun this i
    simp [add_assoc, zmod2_add_self] at hi
    exact hi
  by_cases hMbot : st.M = ⊥
  · have hQbot : st.Q = ⊥ := le_bot_iff.mp (hMbot ▸ st.hQM)
    let e0 : Fin r → F := Pi.single ⟨0, by omega⟩ 1
    let e1 : Fin r → F := Pi.single ⟨1, by omega⟩ 1
    let e2 : Fin r → F := Pi.single ⟨2, by omega⟩ 1
    have he01 : e0 + e1 ≠ 0 := fun h => by
      have := congrFun h ⟨0, by omega⟩
      simp [e0, e1, Pi.single_apply] at this
    have he02 : e0 + e2 ≠ 0 := fun h => by
      have := congrFun h ⟨0, by omega⟩
      simp [e0, e2, Pi.single_apply] at this
    have hX1 : isPair ({e0, e1} : Finset (Fin r → F)) := by
      refine ⟨?_, Finset.card_pair fun h => by
        have := single_inj h; simp at this⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(single_ne _).symm, (single_ne _).symm⟩
    have hX2 : isPair ({e0, e2} : Finset (Fin r → F)) := by
      refine ⟨?_, Finset.card_pair fun h => by
        have := single_inj h; simp at this⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(single_ne _).symm, (single_ne _).symm⟩
    have ht1 : ∀ i : Fin m, trace {e0, e0 + (e0 + e1)} i = st.hist.getD i.val 0 :=
      trace_eq_hist_of_agree htrace st e0 (e0 + e1) (single_ne _)
        (by intro h; have := congrFun h ⟨1, by omega⟩; simp [e0, e1] at this)
        he01
        (fun v hv => by rw [hMbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left])
        (fun v hv => by rw [hQbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left])
    have ht2 : ∀ i : Fin m, trace {e0, e0 + (e0 + e2)} i = st.hist.getD i.val 0 :=
      trace_eq_hist_of_agree htrace st e0 (e0 + e2) (single_ne _)
        (by intro h; have := congrFun h ⟨2, by omega⟩; simp [e0, e2] at this)
        he02
        (fun v hv => by rw [hMbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left])
        (fun v hv => by rw [hQbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left])
    have hs1 : e0 + (e0 + e1) = e1 := by ext i; simp [← add_assoc, zmod2_add_self]
    have hs2 : e0 + (e0 + e2) = e2 := by ext i; simp [← add_assoc, zmod2_add_self]
    rw [hs1] at ht1; rw [hs2] at ht2
    have hEq := hinj {e0, e1} {e0, e2} hX1 hX2 (funext fun i => (ht1 i).trans (ht2 i).symm)
    have he1mem : e1 ∈ ({e0, e2} : Finset (Fin r → F)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he1mem
    rcases he1mem with h | h
    · have := single_inj h; simp at this
    · have := single_inj h; simp at this
  · by_cases hMtop : st.M = ⊤
    · have hMfin : finrank F st.M = r := by
        rw [hMtop, finrank_top, Module.finrank_fin_fun]
      have hQfin : finrank F st.Q ≤ r - 2 := by
        have := st.hrank; omega
      obtain ⟨v0, hv0M, hv01⟩ := st.hM_pos hMbot
      have hδne : st.δ ≠ 0 := fun h => by
        rw [h, dot_zero_right] at hv01; exact absurd hv01 (by decide)
      let evalQ : (Fin r → F) →ₗ[F] (st.Q →ₗ[F] F) :=
        { toFun := fun w =>
            { toFun := fun v => dot v.val w
              map_add' := fun v1 v2 => dot_add_left v1.val v2.val w
              map_smul' := fun c v => by simp [dot_smul_left] }
          map_add' := fun w1 w2 => by ext v; exact dot_add_right v.val w1 w2
          map_smul' := fun c w => by ext v; simp [dot, mul_left_comm, Finset.mul_sum] }
      have hker_dim : 2 ≤ finrank F (LinearMap.ker evalQ) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker evalQ
        rw [Module.finrank_fin_fun] at hrn
        have hrg : finrank F (LinearMap.range evalQ) ≤ finrank F (st.Q →ₗ[F] F) :=
          Submodule.finrank_le _
        have hdual : finrank F (st.Q →ₗ[F] F) = finrank F st.Q := by
          rw [Module.finrank_linearMap, Module.finrank_self, mul_one]
        omega
      have hker_card : 4 ≤ Nat.card (LinearMap.ker evalQ) := by
        rw [Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ finrank F (LinearMap.ker evalQ) := Nat.pow_le_pow_right (by norm_num) hker_dim
      by_cases hQbot : st.Q = ⊥
      · obtain ⟨u1, hu10, hu1d⟩ := hex_avoid2 st.δ
        have hlt4 : ({0, st.δ, u1, u1 + st.δ} : Finset (Fin r → F)).card <
            (Finset.univ : Finset (Fin r → F)).card := by
          have h4 : ({0, st.δ, u1, u1 + st.δ} : Finset (Fin r → F)).card ≤ 4 := by
            refine (Finset.card_insert_le _ _).trans ?_
            refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
            exact Nat.add_le_add_right Finset.card_le_two 1
          rw [Finset.card_univ, hcardV]; omega
        obtain ⟨u2, -, hu2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu2
        have hu2d : u2 + st.δ ≠ 0 := fun h => hu2.2.1 (by
          have := congrArg (fun z => z + st.δ) h
          ext i; have hi := congrFun this i
          simp [add_assoc, zmod2_add_self] at hi; exact hi)
        have hX1 : isPair ({u1, u1 + st.δ} : Finset (Fin r → F)) := by
          refine ⟨?_, Finset.card_pair fun h => hδne (by
            have := congrArg (fun z => u1 + z) h
            simpa [← add_assoc, zmod2_add_self] using this.symm)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hu10.symm, hu1d.symm⟩
        have hX2 : isPair ({u2, u2 + st.δ} : Finset (Fin r → F)) := by
          refine ⟨?_, Finset.card_pair fun h => hδne (by
            have := congrArg (fun z => u2 + z) h
            simpa [← add_assoc, zmod2_add_self] using this.symm)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨Ne.symm hu2.1, hu2d.symm⟩
        have ht1 := trace_eq_hist_of_agree htrace st u1 st.δ hu10 hu1d hδne (fun _ _ => rfl)
          (fun v hv => by rw [hQbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left])
        have ht2 := trace_eq_hist_of_agree htrace st u2 st.δ hu2.1 hu2d hδne (fun _ _ => rfl)
          (fun v hv => by rw [hQbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left])
        have hEq := hinj _ _ hX1 hX2 (funext fun i => (ht1 i).trans (ht2 i).symm)
        have hu2mem : u2 ∈ ({u1, u1 + st.δ} : Finset (Fin r → F)) :=
          hEq.symm ▸ Finset.mem_insert_self u2 _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu2mem
        rcases hu2mem with h | h
        · exact hu2.2.2.1 h
        · exact hu2.2.2.2 h
      · letI : Fintype (LinearMap.ker evalQ) := Fintype.ofFinite _
        let Kset : Finset (Fin r → F) := (Finset.univ : Finset (LinearMap.ker evalQ)).image Subtype.val
        have hKcard : 4 ≤ Kset.card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
            ← Nat.card_eq_fintype_card]
          exact hker_card
        have hltK : ({0, st.δ} : Finset (Fin r → F)).card < Kset.card := by
          have : ({0, st.δ} : Finset (Fin r → F)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨w, hwK, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hltK
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
        obtain ⟨⟨w', hw'ker⟩, -, rfl⟩ := Finset.mem_image.mp hwK
        have hw_orth : ∀ v ∈ st.Q, dot v w' = 0 := by
          intro v hv
          have := LinearMap.congr_fun (LinearMap.mem_ker.mp hw'ker) ⟨v, hv⟩
          exact this
        obtain ⟨vq, hvqQ, hvq1⟩ := st.hQ_pos hQbot
        have hx0 : st.x ≠ 0 := fun h => by rw [h, dot_zero_right] at hvq1; exact absurd hvq1 (by decide)
        have hxd0 : st.x + st.δ ≠ 0 := fun h => by
          have := dot_add_right vq st.x st.δ
          rw [h, dot_zero_right, hvq1, st.hQ_orth vq hvqQ, add_zero] at this
          exact absurd this (by decide)
        have hxw0 : st.x + w' ≠ 0 := fun h => by
          have := dot_add_right vq st.x w'
          rw [h, dot_zero_right, hvq1, hw_orth vq hvqQ, add_zero] at this
          exact absurd this (by decide)
        have hxwd0 : (st.x + w') + st.δ ≠ 0 := fun h => by
          have := dot_add_right vq (st.x + w') st.δ
          rw [h, dot_zero_right, dot_add_right, hvq1, hw_orth vq hvqQ, st.hQ_orth vq hvqQ, add_zero, add_zero] at this
          exact absurd this (by decide)
        have hX1 : isPair ({st.x, st.x + st.δ} : Finset (Fin r → F)) := by
          refine ⟨?_, Finset.card_pair fun h => hδne (by
            have := congrArg (fun z => st.x + z) h
            simpa [← add_assoc, zmod2_add_self] using this.symm)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hx0.symm, hxd0.symm⟩
        have hX2 : isPair ({st.x + w', (st.x + w') + st.δ} : Finset (Fin r → F)) := by
          refine ⟨?_, Finset.card_pair fun h => hδne (by
            have := congrArg (fun z => (st.x + w') + z) h
            simpa [← add_assoc, zmod2_add_self] using this.symm)⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxw0.symm, hxwd0.symm⟩
        have ht1 := trace_eq_hist_of_agree htrace st st.x st.δ hx0 hxd0 hδne
          (fun _ _ => rfl) (fun _ _ => rfl)
        have ht2 := trace_eq_hist_of_agree htrace st (st.x + w') st.δ hxw0 hxwd0 hδne
          (fun _ _ => rfl) (fun v hv => by rw [dot_add_right, hw_orth v hv, add_zero])
        have hEq := hinj _ _ hX1 hX2 (funext fun i => (ht1 i).trans (ht2 i).symm)
        have hxmem : st.x ∈ ({st.x + w', (st.x + w') + st.δ} : Finset (Fin r → F)) :=
          hEq ▸ Finset.mem_insert_self st.x _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with h | h
        · exact hw_not.1 (by
            have := congrArg (fun z => st.x + z) h
            simpa [← add_assoc, zmod2_add_self] using this.symm)
        · exact hw_not.2 (by
            have := congrArg (fun z => st.x + z) h
            have hwδ : w' + st.δ = 0 := by
              ext i; have hi := congrFun this i
              simp [← add_assoc, zmod2_add_self] at hi; exact hi.symm
            have h2 := congrArg (fun z => z + st.δ) hwδ
            ext i; have hi := congrFun h2 i
            simp [add_assoc, zmod2_add_self] at hi; exact hi)
    · have hex_out : ∃ a : Fin r → F, a ∉ st.M := by
        by_contra hall
        push Not at hall
        exact hMtop (eq_top_iff.mpr fun a _ => hall a)
      obtain ⟨a0, ha0⟩ := hex_out
      obtain ⟨w, hwM, hwa1⟩ := exists_orth_of_notMem st.M a0 ha0
      have hw0 : w ≠ 0 := fun h => by rw [h, dot_zero_right] at hwa1; exact absurd hwa1 (by decide)
      let d1 := st.δ
      let d2 := st.δ + w
      have hd12 : d1 ≠ d2 := fun h => hw0 (by
        have := congrArg (fun z => st.δ + z) h
        simpa [d1, d2, ← add_assoc, zmod2_add_self] using this.symm)
      obtain ⟨v0, hv0M, hv01⟩ := st.hM_pos hMbot
      have hd1ne : d1 ≠ 0 := fun h => by
        rw [show st.δ = 0 from h, dot_zero_right] at hv01; exact absurd hv01 (by decide)
      have hd2ne : d2 ≠ 0 := fun h => by
        have := dot_add_right v0 st.δ w
        rw [show st.δ + w = 0 from h, dot_zero_right, hv01, hwM v0 hv0M, add_zero] at this
        exact absurd this (by decide)
      have hd2_M : ∀ v ∈ st.M, dot v d2 = dot v st.δ := fun v hv => by
        simp [d2, dot_add_right, hwM v hv]
      have hex_u : ∀ d : Fin r → F, (∀ v ∈ st.M, dot v d = dot v st.δ) →
          ∃ u : Fin r → F, u ≠ 0 ∧ u + d ≠ 0 ∧ ∀ v ∈ st.Q, dot v u = dot v st.x := by
        intro d hdM
        by_cases hQbot : st.Q = ⊥
        · obtain ⟨u, hu0, hud0⟩ := hex_avoid2 d
          exact ⟨u, hu0, hud0, fun v hv => by
            rw [hQbot] at hv; rw [(Submodule.mem_bot F).mp hv, dot_zero_left, dot_zero_left]⟩
        · obtain ⟨vq, hvqQ, hvq1⟩ := st.hQ_pos hQbot
          have hx0 : st.x ≠ 0 := fun h => by
            rw [h, dot_zero_right] at hvq1; exact absurd hvq1 (by decide)
          have hxd0 : st.x + d ≠ 0 := fun h => by
            have := dot_add_right vq st.x d
            rw [h, dot_zero_right, hvq1, hdM vq (st.hQM hvqQ), st.hQ_orth vq hvqQ, add_zero] at this
            exact absurd this (by decide)
          exact ⟨st.x, hx0, hxd0, fun _ _ => rfl⟩
      obtain ⟨u1, hu10, hu1d, hu1Q⟩ := hex_u d1 (fun _ _ => rfl)
      obtain ⟨u2, hu20, hu2d, hu2Q⟩ := hex_u d2 hd2_M
      have hX1 : isPair ({u1, u1 + d1} : Finset (Fin r → F)) := by
        refine ⟨?_, Finset.card_pair fun h => hd1ne (by
          have := congrArg (fun z => u1 + z) h
          simpa [← add_assoc, zmod2_add_self] using this.symm)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu10.symm, hu1d.symm⟩
      have hX2 : isPair ({u2, u2 + d2} : Finset (Fin r → F)) := by
        refine ⟨?_, Finset.card_pair fun h => hd2ne (by
          have := congrArg (fun z => u2 + z) h
          simpa [← add_assoc, zmod2_add_self] using this.symm)⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu20.symm, hu2d.symm⟩
      have ht1 := trace_eq_hist_of_agree htrace st u1 d1 hu10 hu1d hd1ne (fun _ _ => rfl) hu1Q
      have ht2 := trace_eq_hist_of_agree htrace st u2 d2 hu20 hu2d hd2ne hd2_M hu2Q
      have hEq := hinj _ _ hX1 hX2 (funext fun i => (ht1 i).trans (ht2 i).symm)
      exact hd12 (pair_xor_eq hd1ne hd2ne hEq)

end PEqualNP.Outside.L_meta_60479_aux

theorem PEqualNP.Outside.L_meta_60479 :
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
    k % 2 = 1 → ∀ r : ℕ, 3 ≤ r → 2*(r+4) ≤ k →
      let V := Fin r → F
      ∀ ι : V →ₗ[F] K, Function.Injective ι →
        ∃ (C : Finset K) (pin : Fin r × Bool → K),
          C.card = 10+4*r ∧ (∀ z ∈ C, z ≠ 0 ∧ z⁻¹ ∉ ι.range) ∧
          Function.Injective pin ∧ (∀ p, pin p ≠ 0 ∧ pin p ∉ C ∧ (pin p)⁻¹ ∉ ι.range) ∧
          ∀ (basis : Module.Basis (Fin k) F K) (bit : K →ₗ[F] F), bit ≠ 0 →
            let ask := fun (X : Finset V) (a : V) (d : ℕ) =>
              let Z := X.image (fun x => (ι x)⁻¹)
              let T := C ∪ Finset.univ.image (fun i : Fin r => pin (i, decide (a i ≠ 0)))
              ∃ D : Finset K, D ⊆ Z ∧ D.card ≤ d ∧ serves basis bit ((Z \ D) ∪ T)
            let dot := fun (a x : V) => ∑ i, a i * x i
            let price := fun (X : Finset V) (a : V) => (X.filter (fun x => dot a x = 0)).card
            let pair := fun (X : Finset V) => (0 : V) ∉ X ∧ X.card = 2
            (∀ (X : Finset V), pair X → ∀ (a : V) (d : ℕ), (ask X a d ↔ price X a ≤ d)) ∧
              ∀ m : ℕ,
                (∃ (next : List ℕ → V) (trace : Finset V → Fin m → ℕ),
                  (∀ X : Finset V, pair X → ∀ i : Fin m,
                    trace X i = price X (next ((List.ofFn (trace X)).take i.val))) ∧
                  ∀ X Y : Finset V, pair X → pair Y → trace X = trace Y → X = Y)
                ↔ 2*r-1 ≤ m := by
  intro nonlinear depths fits F K _ _ _ _ k serves odd r hr hk V ι hι
  obtain ⟨C, pin, hCcard, hCmem, hpinInj, hpinMem, hpart1⟩ :=
    PEqualNP.Outside.L_meta_60479_aux.part1_core odd r hk ι hι
  refine ⟨C, pin, hCcard, hCmem, hpinInj, hpinMem, fun basis bit hbit => ?_⟩
  refine ⟨fun X hX a d => hpart1 (serves basis bit)
      (fun Y hY => PEqualNP.Outside.L_meta_60479_aux.L29768_thm K k basis bit hbit odd 1 Y hY) X hX.1 a d,
    fun m => ⟨fun ⟨next, trace, htr, hinj⟩ =>
        PEqualNP.Outside.L_meta_60479_aux.lower_query r m hr next trace htr hinj,
      fun hm => PEqualNP.Outside.L_meta_60479_aux.upper_query r m hr hm⟩⟩
