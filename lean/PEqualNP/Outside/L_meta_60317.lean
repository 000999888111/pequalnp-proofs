import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60317

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

private abbrev Idx (n m : Nat) := Sum (Fin m × Bool) (Option (Fin n))
private abbrev Grp (n m : Nat) := Sum (Fin m) (Option (Fin n))
private abbrev Vert (n m : Nat) := Idx n m × Bool
private abbrev Word (n m : Nat) := Finset (Vert n m)

private def grpOf {n m : Nat} : Idx n m → Grp n m
  | Sum.inl (j, _) => Sum.inl j
  | Sum.inr o => Sum.inr o

private def blockI {n m : Nat} (i : Idx n m) : Word n m :=
  {(i, false), (i, true)}

private def mkMixed {n m : Nat} (o : Idx n m → Bool) : Word n m :=
  Finset.univ.image (fun i => (i, o i))

private theorem mem_mkMixed {n m : Nat} (o : Idx n m → Bool) (i : Idx n m) (b : Bool) :
    (i, b) ∈ mkMixed o ↔ o i = b := by
  simp only [mkMixed, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i', rfl, rfl⟩; rfl
  · intro h; exact ⟨i, rfl, h⟩

private theorem mkMixed_inj {n m : Nat} : Function.Injective (@mkMixed n m) := by
  intro o1 o2 h
  funext i
  have h1 : (i, o1 i) ∈ mkMixed o1 := (mem_mkMixed o1 i (o1 i)).mpr rfl
  rw [h, mem_mkMixed] at h1
  exact h1.symm

private def gAll0 (n m : Nat) : Word n m := mkMixed (fun _ => false)
private def gAll1 (n m : Nat) : Word n m := mkMixed (fun _ => true)

private def gOneOf {n m : Nat} (g : Grp n m) : Word n m :=
  mkMixed (fun i => decide (grpOf i = g))

private def guards (n m : Nat) : Finset (Word n m) :=
  ({∅} : Finset (Word n m)) ∪ Finset.univ.image blockI ∪
    {gAll0 n m, gAll1 n m} ∪ Finset.univ.image (@gOneOf n m)

private def orientData {n m : Nat} (H : Fin m → Finset (Fin n)) (v : Fin n) : Idx n m → Bool
  | Sum.inl (_, false) => false
  | Sum.inl (j, true) => decide (v ∈ H j)
  | Sum.inr (some u) => decide (u = v)
  | Sum.inr none => true

private def dataOf {n m : Nat} (H : Fin m → Finset (Fin n)) (v : Fin n) : Word n m :=
  mkMixed (orientData H v)

private theorem blockI_inj {n m : Nat} : Function.Injective (@blockI n m) := by
  intro i1 i2 h
  have hm : (i1, false) ∈ blockI i1 := by simp [blockI]
  rw [h] at hm
  simp only [blockI, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Bool.false_eq_true, and_false, or_false] at hm
  exact hm.1

private theorem gOneOf_inj {n m : Nat} : Function.Injective (@gOneOf n m) := by
  intro g1 g2 h
  have ho := mkMixed_inj h
  rcases g1 with j | o
  · have := congrFun ho (Sum.inl (j, false))
    simp [grpOf] at this
    exact of_decide_eq_true this
  · have := congrFun ho (Sum.inr o)
    simp [grpOf] at this
    exact of_decide_eq_true this

private theorem mkMixed_ne_empty {n m : Nat} (o : Idx n m → Bool) : mkMixed o ≠ ∅ := by
  intro h
  have hm : (Sum.inr none, o (Sum.inr none)) ∈ mkMixed o := (mem_mkMixed o _ _).mpr rfl
  rw [h] at hm
  exact Finset.notMem_empty _ hm

private theorem mkMixed_ne_blockI {n m : Nat} (o : Idx n m → Bool) (i : Idx n m) :
    mkMixed o ≠ blockI i := by
  intro h
  have h0 : (i, false) ∈ blockI i := by simp [blockI]
  have h1 : (i, true) ∈ blockI i := by simp [blockI]
  rw [← h, mem_mkMixed] at h0 h1
  rw [h0] at h1
  cases h1

private theorem blockI_ne_empty {n m : Nat} (i : Idx n m) : blockI i ≠ ∅ := by
  intro h
  have hm : (i, false) ∈ blockI i := by simp [blockI]
  rw [h] at hm
  exact Finset.notMem_empty _ hm

private theorem gAll0_ne_gAll1 (n m : Nat) : gAll0 n m ≠ gAll1 n m := by
  intro h
  have := congrFun (mkMixed_inj h) (Sum.inr none)
  cases this

private theorem gOneOf_ne_gAll0 {n m : Nat} (g : Grp n m) : gOneOf g ≠ gAll0 n m := by
  intro h
  have ho := mkMixed_inj h
  rcases g with j | o
  · have := congrFun ho (Sum.inl (j, false))
    simp [grpOf] at this
  · have := congrFun ho (Sum.inr o)
    simp [grpOf] at this

private theorem gOneOf_ne_gAll1 {n m : Nat} (hm : 0 < m) (g : Grp n m) : gOneOf g ≠ gAll1 n m := by
  intro h
  have ho := mkMixed_inj h
  rcases g with j | o
  · have := congrFun ho (Sum.inr none)
    simp [grpOf] at this
  · have := congrFun ho (Sum.inl (⟨0, hm⟩, false))
    simp [grpOf] at this

private theorem guards_card {n m : Nat} (hm : 0 < m) :
    (guards n m).card = 3 * m + 2 * n + 5 := by
  let A : Finset (Word n m) := {∅}
  let B : Finset (Word n m) := Finset.univ.image blockI
  let C : Finset (Word n m) := {gAll0 n m, gAll1 n m}
  let D : Finset (Word n m) := Finset.univ.image (@gOneOf n m)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_singleton] at hx
    subst hx
    rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
    exact blockI_ne_empty i hi
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hy
    simp only [A, B, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hy with rfl | rfl
    · rcases hx with h | ⟨i, hi⟩
      · exact mkMixed_ne_empty _ h
      · exact mkMixed_ne_blockI _ i hi.symm
    · rcases hx with h | ⟨i, hi⟩
      · exact mkMixed_ne_empty _ h
      · exact mkMixed_ne_blockI _ i hi.symm
  have hABCD : Disjoint (A ∪ B ∪ C) D := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hy with ⟨g, _, rfl⟩
    simp only [A, B, C, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with ((h | ⟨i, hi⟩) | (h | h))
    · exact mkMixed_ne_empty _ h
    · exact mkMixed_ne_blockI _ i hi.symm
    · exact gOneOf_ne_gAll0 g h
    · exact gOneOf_ne_gAll1 hm g h
  have hA : A.card = 1 := Finset.card_singleton _
  have hB : B.card = 2 * m + n + 1 := by
    rw [Finset.card_image_of_injective _ blockI_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, Fintype.card_fin]
    omega
  have hC : C.card = 2 := Finset.card_pair (gAll0_ne_gAll1 n m)
  have hD : D.card = m + n + 1 := by
    rw [Finset.card_image_of_injective _ gOneOf_inj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_option, Fintype.card_fin]
    omega
  change (A ∪ B ∪ C ∪ D).card = 3 * m + 2 * n + 5
  rw [Finset.card_union_of_disjoint hABCD, Finset.card_union_of_disjoint hABC,
    Finset.card_union_of_disjoint hAB, hA, hB, hC, hD]
  omega

private theorem dataOf_inj {n m : Nat} (H : Fin m → Finset (Fin n)) :
    Function.Injective (dataOf H) := by
  intro v1 v2 h
  have ho := mkMixed_inj h
  have h1 := congrFun ho (Sum.inr (some v1))
  simp [orientData] at h1
  exact h1

private theorem guards_disjoint_dataOf {n m : Nat} (hm : 0 < m) (H : Fin m → Finset (Fin n)) :
    Disjoint (guards n m) (Finset.univ.image (dataOf H)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
  simp only [guards, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hx
  rcases hx with (((h | ⟨i, hi⟩) | (h | h)) | ⟨g, hg⟩)
  · exact mkMixed_ne_empty _ h
  · exact mkMixed_ne_blockI _ i hi.symm
  · have := congrFun (mkMixed_inj h) (Sum.inr none)
    simp [orientData] at this
  · have := congrFun (mkMixed_inj h) (Sum.inl (⟨0, hm⟩, false))
    simp [orientData] at this
  · have ho := mkMixed_inj hg
    have h1 := congrFun ho (Sum.inr none)
    have h2 := congrFun ho (Sum.inr (some v))
    simp [grpOf, orientData] at h1 h2
    have h3 : (Sum.inr none : Grp n m) = Sum.inr (some v) :=
      (of_decide_eq_true h1).trans (of_decide_eq_true h2).symm
    cases Sum.inr.inj h3

private theorem dataOf_mixed {n m : Nat} (H : Fin m → Finset (Fin n)) (v : Fin n) (j : Idx n m) :
    (j, false) ∈ dataOf H v ↔ (j, true) ∉ dataOf H v := by
  simp only [dataOf, mem_mkMixed]
  cases orientData H v j <;> simp

private def remapGate (f : Nat → Nat) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map f⟩

private def remapCircuit (f : Nat → Nat) (C : Circuit) : Circuit :=
  ⟨C.gates.map (remapGate f), f C.output⟩

private theorem foldl_wires_length (gs : List Gate) (x : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x).length =
      x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

private theorem foldl_wires_remap (n : Nat) (f : Nat → Nat)
    (hfin : ∀ i < n, f i < n) (hfout : ∀ i, n ≤ i → f i = i)
    (gs : List Gate) (hback : ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j)
    (x1 x2 : List Bool) (hx1 : x1.length = n) (hx2 : x2.length = n)
    (hagree : ∀ i < n, x2.getD (f i) false = x1.getD i false) :
    ∀ t < n + gs.length,
      ((gs.map (remapGate f)).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x2).getD (f t) false =
      (gs.foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x1).getD t false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro t ht
    simp only [List.length_nil, Nat.add_zero] at ht
    simpa using hagree t ht
  | append_singleton gs g ih =>
    have hback_gs : ∀ j (hj : j < gs.length), ∀ i ∈ gs[j].inputs, i < n + j := by
      intro j hj i hi
      have hlt : j < (gs ++ [g]).length := by simp; omega
      have hget : (gs ++ [g])[j]'hlt = gs[j] := List.getElem_append_left hj
      exact hback j hlt i (hget ▸ hi)
    have hback_g : ∀ i ∈ g.inputs, i < n + gs.length := by
      intro i hi
      have hlt : gs.length < (gs ++ [g]).length := by simp
      have hget : (gs ++ [g])[gs.length]'hlt = g := by simp
      exact hback gs.length hlt i (by simpa [hget] using hi)
    have ih' := ih hback_gs
    let step := fun (w : List Bool) (g : Gate) => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    let w1 := gs.foldl step x1
    let w2 := (gs.map (remapGate f)).foldl step x2
    have hw1 : w1.length = n + gs.length := by
      simpa [w1, step, hx1] using foldl_wires_length gs x1
    have hw2 : w2.length = n + gs.length := by
      simpa [w2, step, hx2] using foldl_wires_length (gs.map (remapGate f)) x2
    have hbit : g.op.eval ((g.inputs.map f).map fun i => w2.getD i false) =
        g.op.eval (g.inputs.map fun i => w1.getD i false) := by
      congr 1
      rw [List.map_map]
      refine List.map_congr_left fun i hi => ?_
      exact ih' i (hback_g i hi)
    intro t ht
    simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, remapGate]
    change (w2 ++ [g.op.eval ((g.inputs.map f).map fun i => w2.getD i false)]).getD (f t) false =
      (w1 ++ [g.op.eval (g.inputs.map fun i => w1.getD i false)]).getD t false
    simp only [List.length_append, List.length_singleton] at ht
    by_cases hlt : t < n + gs.length
    · have hflt : f t < n + gs.length := by
        by_cases htn : t < n
        · have := hfin t htn; omega
        · rw [hfout t (by omega)]; omega
      rw [List.getD_append _ _ _ _ (hw2.symm ▸ hflt),
          List.getD_append _ _ _ _ (hw1.symm ▸ hlt)]
      exact ih' t hlt
    · have hteq : t = n + gs.length := by omega
      subst hteq
      rw [hfout (n + gs.length) (by omega)]
      rw [List.getD_append_right _ _ _ _ (by omega : w2.length ≤ n + gs.length),
          List.getD_append_right _ _ _ _ (by omega : w1.length ≤ n + gs.length)]
      simp only [hw1, hw2, Nat.sub_self, List.getD_cons_zero]
      exact hbit

private theorem remapCircuit_fits {α β : Type} (e : α ≃ β)
    (L1 : List (α → Bool)) (L2 : List (β → Bool))
    (hlen : L1.length = L2.length)
    (hmem : ∀ col ∈ L1, (fun b => col (e.symm b)) ∈ L2)
    (A : Finset α) (T1 : Finset (α → Bool)) (g : Nat)
    (C : Circuit)
    (hmono : Monotone2 C) (hread : ReadsBack L1.length C)
    (hout : C.output < L1.length + C.size) (hsize : C.size ≤ g)
    (htgt : ∀ target ∈ T1, ∃ t < L1.length + C.size,
      ∀ x ∈ A, (C.wires (L1.map (fun col => col x))).getD t false = target x) :
    ∃ C' : Circuit, Monotone2 C' ∧ ReadsBack L2.length C' ∧
      C'.output < L2.length + C'.size ∧ C'.size ≤ g ∧
      ∀ target ∈ T1, ∃ t < L2.length + C'.size,
        ∀ x ∈ A, (C'.wires (L2.map (fun col => col (e x)))).getD t false = target x := by
  classical
  have hpick : ∀ i : Nat, i < L1.length →
      ∃ k < L2.length, ∀ x : α, L2[k]! (e x) = L1[i]! x := by
    intro i hi
    have hm : (fun b => L1[i] (e.symm b)) ∈ L2 := hmem L1[i] (List.getElem_mem hi)
    rcases List.mem_iff_getElem.mp hm with ⟨k, hk, hkeq⟩
    refine ⟨k, hk, fun x => ?_⟩
    rw [getElem!_pos L2 k hk, getElem!_pos L1 i hi, hkeq]
    simp
  let f : Nat → Nat := fun i => if hi : i < L1.length then (hpick i hi).choose else i
  have hfin : ∀ i < L1.length, f i < L1.length := fun i hi => by
    simp only [f, hi, ↓reduceDIte]
    have := (hpick i hi).choose_spec.1
    omega
  have hfout : ∀ i, L1.length ≤ i → f i = i := fun i hi => by
    have hnot : ¬ i < L1.length := by omega
    simp only [f, hnot, ↓reduceDIte]
  let C' := remapCircuit f C
  have hC'size : C'.size = C.size := List.length_map _
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · intro gate hgate
    rcases List.mem_map.mp hgate with ⟨g0, hg0, rfl⟩
    rcases hmono g0 hg0 with ⟨hop, hlen0⟩
    exact ⟨hop, by simp [remapGate, hlen0]⟩
  · intro j hj i hi
    rw [← hlen]
    have hj' : j < C.gates.length := by simpa [C', remapCircuit] using hj
    have hgate : gateAt C' j = remapGate f (gateAt C j) := by
      simp only [gateAt, C', remapCircuit, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hj']
      rfl
    rw [hgate] at hi
    rcases List.mem_map.mp hi with ⟨i0, hi0, rfl⟩
    have hi0lt : i0 < L1.length + j := hread j hj' i0 hi0
    by_cases h1 : i0 < L1.length
    · have := hfin i0 h1; omega
    · rw [hfout i0 (by omega)]; exact hi0lt
  · rw [← hlen, hC'size]
    dsimp only [C', remapCircuit]
    by_cases h1 : C.output < L1.length
    · have := hfin C.output h1; omega
    · rw [hfout C.output (by omega)]; exact hout
  · rw [hC'size]; exact hsize
  · intro target htarget
    rcases htgt target htarget with ⟨t, ht, heval⟩
    refine ⟨f t, ?_, ?_⟩
    · rw [← hlen, hC'size]
      by_cases h1 : t < L1.length
      · have := hfin t h1; omega
      · rw [hfout t (by omega)]; exact ht
    · intro x hx
      have hback : ∀ j (hj : j < C.gates.length), ∀ i ∈ C.gates[j].inputs, i < L1.length + j := by
        intro j hj i hi
        have hgate : gateAt C j = C.gates[j] := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
          rfl
        exact hread j hj i (hgate.symm ▸ hi)
      have hagree : ∀ i < L1.length,
          (L2.map (fun col => col (e x))).getD (f i) false =
          (L1.map (fun col => col x)).getD i false := by
        intro i hi
        have hfi : f i < L2.length := by
          simp only [f, hi, ↓reduceDIte]; exact (hpick i hi).choose_spec.1
        have heq := (hpick i hi).choose_spec.2 x
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hfi, List.getElem?_eq_getElem hi, Option.map_some,
          Option.getD_some]
        have hfi_eq : f i = (hpick i hi).choose := by simp [f, hi]
        rw [← getElem!_pos L2 (f i) hfi, ← getElem!_pos L1 i hi, hfi_eq]
        exact heq
      have hrew := foldl_wires_remap L1.length f hfin hfout C.gates hback
        (L1.map (fun col => col x)) (L2.map (fun col => col (e x)))
        (by simp) (by simp [hlen]) hagree t ht
      change ((C.gates.map (remapGate f)).foldl
        (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (L2.map (fun col => col (e x)))).getD (f t) false = target x
      rw [hrew]
      exact heval x hx

private theorem eIdxCard (n m : Nat) : Fintype.card (Idx n m) = 2 * m + n + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_option, Fintype.card_fin]
  omega

private noncomputable def eIdx (n m : Nat) : Idx n m ≃ Fin (2 * m + n + 1) :=
  Fintype.equivFinOfCardEq (eIdxCard n m)

private noncomputable def eVert (n m : Nat) : Vert n m ≃ Fin (2 * (2 * m + n + 1)) :=
  { toFun := fun v => ⟨2 * (eIdx n m v.1).val + v.2.toNat, by
      have h := (eIdx n m v.1).isLt
      cases v.2 <;> simp <;> omega⟩
    invFun := fun k => ( (eIdx n m).symm ⟨k.val / 2, by omega⟩, decide (k.val % 2 = 1) )
    left_inv := fun ⟨i, b⟩ => by
      have hiLt := (eIdx n m i).isLt
      cases b
      · apply Prod.ext
        · simp
        · simp
      · apply Prod.ext
        · dsimp only [Bool.toNat_true]
          have h1 : (⟨(2 * (eIdx n m i).val + 1) / 2, by omega⟩ : Fin (2 * m + n + 1)) = eIdx n m i :=
            Fin.ext (by dsimp only; omega)
          rw [h1, Equiv.symm_apply_apply]
        · simp
    right_inv := fun ⟨k, hk⟩ => by
      apply Fin.ext
      by_cases hodd : k % 2 = 1
      · simp only [hodd, decide_true, Bool.toNat_true, Equiv.apply_symm_apply]
        omega
      · simp only [hodd, decide_false, Bool.toNat_false, Equiv.apply_symm_apply]
        omega }

private def colorOf (n m : Nat) (k : Fin (2 * (2 * m + n + 1))) : Fin (2 * m + n + 1) :=
  ⟨k.val / 2, by omega⟩

private def edgesOf (n m : Nat) :
    Finset (Fin (2 * (2 * m + n + 1)) × Fin (2 * (2 * m + n + 1))) :=
  Finset.univ.image (fun j : Fin (2 * m + n + 1) =>
    (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩))

private theorem colorOf_surj (n m : Nat) : Function.Surjective (colorOf n m) := by
  intro j
  refine ⟨⟨2 * j.val, by omega⟩, Fin.ext ?_⟩
  simp [colorOf]

private theorem edgesOf_sorted (n m : Nat) : ∀ e ∈ edgesOf n m, e.1 < e.2 := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
  simp [Fin.lt_def]

private theorem edgesOf_classes (n m : Nat) :
    ∀ U : Finset (Fin (2 * (2 * m + n + 1))),
      (∀ e ∈ edgesOf n m, e.1 ∈ U ↔ e.2 ∈ U) ↔
      ∀ a b, colorOf n m a = colorOf n m b → (a ∈ U ↔ b ∈ U) := by
  intro U
  constructor
  · intro hE a b hab
    have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hab
    let j : Fin (2 * m + n + 1) := ⟨a.val / 2, by omega⟩
    have hj : (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) ∈ edgesOf n m :=
      Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hpair := hE _ hj
    have ha : a = ⟨2 * j.val, by omega⟩ ∨ a = ⟨2 * j.val + 1, by omega⟩ := by
      by_cases h : a.val % 2 = 0
      · left; apply Fin.ext; dsimp [j]; omega
      · right; apply Fin.ext; dsimp [j]; omega
    have hb : b = ⟨2 * j.val, by omega⟩ ∨ b = ⟨2 * j.val + 1, by omega⟩ := by
      by_cases h : b.val % 2 = 0
      · left; apply Fin.ext; dsimp [j]; omega
      · right; apply Fin.ext; dsimp [j]; omega
    have hpair' : (⟨2 * j.val, by omega⟩ : Fin (2 * (2 * m + n + 1))) ∈ U ↔
        (⟨2 * j.val + 1, by omega⟩ : Fin (2 * (2 * m + n + 1))) ∈ U := hpair
    have hU : ∀ x y : Fin (2 * (2 * m + n + 1)), x = y → (x ∈ U ↔ y ∈ U) := fun _ _ h => h ▸ Iff.rfl
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hU _ _ (ha.trans hb.symm)
    · exact (hU _ _ ha).trans (hpair'.trans (hU _ _ hb).symm)
    · exact (hU _ _ ha).trans (hpair'.symm.trans (hU _ _ hb).symm)
    · exact hU _ _ (ha.trans hb.symm)
  · intro hC e he
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
    apply hC
    apply Fin.ext
    simp [colorOf]
    omega

private theorem eVert_edge (n m : Nat) (i : Idx n m) :
    (eVert n m (i, false), eVert n m (i, true)) =
      (⟨2 * (eIdx n m i).val, by omega⟩, ⟨2 * (eIdx n m i).val + 1, by omega⟩) := by
  simp [eVert]

private theorem eval_on_guards {n m : Nat} (H : Fin m → Finset (Fin n)) (hm : 0 < m) :
    let bit := fun (v : Vert n m) (x : Word n m) => decide (v ∈ x)
    let neg := fun (v : Vert n m) (x : Word n m) => !(bit v x)
    let same := fun (j : Idx n m) (x : Word n m) => bit (j, false) x == bit (j, true) x
    let rawW : Finset (Word n m → Bool) := {fun _ => false, fun _ => true} ∪
      Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
    let needW : Finset (Word n m → Bool) := Finset.univ.image neg ∪
      Finset.univ.image (fun j x => neg (j, false) x && neg (j, true) x) ∪
      Finset.univ.image (fun j x => bit (j, false) x && neg (j, true) x) ∪
      Finset.univ.image (fun j x => neg (j, false) x && bit (j, true) x)
    (∀ f ∈ needW, ∀ g ∈ rawW, ∃ x ∈ guards n m, f x ≠ g x) ∧
    (∀ f ∈ needW, ∀ g ∈ needW, f ≠ g →
      (∃ x ∈ guards n m, f x ≠ g x) ∨
      ∃ j : Fin m, (∀ x ∈ guards n m, f x = g x) ∧
        ∀ v : Fin n, (f (dataOf H v) ≠ g (dataOf H v)) ↔ v ∈ H j) ∧
    (∀ j : Fin m,
      ∃ f ∈ needW, ∃ g ∈ needW, f ≠ g ∧
        (∀ x ∈ guards n m, f x = g x) ∧
        ∀ v : Fin n, (f (dataOf H v) ≠ g (dataOf H v)) ↔ v ∈ H j) := by
  intro bit neg same rawW needW
  have hG0 : (∅ : Word n m) ∈ guards n m := by simp [guards]
  have hGb : ∀ k : Idx n m, blockI k ∈ guards n m := fun k => by
    simp only [guards, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have hGa0 : gAll0 n m ∈ guards n m := by simp [guards]
  have hGa1 : gAll1 n m ∈ guards n m := by simp [guards]
  have hGo : ∀ g : Grp n m, gOneOf g ∈ guards n m := fun g => by
    simp only [guards, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ g))
  have hbit0 : ∀ v, bit v ∅ = false := fun v => by simp [bit]
  have hbitB : ∀ i b k, bit (i, b) (blockI k) = decide (i = k) := fun i b k => by
    simp only [bit, blockI, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    cases b <;> simp
  have hbitA0 : ∀ i b, bit (i, b) (gAll0 n m) = !b := fun i b => by
    simp only [bit, gAll0, mem_mkMixed]
    cases b <;> simp
  have hbitA1 : ∀ i b, bit (i, b) (gAll1 n m) = b := fun i b => by
    simp only [bit, gAll1, mem_mkMixed]
    cases b <;> simp
  have hbitOne : ∀ i b g, bit (i, b) (gOneOf g) =
      if b then decide (grpOf i = g) else !(decide (grpOf i = g)) := fun i b g => by
    simp only [bit, gOneOf, mem_mkMixed]
    cases b <;> simp
  have hsame0 : ∀ i, same i ∅ = true := fun i => by simp [same, hbit0]
  have hsameB : ∀ i k, same i (blockI k) = true := fun i k => by simp [same, hbitB]
  have hsameA0 : ∀ i, same i (gAll0 n m) = false := fun i => by simp [same, hbitA0]
  have hsameA1 : ∀ i, same i (gAll1 n m) = false := fun i => by simp [same, hbitA1]
  have hneg_val : ∀ v x, neg v x = !(bit v x) := fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro f hf g hg
    simp only [needW, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    simp only [rawW, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hf with (((⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rcases hg with ((((rfl | rfl) | ⟨⟨k, c⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
      · exact ⟨blockI i, hGb i, by simp [hneg_val, hbitB]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
      · exact ⟨blockI i, hGb i, by simp [hneg_val, hbitB, hsameB]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0, hsame0]⟩
    · rcases hg with ((((rfl | rfl) | ⟨⟨k, c⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
      · exact ⟨blockI i, hGb i, by simp [hneg_val, hbitB]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
      · exact ⟨blockI i, hGb i, by simp [hneg_val, hbitB, hsameB]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0, hsame0]⟩
    · rcases hg with ((((rfl | rfl) | ⟨⟨k, c⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · exact ⟨gAll0 n m, hGa0, by simp [hneg_val, hbitA0]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
      · exact ⟨blockI k, hGb k, by simp [hneg_val, hbitB]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0, hsame0]⟩
      · exact ⟨gAll1 n m, hGa1, by simp [hneg_val, hbitA1, hsameA1]⟩
    · rcases hg with ((((rfl | rfl) | ⟨⟨k, c⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · exact ⟨gAll1 n m, hGa1, by simp [hneg_val, hbitA1]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
      · exact ⟨blockI k, hGb k, by simp [hneg_val, hbitB]⟩
      · exact ⟨∅, hG0, by simp [hneg_val, hbit0, hsame0]⟩
      · exact ⟨gAll0 n m, hGa0, by simp [hneg_val, hbitA0, hsameA0]⟩
  · intro f hf g hg hne
    simp only [needW, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf hg
    rcases hf with (((⟨⟨i, b⟩, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;>
    rcases hg with (((⟨⟨k, c⟩, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩)
    · left
      by_cases hik : i = k
      · subst hik
        have hbc : b ≠ c := fun h => hne (by subst h; rfl)
        refine ⟨gAll1 n m, hGa1, ?_⟩
        rw [hneg_val, hneg_val, hbitA1, hbitA1]
        cases b <;> cases c <;> simp_all
      · refine ⟨blockI i, hGb i, ?_⟩
        rw [hneg_val, hneg_val, hbitB, hbitB]
        simp [Ne.symm hik]
    · left
      cases b
      · exact ⟨gAll1 n m, hGa1, by simp [hneg_val, hbitA1]⟩
      · exact ⟨gAll0 n m, hGa0, by simp [hneg_val, hbitA0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left
      cases c
      · exact ⟨gAll1 n m, hGa1, by simp [hneg_val, hbitA1]⟩
      · exact ⟨gAll0 n m, hGa0, by simp [hneg_val, hbitA0]⟩
    · left
      have hik : i ≠ k := fun h => hne (by subst h; rfl)
      refine ⟨blockI i, hGb i, ?_⟩
      simp only [hneg_val, hbitB, decide_true, Ne.symm hik, decide_false]
      decide
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · by_cases hgrp : grpOf i = grpOf k
      · right
        have hik : i ≠ k := fun h => hne (by subst h; rfl)
        cases i with
        | inr oi =>
          cases k with
          | inl _ => simp [grpOf] at hgrp
          | inr ok =>
            simp [grpOf] at hgrp
            exact absurd (congrArg Sum.inr hgrp) hik
        | inl pi =>
          cases k with
          | inr _ => simp [grpOf] at hgrp
          | inl pk =>
            rcases pi with ⟨ji, bi⟩
            rcases pk with ⟨jk, bk⟩
            simp only [grpOf, Sum.inl.injEq] at hgrp
            subst hgrp
            have hbi : bi ≠ bk := fun h => hik (by subst h; rfl)
            refine ⟨ji, ?_, ?_⟩
            · intro x hx
              simp only [guards, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and] at hx
              rcases hx with (((rfl | ⟨q, rfl⟩) | (rfl | rfl)) | ⟨q, rfl⟩)
              · simp [hneg_val, hbit0]
              · simp [hneg_val, hbitB, Bool.and_not_self]
              · simp [hneg_val, hbitA0]
              · simp [hneg_val, hbitA1]
              · simp [hneg_val, hbitOne, grpOf]
                rfl
            · intro v
              cases bi <;> cases bk
              · exact absurd rfl hbi
              · simp [hneg_val, bit, dataOf, mem_mkMixed, orientData]
              · simp [hneg_val, bit, dataOf, mem_mkMixed, orientData]
              · exact absurd rfl hbi
      · left
        exact ⟨gOneOf (grpOf i), hGo (grpOf i), by simp [hneg_val, hbitOne, Ne.symm hgrp]⟩
    · left; exact ⟨gAll0 n m, hGa0, by simp [hneg_val, hbitA0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left; exact ⟨∅, hG0, by simp [hneg_val, hbit0]⟩
    · left; exact ⟨gAll0 n m, hGa0, by simp [hneg_val, hbitA0]⟩
    · by_cases hgrp : grpOf i = grpOf k
      · right
        have hik : i ≠ k := fun h => hne (by subst h; rfl)
        cases i with
        | inr oi =>
          cases k with
          | inl _ => simp [grpOf] at hgrp
          | inr ok =>
            simp [grpOf] at hgrp
            exact absurd (congrArg Sum.inr hgrp) hik
        | inl pi =>
          cases k with
          | inr _ => simp [grpOf] at hgrp
          | inl pk =>
            rcases pi with ⟨ji, bi⟩
            rcases pk with ⟨jk, bk⟩
            simp only [grpOf, Sum.inl.injEq] at hgrp
            subst hgrp
            have hbi : bi ≠ bk := fun h => hik (by subst h; rfl)
            refine ⟨ji, ?_, ?_⟩
            · intro x hx
              simp only [guards, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
                Finset.mem_image, Finset.mem_univ, true_and] at hx
              rcases hx with (((rfl | ⟨q, rfl⟩) | (rfl | rfl)) | ⟨q, rfl⟩)
              · simp [hneg_val, hbit0]
              · simp [hneg_val, hbitB, Bool.not_and_self]
              · simp [hneg_val, hbitA0]
              · simp [hneg_val, hbitA1]
              · simp [hneg_val, hbitOne, grpOf]
                rfl
            · intro v
              cases bi <;> cases bk
              · exact absurd rfl hbi
              · simp [hneg_val, bit, dataOf, mem_mkMixed, orientData]
              · simp [hneg_val, bit, dataOf, mem_mkMixed, orientData]
              · exact absurd rfl hbi
      · left
        exact ⟨gOneOf (grpOf i), hGo (grpOf i), by simp [hneg_val, hbitOne, Ne.symm hgrp]⟩
  · intro j
    let f : Word n m → Bool := fun x =>
      bit (Sum.inl (j, false), false) x && neg (Sum.inl (j, false), true) x
    let g : Word n m → Bool := fun x =>
      bit (Sum.inl (j, true), false) x && neg (Sum.inl (j, true), true) x
    have hf : f ∈ needW := by
      simp only [needW, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl (j, false)))))
    have hg : g ∈ needW := by
      simp only [needW, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (Sum.inl (j, true)))))
    have hne : f ≠ g := by
      intro heq
      have hv := congrFun heq {(Sum.inl (j, false), false)}
      simp [f, g, hneg_val, bit] at hv
    refine ⟨f, hf, g, hg, hne, ?_, ?_⟩
    · intro x hx
      simp only [guards, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with (((rfl | ⟨q, rfl⟩) | (rfl | rfl)) | ⟨q, rfl⟩)
      · simp [f, g, hneg_val, hbit0]
      · simp [f, g, hneg_val, hbitB, Bool.and_not_self]
      · simp [f, g, hneg_val, hbitA0]
      · simp [f, g, hneg_val, hbitA1]
      · simp [f, g, hneg_val, hbitOne, grpOf]
        rfl
    · intro v
      simp [f, g, hneg_val, bit, dataOf, mem_mkMixed, orientData]

private theorem main_proof (n m : Nat) (H : Fin m → Finset (Fin n)) (hn : 0 < n) (hm : 0 < m) :
    let bit := fun (v : Vert n m) (x : Word n m) => decide (v ∈ x)
    let neg := fun (v : Vert n m) (x : Word n m) => !(bit v x)
    let same := fun (j : Idx n m) (x : Word n m) => bit (j, false) x == bit (j, true) x
    let raw : Finset (Word n m → Bool) := {fun _ => false, fun _ => true} ∪
      Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
    let need : Finset (Word n m → Bool) := Finset.univ.image neg ∪
      Finset.univ.image (fun j x => neg (j, false) x && neg (j, true) x) ∪
      Finset.univ.image (fun j x => bit (j, false) x && neg (j, true) x) ∪
      Finset.univ.image (fun j x => neg (j, false) x && bit (j, true) x)
    let fits := fun (A : Finset (Word n m)) (S : Finset (Vert n m)) (g : Nat) =>
      let L := (raw ∪ S.image neg).toList
      ∃ C : Circuit, Monotone2 C ∧ ReadsBack L.length C ∧
        C.output < L.length + C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length + C.size,
          ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
    let valid := fun (D : Nat) (w : Word n m → Nat) =>
      ∀ loss : Word n m → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset (Vert n m)) (gates : Nat),
        (fits (Finset.univ.filter (fun x : Word n m => loss x < w x)) seeds gates ↔
          fits Finset.univ seeds gates)
    ∃ (G : Finset (Word n m)) (data : Fin n → Word n m),
      G.card = 3 * m + 2 * n + 5 ∧ Function.Injective data ∧
      Disjoint G (Finset.univ.image data) ∧
      (∀ v (j : Idx n m), (j, false) ∈ data v ↔ (j, true) ∉ data v) ∧
      ∀ (D : Nat) (w : Word n m → Nat), (∀ x ∈ G, D ≤ w x) →
        (∀ x, x ∉ G ∪ Finset.univ.image data → w x = 0) →
        (valid D w ↔ ∀ j : Fin m, D ≤ (H j).sum (fun v => w (data v))) := by
  classical
  intro bit neg same raw need fits valid
  let c := 2 * m + n + 1
  let N := 2 * c
  let eV : Vert n m ≃ Fin N := eVert n m
  let eX : Word n m ≃ Finset (Fin N) :=
    { toFun := fun x => x.map eV.toEmbedding
      invFun := fun u => u.map eV.symm.toEmbedding
      left_inv := fun x => by ext v; simp
      right_inv := fun u => by ext k; simp }
  let color := colorOf n m
  let E := edgesOf n m
  let rawE : Finset ((Fin N → Bool) → Bool) :=
    {fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
      E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))
  let targetE : Finset ((Fin N → Bool) → Bool) :=
    Finset.univ.image (fun i x => !(x i)) ∪
      E.image (fun e x => !(x e.1) && !(x e.2)) ∪
      E.image (fun e x => x e.1 && !(x e.2)) ∪
      E.image (fun e x => !(x e.1) && x e.2)
  let valE : ((Fin N → Bool) → Bool) → Finset (Fin N) → Bool :=
    fun f u => f (fun i => decide (i ∈ u))
  let bankFS : Finset (Fin N) → Finset (Finset (Fin N) → Bool) := fun S =>
    ({fun _ => false, fun _ => true} : Finset (Finset (Fin N) → Bool)) ∪
      Finset.univ.image (fun i u => decide (i ∈ u)) ∪
      E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
      E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
      S.image (fun i u => decide (i ∉ u))
  have heX_mem : ∀ (v : Vert n m) (x : Word n m), eV v ∈ eX x ↔ v ∈ x := fun v x => by
    simp [eX]
  let pre : (Word n m → Bool) ≃ (Finset (Fin N) → Bool) :=
    { toFun := fun f u => f (eX.symm u)
      invFun := fun g x => g (eX x)
      left_inv := fun f => funext fun x => by simp
      right_inv := fun g => funext fun u => by simp }
  have hraw_img : (raw.image pre) = rawE.image valE := by
    ext g
    simp only [Finset.mem_image, raw, rawE, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, (((rfl | rfl) | ⟨v, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩, rfl⟩
      · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
      · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
      · refine ⟨fun x => x (eV v), Or.inl (Or.inl (Or.inr ⟨eV v, rfl⟩)), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, bit, decide_eq_decide]
        have := heX_mem v (eX.symm u)
        simpa using this
      · refine ⟨fun x => x (eV (i, false)) == x (eV (i, true)),
          Or.inl (Or.inr ⟨(eV (i, false), eV (i, true)), ?_, rfl⟩), funext fun u => ?_⟩
        · rw [eVert_edge]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eIdx n m i))
        · simp only [valE, pre, Equiv.coe_fn_mk, same, bit]
          have h0 := heX_mem (i, false) (eX.symm u)
          have h1 := heX_mem (i, true) (eX.symm u)
          simp only [Equiv.apply_symm_apply] at h0 h1
          simp [h0, h1]
      · refine ⟨fun x => xor (x (eV (i, false))) (x (eV (i, true))),
          Or.inr ⟨(eV (i, false), eV (i, true)), ?_, rfl⟩, funext fun u => ?_⟩
        · rw [eVert_edge]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eIdx n m i))
        · simp only [valE, pre, Equiv.coe_fn_mk, same, bit]
          have h0 := heX_mem (i, false) (eX.symm u)
          have h1 := heX_mem (i, true) (eX.symm u)
          simp only [Equiv.apply_symm_apply] at h0 h1
          simp only [h0, h1]
          cases decide (eV (i, false) ∈ u) <;> cases decide (eV (i, true) ∈ u) <;> rfl
    · rintro ⟨f, (((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩
      · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
      · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
      · refine ⟨bit (eV.symm k), Or.inl (Or.inl (Or.inr ⟨eV.symm k, rfl⟩)), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, bit, decide_eq_decide]
        have := heX_mem (eV.symm k) (eX.symm u)
        simpa using this.symm
      · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        let i := (eIdx n m).symm j
        have hedge : (eV (i, false), eV (i, true)) = (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
          have := eVert_edge n m i
          simpa [i] using this
        refine ⟨same i, Or.inl (Or.inr ⟨i, rfl⟩), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, same, bit]
        have h0 := heX_mem (i, false) (eX.symm u)
        have h1 := heX_mem (i, true) (eX.symm u)
        simp only [Equiv.apply_symm_apply] at h0 h1
        have h0' : (⟨2 * j.val, by omega⟩ : Fin N) = eV (i, false) := (congrArg Prod.fst hedge).symm
        have h1' : (⟨2 * j.val + 1, by omega⟩ : Fin N) = eV (i, true) := (congrArg Prod.snd hedge).symm
        rw [h0', h1']; simp [h0, h1]
      · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        let i := (eIdx n m).symm j
        have hedge : (eV (i, false), eV (i, true)) = (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
          have := eVert_edge n m i
          simpa [i] using this
        refine ⟨fun x => !(same i x), Or.inr ⟨i, rfl⟩, funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, same, bit]
        have h0 := heX_mem (i, false) (eX.symm u)
        have h1 := heX_mem (i, true) (eX.symm u)
        simp only [Equiv.apply_symm_apply] at h0 h1
        have h0' : (⟨2 * j.val, by omega⟩ : Fin N) = eV (i, false) := (congrArg Prod.fst hedge).symm
        have h1' : (⟨2 * j.val + 1, by omega⟩ : Fin N) = eV (i, true) := (congrArg Prod.snd hedge).symm
        rw [h0', h1']
        simp only [h0, h1]
        cases decide (eV (i, false) ∈ u) <;> cases decide (eV (i, true) ∈ u) <;> rfl
  have hbank_img : ∀ S : Finset (Vert n m), (raw ∪ S.image neg).image pre = bankFS (eX S) := by
    intro S
    have hraw_eq : rawE.image valE =
        ({fun _ => false, fun _ => true} : Finset (Finset (Fin N) → Bool)) ∪
          Finset.univ.image (fun i u => decide (i ∈ u)) ∪
          E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
          E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) := by
      ext g
      simp only [Finset.mem_image, rawE, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, (((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr rfl)))
        · exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))
        · refine Or.inl (Or.inr ⟨e, he, funext fun u => ?_⟩)
          by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [valE, h1, h2]
        · refine Or.inr ⟨e, he, funext fun u => ?_⟩
          by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [valE, h1, h2]
      · rintro ((((rfl | rfl) | ⟨k, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩)
        · exact ⟨fun _ => false, Or.inl (Or.inl (Or.inl (Or.inl rfl))), rfl⟩
        · exact ⟨fun _ => true, Or.inl (Or.inl (Or.inl (Or.inr rfl))), rfl⟩
        · exact ⟨fun x => x k, Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)), rfl⟩
        · refine ⟨fun x => x e.1 == x e.2, Or.inl (Or.inr ⟨e, he, rfl⟩), funext fun u => ?_⟩
          by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [valE, h1, h2]
        · refine ⟨fun x => xor (x e.1) (x e.2), Or.inr ⟨e, he, rfl⟩, funext fun u => ?_⟩
          by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [valE, h1, h2]
    rw [Finset.image_union, hraw_img, hraw_eq]
    dsimp only [bankFS]
    congr 1
    ext g
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨eV v, (heX_mem v S).mpr hv, funext fun u => ?_⟩
      simp only [pre, Equiv.coe_fn_mk, neg, bit]
      have := heX_mem v (eX.symm u)
      simp only [Equiv.apply_symm_apply] at this
      simp [this]
    · rintro ⟨k, hk, rfl⟩
      have hv : eV.symm k ∈ S := by
        have := heX_mem (eV.symm k) S
        rw [Equiv.apply_symm_apply] at this
        exact this.mp hk
      refine ⟨neg (eV.symm k), ⟨eV.symm k, hv, rfl⟩, funext fun u => ?_⟩
      simp only [pre, Equiv.coe_fn_mk, neg, bit]
      have := heX_mem (eV.symm k) (eX.symm u)
      simp only [Equiv.apply_symm_apply] at this
      simp [this]
  have hneed_img : need.image pre = targetE.image valE := by
    ext g
    simp only [Finset.mem_image, need, targetE, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, (((⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩
      · refine ⟨fun x => !(x (eV v)), Or.inl (Or.inl (Or.inl ⟨eV v, rfl⟩)), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
        have := heX_mem v (eX.symm u)
        simp only [Equiv.apply_symm_apply] at this
        simp [this]
      · refine ⟨fun x => !(x (eV (i, false))) && !(x (eV (i, true))),
          Or.inl (Or.inl (Or.inr ⟨(eV (i, false), eV (i, true)), ?_, rfl⟩)), funext fun u => ?_⟩
        · rw [eVert_edge]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eIdx n m i))
        · simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
          have h0 := heX_mem (i, false) (eX.symm u)
          have h1 := heX_mem (i, true) (eX.symm u)
          simp only [Equiv.apply_symm_apply] at h0 h1
          simp [h0, h1]
      · refine ⟨fun x => x (eV (i, false)) && !(x (eV (i, true))),
          Or.inl (Or.inr ⟨(eV (i, false), eV (i, true)), ?_, rfl⟩), funext fun u => ?_⟩
        · rw [eVert_edge]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eIdx n m i))
        · simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
          have h0 := heX_mem (i, false) (eX.symm u)
          have h1 := heX_mem (i, true) (eX.symm u)
          simp only [Equiv.apply_symm_apply] at h0 h1
          simp [h0, h1]
      · refine ⟨fun x => !(x (eV (i, false))) && x (eV (i, true)),
          Or.inr ⟨(eV (i, false), eV (i, true)), ?_, rfl⟩, funext fun u => ?_⟩
        · rw [eVert_edge]; exact Finset.mem_image_of_mem _ (Finset.mem_univ (eIdx n m i))
        · simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
          have h0 := heX_mem (i, false) (eX.symm u)
          have h1 := heX_mem (i, true) (eX.symm u)
          simp only [Equiv.apply_symm_apply] at h0 h1
          simp [h0, h1]
    · rintro ⟨f, (((⟨k, rfl⟩ | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩) | ⟨e, he, rfl⟩), rfl⟩
      · refine ⟨neg (eV.symm k), Or.inl (Or.inl (Or.inl ⟨eV.symm k, rfl⟩)), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
        have := heX_mem (eV.symm k) (eX.symm u)
        simp only [Equiv.apply_symm_apply] at this
        simp [this]
      · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        let i := (eIdx n m).symm j
        have hedge : (eV (i, false), eV (i, true)) = (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
          have := eVert_edge n m i; simpa [i] using this
        refine ⟨fun x => neg (i, false) x && neg (i, true) x,
          Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
        have h0 := heX_mem (i, false) (eX.symm u)
        have h1 := heX_mem (i, true) (eX.symm u)
        simp only [Equiv.apply_symm_apply] at h0 h1
        have h0' : (⟨2 * j.val, by omega⟩ : Fin N) = eV (i, false) := (congrArg Prod.fst hedge).symm
        have h1' : (⟨2 * j.val + 1, by omega⟩ : Fin N) = eV (i, true) := (congrArg Prod.snd hedge).symm
        rw [h0', h1']; simp [h0, h1]
      · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        let i := (eIdx n m).symm j
        have hedge : (eV (i, false), eV (i, true)) = (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
          have := eVert_edge n m i; simpa [i] using this
        refine ⟨fun x => bit (i, false) x && neg (i, true) x,
          Or.inl (Or.inr ⟨i, rfl⟩), funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
        have h0 := heX_mem (i, false) (eX.symm u)
        have h1 := heX_mem (i, true) (eX.symm u)
        simp only [Equiv.apply_symm_apply] at h0 h1
        have h0' : (⟨2 * j.val, by omega⟩ : Fin N) = eV (i, false) := (congrArg Prod.fst hedge).symm
        have h1' : (⟨2 * j.val + 1, by omega⟩ : Fin N) = eV (i, true) := (congrArg Prod.snd hedge).symm
        rw [h0', h1']; simp [h0, h1]
      · rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩
        let i := (eIdx n m).symm j
        have hedge : (eV (i, false), eV (i, true)) = (⟨2 * j.val, by omega⟩, ⟨2 * j.val + 1, by omega⟩) := by
          have := eVert_edge n m i; simpa [i] using this
        refine ⟨fun x => neg (i, false) x && bit (i, true) x,
          Or.inr ⟨i, rfl⟩, funext fun u => ?_⟩
        simp only [valE, pre, Equiv.coe_fn_mk, neg, bit]
        have h0 := heX_mem (i, false) (eX.symm u)
        have h1 := heX_mem (i, true) (eX.symm u)
        simp only [Equiv.apply_symm_apply] at h0 h1
        have h0' : (⟨2 * j.val, by omega⟩ : Fin N) = eV (i, false) := (congrArg Prod.fst hedge).symm
        have h1' : (⟨2 * j.val + 1, by omega⟩ : Fin N) = eV (i, true) := (congrArg Prod.snd hedge).symm
        rw [h0', h1']; simp [h0, h1]
  have hfits_trans : ∀ (A : Finset (Word n m)) (S : Finset (Vert n m)) (g : Nat),
      fits A S g ↔
        ∃ C : Circuit, Monotone2 C ∧ ReadsBack (bankFS (eX S)).toList.length C ∧
          C.output < (bankFS (eX S)).toList.length + C.size ∧ C.size ≤ g ∧
          ∀ f ∈ targetE.image valE, ∃ t < (bankFS (eX S)).toList.length + C.size,
            ∀ u ∈ A.map eX.toEmbedding,
              (C.wires ((bankFS (eX S)).toList.map (fun col => col u))).getD t false = f u := by
    intro A S g
    have hcard : (raw ∪ S.image neg).toList.length = (bankFS (eX S)).toList.length := by
      rw [Finset.length_toList, Finset.length_toList, ← hbank_img S,
        Finset.card_image_of_injective _ pre.injective]
    constructor
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      have hmem1 : ∀ col ∈ (raw ∪ S.image neg).toList,
          (fun b => col (eX.symm b)) ∈ (bankFS (eX S)).toList := by
        intro col hcol
        rw [Finset.mem_toList, ← hbank_img S]
        exact Finset.mem_image_of_mem pre (Finset.mem_toList.mp hcol)
      rcases remapCircuit_fits eX (raw ∪ S.image neg).toList (bankFS (eX S)).toList
          hcard hmem1 A need g C h1 h2 h3 h4 h5 with ⟨C', hc1, hc2, hc3, hc4, hc5⟩
      refine ⟨C', hc1, hc2, hc3, hc4, fun f hf => ?_⟩
      rw [← hneed_img] at hf
      rcases Finset.mem_image.mp hf with ⟨f0, hf0, rfl⟩
      rcases hc5 f0 hf0 with ⟨t, ht, hteval⟩
      refine ⟨t, ht, fun u hu => ?_⟩
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      simpa [pre] using hteval x hx
    · rintro ⟨C, h1, h2, h3, h4, h5⟩
      have hmem2 : ∀ col ∈ (bankFS (eX S)).toList,
          (fun a => col (eX a)) ∈ (raw ∪ S.image neg).toList := by
        intro col hcol
        rw [Finset.mem_toList]
        have hcol' : col ∈ (raw ∪ S.image neg).image pre := by
          rw [hbank_img S]; exact Finset.mem_toList.mp hcol
        rcases Finset.mem_image.mp hcol' with ⟨f0, hf0, rfl⟩
        have heq : (fun a => pre f0 (eX a)) = f0 := funext fun a => by simp [pre]
        rw [heq]; exact hf0
      rcases remapCircuit_fits eX.symm (bankFS (eX S)).toList (raw ∪ S.image neg).toList
          hcard.symm hmem2 (A.map eX.toEmbedding) (targetE.image valE) g C h1 h2 h3 h4 h5 with
        ⟨C', hc1, hc2, hc3, hc4, hc5⟩
      refine ⟨C', hc1, hc2, hc3, hc4, fun f0 hf0 => ?_⟩
      have hf : pre f0 ∈ targetE.image valE := by
        rw [← hneed_img]; exact Finset.mem_image_of_mem pre hf0
      rcases hc5 (pre f0) hf with ⟨t, ht, hteval⟩
      refine ⟨t, ht, fun x hx => ?_⟩
      have hx' : eX x ∈ A.map eX.toEmbedding := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hv := hteval (eX x) hx'
      simpa [pre] using hv
  have hcrit := PEqualNP.GraphSampleDistance.criterion N c E color
    (colorOf_surj n m) (edgesOf_sorted n m) (edgesOf_classes n m)
  have hval_inj : Function.Injective valE := by
    intro f1 f2 h
    funext x
    let u : Finset (Fin N) := Finset.univ.filter (fun i => x i = true)
    have hx : (fun i => decide (i ∈ u)) = x := by
      funext i; simp [u]
    have hv := congrFun h u
    simp only [valE, hx] at hv
    exact hv
  have heval_G := eval_on_guards H hm
  have hfits_univ : ∀ (S : Finset (Vert n m)) (g : Nat),
      fits Finset.univ S g ↔
        (∀ j : Fin c, ∃ i ∈ eX S, color i = j) ∧ N + 3 * E.card - (eX S).card ≤ g := by
    have huniv_ok := (hcrit Finset.univ (fun _ => 1) 0 (fun _ _ => Nat.zero_lt_one)).mpr ?_
    · intro S g
      have h0 := huniv_ok (fun _ => 0) (by simp) (eX S) g
      have hfilt : (Finset.univ.filter (fun u : Finset (Fin N) => (0 : Nat) < 1)) = Finset.univ := by
        ext u; simp
      have hmap : (Finset.univ : Finset (Word n m)).map eX.toEmbedding = Finset.univ := by
        ext u
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
        exact ⟨eX.symm u, by simp⟩
      rw [hfits_trans, hmap]
      rw [hfilt] at h0
      exact h0
    · refine ⟨?_, ?_, ?_⟩
      · intro j
        let blk : Finset (Fin N) := Finset.univ.filter (fun i => color i = j)
        have h0mem : (∅ : Finset (Fin N)) ∈
            Finset.univ.filter (fun u => Disjoint u blk ∧ u ∪ blk ∈ Finset.univ) := by
          simp
        have hle := Finset.single_le_sum (f := fun u : Finset (Fin N) => min (1 : Nat) 1)
          (fun _ _ => Nat.zero_le _) h0mem
        simpa using hle
      · intro f _ g _ hne
        have hex : ∃ u : Finset (Fin N), valE f u ≠ valE g u := by
          by_contra h
          push Not at h
          exact hne (hval_inj (funext h))
        rcases hex with ⟨u, hu⟩
        have hmem : u ∈ Finset.univ.filter (fun u => valE f u ≠ valE g u) := by simp [hu]
        have hle := Finset.single_le_sum (f := fun _ : Finset (Fin N) => (1 : Nat))
          (fun _ _ => Nat.zero_le _) hmem
        simpa using hle
      · intro f hf g hg
        have hf' : valE f ∈ need.image pre := by
          rw [hneed_img]; exact Finset.mem_image_of_mem valE hf
        have hg' : valE g ∈ raw.image pre := by
          rw [hraw_img]; exact Finset.mem_image_of_mem valE hg
        rcases Finset.mem_image.mp hf' with ⟨f0, hf0, hfeq⟩
        rcases Finset.mem_image.mp hg' with ⟨g0, hg0, hgeq⟩
        rcases heval_G.1 f0 hf0 g0 hg0 with ⟨x, _, hdiff⟩
        have hu : valE f (eX x) ≠ valE g (eX x) := by
          rw [← hfeq, ← hgeq]; simpa [pre] using hdiff
        have hmem : eX x ∈ Finset.univ.filter (fun u => valE f u ≠ valE g u) := by simp [hu]
        have hle := Finset.single_le_sum (f := fun _ : Finset (Fin N) => (1 : Nat))
          (fun _ _ => Nat.zero_le _) hmem
        simpa using hle
  refine ⟨guards n m, dataOf H, guards_card hm, dataOf_inj H,
    guards_disjoint_dataOf hm H, dataOf_mixed H, ?_⟩
  intro D w hwG hw0
  cases D with
  | zero =>
    constructor
    · intro _ j; exact Nat.zero_le _
    · intro _ loss hloss; exact absurd hloss (Nat.not_lt_zero _)
  | succ d =>
    let A : Finset (Word n m) := Finset.univ.filter (fun x => 0 < w x)
    let A' : Finset (Finset (Fin N)) := A.map eX.toEmbedding
    let w' : Finset (Fin N) → Nat := fun u => w (eX.symm u)
    have hpos : ∀ u ∈ A', 0 < w' u := by
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
      simp only [w', Equiv.toEmbedding_apply, Equiv.symm_apply_apply]
      exact (Finset.mem_filter.mp hx).2
    have hGsubA : guards n m ⊆ A := by
      intro x hx
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have := hwG x hx; omega
    have hvalid_iff : valid (d + 1) w ↔
        (∀ j : Fin c, d < (A'.filter (fun u =>
            Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧
            u ∪ Finset.univ.filter (fun i => color i = j) ∈ A')).sum
          (fun u => min (w' u) (w' (u ∪ Finset.univ.filter (fun i => color i = j))))) ∧
        (∀ f ∈ targetE, ∀ g ∈ targetE, f ≠ g →
          d < (A'.filter (fun u => valE f u ≠ valE g u)).sum w') ∧
        ∀ f ∈ targetE, ∀ g ∈ rawE,
          d < (A'.filter (fun u => valE f u ≠ valE g u)).sum w' := by
      have hcrit' := hcrit A' w' d hpos
      dsimp only at hcrit'
      rw [← hcrit']
      constructor
      · intro hval lost hlost S' p
        let S := eX.symm S'
        have hS : eX S = S' := eX.apply_symm_apply S'
        let loss : Word n m → Nat := fun x => if x ∈ A then lost (eX x) else 0
        have hsum : (∑ x : Word n m, loss x) < d + 1 := by
          have h1 : (∑ x : Word n m, loss x) = A'.sum lost := by
            simp only [loss, Finset.sum_ite_mem, Finset.univ_inter, A', Finset.sum_map,
              Equiv.toEmbedding_apply]
          omega
        have hstep := hval loss hsum S p
        rw [hfits_univ S p, hS] at hstep
        rw [← hstep, hfits_trans, hS]
        have hfilt : (Finset.univ.filter (fun x : Word n m => loss x < w x)).map eX.toEmbedding =
            A'.filter (fun u => lost u < w' u) := by
          ext u
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply, A', w']
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxA : x ∈ A := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            simp only [loss, hxA, ↓reduceIte] at hx
            exact ⟨⟨x, hxA, rfl⟩, by simpa using hx⟩
          · rintro ⟨⟨x, hxA, rfl⟩, hlt⟩
            refine ⟨x, ?_, rfl⟩
            simp only [loss, hxA, ↓reduceIte]
            simpa using hlt
        rw [hfilt]
      · intro hcr loss hloss S g
        let lost : Finset (Fin N) → Nat := fun u => loss (eX.symm u)
        have hsum : A'.sum lost ≤ d := by
          have h1 : A'.sum lost = A.sum loss := by
            simp only [A', Finset.sum_map, Equiv.toEmbedding_apply, lost, Equiv.symm_apply_apply]
          have h2 : A.sum loss ≤ ∑ x : Word n m, loss x :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega
        have hstep := hcr lost hsum (eX S) g
        rw [hfits_univ S g, hfits_trans]
        have hfilt : (Finset.univ.filter (fun x : Word n m => loss x < w x)).map eX.toEmbedding =
            A'.filter (fun u => lost u < w' u) := by
          ext u
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Equiv.toEmbedding_apply, A', lost, w']
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hxA : x ∈ A := by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            exact ⟨⟨x, hxA, rfl⟩, by simpa using hx⟩
          · rintro ⟨⟨x, hxA, rfl⟩, hlt⟩
            exact ⟨x, by simpa using hlt, rfl⟩
        rw [hfilt]
        exact hstep
    have hgap_eq : ∀ (f0 g0 : Word n m → Bool) (f g : (Fin N → Bool) → Bool),
        pre f0 = valE f → pre g0 = valE g →
        (A'.filter (fun u => valE f u ≠ valE g u)).sum w' =
        (Finset.univ.filter (fun x : Word n m => f0 x ≠ g0 x)).sum w := by
      intro f0 g0 f g hf hg
      have h1 : (A'.filter (fun u => valE f u ≠ valE g u)).sum w' =
          (A.filter (fun x => f0 x ≠ g0 x)).sum w := by
        refine Finset.sum_bij (fun u _ => eX.symm u) ?_ ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huA, hdiff⟩
          rcases Finset.mem_map.mp huA with ⟨x, hxA, rfl⟩
          simp only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply, Finset.mem_filter]
          refine ⟨hxA, ?_⟩
          rw [← hf, ← hg] at hdiff
          simpa [pre] using hdiff
        · intro u1 _ u2 _ h; exact eX.symm.injective h
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxA, hdiff⟩
          refine ⟨eX x, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨x, hxA, rfl⟩, ?_⟩, by simp⟩
          rw [← hf, ← hg]; simpa [pre] using hdiff
        · intro u _; rfl
      rw [h1]
      symm
      rw [← Finset.sum_subset (s₁ := A.filter (fun x => f0 x ≠ g0 x))
          (s₂ := Finset.univ.filter (fun x => f0 x ≠ g0 x))]
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro x hx hnot
        rcases Finset.mem_filter.mp hx with ⟨_, h2⟩
        have hnotA : x ∉ A := fun hxA => hnot (Finset.mem_filter.mpr ⟨hxA, h2⟩)
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnotA
        omega
    have hflips_ok : ∀ j : Fin c, d < (A'.filter (fun u =>
        Disjoint u (Finset.univ.filter (fun i => color i = j)) ∧
        u ∪ Finset.univ.filter (fun i => color i = j) ∈ A')).sum
      (fun u => min (w' u) (w' (u ∪ Finset.univ.filter (fun i => color i = j)))) := by
      intro j
      let i := (eIdx n m).symm j
      have hblk_eq : Finset.univ.filter (fun k : Fin N => color k = j) = eX (blockI i) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hmem_eX : k ∈ eX (blockI i) ↔ eV.symm k ∈ blockI i := by
          have := heX_mem (eV.symm k) (blockI i)
          simpa using this
        rw [hmem_eX]
        simp only [blockI, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hcol
          have hdiv : k.val / 2 = j.val := congrArg Fin.val hcol
          have hi_eq : (eIdx n m).symm ⟨k.val / 2, by omega⟩ = i := by
            simp only [i]
            exact congrArg (eIdx n m).symm (Fin.ext hdiv)
          by_cases hodd : k.val % 2 = 1
          · right
            simp only [eV, eVert, Equiv.coe_fn_symm_mk, Prod.mk.injEq, hodd, decide_true,
              and_true]
            exact hi_eq
          · left
            simp only [eV, eVert, Equiv.coe_fn_symm_mk, Prod.mk.injEq, hodd, decide_false,
              and_true]
            exact hi_eq
        · rintro (h | h)
          · have hk : k = eV (i, false) := (eV.symm_apply_eq).mp h
            subst hk
            apply Fin.ext
            simp only [color, colorOf, eV, eVert, Equiv.coe_fn_mk, Bool.toNat_false, Nat.add_zero]
            have : (eIdx n m i).val = j.val := by simp [i]
            omega
          · have hk : k = eV (i, true) := (eV.symm_apply_eq).mp h
            subst hk
            apply Fin.ext
            simp only [color, colorOf, eV, eVert, Equiv.coe_fn_mk, Bool.toNat_true]
            have : (eIdx n m i).val = j.val := by simp [i]
            omega
      have h0A' : (∅ : Finset (Fin N)) ∈ A' := by
        have h0G : (∅ : Word n m) ∈ guards n m := by simp [guards]
        have : eX (∅ : Word n m) ∈ A' := Finset.mem_map.mpr ⟨∅, hGsubA h0G, rfl⟩
        simpa [eX] using this
      have hbA' : eX (blockI i) ∈ A' := by
        have hbG : blockI i ∈ guards n m := by
          simp only [guards, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        exact Finset.mem_map.mpr ⟨blockI i, hGsubA hbG, rfl⟩
      have h0mem : (∅ : Finset (Fin N)) ∈ A'.filter (fun u =>
          Disjoint u (Finset.univ.filter (fun k => color k = j)) ∧
          u ∪ Finset.univ.filter (fun k => color k = j) ∈ A') := by
        rw [Finset.mem_filter, hblk_eq, Finset.empty_union]
        exact ⟨h0A', Finset.disjoint_empty_left _, hbA'⟩
      have hle := Finset.single_le_sum
        (s := A'.filter (fun u =>
          Disjoint u (Finset.univ.filter (fun k => color k = j)) ∧
          u ∪ Finset.univ.filter (fun k => color k = j) ∈ A'))
        (f := fun u : Finset (Fin N) => min (w' u) (w' (u ∪ Finset.univ.filter (fun k => color k = j))))
        (fun _ _ => Nat.zero_le _) h0mem
      have hw0' : d + 1 ≤ w' ∅ := by
        have h0G : (∅ : Word n m) ∈ guards n m := by simp [guards]
        have hsym : eX.symm (∅ : Finset (Fin N)) = ∅ := by
          apply eX.injective; simp [eX]
        simpa [w', hsym] using hwG ∅ h0G
      have hwb' : d + 1 ≤ w' (eX (blockI i)) := by
        have hbG : blockI i ∈ guards n m := by
          simp only [guards, Finset.mem_union]
          exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
        simpa [w'] using hwG (blockI i) hbG
      have hmin : d < min (w' ∅) (w' (∅ ∪ Finset.univ.filter (fun k => color k = j))) := by
        rw [hblk_eq, Finset.empty_union]
        omega
      exact lt_of_lt_of_le hmin hle
    have hraw_ok : ∀ f ∈ targetE, ∀ g ∈ rawE,
        d < (A'.filter (fun u => valE f u ≠ valE g u)).sum w' := by
      intro f hf g hg
      have hf' : valE f ∈ need.image pre := by rw [hneed_img]; exact Finset.mem_image_of_mem valE hf
      have hg' : valE g ∈ raw.image pre := by rw [hraw_img]; exact Finset.mem_image_of_mem valE hg
      rcases Finset.mem_image.mp hf' with ⟨f0, hf0, hfeq⟩
      rcases Finset.mem_image.mp hg' with ⟨g0, hg0, hgeq⟩
      rw [hgap_eq f0 g0 f g hfeq hgeq]
      rcases heval_G.1 f0 hf0 g0 hg0 with ⟨x, hxG, hdiff⟩
      have hle := Finset.single_le_sum
        (s := Finset.univ.filter (fun x : Word n m => f0 x ≠ g0 x)) (f := w)
        (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdiff⟩)
      have hw := hwG x hxG
      exact lt_of_lt_of_le (by omega) hle
    have hHj_sum : ∀ (f0 g0 : Word n m → Bool) (j : Fin m),
        (∀ x ∈ guards n m, f0 x = g0 x) →
        (∀ v : Fin n, (f0 (dataOf H v) ≠ g0 (dataOf H v)) ↔ v ∈ H j) →
        (Finset.univ.filter (fun x : Word n m => f0 x ≠ g0 x)).sum w =
        (H j).sum (fun v => w (dataOf H v)) := by
      intro f0 g0 j hGeq hdata
      have h1 : (Finset.univ.filter (fun x : Word n m => f0 x ≠ g0 x)).sum w =
          ((H j).image (dataOf H)).sum w := by
        symm
        rw [← Finset.sum_subset (s₁ := (H j).image (dataOf H))
            (s₂ := Finset.univ.filter (fun x : Word n m => f0 x ≠ g0 x))]
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdata v).mpr hv⟩
        · intro x hx hnot
          rcases Finset.mem_filter.mp hx with ⟨_, hdiff⟩
          by_cases hxG : x ∈ guards n m
          · exact absurd (hGeq x hxG) hdiff
          · by_cases hxD : x ∈ Finset.univ.image (dataOf H)
            · rcases Finset.mem_image.mp hxD with ⟨v, _, rfl⟩
              have hv : v ∈ H j := (hdata v).mp hdiff
              exact absurd (Finset.mem_image_of_mem (dataOf H) hv) hnot
            · exact hw0 x (by simp [hxG, hxD])
      rw [h1, Finset.sum_image (fun v1 _ v2 _ h => dataOf_inj H h)]
    rw [hvalid_iff]
    constructor
    · rintro ⟨_, htgt, _⟩ j
      rcases heval_G.2.2 j with ⟨f0, hf0, g0, hg0, hne0, hGeq, hdata⟩
      have hf' : pre f0 ∈ targetE.image valE := by
        rw [← hneed_img]; exact Finset.mem_image_of_mem pre hf0
      have hg' : pre g0 ∈ targetE.image valE := by
        rw [← hneed_img]; exact Finset.mem_image_of_mem pre hg0
      rcases Finset.mem_image.mp hf' with ⟨f, hf, hfeq⟩
      rcases Finset.mem_image.mp hg' with ⟨g, hg, hgeq⟩
      have hne : f ≠ g := fun h => hne0 (pre.injective (by rw [← hfeq, ← hgeq, h]))
      have hlt := htgt f hf g hg hne
      rw [hgap_eq f0 g0 f g hfeq.symm hgeq.symm, hHj_sum f0 g0 j hGeq hdata] at hlt
      omega
    · intro hH
      refine ⟨hflips_ok, ?_, hraw_ok⟩
      intro f hf g hg hne
      have hf' : valE f ∈ need.image pre := by
        rw [hneed_img]; exact Finset.mem_image_of_mem valE hf
      have hg' : valE g ∈ need.image pre := by
        rw [hneed_img]; exact Finset.mem_image_of_mem valE hg
      rcases Finset.mem_image.mp hf' with ⟨f0, hf0, hfeq⟩
      rcases Finset.mem_image.mp hg' with ⟨g0, hg0, hgeq⟩
      have hne0 : f0 ≠ g0 := fun h => hne (hval_inj (by rw [← hfeq, ← hgeq, h]))
      rw [hgap_eq f0 g0 f g hfeq hgeq]
      rcases heval_G.2.1 f0 hf0 g0 hg0 hne0 with ⟨x, hxG, hdiff⟩ | ⟨j, hGeq, hdata⟩
      · have hle := Finset.single_le_sum
          (s := Finset.univ.filter (fun x : Word n m => f0 x ≠ g0 x)) (f := w)
          (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hdiff⟩)
        have hw := hwG x hxG
        exact lt_of_lt_of_le (by omega) hle
      · rw [hHj_sum f0 g0 j hGeq hdata]
        have := hH j
        omega

end PEqualNP.Outside.L_meta_60317

theorem PEqualNP.Outside.L_meta_60317 : (
∀ (n m : Nat) (H : Fin m → Finset (Fin n)), 0 < n → 0 < m →
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let I := Sum (Fin m × Bool) (Option (Fin n))
  let V := I × Bool
  let X := Finset V
  let bit := fun (v : V) (x : X) => decide (v ∈ x)
  let neg := fun (v : V) (x : X) => !(bit v x)
  let same := fun (j : I) (x : X) => bit (j,false) x == bit (j,true) x
  let raw : Finset (X → Bool) := {fun _ => false, fun _ => true} ∪
    Finset.univ.image bit ∪ Finset.univ.image same ∪ Finset.univ.image (fun j x => !(same j x))
  let need := Finset.univ.image neg ∪
    Finset.univ.image (fun j x => neg (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => bit (j,false) x && neg (j,true) x) ∪
    Finset.univ.image (fun j x => neg (j,false) x && bit (j,true) x)
  let fits := fun (A : Finset X) (S : Finset V) (g : Nat) =>
    let L := (raw ∪ S.image neg).toList
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ g ∧ ∀ target ∈ need, ∃ t < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun col => col x))).getD t false = target x
  let valid := fun (D : Nat) (w : X → Nat) =>
    ∀ loss : X → Nat, (∑ x, loss x) < D → ∀ (seeds : Finset V) (gates : Nat),
      (fits (Finset.univ.filter (fun x : X => loss x < w x)) seeds gates ↔
        fits Finset.univ seeds gates)
  ∃ (G : Finset X) (data : Fin n → X),
    G.card = 3*m+2*n+5 ∧ Function.Injective data ∧
    Disjoint G (Finset.univ.image data) ∧
    (∀ v (j : I), (j,false) ∈ data v ↔ (j,true) ∉ data v) ∧
    ∀ (D : Nat) (w : X → Nat), (∀ x ∈ G, D ≤ w x) →
      (∀ x, x ∉ G ∪ Finset.univ.image data → w x = 0) →
      (valid D w ↔ ∀ j : Fin m, D ≤ (H j).sum (fun v => w (data v)))) := by
  intro n m H hn hm
  dsimp only
  convert PEqualNP.Outside.L_meta_60317.main_proof n m H hn hm
