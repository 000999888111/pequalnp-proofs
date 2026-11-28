import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1651_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

lemma wires_step (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      Circuit.wires ⟨gs, 0⟩ x ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)] := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_append (gs1 gs2 : List Gate) (x : List Bool) :
    Circuit.wires ⟨gs1 ++ gs2, 0⟩ x = Circuit.wires ⟨gs2, 0⟩ (Circuit.wires ⟨gs1, 0⟩ x) := by
  simp [Circuit.wires, List.foldl_append]

lemma wires_length (C : Circuit) (x : List Bool) :
    (C.wires x).length = x.length + C.size := by
  rcases C with ⟨gs, out⟩
  change (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_step, List.length_append, List.length_singleton, ih, List.length_append, List.length_singleton]
    omega

lemma wires_getD_prefix (gs : List Gate) (g : Gate) (x : List Bool) {i : Nat}
    (hi : i < x.length + gs.length) :
    (Circuit.wires ⟨gs ++ [g], 0⟩ x).getD i false = (Circuit.wires ⟨gs, 0⟩ x).getD i false := by
  rw [wires_step]
  have hlen : (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := wires_length ⟨gs, 0⟩ x
  have hi' : i < (Circuit.wires ⟨gs, 0⟩ x).length := by omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi']

lemma wires_getD_input (C : Circuit) (x : List Bool) {i : Nat} (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := by
  rcases C with ⟨gs, out⟩
  change (Circuit.wires ⟨gs, 0⟩ x).getD i false = x.getD i false
  induction gs using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton gs g ih =>
    rw [wires_getD_prefix gs g x (by omega), ih]

lemma wires_getD_append_left (gs1 gs2 : List Gate) (x : List Bool) {i : Nat}
    (hi : i < x.length + gs1.length) :
    (Circuit.wires ⟨gs1 ++ gs2, 0⟩ x).getD i false = (Circuit.wires ⟨gs1, 0⟩ x).getD i false := by
  rw [wires_append]
  have hlen : (Circuit.wires ⟨gs1, 0⟩ x).length = x.length + gs1.length := wires_length ⟨gs1, 0⟩ x
  exact wires_getD_input ⟨gs2, 0⟩ (Circuit.wires ⟨gs1, 0⟩ x) (by omega)

lemma wires_getD_gate (C : Circuit) (x : List Bool) (hR : ReadsBack x.length C)
    {j : Nat} (hj : j < C.size) :
    (C.wires x).getD (x.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires x).getD i false) := by
  rcases C with ⟨gs, out⟩
  simp only [Circuit.size] at hj
  change (Circuit.wires ⟨gs, 0⟩ x).getD (x.length + j) false =
      (gateAt ⟨gs, 0⟩ j).op.eval ((gateAt ⟨gs, 0⟩ j).inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)
  have hR' : ReadsBack x.length ⟨gs, 0⟩ := hR
  clear hR
  induction gs using List.reverseRecOn with
  | nil => simp at hj
  | append_singleton gs g ih =>
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < gs.length
    · have hRgs : ReadsBack x.length ⟨gs, 0⟩ := by
        intro j' hj' i hi
        have h1 := hR' j' (by simp [Circuit.size] at hj' ⊢; omega) i
        have hgat : gateAt ⟨gs ++ [g], 0⟩ j' = gateAt ⟨gs, 0⟩ j' := by
          simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [Circuit.size] using hj')]
        rw [hgat] at h1
        exact h1 hi
      have hgat : gateAt ⟨gs ++ [g], 0⟩ j = gateAt ⟨gs, 0⟩ j := by
        simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [wires_getD_prefix gs g x (by omega), hgat, ih hlt hRgs]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hilt : i < x.length + j := hRgs j hlt i hi
      exact (wires_getD_prefix gs g x (by omega)).symm
    · have hjeq : j = gs.length := by omega
      subst hjeq
      have hgat : gateAt ⟨gs ++ [g], 0⟩ gs.length = g := by
        simp [gateAt, List.getD_eq_getElem?_getD]
      rw [hgat, wires_step]
      have hlen : (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := wires_length ⟨gs, 0⟩ x
      have hget : (Circuit.wires ⟨gs, 0⟩ x ++ [g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false)]).getD (x.length + gs.length) false =
          g.op.eval (g.inputs.map fun i => (Circuit.wires ⟨gs, 0⟩ x).getD i false) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq hlen), hlen]
      rw [hget]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hilt : i < x.length + gs.length := by
        have := hR' gs.length (by simp) i
        rw [hgat] at this
        exact this hi
      rw [← wires_step]
      exact (wires_getD_prefix gs g x hilt).symm

lemma fanInTwo_append {gs1 gs2 : List Gate}
    (h1 : FanInTwo ⟨gs1, 0⟩) (h2 : FanInTwo ⟨gs2, 0⟩) :
    FanInTwo ⟨gs1 ++ gs2, 0⟩ := by
  intro g hg
  rcases List.mem_append.mp hg with hg1 | hg2
  · exact h1 g hg1
  · exact h2 g hg2

lemma readsBack_append {w : Nat} {gs1 gs2 : List Gate}
    (h1 : ReadsBack w ⟨gs1, 0⟩) (h2 : ReadsBack (w + gs1.length) ⟨gs2, 0⟩) :
    ReadsBack w ⟨gs1 ++ gs2, 0⟩ := by
  intro j hj i hi
  simp only [Circuit.size, List.length_append] at hj
  by_cases hlt : j < gs1.length
  · have hgat : gateAt ⟨gs1 ++ gs2, 0⟩ j = gateAt ⟨gs1, 0⟩ j := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hgat] at hi
    exact h1 j hlt i hi
  · have hj2 : j - gs1.length < gs2.length := by omega
    have hgat : gateAt ⟨gs1 ++ gs2, 0⟩ j = gateAt ⟨gs2, 0⟩ (j - gs1.length) := by
      simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : gs1.length ≤ j)]
    rw [hgat] at hi
    have := h2 (j - gs1.length) hj2 i hi
    omega

def chainOp (op : GateOp) (start acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: ws =>
    let res := chainOp op (start + 1) start ws
    (⟨op, [acc, w]⟩ :: res.1, res.2)

lemma chainOp_size (op : GateOp) (start acc : Nat) (ws : List Nat) :
    (chainOp op start acc ws).1.length = ws.length := by
  induction ws generalizing start acc with
  | nil => rfl
  | cons w ws ih => simp [chainOp, ih]

lemma chainOp_fanInTwo (op : GateOp) (hop : op = .and ∨ op = .or) (start acc : Nat) (ws : List Nat) :
    FanInTwo ⟨(chainOp op start acc ws).1, 0⟩ := by
  induction ws generalizing start acc with
  | nil => intro g hg; simp [chainOp] at hg
  | cons w ws ih =>
    intro g hg
    simp only [chainOp, List.mem_cons] at hg
    rcases hg with rfl | hg'
    · refine ⟨?_, by simp⟩
      rcases hop with rfl | rfl <;> simp
    · exact ih (start + 1) start g hg'

lemma chainOp_readsBack (op : GateOp) (start acc : Nat) (ws : List Nat)
    (hacc : acc < start) (hws : ∀ w ∈ ws, w < start) :
    ReadsBack start ⟨(chainOp op start acc ws).1, 0⟩ := by
  induction ws generalizing start acc with
  | nil => intro j hj; simp [chainOp] at hj
  | cons w ws ih =>
    intro j hj i hi
    cases j with
    | zero =>
      simp only [gateAt, chainOp, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · simpa using hacc
      · simpa using hws i List.mem_cons_self
    | succ j' =>
      have hih := ih (start + 1) start (by omega) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega)
      have hj' : j' < (chainOp op (start + 1) start ws).1.length := by
        simp only [chainOp, List.length_cons] at hj; omega
      have hgat : gateAt ⟨(chainOp op start acc (w :: ws)).1, 0⟩ (j' + 1) =
          gateAt ⟨(chainOp op (start + 1) start ws).1, 0⟩ j' := by
        simp [gateAt, chainOp]
      rw [hgat] at hi
      have h1 := hih j' hj' i hi
      omega

lemma chainOp_out_lt (op : GateOp) (start acc : Nat) (ws : List Nat) (hacc : acc < start) :
    (chainOp op start acc ws).2 < start + ws.length := by
  induction ws generalizing start acc with
  | nil => simpa [chainOp] using hacc
  | cons w ws ih =>
    have := ih (start + 1) start (by omega)
    simp only [chainOp, List.length_cons]
    omega

lemma chainOp_eval_and (xs : List Bool) (acc : Nat) (ws : List Nat)
    (hacc : acc < xs.length) (hws : ∀ w ∈ ws, w < xs.length) :
    (Circuit.wires ⟨(chainOp .and xs.length acc ws).1, 0⟩ xs).getD (chainOp .and xs.length acc ws).2 false =
      (xs.getD acc false && ws.all (fun w => xs.getD w false)) := by
  induction ws generalizing xs acc with
  | nil => simp [chainOp, Circuit.wires]
  | cons w ws ih =>
    let xs1 := xs ++ [xs.getD acc false && xs.getD w false]
    have hlen1 : xs1.length = xs.length + 1 := by simp [xs1]
    have hfold : Circuit.wires ⟨(chainOp .and xs.length acc (w :: ws)).1, 0⟩ xs =
        Circuit.wires ⟨(chainOp .and xs1.length xs.length ws).1, 0⟩ xs1 := by
      simp only [chainOp, Circuit.wires, List.foldl_cons, GateOp.eval, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, id_eq, Bool.and_true, hlen1]
      rfl
    have hres_eq : (chainOp .and xs.length acc (w :: ws)).2 = (chainOp .and xs1.length xs.length ws).2 := by
      simp [chainOp, hlen1]
    rw [hfold, hres_eq]
    have hih := ih xs1 xs.length (by simp [xs1]) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); simp [xs1]; omega)
    rw [hih]
    have hget_last : xs1.getD xs.length false = (xs.getD acc false && xs.getD w false) := by
      simp [xs1, List.getD_eq_getElem?_getD]
    have hget_ws : ws.all (fun u => xs1.getD u false) = ws.all (fun u => xs.getD u false) := by
      rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
      constructor <;> intro h u hu
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h u hu
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h u hu
    rw [hget_last, hget_ws, List.all_cons, Bool.and_assoc]

lemma chainOp_eval_or (xs : List Bool) (acc : Nat) (ws : List Nat)
    (hacc : acc < xs.length) (hws : ∀ w ∈ ws, w < xs.length) :
    (Circuit.wires ⟨(chainOp .or xs.length acc ws).1, 0⟩ xs).getD (chainOp .or xs.length acc ws).2 false =
      (xs.getD acc false || ws.any (fun w => xs.getD w false)) := by
  induction ws generalizing xs acc with
  | nil => simp [chainOp, Circuit.wires]
  | cons w ws ih =>
    let xs1 := xs ++ [xs.getD acc false || xs.getD w false]
    have hlen1 : xs1.length = xs.length + 1 := by simp [xs1]
    have hfold : Circuit.wires ⟨(chainOp .or xs.length acc (w :: ws)).1, 0⟩ xs =
        Circuit.wires ⟨(chainOp .or xs1.length xs.length ws).1, 0⟩ xs1 := by
      simp only [chainOp, Circuit.wires, List.foldl_cons, GateOp.eval, List.map_cons, List.map_nil,
        List.any_cons, List.any_nil, id_eq, Bool.or_false, hlen1]
      rfl
    have hres_eq : (chainOp .or xs.length acc (w :: ws)).2 = (chainOp .or xs1.length xs.length ws).2 := by
      simp [chainOp, hlen1]
    rw [hfold, hres_eq]
    have hih := ih xs1 xs.length (by simp [xs1]) (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); simp [xs1]; omega)
    rw [hih]
    have hget_last : xs1.getD xs.length false = (xs.getD acc false || xs.getD w false) := by
      simp [xs1, List.getD_eq_getElem?_getD]
    have hget_ws : ws.any (fun u => xs1.getD u false) = ws.any (fun u => xs.getD u false) := by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
      constructor <;> rintro ⟨u, hu, h⟩ <;> refine ⟨u, hu, ?_⟩
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h
      · have hult : u < xs.length := hws u (List.mem_cons_of_mem _ hu)
        simpa [xs1, List.getD_eq_getElem?_getD, List.getElem?_append_left hult] using h
    rw [hget_last, hget_ws, List.any_cons, Bool.or_assoc]

def mkVal (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * mkVal (fun i => f (i + 1)) m + if f 0 then 1 else 0

lemma mkVal_lt (f : Nat → Bool) (m : Nat) : mkVal f m < 2 ^ m := by
  induction m generalizing f with
  | zero => simp [mkVal]
  | succ m ih =>
    have := ih (fun i => f (i + 1))
    simp only [mkVal, pow_succ]
    split_ifs <;> omega

lemma mkVal_testBit (f : Nat → Bool) (m j : Nat) :
    (mkVal f m).testBit j = if j < m then f j else false := by
  induction m generalizing f j with
  | zero => simp [mkVal]
  | succ m ih =>
    cases j with
    | zero =>
      simp only [mkVal, Nat.testBit_zero, Nat.zero_lt_succ, ↓reduceIte]
      cases f 0 <;> simp
    | succ j' =>
      simp only [mkVal, Nat.testBit_succ]
      have hdiv : (2 * mkVal (fun i => f (i + 1)) m + if f 0 then 1 else 0) / 2 =
          mkVal (fun i => f (i + 1)) m := by
        split_ifs <;> omega
      rw [hdiv, ih (fun i => f (i + 1)) j']
      by_cases h : j' < m
      · have h' : j' + 1 < m + 1 := by omega
        simp [h, h']
      · have h' : ¬ (j' + 1 < m + 1) := by omega
        simp [h, h']

lemma essential_card_le_size_add_one (w : Nat) (C : Circuit) (hF : FanInTwo C) (hR : ReadsBack w C)
    (out : Fin (w + C.size)) (S : Finset (Fin w))
    (hEss : ∀ j ∈ S, ∃ x y : List Bool, x.length = w ∧ y.length = w ∧
      (∀ i < w, i ≠ j.val → x.getD i false = y.getD i false) ∧
      (C.wires x).getD out.val false ≠ (C.wires y).getD out.val false) :
    S.card ≤ C.size + 1 := by
  classical
  let Step : Fin (w + C.size) → Fin (w + C.size) → Prop := fun u v =>
    ∃ j : Fin C.size, v.val = w + j.val ∧ u.val ∈ (gateAt C j.val).inputs
  let Cone : Finset (Fin (w + C.size)) := Finset.univ.filter (fun u => Relation.ReflTransGen Step u out)
  let I : Finset (Fin (w + C.size)) := Cone.filter (fun u => u.val < w)
  let G : Finset (Fin (w + C.size)) := Cone.filter (fun u => ¬ u.val < w)
  have hCone_split : I.card + G.card = Cone.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1; ext u; simp only [I, G, Finset.mem_union, Finset.mem_filter]; tauto
  have hG_le : G.card ≤ C.size := by
    by_cases hsz : C.size = 0
    · have hGe : G = ∅ := by
        ext u; simp only [G, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _; omega
      rw [hGe]; simp
    · let fG : Fin (w + C.size) → Fin C.size := fun u =>
        if h : w ≤ u.val then ⟨u.val - w, by omega⟩ else ⟨0, by omega⟩
      have hinj : Set.InjOn fG (G : Set (Fin (w + C.size))) := by
        intro u hu v hv heq
        have huw : w ≤ u.val := by have := (Finset.mem_filter.mp hu).2; omega
        have hvw : w ≤ v.val := by have := (Finset.mem_filter.mp hv).2; omega
        simp only [fG, dif_pos huw, dif_pos hvw] at heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        exact Fin.ext (by omega)
      calc G.card = (G.image fG).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin C.size)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = C.size := by simp
  have hout_mem : out ∈ Cone := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hCone_er_le : (Cone.erase out).card ≤ 2 * G.card := by
    have hsub : (Cone.erase out).image Fin.val ⊆ G.biUnion (fun v => (gateAt C (v.val - w)).inputs.toFinset) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hune, huC⟩ := Finset.mem_erase.mp hu
      have hreach : Relation.ReflTransGen Step u out := (Finset.mem_filter.mp huC).2
      rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨v, hStep, hvReach⟩
      · exact absurd rfl hune
      · obtain ⟨j, hvj, huj⟩ := hStep
        have hvG : v ∈ G := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvReach⟩, by omega⟩
        refine Finset.mem_biUnion.mpr ⟨v, hvG, ?_⟩
        have hsub_eq : v.val - w = j.val := by omega
        rw [hsub_eq, List.mem_toFinset]
        exact huj
    have hinj : Function.Injective (Fin.val : Fin (w + C.size) → Nat) := Fin.val_injective
    calc (Cone.erase out).card = ((Cone.erase out).image Fin.val).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (G.biUnion (fun v => (gateAt C (v.val - w)).inputs.toFinset)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ G, ((gateAt C (v.val - w)).inputs.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ G, 2 := by
        apply Finset.sum_le_sum
        intro v hv
        have hvw : w ≤ v.val := by have := (Finset.mem_filter.mp hv).2; omega
        have hjlt : v.val - w < C.size := by omega
        have hgmem : gateAt C (v.val - w) ∈ C.gates := by
          simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          exact List.getElem_mem hjlt
        have hlen := (hF _ hgmem).2
        exact le_trans (List.toFinset_card_le _) hlen
      _ = 2 * G.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hI_le : I.card ≤ C.size + 1 := by
    have her := Finset.card_erase_add_one hout_mem
    omega
  have hCone_agree : ∀ (x y : List Bool), x.length = w → y.length = w →
      (∀ u ∈ I, x.getD u.val false = y.getD u.val false) →
      ∀ (v : Nat) (hv : v < w + C.size), ⟨v, hv⟩ ∈ Cone →
        (C.wires x).getD v false = (C.wires y).getD v false := by
    intro x y hx hy hagree v
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro hv hvC
      by_cases hlt : v < w
      · rw [wires_getD_input C x (by omega), wires_getD_input C y (by omega)]
        exact hagree ⟨v, hv⟩ (Finset.mem_filter.mpr ⟨hvC, hlt⟩)
      · let j : Fin C.size := ⟨v - w, by omega⟩
        have hveq : v = w + j.val := by dsimp [j]; omega
        rw [hveq]
        have hx' := wires_getD_gate C x (hx ▸ hR) j.isLt
        have hy' := wires_getD_gate C y (hy ▸ hR) j.isLt
        rw [hx] at hx'
        rw [hy] at hy'
        rw [hx', hy']
        congr 1
        apply List.map_congr_left
        intro u hu
        have hult : u < w + j.val := hR j.val j.isLt u hu
        have huStep : Step ⟨u, by omega⟩ ⟨v, hv⟩ := ⟨j, hveq, hu⟩
        have huC : ⟨u, by omega⟩ ∈ Cone :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.head huStep (Finset.mem_filter.mp hvC).2⟩
        exact ih u (by omega) (by omega) huC
  let emb : Fin w → Fin (w + C.size) := fun j => ⟨j.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hS_sub : S.image emb ⊆ I := by
    intro u hu
    obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hu
    by_contra hnotI
    obtain ⟨x, y, hx, hy, hdiff, hne⟩ := hEss j hjS
    apply hne
    apply hCone_agree x y hx hy _ out.val out.isLt hout_mem
    intro u' hu'
    have hu'w : u'.val < w := (Finset.mem_filter.mp hu').2
    have hu'ne : u'.val ≠ j.val := by
      intro heq
      apply hnotI
      have : emb j = u' := Fin.ext heq.symm
      rwa [this]
    exact hdiff u'.val hu'w hu'ne
  calc S.card = (S.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
    _ ≤ I.card := Finset.card_le_card hS_sub
    _ ≤ C.size + 1 := hI_le

def coreFn {k : Nat} (d : Nat) (a : Fin k) : Bool :=
  decide (∀ j : Fin d, a.val.testBit j.val = true)

def pairOrFn {k : Nat} (d r : Nat) (p : Equiv.Perm (Fin r)) (a : Fin k) : Bool :=
  decide (∃ i : Fin r, a.val.testBit (d + 1 + i.val) = true ∧ a.val.testBit (d + 1 + r + (p i).val) = true)

def leftFn {k : Nat} (d r : Nat) (p : Equiv.Perm (Fin r)) (a : Fin k) : Bool :=
  coreFn d a && pairOrFn d r p a

def rightFn {k : Nat} (d r : Nat) (p : Equiv.Perm (Fin r)) (a : Fin k) : Bool :=
  (coreFn d a && a.val.testBit d) && pairOrFn d r p a

def rawInput {k : Nat} (t : Nat) (a : Fin k) : List Bool :=
  List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false, true]

lemma rawInput_length {k : Nat} (t : Nat) (a : Fin k) : (rawInput t a).length = t + 2 := by
  simp [rawInput]

lemma rawInput_getD_lt {k : Nat} (t : Nat) (a : Fin k) {j : Nat} (hj : j < t) :
    (rawInput t a).getD j false = a.val.testBit j := by
  have h1 : j < (List.ofFn (fun j : Fin t => a.val.testBit j.val)).length := by simp [hj]
  simp [rawInput, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, List.getElem?_ofFn, dif_pos hj]

lemma buildCore (start d : Nat) (hd : 2 ≤ d) (hstart : d ≤ start) :
    ∃ (gs : List Gate) (out : Nat),
      gs.length = d - 1 ∧
      FanInTwo ⟨gs, 0⟩ ∧
      ReadsBack start ⟨gs, 0⟩ ∧
      out < start + gs.length ∧
      ∀ (k t : Nat) (ht : d ≤ t) (hst : t + 2 ≤ start) (xs : List Bool) (a : Fin k),
        xs.length = start →
        (∀ j < t, xs.getD j false = a.val.testBit j) →
        (Circuit.wires ⟨gs, 0⟩ xs).getD out false = coreFn d a := by
  let ws : List Nat := List.ofFn (fun i : Fin (d - 1) => 1 + i.val)
  let res := chainOp .and start 0 ws
  refine ⟨res.1, res.2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [res, chainOp_size, ws]
  · exact chainOp_fanInTwo .and (Or.inl rfl) start 0 ws
  · refine chainOp_readsBack .and start 0 ws (by omega) ?_
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    omega
  · rw [chainOp_size]
    exact chainOp_out_lt .and start 0 ws (by omega)
  · intro k t ht hst xs a hxs hbits
    have h0 : 0 < xs.length := by omega
    have hws : ∀ w ∈ ws, w < xs.length := by
      intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      omega
    have hev := chainOp_eval_and xs 0 ws h0 hws
    rw [hxs] at hev
    change (Circuit.wires ⟨(chainOp .and start 0 ws).1, 0⟩ xs).getD (chainOp .and start 0 ws).2 false = coreFn d a
    rw [hev, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.all_eq_true, ws, List.mem_ofFn, coreFn, decide_eq_true_eq]
    constructor
    · rintro ⟨h0t, hall⟩ j
      cases hj : j.val with
      | zero => rw [← hbits 0 (by omega)]; exact h0t
      | succ j' =>
        have hlt : j' < d - 1 := by omega
        have := hall (1 + j') ⟨⟨j', hlt⟩, rfl⟩
        rw [hbits (1 + j') (by omega)] at this
        simpa [Nat.add_comm] using this
    · intro hall
      refine ⟨by rw [hbits 0 (by omega)]; exact hall ⟨0, by omega⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      rw [hbits (1 + i.val) (by omega)]
      exact hall ⟨1 + i.val, by omega⟩

lemma buildPairOr (start d r : Nat) (hr : 1 ≤ r) (p : Equiv.Perm (Fin r)) (hstart : d + 1 + 2 * r ≤ start) :
    ∃ (gs : List Gate) (out : Nat),
      gs.length = 2 * r - 1 ∧
      FanInTwo ⟨gs, 0⟩ ∧
      ReadsBack start ⟨gs, 0⟩ ∧
      out < start + gs.length ∧
      ∀ (k t : Nat) (ht : d + 1 + 2 * r ≤ t) (hst : t + 2 ≤ start) (xs : List Bool) (a : Fin k),
        xs.length = start →
        (∀ j < t, xs.getD j false = a.val.testBit j) →
        (Circuit.wires ⟨gs, 0⟩ xs).getD out false = pairOrFn d r p a := by
  let gs1 : List Gate := List.ofFn (fun i : Fin r => ⟨GateOp.and, [d + 1 + i.val, d + 1 + r + (p i).val]⟩)
  let ws : List Nat := List.ofFn (fun i : Fin (r - 1) => start + 1 + i.val)
  let res2 := chainOp .or (start + r) start ws
  have hlen1 : gs1.length = r := by simp [gs1]
  have hlen2 : res2.1.length = r - 1 := by simp [res2, chainOp_size, ws]
  have hF1 : FanInTwo ⟨gs1, 0⟩ := by
    intro g hg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    exact ⟨by simp, by simp⟩
  have hR1 : ReadsBack start ⟨gs1, 0⟩ := by
    intro j hj i hi
    have hjr : j < r := by simpa [Circuit.size, hlen1] using hj
    have hgat : gateAt ⟨gs1, 0⟩ j = ⟨GateOp.and, [d + 1 + j, d + 1 + r + (p ⟨j, hjr⟩).val]⟩ := by
      simp [gateAt, gs1, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hjr]
    rw [hgat] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> omega
  have hF2 : FanInTwo ⟨res2.1, 0⟩ := chainOp_fanInTwo .or (Or.inr rfl) (start + r) start ws
  have hR2 : ReadsBack (start + gs1.length) ⟨res2.1, 0⟩ := by
    rw [hlen1]
    refine chainOp_readsBack .or (start + r) start ws (by omega) ?_
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    omega
  refine ⟨gs1 ++ res2.1, res2.2, by simp [hlen1, hlen2]; omega, fanInTwo_append hF1 hF2,
    readsBack_append hR1 hR2, ?_, ?_⟩
  · have hout := chainOp_out_lt .or (start + r) start ws (by omega)
    simp only [List.length_append, hlen1, hlen2]
    dsimp only [res2]
    have hwslen : ws.length = r - 1 := by simp [ws]
    omega
  · intro k t ht hst xs a hxs hbits
    rw [wires_append]
    let xs1 := Circuit.wires ⟨gs1, 0⟩ xs
    have hxs1_len : xs1.length = start + r := by
      rw [wires_length ⟨gs1, 0⟩ xs, hxs]; simp [Circuit.size, hlen1]
    have hpair_at : ∀ i : Fin r, xs1.getD (start + i.val) false =
        (a.val.testBit (d + 1 + i.val) && a.val.testBit (d + 1 + r + (p i).val)) := by
      intro i
      have hi1 : i.val < ({ gates := gs1, output := 0 } : Circuit).size := by simp [Circuit.size, hlen1]
      have hg := wires_getD_gate ⟨gs1, 0⟩ xs (hxs ▸ hR1) hi1
      rw [hxs] at hg
      dsimp only [xs1]
      rw [hg]
      have hgat : gateAt ⟨gs1, 0⟩ i.val = ⟨GateOp.and, [d + 1 + i.val, d + 1 + r + (p i).val]⟩ := by
        simp [gateAt, gs1, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt]
      rw [hgat]
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [wires_getD_input ⟨gs1, 0⟩ xs (by omega), wires_getD_input ⟨gs1, 0⟩ xs (by omega),
        hbits (d + 1 + i.val) (by omega), hbits (d + 1 + r + (p i).val) (by omega)]
    have hev := chainOp_eval_or xs1 start ws (by omega) (by
      intro w hw; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw; omega)
    rw [hxs1_len] at hev
    change (Circuit.wires ⟨(chainOp .or (start + r) start ws).1, 0⟩ xs1).getD (chainOp .or (start + r) start ws).2 false = pairOrFn d r p a
    rw [hev, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, ws, List.mem_ofFn, pairOrFn, decide_eq_true_eq]
    constructor
    · rintro (h0 | ⟨_, ⟨i, rfl⟩, hi⟩)
      · have h0' := hpair_at ⟨0, by omega⟩
        simp only [Nat.add_zero] at h0'
        rw [h0', Bool.and_eq_true] at h0
        exact ⟨⟨0, by omega⟩, h0⟩
      · have hi' := hpair_at ⟨1 + i.val, by omega⟩
        have hadd : start + (1 + i.val) = start + 1 + i.val := by omega
        rw [hadd] at hi'
        rw [hi', Bool.and_eq_true] at hi
        exact ⟨⟨1 + i.val, by omega⟩, hi⟩
    · rintro ⟨i, hi1, hi2⟩
      cases hi : i.val with
      | zero =>
        left
        have h0' := hpair_at ⟨0, by omega⟩
        simp only [Nat.add_zero] at h0'
        have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [← hieq] at h0'
        rw [h0', Bool.and_eq_true]
        rw [hi, Nat.add_zero] at hi1
        exact ⟨hi1, hi2⟩
      | succ i' =>
        right
        have hlt : i' < r - 1 := by omega
        refine ⟨start + 1 + i', ⟨⟨i', hlt⟩, rfl⟩, ?_⟩
        have hi' := hpair_at ⟨1 + i', by omega⟩
        have hadd : start + (1 + i') = start + 1 + i' := by omega
        rw [hadd] at hi'
        have hieq : i = ⟨1 + i', by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [← hieq] at hi'
        rw [hi', Bool.and_eq_true]
        exact ⟨hi1, hi2⟩

lemma main_thm (k t d r : Nat) (hd : 2 ≤ d) (hr : 1 ≤ r) (ht : d + 2 * r + 2 ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) (hbound : d + 4 * r ≤ 3 * k / (2 * t)) :
    let legal := fun C : Circuit => FanInTwo C ∧ ReadsBack (t + 2) C
    let price := fun f : Fin k → Bool => sInf {v : Nat |
      ∃ C : Circuit, legal C ∧ C.size = v ∧
        ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = f a}
    Function.Injective (leftFn (k := k) d r) ∧ Function.Injective (rightFn (k := k) d r) ∧
    (∀ p q, leftFn (k := k) d r p ≠ rightFn (k := k) d r q) ∧
    (∀ p, price (leftFn d r p) = d + 2 * r - 1 ∧ price (rightFn d r p) = d + 2 * r) ∧
    ∀ p q, ∃ C : Circuit,
      legal C ∧ C.size ≤ 3 * k / (2 * t) ∧ C.size + (d - 1) ≤ price (leftFn d r p) + price (rightFn d r q) ∧
      ∃ i j : Fin (t + 2 + C.size), ∀ a : Fin k,
        (C.wires (rawInput t a)).getD i.val false = leftFn d r p a ∧
        (C.wires (rawInput t a)).getD j.val false = rightFn d r q a := by
  dsimp only
  have mkA : ∀ f : Nat → Bool, ∃ a : Fin k, ∀ j < t - 1, a.val.testBit j = f j := by
    intro f
    refine ⟨⟨mkVal f (t - 1), lt_trans (mkVal_lt f (t - 1)) hk1⟩, fun j hj => ?_⟩
    simp [mkVal_testBit, hj]
  have hInjLeft : Function.Injective (leftFn (k := k) d r) := by
    intro p q hpq
    by_contra hne
    have hex : ∃ i : Fin r, p i ≠ q i := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    obtain ⟨i0, hi0⟩ := hex
    let f : Nat → Bool := fun j => decide (j < d ∨ j = d + 1 + i0.val ∨ j = d + 1 + r + (p i0).val)
    obtain ⟨a, ha⟩ := mkA f
    have hcore : coreFn d a = true := by
      simp only [coreFn, decide_eq_true_eq]
      intro j; rw [ha j.val (by omega)]; simp [f, j.isLt]
    have hp : pairOrFn d r p a = true := by
      simp only [pairOrFn, decide_eq_true_eq]
      refine ⟨i0, ?_, ?_⟩
      · rw [ha (d + 1 + i0.val) (by omega)]; simp [f]
      · rw [ha (d + 1 + r + (p i0).val) (by omega)]; simp [f]
    have hq : pairOrFn d r q a = false := by
      simp only [pairOrFn, decide_eq_false_iff_not]; push Not
      intro i h1 h2
      rw [ha (d + 1 + i.val) (by omega)] at h1
      rw [ha (d + 1 + r + (q i).val) (by omega)] at h2
      simp only [f, decide_eq_true_eq] at h1 h2
      have hi_eq : i = i0 := Fin.ext (by omega)
      subst hi_eq
      have hqi : q i = p i := Fin.ext (by omega)
      exact hi0 hqi.symm
    have hEq := congrFun hpq a
    simp only [leftFn, hcore, hp, hq, Bool.true_and] at hEq
    exact Bool.noConfusion hEq
  have hInjRight : Function.Injective (rightFn (k := k) d r) := by
    intro p q hpq
    by_contra hne
    have hex : ∃ i : Fin r, p i ≠ q i := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    obtain ⟨i0, hi0⟩ := hex
    let f : Nat → Bool := fun j => decide (j ≤ d ∨ j = d + 1 + i0.val ∨ j = d + 1 + r + (p i0).val)
    obtain ⟨a, ha⟩ := mkA f
    have hcore : coreFn d a = true := by
      simp only [coreFn, decide_eq_true_eq]
      intro j; rw [ha j.val (by omega)]; simp [f, Nat.le_of_lt j.isLt]
    have hd_bit : a.val.testBit d = true := by rw [ha d (by omega)]; simp [f]
    have hp : pairOrFn d r p a = true := by
      simp only [pairOrFn, decide_eq_true_eq]
      refine ⟨i0, ?_, ?_⟩
      · rw [ha (d + 1 + i0.val) (by omega)]; simp [f]
      · rw [ha (d + 1 + r + (p i0).val) (by omega)]; simp [f]
    have hq : pairOrFn d r q a = false := by
      simp only [pairOrFn, decide_eq_false_iff_not]; push Not
      intro i h1 h2
      rw [ha (d + 1 + i.val) (by omega)] at h1
      rw [ha (d + 1 + r + (q i).val) (by omega)] at h2
      simp only [f, decide_eq_true_eq] at h1 h2
      have hi_eq : i = i0 := Fin.ext (by omega)
      subst hi_eq
      have hqi : q i = p i := Fin.ext (by omega)
      exact hi0 hqi.symm
    have hEq := congrFun hpq a
    simp only [rightFn, hcore, hd_bit, hp, hq, Bool.true_and] at hEq
    exact Bool.noConfusion hEq
  have hDisj : ∀ p q, leftFn (k := k) d r p ≠ rightFn (k := k) d r q := by
    intro p q hpq
    let i0 : Fin r := ⟨0, by omega⟩
    let f : Nat → Bool := fun j => decide (j < d ∨ j = d + 1 + i0.val ∨ j = d + 1 + r + (p i0).val)
    obtain ⟨a, ha⟩ := mkA f
    have hcore : coreFn d a = true := by
      simp only [coreFn, decide_eq_true_eq]
      intro j; rw [ha j.val (by omega)]; simp [f, j.isLt]
    have hd_bit : a.val.testBit d = false := by rw [ha d (by omega)]; simp [f]; omega
    have hp : pairOrFn d r p a = true := by
      simp only [pairOrFn, decide_eq_true_eq]
      refine ⟨i0, ?_, ?_⟩
      · rw [ha (d + 1 + i0.val) (by omega)]; simp [f]
      · rw [ha (d + 1 + r + (p i0).val) (by omega)]; simp [f]
    have hEq := congrFun hpq a
    simp only [leftFn, rightFn, hcore, hd_bit, hp, Bool.true_and, Bool.and_false, Bool.false_and] at hEq
    exact Bool.noConfusion hEq
  have hPairFlip : ∀ (f1 f2 : Nat → Bool) (j0 : Nat), j0 < t - 1 →
      (∀ j < t - 1, j ≠ j0 → f1 j = f2 j) →
      ∃ a1 a2 : Fin k, (∀ j < t - 1, a1.val.testBit j = f1 j) ∧
        (∀ j < t - 1, a2.val.testBit j = f2 j) ∧
        ∀ i < t + 2, i ≠ j0 → (rawInput t a1).getD i false = (rawInput t a2).getD i false := by
    intro f1 f2 j0 hj0 hdiff
    let a1 : Fin k := ⟨mkVal f1 (t - 1), lt_trans (mkVal_lt f1 (t - 1)) hk1⟩
    let a2 : Fin k := ⟨mkVal f2 (t - 1), lt_trans (mkVal_lt f2 (t - 1)) hk1⟩
    refine ⟨a1, a2, fun j hj => by simp [a1, mkVal_testBit, hj], fun j hj => by simp [a2, mkVal_testBit, hj], ?_⟩
    intro i hi hne
    by_cases hit : i < t
    · rw [rawInput_getD_lt t a1 hit, rawInput_getD_lt t a2 hit]
      by_cases hi1 : i < t - 1
      · simp [a1, a2, mkVal_testBit, hi1, hdiff i hi1 hne]
      · simp [a1, a2, mkVal_testBit, hi1]
    · have : i = t ∨ i = t + 1 := by omega
      rcases this with rfl | rfl <;> simp [rawInput, List.getD_eq_getElem?_getD]
  have hLeftLB : ∀ p (C : Circuit), FanInTwo C → ReadsBack (t + 2) C →
      ∀ w : Fin (t + 2 + C.size), (∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = leftFn d r p a) →
      d + 2 * r - 1 ≤ C.size := by
    intro p C hF hR w hEval
    let S : Finset (Fin (t + 2)) := Finset.univ.filter (fun j : Fin (t + 2) => j.val < d ∨ (d + 1 ≤ j.val ∧ j.val < d + 1 + 2 * r))
    have hScard : S.card = d + 2 * r := by
      let S1 : Finset (Fin (t + 2)) := (Finset.univ : Finset (Fin d)).image (fun i => ⟨i.val, by omega⟩)
      let S2 : Finset (Fin (t + 2)) := (Finset.univ : Finset (Fin (2 * r))).image (fun i => ⟨d + 1 + i.val, by omega⟩)
      have hSeq : S = S1 ∪ S2 := by
        ext j; simp only [S, S1, S2, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (h1 | ⟨h1, h2⟩)
          · exact Or.inl ⟨⟨j.val, h1⟩, Fin.ext rfl⟩
          · exact Or.inr ⟨⟨j.val - (d + 1), by omega⟩, Fin.ext (by dsimp only; omega)⟩
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · exact Or.inl i.isLt
          · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hj1
        obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp hj2
        have := congrArg Fin.val heq; dsimp only at this; omega
      rw [hSeq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    have hEss : ∀ j ∈ S, ∃ x y : List Bool, x.length = t + 2 ∧ y.length = t + 2 ∧
        (∀ i < t + 2, i ≠ j.val → x.getD i false = y.getD i false) ∧
        (C.wires x).getD w.val false ≠ (C.wires y).getD w.val false := by
      intro j hj
      have hjprop := (Finset.mem_filter.mp hj).2
      rcases hjprop with hjd | ⟨hj1, hj2⟩
      · let i0 : Fin r := ⟨0, by omega⟩
        let f1 : Nat → Bool := fun u => decide (u < d ∨ u = d + 1 + i0.val ∨ u = d + 1 + r + (p i0).val)
        let f2 : Nat → Bool := fun u => if u = j.val then false else f1 u
        obtain ⟨a1, a2, ha1, ha2, hdiff⟩ := hPairFlip f1 f2 j.val (by omega) (fun u _ hne => by simp [f2, hne])
        refine ⟨rawInput t a1, rawInput t a2, rawInput_length t a1, rawInput_length t a2, hdiff, ?_⟩
        rw [hEval a1, hEval a2]
        have h1 : leftFn d r p a1 = true := by
          simp only [leftFn, coreFn, pairOrFn, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨fun u => by rw [ha1 u.val (by omega)]; simp [f1, u.isLt],
            ⟨i0, by rw [ha1 _ (by omega)]; simp [f1], by rw [ha1 _ (by omega)]; simp [f1]⟩⟩
        have h2 : leftFn d r p a2 = false := by
          have hc : coreFn d a2 = false := by
            simp only [coreFn, decide_eq_false_iff_not]; push Not
            exact ⟨⟨j.val, hjd⟩, by rw [ha2 j.val (by omega)]; simp [f2]⟩
          simp [leftFn, hc]
        rw [h1, h2]; decide
      · by_cases hbank : j.val < d + 1 + r
        · let i0 : Fin r := ⟨j.val - (d + 1), by omega⟩
          let f1 : Nat → Bool := fun u => decide (u < d ∨ u = d + 1 + i0.val ∨ u = d + 1 + r + (p i0).val)
          let f2 : Nat → Bool := fun u => if u = j.val then false else f1 u
          obtain ⟨a1, a2, ha1, ha2, hdiff⟩ := hPairFlip f1 f2 j.val (by omega) (fun u _ hne => by simp [f2, hne])
          refine ⟨rawInput t a1, rawInput t a2, rawInput_length t a1, rawInput_length t a2, hdiff, ?_⟩
          rw [hEval a1, hEval a2]
          have h1 : leftFn d r p a1 = true := by
            simp only [leftFn, coreFn, pairOrFn, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨fun u => by rw [ha1 u.val (by omega)]; simp [f1, u.isLt],
              ⟨i0, by rw [ha1 _ (by omega)]; simp [f1], by rw [ha1 _ (by omega)]; simp [f1]⟩⟩
          have h2 : leftFn d r p a2 = false := by
            have hp : pairOrFn d r p a2 = false := by
              simp only [pairOrFn, decide_eq_false_iff_not]; push Not
              intro i hbi _
              rw [ha2 (d + 1 + i.val) (by omega)] at hbi
              simp only [f2, f1] at hbi
              by_cases hjeq : d + 1 + i.val = j.val
              · simp [hjeq] at hbi
              · simp only [hjeq, ↓reduceIte, decide_eq_true_eq] at hbi
                dsimp only [i0] at hbi; omega
            simp [leftFn, hp]
          rw [h1, h2]; decide
        · let y0 : Fin r := ⟨j.val - (d + 1 + r), by omega⟩
          let i0 : Fin r := p.symm y0
          have hpi0 : p i0 = y0 := p.apply_symm_apply y0
          let f1 : Nat → Bool := fun u => decide (u < d ∨ u = d + 1 + i0.val ∨ u = d + 1 + r + (p i0).val)
          let f2 : Nat → Bool := fun u => if u = j.val then false else f1 u
          obtain ⟨a1, a2, ha1, ha2, hdiff⟩ := hPairFlip f1 f2 j.val (by omega) (fun u _ hne => by simp [f2, hne])
          refine ⟨rawInput t a1, rawInput t a2, rawInput_length t a1, rawInput_length t a2, hdiff, ?_⟩
          rw [hEval a1, hEval a2]
          have h1 : leftFn d r p a1 = true := by
            simp only [leftFn, coreFn, pairOrFn, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨fun u => by rw [ha1 u.val (by omega)]; simp [f1, u.isLt],
              ⟨i0, by rw [ha1 _ (by omega)]; simp [f1], by rw [ha1 _ (by omega)]; simp [f1]⟩⟩
          have h2 : leftFn d r p a2 = false := by
            have hp : pairOrFn d r p a2 = false := by
              simp only [pairOrFn, decide_eq_false_iff_not]; push Not
              intro i _ hbi
              rw [ha2 (d + 1 + r + (p i).val) (by omega)] at hbi
              simp only [f2, f1] at hbi
              by_cases hjeq : d + 1 + r + (p i).val = j.val
              · simp [hjeq] at hbi
              · simp only [hjeq, ↓reduceIte, decide_eq_true_eq] at hbi
                have : (p i).val = (p i0).val := by omega
                have : (p i).val = y0.val := by rw [this, hpi0]
                dsimp only [y0] at this; omega
            simp [leftFn, hp]
          rw [h1, h2]; decide
    have := essential_card_le_size_add_one (t + 2) C hF hR w S hEss
    omega
  have hRightLB : ∀ p (C : Circuit), FanInTwo C → ReadsBack (t + 2) C →
      ∀ w : Fin (t + 2 + C.size), (∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = rightFn d r p a) →
      d + 2 * r ≤ C.size := by
    intro p C hF hR w hEval
    let S : Finset (Fin (t + 2)) := Finset.univ.filter (fun j : Fin (t + 2) => j.val < d + 1 + 2 * r)
    have hScard : S.card = d + 2 * r + 1 := by
      let S1 : Finset (Fin (t + 2)) := (Finset.univ : Finset (Fin (d + 1 + 2 * r))).image (fun i => ⟨i.val, by omega⟩)
      have hSeq : S = S1 := by
        ext j; simp only [S, S1, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro h1; exact ⟨⟨j.val, h1⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      rw [hSeq, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hEss : ∀ j ∈ S, ∃ x y : List Bool, x.length = t + 2 ∧ y.length = t + 2 ∧
        (∀ i < t + 2, i ≠ j.val → x.getD i false = y.getD i false) ∧
        (C.wires x).getD w.val false ≠ (C.wires y).getD w.val false := by
      intro j hj
      have hjlt : j.val < d + 1 + 2 * r := (Finset.mem_filter.mp hj).2
      by_cases hjd : j.val ≤ d
      · let i0 : Fin r := ⟨0, by omega⟩
        let f1 : Nat → Bool := fun u => decide (u ≤ d ∨ u = d + 1 + i0.val ∨ u = d + 1 + r + (p i0).val)
        let f2 : Nat → Bool := fun u => if u = j.val then false else f1 u
        obtain ⟨a1, a2, ha1, ha2, hdiff⟩ := hPairFlip f1 f2 j.val (by omega) (fun u _ hne => by simp [f2, hne])
        refine ⟨rawInput t a1, rawInput t a2, rawInput_length t a1, rawInput_length t a2, hdiff, ?_⟩
        rw [hEval a1, hEval a2]
        have h1 : rightFn d r p a1 = true := by
          simp only [rightFn, coreFn, pairOrFn, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨fun u => by rw [ha1 u.val (by omega)]; simp [f1, Nat.le_of_lt u.isLt],
            by rw [ha1 d (by omega)]; simp [f1]⟩,
            ⟨i0, by rw [ha1 _ (by omega)]; simp [f1], by rw [ha1 _ (by omega)]; simp [f1]⟩⟩
        have h2 : rightFn d r p a2 = false := by
          by_cases hjeqd : j.val = d
          · have hdb : a2.val.testBit d = false := by rw [ha2 d (by omega)]; simp [f2, hjeqd]
            simp [rightFn, hdb]
          · have hc : coreFn d a2 = false := by
              simp only [coreFn, decide_eq_false_iff_not]; push Not
              exact ⟨⟨j.val, by omega⟩, by rw [ha2 j.val (by omega)]; simp [f2]⟩
            simp [rightFn, hc]
        rw [h1, h2]; decide
      · by_cases hbank : j.val < d + 1 + r
        · let i0 : Fin r := ⟨j.val - (d + 1), by omega⟩
          let f1 : Nat → Bool := fun u => decide (u ≤ d ∨ u = d + 1 + i0.val ∨ u = d + 1 + r + (p i0).val)
          let f2 : Nat → Bool := fun u => if u = j.val then false else f1 u
          obtain ⟨a1, a2, ha1, ha2, hdiff⟩ := hPairFlip f1 f2 j.val (by omega) (fun u _ hne => by simp [f2, hne])
          refine ⟨rawInput t a1, rawInput t a2, rawInput_length t a1, rawInput_length t a2, hdiff, ?_⟩
          rw [hEval a1, hEval a2]
          have h1 : rightFn d r p a1 = true := by
            simp only [rightFn, coreFn, pairOrFn, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨fun u => by rw [ha1 u.val (by omega)]; simp [f1, Nat.le_of_lt u.isLt],
              by rw [ha1 d (by omega)]; simp [f1]⟩,
              ⟨i0, by rw [ha1 _ (by omega)]; simp [f1], by rw [ha1 _ (by omega)]; simp [f1]⟩⟩
          have h2 : rightFn d r p a2 = false := by
            have hp : pairOrFn d r p a2 = false := by
              simp only [pairOrFn, decide_eq_false_iff_not]; push Not
              intro i hbi _
              rw [ha2 (d + 1 + i.val) (by omega)] at hbi
              simp only [f2, f1] at hbi
              by_cases hjeq : d + 1 + i.val = j.val
              · simp [hjeq] at hbi
              · simp only [hjeq, ↓reduceIte, decide_eq_true_eq] at hbi
                dsimp only [i0] at hbi; omega
            simp [rightFn, hp]
          rw [h1, h2]; decide
        · let y0 : Fin r := ⟨j.val - (d + 1 + r), by omega⟩
          let i0 : Fin r := p.symm y0
          have hpi0 : p i0 = y0 := p.apply_symm_apply y0
          let f1 : Nat → Bool := fun u => decide (u ≤ d ∨ u = d + 1 + i0.val ∨ u = d + 1 + r + (p i0).val)
          let f2 : Nat → Bool := fun u => if u = j.val then false else f1 u
          obtain ⟨a1, a2, ha1, ha2, hdiff⟩ := hPairFlip f1 f2 j.val (by omega) (fun u _ hne => by simp [f2, hne])
          refine ⟨rawInput t a1, rawInput t a2, rawInput_length t a1, rawInput_length t a2, hdiff, ?_⟩
          rw [hEval a1, hEval a2]
          have h1 : rightFn d r p a1 = true := by
            simp only [rightFn, coreFn, pairOrFn, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨fun u => by rw [ha1 u.val (by omega)]; simp [f1, Nat.le_of_lt u.isLt],
              by rw [ha1 d (by omega)]; simp [f1]⟩,
              ⟨i0, by rw [ha1 _ (by omega)]; simp [f1], by rw [ha1 _ (by omega)]; simp [f1]⟩⟩
          have h2 : rightFn d r p a2 = false := by
            have hp : pairOrFn d r p a2 = false := by
              simp only [pairOrFn, decide_eq_false_iff_not]; push Not
              intro i _ hbi
              rw [ha2 (d + 1 + r + (p i).val) (by omega)] at hbi
              simp only [f2, f1] at hbi
              by_cases hjeq : d + 1 + r + (p i).val = j.val
              · simp [hjeq] at hbi
              · simp only [hjeq, ↓reduceIte, decide_eq_true_eq] at hbi
                have : (p i).val = (p i0).val := by omega
                have : (p i).val = y0.val := by rw [this, hpi0]
                dsimp only [y0] at this; omega
            simp [rightFn, hp]
          rw [h1, h2]; decide
    have := essential_card_le_size_add_one (t + 2) C hF hR w S hEss
    omega
  have hLeftUB : ∀ p, ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size = d + 2 * r - 1 ∧
      ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = leftFn d r p a := by
    intro p
    obtain ⟨gsC, wC, hlenC, hFC, hRC, hwC, hEvC⟩ := buildCore (t + 2) d hd (by omega)
    obtain ⟨gsP, wP, hlenP, hFP, hRP, hwP, hEvP⟩ := buildPairOr (t + 2 + gsC.length) d r hr p (by omega)
    let gTop : Gate := ⟨.and, [wC, wP]⟩
    let gs : List Gate := (gsC ++ gsP) ++ [gTop]
    let C : Circuit := ⟨gs, 0⟩
    have hCsize : C.size = d + 2 * r - 1 := by simp [C, gs, Circuit.size, hlenC, hlenP]; omega
    have hFTop : FanInTwo ⟨[gTop], 0⟩ := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp [gTop], by simp [gTop]⟩
    have hRTop : ReadsBack (t + 2 + (gsC ++ gsP).length) ⟨[gTop], 0⟩ := by
      intro j hj i hi
      simp only [Circuit.size, List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [gateAt, gTop, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [List.length_append]
      rcases hi with rfl | rfl <;> omega
    have hFC' : FanInTwo C := fanInTwo_append (fanInTwo_append hFC hFP) hFTop
    have hRC' : ReadsBack (t + 2) C := readsBack_append (readsBack_append hRC hRP) hRTop
    refine ⟨C, hFC', hRC', hCsize, ⟨t + 2 + (gsC ++ gsP).length, by simp [C, gs, Circuit.size]⟩, fun a => ?_⟩
    have hraw := rawInput_length t a
    have h1 := wires_getD_gate C (rawInput t a) (hraw ▸ hRC') (j := (gsC ++ gsP).length) (by simp [C, gs, Circuit.size])
    rw [hraw] at h1
    change (C.wires (rawInput t a)).getD (t + 2 + (gsC ++ gsP).length) false = leftFn d r p a
    rw [h1]
    have hgat : gateAt C (gsC ++ gsP).length = gTop := by
      simp [C, gs, gateAt, List.getD_eq_getElem?_getD]
    rw [hgat]
    simp only [gTop, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have hwC_ev : (C.wires (rawInput t a)).getD wC false = coreFn d a := by
      have := wires_getD_append_left gsC (gsP ++ [gTop]) (rawInput t a) (by rw [hraw]; omega)
      have hCeq : C = ⟨gsC ++ (gsP ++ [gTop]), 0⟩ := by simp [C, gs, List.append_assoc]
      rw [hCeq, this]
      exact hEvC k t (by omega) le_rfl (rawInput t a) a hraw (fun j hj => rawInput_getD_lt t a hj)
    have hwP_ev : (C.wires (rawInput t a)).getD wP false = pairOrFn d r p a := by
      have hltP : wP < (rawInput t a).length + (gsC ++ gsP).length := by
        rw [hraw, List.length_append]; omega
      have := wires_getD_append_left (gsC ++ gsP) [gTop] (rawInput t a) hltP
      change (Circuit.wires ⟨(gsC ++ gsP) ++ [gTop], 0⟩ (rawInput t a)).getD wP false = pairOrFn d r p a
      rw [this, wires_append]
      exact hEvP k t (by omega) (by omega) (Circuit.wires ⟨gsC, 0⟩ (rawInput t a)) a
        (by rw [wires_length ⟨gsC, 0⟩, hraw]; simp [Circuit.size])
        (fun j hj => by rw [wires_getD_input ⟨gsC, 0⟩ (rawInput t a) (by rw [hraw]; omega)]; exact rawInput_getD_lt t a hj)
    rw [hwC_ev, hwP_ev]; rfl
  have hRightUB : ∀ p, ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size = d + 2 * r ∧
      ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = rightFn d r p a := by
    intro p
    obtain ⟨gsC, wC, hlenC, hFC, hRC, hwC, hEvC⟩ := buildCore (t + 2) d hd (by omega)
    let gMark : Gate := ⟨.and, [wC, d]⟩
    let gsCM : List Gate := gsC ++ [gMark]
    let wCM : Nat := t + 2 + gsC.length
    obtain ⟨gsP, wP, hlenP, hFP, hRP, hwP, hEvP⟩ := buildPairOr (t + 2 + gsCM.length) d r hr p (by omega)
    let gTop : Gate := ⟨.and, [wCM, wP]⟩
    let gs : List Gate := (gsCM ++ gsP) ++ [gTop]
    let C : Circuit := ⟨gs, 0⟩
    have hCsize : C.size = d + 2 * r := by simp [C, gs, gsCM, Circuit.size, hlenC, hlenP]; omega
    have hFMark : FanInTwo ⟨[gMark], 0⟩ := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp [gMark], by simp [gMark]⟩
    have hRMark : ReadsBack (t + 2 + gsC.length) ⟨[gMark], 0⟩ := by
      intro j hj i hi
      simp only [Circuit.size, List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [gateAt, gMark, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    have hFCM : FanInTwo ⟨gsCM, 0⟩ := fanInTwo_append hFC hFMark
    have hRCM : ReadsBack (t + 2) ⟨gsCM, 0⟩ := readsBack_append hRC hRMark
    have hFTop : FanInTwo ⟨[gTop], 0⟩ := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp [gTop], by simp [gTop]⟩
    have hRTop : ReadsBack (t + 2 + (gsCM ++ gsP).length) ⟨[gTop], 0⟩ := by
      intro j hj i hi
      simp only [Circuit.size, List.length_singleton] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [gateAt, gTop, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
        List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [List.length_append]
      have hgsCM : gsCM.length = gsC.length + 1 := by simp [gsCM]
      rcases hi with rfl | rfl
      · dsimp only [wCM]; omega
      · omega
    have hFC' : FanInTwo C := fanInTwo_append (fanInTwo_append hFCM hFP) hFTop
    have hRC' : ReadsBack (t + 2) C := readsBack_append (readsBack_append hRCM hRP) hRTop
    refine ⟨C, hFC', hRC', hCsize, ⟨t + 2 + (gsCM ++ gsP).length, by simp [C, gs, Circuit.size]⟩, fun a => ?_⟩
    have hraw := rawInput_length t a
    have h1 := wires_getD_gate C (rawInput t a) (hraw ▸ hRC') (j := (gsCM ++ gsP).length) (by simp [C, gs, Circuit.size])
    rw [hraw] at h1
    change (C.wires (rawInput t a)).getD (t + 2 + (gsCM ++ gsP).length) false = rightFn d r p a
    rw [h1]
    have hgat : gateAt C (gsCM ++ gsP).length = gTop := by
      simp [C, gs, gateAt, List.getD_eq_getElem?_getD]
    rw [hgat]
    simp only [gTop, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have hwCM_ev : (C.wires (rawInput t a)).getD wCM false = (coreFn d a && a.val.testBit d) := by
      have hCeq : C = ⟨gsCM ++ (gsP ++ [gTop]), 0⟩ := by simp [C, gs, List.append_assoc]
      rw [hCeq, wires_getD_append_left gsCM (gsP ++ [gTop]) (rawInput t a) (by rw [hraw]; simp [gsCM, wCM])]
      have h2 := wires_getD_gate ⟨gsCM, 0⟩ (rawInput t a) (hraw ▸ hRCM) (j := gsC.length) (by simp [gsCM, Circuit.size])
      rw [hraw] at h2
      dsimp only [wCM]
      rw [h2]
      have hgm : gateAt ⟨gsCM, 0⟩ gsC.length = gMark := by simp [gsCM, gateAt, List.getD_eq_getElem?_getD]
      rw [hgm]
      simp only [gMark, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      rw [wires_getD_prefix gsC gMark (rawInput t a) (by rw [hraw]; omega),
        hEvC k t (by omega) le_rfl (rawInput t a) a hraw (fun j hj => rawInput_getD_lt t a hj),
        wires_getD_input ⟨gsCM, 0⟩ (rawInput t a) (by rw [hraw]; omega),
        rawInput_getD_lt t a (by omega)]
    have hwP_ev : (C.wires (rawInput t a)).getD wP false = pairOrFn d r p a := by
      have hltP : wP < (rawInput t a).length + (gsCM ++ gsP).length := by
        rw [hraw, List.length_append]; omega
      have := wires_getD_append_left (gsCM ++ gsP) [gTop] (rawInput t a) hltP
      change (Circuit.wires ⟨(gsCM ++ gsP) ++ [gTop], 0⟩ (rawInput t a)).getD wP false = pairOrFn d r p a
      rw [this, wires_append]
      exact hEvP k t (by omega) (by omega) (Circuit.wires ⟨gsCM, 0⟩ (rawInput t a)) a
        (by rw [wires_length ⟨gsCM, 0⟩, hraw]; simp [Circuit.size])
        (fun j hj => by rw [wires_getD_input ⟨gsCM, 0⟩ (rawInput t a) (by rw [hraw]; omega)]; exact rawInput_getD_lt t a hj)
    rw [hwCM_ev, hwP_ev]; rfl
  have hPrices : ∀ p,
      sInf {v : Nat | ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t + 2) C) ∧ C.size = v ∧
        ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = leftFn d r p a} = d + 2 * r - 1 ∧
      sInf {v : Nat | ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t + 2) C) ∧ C.size = v ∧
        ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = rightFn d r p a} = d + 2 * r := by
    intro p
    constructor
    · apply le_antisymm
      · obtain ⟨C, hF, hR, hsz, w, hEv⟩ := hLeftUB p
        exact Nat.sInf_le ⟨C, ⟨hF, hR⟩, hsz, w, hEv⟩
      · obtain ⟨C, hF, hR, hsz, w, hEv⟩ := hLeftUB p
        have hne : {v : Nat | ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t + 2) C) ∧ C.size = v ∧
            ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = leftFn d r p a}.Nonempty :=
          ⟨d + 2 * r - 1, C, ⟨hF, hR⟩, hsz, w, hEv⟩
        exact le_csInf hne (fun v ⟨C', ⟨hF', hR'⟩, hv, w', hEv'⟩ => hv ▸ hLeftLB p C' hF' hR' w' hEv')
    · apply le_antisymm
      · obtain ⟨C, hF, hR, hsz, w, hEv⟩ := hRightUB p
        exact Nat.sInf_le ⟨C, ⟨hF, hR⟩, hsz, w, hEv⟩
      · obtain ⟨C, hF, hR, hsz, w, hEv⟩ := hRightUB p
        have hne : {v : Nat | ∃ C : Circuit, (FanInTwo C ∧ ReadsBack (t + 2) C) ∧ C.size = v ∧
            ∃ w : Fin (t + 2 + C.size), ∀ a : Fin k, (C.wires (rawInput t a)).getD w.val false = rightFn d r p a}.Nonempty :=
          ⟨d + 2 * r, C, ⟨hF, hR⟩, hsz, w, hEv⟩
        exact le_csInf hne (fun v ⟨C', ⟨hF', hR'⟩, hv, w', hEv'⟩ => hv ▸ hRightLB p C' hF' hR' w' hEv')
  refine ⟨hInjLeft, hInjRight, hDisj, hPrices, ?_⟩
  intro p q
  obtain ⟨gsC, wC, hlenC, hFC, hRC, hwC, hEvC⟩ := buildCore (t + 2) d hd (by omega)
  obtain ⟨gsP, wP, hlenP, hFP, hRP, hwP, hEvP⟩ := buildPairOr (t + 2 + gsC.length) d r hr p (by omega)
  let gL : Gate := ⟨.and, [wC, wP]⟩
  let gs1 : List Gate := (gsC ++ gsP) ++ [gL]
  let wL : Nat := t + 2 + (gsC ++ gsP).length
  let gM : Gate := ⟨.and, [wC, d]⟩
  let gs2 : List Gate := gs1 ++ [gM]
  let wM : Nat := t + 2 + gs1.length
  obtain ⟨gsQ, wQ, hlenQ, hFQ, hRQ, hwQ, hEvQ⟩ := buildPairOr (t + 2 + gs2.length) d r hr q (by omega)
  let gR : Gate := ⟨.and, [wM, wQ]⟩
  let gs : List Gate := (gs2 ++ gsQ) ++ [gR]
  let wR : Nat := t + 2 + (gs2 ++ gsQ).length
  let C : Circuit := ⟨gs, 0⟩
  have hCsize : C.size = d + 4 * r := by
    simp [C, gs, gs2, gs1, Circuit.size, hlenC, hlenP, hlenQ]; omega
  have hFL : FanInTwo ⟨[gL], 0⟩ := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp [gL], by simp [gL]⟩
  have hRL : ReadsBack (t + 2 + (gsC ++ gsP).length) ⟨[gL], 0⟩ := by
    intro j hj i hi; simp only [Circuit.size, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [gateAt, gL, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [List.length_append]
    rcases hi with rfl | rfl <;> omega
  have hF1 : FanInTwo ⟨gs1, 0⟩ := fanInTwo_append (fanInTwo_append hFC hFP) hFL
  have hR1 : ReadsBack (t + 2) ⟨gs1, 0⟩ := readsBack_append (readsBack_append hRC hRP) hRL
  have hFM : FanInTwo ⟨[gM], 0⟩ := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp [gM], by simp [gM]⟩
  have hRM : ReadsBack (t + 2 + gs1.length) ⟨[gM], 0⟩ := by
    intro j hj i hi; simp only [Circuit.size, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [gateAt, gM, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [gs1, List.length_append, List.length_singleton]
    rcases hi with rfl | rfl <;> omega
  have hF2 : FanInTwo ⟨gs2, 0⟩ := fanInTwo_append hF1 hFM
  have hR2 : ReadsBack (t + 2) ⟨gs2, 0⟩ := readsBack_append hR1 hRM
  have hFR : FanInTwo ⟨[gR], 0⟩ := by intro g hg; simp only [List.mem_singleton] at hg; subst hg; exact ⟨by simp [gR], by simp [gR]⟩
  have hRR : ReadsBack (t + 2 + (gs2 ++ gsQ).length) ⟨[gR], 0⟩ := by
    intro j hj i hi; simp only [Circuit.size, List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [gateAt, gR, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    simp only [List.length_append]
    have hgs2 : gs2.length = gs1.length + 1 := by simp [gs2]
    rcases hi with rfl | rfl
    · dsimp only [wM]; omega
    · omega
  have hFC_all : FanInTwo C := fanInTwo_append (fanInTwo_append hF2 hFQ) hFR
  have hRC_all : ReadsBack (t + 2) C := readsBack_append (readsBack_append hR2 hRQ) hRR
  refine ⟨C, ⟨hFC_all, hRC_all⟩, by omega, by rw [(hPrices p).1, (hPrices q).2]; omega,
    ⟨wL, by simp [C, gs, gs2, gs1, wL, Circuit.size]⟩,
    ⟨wR, by simp [C, gs, wR, Circuit.size]⟩, fun a => ?_⟩
  have hraw := rawInput_length t a
  have hwC_ev : (C.wires (rawInput t a)).getD wC false = coreFn d a := by
    have hCeq : C = ⟨gsC ++ (gsP ++ [gL] ++ [gM] ++ gsQ ++ [gR]), 0⟩ := by
      simp [C, gs, gs2, gs1, List.append_assoc]
    rw [hCeq, wires_getD_append_left gsC _ (rawInput t a) (by rw [hraw]; omega)]
    exact hEvC k t (by omega) le_rfl (rawInput t a) a hraw (fun j hj => rawInput_getD_lt t a hj)
  have hwP_ev : (C.wires (rawInput t a)).getD wP false = pairOrFn d r p a := by
    have hCeq : C = ⟨(gsC ++ gsP) ++ ([gL] ++ [gM] ++ gsQ ++ [gR]), 0⟩ := by
      simp [C, gs, gs2, gs1, List.append_assoc]
    rw [hCeq, wires_getD_append_left (gsC ++ gsP) _ (rawInput t a) (by rw [hraw, List.length_append]; omega), wires_append]
    exact hEvP k t (by omega) (by omega) (Circuit.wires ⟨gsC, 0⟩ (rawInput t a)) a
      (by rw [wires_length ⟨gsC, 0⟩, hraw]; simp [Circuit.size])
      (fun j hj => by rw [wires_getD_input ⟨gsC, 0⟩ (rawInput t a) (by rw [hraw]; omega)]; exact rawInput_getD_lt t a hj)
  have hwL_ev : (C.wires (rawInput t a)).getD wL false = leftFn d r p a := by
    have hCeq : C = ⟨gs1 ++ ([gM] ++ gsQ ++ [gR]), 0⟩ := by
      simp [C, gs, gs2, List.append_assoc]
    rw [hCeq, wires_getD_append_left gs1 _ (rawInput t a) (by rw [hraw]; simp [gs1, wL])]
    have h1 := wires_getD_gate ⟨gs1, 0⟩ (rawInput t a) (hraw ▸ hR1) (j := (gsC ++ gsP).length) (by simp [gs1, Circuit.size])
    rw [hraw] at h1
    dsimp only [wL]
    rw [h1]
    have hg : gateAt ⟨gs1, 0⟩ (gsC ++ gsP).length = gL := by simp [gs1, gateAt, List.getD_eq_getElem?_getD]
    rw [hg]
    simp only [gL, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have hwc1 : (Circuit.wires ⟨gs1, 0⟩ (rawInput t a)).getD wC false = coreFn d a := by
      rw [← wires_getD_append_left gs1 ([gM] ++ gsQ ++ [gR]) (rawInput t a) (by rw [hraw]; simp [gs1]; omega), ← hCeq]
      exact hwC_ev
    have hwp1 : (Circuit.wires ⟨gs1, 0⟩ (rawInput t a)).getD wP false = pairOrFn d r p a := by
      rw [← wires_getD_append_left gs1 ([gM] ++ gsQ ++ [gR]) (rawInput t a) (by rw [hraw]; simp [gs1]; omega), ← hCeq]
      exact hwP_ev
    rw [hwc1, hwp1]; rfl
  have hwM_ev : (C.wires (rawInput t a)).getD wM false = (coreFn d a && a.val.testBit d) := by
    have hCeq : C = ⟨gs2 ++ (gsQ ++ [gR]), 0⟩ := by simp [C, gs, List.append_assoc]
    rw [hCeq, wires_getD_append_left gs2 _ (rawInput t a) (by rw [hraw]; simp [gs2, wM])]
    have h1 := wires_getD_gate ⟨gs2, 0⟩ (rawInput t a) (hraw ▸ hR2) (j := gs1.length) (by simp [gs2, Circuit.size])
    rw [hraw] at h1
    dsimp only [wM]
    rw [h1]
    have hg : gateAt ⟨gs2, 0⟩ gs1.length = gM := by simp [gs2, gateAt, List.getD_eq_getElem?_getD]
    rw [hg]
    simp only [gM, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    have hwc2 : (Circuit.wires ⟨gs2, 0⟩ (rawInput t a)).getD wC false = coreFn d a := by
      rw [← wires_getD_append_left gs2 (gsQ ++ [gR]) (rawInput t a) (by rw [hraw]; simp [gs2, gs1]; omega), ← hCeq]
      exact hwC_ev
    rw [hwc2, wires_getD_input ⟨gs2, 0⟩ (rawInput t a) (by rw [hraw]; omega), rawInput_getD_lt t a (by omega)]
  have hwQ_ev : (C.wires (rawInput t a)).getD wQ false = pairOrFn d r q a := by
    have hltQ : wQ < (rawInput t a).length + (gs2 ++ gsQ).length := by
      rw [hraw, List.length_append]; omega
    have := wires_getD_append_left (gs2 ++ gsQ) [gR] (rawInput t a) hltQ
    change (Circuit.wires ⟨(gs2 ++ gsQ) ++ [gR], 0⟩ (rawInput t a)).getD wQ false = pairOrFn d r q a
    rw [this, wires_append]
    exact hEvQ k t (by omega) (by omega) (Circuit.wires ⟨gs2, 0⟩ (rawInput t a)) a
      (by rw [wires_length ⟨gs2, 0⟩, hraw]; simp [Circuit.size])
      (fun j hj => by rw [wires_getD_input ⟨gs2, 0⟩ (rawInput t a) (by rw [hraw]; omega)]; exact rawInput_getD_lt t a hj)
  have hwR_ev : (C.wires (rawInput t a)).getD wR false = rightFn d r q a := by
    have h1 := wires_getD_gate C (rawInput t a) (hraw ▸ hRC_all) (j := (gs2 ++ gsQ).length) (by simp [C, gs, Circuit.size])
    rw [hraw] at h1
    dsimp only [wR]
    rw [h1]
    have hg : gateAt C (gs2 ++ gsQ).length = gR := by simp [C, gs, gateAt, List.getD_eq_getElem?_getD]
    rw [hg]
    simp only [gR, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, Bool.and_true]
    rw [hwM_ev, hwQ_ev]; rfl
  exact ⟨hwL_ev, hwR_ev⟩

end PEqualNP.Outside.L_lib_1651_aux

theorem PEqualNP.Outside.L_lib_1651 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (k t d r : Nat), 2 ≤ d → 1 ≤ r → d+2*r+2 ≤ t →
  2^(t-1) < k → k ≤ 2^t → d+4*r ≤ 3*k/(2*t) →
  let raw := fun a : Fin k => List.ofFn (fun j : Fin t => a.val.testBit j.val) ++ [false,true]
  let core := fun a : Fin k => decide (∀ j : Fin d, a.val.testBit j.val = true)
  let pairOr := fun (p : Equiv.Perm (Fin r)) (a : Fin k) => decide (∃ i : Fin r,
    a.val.testBit (d+1+i.val) = true ∧ a.val.testBit (d+1+r+(p i).val) = true)
  let left := fun (p : Equiv.Perm (Fin r)) (a : Fin k) => core a && pairOr p a
  let right := fun (p : Equiv.Perm (Fin r)) (a : Fin k) =>
    (core a && a.val.testBit d) && pairOr p a
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let price := fun f : Fin k → Bool => sInf {v : Nat |
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size = v ∧
      ∃ w : Fin (t+2+C.size), ∀ a, (C.wires (raw a)).getD w.val false = f a}
  Function.Injective left ∧ Function.Injective right ∧ (∀ p q, left p ≠ right q) ∧
  (∀ p, price (left p) = d+2*r-1 ∧ price (right p) = d+2*r) ∧
  ∀ p q, ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    legal C ∧ C.size ≤ 3*k/(2*t) ∧ C.size+(d-1) ≤ price (left p)+price (right q) ∧
    ∃ i j : Fin (t+2+C.size), ∀ a,
      (C.wires (raw a)).getD i.val false = left p a ∧
      (C.wires (raw a)).getD j.val false = right q a) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro k t d r hd hr ht hk1 hk2 hbound raw core pairOr left right legal price
  have hcore_eq : ∀ a, core a = PEqualNP.Outside.L_lib_1651_aux.coreFn d a := fun a =>
    congrArg (@decide (∀ j : Fin d, a.val.testBit j.val = true)) (Subsingleton.elim _ _)
  have hpair_eq : ∀ p a, pairOr p a = PEqualNP.Outside.L_lib_1651_aux.pairOrFn d r p a := fun p a =>
    congrArg (@decide (∃ i : Fin r, a.val.testBit (d + 1 + i.val) = true ∧ a.val.testBit (d + 1 + r + (p i).val) = true)) (Subsingleton.elim _ _)
  have hleft_eq : left = PEqualNP.Outside.L_lib_1651_aux.leftFn (k := k) d r := by
    funext p a; dsimp only [left, PEqualNP.Outside.L_lib_1651_aux.leftFn]; rw [hcore_eq, hpair_eq]
  have hright_eq : right = PEqualNP.Outside.L_lib_1651_aux.rightFn (k := k) d r := by
    funext p a; dsimp only [right, PEqualNP.Outside.L_lib_1651_aux.rightFn]; rw [hcore_eq, hpair_eq]
  rw [hleft_eq, hright_eq]
  exact PEqualNP.Outside.L_lib_1651_aux.main_thm k t d r hd hr ht hk1 hk2 hbound
