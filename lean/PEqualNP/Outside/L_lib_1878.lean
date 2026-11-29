import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1878_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical

def wiresFrom (gs : List Gate) (acc : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) acc

lemma wires_eq_wiresFrom (C : Circuit) (x : List Bool) :
    C.wires x = wiresFrom C.gates x := rfl

lemma wiresFrom_length (gs : List Gate) (acc : List Bool) :
    (wiresFrom gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [wiresFrom]
  | cons g rest ih =>
    have hstep : wiresFrom (g :: rest) acc =
        wiresFrom rest (acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) := rfl
    rw [hstep, ih]; simp; omega

lemma wiresFrom_append (gs1 gs2 : List Gate) (acc : List Bool) :
    wiresFrom (gs1 ++ gs2) acc = wiresFrom gs2 (wiresFrom gs1 acc) := by
  simp [wiresFrom, List.foldl_append]

lemma getD_append_left {α : Type*} (l1 l2 : List α) (i : Nat) (d : α) (hi : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_append_right_self {α : Type*} (l : List α) (v d : α) :
    (l ++ [v]).getD l.length d = v := by
  simp [List.getD_eq_getElem?_getD]

lemma wiresFrom_getD_lt (gs : List Gate) (acc : List Bool) {w : Nat} (hw : w < acc.length) :
    (wiresFrom gs acc).getD w false = acc.getD w false := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hstep : wiresFrom (g :: rest) acc =
        wiresFrom rest (acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) := rfl
    rw [hstep]
    have hw' : w < (acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]).length := by
      simp; omega
    rw [ih _ hw', getD_append_left _ _ _ _ hw]

lemma wiresFrom_getD_or (gs : List Gate) (acc : List Bool) (j : Nat) (hj : j < gs.length)
    (a b : Nat) (hop : gs[j].op = GateOp.or) (hinp : gs[j].inputs = [a, b])
    (ha : a < acc.length + j) (hb : b < acc.length + j) :
    (wiresFrom gs acc).getD (acc.length + j) false =
      ((wiresFrom gs acc).getD a false || (wiresFrom gs acc).getD b false) := by
  induction gs generalizing acc j with
  | nil => simp at hj
  | cons g rest ih =>
    set v := g.op.eval (g.inputs.map fun i => acc.getD i false)
    have hstep : wiresFrom (g :: rest) acc = wiresFrom rest (acc ++ [v]) := rfl
    rw [hstep]
    cases j with
    | zero =>
      simp only [Nat.add_zero] at ha hb ⊢
      have hlen : acc.length < (acc ++ [v]).length := by simp
      have ha' : a < (acc ++ [v]).length := by simp; omega
      have hb' : b < (acc ++ [v]).length := by simp; omega
      rw [wiresFrom_getD_lt rest (acc ++ [v]) hlen]
      rw [wiresFrom_getD_lt rest (acc ++ [v]) ha']
      rw [wiresFrom_getD_lt rest (acc ++ [v]) hb']
      rw [getD_append_right_self, getD_append_left _ _ _ _ ha, getD_append_left _ _ _ _ hb]
      simp only [List.getElem_cons_zero] at hop hinp
      simp [v, hop, hinp, GateOp.eval]
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      have hop' : rest[j'].op = GateOp.or := by simpa using hop
      have hinp' : rest[j'].inputs = [a, b] := by simpa using hinp
      have hidx : acc.length + (j' + 1) = (acc ++ [v]).length + j' := by simp; omega
      have ha' : a < (acc ++ [v]).length + j' := by simp; omega
      have hb' : b < (acc ++ [v]).length + j' := by simp; omega
      rw [hidx]
      exact ih (acc ++ [v]) j' hj' hop' hinp' ha' hb'

def unitVec (N : Nat) (l : Fin N) : List Bool :=
  List.ofFn (fun h : Fin N => decide (h = l))

lemma unitVec_length (N : Nat) (l : Fin N) : (unitVec N l).length = N := by
  simp [unitVec]

lemma unitVec_getD (N : Nat) (l : Fin N) (w : Nat) (hw : w < N) :
    (unitVec N l).getD w false = decide (⟨w, hw⟩ = l) := by
  simp [unitVec, List.getD_eq_getElem?_getD, hw]

def supp (N : Nat) (D : Circuit) (w : Nat) : Finset (Fin N) :=
  Finset.univ.filter (fun l => (D.wires (unitVec N l)).getD w false = true)

lemma wire_eq_decide_supp (N : Nat) (D : Circuit) (w : Nat) (l : Fin N) :
    (D.wires (unitVec N l)).getD w false = decide (l ∈ supp N D w) := by
  simp [supp]

lemma supp_input (N : Nat) (D : Circuit) (w : Nat) (hw : w < N) :
    supp N D w = {⟨w, hw⟩} := by
  ext l
  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [wires_eq_wiresFrom, wiresFrom_getD_lt _ _ (by rw [unitVec_length]; exact hw),
    unitVec_getD N l w hw]
  simp [eq_comm]

lemma gate_inputs_pair (g : Gate) (hlen : g.inputs.length = 2) :
    ∃ a b, g.inputs = [a, b] := by
  match hi : g.inputs with
  | [a, b] => exact ⟨a, b, rfl⟩
  | [] => simp [hi] at hlen
  | [_] => simp [hi] at hlen
  | _ :: _ :: _ :: _ => simp [hi] at hlen

lemma gateAt_eq_getElem (D : Circuit) (j : Nat) (hj : j < D.gates.length) :
    NestedCover.gateAt D j = D.gates[j] := by
  simp [NestedCover.gateAt, List.getD_eq_getElem?_getD, hj]

lemma supp_gate (N : Nat) (D : Circuit) (j : Nat) (hj : j < D.gates.length)
    (a b : Nat) (hop : D.gates[j].op = GateOp.or) (hinp : D.gates[j].inputs = [a, b])
    (ha : a < N + j) (hb : b < N + j) :
    supp N D (N + j) = supp N D a ∪ supp N D b := by
  ext l
  simp only [supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  have hlen : (unitVec N l).length = N := unitVec_length N l
  rw [wires_eq_wiresFrom]
  have h := wiresFrom_getD_or D.gates (unitVec N l) j hj a b hop hinp
    (by rw [hlen]; exact ha) (by rw [hlen]; exact hb)
  rw [hlen] at h
  rw [h, Bool.or_eq_true]

def IsOrCirc (N : Nat) (D : Circuit) : Prop :=
  NestedCover.ReadsBack N D ∧ ∀ g ∈ D.gates, g.op = GateOp.or ∧ g.inputs.length = 2

lemma supp_nonempty (N : Nat) (D : Circuit) (hD : IsOrCirc N D) :
    ∀ w < N + D.size, (supp N D w).Nonempty := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [supp_input N D w hwN]; exact Finset.singleton_nonempty _
    · set j := w - N
      have hj : j < D.gates.length := by simp [Circuit.size] at hw; omega
      have hwj : w = N + j := by omega
      have hgj := hD.2 D.gates[j] (List.getElem_mem hj)
      rcases gate_inputs_pair D.gates[j] hgj.2 with ⟨a, b, hab⟩
      have ha : a < N + j := by
        have := hD.1 j hj a; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
      have hb : b < N + j := by
        have := hD.1 j hj b; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
      rw [hwj, supp_gate N D j hj a b hgj.1 hab ha hb]
      exact (ih a (by omega) (by omega)).mono Finset.subset_union_left

def depthsFrom (gs : List Gate) (acc : List Nat) : List Nat :=
  gs.foldl (fun ds g => ds ++ [(g.inputs.map fun i => ds.getD i 0).foldr max 0 + 1]) acc

lemma depths_eq_depthsFrom (D : Circuit) (N : Nat) :
    D.depths N = depthsFrom D.gates (List.replicate N 0) := rfl

lemma depthsFrom_length (gs : List Gate) (acc : List Nat) :
    (depthsFrom gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [depthsFrom]
  | cons g rest ih =>
    have hstep : depthsFrom (g :: rest) acc =
        depthsFrom rest (acc ++ [(g.inputs.map fun i => acc.getD i 0).foldr max 0 + 1]) := rfl
    rw [hstep, ih]; simp; omega

lemma depthsFrom_append (gs1 gs2 : List Gate) (acc : List Nat) :
    depthsFrom (gs1 ++ gs2) acc = depthsFrom gs2 (depthsFrom gs1 acc) := by
  simp [depthsFrom, List.foldl_append]

lemma depthsFrom_getD_lt (gs : List Gate) (acc : List Nat) {w : Nat} (hw : w < acc.length) :
    (depthsFrom gs acc).getD w 0 = acc.getD w 0 := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g rest ih =>
    have hstep : depthsFrom (g :: rest) acc =
        depthsFrom rest (acc ++ [(g.inputs.map fun i => acc.getD i 0).foldr max 0 + 1]) := rfl
    rw [hstep]
    have hw' : w < (acc ++ [(g.inputs.map fun i => acc.getD i 0).foldr max 0 + 1]).length := by
      simp; omega
    rw [ih _ hw', getD_append_left _ _ _ _ hw]

lemma depthsFrom_getD_bin (gs : List Gate) (acc : List Nat) (j : Nat) (hj : j < gs.length)
    (a b : Nat) (hinp : gs[j].inputs = [a, b])
    (ha : a < acc.length + j) (hb : b < acc.length + j) :
    (depthsFrom gs acc).getD (acc.length + j) 0 =
      max ((depthsFrom gs acc).getD a 0) ((depthsFrom gs acc).getD b 0) + 1 := by
  induction gs generalizing acc j with
  | nil => simp at hj
  | cons g rest ih =>
    set v := (g.inputs.map fun i => acc.getD i 0).foldr max 0 + 1
    have hstep : depthsFrom (g :: rest) acc = depthsFrom rest (acc ++ [v]) := rfl
    rw [hstep]
    cases j with
    | zero =>
      simp only [Nat.add_zero] at ha hb ⊢
      have hlen : acc.length < (acc ++ [v]).length := by simp
      have ha' : a < (acc ++ [v]).length := by simp; omega
      have hb' : b < (acc ++ [v]).length := by simp; omega
      rw [depthsFrom_getD_lt rest (acc ++ [v]) hlen]
      rw [depthsFrom_getD_lt rest (acc ++ [v]) ha']
      rw [depthsFrom_getD_lt rest (acc ++ [v]) hb']
      rw [getD_append_right_self, getD_append_left _ _ _ _ ha, getD_append_left _ _ _ _ hb]
      simp only [List.getElem_cons_zero] at hinp
      simp [v, hinp]
    | succ j' =>
      have hj' : j' < rest.length := by simp at hj; omega
      have hinp' : rest[j'].inputs = [a, b] := by simpa using hinp
      have hidx : acc.length + (j' + 1) = (acc ++ [v]).length + j' := by simp; omega
      have ha' : a < (acc ++ [v]).length + j' := by simp; omega
      have hb' : b < (acc ++ [v]).length + j' := by simp; omega
      rw [hidx]
      exact ih (acc ++ [v]) j' hj' hinp' ha' hb'

def wdepth (N : Nat) (D : Circuit) (w : Nat) : Nat :=
  (D.depths N).getD w 0

lemma wdepth_input (N : Nat) (D : Circuit) (w : Nat) (hw : w < N) :
    wdepth N D w = 0 := by
  simp only [wdepth, depths_eq_depthsFrom]
  rw [depthsFrom_getD_lt _ _ (by simp; exact hw)]
  simp [List.getD_eq_getElem?_getD, hw]

lemma wdepth_gate (N : Nat) (D : Circuit) (j : Nat) (hj : j < D.gates.length)
    (a b : Nat) (hinp : D.gates[j].inputs = [a, b]) (ha : a < N + j) (hb : b < N + j) :
    wdepth N D (N + j) = max (wdepth N D a) (wdepth N D b) + 1 := by
  simp only [wdepth, depths_eq_depthsFrom]
  have hlen : (List.replicate N 0).length = N := by simp
  have h := depthsFrom_getD_bin D.gates (List.replicate N 0) j hj a b hinp
    (by rw [hlen]; exact ha) (by rw [hlen]; exact hb)
  rwa [hlen] at h

lemma shallow_of_wdepth (N : Nat) (D : Circuit) (hD : IsOrCirc N D) (h : Nat)
    (hb : ∀ j < D.size, wdepth N D (N + j) ≤ h) :
    ∃ level : Nat → Nat, (∀ w < N, level w = 0) ∧
      ∀ j < D.size, level (N + j) ≤ h ∧
        ∀ w ∈ (NestedCover.gateAt D j).inputs, level w < level (N + j) := by
  refine ⟨wdepth N D, fun w hw => wdepth_input N D w hw, fun j hj => ⟨hb j hj, ?_⟩⟩
  have hgj := hD.2 D.gates[j] (List.getElem_mem hj)
  rcases gate_inputs_pair D.gates[j] hgj.2 with ⟨a, b, hab⟩
  have ha : a < N + j := by
    have := hD.1 j hj a; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
  have hb' : b < N + j := by
    have := hD.1 j hj b; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
  rw [wdepth_gate N D j hj a b hab ha hb', gateAt_eq_getElem D j hj, hab]
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> omega

lemma append_one_or (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    (a b : Nat) (ha : a < N + D.size) (hb : b < N + D.size) :
    let D' : Circuit := ⟨D.gates ++ [⟨GateOp.or, [a, b]⟩], 0⟩
    D'.size = D.size + 1 ∧
    IsOrCirc N D' ∧
    (∀ w < N + D.size, supp N D' w = supp N D w ∧ wdepth N D' w = wdepth N D w) ∧
    supp N D' (N + D.size) = supp N D a ∪ supp N D b ∧
    wdepth N D' (N + D.size) = max (wdepth N D a) (wdepth N D b) + 1 := by
  intro D'
  have hsz : D'.size = D.size + 1 := by simp [D', Circuit.size]
  have hG' : ∀ g ∈ D'.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    simp only [D', List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact hD.2 g h1
    · exact ⟨rfl, rfl⟩
  have hR' : NestedCover.ReadsBack N D' := by
    intro j hj i hi
    rw [gateAt_eq_getElem D' j hj] at hi
    by_cases hjD : j < D.gates.length
    · have hget : D'.gates[j] = D.gates[j] := by simp [D', List.getElem_append_left hjD]
      rw [hget] at hi
      have := hD.1 j hjD i; rw [gateAt_eq_getElem D j hjD] at this; exact this hi
    · have hjeq : j = D.gates.length := by simp [D'] at hj; omega
      subst hjeq
      have hget : D'.gates[D.gates.length] = ⟨GateOp.or, [a, b]⟩ := by simp [D']
      rw [hget] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp only [Circuit.size] at ha hb
      rcases hi with rfl | rfl <;> assumption
  have hold : ∀ w < N + D.size, supp N D' w = supp N D w ∧ wdepth N D' w = wdepth N D w := by
    intro w hw
    constructor
    · ext l
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [wires_eq_wiresFrom, wires_eq_wiresFrom]
      simp only [D']
      rw [wiresFrom_append]
      rw [wiresFrom_getD_lt _ _ (by rw [wiresFrom_length, unitVec_length]; simpa [Circuit.size] using hw)]
    · simp only [wdepth, depths_eq_depthsFrom, D']
      rw [depthsFrom_append]
      rw [depthsFrom_getD_lt _ _ (by rw [depthsFrom_length, List.length_replicate]; simpa [Circuit.size] using hw)]
  have hj : D.size < D'.gates.length := by simp [D', Circuit.size]
  have hget : D'.gates[D.size] = ⟨GateOp.or, [a, b]⟩ := by simp [D', Circuit.size]
  refine ⟨hsz, ⟨hR', hG'⟩, hold, ?_, ?_⟩
  · rw [supp_gate N D' D.size hj a b (by rw [hget]) (by rw [hget]) ha hb,
      (hold a ha).1, (hold b hb).1]
  · rw [wdepth_gate N D' D.size hj a b (by rw [hget]) ha hb,
      (hold a ha).2, (hold b hb).2]

def DirectDep (N : Nat) (D : Circuit) (u v : Nat) : Prop :=
  ∃ j : Nat, ∃ hj : j < D.gates.length, v = N + j ∧ u ∈ (D.gates[j]).inputs

def Anc (N : Nat) (D : Circuit) : Nat → Nat → Prop :=
  Relation.ReflTransGen (DirectDep N D)

lemma supp_mono_of_direct (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    {u v : Nat} (h : DirectDep N D u v) : supp N D u ⊆ supp N D v := by
  rcases h with ⟨j, hj, rfl, hu⟩
  have hg := hD.2 D.gates[j] (List.getElem_mem hj)
  rcases gate_inputs_pair D.gates[j] hg.2 with ⟨a, b, hab⟩
  have hRa : a < N + j := by
    have := hD.1 j hj a; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
  have hRb : b < N + j := by
    have := hD.1 j hj b; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
  rw [supp_gate N D j hj a b hg.1 hab hRa hRb]
  rw [hab] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

lemma supp_mono_of_anc (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    {u v : Nat} (h : Anc N D u v) : supp N D u ⊆ supp N D v := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ hstep ih => exact ih.trans (supp_mono_of_direct N D hD hstep)

lemma idxOf_lt_of_pairwise_lt {l : List Nat} (hp : l.Pairwise (· < ·))
    {r : Nat} (hr : r < l.length) {x : Nat} (hx : x ∈ l) (hlt : x < l[r]) :
    l.idxOf x < r := by
  have hidx_lt : l.idxOf x < l.length := List.idxOf_lt_length_iff.2 hx
  have hget : l[l.idxOf x] = x := List.getElem_idxOf hidx_lt
  by_contra hge
  have hle : r ≤ l.idxOf x := Nat.le_of_not_lt hge
  rcases Nat.eq_or_lt_of_le hle with heq | hgt
  · subst heq; omega
  · have hlt2 : l[r] < l[l.idxOf x] := List.pairwise_iff_getElem.1 hp r (l.idxOf x) hr hidx_lt hgt
    omega

lemma trim_circuit_with_level (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    (targets : Finset Nat) (htarg : ∀ w ∈ targets, w < N + D.size) :
    ∃ (D' : Circuit) (remap : Nat → Nat),
      D'.size ≤ D.size ∧
      IsOrCirc N D' ∧
      (∀ w ∈ targets, remap w < N + D'.size ∧ supp N D' (remap w) = supp N D w) ∧
      (∀ j < D'.size, ∃ w ∈ targets, supp N D' (N + j) ⊆ supp N D w) ∧
      (∀ j0 < D.size, (∀ w ∈ targets, ¬ Anc N D (N + j0) w) → D'.size + 1 ≤ D.size) ∧
      (∀ (h : Nat) (level : Nat → Nat),
        (∀ w < N, level w = 0) →
        (∀ j < D.size, level (N + j) ≤ h ∧ ∀ u ∈ (NestedCover.gateAt D j).inputs, level u < level (N + j)) →
        ∃ level' : Nat → Nat, (∀ w < N, level' w = 0) ∧
          ∀ j < D'.size, level' (N + j) ≤ h ∧ ∀ u ∈ (NestedCover.gateAt D' j).inputs, level' u < level' (N + j)) := by
  classical
  let keptGates : Finset Nat :=
    (Finset.range D.gates.length).filter (fun j => ∃ w ∈ targets, Anc N D (N + j) w)
  have hsub : keptGates ⊆ Finset.range D.gates.length := Finset.filter_subset _ _
  have hclosed : ∀ j ∈ keptGates, ∀ hj : j < D.gates.length,
      ∀ u ∈ (D.gates[j]).inputs, u < N ∨ u - N ∈ keptGates := by
    intro j hjmem hjlt u hu
    by_cases huN : u < N
    · exact Or.inl huN
    · right
      have hu_lt : u < N + j := by
        have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
      have huj : u - N < D.gates.length := by omega
      have hdir : DirectDep N D (N + (u - N)) (N + j) := by
        refine ⟨j, hjlt, rfl, ?_⟩
        have : N + (u - N) = u := by omega
        rwa [this]
      rcases (Finset.mem_filter.1 hjmem).2 with ⟨w, hw, hanc⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 huj, w, hw, Relation.ReflTransGen.head hdir hanc⟩
  let keptList : List Nat := keptGates.sort (· ≤ ·)
  have hlen : keptList.length = keptGates.card := Finset.length_sort (· ≤ ·)
  have hmem : ∀ j, j ∈ keptList ↔ j ∈ keptGates := fun j => Finset.mem_sort (· ≤ ·)
  have hnd : keptList.Nodup := keptGates.sort_nodup (· ≤ ·)
  have hpw_le : keptList.Pairwise (· ≤ ·) := Finset.pairwise_sort keptGates (· ≤ ·)
  have hpw : keptList.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : keptList[i] ≠ keptList[j] := fun heq =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).1 heq)
    omega
  let remap : Nat → Nat := fun w => if w < N then w else N + keptList.idxOf (w - N)
  let D' : Circuit := ⟨keptList.map (fun j => ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap⟩), 0⟩
  have hD'len : D'.gates.length = keptList.length := by simp [D']
  have hD'size : D'.size = keptGates.card := by simp [Circuit.size, hD'len, hlen]
  have hD'le : D'.size ≤ D.size := by
    rw [hD'size]; simpa [Circuit.size] using Finset.card_le_card hsub
  have hD'G : ∀ g ∈ D'.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    rcases List.mem_map.1 hg with ⟨j, hjmem, rfl⟩
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub ((hmem j).1 hjmem))
    have hgj := hD.2 D.gates[j] (List.getElem_mem hjlt)
    refine ⟨rfl, ?_⟩
    rw [List.length_map, gateAt_eq_getElem D j hjlt]
    exact hgj.2
  have hremap_lt : ∀ r (hr : r < keptList.length),
      ∀ u ∈ (D.gates[keptList[r]]'(Finset.mem_range.1 (hsub ((hmem _).1 (List.getElem_mem hr))))).inputs,
        remap u < N + r := by
    intro r hr u hu
    set j := keptList[r]
    have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr)
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
    have hu_lt : u < N + j := by
      have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
    by_cases huN : u < N
    · simp only [remap, huN, ↓reduceIte]; omega
    · simp only [remap, huN, ↓reduceIte]
      have hu_in : u - N ∈ keptGates := (hclosed j hjmem hjlt u hu).resolve_left huN
      have hidx : keptList.idxOf (u - N) < r :=
        idxOf_lt_of_pairwise_lt hpw hr ((hmem _).2 hu_in) (by omega)
      omega
  have hD'R : NestedCover.ReadsBack N D' := by
    intro r hr v hv
    have hr' : r < keptList.length := by rwa [hD'len] at hr
    rw [gateAt_eq_getElem D' r hr] at hv
    have hget : D'.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D keptList[r]).inputs.map remap⟩ := by
      simp [D']
    rw [hget] at hv
    rcases List.mem_map.1 hv with ⟨u, hu, rfl⟩
    have hjlt : keptList[r] < D.gates.length := Finset.mem_range.1 (hsub ((hmem _).1 (List.getElem_mem hr')))
    rw [gateAt_eq_getElem D keptList[r] hjlt] at hu
    exact hremap_lt r hr' u hu
  have hsupp_in : ∀ w < N, remap w = w ∧ supp N D' w = supp N D w := by
    intro w hw
    exact ⟨by simp [remap, hw], by rw [supp_input N D' w hw, supp_input N D w hw]⟩
  have hsupp_gate : ∀ r (hr : r < keptList.length),
      supp N D' (N + r) = supp N D (N + keptList[r]) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      set j := keptList[r]
      have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr)
      have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
      have hgj := hD.2 D.gates[j] (List.getElem_mem hjlt)
      rcases gate_inputs_pair D.gates[j] hgj.2 with ⟨a, b, hab⟩
      have ha_lt : a < N + j := by
        have := hD.1 j hjlt a; rw [gateAt_eq_getElem D j hjlt, hab] at this; exact this (by simp)
      have hb_lt : b < N + j := by
        have := hD.1 j hjlt b; rw [gateAt_eq_getElem D j hjlt, hab] at this; exact this (by simp)
      have hr' : r < D'.gates.length := by rwa [hD'len]
      have hget : D'.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap⟩ := by
        simp [D', j]
      have hinp' : D'.gates[r].inputs = [remap a, remap b] := by
        rw [hget, gateAt_eq_getElem D j hjlt, hab]; simp
      have hra : remap a < N + r := hremap_lt r hr a (by rw [hab]; simp)
      have hrb : remap b < N + r := hremap_lt r hr b (by rw [hab]; simp)
      rw [supp_gate N D' r hr' (remap a) (remap b) (by rw [hget]) hinp' hra hrb]
      rw [supp_gate N D j hjlt a b hgj.1 hab ha_lt hb_lt]
      have h_eq : ∀ u ∈ (D.gates[j]).inputs, supp N D' (remap u) = supp N D u := by
        intro u hu
        by_cases huN : u < N
        · rw [(hsupp_in u huN).1]; exact (hsupp_in u huN).2
        · have hu_in : u - N ∈ keptGates := (hclosed j hjmem hjlt u hu).resolve_left huN
          have hu_lt : u < N + j := by
            have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
          have hidx_lt_r : keptList.idxOf (u - N) < r :=
            idxOf_lt_of_pairwise_lt hpw hr ((hmem _).2 hu_in) (by omega)
          have hidx_len : keptList.idxOf (u - N) < keptList.length := lt_trans hidx_lt_r hr
          have hgetu : keptList[keptList.idxOf (u - N)] = u - N := List.getElem_idxOf hidx_len
          simp only [remap, huN, ↓reduceIte]
          rw [ih (keptList.idxOf (u - N)) hidx_lt_r hidx_len, hgetu]
          have : N + (u - N) = u := by omega
          rw [this]
      rw [h_eq a (by rw [hab]; simp), h_eq b (by rw [hab]; simp)]
  refine ⟨D', remap, hD'le, ⟨hD'R, hD'G⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwN : w < N
    · rw [(hsupp_in w hwN).1]
      exact ⟨by omega, (hsupp_in w hwN).2⟩
    · set j := w - N
      have hjlt : j < D.gates.length := by have := htarg w hw; simp [Circuit.size] at this; omega
      have hadd : N + j = w := by omega
      have hjmem : j ∈ keptGates :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hjlt, w, hw, by rw [hadd]; exact Relation.ReflTransGen.refl⟩
      have hidx : keptList.idxOf j < keptList.length := List.idxOf_lt_length_iff.2 ((hmem j).2 hjmem)
      have hget : keptList[keptList.idxOf j] = j := List.getElem_idxOf hidx
      have hrem : remap w = N + keptList.idxOf j := by simp [remap, hwN, j]
      rw [hrem]
      refine ⟨by simp [Circuit.size, hD'len]; omega, ?_⟩
      rw [hsupp_gate (keptList.idxOf j) hidx, hget, hadd]
  · intro r hr
    have hr' : r < keptList.length := by simpa [Circuit.size, hD'len] using hr
    set j := keptList[r]
    have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr')
    rcases (Finset.mem_filter.1 hjmem).2 with ⟨w, hw, hanc⟩
    refine ⟨w, hw, ?_⟩
    rw [hsupp_gate r hr']
    exact supp_mono_of_anc N D hD hanc
  · intro j0 hj0 hnot
    have hj0_not : j0 ∉ keptGates := by
      intro hm
      rcases (Finset.mem_filter.1 hm).2 with ⟨w, hw, hanc⟩
      exact hnot w hw hanc
    have hss : keptGates ⊆ (Finset.range D.gates.length).erase j0 := by
      intro x hx
      refine Finset.mem_erase.2 ⟨fun heq => hj0_not (heq ▸ hx), hsub hx⟩
    have hc := Finset.card_le_card hss
    have hj0' : j0 < D.gates.length := hj0
    rw [Finset.card_erase_of_mem (Finset.mem_range.2 hj0'), Finset.card_range] at hc
    rw [hD'size]
    simp only [Circuit.size] at hj0 ⊢
    omega
  · intro h level hl0 hlg
    let level' : Nat → Nat := fun w =>
      if w < N then 0
      else if hr : w - N < keptList.length then level (N + keptList[w - N])
      else 0
    refine ⟨level', fun w hw => by simp [level', hw], ?_⟩
    intro r hr
    have hr' : r < keptList.length := by simpa [Circuit.size, hD'len] using hr
    set j := keptList[r]
    have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr')
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
    have hlr : level' (N + r) = level (N + j) := by
      have hnot : ¬ (N + r < N) := by omega
      simp [level', hnot, hr', j]
    rw [hlr]
    refine ⟨(hlg j hjlt).1, ?_⟩
    intro v hv
    have hr'' : r < D'.gates.length := hr
    rw [gateAt_eq_getElem D' r hr''] at hv
    have hget : D'.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap⟩ := by
      simp [D', j]
    rw [hget] at hv
    rcases List.mem_map.1 hv with ⟨u, hu, rfl⟩
    have hul : level u < level (N + j) := (hlg j hjlt).2 u hu
    by_cases huN : u < N
    · have hrem : remap u = u := by simp [remap, huN]
      rw [hrem]
      simp only [level', huN, ↓reduceIte]
      rw [← hl0 u huN]
      exact hul
    · rw [gateAt_eq_getElem D j hjlt] at hu
      have hu_in : u - N ∈ keptGates := (hclosed j hjmem hjlt u hu).resolve_left huN
      have hu_lt : u < N + j := by
        have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
      have hidx : keptList.idxOf (u - N) < keptList.length := List.idxOf_lt_length_iff.2 ((hmem _).2 hu_in)
      have hgetu : keptList[keptList.idxOf (u - N)] = u - N := List.getElem_idxOf hidx
      have hrem : remap u = N + keptList.idxOf (u - N) := by simp [remap, huN]
      rw [hrem]
      have hnot : ¬ (N + keptList.idxOf (u - N) < N) := by omega
      have hsub_eq : N + keptList.idxOf (u - N) - N = keptList.idxOf (u - N) := by omega
      simp only [level', hnot, ↓reduceIte, hsub_eq, hidx, ↓reduceDIte, hgetu]
      have hadd : N + (u - N) = u := by omega
      rwa [hadd]

lemma wdepth_mono_of_anc (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    {u v : Nat} (h : Anc N D u v) : wdepth N D u ≤ wdepth N D v := by
  induction h with
  | refl => exact le_refl _
  | @tail x y _ hxy ih =>
    rcases hxy with ⟨j, hj, rfl, hx⟩
    have hgj := hD.2 D.gates[j] (List.getElem_mem hj)
    rcases gate_inputs_pair D.gates[j] hgj.2 with ⟨a, b, hab⟩
    have ha : a < N + j := by have := hD.1 j hj a; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
    have hb : b < N + j := by have := hD.1 j hj b; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
    rw [wdepth_gate N D j hj a b hab ha hb]
    rw [hab] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega

lemma trim_shallow_of_wdepth (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    (targets : Finset Nat) (htarg : ∀ w ∈ targets, w < N + D.size)
    (h : Nat) (hdep : ∀ w ∈ targets, wdepth N D w ≤ h) :
    ∃ (D' : Circuit) (remap : Nat → Nat),
      D'.size ≤ D.size ∧
      IsOrCirc N D' ∧
      (∀ w ∈ targets, remap w < N + D'.size ∧ supp N D' (remap w) = supp N D w) ∧
      ∃ level : Nat → Nat, (∀ w < N, level w = 0) ∧
        ∀ j < D'.size, level (N + j) ≤ h ∧
          ∀ u ∈ (NestedCover.gateAt D' j).inputs, level u < level (N + j) := by
  classical
  let keptGates : Finset Nat :=
    (Finset.range D.gates.length).filter (fun j => ∃ w ∈ targets, Anc N D (N + j) w)
  let hmax : Nat := max h ((Finset.range D.size).sup (fun j => wdepth N D (N + j)))
  have hl_all : ∀ j < D.size, wdepth N D (N + j) ≤ hmax ∧
      ∀ u ∈ (NestedCover.gateAt D j).inputs, wdepth N D u < wdepth N D (N + j) := by
    intro j hj
    have hgj := hD.2 D.gates[j] (List.getElem_mem hj)
    rcases gate_inputs_pair D.gates[j] hgj.2 with ⟨a, b, hab⟩
    have ha : a < N + j := by have := hD.1 j hj a; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
    have hb : b < N + j := by have := hD.1 j hj b; rw [gateAt_eq_getElem D j hj, hab] at this; exact this (by simp)
    refine ⟨le_trans (Finset.le_sup (f := fun j => wdepth N D (N + j)) (Finset.mem_range.2 hj)) (le_max_right _ _), ?_⟩
    rw [wdepth_gate N D j hj a b hab ha hb, gateAt_eq_getElem D j hj, hab]
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> omega
  rcases trim_circuit_with_level N D hD targets htarg with
    ⟨D', remap, hD'le, hD'Or, hD'cov, hD'sub, _, _⟩
  have hwd_le : ∀ w < N + D'.size, (∃ t ∈ targets, supp N D' w ⊆ supp N D t) → True := fun _ _ _ => trivial
  have hsub : keptGates ⊆ Finset.range D.gates.length := Finset.filter_subset _ _
  have hclosed : ∀ j ∈ keptGates, ∀ hj : j < D.gates.length,
      ∀ u ∈ (D.gates[j]).inputs, u < N ∨ u - N ∈ keptGates := by
    intro j hjmem hjlt u hu
    by_cases huN : u < N
    · exact Or.inl huN
    · right
      have hu_lt : u < N + j := by have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
      have huj : u - N < D.gates.length := by omega
      have hdir : DirectDep N D (N + (u - N)) (N + j) := by
        refine ⟨j, hjlt, rfl, ?_⟩
        have : N + (u - N) = u := by omega
        rwa [this]
      rcases (Finset.mem_filter.1 hjmem).2 with ⟨w, hw, hanc⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 huj, w, hw, Relation.ReflTransGen.head hdir hanc⟩
  let keptList : List Nat := keptGates.sort (· ≤ ·)
  have hlen : keptList.length = keptGates.card := Finset.length_sort (· ≤ ·)
  have hmem : ∀ j, j ∈ keptList ↔ j ∈ keptGates := fun j => Finset.mem_sort (· ≤ ·)
  have hnd : keptList.Nodup := keptGates.sort_nodup (· ≤ ·)
  have hpw_le : keptList.Pairwise (· ≤ ·) := Finset.pairwise_sort keptGates (· ≤ ·)
  have hpw : keptList.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpw_le ⊢
    intro i j hi hj hij
    have hle := hpw_le i j hi hj hij
    have hne : keptList[i] ≠ keptList[j] := fun heq =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnd).1 heq)
    omega
  let remap2 : Nat → Nat := fun w => if w < N then w else N + keptList.idxOf (w - N)
  let D2 : Circuit := ⟨keptList.map (fun j => ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap2⟩), 0⟩
  have hD2len : D2.gates.length = keptList.length := by simp [D2]
  have hD2le : D2.size ≤ D.size := by
    simp only [Circuit.size, hD2len, hlen]; simpa using Finset.card_le_card hsub
  have hD2G : ∀ g ∈ D2.gates, g.op = GateOp.or ∧ g.inputs.length = 2 := by
    intro g hg
    rcases List.mem_map.1 hg with ⟨j, hjmem, rfl⟩
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub ((hmem j).1 hjmem))
    have hgj := hD.2 D.gates[j] (List.getElem_mem hjlt)
    refine ⟨rfl, ?_⟩
    rw [List.length_map, gateAt_eq_getElem D j hjlt]
    exact hgj.2
  have hrem2_lt : ∀ r (hr : r < keptList.length),
      ∀ u ∈ (D.gates[keptList[r]]'(Finset.mem_range.1 (hsub ((hmem _).1 (List.getElem_mem hr))))).inputs,
        remap2 u < N + r := by
    intro r hr u hu
    set j := keptList[r]
    have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr)
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
    have hu_lt : u < N + j := by have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
    by_cases huN : u < N
    · simp only [remap2, huN, ↓reduceIte]; omega
    · simp only [remap2, huN, ↓reduceIte]
      have hu_in : u - N ∈ keptGates := (hclosed j hjmem hjlt u hu).resolve_left huN
      have hidx : keptList.idxOf (u - N) < r :=
        idxOf_lt_of_pairwise_lt hpw hr ((hmem _).2 hu_in) (by omega)
      omega
  have hD2R : NestedCover.ReadsBack N D2 := by
    intro r hr v hv
    have hr' : r < keptList.length := by rwa [hD2len] at hr
    rw [gateAt_eq_getElem D2 r hr] at hv
    have hget : D2.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D keptList[r]).inputs.map remap2⟩ := by simp [D2]
    rw [hget] at hv
    rcases List.mem_map.1 hv with ⟨u, hu, rfl⟩
    have hjlt : keptList[r] < D.gates.length := Finset.mem_range.1 (hsub ((hmem _).1 (List.getElem_mem hr')))
    rw [gateAt_eq_getElem D keptList[r] hjlt] at hu
    exact hrem2_lt r hr' u hu
  have hsupp_in : ∀ w < N, remap2 w = w ∧ supp N D2 w = supp N D w := by
    intro w hw; exact ⟨by simp [remap2, hw], by rw [supp_input N D2 w hw, supp_input N D w hw]⟩
  have hsupp_gate : ∀ r (hr : r < keptList.length),
      supp N D2 (N + r) = supp N D (N + keptList[r]) := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      set j := keptList[r]
      have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr)
      have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
      have hgj := hD.2 D.gates[j] (List.getElem_mem hjlt)
      rcases gate_inputs_pair D.gates[j] hgj.2 with ⟨a, b, hab⟩
      have ha_lt : a < N + j := by have := hD.1 j hjlt a; rw [gateAt_eq_getElem D j hjlt, hab] at this; exact this (by simp)
      have hb_lt : b < N + j := by have := hD.1 j hjlt b; rw [gateAt_eq_getElem D j hjlt, hab] at this; exact this (by simp)
      have hr' : r < D2.gates.length := by rwa [hD2len]
      have hget : D2.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap2⟩ := by simp [D2, j]
      have hinp' : D2.gates[r].inputs = [remap2 a, remap2 b] := by
        rw [hget, gateAt_eq_getElem D j hjlt, hab]; simp
      have hra : remap2 a < N + r := hrem2_lt r hr a (by rw [hab]; simp)
      have hrb : remap2 b < N + r := hrem2_lt r hr b (by rw [hab]; simp)
      rw [supp_gate N D2 r hr' (remap2 a) (remap2 b) (by rw [hget]) hinp' hra hrb]
      rw [supp_gate N D j hjlt a b hgj.1 hab ha_lt hb_lt]
      have h_eq : ∀ u ∈ (D.gates[j]).inputs, supp N D2 (remap2 u) = supp N D u := by
        intro u hu
        by_cases huN : u < N
        · rw [(hsupp_in u huN).1]; exact (hsupp_in u huN).2
        · have hu_in : u - N ∈ keptGates := (hclosed j hjmem hjlt u hu).resolve_left huN
          have hu_lt : u < N + j := by have := hD.1 j hjlt u; rw [gateAt_eq_getElem D j hjlt] at this; exact this hu
          have hidx_lt_r : keptList.idxOf (u - N) < r :=
            idxOf_lt_of_pairwise_lt hpw hr ((hmem _).2 hu_in) (by omega)
          have hidx_len : keptList.idxOf (u - N) < keptList.length := lt_trans hidx_lt_r hr
          have hgetu : keptList[keptList.idxOf (u - N)] = u - N := List.getElem_idxOf hidx_len
          simp only [remap2, huN, ↓reduceIte]
          rw [ih (keptList.idxOf (u - N)) hidx_lt_r hidx_len, hgetu]
          have : N + (u - N) = u := by omega
          rw [this]
      rw [h_eq a (by rw [hab]; simp), h_eq b (by rw [hab]; simp)]
  let level' : Nat → Nat := fun w =>
    if w < N then 0
    else if hr : w - N < keptList.length then wdepth N D (N + keptList[w - N])
    else 0
  refine ⟨D2, remap2, hD2le, ⟨hD2R, hD2G⟩, ?_, level', fun w hw => by simp [level', hw], ?_⟩
  · intro w hw
    by_cases hwN : w < N
    · rw [(hsupp_in w hwN).1]; exact ⟨by omega, (hsupp_in w hwN).2⟩
    · set j := w - N
      have hjlt : j < D.gates.length := by have := htarg w hw; simp [Circuit.size] at this; omega
      have hadd : N + j = w := by omega
      have hjmem : j ∈ keptGates :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hjlt, w, hw, by rw [hadd]; exact Relation.ReflTransGen.refl⟩
      have hidx : keptList.idxOf j < keptList.length := List.idxOf_lt_length_iff.2 ((hmem j).2 hjmem)
      have hget : keptList[keptList.idxOf j] = j := List.getElem_idxOf hidx
      have hrem : remap2 w = N + keptList.idxOf j := by simp [remap2, hwN, j]
      rw [hrem]
      refine ⟨by simp [Circuit.size, hD2len]; omega, ?_⟩
      rw [hsupp_gate (keptList.idxOf j) hidx, hget, hadd]
  · intro r hr
    have hr' : r < keptList.length := by simpa [Circuit.size, hD2len] using hr
    set j := keptList[r]
    have hjmem : j ∈ keptGates := (hmem j).1 (List.getElem_mem hr')
    have hjlt : j < D.gates.length := Finset.mem_range.1 (hsub hjmem)
    have hlr : level' (N + r) = wdepth N D (N + j) := by
      have hnot : ¬ (N + r < N) := by omega
      simp [level', hnot, hr', j]
    rw [hlr]
    rcases (Finset.mem_filter.1 hjmem).2 with ⟨w, hw, hanc⟩
    refine ⟨le_trans (wdepth_mono_of_anc N D hD hanc) (hdep w hw), ?_⟩
    intro v hv
    have hr'' : r < D2.gates.length := hr
    rw [gateAt_eq_getElem D2 r hr''] at hv
    have hget : D2.gates[r] = ⟨GateOp.or, (NestedCover.gateAt D j).inputs.map remap2⟩ := by simp [D2, j]
    rw [hget] at hv
    rcases List.mem_map.1 hv with ⟨u, hu, rfl⟩
    have hul : wdepth N D u < wdepth N D (N + j) := (hl_all j hjlt).2 u hu
    by_cases huN : u < N
    · have hrem : remap2 u = u := by simp [remap2, huN]
      rw [hrem]
      simp only [level', huN, ↓reduceIte]
      rw [← wdepth_input N D u huN]
      exact hul
    · rw [gateAt_eq_getElem D j hjlt] at hu
      have hu_in : u - N ∈ keptGates := (hclosed j hjmem hjlt u hu).resolve_left huN
      have hidx : keptList.idxOf (u - N) < keptList.length := List.idxOf_lt_length_iff.2 ((hmem _).2 hu_in)
      have hgetu : keptList[keptList.idxOf (u - N)] = u - N := List.getElem_idxOf hidx
      have hrem : remap2 u = N + keptList.idxOf (u - N) := by simp [remap2, huN]
      rw [hrem]
      have hnot : ¬ (N + keptList.idxOf (u - N) < N) := by omega
      have hsub_eq : N + keptList.idxOf (u - N) - N = keptList.idxOf (u - N) := by omega
      simp only [level', hnot, ↓reduceIte, hsub_eq, hidx, ↓reduceDIte, hgetu]
      have hadd : N + (u - N) = u := by omega
      rwa [hadd]

lemma erase_inputs (N M : Nat) (D : Circuit) (hD : IsOrCirc N D)
    (emb : Fin M ↪ Fin N) :
    let keepSet : Finset (Fin N) := Finset.univ.map emb
    let proj : Nat → Finset (Fin M) := fun w => Finset.univ.filter (fun m : Fin M => emb m ∈ supp N D w)
    let bypass : Finset Nat := (Finset.range D.gates.length).filter (fun j =>
      ∀ a b, (NestedCover.gateAt D j).inputs = [a, b] → proj a = ∅ ∨ proj b = ∅)
    ∃ (D' : Circuit) (f : Nat → Nat),
      D'.size + bypass.card = D.size ∧
      IsOrCirc M D' ∧
      ∀ w < N + D.size, (proj w).Nonempty →
        f w < M + D'.size ∧ supp M D' (f w) = proj w := by
  classical
  intro keepSet proj bypass
  have hbuild : ∀ t (ht : t ≤ D.gates.length),
      ∃ (Dt : Circuit) (f : Nat → Nat),
        Dt.size + ((Finset.range t).filter (fun j =>
          ∀ a b, (NestedCover.gateAt D j).inputs = [a, b] → proj a = ∅ ∨ proj b = ∅)).card = t ∧
        IsOrCirc M Dt ∧
        ∀ w < N + t, (proj w).Nonempty →
          f w < M + Dt.size ∧ supp M Dt (f w) = proj w := by
    intro t
    induction t with
    | zero =>
      intro _
      let f0 : Nat → Nat := fun w =>
        if h : ∃ m : Fin M, (emb m).val = w then (Classical.choose h).val else 0
      refine ⟨⟨[], 0⟩, f0, by simp [Circuit.size], ⟨by intro j hj; simp at hj, by simp⟩, ?_⟩
      intro w hw hne
      rcases hne with ⟨m, hm⟩
      have hm' : emb m ∈ supp N D w := (Finset.mem_filter.1 hm).2
      rw [supp_input N D w hw, Finset.mem_singleton] at hm'
      have hex : ∃ m' : Fin M, (emb m').val = w := ⟨m, congrArg Fin.val hm'⟩
      have hch := Classical.choose_spec hex
      have hmeq : Classical.choose hex = m := emb.injective (Fin.ext (by rw [hch, hm']))
      have hf0 : f0 w = m.val := by simp [f0, hex, hmeq]
      rw [hf0]
      refine ⟨by simp [Circuit.size], ?_⟩
      rw [supp_input M ⟨[], 0⟩ m.val m.isLt]
      ext m'
      simp only [Finset.mem_singleton, proj, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [supp_input N D w hw, Finset.mem_singleton]
      constructor
      · intro h; subst h; exact hm'
      · intro h; exact emb.injective (h.trans hm'.symm)
    | succ t ih =>
      intro ht
      rcases ih (by omega) with ⟨Dt, ft, htsz, htD, htf⟩
      have htlt : t < D.gates.length := by omega
      have hgt := hD.2 D.gates[t] (List.getElem_mem htlt)
      rcases gate_inputs_pair D.gates[t] hgt.2 with ⟨a, b, hab⟩
      have ha : a < N + t := by
        have := hD.1 t htlt a; rw [gateAt_eq_getElem D t htlt, hab] at this; exact this (by simp)
      have hb : b < N + t := by
        have := hD.1 t htlt b; rw [gateAt_eq_getElem D t htlt, hab] at this; exact this (by simp)
      have hsupp_t : supp N D (N + t) = supp N D a ∪ supp N D b :=
        supp_gate N D t htlt a b hgt.1 hab ha hb
      have hproj_t : proj (N + t) = proj a ∪ proj b := by
        ext m; simp [proj, hsupp_t]
      have hbyp_iff : (∀ a' b', (NestedCover.gateAt D t).inputs = [a', b'] → proj a' = ∅ ∨ proj b' = ∅) ↔
          (proj a = ∅ ∨ proj b = ∅) := by
        rw [gateAt_eq_getElem D t htlt, hab]
        constructor
        · intro h; exact h a b rfl
        · intro h a' b' heq
          simp only [List.cons.injEq, and_true] at heq
          rcases heq with ⟨rfl, rfl⟩
          exact h
      have hcard_step : ((Finset.range (t + 1)).filter (fun j =>
          ∀ a' b', (NestedCover.gateAt D j).inputs = [a', b'] → proj a' = ∅ ∨ proj b' = ∅)).card =
          ((Finset.range t).filter (fun j =>
          ∀ a' b', (NestedCover.gateAt D j).inputs = [a', b'] → proj a' = ∅ ∨ proj b' = ∅)).card +
          (if proj a = ∅ ∨ proj b = ∅ then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hcond : proj a = ∅ ∨ proj b = ∅
        · have hcond' : ∀ a' b', (NestedCover.gateAt D t).inputs = [a', b'] → proj a' = ∅ ∨ proj b' = ∅ :=
            hbyp_iff.2 hcond
          rw [if_pos hcond', if_pos hcond, Finset.card_insert_of_notMem]
          simp
        · have hcond' : ¬ (∀ a' b', (NestedCover.gateAt D t).inputs = [a', b'] → proj a' = ∅ ∨ proj b' = ∅) :=
            fun h => hcond (hbyp_iff.1 h)
          rw [if_neg hcond', if_neg hcond]
          omega
      by_cases hpa : proj a = ∅
      · refine ⟨Dt, fun w => if w = N + t then ft b else ft w, ?_, htD, ?_⟩
        · rw [hcard_step, if_pos (Or.inl hpa)]; omega
        · intro w hw hne
          by_cases hwt : w = N + t
          · subst hwt
            have hpt : proj (N + t) = proj b := by rw [hproj_t, hpa, Finset.empty_union]
            rw [hpt] at hne ⊢
            simp only [↓reduceIte]
            exact htf b hb hne
          · simp only [hwt, ↓reduceIte]
            exact htf w (by omega) hne
      · by_cases hpb : proj b = ∅
        · refine ⟨Dt, fun w => if w = N + t then ft a else ft w, ?_, htD, ?_⟩
          · rw [hcard_step, if_pos (Or.inr hpb)]; omega
          · intro w hw hne
            by_cases hwt : w = N + t
            · subst hwt
              have hpt : proj (N + t) = proj a := by rw [hproj_t, hpb, Finset.union_empty]
              rw [hpt] at hne ⊢
              simp only [↓reduceIte]
              exact htf a ha hne
            · simp only [hwt, ↓reduceIte]
              exact htf w (by omega) hne
        · have hnea : (proj a).Nonempty := Finset.nonempty_iff_ne_empty.2 hpa
          have hneb : (proj b).Nonempty := Finset.nonempty_iff_ne_empty.2 hpb
          have hfa := htf a ha hnea
          have hfb := htf b hb hneb
          have happ := append_one_or M Dt htD (ft a) (ft b) hfa.1 hfb.1
          set Dt1 : Circuit := ⟨Dt.gates ++ [⟨GateOp.or, [ft a, ft b]⟩], 0⟩
          rcases happ with ⟨h1sz, h1D, h1old, h1new, _⟩
          refine ⟨Dt1, fun w => if w = N + t then M + Dt.size else ft w, ?_, h1D, ?_⟩
          · have hnot : ¬ (proj a = ∅ ∨ proj b = ∅) := by tauto
            rw [hcard_step, if_neg hnot]; omega
          · intro w hw hne
            by_cases hwt : w = N + t
            · subst hwt
              simp only [↓reduceIte]
              refine ⟨by omega, ?_⟩
              rw [h1new, hfa.2, hfb.2, hproj_t]
            · simp only [hwt, ↓reduceIte]
              have hr := htf w (by omega) hne
              exact ⟨by omega, by rw [(h1old _ hr.1).1, hr.2]⟩
  simpa [bypass, Circuit.size] using hbuild D.gates.length (le_refl _)

def MakesOmissions (n : Nat) (D : Circuit) : Prop :=
  IsOrCirc n D ∧ ∀ i : Fin n, ∃ w < n + D.size, supp n D w = Finset.univ.erase i

lemma omissions_lb : ∀ n : Nat, 3 ≤ n → ∀ D : Circuit, MakesOmissions n D → 3 * n ≤ D.size + 6 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn D ⟨hD, hcov⟩
    by_cases hn3 : n = 2
    · subst hn3
      let wOf : Fin 3 → Nat := fun i => Classical.choose (hcov i)
      have hw_lt : ∀ i, wOf i < 3 + D.size := fun i => (Classical.choose_spec (hcov i)).1
      have hw_supp : ∀ i, supp 3 D (wOf i) = Finset.univ.erase i := fun i => (Classical.choose_spec (hcov i)).2
      have hw_ge : ∀ i, 3 ≤ wOf i := by
        intro i
        by_contra hlt
        have h1 : (supp 3 D (wOf i)).card = 1 := by
          rw [supp_input 3 D (wOf i) (Nat.lt_of_not_le hlt)]; simp
        rw [hw_supp i, Finset.card_erase_of_mem (Finset.mem_univ i)] at h1
        simp at h1
      let idxOf : Fin 3 → Nat := fun i => wOf i - 3
      have hinj : Function.Injective idxOf := by
        intro i j heq
        have hgi := hw_ge i
        have hgj := hw_ge j
        have hweq : wOf i = wOf j := by dsimp [idxOf] at heq; omega
        have hse : (Finset.univ.erase i : Finset (Fin 3)) = Finset.univ.erase j := by
          rw [← hw_supp i, ← hw_supp j, hweq]
        by_contra hne
        have : i ∈ (Finset.univ.erase j : Finset (Fin 3)) := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
        rw [← hse] at this
        exact (Finset.mem_erase.1 this).1 rfl
      have hsub : Finset.univ.image idxOf ⊆ Finset.range D.size := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
        have hlt := hw_lt i
        have hge := hw_ge i
        exact Finset.mem_range.2 (by dsimp [idxOf]; omega)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_range] at hc
      omega
    · have hn_ge : 3 ≤ n := by omega
      let x : Fin (n + 1) := Fin.last n
      let wOf : Fin (n + 1) → Nat := fun i => Classical.choose (hcov i)
      have hw_lt : ∀ i, wOf i < n + 1 + D.size := fun i => (Classical.choose_spec (hcov i)).1
      have hw_supp : ∀ i, supp (n + 1) D (wOf i) = Finset.univ.erase i := fun i => (Classical.choose_spec (hcov i)).2
      have hwx_ge : n + 1 ≤ wOf x := by
        by_contra hlt
        have h1 : (supp (n + 1) D (wOf x)).card = 1 := by
          rw [supp_input (n + 1) D (wOf x) (Nat.lt_of_not_le hlt)]; simp
        rw [hw_supp x, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at h1
        omega
      let targs : Finset Nat := (Finset.univ.erase x).image wOf
      have htarg_lt : ∀ w ∈ targs, w < n + 1 + D.size := by
        intro w hw
        rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩
        exact hw_lt i
      rcases trim_circuit_with_level (n + 1) D hD targs htarg_lt with
        ⟨D1, remap, _, hD1, hD1cov, _, hD1drop, _⟩
      have hwx_not_anc : ∀ w ∈ targs, ¬ Anc (n + 1) D (n + 1 + (wOf x - (n + 1))) w := by
        intro w hw hanc
        rcases Finset.mem_image.1 hw with ⟨i, hi, rfl⟩
        have hne : i ≠ x := (Finset.mem_erase.1 hi).1
        have hadd : n + 1 + (wOf x - (n + 1)) = wOf x := by omega
        rw [hadd] at hanc
        have hsub := supp_mono_of_anc (n + 1) D hD hanc
        rw [hw_supp x, hw_supp i] at hsub
        have : i ∈ (Finset.univ.erase x : Finset (Fin (n + 1))) := Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
        exact (Finset.mem_erase.1 (hsub this)).1 rfl
      have hD1_sz : D1.size + 1 ≤ D.size :=
        hD1drop (wOf x - (n + 1)) (by have := hw_lt x; omega) hwx_not_anc
      have hD1_om : ∀ i : Fin n, ∃ w < n + 1 + D1.size, supp (n + 1) D1 w = Finset.univ.erase i.castSucc := by
        intro i
        have hne : i.castSucc ≠ x := Fin.castSucc_ne_last i
        have hm : wOf i.castSucc ∈ targs :=
          Finset.mem_image.2 ⟨i.castSucc, Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, rfl⟩
        rcases hD1cov _ hm with ⟨hlt, hsupp⟩
        exact ⟨remap (wOf i.castSucc), hlt, by rw [hsupp, hw_supp]⟩
      let emb : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
      let proj : Nat → Finset (Fin n) := fun w => Finset.univ.filter (fun m : Fin n => emb m ∈ supp (n + 1) D1 w)
      let bypass : Finset Nat := (Finset.range D1.gates.length).filter (fun j =>
        ∀ a b, (NestedCover.gateAt D1 j).inputs = [a, b] → proj a = ∅ ∨ proj b = ∅)
      have hproj_empty_iff : ∀ w < n + 1 + D1.size, proj w = ∅ ↔ supp (n + 1) D1 w = {x} := by
        intro w hw
        constructor
        · intro hemp
          have hne := supp_nonempty (n + 1) D1 hD1 w hw
          ext l
          simp only [Finset.mem_singleton]
          constructor
          · intro hl
            by_contra hnex
            have hl_lt : l.val < n := by
              have := l.isLt
              have hval : l.val ≠ n := fun hv => hnex (Fin.ext (by simp [x, hv]))
              omega
            have hm : (⟨l.val, hl_lt⟩ : Fin n) ∈ proj w := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              convert hl using 1
              exact Fin.ext rfl
            rw [hemp] at hm
            simp at hm
          · intro hl; subst hl
            rcases hne with ⟨l, hl⟩
            by_cases hlx : l = x
            · rwa [hlx] at hl
            · exfalso
              have hl_lt : l.val < n := by
                have := l.isLt
                have hval : l.val ≠ n := fun hv => hlx (Fin.ext (by simp [x, hv]))
                omega
              have hm : (⟨l.val, hl_lt⟩ : Fin n) ∈ proj w := by
                refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                convert hl using 1
                exact Fin.ext rfl
              rw [hemp] at hm
              simp at hm
        · intro hsing
          ext m
          simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hsing, Finset.mem_singleton]
          exact Fin.castSucc_ne_last m
      let bad : Finset Nat := (Finset.range D1.gates.length).filter (fun j =>
        supp (n + 1) D1 (n + 1 + j) ≠ {x} ∧
        ∃ a b, (NestedCover.gateAt D1 j).inputs = [a, b] ∧
          (supp (n + 1) D1 a = {x} ∨ supp (n + 1) D1 b = {x}))
      have hbad_sub : bad ⊆ bypass := by
        intro j hj
        rcases Finset.mem_filter.1 hj with ⟨hr, _, a, b, hab, hsing⟩
        refine Finset.mem_filter.2 ⟨hr, fun a' b' hab' => ?_⟩
        rw [hab] at hab'
        simp only [List.cons.injEq, and_true] at hab'
        rcases hab' with ⟨rfl, rfl⟩
        have hjlt : j < D1.gates.length := Finset.mem_range.1 hr
        have ha : a < n + 1 + j := by have := hD1.1 j hjlt a; rw [hab] at this; exact this (by simp)
        have hb : b < n + 1 + j := by have := hD1.1 j hjlt b; rw [hab] at this; exact this (by simp)
        rcases hsing with h1 | h2
        · exact Or.inl ((hproj_empty_iff a (by simp [Circuit.size]; omega)).2 h1)
        · exact Or.inr ((hproj_empty_iff b (by simp [Circuit.size]; omega)).2 h2)
      have hbad_ge2 : 2 ≤ bad.card := by
        by_contra hlt2
        by_cases h0 : bad.card = 0
        · have hzero : ∀ w < n + 1 + D1.size, x ∈ supp (n + 1) D1 w → supp (n + 1) D1 w = {x} := by
            intro w
            induction w using Nat.strong_induction_on with
            | ind w ihw =>
              intro hw hx
              by_cases hwN : w < n + 1
              · rw [supp_input (n + 1) D1 w hwN] at hx ⊢
                rw [Finset.mem_singleton] at hx
                rw [hx]
              · set j := w - (n + 1)
                have hj : j < D1.gates.length := by simp [Circuit.size] at hw; omega
                have hwj : w = n + 1 + j := by omega
                have hgj := hD1.2 D1.gates[j] (List.getElem_mem hj)
                rcases gate_inputs_pair D1.gates[j] hgj.2 with ⟨a, b, hab⟩
                have ha : a < n + 1 + j := by
                  have := hD1.1 j hj a; rw [gateAt_eq_getElem D1 j hj, hab] at this; exact this (by simp)
                have hb : b < n + 1 + j := by
                  have := hD1.1 j hj b; rw [gateAt_eq_getElem D1 j hj, hab] at this; exact this (by simp)
                rw [hwj, supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb] at hx ⊢
                by_contra hne_sing
                have hjbad : j ∈ bad := by
                  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_, a, b,
                    by rw [gateAt_eq_getElem D1 j hj, hab], ?_⟩
                  · rw [supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb]; exact hne_sing
                  · rcases Finset.mem_union.1 hx with hxa | hxb
                    · exact Or.inl (ihw a (by omega) (by simp [Circuit.size]; omega) hxa)
                    · exact Or.inr (ihw b (by omega) (by simp [Circuit.size]; omega) hxb)
                have hpos : 0 < bad.card := Finset.card_pos.2 ⟨j, hjbad⟩
                omega
          rcases hD1_om ⟨0, by omega⟩ with ⟨w, hw, hws⟩
          have hx : x ∈ supp (n + 1) D1 w := by
            rw [hws]; exact Finset.mem_erase.2 ⟨(Fin.castSucc_ne_last _).symm, Finset.mem_univ _⟩
          have hsing := hzero w hw hx
          have hc : (supp (n + 1) D1 w).card = 1 := by rw [hsing]; simp
          rw [hws, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc
          omega
        · have h1 : bad.card = 1 := by omega
          rcases Finset.card_eq_one.1 h1 with ⟨j0, hj0eq⟩
          have hj0mem : j0 ∈ bad := by rw [hj0eq]; simp
          rcases Finset.mem_filter.1 hj0mem with ⟨hj0r, hj0ne, _, _, _, _⟩
          have hj0lt : j0 < D1.gates.length := Finset.mem_range.1 hj0r
          have hproj_ne : (proj (n + 1 + j0)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            exact hj0ne ((hproj_empty_iff (n + 1 + j0) (by simp [Circuit.size]; omega)).1 hemp)
          rcases hproj_ne with ⟨u, hu⟩
          have hu_in : u.castSucc ∈ supp (n + 1) D1 (n + 1 + j0) := (Finset.mem_filter.1 hu).2
          have hforces : ∀ w < n + 1 + D1.size,
              x ∈ supp (n + 1) D1 w → supp (n + 1) D1 w ≠ {x} → u.castSucc ∈ supp (n + 1) D1 w := by
            intro w
            induction w using Nat.strong_induction_on with
            | ind w ihw =>
              intro hw hx hne
              by_cases hwN : w < n + 1
              · exfalso
                rw [supp_input (n + 1) D1 w hwN] at hx hne
                rw [Finset.mem_singleton] at hx
                exact hne (by rw [hx])
              · set j := w - (n + 1)
                have hj : j < D1.gates.length := by simp [Circuit.size] at hw; omega
                have hwj : w = n + 1 + j := by omega
                have hgj := hD1.2 D1.gates[j] (List.getElem_mem hj)
                rcases gate_inputs_pair D1.gates[j] hgj.2 with ⟨a, b, hab⟩
                have ha : a < n + 1 + j := by
                  have := hD1.1 j hj a; rw [gateAt_eq_getElem D1 j hj, hab] at this; exact this (by simp)
                have hb : b < n + 1 + j := by
                  have := hD1.1 j hj b; rw [gateAt_eq_getElem D1 j hj, hab] at this; exact this (by simp)
                rw [hwj, supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb] at hx hne ⊢
                rcases Finset.mem_union.1 hx with hxa | hxb
                · by_cases has : supp (n + 1) D1 a = {x}
                  · have hjmem : j ∈ bad := by
                      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_, a, b,
                        by rw [gateAt_eq_getElem D1 j hj, hab], Or.inl has⟩
                      rw [supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb]; exact hne
                    rw [hj0eq, Finset.mem_singleton] at hjmem
                    subst hjmem
                    rwa [← supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb]
                  · exact Finset.mem_union_left _ (ihw a (by omega) (by simp [Circuit.size]; omega) hxa has)
                · by_cases hbs : supp (n + 1) D1 b = {x}
                  · have hjmem : j ∈ bad := by
                      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_, a, b,
                        by rw [gateAt_eq_getElem D1 j hj, hab], Or.inr hbs⟩
                      rw [supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb]; exact hne
                    rw [hj0eq, Finset.mem_singleton] at hjmem
                    subst hjmem
                    rwa [← supp_gate (n + 1) D1 j hj a b hgj.1 hab ha hb]
                  · exact Finset.mem_union_right _ (ihw b (by omega) (by simp [Circuit.size]; omega) hxb hbs)
          rcases hD1_om u with ⟨w, hw, hws⟩
          have hx : x ∈ supp (n + 1) D1 w := by
            rw [hws]; exact Finset.mem_erase.2 ⟨(Fin.castSucc_ne_last u).symm, Finset.mem_univ _⟩
          have hne : supp (n + 1) D1 w ≠ {x} := by
            intro hsing
            have hc : (supp (n + 1) D1 w).card = 1 := by rw [hsing]; simp
            rw [hws, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc
            omega
          have hu_mem := hforces w hw hx hne
          rw [hws] at hu_mem
          exact (Finset.mem_erase.1 hu_mem).1 rfl
      have hbyp_ge2 : 2 ≤ bypass.card := le_trans hbad_ge2 (Finset.card_le_card hbad_sub)
      rcases erase_inputs (n + 1) n D1 hD1 emb with ⟨D2, f2, hD2sz, hD2, hD2cov⟩
      have hD2_om : MakesOmissions n D2 := by
        refine ⟨hD2, fun i => ?_⟩
        rcases hD1_om i with ⟨w, hw, hws⟩
        have hproj_eq : proj w = Finset.univ.erase i := by
          ext m
          simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hws]
          simp [emb, Fin.castSucc_inj]
        have hne : (proj w).Nonempty := by
          rw [hproj_eq]
          refine ⟨⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
          intro h; have hv := congrArg Fin.val h; dsimp at hv
          by_cases hl : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hl] at hv; omega
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
        rcases hD2cov w hw hne with ⟨hlt, hsupp⟩
        change supp n D2 (f2 w) = proj w at hsupp
        exact ⟨f2 w, hlt, by rw [hsupp, hproj_eq]⟩
      have hih := ih hn_ge D2 hD2_om
      change D2.size + bypass.card = D1.size at hD2sz
      omega

def fullWord (n : Nat) (i : Fin n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun l : Fin (2 * n) =>
    ∃ j : Fin n, l.val = 2 * j.val + (if j = i then 1 else 0))

lemma mem_fullWord (n : Nat) (i : Fin n) (l : Fin (2 * n)) :
    l ∈ fullWord n i ↔ (l.val % 2 = 1 ∧ l.val / 2 = i.val) ∨ (l.val % 2 = 0 ∧ l.val / 2 ≠ i.val) := by
  simp only [fullWord, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · left; subst hji; simp only [↓reduceIte] at hj; omega
    · right; simp only [hji, ↓reduceIte, Nat.add_zero] at hj
      exact ⟨by omega, fun h => hji (Fin.ext (by omega))⟩
  · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
    · exact ⟨i, by simp only [↓reduceIte]; omega⟩
    · refine ⟨⟨l.val / 2, by omega⟩, ?_⟩
      have hne : (⟨l.val / 2, by omega⟩ : Fin n) ≠ i := fun h => hd (congrArg Fin.val h)
      simp only [hne, ↓reduceIte, Nat.add_zero]
      omega

lemma fullWord_card (n : Nat) (i : Fin n) : (fullWord n i).card = n := by
  have heq : fullWord n i = Finset.univ.image (fun j : Fin n =>
      (⟨2 * j.val + if j = i then 1 else 0, by split_ifs <;> omega⟩ : Fin (2 * n))) := by
    ext l
    simp only [fullWord, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, hj.symm⟩
    · rintro ⟨j, hj⟩; exact ⟨j, hj.symm⟩
  rw [heq, Finset.card_image_of_injective, Finset.card_fin]
  intro j1 j2 h
  have hv := congrArg Fin.val h
  dsimp at hv
  split_ifs at hv <;> exact Fin.ext (by omega)

lemma pos_mem_fullWord (n : Nat) (i z : Fin n) :
    (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ fullWord n z ↔ i = z := by
  rw [mem_fullWord]
  constructor
  · rintro (⟨_, hd⟩ | ⟨hm, _⟩)
    · dsimp at hd; exact Fin.ext (by omega)
    · dsimp at hm; omega
  · rintro rfl
    left; dsimp; exact ⟨by omega, by omega⟩

lemma neg_mem_fullWord (n : Nat) (i z : Fin n) :
    (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ∈ fullWord n z ↔ i ≠ z := by
  rw [mem_fullWord]
  constructor
  · rintro (⟨hm, _⟩ | ⟨_, hd⟩)
    · dsimp at hm; omega
    · dsimp at hd; intro h; apply hd; subst h; omega
  · intro hne
    right
    dsimp
    exact ⟨by omega, fun h => hne (Fin.ext (by omega))⟩

lemma le_foldr_max {α : Type*} (l : List α) (f : α → Nat) {x : α} (hx : x ∈ l) :
    f x ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.foldr_cons]
    rcases hx with rfl | hrest
    · exact le_max_left _ _
    · exact le_trans (ih hrest) (le_max_right _ _)

lemma foldr_max_eq_zero {α : Type*} (l : List α) (f : α → Nat) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).foldr max 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.foldr_cons, hf a (by simp), ih (fun x hx => hf x (by simp [hx])), max_self]

lemma build_or_tree (N : Nat) (D : Circuit) (hD : IsOrCirc N D) :
    ∀ (k : Nat) (xs : List Nat), 1 ≤ xs.length → xs.length ≤ 2 ^ k →
      (∀ u ∈ xs, u < N + D.size) →
      ∃ (D' : Circuit) (root : Nat),
        D'.size = D.size + (xs.length - 1) ∧
        IsOrCirc N D' ∧
        (∀ w < N + D.size, supp N D' w = supp N D w ∧ wdepth N D' w = wdepth N D w) ∧
        root < N + D'.size ∧
        (∀ l : Fin N, l ∈ supp N D' root ↔ ∃ u ∈ xs, l ∈ supp N D u) ∧
        wdepth N D' root ≤ (xs.map (wdepth N D)).foldr max 0 + k := by
  intro k
  induction k generalizing D with
  | zero =>
    intro xs h1 h2 hxs
    match xs with
    | [u] =>
      refine ⟨D, u, by simp, hD, fun _ _ => ⟨rfl, rfl⟩, hxs u (by simp), ?_, ?_⟩
      · intro l; simp
      · simp
    | [] => simp at h1
    | _ :: _ :: _ => simp at h2
  | succ k ih =>
    intro xs h1 h2 hxs
    by_cases hle : xs.length ≤ 2 ^ k
    · rcases ih D hD xs h1 hle hxs with ⟨D', root, hsz, hD', hold, hrt, hsupp, hdep⟩
      exact ⟨D', root, hsz, hD', hold, hrt, hsupp, by omega⟩
    · set m := xs.length / 2
      set L := xs.take m
      set R := xs.drop m
      have hLR : L ++ R = xs := List.take_append_drop m xs
      have hLlen : L.length = m := by simp [L]; omega
      have hRlen : R.length = xs.length - m := by simp [R]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hL1 : 1 ≤ L.length := by rw [hLlen]; omega
      have hL2 : L.length ≤ 2 ^ k := by rw [hLlen]; omega
      have hR1 : 1 ≤ R.length := by rw [hRlen]; omega
      have hR2 : R.length ≤ 2 ^ k := by rw [hRlen]; omega
      have hLxs : ∀ u ∈ L, u < N + D.size := fun u hu => hxs u (hLR ▸ List.mem_append_left R hu)
      have hRxs : ∀ u ∈ R, u < N + D.size := fun u hu => hxs u (hLR ▸ List.mem_append_right L hu)
      rcases ih D hD L hL1 hL2 hLxs with ⟨D1, rL, h1sz, h1D, h1old, hrL, h1supp, h1dep⟩
      have hRxs1 : ∀ u ∈ R, u < N + D1.size := fun u hu => by have := hRxs u hu; omega
      rcases ih D1 h1D R hR1 hR2 hRxs1 with ⟨D2, rR, h2sz, h2D, h2old, hrR, h2supp, h2dep⟩
      have hrL2 : rL < N + D2.size := by omega
      have happ := append_one_or N D2 h2D rL rR hrL2 hrR
      set D3 : Circuit := ⟨D2.gates ++ [⟨GateOp.or, [rL, rR]⟩], 0⟩
      rcases happ with ⟨h3sz, h3D, h3old, h3supp, h3dep⟩
      have hmax_le : ∀ (ys : List Nat) (f : Nat → Nat),
          (∀ y ∈ ys, f y ≤ (xs.map (wdepth N D)).foldr max 0) →
          (ys.map f).foldr max 0 ≤ (xs.map (wdepth N D)).foldr max 0 := by
        intro ys f hf
        induction ys with
        | nil => simp
        | cons y rest ihy =>
          simp only [List.map_cons, List.foldr_cons]
          exact max_le (hf y (by simp)) (ihy (fun z hz => hf z (by simp [hz])))
      have hfold_mem : ∀ u ∈ xs, wdepth N D u ≤ (xs.map (wdepth N D)).foldr max 0 :=
        fun u hu => le_foldr_max xs (wdepth N D) hu
      refine ⟨D3, N + D2.size, by omega, h3D, ?_, by omega, ?_, ?_⟩
      · intro w hw
        have h1 := h1old w hw
        have h2 := h2old w (by omega)
        have h3 := h3old w (by omega)
        exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
      · intro l
        rw [h3supp, Finset.mem_union, (h2old rL hrL).1, h1supp l, h2supp l]
        constructor
        · rintro (⟨u, hu, hlu⟩ | ⟨u, hu, hlu⟩)
          · exact ⟨u, hLR ▸ List.mem_append_left R hu, hlu⟩
          · rw [(h1old u (hRxs u hu)).1] at hlu
            exact ⟨u, hLR ▸ List.mem_append_right L hu, hlu⟩
        · rintro ⟨u, hu, hlu⟩
          rw [← hLR, List.mem_append] at hu
          rcases hu with huL | huR
          · exact Or.inl ⟨u, huL, hlu⟩
          · exact Or.inr ⟨u, huR, by rwa [(h1old u (hRxs u huR)).1]⟩
      · rw [h3dep, (h2old rL hrL).2]
        have hLmax : (L.map (wdepth N D)).foldr max 0 ≤ (xs.map (wdepth N D)).foldr max 0 :=
          hmax_le L (wdepth N D) (fun u hu => hfold_mem u (hLR ▸ List.mem_append_left R hu))
        have hRmax : (R.map (wdepth N D1)).foldr max 0 ≤ (xs.map (wdepth N D)).foldr max 0 :=
          hmax_le R (wdepth N D1) (fun u hu => by
            rw [(h1old u (hRxs u hu)).2]
            exact hfold_mem u (hLR ▸ List.mem_append_right L hu))
        omega

lemma build_signed_tree (N : Nat) (D : Circuit) (hD : IsOrCirc N D) :
    ∀ (k : Nat) (xs : List (Nat × Nat)), 1 ≤ xs.length → xs.length ≤ 2 ^ k →
      (∀ p ∈ xs, p.1 < N + D.size ∧ p.2 < N + D.size ∧ wdepth N D p.1 = 0 ∧ wdepth N D p.2 = 0) →
      ∃ (D' : Circuit) (allNeg : Nat) (outs : List Nat),
        D.size ≤ D'.size ∧
        D'.size ≤ D.size + xs.length * k + (xs.length - 1) ∧
        IsOrCirc N D' ∧
        (∀ w < N + D.size, supp N D' w = supp N D w ∧ wdepth N D' w = wdepth N D w) ∧
        allNeg < N + D'.size ∧
        wdepth N D' allNeg ≤ k ∧
        (∀ l : Fin N, l ∈ supp N D' allNeg ↔ ∃ p ∈ xs, l ∈ supp N D p.1) ∧
        ∃ (hol : outs.length = xs.length),
        ∀ idx (hidx : idx < xs.length),
          outs[idx]'(by omega) < N + D'.size ∧
          wdepth N D' (outs[idx]'(by omega)) ≤ k ∧
          (∀ l : Fin N, l ∈ supp N D' (outs[idx]'(by omega)) ↔
            l ∈ supp N D (xs[idx]).2 ∨ ∃ (j : Nat) (hj : j < xs.length), j ≠ idx ∧ l ∈ supp N D (xs[j]).1) := by
  intro k
  induction k generalizing D with
  | zero =>
    intro xs h1 h2 hxs
    match xs with
    | [p] =>
      have hp := hxs p (by simp)
      refine ⟨D, p.1, [p.2], le_refl _, by simp, hD, fun _ _ => ⟨rfl, rfl⟩, hp.1, by omega, ?_, rfl, ?_⟩
      · intro l; simp
      · intro idx hidx
        have h0 : idx = 0 := by simp at hidx; omega
        subst h0
        simp only [List.getElem_cons_zero]
        refine ⟨hp.2.1, by omega, fun l => ?_⟩
        simp only [iff_self_or]
        rintro ⟨j, hj, hne, _⟩
        simp at hj; omega
    | [] => simp at h1
    | _ :: _ :: _ => simp at h2
  | succ k ih =>
    intro xs h1 h2 hxs
    by_cases hle : xs.length ≤ 2 ^ k
    · rcases ih D hD xs h1 hle hxs with ⟨D', allNeg, outs, hle_sz, hsz, hD', hold, han, hand, hans, hol, houts⟩
      refine ⟨D', allNeg, outs, hle_sz, ?_, hD', hold, han, by omega, hans, hol, ?_⟩
      · have : xs.length * (k + 1) = xs.length * k + xs.length := by ring
        omega
      · intro idx hidx
        rcases houts idx hidx with ⟨h1', h2', h3'⟩
        exact ⟨h1', by omega, h3'⟩
    · set m := xs.length / 2
      set L := xs.take m
      set R := xs.drop m
      have hLR : L ++ R = xs := List.take_append_drop m xs
      have hLlen : L.length = m := by simp [L]; omega
      have hRlen : R.length = xs.length - m := by simp [R]
      have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hL1 : 1 ≤ L.length := by rw [hLlen]; omega
      have hL2 : L.length ≤ 2 ^ k := by rw [hLlen]; omega
      have hR1 : 1 ≤ R.length := by rw [hRlen]; omega
      have hR2 : R.length ≤ 2 ^ k := by rw [hRlen]; omega
      have hLxs : ∀ p ∈ L, p.1 < N + D.size ∧ p.2 < N + D.size ∧ wdepth N D p.1 = 0 ∧ wdepth N D p.2 = 0 :=
        fun p hp => hxs p (hLR ▸ List.mem_append_left R hp)
      have hRxs : ∀ p ∈ R, p.1 < N + D.size ∧ p.2 < N + D.size ∧ wdepth N D p.1 = 0 ∧ wdepth N D p.2 = 0 :=
        fun p hp => hxs p (hLR ▸ List.mem_append_right L hp)
      rcases ih D hD L hL1 hL2 hLxs with ⟨D1, anL, outsL, h1le, h1sz, h1D, h1old, hanL, handL, hansL, holL, houtsL⟩
      have hRxs1 : ∀ p ∈ R, p.1 < N + D1.size ∧ p.2 < N + D1.size ∧ wdepth N D1 p.1 = 0 ∧ wdepth N D1 p.2 = 0 := by
        intro p hp
        have h := hRxs p hp
        exact ⟨by omega, by omega, by rw [(h1old _ h.1).2, h.2.2.1], by rw [(h1old _ h.2.1).2, h.2.2.2]⟩
      rcases ih D1 h1D R hR1 hR2 hRxs1 with ⟨D2, anR, outsR, h2le, h2sz, h2D, h2old, hanR, handR, hansR, holR, houtsR⟩
      have hmap_or : ∀ (Db : Circuit) (hDb : IsOrCirc N Db) (ws : List Nat) (peer : Nat),
          peer < N + Db.size → (∀ w ∈ ws, w < N + Db.size) →
          ∃ (Dc : Circuit) (res : List Nat),
            Dc.size = Db.size + ws.length ∧
            IsOrCirc N Dc ∧
            (∀ w < N + Db.size, supp N Dc w = supp N Db w ∧ wdepth N Dc w = wdepth N Db w) ∧
            ∃ (hres_len : res.length = ws.length),
            ∀ idx (hidx : idx < ws.length),
              res[idx]'(by omega) < N + Dc.size ∧
              supp N Dc (res[idx]'(by omega)) = supp N Db ws[idx] ∪ supp N Db peer ∧
              wdepth N Dc (res[idx]'(by omega)) = max (wdepth N Db ws[idx]) (wdepth N Db peer) + 1 := by
        intro Db hDb ws peer hpeer hws
        induction ws generalizing Db with
        | nil =>
          exact ⟨Db, [], by simp, hDb, fun _ _ => ⟨rfl, rfl⟩, rfl, fun idx hidx => by simp at hidx⟩
        | cons u us ihw =>
          have hu : u < N + Db.size := hws u (by simp)
          have happ := append_one_or N Db hDb u peer hu hpeer
          set Db1 : Circuit := ⟨Db.gates ++ [⟨GateOp.or, [u, peer]⟩], 0⟩
          rcases happ with ⟨hsz1, hD1', hold1, hsupp1, hdep1⟩
          rcases ihw Db1 hD1' (by omega) (fun v hv => by have := hws v (by simp [hv]); omega) with
            ⟨Dc, res', hszc, hDc, holdc, hresc, hres⟩
          refine ⟨Dc, (N + Db.size) :: res', by simp; omega, hDc, ?_, by simp [hresc], ?_⟩
          · intro w hw
            have ha := hold1 w hw
            have hb := holdc w (by omega)
            exact ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
          · intro idx hidx
            cases idx with
            | zero =>
              have hlt1 : N + Db.size < N + Db1.size := by omega
              have hc := holdc (N + Db.size) hlt1
              simp only [List.getElem_cons_zero]
              refine ⟨by omega, ?_, ?_⟩
              · rw [hc.1, hsupp1]
              · rw [hc.2, hdep1]
            | succ idx' =>
              have hidx' : idx' < us.length := by simp at hidx; omega
              rcases hres idx' hidx' with ⟨hr1, hr2, hr3⟩
              have hu' : us[idx'] < N + Db.size := hws us[idx'] (by simp)
              refine ⟨hr1, ?_, ?_⟩
              · simp only [List.getElem_cons_succ]
                rw [hr2, (hold1 _ hu').1, (hold1 _ hpeer).1]
              · simp only [List.getElem_cons_succ]
                rw [hr3, (hold1 _ hu').2, (hold1 _ hpeer).2]
      have houtsL_lt : ∀ w ∈ outsL, w < N + D2.size := by
        intro w hw
        rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
        have hlt := (houtsL idx (by omega)).1
        omega
      rcases hmap_or D2 h2D outsL anR hanR houtsL_lt with
        ⟨D3, resL, h3sz, h3D, h3old, hresL_len, hresL⟩
      have hanL3 : anL < N + D3.size := by omega
      have houtsR_lt : ∀ w ∈ outsR, w < N + D3.size := by
        intro w hw
        rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
        have hlt := (houtsR idx (by omega)).1
        omega
      rcases hmap_or D3 h3D outsR anL hanL3 houtsR_lt with
        ⟨D4, resR, h4sz, h4D, h4old, hresR_len, hresR⟩
      have hanL4 : anL < N + D4.size := by omega
      have hanR4 : anR < N + D4.size := by omega
      have happ := append_one_or N D4 h4D anL anR hanL4 hanR4
      set D5 : Circuit := ⟨D4.gates ++ [⟨GateOp.or, [anL, anR]⟩], 0⟩
      rcases happ with ⟨h5sz, h5D, h5old, h5supp, h5dep⟩
      have hD5old : ∀ w < N + D.size, supp N D5 w = supp N D w ∧ wdepth N D5 w = wdepth N D w := by
        intro w hw
        have a1 := h1old w hw
        have a2 := h2old w (by omega)
        have a3 := h3old w (by omega)
        have a4 := h4old w (by omega)
        have a5 := h5old w (by omega)
        exact ⟨a5.1.trans (a4.1.trans (a3.1.trans (a2.1.trans a1.1))),
               a5.2.trans (a4.2.trans (a3.2.trans (a2.2.trans a1.2)))⟩
      have hsz_tot : D5.size ≤ D.size + xs.length * (k + 1) + (xs.length - 1) := by
        have hsum : L.length + R.length = xs.length := by omega
        have hmul : xs.length * (k + 1) = L.length * k + R.length * k + xs.length := by
          rw [← hsum]; ring
        omega
      refine ⟨D5, N + D4.size, resL ++ resR, by omega, hsz_tot, h5D, hD5old, by omega, ?_, ?_, by simp [hresL_len, hresR_len, holL, holR]; omega, ?_⟩
      · rw [h5dep, (h4old anL (by omega)).2, (h3old anL (by omega)).2, (h2old anL hanL).2,
          (h4old anR (by omega)).2, (h3old anR hanR).2]
        omega
      · intro l
        rw [h5supp, Finset.mem_union, (h4old anL (by omega)).1, (h3old anL (by omega)).1, (h2old anL hanL).1,
          (h4old anR (by omega)).1, (h3old anR hanR).1, hansL l, hansR l]
        constructor
        · rintro (⟨p, hp, hlp⟩ | ⟨p, hp, hlp⟩)
          · exact ⟨p, hLR ▸ List.mem_append_left R hp, hlp⟩
          · rw [(h1old p.1 (hRxs p hp).1).1] at hlp
            exact ⟨p, hLR ▸ List.mem_append_right L hp, hlp⟩
        · rintro ⟨p, hp, hlp⟩
          rw [← hLR, List.mem_append] at hp
          rcases hp with hpL | hpR
          · exact Or.inl ⟨p, hpL, hlp⟩
          · exact Or.inr ⟨p, hpR, by rwa [(h1old p.1 (hRxs p hpR).1).1]⟩
      · intro idx hidx
        by_cases hltL : idx < L.length
        · have hget_res : (resL ++ resR)[idx]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
              resL[idx]'(by omega) := by
            rw [List.getElem_append_left (by omega)]
          rw [hget_res]
          have hget_xs : xs[idx] = L[idx]'(hltL) := by simp [L]
          rcases hresL idx (by omega) with ⟨hr1, hr2, hr3⟩
          rcases houtsL idx hltL with ⟨ho1, ho2, ho3⟩
          have h54 := h5old (resL[idx]'(by omega)) (by omega)
          have h43 := h4old (resL[idx]'(by omega)) hr1
          refine ⟨by omega, ?_, ?_⟩
          · rw [h54.2, h43.2, hr3, (h2old _ ho1).2]
            omega
          · intro l
            rw [h54.1, h43.1, hr2, Finset.mem_union, (h2old _ ho1).1, ho3 l, hansR l, hget_xs]
            constructor
            · rintro ((h2 | ⟨j, hj, hne, hl⟩) | ⟨p, hpR, hlp⟩)
              · exact Or.inl h2
              · refine Or.inr ⟨j, by omega, hne, ?_⟩
                have : xs[j]'(by omega) = L[j]'(hj) := by simp [L]
                rwa [this]
              · rcases List.mem_iff_getElem.1 hpR with ⟨j', hj', rfl⟩
                rw [(h1old _ (hRxs _ (List.getElem_mem hj')).1).1] at hlp
                refine Or.inr ⟨m + j', by omega, by omega, ?_⟩
                have : xs[m + j']'(by omega) = R[j']'(hj') := by simp [R]
                rwa [this]
            · rintro (h2 | ⟨j, hj, hne, hl⟩)
              · exact Or.inl (Or.inl h2)
              · by_cases hjL : j < L.length
                · have : L[j]'hjL = xs[j]'hj := by simp [L]
                  exact Or.inl (Or.inr ⟨j, hjL, hne, by rwa [this]⟩)
                · refine Or.inr ⟨R[j - m]'(by omega), List.getElem_mem (by omega), ?_⟩
                  have hreq : R[j - m]'(by omega) = xs[j]'hj := by simp [R]; congr 1; omega
                  rw [(h1old _ (hRxs _ (List.getElem_mem (by omega))).1).1, hreq]
                  exact hl
        · have hjR : idx - L.length < R.length := by omega
          have hget_res : (resL ++ resR)[idx]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
              resR[idx - L.length]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hget_res]
          have hget_xs : xs[idx] = R[idx - L.length]'hjR := by simp [R, hLlen]; congr 1; omega
          rcases hresR (idx - L.length) (by omega) with ⟨hr1, hr2, hr3⟩
          rcases houtsR (idx - L.length) hjR with ⟨ho1, ho2, ho3⟩
          have h54 := h5old (resR[idx - L.length]'(by omega)) hr1
          refine ⟨by omega, ?_, ?_⟩
          · rw [h54.2, hr3, (h3old _ ho1).2, (h3old anL (by omega)).2, (h2old anL hanL).2]
            omega
          · intro l
            rw [h54.1, hr2, Finset.mem_union, (h3old _ ho1).1, (h3old anL (by omega)).1, (h2old anL hanL).1,
              ho3 l, hansL l, hget_xs]
            have hR2 : supp N D1 (R[idx - L.length]'hjR).2 = supp N D (R[idx - L.length]'hjR).2 :=
              (h1old _ (hRxs _ (List.getElem_mem hjR)).2.1).1
            rw [hR2]
            constructor
            · rintro ((h2 | ⟨j, hj, hne, hl⟩) | ⟨p, hpL, hlp⟩)
              · exact Or.inl h2
              · rw [(h1old _ (hRxs _ (List.getElem_mem hj)).1).1] at hl
                refine Or.inr ⟨m + j, by omega, by omega, ?_⟩
                have : xs[m + j]'(by omega) = R[j]'hj := by simp [R]
                rwa [this]
              · rcases List.mem_iff_getElem.1 hpL with ⟨j', hj', rfl⟩
                refine Or.inr ⟨j', by omega, by omega, ?_⟩
                have : xs[j']'(by omega) = L[j']'hj' := by simp [L]
                rwa [this]
            · rintro (h2 | ⟨j, hj, hne, hl⟩)
              · exact Or.inl (Or.inl h2)
              · by_cases hjL : j < L.length
                · refine Or.inr ⟨L[j]'hjL, List.getElem_mem hjL, ?_⟩
                  have : L[j]'hjL = xs[j]'hj := by simp [L]
                  rwa [this]
                · refine Or.inl (Or.inr ⟨j - m, by omega, by omega, ?_⟩)
                  have hreq : R[j - m]'(by omega) = xs[j]'hj := by simp [R]; congr 1; omega
                  rw [(h1old _ (hRxs _ (List.getElem_mem (by omega))).1).1, hreq]
                  exact hl

lemma build_omissions_tree (N : Nat) (D : Circuit) (hD : IsOrCirc N D) (a : Nat) :
    ∀ (k : Nat) (xs : List Nat), 2 ≤ xs.length → xs.length ≤ 2 ^ k →
      (∀ u ∈ xs, u < N + D.size ∧ wdepth N D u ≤ a) →
      ∃ (D' : Circuit) (allTot : Nat) (outs : List Nat),
        D.size ≤ D'.size ∧
        D'.size + 1 ≤ D.size + xs.length * k + 2 * xs.length ∧
        IsOrCirc N D' ∧
        (∀ w < N + D.size, supp N D' w = supp N D w ∧ wdepth N D' w = wdepth N D w) ∧
        allTot < N + D'.size ∧
        wdepth N D' allTot ≤ a + k ∧
        (∀ l : Fin N, l ∈ supp N D' allTot ↔ ∃ u ∈ xs, l ∈ supp N D u) ∧
        ∃ (hol : outs.length = xs.length),
        ∀ idx (hidx : idx < xs.length),
          outs[idx]'(by omega) < N + D'.size ∧
          wdepth N D' (outs[idx]'(by omega)) ≤ a + k ∧
          (∀ l : Fin N, l ∈ supp N D' (outs[idx]'(by omega)) ↔
            ∃ (j : Nat) (hj : j < xs.length), j ≠ idx ∧ l ∈ supp N D xs[j]) := by
  intro k
  induction k generalizing D with
  | zero =>
    intro xs h1 h2; simp at h2; omega
  | succ k ih =>
    intro xs h1 h2 hxs
    by_cases hle : xs.length ≤ 2 ^ k
    · rcases ih D hD xs h1 hle hxs with ⟨D', atot, outs, hle_sz, hsz, hD', hold, hat, hatd, hats, hol, houts⟩
      refine ⟨D', atot, outs, hle_sz, ?_, hD', hold, hat, by omega, hats, hol, ?_⟩
      · have : xs.length * (k + 1) = xs.length * k + xs.length := by ring
        omega
      · intro idx hidx
        rcases houts idx hidx with ⟨h1', h2', h3'⟩
        exact ⟨h1', by omega, h3'⟩
    · by_cases hlen2 : xs.length = 2
      · match xs with
        | [u0, u1] =>
          have h0 := hxs u0 (by simp)
          have h1' := hxs u1 (by simp)
          have happ := append_one_or N D hD u0 u1 h0.1 h1'.1
          set D1 : Circuit := ⟨D.gates ++ [⟨GateOp.or, [u0, u1]⟩], 0⟩
          rcases happ with ⟨h1sz, h1D, h1old, h1supp, h1dep⟩
          refine ⟨D1, N + D.size, [u1, u0], by omega, by simp; omega, h1D, h1old, by omega, by rw [h1dep]; omega, ?_, rfl, ?_⟩
          · intro l; rw [h1supp]; simp
          · intro idx hidx
            have hc : idx = 0 ∨ idx = 1 := by simp at hidx; omega
            rcases hc with rfl | rfl
            · simp only [List.getElem_cons_zero]
              refine ⟨by omega, by rw [(h1old u1 h1'.1).2]; omega, fun l => ?_⟩
              rw [(h1old u1 h1'.1).1]
              constructor
              · intro hl; exact ⟨1, by simp, by omega, hl⟩
              · rintro ⟨j, hj, hne, hl⟩
                have hj1 : j = 1 := by simp at hj; omega
                subst hj1; exact hl
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
              refine ⟨by omega, by rw [(h1old u0 h0.1).2]; omega, fun l => ?_⟩
              rw [(h1old u0 h0.1).1]
              constructor
              · intro hl; exact ⟨0, by simp, by omega, hl⟩
              · rintro ⟨j, hj, hne, hl⟩
                have hj0 : j = 0 := by simp at hj; omega
                subst hj0; exact hl
        | [] => simp at hlen2
        | [_] => simp at hlen2
        | _ :: _ :: _ :: _ => simp at hlen2
      · set m := xs.length / 2
        set L := xs.take m
        set R := xs.drop m
        have hLR : L ++ R = xs := List.take_append_drop m xs
        have hLlen : L.length = m := by simp [L]; omega
        have hRlen : R.length = xs.length - m := by simp [R]
        have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have hL2 : L.length ≤ 2 ^ k := by rw [hLlen]; omega
        have hR1 : 2 ≤ R.length := by rw [hRlen]; omega
        have hR2 : R.length ≤ 2 ^ k := by rw [hRlen]; omega
        have hLxs : ∀ u ∈ L, u < N + D.size ∧ wdepth N D u ≤ a :=
          fun u hu => hxs u (hLR ▸ List.mem_append_left R hu)
        have hRxs : ∀ u ∈ R, u < N + D.size ∧ wdepth N D u ≤ a :=
          fun u hu => hxs u (hLR ▸ List.mem_append_right L hu)
        have hmap_or : ∀ (Db : Circuit) (hDb : IsOrCirc N Db) (ws : List Nat) (peer : Nat),
            peer < N + Db.size → (∀ w ∈ ws, w < N + Db.size) →
            ∃ (Dc : Circuit) (res : List Nat),
              Dc.size = Db.size + ws.length ∧
              IsOrCirc N Dc ∧
              (∀ w < N + Db.size, supp N Dc w = supp N Db w ∧ wdepth N Dc w = wdepth N Db w) ∧
              ∃ (hres_len : res.length = ws.length),
              ∀ idx (hidx : idx < ws.length),
                res[idx]'(by omega) < N + Dc.size ∧
                supp N Dc (res[idx]'(by omega)) = supp N Db ws[idx] ∪ supp N Db peer ∧
                wdepth N Dc (res[idx]'(by omega)) = max (wdepth N Db ws[idx]) (wdepth N Db peer) + 1 := by
          intro Db hDb ws peer hpeer hws
          induction ws generalizing Db with
          | nil =>
            exact ⟨Db, [], by simp, hDb, fun _ _ => ⟨rfl, rfl⟩, rfl, fun idx hidx => by simp at hidx⟩
          | cons u us ihw =>
            have hu : u < N + Db.size := hws u (by simp)
            have happ := append_one_or N Db hDb u peer hu hpeer
            set Db1 : Circuit := ⟨Db.gates ++ [⟨GateOp.or, [u, peer]⟩], 0⟩
            rcases happ with ⟨hsz1, hD1', hold1, hsupp1, hdep1⟩
            rcases ihw Db1 hD1' (by omega) (fun v hv => by have := hws v (by simp [hv]); omega) with
              ⟨Dc, res', hszc, hDc, holdc, hresc, hres⟩
            refine ⟨Dc, (N + Db.size) :: res', by simp; omega, hDc, ?_, by simp [hresc], ?_⟩
            · intro w hw
              have ha := hold1 w hw
              have hb := holdc w (by omega)
              exact ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
            · intro idx hidx
              cases idx with
              | zero =>
                have hlt1 : N + Db.size < N + Db1.size := by omega
                have hc := holdc (N + Db.size) hlt1
                simp only [List.getElem_cons_zero]
                refine ⟨by omega, ?_, ?_⟩
                · rw [hc.1, hsupp1]
                · rw [hc.2, hdep1]
              | succ idx' =>
                have hidx' : idx' < us.length := by simp at hidx; omega
                rcases hres idx' hidx' with ⟨hr1, hr2, hr3⟩
                have hu' : us[idx'] < N + Db.size := hws us[idx'] (by simp)
                refine ⟨hr1, ?_, ?_⟩
                · simp only [List.getElem_cons_succ]; rw [hr2, (hold1 _ hu').1, (hold1 _ hpeer).1]
                · simp only [List.getElem_cons_succ]; rw [hr3, (hold1 _ hu').2, (hold1 _ hpeer).2]
        by_cases hL1 : L.length = 1
        · have hLeq_ex : ∃ u0, L = [u0] := by
            generalize hLe : L = L'
            rw [hLe] at hL1
            cases L' with
            | nil => simp at hL1
            | cons a t =>
              cases t with
              | nil => exact ⟨a, rfl⟩
              | cons _ _ => simp at hL1
          rcases hLeq_ex with ⟨u0, hLeq⟩
          have hu0 := hLxs u0 (by rw [hLeq]; simp)
          rcases ih D hD R hR1 hR2 hRxs with ⟨D1, atR, outsR, h1le, h1sz, h1D, h1old, hatR, hatRd, hatRs, holR, houtsR⟩
          have houtsR_lt : ∀ w ∈ outsR, w < N + D1.size := by
            intro w hw
            rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
            exact (houtsR idx (by omega)).1
          rcases hmap_or D1 h1D outsR u0 (by omega) houtsR_lt with
            ⟨D2, resR, h2sz, h2D, h2old, hresR_len, hresR⟩
          have happ := append_one_or N D2 h2D u0 atR (by omega) (by omega)
          set D3 : Circuit := ⟨D2.gates ++ [⟨GateOp.or, [u0, atR]⟩], 0⟩
          rcases happ with ⟨h3sz, h3D, h3old, h3supp, h3dep⟩
          have hD3old : ∀ w < N + D.size, supp N D3 w = supp N D w ∧ wdepth N D3 w = wdepth N D w := by
            intro w hw
            have a1 := h1old w hw
            have a2 := h2old w (by omega)
            have a3 := h3old w (by omega)
            exact ⟨a3.1.trans (a2.1.trans a1.1), a3.2.trans (a2.2.trans a1.2)⟩
          have hsz_tot : D3.size + 1 ≤ D.size + xs.length * (k + 1) + 2 * xs.length := by
            have hsum : 1 + R.length = xs.length := by omega
            have hmul : xs.length * (k + 1) = R.length * k + k + xs.length := by rw [← hsum]; ring
            omega
          refine ⟨D3, N + D2.size, atR :: resR, by omega, hsz_tot, h3D, hD3old, by omega, ?_, ?_, by simp [hresR_len, holR]; omega, ?_⟩
          · rw [h3dep, (h2old u0 (by omega)).2, (h1old u0 hu0.1).2, (h2old atR hatR).2]; omega
          · intro l
            rw [h3supp, Finset.mem_union, (h2old u0 (by omega)).1, (h1old u0 hu0.1).1,
              (h2old atR hatR).1, hatRs l]
            constructor
            · rintro (hl | ⟨u, hu, hlu⟩)
              · exact ⟨u0, hLR ▸ List.mem_append_left R (by rw [hLeq]; simp), hl⟩
              · exact ⟨u, hLR ▸ List.mem_append_right L hu, hlu⟩
            · rintro ⟨u, hu, hlu⟩
              rw [← hLR, hLeq, List.mem_append] at hu
              rcases hu with huL | huR
              · simp only [List.mem_singleton] at huL; subst huL; exact Or.inl hlu
              · exact Or.inr ⟨u, huR, hlu⟩
          · intro idx hidx
            cases idx with
            | zero =>
              have h32 := h3old atR (by omega)
              have h21 := h2old atR hatR
              simp only [List.getElem_cons_zero]
              refine ⟨by omega, by rw [h32.2, h21.2]; omega, fun l => ?_⟩
              rw [h32.1, h21.1, hatRs l]
              constructor
              · rintro ⟨u, hu, hlu⟩
                rcases List.mem_iff_getElem.1 hu with ⟨j', hj', rfl⟩
                refine ⟨1 + j', by omega, by omega, ?_⟩
                have : xs[1 + j']'(by omega) = R[j']'hj' := by simp [R]; congr 1; omega
                rwa [this]
              · rintro ⟨j, hj, hne, hl⟩
                refine ⟨R[j - 1]'(by omega), List.getElem_mem (by omega), ?_⟩
                have : R[j - 1]'(by omega) = xs[j]'hj := by simp [R]; congr 1; omega
                rwa [this]
            | succ idx' =>
              have hjR : idx' < R.length := by omega
              rcases hresR idx' (by omega) with ⟨hr1, hr2, hr3⟩
              rcases houtsR idx' hjR with ⟨ho1, ho2, ho3⟩
              have h32 := h3old (resR[idx']'(by omega)) hr1
              simp only [List.getElem_cons_succ]
              refine ⟨by omega, ?_, ?_⟩
              · rw [h32.2, hr3, (h1old u0 hu0.1).2]; omega
              · intro l
                rw [h32.1, hr2, Finset.mem_union, (h1old u0 hu0.1).1, ho3 l]
                constructor
                · rintro (⟨j', hj', hne, hl⟩ | hl)
                  · refine ⟨1 + j', by omega, by omega, ?_⟩
                    have : xs[1 + j']'(by omega) = R[j']'hj' := by simp [R]; congr 1; omega
                    rwa [this]
                  · refine ⟨0, by omega, by omega, ?_⟩
                    have : xs[0]'(by omega) = u0 := by
                      have h0 : L[0]'(by rw [hLeq]; simp) = xs[0]'(by omega) := by simp [L]
                      rw [← h0]; simp [hLeq]
                    rwa [this]
                · rintro ⟨j, hj, hne, hl⟩
                  cases j with
                  | zero =>
                    right
                    have : xs[0]'(by omega) = u0 := by
                      have h0 : L[0]'(by rw [hLeq]; simp) = xs[0]'(by omega) := by simp [L]
                      rw [← h0]; simp [hLeq]
                    rwa [← this]
                  | succ j' =>
                    left
                    refine ⟨j', by omega, by omega, ?_⟩
                    have : R[j']'(by omega) = xs[j' + 1]'hj := by simp [R]; congr 1; omega
                    rwa [this]
        · have hLge2 : 2 ≤ L.length := by omega
          rcases ih D hD L hLge2 hL2 hLxs with ⟨D1, atL, outsL, h1le, h1sz, h1D, h1old, hatL, hatLd, hatLs, holL, houtsL⟩
          have hRxs1 : ∀ u ∈ R, u < N + D1.size ∧ wdepth N D1 u ≤ a := by
            intro u hu
            have h := hRxs u hu
            exact ⟨by omega, by rw [(h1old u h.1).2]; exact h.2⟩
          rcases ih D1 h1D R hR1 hR2 hRxs1 with ⟨D2, atR, outsR, h2le, h2sz, h2D, h2old, hatR, hatRd, hatRs, holR, houtsR⟩
          have houtsL_lt : ∀ w ∈ outsL, w < N + D2.size := by
            intro w hw
            rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
            have := (houtsL idx (by omega)).1; omega
          rcases hmap_or D2 h2D outsL atR hatR houtsL_lt with
            ⟨D3, resL, h3sz, h3D, h3old, hresL_len, hresL⟩
          have houtsR_lt : ∀ w ∈ outsR, w < N + D3.size := by
            intro w hw
            rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
            have := (houtsR idx (by omega)).1; omega
          rcases hmap_or D3 h3D outsR atL (by omega) houtsR_lt with
            ⟨D4, resR, h4sz, h4D, h4old, hresR_len, hresR⟩
          have happ := append_one_or N D4 h4D atL atR (by omega) (by omega)
          set D5 : Circuit := ⟨D4.gates ++ [⟨GateOp.or, [atL, atR]⟩], 0⟩
          rcases happ with ⟨h5sz, h5D, h5old, h5supp, h5dep⟩
          have hD5old : ∀ w < N + D.size, supp N D5 w = supp N D w ∧ wdepth N D5 w = wdepth N D w := by
            intro w hw
            have a1 := h1old w hw
            have a2 := h2old w (by omega)
            have a3 := h3old w (by omega)
            have a4 := h4old w (by omega)
            have a5 := h5old w (by omega)
            exact ⟨a5.1.trans (a4.1.trans (a3.1.trans (a2.1.trans a1.1))),
                   a5.2.trans (a4.2.trans (a3.2.trans (a2.2.trans a1.2)))⟩
          have hsz_tot : D5.size + 1 ≤ D.size + xs.length * (k + 1) + 2 * xs.length := by
            have hsum : L.length + R.length = xs.length := by omega
            have hmul : xs.length * (k + 1) = L.length * k + R.length * k + xs.length := by
              rw [← hsum]; ring
            omega
          refine ⟨D5, N + D4.size, resL ++ resR, by omega, hsz_tot, h5D, hD5old, by omega, ?_, ?_, by simp [hresL_len, hresR_len, holL, holR]; omega, ?_⟩
          · rw [h5dep, (h4old atL (by omega)).2, (h3old atL (by omega)).2, (h2old atL hatL).2,
              (h4old atR (by omega)).2, (h3old atR hatR).2]; omega
          · intro l
            rw [h5supp, Finset.mem_union, (h4old atL (by omega)).1, (h3old atL (by omega)).1, (h2old atL hatL).1,
              (h4old atR (by omega)).1, (h3old atR hatR).1, hatLs l, hatRs l]
            constructor
            · rintro (⟨u, hu, hlu⟩ | ⟨u, hu, hlu⟩)
              · exact ⟨u, hLR ▸ List.mem_append_left R hu, hlu⟩
              · rw [(h1old u (hRxs u hu).1).1] at hlu
                exact ⟨u, hLR ▸ List.mem_append_right L hu, hlu⟩
            · rintro ⟨u, hu, hlu⟩
              rw [← hLR, List.mem_append] at hu
              rcases hu with huL | huR
              · exact Or.inl ⟨u, huL, hlu⟩
              · exact Or.inr ⟨u, huR, by rwa [(h1old u (hRxs u huR).1).1]⟩
          · intro idx hidx
            by_cases hltL : idx < L.length
            · have hget_res : (resL ++ resR)[idx]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
                  resL[idx]'(by omega) := by rw [List.getElem_append_left (by omega)]
              rw [hget_res]
              rcases hresL idx (by omega) with ⟨hr1, hr2, hr3⟩
              rcases houtsL idx hltL with ⟨ho1, ho2, ho3⟩
              have h54 := h5old (resL[idx]'(by omega)) (by omega)
              have h43 := h4old (resL[idx]'(by omega)) hr1
              refine ⟨by omega, by rw [h54.2, h43.2, hr3, (h2old _ ho1).2]; omega, fun l => ?_⟩
              rw [h54.1, h43.1, hr2, Finset.mem_union, (h2old _ ho1).1, ho3 l, hatRs l]
              constructor
              · rintro (⟨j, hj, hne, hl⟩ | ⟨u, hu, hlu⟩)
                · refine ⟨j, by omega, hne, ?_⟩
                  have : xs[j]'(by omega) = L[j]'hj := by simp [L]
                  rwa [this]
                · rcases List.mem_iff_getElem.1 hu with ⟨j', hj', rfl⟩
                  rw [(h1old _ (hRxs _ (List.getElem_mem hj')).1).1] at hlu
                  refine ⟨m + j', by omega, by omega, ?_⟩
                  have : xs[m + j']'(by omega) = R[j']'hj' := by simp [R]
                  rwa [this]
              · rintro ⟨j, hj, hne, hl⟩
                by_cases hjL : j < L.length
                · have : L[j]'hjL = xs[j]'hj := by simp [L]
                  exact Or.inl ⟨j, hjL, hne, by rwa [this]⟩
                · refine Or.inr ⟨R[j - m]'(by omega), List.getElem_mem (by omega), ?_⟩
                  have hreq : R[j - m]'(by omega) = xs[j]'hj := by simp [R]; congr 1; omega
                  rw [(h1old _ (hRxs _ (List.getElem_mem (by omega))).1).1, hreq]
                  exact hl
            · have hjR : idx - L.length < R.length := by omega
              have hget_res : (resL ++ resR)[idx]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
                  resR[idx - L.length]'(by omega) := by
                rw [List.getElem_append_right (by omega)]; congr 1; omega
              rw [hget_res]
              rcases hresR (idx - L.length) (by omega) with ⟨hr1, hr2, hr3⟩
              rcases houtsR (idx - L.length) hjR with ⟨ho1, ho2, ho3⟩
              have h54 := h5old (resR[idx - L.length]'(by omega)) hr1
              refine ⟨by omega, by rw [h54.2, hr3, (h3old _ ho1).2, (h3old atL (by omega)).2, (h2old atL hatL).2]; omega, fun l => ?_⟩
              rw [h54.1, hr2, Finset.mem_union, (h3old _ ho1).1, (h3old atL (by omega)).1, (h2old atL hatL).1,
                ho3 l, hatLs l]
              constructor
              · rintro (⟨j, hj, hne, hl⟩ | ⟨u, hu, hlu⟩)
                · rw [(h1old _ (hRxs _ (List.getElem_mem hj)).1).1] at hl
                  refine ⟨m + j, by omega, by omega, ?_⟩
                  have : xs[m + j]'(by omega) = R[j]'hj := by simp [R]
                  rwa [this]
                · rcases List.mem_iff_getElem.1 hu with ⟨j', hj', rfl⟩
                  refine ⟨j', by omega, by omega, ?_⟩
                  have : xs[j']'(by omega) = L[j']'hj' := by simp [L]
                  rwa [this]
              · rintro ⟨j, hj, hne, hl⟩
                by_cases hjL : j < L.length
                · refine Or.inr ⟨L[j]'hjL, List.getElem_mem hjL, ?_⟩
                  have : L[j]'hjL = xs[j]'hj := by simp [L]
                  rwa [this]
                · refine Or.inl ⟨j - m, by omega, by omega, ?_⟩
                  have hreq : R[j - m]'(by omega) = xs[j]'hj := by simp [R]; congr 1; omega
                  rw [(h1old _ (hRxs _ (List.getElem_mem (by omega))).1).1, hreq]
                  exact hl

lemma build_prefix_suffix_block (N : Nat) (D : Circuit) (hD : IsOrCirc N D)
    (xs : List (Nat × Nat)) (hxs1 : 1 ≤ xs.length)
    (hxs : ∀ p ∈ xs, p.1 < N + D.size ∧ p.2 < N + D.size ∧ wdepth N D p.1 = 0 ∧ wdepth N D p.2 = 0) :
    ∃ (D' : Circuit) (outs : List Nat),
      (if 3 ≤ xs.length then D'.size = D.size + (4 * xs.length - 6) else D.size ≤ D'.size ∧ D'.size ≤ D.size + xs.length) ∧
      IsOrCirc N D' ∧
      (∀ w < N + D.size, supp N D' w = supp N D w ∧ wdepth N D' w = wdepth N D w) ∧
      ∃ (hol : outs.length = xs.length),
      ∀ idx (hidx : idx < xs.length),
        outs[idx]'(by omega) < N + D'.size ∧
        wdepth N D' (outs[idx]'(by omega)) ≤ xs.length ∧
        (∀ l : Fin N, l ∈ supp N D' (outs[idx]'(by omega)) ↔
          l ∈ supp N D (xs[idx]).2 ∨ ∃ (j : Nat) (hj : j < xs.length), j ≠ idx ∧ l ∈ supp N D (xs[j]).1) := by
  by_cases h1 : xs.length = 1
  · match xs with
    | [p] =>
      have hp := hxs p (by simp)
      refine ⟨D, [p.2], by simp, hD, fun _ _ => ⟨rfl, rfl⟩, rfl, ?_⟩
      intro idx hidx
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0
      simp only [List.getElem_cons_zero]
      refine ⟨hp.2.1, by omega, fun l => ?_⟩
      simp only [iff_self_or]
      rintro ⟨j, hj, hne, _⟩; simp at hj; omega
    | [] => simp at h1
    | _ :: _ :: _ => simp at h1
  · by_cases h2 : xs.length = 2
    · match xs with
      | [p0, p1] =>
        have hp0 := hxs p0 (by simp)
        have hp1 := hxs p1 (by simp)
        have ha1 := append_one_or N D hD p0.2 p1.1 hp0.2.1 hp1.1
        set D1 : Circuit := ⟨D.gates ++ [⟨GateOp.or, [p0.2, p1.1]⟩], 0⟩
        rcases ha1 with ⟨h1sz, h1D, h1old, h1supp, h1dep⟩
        have ha2 := append_one_or N D1 h1D p1.2 p0.1 (by omega) (by omega)
        set D2 : Circuit := ⟨D1.gates ++ [⟨GateOp.or, [p1.2, p0.1]⟩], 0⟩
        rcases ha2 with ⟨h2sz, h2D, h2old, h2supp, h2dep⟩
        refine ⟨D2, [N + D.size, N + D1.size], by simp; exact ⟨by omega, by omega⟩, h2D, ?_, rfl, ?_⟩
        · intro w hw
          have a1 := h1old w hw
          have a2 := h2old w (by omega)
          exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
        · intro idx hidx
          have hc : idx = 0 ∨ idx = 1 := by simp at hidx; omega
          rcases hc with rfl | rfl
          · have h21 := h2old (N + D.size) (by omega)
            simp only [List.getElem_cons_zero]
            refine ⟨by omega, by rw [h21.2, h1dep]; omega, fun l => ?_⟩
            rw [h21.1, h1supp, Finset.mem_union]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨1, by simp, by omega, h⟩
            · rintro (h | ⟨j, hj, hne, hl⟩)
              · exact Or.inl h
              · have hj1 : j = 1 := by simp at hj; omega
                subst hj1; exact Or.inr hl
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
            refine ⟨by omega, by rw [h2dep, (h1old _ hp1.2.1).2, (h1old _ hp0.1).2]; omega, fun l => ?_⟩
            rw [h2supp, Finset.mem_union, (h1old _ hp1.2.1).1, (h1old _ hp0.1).1]
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨0, by simp, by omega, h⟩
            · rintro (h | ⟨j, hj, hne, hl⟩)
              · exact Or.inl h
              · have hj0 : j = 0 := by simp at hj; omega
                subst hj0; exact Or.inr hl
      | [] => simp at h2
      | [_] => simp at h2
      | _ :: _ :: _ :: _ => simp at h2
    · have hge3 : 3 ≤ xs.length := by omega
      set L := xs.length
      have hpref : ∀ t (ht : t ≤ L - 2),
          ∃ (Dp : Circuit) (P : Nat → Nat),
            Dp.size = D.size + t ∧
            IsOrCirc N Dp ∧
            (∀ w < N + D.size, supp N Dp w = supp N D w ∧ wdepth N Dp w = wdepth N D w) ∧
            ∀ r ≤ t, P r < N + Dp.size ∧ wdepth N Dp (P r) ≤ r ∧
              (∀ l : Fin N, l ∈ supp N Dp (P r) ↔ ∃ (j : Nat) (hj : j < L), j ≤ r ∧ l ∈ supp N D (xs[j]).1) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 := hxs xs[0] (List.getElem_mem (by omega))
          refine ⟨D, fun _ => (xs[0]'(by omega)).1, by simp, hD, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          refine ⟨h0.1, by rw [h0.2.2.1], fun l => ?_⟩
          constructor
          · intro hl; exact ⟨0, by omega, le_refl _, hl⟩
          · rintro ⟨j, hj, hj0, hl⟩
            have : j = 0 := by omega
            subst this; exact hl
        | succ t ihp =>
          intro ht
          rcases ihp (by omega) with ⟨Dp, P, hpsz, hpD, hpold, hP⟩
          have hPt := hP t (le_refl _)
          have hxt := hxs xs[t + 1] (List.getElem_mem (by omega))
          have happ := append_one_or N Dp hpD (P t) (xs[t + 1]'(by omega)).1 hPt.1 (by omega)
          set Dp1 : Circuit := ⟨Dp.gates ++ [⟨GateOp.or, [P t, (xs[t + 1]'(by omega)).1]⟩], 0⟩
          rcases happ with ⟨h1sz, h1D, h1old, h1supp, h1dep⟩
          refine ⟨Dp1, fun r => if r = t + 1 then N + Dp.size else P r, by omega, h1D, ?_, ?_⟩
          · intro w hw
            have a1 := hpold w hw; have a2 := h1old w (by omega)
            exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
          · intro r hr
            by_cases hrt : r = t + 1
            · subst hrt
              simp only [↓reduceIte]
              refine ⟨by omega, by rw [h1dep, (hpold _ hxt.1).2]; omega, fun l => ?_⟩
              rw [h1supp, Finset.mem_union, hPt.2.2 l, (hpold _ hxt.1).1]
              constructor
              · rintro (⟨j, hj, hjle, hl⟩ | hl)
                · exact ⟨j, hj, by omega, hl⟩
                · exact ⟨t + 1, by omega, le_refl _, hl⟩
              · rintro ⟨j, hj, hjle, hl⟩
                by_cases hle : j ≤ t
                · exact Or.inl ⟨j, hj, hle, hl⟩
                · have hjeq : j = t + 1 := by omega
                  subst hjeq; exact Or.inr hl
            · simp only [hrt, ↓reduceIte]
              have hr' := hP r (by omega)
              have h1 := h1old (P r) hr'.1
              exact ⟨by omega, by rw [h1.2]; exact hr'.2.1, fun l => by rw [h1.1]; exact hr'.2.2 l⟩
      rcases hpref (L - 2) (le_refl _) with ⟨Dp, P, hpsz, hpD, hpold, hP⟩
      have hsuf : ∀ t (ht : t ≤ L - 2),
          ∃ (Ds : Circuit) (S : Nat → Nat),
            Ds.size = Dp.size + t ∧
            IsOrCirc N Ds ∧
            (∀ w < N + Dp.size, supp N Ds w = supp N Dp w ∧ wdepth N Ds w = wdepth N Dp w) ∧
            ∀ r ≤ t, S r < N + Ds.size ∧ wdepth N Ds (S r) ≤ r ∧
              (∀ l : Fin N, l ∈ supp N Ds (S r) ↔ ∃ (j : Nat) (hj : j < L), L - 1 - r ≤ j ∧ l ∈ supp N D (xs[j]).1) := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 := hxs xs[L - 1] (List.getElem_mem (by omega))
          refine ⟨Dp, fun _ => (xs[L - 1]'(by omega)).1, by simp, hpD, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
          intro r hr
          have hr0 : r = 0 := by omega
          subst hr0
          dsimp only
          have h01 := h0.1
          refine ⟨by omega, by rw [(hpold _ h01).2, h0.2.2.1], fun l => ?_⟩
          rw [(hpold _ h0.1).1]
          constructor
          · intro hl; exact ⟨L - 1, by omega, by omega, hl⟩
          · rintro ⟨j, hj, hjge, hl⟩
            have hjeq : j = L - 1 := by omega
            subst hjeq; exact hl
        | succ t ihs =>
          intro ht
          rcases ihs (by omega) with ⟨Ds, S, hssz, hsD, hsold, hS⟩
          have hSt := hS t (le_refl _)
          have hxt := hxs xs[L - 1 - (t + 1)] (List.getElem_mem (by omega))
          have happ := append_one_or N Ds hsD (S t) (xs[L - 1 - (t + 1)]'(by omega)).1 hSt.1 (by omega)
          set Ds1 : Circuit := ⟨Ds.gates ++ [⟨GateOp.or, [S t, (xs[L - 1 - (t + 1)]'(by omega)).1]⟩], 0⟩
          rcases happ with ⟨h1sz, h1D, h1old, h1supp, h1dep⟩
          refine ⟨Ds1, fun r => if r = t + 1 then N + Ds.size else S r, by omega, h1D, ?_, ?_⟩
          · intro w hw
            have a1 := hsold w hw; have a2 := h1old w (by omega)
            exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
          · intro r hr
            by_cases hrt : r = t + 1
            · subst hrt
              simp only [↓reduceIte]
              refine ⟨by omega, by rw [h1dep, (hsold (xs[L - 1 - (t + 1)]'(by omega)).1 (by omega)).2, (hpold _ hxt.1).2, hxt.2.2.1]; omega, fun l => ?_⟩
              rw [h1supp, Finset.mem_union, hSt.2.2 l, (hsold (xs[L - 1 - (t + 1)]'(by omega)).1 (by omega)).1, (hpold _ hxt.1).1]
              constructor
              · rintro (⟨j, hj, hjge, hl⟩ | hl)
                · exact ⟨j, hj, by omega, hl⟩
                · exact ⟨L - 1 - (t + 1), by omega, le_refl _, hl⟩
              · rintro ⟨j, hj, hjge, hl⟩
                by_cases hge : L - 1 - t ≤ j
                · exact Or.inl ⟨j, hj, hge, hl⟩
                · have hjeq : j = L - 1 - (t + 1) := by omega
                  subst hjeq; exact Or.inr hl
            · simp only [hrt, ↓reduceIte]
              have hr' := hS r (by omega)
              have h1 := h1old (S r) hr'.1
              exact ⟨by omega, by rw [h1.2]; exact hr'.2.1, fun l => by rw [h1.1]; exact hr'.2.2 l⟩
      rcases hsuf (L - 2) (le_refl _) with ⟨Ds, S, hssz, hsD, hsold, hS⟩
      have hom : ∀ t (ht : t ≤ L - 2),
          ∃ (Do : Circuit) (O : Nat → Nat),
            Do.size = Ds.size + t ∧
            IsOrCirc N Do ∧
            (∀ w < N + Ds.size, supp N Do w = supp N Ds w ∧ wdepth N Do w = wdepth N Ds w) ∧
            ∀ idx < L, (idx = 0 ∨ idx = L - 1 ∨ idx ≤ t) →
              O idx < N + Do.size ∧ wdepth N Do (O idx) ≤ L - 1 ∧
              (∀ l : Fin N, l ∈ supp N Do (O idx) ↔ ∃ (j : Nat) (hj : j < L), j ≠ idx ∧ l ∈ supp N D (xs[j]).1) := by
        intro t
        induction t with
        | zero =>
          intro _
          refine ⟨Ds, fun idx => if idx = 0 then S (L - 2) else P (L - 2), by simp, hsD, fun _ _ => ⟨rfl, rfl⟩, ?_⟩
          intro idx hidx hcond
          rcases hcond with rfl | hlast | h0
          · simp only [↓reduceIte]
            have hSL := hS (L - 2) (le_refl _)
            refine ⟨hSL.1, by omega, fun l => ?_⟩
            rw [hSL.2.2 l]
            constructor
            · rintro ⟨j, hj, hjge, hl⟩; exact ⟨j, hj, by omega, hl⟩
            · rintro ⟨j, hj, hne, hl⟩; exact ⟨j, hj, by omega, hl⟩
          · have hne0 : idx ≠ 0 := by omega
            simp only [hne0, ↓reduceIte]
            have hPL := hP (L - 2) (le_refl _)
            have hs1 := hsold (P (L - 2)) hPL.1
            refine ⟨by omega, by rw [hs1.2]; omega, fun l => ?_⟩
            rw [hs1.1, hPL.2.2 l]
            constructor
            · rintro ⟨j, hj, hjle, hl⟩; exact ⟨j, hj, by omega, hl⟩
            · rintro ⟨j, hj, hne, hl⟩; exact ⟨j, hj, by omega, hl⟩
          · have h0' : idx = 0 := by omega
            subst h0'
            simp only [↓reduceIte]
            have hSL := hS (L - 2) (le_refl _)
            refine ⟨hSL.1, by omega, fun l => ?_⟩
            rw [hSL.2.2 l]
            constructor
            · rintro ⟨j, hj, hjge, hl⟩; exact ⟨j, hj, by omega, hl⟩
            · rintro ⟨j, hj, hne, hl⟩; exact ⟨j, hj, by omega, hl⟩
        | succ t iho =>
          intro ht
          rcases iho (by omega) with ⟨Do, O, hosz, hoD, hoold, hO⟩
          have hPt := hP t (by omega)
          have hSt := hS (L - 2 - (t + 1)) (by omega)
          have happ := append_one_or N Do hoD (P t) (S (L - 2 - (t + 1))) (by omega) (by omega)
          set Do1 : Circuit := ⟨Do.gates ++ [⟨GateOp.or, [P t, S (L - 2 - (t + 1))]⟩], 0⟩
          rcases happ with ⟨h1sz, h1D, h1old, h1supp, h1dep⟩
          refine ⟨Do1, fun idx => if idx = t + 1 then N + Do.size else O idx, by omega, h1D, ?_, ?_⟩
          · intro w hw
            have a1 := hoold w hw; have a2 := h1old w (by omega)
            exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
          · intro idx hidx hcond
            by_cases hit : idx = t + 1
            · subst hit
              simp only [↓reduceIte]
              have hPold := hoold (P t) (by omega)
              have hPold2 := hsold (P t) hPt.1
              have hSold := hoold (S (L - 2 - (t + 1))) hSt.1
              refine ⟨by omega, by rw [h1dep, hPold.2, hPold2.2, hSold.2]; omega, fun l => ?_⟩
              rw [h1supp, Finset.mem_union, hPold.1, hPold2.1, hPt.2.2 l, hSold.1, hSt.2.2 l]
              constructor
              · rintro (⟨j, hj, hjle, hl⟩ | ⟨j, hj, hjge, hl⟩)
                · exact ⟨j, hj, by omega, hl⟩
                · have hsub : L - 1 - (L - 2 - (t + 1)) = t + 2 := by
                    revert ht; generalize L = LL; intro ht; omega
                  rw [hsub] at hjge
                  exact ⟨j, hj, by omega, hl⟩
              · rintro ⟨j, hj, hne, hl⟩
                by_cases hjlt : j ≤ t
                · exact Or.inl ⟨j, hj, hjlt, hl⟩
                · exact Or.inr ⟨j, hj, by omega, hl⟩
            · simp only [hit, ↓reduceIte]
              have hcond' : idx = 0 ∨ idx = L - 1 ∨ idx ≤ t := by omega
              have hr := hO idx hidx hcond'
              have h1 := h1old (O idx) hr.1
              exact ⟨by omega, by rw [h1.2]; exact hr.2.1, fun l => by rw [h1.1]; exact hr.2.2 l⟩
      rcases hom (L - 2) (le_refl _) with ⟨Do, O, hosz, hoD, hoold, hO⟩
      have hfin : ∀ t (ht : t ≤ L),
          ∃ (Df : Circuit) (outs : List Nat),
            Df.size = Do.size + t ∧
            IsOrCirc N Df ∧
            (∀ w < N + Do.size, supp N Df w = supp N Do w ∧ wdepth N Df w = wdepth N Do w) ∧
            ∃ (hol : outs.length = t),
            ∀ idx (hidx : idx < t),
              outs[idx]'(by omega) < N + Df.size ∧
              wdepth N Df (outs[idx]'(by omega)) ≤ L ∧
              (∀ l : Fin N, l ∈ supp N Df (outs[idx]'(by omega)) ↔
                l ∈ supp N D (xs[idx]'(by omega)).2 ∨ ∃ (j : Nat) (hj : j < L), j ≠ idx ∧ l ∈ supp N D (xs[j]).1) := by
        intro t
        induction t with
        | zero =>
          exact fun _ => ⟨Do, [], by simp, hoD, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ h => by simp at h⟩
        | succ t ihf =>
          intro ht
          rcases ihf (by omega) with ⟨Df, outs, hfsz, hfD, hfold, hol, houts⟩
          have hOt := hO t (by omega) (by omega)
          have hxt := hxs xs[t] (List.getElem_mem (by omega))
          have happ := append_one_or N Df hfD (O t) (xs[t]'(by omega)).2 (by omega) (by omega)
          set Df1 : Circuit := ⟨Df.gates ++ [⟨GateOp.or, [O t, (xs[t]'(by omega)).2]⟩], 0⟩
          rcases happ with ⟨h1sz, h1D, h1old, h1supp, h1dep⟩
          refine ⟨Df1, outs ++ [N + Df.size], by omega, h1D, ?_, by simp [hol], ?_⟩
          · intro w hw
            have a1 := hfold w hw; have a2 := h1old w (by omega)
            exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
          · intro idx hidx
            by_cases hlt : idx < t
            · have hget : (outs ++ [N + Df.size])[idx]'(by simp [hol]; omega) = outs[idx]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
              rw [hget]
              rcases houts idx hlt with ⟨h1', h2', h3'⟩
              have ho1 := h1old (outs[idx]'(by omega)) h1'
              exact ⟨by omega, by rw [ho1.2]; exact h2', fun l => by rw [ho1.1]; exact h3' l⟩
            · have heq : idx = t := by omega
              subst idx
              have hget : (outs ++ [N + Df.size])[t]'(by simp [hol]) = N + Df.size := by
                rw [List.getElem_append_right (by omega)]
                simp [hol]
              rw [hget]
              have hOt_old := hfold (O t) hOt.1
              have hxt_old := hfold (xs[t]'(by omega)).2 (by omega)
              have hxt_o1 := hoold (xs[t]'(by omega)).2 (by omega)
              have hxt_o2 := hsold (xs[t]'(by omega)).2 (by omega)
              have hxt_o3 := hpold (xs[t]'(by omega)).2 hxt.2.1
              refine ⟨by omega, by rw [h1dep, hOt_old.2, hxt_old.2, hxt_o1.2, hxt_o2.2, hxt_o3.2]; omega, fun l => ?_⟩
              rw [h1supp, Finset.mem_union, hOt_old.1, hOt.2.2 l, hxt_old.1, hxt_o1.1, hxt_o2.1, hxt_o3.1, or_comm]
      rcases hfin L (le_refl _) with ⟨Df, outs, hfsz, hfD, hfold, hol, houts⟩
      refine ⟨Df, outs, ?_, hfD, ?_, hol, houts⟩
      · have hge3' : 3 ≤ xs.length := hge3
        rw [if_pos hge3']; omega
      · intro w hw
        have a1 := hpold w hw
        have a2 := hsold w (by omega)
        have a3 := hoold w (by omega)
        have a4 := hfold w (by omega)
        exact ⟨a4.1.trans (a3.1.trans (a2.1.trans a1.1)),
               a4.2.trans (a3.2.trans (a2.2.trans a1.2))⟩

lemma supp_card_le_pow_level (N : Nat) (C : Circuit) (hC : IsOrCirc N C)
    (level : Nat → Nat) (hl0 : ∀ w < N, level w = 0)
    (hlg : ∀ j < C.size, ∀ u ∈ (NestedCover.gateAt C j).inputs, level u < level (N + j)) :
    ∀ w < N + C.size, (supp N C w).card ≤ 2 ^ (level w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hwN : w < N
    · rw [supp_input N C w hwN, hl0 w hwN]; simp
    · set j := w - N
      have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
      have hwj : w = N + j := by omega
      have hgj := hC.2 C.gates[j] (List.getElem_mem hj)
      rcases gate_inputs_pair C.gates[j] hgj.2 with ⟨a, b, hab⟩
      have ha : a < N + j := by
        have := hC.1 j hj a; rw [gateAt_eq_getElem C j hj, hab] at this; exact this (by simp)
      have hb : b < N + j := by
        have := hC.1 j hj b; rw [gateAt_eq_getElem C j hj, hab] at this; exact this (by simp)
      have hla : level a < level (N + j) := by
        have := hlg j hj a; rw [gateAt_eq_getElem C j hj, hab] at this; exact this (by simp)
      have hlb : level b < level (N + j) := by
        have := hlg j hj b; rw [gateAt_eq_getElem C j hj, hab] at this; exact this (by simp)
      rw [hwj, supp_gate N C j hj a b hgj.1 hab ha hb]
      have hca := ih a (by omega) (by omega)
      have hcb := ih b (by omega) (by omega)
      have hpa : 2 ^ level a ≤ 2 ^ (level (N + j) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpb : 2 ^ level b ≤ 2 ^ (level (N + j) - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow : 2 ^ (level (N + j) - 1) + 2 ^ (level (N + j) - 1) = 2 ^ level (N + j) := by
        have hpos : 1 ≤ level (N + j) := by omega
        have heq : level (N + j) = (level (N + j) - 1) + 1 := by omega
        conv_rhs => rw [heq, pow_succ]
        ring
      have hun := Finset.card_union_le (supp N C a) (supp N C b)
      omega

lemma full_decomp_to_level (N : Nat) (C : Circuit) (hC : IsOrCirc N C)
    (level : Nat → Nat) (hl0 : ∀ w < N, level w = 0)
    (hlg : ∀ j < C.size, ∀ u ∈ (NestedCover.gateAt C j).inputs, level u < level (N + j))
    (h : Nat) :
    ∀ k : Nat, ∀ w < N + C.size, level w = h + k → (supp N C w).card = 2 ^ (h + k) →
      ∃ B : Finset Nat,
        (∀ u ∈ B, u < N + C.size ∧ level u = h ∧ (supp N C u).card = 2 ^ h ∧ supp N C u ⊆ supp N C w) ∧
        (∀ u ∈ B, ∀ v ∈ B, u ≠ v → Disjoint (supp N C u) (supp N C v)) ∧
        supp N C w = B.biUnion (fun u => supp N C u) := by
  intro k
  induction k with
  | zero =>
    intro w hw hlw hcard
    refine ⟨{w}, ?_, ?_, by simp⟩
    · intro u hu
      rw [Finset.mem_singleton.1 hu]
      exact ⟨hw, by simpa using hlw, by simpa using hcard, Finset.Subset.refl _⟩
    · intro u hu v hv hne
      rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv] at hne
      exact absurd rfl hne
  | succ k ih =>
    intro w hw hlw hcard
    have hw_ge : N ≤ w := by
      by_contra hlt
      have := hl0 w (Nat.lt_of_not_le hlt)
      omega
    set j := w - N
    have hj : j < C.gates.length := by simp [Circuit.size] at hw; omega
    have hwj : w = N + j := by omega
    have hgj := hC.2 C.gates[j] (List.getElem_mem hj)
    rcases gate_inputs_pair C.gates[j] hgj.2 with ⟨a, b, hab⟩
    have ha : a < N + j := by
      have := hC.1 j hj a; rw [gateAt_eq_getElem C j hj, hab] at this; exact this (by simp)
    have hb : b < N + j := by
      have := hC.1 j hj b; rw [gateAt_eq_getElem C j hj, hab] at this; exact this (by simp)
    have hla : level a < h + (k + 1) := by
      have := hlg j hj a; rw [gateAt_eq_getElem C j hj, hab] at this; rw [← hwj, hlw] at this; exact this (by simp)
    have hlb : level b < h + (k + 1) := by
      have := hlg j hj b; rw [gateAt_eq_getElem C j hj, hab] at this; rw [← hwj, hlw] at this; exact this (by simp)
    have hsupp_w : supp N C w = supp N C a ∪ supp N C b := by
      rw [hwj]; exact supp_gate N C j hj a b hgj.1 hab ha hb
    have hca := supp_card_le_pow_level N C hC level hl0 hlg a (by simp [Circuit.size]; omega)
    have hcb := supp_card_le_pow_level N C hC level hl0 hlg b (by simp [Circuit.size]; omega)
    have hpa : 2 ^ level a ≤ 2 ^ (h + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hpb : 2 ^ level b ≤ 2 ^ (h + k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hun := Finset.card_union_add_card_inter (supp N C a) (supp N C b)
    have hpow : 2 ^ (h + (k + 1)) = 2 ^ (h + k) + 2 ^ (h + k) := by
      have : h + (k + 1) = (h + k) + 1 := by omega
      rw [this, pow_succ]; ring
    have hca_eq : (supp N C a).card = 2 ^ (h + k) := by rw [hsupp_w] at hcard; omega
    have hcb_eq : (supp N C b).card = 2 ^ (h + k) := by rw [hsupp_w] at hcard; omega
    have hinter0 : (supp N C a ∩ supp N C b).card = 0 := by rw [hsupp_w] at hcard; omega
    have hab_disj : Disjoint (supp N C a) (supp N C b) :=
      Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 hinter0)
    have hpa_eq : 2 ^ level a = 2 ^ (h + k) := by omega
    have hpb_eq : 2 ^ level b = 2 ^ (h + k) := by omega
    have hla_eq : level a = h + k := (Nat.pow_right_injective (by omega : 2 ≤ 2)) hpa_eq
    have hlb_eq : level b = h + k := (Nat.pow_right_injective (by omega : 2 ≤ 2)) hpb_eq
    rcases ih a (by simp [Circuit.size]; omega) hla_eq hca_eq with ⟨Ba, hBa, hBa_disj, hBa_eq⟩
    rcases ih b (by simp [Circuit.size]; omega) hlb_eq hcb_eq with ⟨Bb, hBb, hBb_disj, hBb_eq⟩
    refine ⟨Ba ∪ Bb, ?_, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.1 hu with hu1 | hu2
      · rcases hBa u hu1 with ⟨u1, u2, u3, u4⟩
        exact ⟨u1, u2, u3, u4.trans (by rw [hsupp_w]; exact Finset.subset_union_left)⟩
      · rcases hBb u hu2 with ⟨u1, u2, u3, u4⟩
        exact ⟨u1, u2, u3, u4.trans (by rw [hsupp_w]; exact Finset.subset_union_right)⟩
    · intro u hu v hv hne
      rcases Finset.mem_union.1 hu with hu1 | hu2 <;> rcases Finset.mem_union.1 hv with hv1 | hv2
      · exact hBa_disj u hu1 v hv1 hne
      · exact Disjoint.mono (hBa u hu1).2.2.2 (hBb v hv2).2.2.2 hab_disj
      · exact Disjoint.mono (hBb u hu2).2.2.2 (hBa v hv1).2.2.2 hab_disj.symm
      · exact hBb_disj u hu2 v hv2 hne
    · rw [Finset.union_biUnion, ← hBa_eq, ← hBb_eq, hsupp_w]

lemma sum_pow_two_range (m : Nat) (hm : 1 ≤ m) :
    ∑ h ∈ Finset.Ico 1 m, 2 ^ (m - h) = 2 ^ m - 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 0
    · subst hm1; simp
    · have hm_ge : 1 ≤ m := by omega
      have hsplit : Finset.Ico 1 (m + 1) = insert 1 (Finset.Ico 2 (m + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift : ∑ h ∈ Finset.Ico 2 (m + 1), 2 ^ (m + 1 - h) =
          ∑ h ∈ Finset.Ico 1 m, 2 ^ (m - h) := by
        apply Finset.sum_nbij (· - 1)
        · intro x hx; simp only [Finset.mem_coe, Finset.mem_Ico] at hx ⊢; omega
        · intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Ico] at hx hy; dsimp at hxy; omega
        · intro y hy; simp only [Finset.mem_coe, Finset.mem_Ico] at hy
          exact ⟨y + 1, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, Nat.add_sub_cancel y 1⟩
        · intro x hx; simp only [Finset.mem_coe, Finset.mem_Ico] at hx; congr 1; omega
      rw [hshift, ih hm_ge]
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
      have hge2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm_ge
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub, hpow]
      omega


def MakesFull (n : Nat) (C : Circuit) : Prop :=
  IsOrCirc (2 * n) C ∧ ∀ i : Fin n, ∃ w < 2 * n + C.size, supp (2 * n) C w = fullWord n i

def ShallowAt (n : Nat) (C : Circuit) (h : Nat) : Prop :=
  ∃ level : Nat → Nat, (∀ w < 2 * n, level w = 0) ∧
    ∀ j < C.size, level (2 * n + j) ≤ h ∧
      ∀ w ∈ (NestedCover.gateAt C j).inputs, level w < level (2 * n + j)

lemma build_from_xs (n : Nat) (C : Circuit) (outs : List Nat)
    (hOr : IsOrCirc (2 * n) C) (hol : outs.length = n)
    (houts : ∀ idx (hidx : idx < n), outs[idx]'(by omega) < 2 * n + C.size ∧
      ∀ l : Fin (2 * n), l ∈ supp (2 * n) C (outs[idx]'(by omega)) ↔
        l ∈ supp (2 * n) ⟨[], 0⟩ (2 * idx + 1) ∨
        ∃ (j : Nat) (hj : j < n), j ≠ idx ∧ l ∈ supp (2 * n) ⟨[], 0⟩ (2 * j)) :
    ∀ i : Fin n, ∃ w < 2 * n + C.size, supp (2 * n) C w = fullWord n i := by
  intro i
  rcases houts i.val i.isLt with ⟨hw, hsupp⟩
  refine ⟨outs[i.val]'(by omega), hw, ?_⟩
  ext l
  rw [hsupp l, supp_input (2 * n) ⟨[], 0⟩ (2 * i.val + 1) (by omega), Finset.mem_singleton, mem_fullWord]
  constructor
  · rintro (rfl | ⟨j, hj, hne, hl⟩)
    · left; dsimp; exact ⟨by omega, by omega⟩
    · rw [supp_input (2 * n) ⟨[], 0⟩ (2 * j) (by omega), Finset.mem_singleton] at hl
      subst hl
      right; dsimp; exact ⟨by omega, by omega⟩
  · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
    · left; exact Fin.ext (by dsimp; omega)
    · right
      refine ⟨l.val / 2, by omega, by omega, ?_⟩
      rw [supp_input (2 * n) ⟨[], 0⟩ (2 * (l.val / 2)) (by omega), Finset.mem_singleton]
      exact Fin.ext (by dsimp; omega)

lemma part2_lb (n : Nat) (hn : 3 ≤ n) (C : Circuit) (hC : MakesFull n C) :
    4 * n ≤ C.size + 6 := by
  rcases hC with ⟨hOr, hcov⟩
  let wOf : Fin n → Nat := fun i => Classical.choose (hcov i)
  have hw_lt : ∀ i, wOf i < 2 * n + C.size := fun i => (Classical.choose_spec (hcov i)).1
  have hw_supp : ∀ i, supp (2 * n) C (wOf i) = fullWord n i := fun i => (Classical.choose_spec (hcov i)).2
  let targs : Finset Nat := Finset.univ.image wOf
  have htarg_lt : ∀ w ∈ targs, w < 2 * n + C.size := by
    intro w hw; rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩; exact hw_lt i
  rcases trim_circuit_with_level (2 * n) C hOr targs htarg_lt with
    ⟨C', remap, hC'le, hC'Or, hC'cov, hC'sub, _, _⟩
  let emb : Fin n ↪ Fin (2 * n) :=
    ⟨fun j => ⟨2 * j.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let proj : Nat → Finset (Fin n) := fun w => Finset.univ.filter (fun m : Fin n => emb m ∈ supp (2 * n) C' w)
  let bypass : Finset Nat := (Finset.range C'.gates.length).filter (fun j =>
    ∀ a b, (NestedCover.gateAt C' j).inputs = [a, b] → proj a = ∅ ∨ proj b = ∅)
  have hfirst : ∀ i : Fin n, ∃ j ∈ bypass, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' (2 * n + j) := by
    intro i
    let S_i : Finset Nat := (Finset.range C'.gates.length).filter (fun j =>
      (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' (2 * n + j) ∧ (proj (2 * n + j)).Nonempty)
    have hSi_ne : S_i.Nonempty := by
      have hm : wOf i ∈ targs := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      rcases hC'cov (wOf i) hm with ⟨hlt, hsupp⟩
      rw [hw_supp i] at hsupp
      have hge : 2 * n ≤ remap (wOf i) := by
        by_contra hltN
        have hc : (supp (2 * n) C' (remap (wOf i))).card = 1 := by
          rw [supp_input (2 * n) C' _ (Nat.lt_of_not_le hltN)]; simp
        rw [hsupp, fullWord_card] at hc
        omega
      set j := remap (wOf i) - 2 * n
      have hadd : 2 * n + j = remap (wOf i) := by omega
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by simp [Circuit.size] at hlt; omega), ?_, ?_⟩⟩
      · rw [hadd, hsupp]; exact (pos_mem_fullWord n i i).2 rfl
      · let z : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
        have hne : z ≠ i := by
          intro h; have hv := congrArg Fin.val h; dsimp [z] at hv
          by_cases hl : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hl] at hv; omega
          · have : i.val + 1 = n := by omega
            rw [this, Nat.mod_self] at hv; omega
        refine ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
        rw [hadd, hsupp]
        exact (neg_mem_fullWord n z i).2 hne
    let jmin := S_i.min' hSi_ne
    have hjmin_mem : jmin ∈ S_i := Finset.min'_mem S_i hSi_ne
    rcases Finset.mem_filter.1 hjmin_mem with ⟨hjmin_r, hjmin_pos, hjmin_proj⟩
    have hjmin_lt : jmin < C'.gates.length := Finset.mem_range.1 hjmin_r
    refine ⟨jmin, Finset.mem_filter.2 ⟨hjmin_r, fun a b hab => ?_⟩, hjmin_pos⟩
    have hgj := hC'Or.2 C'.gates[jmin] (List.getElem_mem hjmin_lt)
    have ha : a < 2 * n + jmin := by have := hC'Or.1 jmin hjmin_lt a; rw [hab] at this; exact this (by simp)
    have hb : b < 2 * n + jmin := by have := hC'Or.1 jmin hjmin_lt b; rw [hab] at this; exact this (by simp)
    have hsg : supp (2 * n) C' (2 * n + jmin) = supp (2 * n) C' a ∪ supp (2 * n) C' b :=
      supp_gate (2 * n) C' jmin hjmin_lt a b hgj.1 (by rwa [← gateAt_eq_getElem C' jmin hjmin_lt]) ha hb
    rw [hsg, Finset.mem_union] at hjmin_pos
    have hemp_of_lt : ∀ u < 2 * n + jmin,
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' u → proj u = ∅ := by
      intro u hu hupos
      by_cases huN : u < 2 * n
      · rw [supp_input (2 * n) C' u huN, Finset.mem_singleton] at hupos
        ext m
        simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [supp_input (2 * n) C' u huN, Finset.mem_singleton]
        intro hm
        have h1 := congrArg Fin.val hupos
        have h2 := congrArg Fin.val hm
        change 2 * i.val + 1 = u at h1
        change 2 * m.val = u at h2
        omega
      · by_contra hne
        have hjp : u - 2 * n ∈ S_i := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_, ?_⟩
          · have : 2 * n + (u - 2 * n) = u := by omega
            rwa [this]
          · have : 2 * n + (u - 2 * n) = u := by omega
            rw [this]; exact Finset.nonempty_iff_ne_empty.2 hne
        have hle := Finset.min'_le S_i (u - 2 * n) hjp
        omega
    rcases hjmin_pos with hpa | hpb
    · exact Or.inl (hemp_of_lt a ha hpa)
    · exact Or.inr (hemp_of_lt b hb hpb)
  let jOf : Fin n → Nat := fun i => Classical.choose (hfirst i)
  have hjOf_mem : ∀ i, jOf i ∈ bypass := fun i => (Classical.choose_spec (hfirst i)).1
  have hjOf_pos : ∀ i, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' (2 * n + jOf i) :=
    fun i => (Classical.choose_spec (hfirst i)).2
  have hjOf_inj : Function.Injective jOf := by
    intro i z heq
    have hlt : jOf i < C'.size := Finset.mem_range.1 (Finset.mem_filter.1 (hjOf_mem i)).1
    rcases hC'sub (jOf i) hlt with ⟨w, hw, hsub⟩
    rcases Finset.mem_image.1 hw with ⟨r, _, rfl⟩
    rw [hw_supp r] at hsub
    have hi : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ fullWord n r := hsub (hjOf_pos i)
    have hz : (⟨2 * z.val + 1, by omega⟩ : Fin (2 * n)) ∈ fullWord n r := by
      have hz_pos := hjOf_pos z
      rw [← heq] at hz_pos
      exact hsub hz_pos
    rw [pos_mem_fullWord] at hi hz
    rw [hi, hz]
  have hbyp_ge : n ≤ bypass.card := by
    have hsub : Finset.univ.image jOf ⊆ bypass := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hjOf_mem i
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hjOf_inj, Finset.card_fin] at hc
    exact hc
  rcases erase_inputs (2 * n) n C' hC'Or emb with ⟨D, fD, hDsz, hDOr, hDcov⟩
  have hD_om : MakesOmissions n D := by
    refine ⟨hDOr, fun i => ?_⟩
    have hm : wOf i ∈ targs := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    rcases hC'cov (wOf i) hm with ⟨hlt, hsupp⟩
    rw [hw_supp i] at hsupp
    have hpeq : proj (remap (wOf i)) = Finset.univ.erase i := by
      ext m
      simp only [proj, Finset.mem_filter, Finset.mem_univ, true_and, and_true, hsupp, Finset.mem_erase, emb, Function.Embedding.coeFn_mk]
      exact neg_mem_fullWord n m i
    have hne : (proj (remap (wOf i))).Nonempty := by
      rw [hpeq]
      refine ⟨⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
      intro h; have hv := congrArg Fin.val h; dsimp at hv
      by_cases hl : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    rcases hDcov (remap (wOf i)) hlt hne with ⟨hflt, hfsupp⟩
    change supp n D (fD (remap (wOf i))) = proj (remap (wOf i)) at hfsupp
    exact ⟨fD (remap (wOf i)), hflt, by rw [hfsupp, hpeq]⟩
  have hlb := omissions_lb n hn D hD_om
  change D.size + bypass.card = C'.size at hDsz
  omega

lemma part3_ub (n : Nat) (hn : 3 ≤ n) :
    ∃ C, MakesFull n C ∧ C.size + 6 = 4 * n := by
  let xs : List (Nat × Nat) := (List.range n).map (fun i => (2 * i, 2 * i + 1))
  have hxs_len : xs.length = n := by simp [xs]
  have hxs_ok : ∀ p ∈ xs, p.1 < 2 * n + (⟨[], 0⟩ : Circuit).size ∧
      p.2 < 2 * n + (⟨[], 0⟩ : Circuit).size ∧
      wdepth (2 * n) ⟨[], 0⟩ p.1 = 0 ∧ wdepth (2 * n) ⟨[], 0⟩ p.2 = 0 := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨i, hi, rfl⟩
    have hilt : i < n := List.mem_range.1 hi
    exact ⟨by simp [Circuit.size]; omega, by simp [Circuit.size]; omega,
      wdepth_input (2 * n) ⟨[], 0⟩ (2 * i) (by omega),
      wdepth_input (2 * n) ⟨[], 0⟩ (2 * i + 1) (by omega)⟩
  have hinit : IsOrCirc (2 * n) ⟨[], 0⟩ := ⟨by intro j hj; simp at hj, by simp⟩
  rcases build_prefix_suffix_block (2 * n) ⟨[], 0⟩ hinit xs (by omega) hxs_ok with
    ⟨C, outs, hsz, hCOr, _, hol, houts⟩
  have hge3 : 3 ≤ xs.length := by omega
  have h0sz : (⟨[], 0⟩ : Circuit).size = 0 := rfl
  rw [if_pos hge3, hxs_len, h0sz, Nat.zero_add] at hsz
  refine ⟨C, ⟨hCOr, build_from_xs n C outs hCOr (by omega) ?_⟩, by omega⟩
  intro idx hidx
  rcases houts idx (by omega) with ⟨h1, _, h3⟩
  refine ⟨h1, fun l => ?_⟩
  rw [h3 l]
  have hxidx : xs[idx]'(by omega) = (2 * idx, 2 * idx + 1) := by simp [xs]
  rw [hxidx]
  constructor
  · rintro (h | ⟨j, hj, hne, hl⟩)
    · exact Or.inl h
    · have hxj : xs[j]'hj = (2 * j, 2 * j + 1) := by simp [xs]
      rw [hxj] at hl
      exact Or.inr ⟨j, by omega, hne, hl⟩
  · rintro (h | ⟨j, hj, hne, hl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨j, by omega, hne, ?_⟩
      have hxj : xs[j]'(by omega) = (2 * j, 2 * j + 1) := by simp [xs]
      rwa [hxj]

lemma part4_ub (n m : Nat) (hn : 3 ≤ n) (hnm : n ≤ 2 ^ m) :
    ∃ C, MakesFull n C ∧ ShallowAt n C m ∧ C.size + 2 ≤ n * m + 2 ^ m := by
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp at hnm <;> omega
  let xs : List (Nat × Nat) := (List.range n).map (fun i => (2 * i, 2 * i + 1))
  have hxs_len : xs.length = n := by simp [xs]
  set half := n / 2
  set L := xs.take half
  set R := xs.drop half
  have hLR : L ++ R = xs := List.take_append_drop half xs
  have hLlen : L.length = half := by simp [L, hxs_len]; omega
  have hRlen : R.length = n - half := by simp [R, hxs_len]
  have hL1 : 1 ≤ L.length := by omega
  have hR1 : 1 ≤ R.length := by omega
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have heq : m = (m - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    ring
  have hL2 : L.length ≤ 2 ^ (m - 1) := by omega
  have hR2 : R.length ≤ 2 ^ (m - 1) := by omega
  have hinit : IsOrCirc (2 * n) ⟨[], 0⟩ := ⟨by intro j hj; simp at hj, by simp⟩
  have hxs_ok : ∀ p ∈ xs, p.1 < 2 * n + (⟨[], 0⟩ : Circuit).size ∧
      p.2 < 2 * n + (⟨[], 0⟩ : Circuit).size ∧
      wdepth (2 * n) ⟨[], 0⟩ p.1 = 0 ∧ wdepth (2 * n) ⟨[], 0⟩ p.2 = 0 := by
    intro p hp
    rcases List.mem_map.1 hp with ⟨i, hi, rfl⟩
    have hilt : i < n := List.mem_range.1 hi
    exact ⟨by simp [Circuit.size]; omega, by simp [Circuit.size]; omega,
      wdepth_input (2 * n) ⟨[], 0⟩ (2 * i) (by omega),
      wdepth_input (2 * n) ⟨[], 0⟩ (2 * i + 1) (by omega)⟩
  rcases build_signed_tree (2 * n) ⟨[], 0⟩ hinit (m - 1) L hL1 hL2
      (fun p hp => hxs_ok p (hLR ▸ List.mem_append_left R hp)) with
    ⟨D1, anL, outsL, h1le, h1sz, h1D, h1old, hanL, handL, hansL, holL, houtsL⟩
  have hR_ok : ∀ p ∈ R, p.1 < 2 * n + D1.size ∧ p.2 < 2 * n + D1.size ∧
      wdepth (2 * n) D1 p.1 = 0 ∧ wdepth (2 * n) D1 p.2 = 0 := by
    intro p hp
    have h := hxs_ok p (hLR ▸ List.mem_append_right L hp)
    exact ⟨by simp [Circuit.size] at h; omega, by simp [Circuit.size] at h; omega,
      by rw [(h1old _ h.1).2, h.2.2.1], by rw [(h1old _ h.2.1).2, h.2.2.2]⟩
  rcases build_signed_tree (2 * n) D1 h1D (m - 1) R hR1 hR2 hR_ok with
    ⟨D2, anR, outsR, h2le, h2sz, h2D, h2old, hanR, handR, hansR, holR, houtsR⟩
  have hmap_or : ∀ (Db : Circuit) (hDb : IsOrCirc (2 * n) Db) (ws : List Nat) (peer : Nat),
      peer < 2 * n + Db.size → (∀ w ∈ ws, w < 2 * n + Db.size) →
      ∃ (Dc : Circuit) (res : List Nat),
        Dc.size = Db.size + ws.length ∧
        IsOrCirc (2 * n) Dc ∧
        (∀ w < 2 * n + Db.size, supp (2 * n) Dc w = supp (2 * n) Db w ∧ wdepth (2 * n) Dc w = wdepth (2 * n) Db w) ∧
        ∃ (hres_len : res.length = ws.length),
        ∀ idx (hidx : idx < ws.length),
          res[idx]'(by omega) < 2 * n + Dc.size ∧
          supp (2 * n) Dc (res[idx]'(by omega)) = supp (2 * n) Db ws[idx] ∪ supp (2 * n) Db peer ∧
          wdepth (2 * n) Dc (res[idx]'(by omega)) = max (wdepth (2 * n) Db ws[idx]) (wdepth (2 * n) Db peer) + 1 := by
    intro Db hDb ws peer hpeer hws
    induction ws generalizing Db with
    | nil =>
      exact ⟨Db, [], by simp, hDb, fun _ _ => ⟨rfl, rfl⟩, rfl, fun idx hidx => by simp at hidx⟩
    | cons u us ihw =>
      have hu : u < 2 * n + Db.size := hws u (by simp)
      have happ := append_one_or (2 * n) Db hDb u peer hu hpeer
      set Db1 : Circuit := ⟨Db.gates ++ [⟨GateOp.or, [u, peer]⟩], 0⟩
      rcases happ with ⟨hsz1, hD1', hold1, hsupp1, hdep1⟩
      rcases ihw Db1 hD1' (by omega) (fun v hv => by have := hws v (by simp [hv]); omega) with
        ⟨Dc, res', hszc, hDc, holdc, hresc, hres⟩
      refine ⟨Dc, (2 * n + Db.size) :: res', by simp; omega, hDc, ?_, by simp [hresc], ?_⟩
      · intro w hw
        have ha := hold1 w hw; have hb := holdc w (by omega)
        exact ⟨hb.1.trans ha.1, hb.2.trans ha.2⟩
      · intro idx hidx
        cases idx with
        | zero =>
          have hc := holdc (2 * n + Db.size) (by omega)
          simp only [List.getElem_cons_zero]
          refine ⟨by omega, ?_, ?_⟩
          · rw [hc.1, hsupp1]
          · rw [hc.2, hdep1]
        | succ idx' =>
          have hidx' : idx' < us.length := by simp at hidx; omega
          rcases hres idx' hidx' with ⟨hr1, hr2, hr3⟩
          have hu' : us[idx'] < 2 * n + Db.size := hws us[idx'] (by simp)
          refine ⟨hr1, ?_, ?_⟩
          · simp only [List.getElem_cons_succ]; rw [hr2, (hold1 _ hu').1, (hold1 _ hpeer).1]
          · simp only [List.getElem_cons_succ]; rw [hr3, (hold1 _ hu').2, (hold1 _ hpeer).2]
  have houtsL_lt : ∀ w ∈ outsL, w < 2 * n + D2.size := by
    intro w hw; rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
    have := (houtsL idx (by omega)).1; omega
  rcases hmap_or D2 h2D outsL anR hanR houtsL_lt with ⟨D3, resL, h3sz, h3D, h3old, hresL_len, hresL⟩
  have houtsR_lt : ∀ w ∈ outsR, w < 2 * n + D3.size := by
    intro w hw; rcases List.mem_iff_getElem.1 hw with ⟨idx, hidx, rfl⟩
    have := (houtsR idx (by omega)).1; omega
  rcases hmap_or D3 h3D outsR anL (by omega) houtsR_lt with ⟨D4, resR, h4sz, h4D, h4old, hresR_len, hresR⟩
  have hD4_cov : ∀ i : Fin n, ∃ w < 2 * n + D4.size, supp (2 * n) D4 w = fullWord n i := by
    apply build_from_xs n D4 (resL ++ resR) h4D (by simp [hresL_len, hresR_len, holL, holR]; omega)
    intro idx hidx
    by_cases hltL : idx < L.length
    · have hget_res : (resL ++ resR)[idx]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
          resL[idx]'(by omega) := by rw [List.getElem_append_left (by omega)]
      rw [hget_res]
      rcases hresL idx (by omega) with ⟨hr1, hr2, _⟩
      rcases houtsL idx hltL with ⟨ho1, _, ho3⟩
      have h43 := h4old (resL[idx]'(by omega)) hr1
      refine ⟨by omega, fun l => ?_⟩
      rw [h43.1, hr2, Finset.mem_union, (h2old _ ho1).1, ho3 l, hansR l]
      have hLidx : L[idx]'hltL = (2 * idx, 2 * idx + 1) := by simp [L, xs]
      rw [hLidx]
      constructor
      · rintro ((h2 | ⟨j, hj, hne, hl⟩) | ⟨p, hpR, hlp⟩)
        · exact Or.inl h2
        · refine Or.inr ⟨j, by omega, hne, ?_⟩
          have : L[j]'hj = (2 * j, 2 * j + 1) := by simp [L, xs]
          rwa [this] at hl
        · rcases List.mem_iff_getElem.1 hpR with ⟨j', hj', rfl⟩
          rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem hj'))).1).1] at hlp
          have : R[j']'hj' = (2 * (half + j'), 2 * (half + j') + 1) := by simp [R, xs]
          rw [this] at hlp
          exact Or.inr ⟨half + j', by omega, by omega, hlp⟩
      · rintro (h2 | ⟨j, hj, hne, hl⟩)
        · exact Or.inl (Or.inl h2)
        · by_cases hjL : j < L.length
          · refine Or.inl (Or.inr ⟨j, hjL, hne, ?_⟩)
            have : L[j]'hjL = (2 * j, 2 * j + 1) := by simp [L, xs]
            rwa [this]
          · refine Or.inr ⟨R[j - half]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem (by omega)))).1).1]
            have : R[j - half]'(by omega) = (2 * j, 2 * j + 1) := by
              simp only [R, xs, List.getElem_drop, List.getElem_map, List.getElem_range]
              congr 1 <;> omega
            rwa [this]
    · have hjR : idx - L.length < R.length := by omega
      have hget_res : (resL ++ resR)[idx]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
          resR[idx - L.length]'(by omega) := by rw [List.getElem_append_right (by omega)]; congr 1; omega
      rw [hget_res]
      rcases hresR (idx - L.length) (by omega) with ⟨hr1, hr2, _⟩
      rcases houtsR (idx - L.length) hjR with ⟨ho1, _, ho3⟩
      refine ⟨hr1, fun l => ?_⟩
      rw [hr2, Finset.mem_union, (h3old _ ho1).1, (h3old anL (by omega)).1, (h2old anL hanL).1, ho3 l, hansL l]
      have hRidx : R[idx - L.length]'hjR = (2 * idx, 2 * idx + 1) := by
        simp only [R, xs, List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1 <;> omega
      have hR2 : supp (2 * n) D1 (R[idx - L.length]'hjR).2 = supp (2 * n) ⟨[], 0⟩ (2 * idx + 1) := by
        rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem hjR))).2.1).1, hRidx]
      rw [hR2]
      constructor
      · rintro ((h2 | ⟨j, hj, hne, hl⟩) | ⟨p, hpL, hlp⟩)
        · exact Or.inl h2
        · rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem hj))).1).1] at hl
          have : R[j]'hj = (2 * (half + j), 2 * (half + j) + 1) := by simp [R, xs]
          rw [this] at hl
          exact Or.inr ⟨half + j, by omega, by omega, hl⟩
        · rcases List.mem_iff_getElem.1 hpL with ⟨j', hj', rfl⟩
          have : L[j']'hj' = (2 * j', 2 * j' + 1) := by simp [L, xs]
          rw [this] at hlp
          exact Or.inr ⟨j', by omega, by omega, hlp⟩
      · rintro (h2 | ⟨j, hj, hne, hl⟩)
        · exact Or.inl (Or.inl h2)
        · by_cases hjL : j < L.length
          · refine Or.inr ⟨L[j]'hjL, List.getElem_mem hjL, ?_⟩
            have : L[j]'hjL = (2 * j, 2 * j + 1) := by simp [L, xs]
            rwa [this]
          · refine Or.inl (Or.inr ⟨j - half, by omega, by omega, ?_⟩)
            rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem (by omega)))).1).1]
            have : R[j - half]'(by omega) = (2 * j, 2 * j + 1) := by
              simp only [R, xs, List.getElem_drop, List.getElem_map, List.getElem_range]
              congr 1 <;> omega
            rwa [this]
  let targs : Finset Nat := Finset.univ.image (fun i : Fin n => (resL ++ resR)[i.val]'(by simp [hresL_len, hresR_len, holL, holR]; omega))
  have htarg_lt : ∀ w ∈ targs, w < 2 * n + D4.size := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩
    by_cases hltL : i.val < L.length
    · rw [List.getElem_append_left (by omega)]
      have := (hresL i.val (by omega)).1; omega
    · rw [List.getElem_append_right (by omega)]
      simp only [hresL_len, holL]
      exact (hresR (i.val - L.length) (by omega)).1
  have htarg_dep : ∀ w ∈ targs, wdepth (2 * n) D4 w ≤ m := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩
    by_cases hltL : i.val < L.length
    · rw [List.getElem_append_left (by omega)]
      rcases hresL i.val (by omega) with ⟨hr1, _, hr3⟩
      rcases houtsL i.val hltL with ⟨ho1, ho2, _⟩
      rw [(h4old _ hr1).2, hr3, (h2old _ ho1).2]
      omega
    · rw [List.getElem_append_right (by omega)]
      simp only [hresL_len, holL]
      rcases hresR (i.val - L.length) (by omega) with ⟨_, _, hr3⟩
      rcases houtsR (i.val - L.length) (by omega) with ⟨ho1, ho2, _⟩
      rw [hr3, (h3old _ ho1).2, (h3old anL (by omega)).2, (h2old anL hanL).2]
      omega
  rcases trim_shallow_of_wdepth (2 * n) D4 h4D targs htarg_lt m htarg_dep with
    ⟨C, remap, hCle, hCOr, hCcov, hCsh⟩
  have hC_sz_le : C.size + 2 ≤ n * m + 2 ^ m := by
    have hm1 : m = (m - 1) + 1 := by omega
    have hsum : L.length + R.length = n := by omega
    have hmul : n * m = L.length * (m - 1) + R.length * (m - 1) + n := by
      rw [← hsum]; conv_lhs => rw [hm1]
      ring
    have hpow2 : 2 ^ (m - 1) + 2 ^ (m - 1) = 2 ^ m := by
      conv_rhs => rw [hm1, pow_succ]
      ring
    have h0sz : (⟨[], 0⟩ : Circuit).size = 0 := rfl
    rw [h0sz, Nat.zero_add] at h1sz
    omega
  have hC_cov : ∀ i : Fin n, ∃ w < 2 * n + C.size, supp (2 * n) C w = fullWord n i := by
    intro i
    have hm : (resL ++ resR)[i.val]'(by simp [hresL_len, hresR_len, holL, holR]; omega) ∈ targs :=
      Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    rcases hCcov _ hm with ⟨hlt, hsupp⟩
    refine ⟨remap _, hlt, ?_⟩
    rw [hsupp]
    have hd4 := hD4_cov i
    have hidx : i.val < n := i.isLt
    ext l
    by_cases hltL : i.val < L.length
    · have hget_res : (resL ++ resR)[i.val]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
          resL[i.val]'(by omega) := by rw [List.getElem_append_left (by omega)]
      rw [hget_res]
      rcases hresL i.val (by omega) with ⟨hr1, hr2, _⟩
      rcases houtsL i.val hltL with ⟨ho1, _, ho3⟩
      rw [(h4old _ hr1).1, hr2, Finset.mem_union, (h2old _ ho1).1, ho3 l, hansR l, mem_fullWord]
      have hLidx : L[i.val]'hltL = (2 * i.val, 2 * i.val + 1) := by simp [L, xs]
      rw [hLidx, supp_input (2 * n) ⟨[], 0⟩ (2 * i.val + 1) (by omega), Finset.mem_singleton]
      constructor
      · rintro ((rfl | ⟨j, hj, hne, hl⟩) | ⟨p, hpR, hlp⟩)
        · left; dsimp; exact ⟨by omega, by omega⟩
        · have : L[j]'hj = (2 * j, 2 * j + 1) := by simp [L, xs]
          rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * j) (by omega), Finset.mem_singleton] at hl
          subst hl; right; dsimp; exact ⟨by omega, by omega⟩
        · rcases List.mem_iff_getElem.1 hpR with ⟨j', hj', rfl⟩
          rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem hj'))).1).1] at hlp
          have : R[j']'hj' = (2 * (half + j'), 2 * (half + j') + 1) := by simp [R, xs]
          rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * (half + j')) (by omega), Finset.mem_singleton] at hlp
          subst hlp; right; dsimp; exact ⟨by omega, by omega⟩
      · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
        · exact Or.inl (Or.inl (Fin.ext (by dsimp; omega)))
        · by_cases hjL : l.val / 2 < L.length
          · refine Or.inl (Or.inr ⟨l.val / 2, hjL, by omega, ?_⟩)
            have : L[l.val / 2]'hjL = (2 * (l.val / 2), 2 * (l.val / 2) + 1) := by simp [L, xs]
            rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * (l.val / 2)) (by omega), Finset.mem_singleton]
            exact Fin.ext (by dsimp; omega)
          · refine Or.inr ⟨R[l.val / 2 - half]'(by omega), List.getElem_mem (by omega), ?_⟩
            rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem (by omega)))).1).1]
            have : R[l.val / 2 - half]'(by omega) = (2 * (l.val / 2), 2 * (l.val / 2) + 1) := by
              simp only [R, xs, List.getElem_drop, List.getElem_map, List.getElem_range]
              congr 1 <;> omega
            rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * (l.val / 2)) (by omega), Finset.mem_singleton]
            exact Fin.ext (by dsimp; omega)
    · have hjR : i.val - L.length < R.length := by omega
      have hget_res : (resL ++ resR)[i.val]'(by simp [hresL_len, hresR_len, holL, holR]; omega) =
          resR[i.val - L.length]'(by omega) := by rw [List.getElem_append_right (by omega)]; congr 1; omega
      rw [hget_res]
      rcases hresR (i.val - L.length) (by omega) with ⟨_, hr2, _⟩
      rcases houtsR (i.val - L.length) hjR with ⟨ho1, _, ho3⟩
      rw [hr2, Finset.mem_union, (h3old _ ho1).1, (h3old anL (by omega)).1, (h2old anL hanL).1,
        ho3 l, hansL l, mem_fullWord]
      have hRidx : R[i.val - L.length]'hjR = (2 * i.val, 2 * i.val + 1) := by
        simp only [R, xs, List.getElem_drop, List.getElem_map, List.getElem_range]
        congr 1 <;> omega
      rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem hjR))).2.1).1, hRidx,
        supp_input (2 * n) ⟨[], 0⟩ (2 * i.val + 1) (by omega), Finset.mem_singleton]
      constructor
      · rintro ((rfl | ⟨j, hj, hne, hl⟩) | ⟨p, hpL, hlp⟩)
        · left; dsimp; exact ⟨by omega, by omega⟩
        · rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem hj))).1).1] at hl
          have : R[j]'hj = (2 * (half + j), 2 * (half + j) + 1) := by simp [R, xs]
          rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * (half + j)) (by omega), Finset.mem_singleton] at hl
          subst hl; right; dsimp; exact ⟨by omega, by omega⟩
        · rcases List.mem_iff_getElem.1 hpL with ⟨j', hj', rfl⟩
          have : L[j']'hj' = (2 * j', 2 * j' + 1) := by simp [L, xs]
          rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * j') (by omega), Finset.mem_singleton] at hlp
          subst hlp; right; dsimp; exact ⟨by omega, by omega⟩
      · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
        · exact Or.inl (Or.inl (Fin.ext (by dsimp; omega)))
        · by_cases hjL : l.val / 2 < L.length
          · refine Or.inr ⟨L[l.val / 2]'hjL, List.getElem_mem hjL, ?_⟩
            have : L[l.val / 2]'hjL = (2 * (l.val / 2), 2 * (l.val / 2) + 1) := by simp [L, xs]
            rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * (l.val / 2)) (by omega), Finset.mem_singleton]
            exact Fin.ext (by dsimp; omega)
          · refine Or.inl (Or.inr ⟨l.val / 2 - half, by omega, by omega, ?_⟩)
            rw [(h1old _ (hxs_ok _ (hLR ▸ List.mem_append_right L (List.getElem_mem (by omega)))).1).1]
            have : R[l.val / 2 - half]'(by omega) = (2 * (l.val / 2), 2 * (l.val / 2) + 1) := by
              simp only [R, xs, List.getElem_drop, List.getElem_map, List.getElem_range]
              congr 1 <;> omega
            rw [this, supp_input (2 * n) ⟨[], 0⟩ (2 * (l.val / 2)) (by omega), Finset.mem_singleton]
            exact Fin.ext (by dsimp; omega)
  refine ⟨C, ⟨hCOr, hC_cov⟩, hCsh, hC_sz_le⟩

lemma part5_lb (n m : Nat) (hn : 3 ≤ n) (hnm : n ≤ 2 ^ m) (hne : n = 2 ^ m)
    (C : Circuit) (hC : MakesFull n C) (hsh : ShallowAt n C m) :
    n * m + n ≤ C.size + 2 := by
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp at hnm <;> omega
  rcases hC with ⟨hOr, hcov⟩
  rcases hsh with ⟨level, hl0, hlg⟩
  let wOf : Fin n → Nat := fun i => Classical.choose (hcov i)
  have hw_lt : ∀ i, wOf i < 2 * n + C.size := fun i => (Classical.choose_spec (hcov i)).1
  have hw_supp : ∀ i, supp (2 * n) C (wOf i) = fullWord n i := fun i => (Classical.choose_spec (hcov i)).2
  let targs : Finset Nat := Finset.univ.image wOf
  have htarg_lt : ∀ w ∈ targs, w < 2 * n + C.size := by
    intro w hw; rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩; exact hw_lt i
  rcases trim_circuit_with_level (2 * n) C hOr targs htarg_lt with
    ⟨C', remap, hC'le, hC'Or, hC'cov, hC'sub, _, hC'lvl⟩
  rcases hC'lvl m level hl0 hlg with ⟨lvl, hlvl0, hlvlg⟩
  have hlvlg_lt : ∀ j < C'.size, ∀ u ∈ (NestedCover.gateAt C' j).inputs, lvl u < lvl (2 * n + j) :=
    fun j hj => (hlvlg j hj).2
  have hwi_spec : ∀ i : Fin n,
      let wi := remap (wOf i)
      wi < 2 * n + C'.size ∧ supp (2 * n) C' wi = fullWord n i ∧ lvl wi = m := by
    intro i
    have hm : wOf i ∈ targs := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    rcases hC'cov (wOf i) hm with ⟨hlt, hsupp⟩
    rw [hw_supp i] at hsupp
    have hcard_le := supp_card_le_pow_level (2 * n) C' hC'Or lvl hlvl0 hlvlg_lt (remap (wOf i)) hlt
    rw [hsupp, fullWord_card, hne] at hcard_le
    have hl_ge : m ≤ lvl (remap (wOf i)) := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 hcard_le
    have hl_le : lvl (remap (wOf i)) ≤ m := by
      by_cases hltN : remap (wOf i) < 2 * n
      · rw [hlvl0 _ hltN]; omega
      · have hj : remap (wOf i) - 2 * n < C'.size := by omega
        have hadd : 2 * n + (remap (wOf i) - 2 * n) = remap (wOf i) := by omega
        rw [← hadd]; exact (hlvlg _ hj).1
    exact ⟨hlt, hsupp, by omega⟩
  have hdecomp : ∀ (i : Fin n) (h : Nat), h ≤ m →
      ∃ B : Finset Nat,
        (∀ u ∈ B, u < 2 * n + C'.size ∧ lvl u = h ∧ (supp (2 * n) C' u).card = 2 ^ h ∧ supp (2 * n) C' u ⊆ fullWord n i) ∧
        (∀ u ∈ B, ∀ v ∈ B, u ≠ v → Disjoint (supp (2 * n) C' u) (supp (2 * n) C' v)) ∧
        fullWord n i = B.biUnion (fun u => supp (2 * n) C' u) := by
    intro i h hh
    rcases hwi_spec i with ⟨hlt, hsupp, hlm⟩
    have hkm : m = h + (m - h) := by omega
    rcases full_decomp_to_level (2 * n) C' hC'Or lvl hlvl0 hlvlg_lt h (m - h) (remap (wOf i)) hlt
        (by omega) (by rw [hsupp, fullWord_card, hne, ← hkm]) with ⟨B, hB, hBdisj, hBeq⟩
    rw [hsupp] at hB hBeq
    exact ⟨B, hB, hBdisj, hBeq⟩
  let Gpos : Finset Nat := (Finset.range C'.size).filter (fun j =>
    ∃ i : Fin n, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' (2 * n + j))
  have hGpos_ge : n * m ≤ Gpos.card := by
    have hpick : ∀ p : Fin n × Fin m, ∃ j ∈ Gpos,
        lvl (2 * n + j) = p.2.val + 1 ∧
        (⟨2 * p.1.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' (2 * n + j) := by
      intro ⟨i, h⟩
      rcases hdecomp i (h.val + 1) (by omega) with ⟨B, hB, _, hBeq⟩
      have hpos_mem : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ B.biUnion (fun u => supp (2 * n) C' u) := by
        rw [← hBeq]; exact (pos_mem_fullWord n i i).2 rfl
      rcases Finset.mem_biUnion.1 hpos_mem with ⟨u, huB, hupos⟩
      rcases hB u huB with ⟨ult, ulvl, _, _⟩
      have uge : 2 * n ≤ u := by
        by_contra hltN
        have := hlvl0 u (Nat.lt_of_not_le hltN); omega
      set j := u - 2 * n
      have hadd : 2 * n + j = u := by omega
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), i, by rwa [hadd]⟩,
        by rwa [hadd], by rwa [hadd]⟩
    let fpos : Fin n × Fin m → Nat := fun p => Classical.choose (hpick p)
    have hf_mem : ∀ p, fpos p ∈ Gpos := fun p => (Classical.choose_spec (hpick p)).1
    have hf_lvl : ∀ p, lvl (2 * n + fpos p) = p.2.val + 1 := fun p => (Classical.choose_spec (hpick p)).2.1
    have hf_pos : ∀ p, (⟨2 * p.1.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' (2 * n + fpos p) :=
      fun p => (Classical.choose_spec (hpick p)).2.2
    have hf_inj : Function.Injective fpos := by
      intro p1 p2 heq
      have hl1 := hf_lvl p1; have hl2 := hf_lvl p2
      rw [heq] at hl1
      have h2eq : p1.2 = p2.2 := Fin.ext (by omega)
      have hlt : fpos p1 < C'.size := (Finset.mem_range.1 (Finset.mem_filter.1 (hf_mem p1)).1)
      rcases hC'sub (fpos p1) hlt with ⟨w, hw, hsub⟩
      rcases Finset.mem_image.1 hw with ⟨r, _, rfl⟩
      rw [hw_supp r] at hsub
      have h1 := hsub (hf_pos p1)
      have h2 : (⟨2 * p2.1.val + 1, by omega⟩ : Fin (2 * n)) ∈ fullWord n r := by
        have h2p := hf_pos p2
        rw [← heq] at h2p
        exact hsub h2p
      rw [pos_mem_fullWord] at h1 h2
      exact Prod.ext (h1.trans h2.symm) h2eq
    have hsub : Finset.univ.image fpos ⊆ Gpos := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨p, _, rfl⟩; exact hf_mem p
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hc
    exact hc
  let Gpure : Nat → Finset Nat := fun h => (Finset.range C'.size).filter (fun j =>
    lvl (2 * n + j) = h ∧ ∀ i : Fin n, (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∉ supp (2 * n) C' (2 * n + j))
  have hGpure_ge : ∀ h ∈ Finset.Ico 1 m, 2 ^ (m - h) ≤ (Gpure h).card := by
    intro h hh
    rcases Finset.mem_Ico.1 hh with ⟨hh1, hhm⟩
    let U : Finset (Fin (2 * n)) := (Gpure h).biUnion (fun j => supp (2 * n) C' (2 * n + j))
    let X : Finset (Fin n) := Finset.univ.filter (fun r : Fin n => (⟨2 * r.val, by omega⟩ : Fin (2 * n)) ∉ U)
    have hcover_not_U : ∀ (i : Fin n), ∃ p_i : Nat,
        p_i < 2 * n + C'.size ∧ (supp (2 * n) C' p_i).card = 2 ^ h ∧
        (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' p_i ∧
        ∀ r : Fin n, r ≠ i → r ∈ X → (⟨2 * r.val, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' p_i := by
      intro i
      rcases hdecomp i h (by omega) with ⟨B, hB, hBdisj, hBeq⟩
      have hpos_mem : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ B.biUnion (fun u => supp (2 * n) C' u) := by
        rw [← hBeq]; exact (pos_mem_fullWord n i i).2 rfl
      rcases Finset.mem_biUnion.1 hpos_mem with ⟨pi, hpiB, hpipos⟩
      rcases hB pi hpiB with ⟨pilt, pilvl, picard, pisub⟩
      refine ⟨pi, pilt, picard, hpipos, fun r hne hrX => ?_⟩
      have hrnotU : (⟨2 * r.val, by omega⟩ : Fin (2 * n)) ∉ U := (Finset.mem_filter.1 hrX).2
      have hrmem : (⟨2 * r.val, by omega⟩ : Fin (2 * n)) ∈ B.biUnion (fun u => supp (2 * n) C' u) := by
        rw [← hBeq]; exact (neg_mem_fullWord n r i).2 hne
      rcases Finset.mem_biUnion.1 hrmem with ⟨u, huB, hru⟩
      rcases hB u huB with ⟨ult, ulvl, ucard, usub⟩
      by_cases hupos : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ∈ supp (2 * n) C' u
      · by_contra hnot
        have hne_u : u ≠ pi := fun heq => hnot (heq ▸ hru)
        exact Finset.disjoint_left.1 (hBdisj u huB pi hpiB hne_u) hupos hpipos
      · exfalso
        have uge : 2 * n ≤ u := by
          by_contra hltN; have := hlvl0 u (Nat.lt_of_not_le hltN); omega
        set ju := u - 2 * n
        have hadd : 2 * n + ju = u := by omega
        have hju_pure : ju ∈ Gpure h := by
          refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by rwa [hadd], fun z hz => ?_⟩
          rw [hadd] at hz
          have hzr := (pos_mem_fullWord n z i).1 (usub hz)
          subst hzr
          exact hupos hz
        exact hrnotU (Finset.mem_biUnion.2 ⟨ju, hju_pure, by rwa [hadd]⟩)
    have hX_lt : X.card < n := by
      by_contra hge
      have hXle := Finset.card_le_univ X
      rw [Fintype.card_fin] at hXle
      have hXeq : X = Finset.univ := Finset.eq_univ_of_card X (by rw [Fintype.card_fin]; omega)
      let i0 : Fin n := ⟨0, by omega⟩
      rcases hcover_not_U i0 with ⟨pi, _, picard, hpipos, hpicov⟩
      have hsub : fullWord n i0 ⊆ supp (2 * n) C' pi := by
        intro l hl
        rcases (mem_fullWord n i0 l).1 hl with ⟨hm, hd⟩ | ⟨hm, hd⟩
        · have heq : l = ⟨2 * i0.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [heq]
        · let r : Fin n := ⟨l.val / 2, by omega⟩
          have hne : r ≠ i0 := fun h => hd (congrArg Fin.val h)
          have heq : l = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp [r]; omega)
          rw [heq]
          exact hpicov r hne (by rw [hXeq]; exact Finset.mem_univ _)
      have hc := Finset.card_le_card hsub
      rw [fullWord_card, picard, hne] at hc
      have hlt_pow : 2 ^ h < 2 ^ m := Nat.pow_lt_pow_right (by omega) hhm
      omega
    have hex_notX : ∃ i : Fin n, i ∉ X := by
      by_contra hall
      push_neg at hall
      have hXeq : X = Finset.univ := Finset.eq_univ_iff_forall.2 hall
      rw [hXeq, Finset.card_univ, Fintype.card_fin] at hX_lt
      omega
    rcases hex_notX with ⟨i0, hi0⟩
    rcases hcover_not_U i0 with ⟨pi, _, picard, hpipos, hpicov⟩
    let imgX : Finset (Fin (2 * n)) := X.image (fun r : Fin n => (⟨2 * r.val, by omega⟩ : Fin (2 * n)))
    have himg_sub : insert (⟨2 * i0.val + 1, by omega⟩ : Fin (2 * n)) imgX ⊆ supp (2 * n) C' pi := by
      intro l hl
      rcases Finset.mem_insert.1 hl with rfl | hlm
      · exact hpipos
      · rcases Finset.mem_image.1 hlm with ⟨r, hrX, rfl⟩
        have hne : r ≠ i0 := fun heq => hi0 (heq ▸ hrX)
        exact hpicov r hne hrX
    have hnot_in : (⟨2 * i0.val + 1, by omega⟩ : Fin (2 * n)) ∉ imgX := by
      intro hm
      rcases Finset.mem_image.1 hm with ⟨r, _, heq⟩
      have hv := congrArg Fin.val heq; dsimp at hv; omega
    have himg_card : imgX.card = X.card := by
      apply Finset.card_image_of_injective
      intro a b h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
    have hX_le : X.card + 1 ≤ 2 ^ h := by
      have hc := Finset.card_le_card himg_sub
      rw [Finset.card_insert_of_notMem hnot_in, himg_card, picard] at hc
      exact hc
    let covEv : Finset (Fin (2 * n)) := (Finset.univ \ X).image (fun r : Fin n => (⟨2 * r.val, by omega⟩ : Fin (2 * n)))
    have hcov_sub : covEv ⊆ U := by
      intro l hl
      rcases Finset.mem_image.1 hl with ⟨r, hr, rfl⟩
      have hrnotX : r ∉ X := (Finset.mem_sdiff.1 hr).2
      by_contra hnotU
      exact hrnotX (Finset.mem_filter.2 ⟨Finset.mem_univ _, hnotU⟩)
    have hcov_card : covEv.card = n - X.card := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
      · intro a b h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
    have hU_le : U.card ≤ (Gpure h).card * 2 ^ h := by
      calc U.card ≤ ∑ j ∈ Gpure h, (supp (2 * n) C' (2 * n + j)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Gpure h, 2 ^ h := by
            apply Finset.sum_le_sum
            intro j hj
            rcases Finset.mem_filter.1 hj with ⟨hjr, hlvl, _⟩
            have hlt : 2 * n + j < 2 * n + C'.size := by have := Finset.mem_range.1 hjr; omega
            have hc := supp_card_le_pow_level (2 * n) C' hC'Or lvl hlvl0 hlvlg_lt (2 * n + j) hlt
            rwa [hlvl] at hc
        _ = (Gpure h).card * 2 ^ h := by simp
    have hcov_le : n - X.card ≤ (Gpure h).card * 2 ^ h :=
      le_trans (by rw [← hcov_card]; exact Finset.card_le_card hcov_sub) hU_le
    have hpow_mul : 2 ^ (m - h) * 2 ^ h = 2 ^ m := by
      rw [← pow_add]; congr 1; omega
    have hstrict : (2 ^ (m - h) - 1) * 2 ^ h < (Gpure h).card * 2 ^ h := by
      have hpos : 1 ≤ 2 ^ (m - h) := Nat.one_le_pow _ _ (by omega)
      have hsub : (2 ^ (m - h) - 1) * 2 ^ h + 2 ^ h = 2 ^ m := by
        rw [Nat.sub_mul, one_mul, hpow_mul]
        have hle : 2 ^ h ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    have hlt_gp : 2 ^ (m - h) - 1 < (Gpure h).card :=
      Nat.lt_of_mul_lt_mul_right hstrict
    omega
  let allPure : Finset Nat := (Finset.Ico 1 m).biUnion Gpure
  have hallPure_card : allPure.card = ∑ h ∈ Finset.Ico 1 m, (Gpure h).card := by
    apply Finset.card_biUnion
    intro h1 _ h2 _ hne
    exact Finset.disjoint_left.2 (fun j hj1 hj2 =>
      hne ((Finset.mem_filter.1 hj1).2.1.symm.trans (Finset.mem_filter.1 hj2).2.1))
  have hdisj : Disjoint Gpos allPure := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases (Finset.mem_filter.1 hj1).2 with ⟨i, hi⟩
    rcases Finset.mem_biUnion.1 hj2 with ⟨h, _, hjh⟩
    exact (Finset.mem_filter.1 hjh).2.2 i hi
  have hsub_all : Gpos ∪ allPure ⊆ Finset.range C'.size := by
    apply Finset.union_subset
    · exact Finset.filter_subset _ _
    · intro j hj
      rcases Finset.mem_biUnion.1 hj with ⟨h, _, hjh⟩
      exact (Finset.mem_filter.1 hjh).1
  have hcard_tot := Finset.card_le_card hsub_all
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hallPure_card] at hcard_tot
  have hsum_ge : 2 ^ m - 2 ≤ ∑ h ∈ Finset.Ico 1 m, (Gpure h).card := by
    rw [← sum_pow_two_range m (by omega)]
    exact Finset.sum_le_sum hGpure_ge
  omega

lemma part6_ub (n m : Nat) (hn : 3 ≤ n) (hnm : n ≤ 2 ^ m) :
    ∃ C, MakesFull n C ∧ ShallowAt n C (m + 1) ∧ C.size ≤ 11 * 2 ^ m := by
  by_cases hm10 : m ≤ 10
  · rcases part4_ub n m hn hnm with ⟨C, hCm, ⟨level, hl0, hlg⟩, hCsz⟩
    refine ⟨C, hCm, ⟨level, hl0, fun j hj => ⟨le_trans (hlg j hj).1 (by omega), (hlg j hj).2⟩⟩, ?_⟩
    have hnm_le : n * m ≤ 2 ^ m * 10 := Nat.mul_le_mul hnm hm10
    omega
  · have hm11 : 11 ≤ m := by omega
    set a := Nat.log 2 m
    have ha_le : 2 ^ a ≤ m := Nat.pow_log_le_self 2 (by omega)
    have ha_lt : m < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) m
    have ha_lt_m : a < m := by
      by_contra hge
      have h1 : 2 ^ m ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
      have h2 : m < 2 ^ m := Nat.lt_two_pow_self
      omega
    set B := 2 ^ a
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    by_cases hnB : n ≤ B
    · let xs : List (Nat × Nat) := (List.range n).map (fun i => (2 * i, 2 * i + 1))
      have hxs_len : xs.length = n := by simp [xs]
      have hinit : IsOrCirc (2 * n) ⟨[], 0⟩ := ⟨by intro j hj; simp at hj, by simp⟩
      have hxs_ok : ∀ p ∈ xs, p.1 < 2 * n + (⟨[], 0⟩ : Circuit).size ∧
          p.2 < 2 * n + (⟨[], 0⟩ : Circuit).size ∧
          wdepth (2 * n) ⟨[], 0⟩ p.1 = 0 ∧ wdepth (2 * n) ⟨[], 0⟩ p.2 = 0 := by
        intro p hp
        rcases List.mem_map.1 hp with ⟨i, hi, rfl⟩
        have hilt : i < n := List.mem_range.1 hi
        exact ⟨by simp [Circuit.size]; omega, by simp [Circuit.size]; omega,
          wdepth_input (2 * n) ⟨[], 0⟩ (2 * i) (by omega),
          wdepth_input (2 * n) ⟨[], 0⟩ (2 * i + 1) (by omega)⟩
      rcases build_prefix_suffix_block (2 * n) ⟨[], 0⟩ hinit xs (by omega) hxs_ok with
        ⟨C, outs, hsz, hCOr, _, hol, houts⟩
      have hge3 : 3 ≤ xs.length := by omega
      have h0sz : (⟨[], 0⟩ : Circuit).size = 0 := rfl
      rw [if_pos hge3, hxs_len, h0sz, Nat.zero_add] at hsz
      have hCcov : ∀ i : Fin n, ∃ w < 2 * n + C.size, supp (2 * n) C w = fullWord n i := by
        apply build_from_xs n C outs hCOr (by omega)
        intro idx hidx
        rcases houts idx (by omega) with ⟨h1, _, h3⟩
        refine ⟨h1, fun l => ?_⟩
        rw [h3 l]
        have hxidx : xs[idx]'(by omega) = (2 * idx, 2 * idx + 1) := by simp [xs]
        rw [hxidx]
        constructor
        · rintro (h | ⟨j, hj, hne, hl⟩)
          · exact Or.inl h
          · have hxj : xs[j]'hj = (2 * j, 2 * j + 1) := by simp [xs]
            rw [hxj] at hl; exact Or.inr ⟨j, by omega, hne, hl⟩
        · rintro (h | ⟨j, hj, hne, hl⟩)
          · exact Or.inl h
          · refine Or.inr ⟨j, by omega, hne, ?_⟩
            have hxj : xs[j]'(by omega) = (2 * j, 2 * j + 1) := by simp [xs]
            rwa [hxj]
      let targs : Finset Nat := Finset.univ.image (fun i : Fin n => outs[i.val]'(by omega))
      have htarg_lt : ∀ w ∈ targs, w < 2 * n + C.size := by
        intro w hw; rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩; exact (houts i.val (by omega)).1
      have htarg_dep : ∀ w ∈ targs, wdepth (2 * n) C w ≤ m + 1 := by
        intro w hw; rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩
        have := (houts i.val (by omega)).2.1; omega
      rcases trim_shallow_of_wdepth (2 * n) C hCOr targs htarg_lt (m + 1) htarg_dep with
        ⟨C', remap, hC'le, hC'Or, hC'cov, hC'sh⟩
      have hC'mk : ∀ i : Fin n, ∃ w < 2 * n + C'.size, supp (2 * n) C' w = fullWord n i := by
        intro i
        have hm : outs[i.val]'(by omega) ∈ targs := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
        rcases hC'cov _ hm with ⟨hlt, hsupp⟩
        refine ⟨remap _, hlt, ?_⟩
        rw [hsupp]
        rcases houts i.val (by omega) with ⟨_, _, h3⟩
        ext l
        rw [h3 l, mem_fullWord]
        have hxidx : xs[i.val]'(by omega) = (2 * i.val, 2 * i.val + 1) := by simp [xs]
        rw [hxidx, supp_input (2 * n) ⟨[], 0⟩ (2 * i.val + 1) (by omega), Finset.mem_singleton]
        constructor
        · rintro (rfl | ⟨j, hj, hne, hl⟩)
          · left; dsimp; exact ⟨by omega, by omega⟩
          · have hxj : xs[j]'hj = (2 * j, 2 * j + 1) := by simp [xs]
            rw [hxj, supp_input (2 * n) ⟨[], 0⟩ (2 * j) (by omega), Finset.mem_singleton] at hl
            subst hl; right; dsimp; exact ⟨by omega, by omega⟩
        · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
          · exact Or.inl (Fin.ext (by dsimp; omega))
          · refine Or.inr ⟨l.val / 2, by omega, by omega, ?_⟩
            have hxj : xs[l.val / 2]'(by omega) = (2 * (l.val / 2), 2 * (l.val / 2) + 1) := by simp [xs]
            rw [hxj, supp_input (2 * n) ⟨[], 0⟩ (2 * (l.val / 2)) (by omega), Finset.mem_singleton]
            exact Fin.ext (by dsimp; omega)
      refine ⟨C', ⟨hC'Or, hC'mk⟩, hC'sh, by omega⟩
    · have hB_lt_n : B < n := Nat.lt_of_not_le hnB
      set M' := (n + B - 1) / B
      have hM'_ge2 : 2 ≤ M' := by
        have : 2 * B ≤ n + B - 1 := by omega
        exact (Nat.le_div_iff_mul_le hB_pos).2 this
      have hpow_split : 2 ^ (m - a) * B = 2 ^ m := by
        dsimp [B]; rw [← pow_add]; congr 1; omega
      have hM'_le : M' ≤ 2 ^ (m - a) := by
        have : n + B - 1 < (2 ^ (m - a) + 1) * B := by
          rw [add_mul, one_mul, hpow_split]; omega
        exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hB_pos).2 this)
      have hM'_mul_m : M' * (m - a) + 2 * M' ≤ 4 * 2 ^ m := by
        have h1 : M' * (m - a) ≤ 2 ^ (m - a) * m := Nat.mul_le_mul hM'_le (by omega)
        have h2 : 2 ^ (m - a) * m ≤ 2 ^ (m - a) * 2 ^ (a + 1) := Nat.mul_le_mul_left _ (by omega)
        have h3 : 2 ^ (m - a) * 2 ^ (a + 1) = 2 * 2 ^ m := by
          rw [← pow_add]
          have : m - a + (a + 1) = m + 1 := by omega
          rw [this, pow_succ]; ring
        have h4 : M' ≤ 2 ^ m := le_trans hM'_le (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have hblk_range : ∀ q < M', q * B < n := by
        intro q hq
        by_contra hge
        have : n ≤ q * B := Nat.le_of_not_lt hge
        have : n + B - 1 < (q + 1) * B := by rw [add_mul, one_mul]; omega
        have hlt : M' < q + 1 := (Nat.div_lt_iff_lt_mul hB_pos).2 this
        omega
      have hblk_cover : ∀ i < n, i / B < M' := by
        intro i hi
        have : (i / B) * B ≤ i := Nat.div_mul_le_self i B
        have : (i / B) * B + B ≤ n + B - 1 := by omega
        have : (i / B + 1) * B ≤ n + B - 1 := by rw [add_mul, one_mul]; exact this
        have : i / B + 1 ≤ M' := (Nat.le_div_iff_mul_le hB_pos).2 this
        omega
      let blkLen : Nat → Nat := fun q => min ((q + 1) * B) n - q * B
      have hblkLen_pos : ∀ q < M', 1 ≤ blkLen q ∧ blkLen q ≤ B := by
        intro q hq
        have := hblk_range q hq
        dsimp [blkLen]
        have : (q + 1) * B = q * B + B := by ring
        omega
      have hinit : IsOrCirc (2 * n) ⟨[], 0⟩ := ⟨by intro j hj; simp at hj, by simp⟩
      have hbuild_tots : ∀ t (ht : t ≤ M'),
          ∃ (Dt : Circuit) (tots : List Nat),
            Dt.size ≤ min (t * B) n ∧
            IsOrCirc (2 * n) Dt ∧
            ∃ (htl : tots.length = t),
            ∀ q (hq : q < t),
              tots[q]'(by omega) < 2 * n + Dt.size ∧
              wdepth (2 * n) Dt (tots[q]'(by omega)) ≤ a ∧
              ∀ l : Fin (2 * n), l ∈ supp (2 * n) Dt (tots[q]'(by omega)) ↔
                l.val % 2 = 0 ∧ q * B ≤ l.val / 2 ∧ l.val / 2 < min ((q + 1) * B) n := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨⟨[], 0⟩, [], by simp [Circuit.size], hinit, rfl, fun q hq => by simp at hq⟩
        | succ t iht =>
          intro ht
          rcases iht (by omega) with ⟨Dt, tots, htsz, htD, htl, htots⟩
          let ys : List Nat := (List.range (blkLen t)).map (fun r => 2 * (t * B + r))
          have hys_len : ys.length = blkLen t := by simp [ys]
          have hbp := hblkLen_pos t (by omega)
          have hys_ok : ∀ u ∈ ys, u < 2 * n + Dt.size := by
            intro u hu
            rcases List.mem_map.1 hu with ⟨r, hr, rfl⟩
            have hrlt := List.mem_range.1 hr
            dsimp [blkLen] at hrlt
            omega
          rcases build_or_tree (2 * n) Dt htD a ys (by omega) (by rw [hys_len]; exact hbp.2) hys_ok with
            ⟨Dt1, rt, h1sz, h1D, h1old, hrt, h1supp, h1dep⟩
          have hfold0 : (ys.map (wdepth (2 * n) Dt)).foldr max 0 = 0 := by
            apply foldr_max_eq_zero
            intro u hu
            rcases List.mem_map.1 hu with ⟨r, hr, rfl⟩
            have hrlt := List.mem_range.1 hr
            dsimp [blkLen] at hrlt
            exact wdepth_input (2 * n) Dt _ (by omega)
          have hsz1 : Dt1.size ≤ min ((t + 1) * B) n := by
            have hlt_n := hblk_range t (by omega)
            have hmin_t : min (t * B) n = t * B := Nat.min_eq_left (by omega)
            rw [hmin_t] at htsz
            have hmul_b : (t + 1) * B = t * B + B := by ring
            dsimp [blkLen] at hys_len h1sz
            omega
          refine ⟨Dt1, tots ++ [rt], hsz1, h1D, by simp [htl], ?_⟩
          intro q hq
          by_cases hqt : q < t
          · have hget : (tots ++ [rt])[q]'(by simp [htl]; omega) = tots[q]'(by omega) := by
              rw [List.getElem_append_left (by omega)]
            rw [hget]
            rcases htots q hqt with ⟨h1, h2, h3⟩
            have ho := h1old _ h1
            exact ⟨by omega, by rw [ho.2]; exact h2, fun l => by rw [ho.1]; exact h3 l⟩
          · have hqe : q = t := by omega
            subst q
            have hget : (tots ++ [rt])[t]'(by simp [htl]) = rt := by
              rw [List.getElem_append_right (by omega)]; simp [htl]
            rw [hget]
            refine ⟨hrt, by rw [hfold0] at h1dep; omega, fun l => ?_⟩
            rw [h1supp l]
            constructor
            · rintro ⟨u, hu, hlu⟩
              rcases List.mem_map.1 hu with ⟨r, hr, rfl⟩
              have hrlt := List.mem_range.1 hr
              dsimp [blkLen] at hrlt
              rw [supp_input (2 * n) Dt _ (by omega), Finset.mem_singleton] at hlu
              subst hlu
              dsimp; exact ⟨by omega, by omega, by omega⟩
            · rintro ⟨hm, hg, hl⟩
              refine ⟨2 * (t * B + (l.val / 2 - t * B)), ?_, ?_⟩
              · refine List.mem_map.2 ⟨l.val / 2 - t * B, List.mem_range.2 (by dsimp [blkLen]; omega), rfl⟩
              · rw [supp_input (2 * n) Dt _ (by omega), Finset.mem_singleton]
                exact Fin.ext (by dsimp; omega)
      rcases hbuild_tots M' (le_refl _) with ⟨D1, tots, h1sz, h1D, htl, htots⟩
      have htots_ok : ∀ u ∈ tots, u < 2 * n + D1.size ∧ wdepth (2 * n) D1 u ≤ a := by
        intro u hu
        rcases List.mem_iff_getElem.1 hu with ⟨q, hq, rfl⟩
        exact ⟨(htots q (by omega)).1, (htots q (by omega)).2.1⟩
      rcases build_omissions_tree (2 * n) D1 h1D a (m - a) tots (by omega) (by omega) htots_ok with
        ⟨D2, _, omBlks, h2le, h2sz, h2D, h2old, _, _, _, homLen, homBlks⟩
      have hbuild_in : ∀ t (ht : t ≤ M'),
          ∃ (Db : Circuit) (inW : Nat → Nat),
            D2.size ≤ Db.size ∧
            Db.size ≤ D2.size + 4 * min (t * B) n ∧
            IsOrCirc (2 * n) Db ∧
            (∀ w < 2 * n + D2.size, supp (2 * n) Db w = supp (2 * n) D2 w ∧ wdepth (2 * n) Db w = wdepth (2 * n) D2 w) ∧
            ∀ i < min (t * B) n,
              inW i < 2 * n + Db.size ∧
              wdepth (2 * n) Db (inW i) ≤ B ∧
              ∀ l : Fin (2 * n), l ∈ supp (2 * n) Db (inW i) ↔
                l.val = 2 * i + 1 ∨
                (l.val % 2 = 0 ∧ (i / B) * B ≤ l.val / 2 ∧ l.val / 2 < min ((i / B + 1) * B) n ∧ l.val / 2 ≠ i) := by
        intro t
        induction t with
        | zero =>
          intro _
          exact ⟨D2, fun _ => 0, le_refl _, by simp, h2D, fun _ _ => ⟨rfl, rfl⟩, fun i hi => by simp at hi⟩
        | succ t ihb =>
          intro ht
          rcases ihb (by omega) with ⟨Db, inW, hble, hbsz, hbD, hbold, hinW⟩
          let ps : List (Nat × Nat) := (List.range (blkLen t)).map (fun r => (2 * (t * B + r), 2 * (t * B + r) + 1))
          have hps_len : ps.length = blkLen t := by simp [ps]
          have hbp := hblkLen_pos t (by omega)
          have hps_ok : ∀ p ∈ ps, p.1 < 2 * n + Db.size ∧ p.2 < 2 * n + Db.size ∧
              wdepth (2 * n) Db p.1 = 0 ∧ wdepth (2 * n) Db p.2 = 0 := by
            intro p hp
            rcases List.mem_map.1 hp with ⟨r, hr, rfl⟩
            have hrlt := List.mem_range.1 hr
            dsimp [blkLen] at hrlt
            exact ⟨by omega, by omega, wdepth_input (2 * n) Db _ (by omega), wdepth_input (2 * n) Db _ (by omega)⟩
          rcases build_prefix_suffix_block (2 * n) Db hbD ps (by omega) hps_ok with
            ⟨Db1, bOuts, h1bsz, h1bD, h1bold, hbOl, hbOuts⟩
          have hDb_le : Db.size ≤ Db1.size := by
            split_ifs at h1bsz
            · omega
            · exact h1bsz.1
          have hsz_step : Db1.size ≤ D2.size + 4 * min ((t + 1) * B) n := by
            have hlt_n := hblk_range t (by omega)
            have hmin_t : min (t * B) n = t * B := Nat.min_eq_left (by omega)
            rw [hmin_t] at hbsz
            have hmul_b : (t + 1) * B = t * B + B := by ring
            dsimp [blkLen] at hps_len
            split_ifs at h1bsz <;> omega
          refine ⟨Db1, fun i => if h : t * B ≤ i ∧ i < min ((t + 1) * B) n then bOuts[i - t * B]'(by dsimp [blkLen] at hbOl hps_len; omega) else inW i,
            by omega, hsz_step, h1bD, ?_, ?_⟩
          · intro w hw
            have a1 := hbold w hw; have a2 := h1bold w (by omega)
            exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
          · intro i hi
            by_cases hmem : t * B ≤ i ∧ i < min ((t + 1) * B) n
            · have hidiv : i / B = t := by
                have h1 : t * B ≤ i := hmem.1
                have h2 : i < (t + 1) * B := lt_of_lt_of_le hmem.2 (min_le_left _ _)
                have h3 : i < t * B + B := by linarith
                have : t ≤ i / B := (Nat.le_div_iff_mul_le hB_pos).2 h1
                have : i / B < t + 1 := (Nat.div_lt_iff_lt_mul hB_pos).2 h2
                omega
              dsimp only
              rw [dif_pos hmem]
              rcases hbOuts (i - t * B) (by dsimp [blkLen] at hps_len; omega) with ⟨ho1, ho2, ho3⟩
              refine ⟨ho1, by omega, fun l => ?_⟩
              rw [ho3 l, hidiv]
              have hpi : ps[i - t * B]'(by dsimp [blkLen] at hps_len; omega) = (2 * i, 2 * i + 1) := by
                simp only [ps, List.getElem_map, List.getElem_range]
                congr 1 <;> omega
              rw [hpi, supp_input (2 * n) Db (2 * i + 1) (by omega), Finset.mem_singleton]
              constructor
              · rintro (rfl | ⟨j, hj, hne, hl⟩)
                · exact Or.inl rfl
                · have hpj : ps[j]'hj = (2 * (t * B + j), 2 * (t * B + j) + 1) := by simp [ps]
                  have hjlt : j < blkLen t := by omega
                  dsimp [blkLen] at hjlt
                  rw [hpj, supp_input (2 * n) Db _ (by omega), Finset.mem_singleton] at hl
                  subst hl
                  right; dsimp; exact ⟨by omega, by omega, by omega, by omega⟩
              · rintro (hl | ⟨hm, hg, hl, hne⟩)
                · exact Or.inl (Fin.ext (by dsimp; omega))
                · refine Or.inr ⟨l.val / 2 - t * B, by dsimp [blkLen] at hps_len; omega, by omega, ?_⟩
                  have hpj : ps[l.val / 2 - t * B]'(by dsimp [blkLen] at hps_len; omega) = (2 * (l.val / 2), 2 * (l.val / 2) + 1) := by
                    simp only [ps, List.getElem_map, List.getElem_range]
                    congr 1 <;> omega
                  rw [hpj, supp_input (2 * n) Db _ (by omega), Finset.mem_singleton]
                  exact Fin.ext (by dsimp; omega)
            · dsimp only
              rw [dif_neg hmem]
              have hi_lt : i < min (t * B) n := by omega
              rcases hinW i hi_lt with ⟨w1, w2, w3⟩
              have ho := h1bold _ w1
              exact ⟨by omega, by rw [ho.2]; exact w2, fun l => by rw [ho.1]; exact w3 l⟩
      rcases hbuild_in M' (le_refl _) with ⟨D3, inW, h3le, h3sz, h3D, h3old, hinW⟩
      have hM'B_ge : n ≤ M' * B := by
        have := Nat.lt_div_mul_add hB_pos (a := n + B - 1)
        dsimp [M'] at this ⊢; omega
      have hmin_eq : min (M' * B) n = n := Nat.min_eq_right hM'B_ge
      rw [hmin_eq] at h3sz hinW
      have hjoin : ∀ t (ht : t ≤ n),
          ∃ (Df : Circuit) (outs : List Nat),
            Df.size = D3.size + t ∧
            IsOrCirc (2 * n) Df ∧
            (∀ w < 2 * n + D3.size, supp (2 * n) Df w = supp (2 * n) D3 w ∧ wdepth (2 * n) Df w = wdepth (2 * n) D3 w) ∧
            ∃ (hol : outs.length = t),
            ∀ idx (hidx : idx < t),
              outs[idx]'(by omega) < 2 * n + Df.size ∧
              wdepth (2 * n) Df (outs[idx]'(by omega)) ≤ m + 1 ∧
              supp (2 * n) Df (outs[idx]'(by omega)) = fullWord n ⟨idx, by omega⟩ := by
        intro t
        induction t with
        | zero =>
          exact fun _ => ⟨D3, [], by simp, h3D, fun _ _ => ⟨rfl, rfl⟩, rfl, fun _ h => by simp at h⟩
        | succ t ihj =>
          intro ht
          rcases ihj (by omega) with ⟨Df, outs, hfsz, hfD, hfold, hol, houts⟩
          have hqt : t / B < M' := hblk_cover t (by omega)
          rcases homBlks (t / B) (by omega) with ⟨ho1, ho2, ho3⟩
          rcases hinW t (by omega) with ⟨hi1, hi2, hi3⟩
          let uOm := omBlks[t / B]'(by omega)
          have huOm_lt : uOm < 2 * n + Df.size := by omega
          have hin_lt : inW t < 2 * n + Df.size := by omega
          have happ := append_one_or (2 * n) Df hfD uOm (inW t) huOm_lt hin_lt
          set Df1 : Circuit := ⟨Df.gates ++ [⟨GateOp.or, [uOm, inW t]⟩], 0⟩
          rcases happ with ⟨h1sz', h1D', h1old', h1supp', h1dep'⟩
          refine ⟨Df1, outs ++ [2 * n + Df.size], by omega, h1D', ?_, by simp [hol], ?_⟩
          · intro w hw
            have a1 := hfold w hw; have a2 := h1old' w (by omega)
            exact ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩
          · intro idx hidx
            by_cases hlt : idx < t
            · have hget : (outs ++ [2 * n + Df.size])[idx]'(by simp [hol]; omega) = outs[idx]'(by omega) := by
                rw [List.getElem_append_left (by omega)]
              rw [hget]
              rcases houts idx hlt with ⟨r1, r2, r3⟩
              have ho := h1old' _ r1
              exact ⟨by omega, by rw [ho.2]; exact r2, by rw [ho.1]; exact r3⟩
            · have heq : idx = t := by omega
              subst idx
              have hget : (outs ++ [2 * n + Df.size])[t]'(by simp [hol]) = 2 * n + Df.size := by
                rw [List.getElem_append_right (by omega)]; simp [hol]
              rw [hget]
              have hOm_f := hfold uOm (by omega)
              have hOm_3 := h3old uOm ho1
              have hIn_f := hfold (inW t) hi1
              have ho2' : wdepth (2 * n) D2 uOm ≤ a + (m - a) := ho2
              refine ⟨by omega, by rw [h1dep', hOm_f.2, hOm_3.2, hIn_f.2]; omega, ?_⟩
              ext l
              rw [h1supp', Finset.mem_union, hOm_f.1, hOm_3.1, ho3 l, hIn_f.1, hi3 l, mem_fullWord]
              constructor
              · rintro (⟨q, hq, hne, hl⟩ | (hl | ⟨hm, hg, hl, hne⟩))
                · rcases (htots q (by omega)).2.2 l |>.1 hl with ⟨hm, hg, hltq⟩
                  right
                  refine ⟨hm, fun heq => hne ?_⟩
                  dsimp at heq
                  have hq1 : q * B ≤ t := by omega
                  have hq2 : t < (q + 1) * B := by omega
                  have : q ≤ t / B := (Nat.le_div_iff_mul_le hB_pos).2 hq1
                  have : t / B < q + 1 := (Nat.div_lt_iff_lt_mul hB_pos).2 hq2
                  omega
                · left; dsimp; exact ⟨by omega, by omega⟩
                · right; dsimp; exact ⟨hm, hne⟩
              · rintro (⟨hm, hd⟩ | ⟨hm, hd⟩)
                · right; left; dsimp at hd; omega
                · let q := (l.val / 2) / B
                  have hqM : q < M' := hblk_cover (l.val / 2) (by omega)
                  by_cases hqt' : q = t / B
                  · right; right
                    have h1 : q * B ≤ l.val / 2 := Nat.div_mul_le_self (l.val / 2) B
                    have h2 : l.val / 2 < (q + 1) * B := by
                      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hB_pos
                    rw [hqt'] at h1 h2
                    exact ⟨hm, h1, by omega, hd⟩
                  · left
                    refine ⟨q, by omega, hqt', (htots q hqM).2.2 l |>.2 ?_⟩
                    have h1 : q * B ≤ l.val / 2 := Nat.div_mul_le_self (l.val / 2) B
                    have h2 : l.val / 2 < (q + 1) * B := by
                      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hB_pos
                    exact ⟨hm, h1, by omega⟩
      rcases hjoin n (le_refl _) with ⟨Df, outs, hfsz, hfD, _, hol, houts⟩
      let targs : Finset Nat := Finset.univ.image (fun i : Fin n => outs[i.val]'(by omega))
      have htarg_lt : ∀ w ∈ targs, w < 2 * n + Df.size := by
        intro w hw; rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩; exact (houts i.val i.isLt).1
      have htarg_dep : ∀ w ∈ targs, wdepth (2 * n) Df w ≤ m + 1 := by
        intro w hw; rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩; exact (houts i.val i.isLt).2.1
      rcases trim_shallow_of_wdepth (2 * n) Df hfD targs htarg_lt (m + 1) htarg_dep with
        ⟨C, remap, hCle, hCOr, hCcov, hCsh⟩
      have hC_mk : ∀ i : Fin n, ∃ w < 2 * n + C.size, supp (2 * n) C w = fullWord n i := by
        intro i
        have hm : outs[i.val]'(by omega) ∈ targs := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
        rcases hCcov _ hm with ⟨hlt, hsupp⟩
        exact ⟨remap _, hlt, by rw [hsupp]; exact (houts i.val i.isLt).2.2⟩
      have hC_sz : C.size ≤ 11 * 2 ^ m := by
        have h1le : D1.size ≤ n := by omega
        rw [htl] at h2sz
        omega
      refine ⟨C, ⟨hCOr, hC_mk⟩, hCsh, hC_sz⟩

end PEqualNP.Outside.L_lib_1878_aux

theorem PEqualNP.Outside.L_lib_1878 :
  ∀ n : Nat, 3 ≤ n →
    let fits := fun (M : Bool → Fin n → Finset (Fin n)) =>
      ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)
    let makes := fun (M : Bool → Fin n → Finset (Fin n)) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))
    let shallow := fun (C : PEqualNP.CircuitLowerBounds.Circuit) (h : Nat) =>
      ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        ∀ j < C.size, level (2*n+j) ≤ h ∧
          ∀ w ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs, level w < level (2*n+j)
    let M := fun (_ : Bool) (_ : Fin n) => (Finset.univ : Finset (Fin n))
    fits M ∧ (∀ C, makes M C → 4*n ≤ C.size+6) ∧
      (∃ C, makes M C ∧ C.size+6 = 4*n) ∧
      ∀ m : Nat, n ≤ 2^m →
        (∃ C, makes M C ∧ shallow C m ∧ C.size+2 ≤ n*m+2^m) ∧
        (n = 2^m → ∀ C, makes M C → shallow C m → n*m+n ≤ C.size+2) ∧
        (∃ C, makes M C ∧ shallow C (m+1) ∧ C.size ≤ 11*2^m) := by
  classical
  classical
  intro n hn fits makes shallow M
  dsimp only [fits, makes, shallow, M]
  open PEqualNP.Outside.L_lib_1878_aux PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
  have hmakes_iff : ∀ C : Circuit,
      (NestedCover.ReadsBack (2 * n) C ∧
       (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
       ∀ (b : Bool) (i : Fin n), ∃ w < 2 * n + C.size, ∀ l : Fin (2 * n),
         (C.wires (List.ofFn (fun h : Fin (2 * n) => decide (h = l)))).getD w false =
           decide (∃ j ∈ (Finset.univ : Finset (Fin n)), l.val = 2 * j.val + (if j = i then 1 else 0))) ↔
      MakesFull n C := by
    intro C
    constructor
    · rintro ⟨hR, hG, hcov⟩
      refine ⟨⟨hR, hG⟩, fun i => ?_⟩
      rcases hcov false i with ⟨w, hw, hval⟩
      refine ⟨w, hw, ?_⟩
      ext l
      simp only [supp, fullWord, Finset.mem_filter, Finset.mem_univ, true_and]
      have hl := hval l
      change (C.wires (unitVec (2 * n) l)).getD w false = _ at hl
      rw [hl]
      simp
    · rintro ⟨⟨hR, hG⟩, hcov⟩
      refine ⟨hR, hG, fun _ i => ?_⟩
      rcases hcov i with ⟨w, hw, hsupp⟩
      refine ⟨w, hw, fun l => ?_⟩
      change (C.wires (unitVec (2 * n) l)).getD w false = _
      rw [wire_eq_decide_supp, hsupp]
      simp [fullWord]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i z hne
    exact ⟨i, Finset.mem_univ _, Finset.mem_univ _, by simp [hne]⟩
  · intro C hC
    exact PEqualNP.Outside.L_lib_1878_aux.part2_lb n hn C ((hmakes_iff C).1 hC)
  · rcases PEqualNP.Outside.L_lib_1878_aux.part3_ub n hn with ⟨C, hCm, hsz⟩
    exact ⟨C, (hmakes_iff C).2 hCm, hsz⟩
  · intro m hnm
    refine ⟨?_, ?_, ?_⟩
    · rcases PEqualNP.Outside.L_lib_1878_aux.part4_ub n m hn hnm with ⟨C, hCm, hsh, hsz⟩
      exact ⟨C, (hmakes_iff C).2 hCm, hsh, hsz⟩
    · intro hne C hC hsh
      exact PEqualNP.Outside.L_lib_1878_aux.part5_lb n m hn hnm hne C ((hmakes_iff C).1 hC) hsh
    · rcases PEqualNP.Outside.L_lib_1878_aux.part6_ub n m hn hnm with ⟨C, hCm, hsh, hsz⟩
      exact ⟨C, (hmakes_iff C).2 hCm, hsh, hsz⟩
