import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124578__k15.Helpers

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

end PEqualNP.Outside.V_meta_124578__k15.Helpers

namespace PEqualNP.Outside.V_meta_124578__k15.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_124578__k15.Helpers
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

end PEqualNP.Outside.V_meta_124578__k15.RepReads

namespace PEqualNP.Outside.V_meta_124578__k15.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.V_meta_124578__k15.Helpers
open PEqualNP.Represents RepReads

open scoped Classical

section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact if_pos h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact if_neg h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [if_neg hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, if_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, if_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, if_neg hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_pos rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, if_neg hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_neg (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
      (by simp [inp]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    try rw [e3, e4]
    omega

end PEqualNP.Outside.V_meta_124578__k15.RepInduced

namespace PEqualNP.Outside.V_meta_124578__k15

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

def Dominates (mask target better worse : Nat) : Prop :=
  ∀ i, mask.testBit i = true →
    worse.testBit i = target.testBit i → better.testBit i = target.testBit i

def dominanceB (mask target better worse : Nat) : Bool :=
  (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) == 0

theorem dominanceB_spec {mask target better worse : Nat} :
    dominanceB mask target better worse = true ↔ Dominates mask target better worse := by
  rw [show dominanceB mask target better worse = true ↔
       (((worse ^^^ target) ^^^ mask) &&& (better ^^^ target) &&& mask) = 0 by simp [dominanceB]]
  constructor
  · intro hz i mi wi
    have bit := congrArg (fun n : Nat => n.testBit i) hz
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit] at bit
    cases ti : target.testBit i <;> cases bi : better.testBit i <;> simp_all
  · intro dom
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases mi : mask.testBit i
    · simp
    cases wi : worse.testBit i <;> cases ti : target.testBit i <;>
      cases bi : better.testBit i <;> simp_all [Dominates]

def MonoGate (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b)

def MonoBuilds (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧ MonoBuilds mask (w :: bank) ws

def MonoLower (mask : Nat) (bank : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, MonoBuilds mask bank values →
    AvailableWord mask (values ++ bank) target → minimum ≤ values.length

def DominanceRule (enabled : Bool) (mask target : Nat) (stock : List Nat)
    (S : Finset Nat) (w : Nat) : Prop :=
  enabled = true → ∀ x, (x ∈ S ∨ AvailableWord mask stock x) → ¬ Dominates mask target x w

def MonoPlan (enabled : Bool) (mask target : Nat) (stock : List Nat) :
    Nat → Finset Nat → Prop
  | 0, S => S = {target} ∧ properWord mask target
  | k + 1, S => ∃ (U : Finset Nat) (a b : Nat) (op : Bool),
      S = insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord op a b ∉ S ∧ binWord op a b ∉ stock ∧ DominanceRule enabled mask target stock S (binWord op a b) ∧
      MonoPlan enabled mask target stock k (insert (binWord op a b) U)

theorem monoPlanLive {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (run : MonoPlan enabled mask target stock k S) : LiveWord mask target k 0 S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    exact LiveWord.stop hp
  | succ k ih =>
    obtain ⟨U, a, b, op, rfl, pa, pb, ab, fresh, _, _, tail⟩ := run
    exact LiveWord.binary pa pb ab fresh (ih tail)

def AdmissibleBuilds (enabled : Bool) (mask target : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => MonoGate mask bank w ∧
    (enabled = true → ∀ d, AvailableWord mask bank d → ¬ Dominates mask target d w) ∧
    AdmissibleBuilds enabled mask target (w :: bank) ws

theorem monoAdmissible {mask : Nat} {bank values : List Nat}
    (build : MonoBuilds mask bank values) : AdmissibleBuilds false mask target bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons w ws ih => exact ⟨build.1, by simp, ih build.2⟩

theorem extractMonoPlan {enabled : Bool} {stock bank values : List Nat}
    (stockSub : ∀ w ∈ stock, w ∈ bank)
    (masked : ∀ w ∈ bank, Masked mask w)
    (build : AdmissibleBuilds enabled mask target bank values)
    (hit : AvailableWord mask (values ++ bank) target) (goal : properWord mask target) :
    ∃ k S, k ≤ values.length ∧ MonoPlan enabled mask target stock k S ∧ ∀ w ∈ S, w ∈ bank := by
  have mem := (hit.resolve_left goal.1).resolve_left goal.2
  induction values generalizing bank with
  | nil => exact ⟨0, {target}, Nat.zero_le _, ⟨rfl, goal⟩, by simpa using mem⟩
  | cons w ws ih =>
    have sub : ∀ v ∈ stock, v ∈ w :: bank := fun v hv => List.mem_cons_of_mem _ (stockSub v hv)
    have masked' : ∀ v ∈ w :: bank, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate masked (Or.inr build.1)
      · exact masked _ hv
    have mem' : target ∈ ws ++ w :: bank := by
      simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using mem
    obtain ⟨k, S, hk, plan, hs⟩ := ih sub masked' build.2.2 (Or.inr (Or.inr mem')) mem'
    have dropped (h : w ∉ S ∨ w ∈ bank) : ∀ v ∈ S, v ∈ bank := by
      intro v hv
      rcases List.mem_cons.mp (hs v hv) with rfl | hv'
      · exact h.resolve_left (fun hn => hn hv)
      · exact hv'
    by_cases used : w ∈ S
    swap
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inl used)⟩
    by_cases old : w ∈ bank
    · exact ⟨k, S, by simp only [List.length_cons]; omega, plan, dropped (Or.inr old)⟩
    have proper := liveWordProper (monoPlanLive plan) w used
    have binary : binaryWitness mask bank w := by
      obtain ⟨a, b, ha, hb, h | h⟩ := build.1
      · rw [h]
        refine (classifyBinary masked false ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
      · rw [h]
        refine (classifyBinary masked true ha hb).resolve_left ?_
        intro hr
        exact ((hr.resolve_left (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using old)) (by simpa only [binWord, Bool.false_eq_true, ite_false, ite_true, ← h] using proper))
    obtain ⟨op, a, b, ha, hb, pa, pb, ab, rfl⟩ := binary
    let v := binWord op a b
    let U := S.erase v
    have bankU : ∀ x ∈ U, x ∈ bank := by
      intro x hx
      obtain ⟨ne, hx⟩ := Finset.mem_erase.mp hx
      exact (List.mem_cons.mp (hs x hx)).resolve_left ne
    have bankNew : ∀ x ∈ insert a (insert b U), x ∈ bank := by simpa using And.intro ha (And.intro hb bankU)
    have rule : DominanceRule enabled mask target stock (insert a (insert b U)) v := by
      intro on d hd
      apply build.2.1 on d
      rcases hd with hd | hd
      · exact Or.inr (Or.inr (bankNew d hd))
      · exact availableWeaken (fun y hy => Or.inr (Or.inr (stockSub y hy))) hd
    refine ⟨k+1, _, by simp only [List.length_cons]; omega,
      ⟨U,a,b,op,rfl,pa,pb,ab,fun h => old (bankNew _ h),fun h => old (stockSub _ h),rule,?_⟩, bankNew⟩
    simpa [U, v, Finset.insert_erase used] using plan

theorem keepFilterEq {S U : Finset Nat} {a b : Nat} (ab : a ≠ b)
    (eq : S = insert a (insert b U)) :
    S.filter (fun x => (decide (a ∈ U) = true ∨ x ≠ a) ∧
      (decide (b ∈ U) = true ∨ x ≠ b)) = U := by
  ext x
  rw [Finset.mem_filter, eq]
  by_cases ha : x = a
  · subst x; simp [ab]
  by_cases hb : x = b
  · subst x; simp [ab.symm]
  simp [ha, hb]

theorem monoLowerWeaken {mask target minimum : Nat} {old new : List Nat}
    (lower : MonoLower mask old target minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    MonoLower mask new target minimum := by
  intro values build hit
  apply lower values
  · clear hit lower
    induction values generalizing new old with
    | nil => trivial
    | cons v vs ih =>
      obtain ⟨a,b,ha,hb,g⟩ := build.1
      refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)
  · apply availableWeaken _ hit
    intro w hw
    rcases List.mem_append.mp hw with hv | hn
    · exact Or.inr (Or.inr (List.mem_append_left _ hv))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (supply _ hn)

namespace PackedRect

def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0

def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

def Reach (m : Bool) : Finset Nat → Nat → Prop
  | D, 0 => D = {4095}
  | D, k + 1 => D = {4095} ∨ ∃ (u v w : Nat) (ka kb : Bool),
    u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
    (∀ d ∈ D, blk m w d = false) ∧ True ∧
    Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k

theorem Reach.ind {m : Bool} {P : ∀ D k, Reach m D k → Prop}
    (done : ∀ k, P {4095} k (by cases k <;> first | rfl | exact Or.inl rfl))
    (step : ∀ D k u v w (ka kb : Bool) (hu : u ∈ D) (hv : v ∈ D)
      (hw : w = u &&& v ∨ w = u ||| v) (hd : ∀ d ∈ D, blk m w d = false), True →
      (tail : Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k) →
      P (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k tail →
      P D (k + 1) (Or.inr ⟨u,v,w,ka,kb,hu,hv,hw,hd,trivial,tail⟩))
    {D k} (h : Reach m D k) : P D k h := by
  induction k generalizing D with
  | zero =>
    change D = {4095} at h
    subst D
    exact done 0
  | succ k ih =>
    rcases h with he | ⟨u, v, w, ka, kb, hu, hv, gate, hd, hb, tail⟩
    · subst D
      exact done (k + 1)
    · exact step D k u v w ka kb hu hv gate hd hb tail (ih tail)

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 64) 0xffffffffffffffff) 64) 0xffffffffffffffff)

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this
def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
def bnot (a : Bool) : Bool := @Bool.rec (fun _ => Bool) true false a

theorem bor_eq (a b : Bool) : bor a b = (a || b) := by cases a <;> rfl
theorem band_eq (a b : Bool) : band a b = (a && b) := by cases a <;> rfl
theorem bnot_eq (a : Bool) : bnot a = !a := by cases a <;> rfl
def tb' (w e : ℕ) : Bool := bnot (Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb'_eq (w e : ℕ) : tb' w e = tb w e := by
  unfold tb' tb; rw [bnot_eq]

def rect' (x J n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0
    (fun e ih => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) ih) n

theorem rect'_eq (x J n : ℕ) : rect' x J n = rect x J n := by
  induction n with
  | zero => rfl
  | succ e ih =>
    show Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.shiftLeft J (Nat.mul 12 e)) (tb' x e)) (rect' x J e) =
      Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)
    rw [ih, tb'_eq]
    cases tb x e <;> rfl

theorem rectTest (x J n q : Nat) (bounded : J < 4096) :
    (rect x J n).testBit q =
      (decide (q / 12 < n) && x.testBit (q / 12) && J.testBit (q % 12)) := by
  induction n with
  | zero => simp [rect]
  | succ n ih =>
    change ((cond (tb x n) (J <<< (12*n)) 0) ||| rect x J n).testBit q = _
    rw [Nat.testBit_or, ih, tb_eq]
    by_cases before : q / 12 < n
    · have start : ¬ 12*n ≤ q := by omega
      have next : q/12 < n+1 := by omega
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, start, before, next]
    by_cases lane : q / 12 = n
    · have start : 12*n ≤ q := by omega
      have off : q-12*n = q % 12 := by omega
      have next : q/12 < n+1 := by omega
      cases enabled : x.testBit n <;> simp [Nat.testBit_shiftLeft, start, off, before, next, lane, enabled]
    · have next : ¬ q/12 < n+1 := by omega
      have off : 12 ≤ q-12*n := by omega
      have beyond : J.testBit (q-12*n) = false := by
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide : 0 < 2) off)
      cases x.testBit n <;> simp [Nat.testBit_shiftLeft, before, next, beyond]

def rectScan (p : Nat → Bool) : Nat → Nat → Bool :=
  Nat.rec p (fun k prev s => prev s && prev (s + 2^k))

theorem rectScanAt {p : Nat → Bool} {k s i : Nat}
    (h : rectScan p k s = true) (lo : s ≤ i) (hi : i < s + 2^k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have eq : i = s := by omega
    simpa [eq, rectScan] using h
  | succ k ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    by_cases half : i < s + 2^k
    · exact ih left lo half
    · apply ih right (by omega)
      rw [Nat.pow_succ] at hi
      omega

def rectRowMask (p : Nat) : Nat :=
  let table := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffffffff 64) 0xfffff000ffffff00) 64) 0xfffffffff000000) 64) 0xfff000fffffffff0) 64) 0xfff000fff00000) 64) 0xffffff000000000) 64) 0xfffffffff000f) 64) 0xfffff000000fff00) 64) 0xfff000fff000000) 64) 0xffffff0000) 64) 0xfff00000000000) 64) 0xfff000000000000)
  (unpack table 48 (p &&& 15)) |||
    ((unpack table 48 ((p >>> 4) &&& 15)) <<< 48) |||
    ((unpack table 48 ((p >>> 8) &&& 15)) <<< 96)

def rectRepeat (J : Nat) : Nat := J * (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 64) 0x100100100100100) 64) 0x1001001001001001)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rectArithmeticCheck :
    rectScan (fun v => Nat.beq (rectRowMask v) (rect' v 4095 12) &&
      Nat.beq (rectRepeat v) (rect' 4095 v 12)) 12 0 = true := by
  decide +kernel

theorem rectArithmeticAt {i : Nat} (h : i < 4096) :
    rectRowMask i = rect i 4095 12 ∧ rectRepeat i = rect 4095 i 12 := by
  have line := rectScanAt rectArithmeticCheck (i := i) (Nat.zero_le _) (by simpa using h)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp line
  exact ⟨(Nat.beq_eq.mp a).trans (rect'_eq ..), (Nat.beq_eq.mp b).trans (rect'_eq ..)⟩

def rectW' (x : Nat) : Nat :=
  let J := (x >>> 12) ^^^ 4095
  if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
  else rect' x J 12

theorem rectW'_eq (x : Nat) : rectW' x = rectW x := by
  unfold rectW' rectW
  let J := (x >>> 12) ^^^ 4095
  change (if Nat.blt J 4096 then rectRowMask (x % 4096) &&& rectRepeat J
    else rect' x J 12) = rect x J 12
  split
  · next good =>
    have small := Nat.blt_eq.mp good
    have modSmall : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
    rw [(rectArithmeticAt modSmall).1, (rectArithmeticAt small).2]
    apply Nat.eq_of_testBit_eq
    intro q
    rw [Nat.testBit_and, rectTest _ _ _ _ (by decide), rectTest _ _ _ _ small,
      rectTest _ _ _ _ small, tb4095, tb4095]
    change (_ && (x % 2^12).testBit (q/12) && _ && _) = _
    rw [Nat.testBit_mod_two_pow]
    have modLt : q % 12 < 12 := Nat.mod_lt _ (by decide)
    simp only [modLt, decide_true, Bool.and_true]
    cases decide (q/12 < 12) <;> rfl
  · exact rect'_eq ..

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h using Reach.ind with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 64) 0x100100100100100) 64) 0x1001001001001001)

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

def tw' (l : List ℕ) : ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun a _ ih o t => ih (Nat.lor o a) (Nat.lor t (Nat.land o a))) l

theorem tw'_eq (l : List ℕ) : ∀ o t : ℕ, tw' l o t = tw l o t := by
  induction l with
  | nil => intro o t; rfl
  | cons a l ih =>
    intro o t
    show tw' l (Nat.lor o a) (Nat.lor t (Nat.land o a)) = tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))
    exact ih _ _

def hullsOK' (t : ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true)
    (fun a _ ih acc => (fun h => band (Nat.beq (Nat.land h a) h)
      (band (Nat.beq (Nat.land acc h) 0) (ih (Nat.lor acc h)))) (priv t a)) l

theorem hullsOK'_eq (t : ℕ) (l : List ℕ) : ∀ acc : ℕ, hullsOK' t l acc = hullsOK t l acc := by
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    show band (Nat.beq (Nat.land (priv t a) a) (priv t a))
      (band (Nat.beq (Nat.land acc (priv t a)) 0) (hullsOK' t l (Nat.lor acc (priv t a)))) =
      (Nat.beq (Nat.land (priv t a) a) (priv t a) &&
        (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a))))
    rw [ih, band_eq, band_eq]

def mapW' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => rectW' x :: ih) l

theorem mapW'_eq (l : List ℕ) : mapW' l = l.map rectW := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show rectW' x :: mapW' l = rectW x :: l.map rectW
    rw [ih, rectW'_eq]
def Pc (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

def IsRect2 (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem pc_rect (x : ℕ) : IsRect2 (Pc x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

def KS (D : Finset ℕ) (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i) ∧
  (∀ x ∈ D, IsRect2 (env x)) ∧
  (∀ x ∈ D, ∀ e i, env x e i → Pc x e i) ∧
  (∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False) ∧
  (∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i) ∧
  (∀ n, IsRect2 (Pi n)) ∧
  (∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i) ∧
  (∀ x ∈ D, c x ≤ j)

theorem KS.own {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ e i, e < 12 → 12 ≤ i → f e i ∈ D ∧ env (f e i) e i := h.1

theorem KS.envR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, IsRect2 (env x) := h.2.1

theorem KS.envP {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ e i, env x e i → Pc x e i := h.2.2.1

theorem KS.s1 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False := h.2.2.2.1

theorem KS.s2 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i := h.2.2.2.2.1

theorem KS.piR {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n, IsRect2 (Pi n) := h.2.2.2.2.2.1

theorem KS.s3 {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, 1 ≤ c y ∧ c y ≤ n ∧ Pc y e i := h.2.2.2.2.2.2.1

theorem KS.lab {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) :
    ∀ x ∈ D, c x ≤ j := h.2.2.2.2.2.2.2

theorem ks_done : KS {4095} 0 (fun _ _ => 4095) (fun _ e i => Pc 4095 e i) (fun _ => 0)
    (fun _ _ _ => False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    refine ⟨by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact pc_rect 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ h; simp at h
  · intro n e i e' i' h; exact h.elim
  · intro n e i _ h; exact h.elim
  · intro x _; exact le_rfl

def shiftL (c : ℕ → ℕ) (x y : ℕ) : ℕ := if y = x then 1 else if c y = 0 then 0 else c y + 1

theorem shiftL_self (c : ℕ → ℕ) (x : ℕ) : shiftL c x x = 1 := by
  unfold shiftL; exact ite_p _ _ rfl

theorem shiftL_ne (c : ℕ → ℕ) (x y : ℕ) (h : y ≠ x) :
    (c y = 0 ∧ shiftL c x y = 0) ∨ (1 ≤ c y ∧ shiftL c x y = c y + 1) := by
  unfold shiftL
  rw [ite_n _ _ h]
  by_cases h0 : c y = 0
  · rw [ite_p _ _ h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [ite_n _ _ h0]; exact Or.inr ⟨by omega, rfl⟩

theorem KS.promote {D : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D j f env c Pi) (x : ℕ) (hxD : x ∈ D) :
    KS D (j + 1) f (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x)
      (fun n e i => (n = 1 ∧ Pc x e i) ∨ (2 ≤ n ∧ Pi (n - 1) e i)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    refine ⟨h1, ?_⟩
    by_cases hx : f e i = x
    · exact Or.inl ⟨hx, hx ▸ h.envP _ h1 e i h2⟩
    · exact Or.inr ⟨hx, h2⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2⟩
    · exact Or.inl ⟨hx, pc_rect x e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · exact Or.inr ⟨hx, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, shiftL_self] at hc
      rcases shiftL_ne c x z hzx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    · by_cases hzx : z = x
      · rw [hzx, shiftL_self] at hc
        rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
      · have hcc : c y = c z := by
          rcases shiftL_ne c x y hyx with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rcases shiftL_ne c x z hzx with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
        rcases h1 with ⟨hx, _⟩ | ⟨_, h1⟩
        · exact hyx hx
        · rcases h2 with ⟨hx, _⟩ | ⟨_, h2⟩
          · exact hzx hx
          · exact h.s1 y hy z hz hyz hcc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1⟩
    · rw [hx, shiftL_self]; exact Or.inl ⟨rfl, h1⟩
    · rcases shiftL_ne c x y hx with ⟨_, h3⟩ | ⟨h4, h3⟩
      · omega
      · rw [h3]
        refine Or.inr ⟨by omega, ?_⟩
        rw [Nat.add_sub_cancel]
        exact h.s2 y hy h4 e i h1
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨hn, h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hn', h2⟩ | ⟨hn', h2⟩
    · exact Or.inl ⟨hn, pc_rect x e i e' i' h1 h2⟩
    · omega
    · omega
    · exact Or.inr ⟨hn, h.piR _ e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨hn1, h1⟩ | ⟨hn2, h1⟩
    · exact ⟨x, hxD, by rw [shiftL_self], by rw [shiftL_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 (n - 1) e i (by omega) h1
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, shiftL_self], by rw [hyx, shiftL_self]; omega, h5⟩
      · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩
        · omega
        · exact ⟨y, hy, by omega, by omega, h5⟩
  · intro y hy
    have := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, shiftL_self]; omega
    · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega

def Prom (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) : Prop :=
  (∀ e i, Pc x e i → env x e i) ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w)

theorem prom_self (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x : ℕ) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w x := by
  refine ⟨fun e i h => Or.inl ⟨rfl, h⟩, by rw [shiftL_self], fun h => by rw [shiftL_self]; exact h⟩

theorem prom_other (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (w x y : ℕ) (hyx : y ≠ x) (hwx : w ≠ x)
    (h : Prom env c w y) :
    Prom (fun y e i => (y = x ∧ Pc x e i) ∨ (y ≠ x ∧ env y e i)) (shiftL c x) w y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun e i hp => Or.inr ⟨hyx, h1 e i hp⟩, ?_, ?_⟩
  · rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;> omega
  · intro hw
    rcases shiftL_ne c x y hyx with ⟨_, h6⟩ | ⟨_, h6⟩ <;>
      rcases shiftL_ne c x w hwx with ⟨_, h7⟩ | ⟨_, h7⟩ <;> omega

theorem ks_prom {D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : KS D' j f env c Pi) (u v w : ℕ) (_huw : u ≠ w) (hvw : v ≠ w)
    (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true) (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      KS D' j2 f env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → Prom env2 c2 w u) ∧ (v ∈ D' → Prom env2 c2 w v) := by
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => prom_self env c w v⟩
  · exact ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl, fun _ => prom_self env c w u,
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · exact ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => prom_other _ _ w v u huv (Ne.symm hvw) (prom_self env c w u),
      fun _ => prom_self _ _ w v⟩

theorem KS.step {D D' : Finset ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS D' j f env c Pi) (u v w : ℕ) (hu : u ∈ D) (hv : v ∈ D)
    (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D') (hD' : ∀ x ∈ D', x ≠ w → x ∈ D)
    (cc : ℕ → ℕ → Bool)
    (hcu : ∀ e i, Pc w e i → cc e i = true → Pc u e i)
    (hcv : ∀ e i, Pc w e i → cc e i = false → Pc v e i)
    (hcr : ∀ (b : Bool) (e i e' i' : ℕ), cc e i = b → cc e' i' = b → cc e i' = b)
    (hku : u ∈ D' → Prom env c w u) (hkv : v ∈ D' → Prom env c w v) :
    ∃ (f2 : ℕ → ℕ → ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ), KS D j f2 env2 c2 Pi := by
  have hc2a : ∀ x, x ∈ D' → (if x ∈ D' then c x else c w) = c x := fun x hx => ite_p _ _ hx
  have hc2b : ∀ x, x ∉ D' → (if x ∈ D' then c x else c w) = c w := fun x hx => ite_n _ _ hx
  refine ⟨fun e i => if f e i = w then cond (cc e i) u v else f e i,
    fun x e i => (x ∈ D' ∧ env x e i) ∨
      (x ∉ D' ∧ env w e i ∧ ((x = u ∧ cc e i = true) ∨ (x = v ∧ cc e i = false))),
    fun x => if x ∈ D' then c x else c w, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2⟩ := h.own e i he hi
    show (if f e i = w then cond (cc e i) u v else f e i) ∈ D ∧
      (((if f e i = w then cond (cc e i) u v else f e i) ∈ D' ∧
        env (if f e i = w then cond (cc e i) u v else f e i) e i) ∨
      ((if f e i = w then cond (cc e i) u v else f e i) ∉ D' ∧ env w e i ∧
        (((if f e i = w then cond (cc e i) u v else f e i) = u ∧ cc e i = true) ∨
         ((if f e i = w then cond (cc e i) u v else f e i) = v ∧ cc e i = false))))
    by_cases hfw : f e i = w
    · rw [ite_p _ _ hfw]
      rw [hfw] at h2
      have hpw := h.envP w hw e i h2
      cases hcc : cc e i
      · refine ⟨hv, ?_⟩
        by_cases hvD : v ∈ D'
        · exact Or.inl ⟨hvD, (hkv hvD).1 e i (hcv e i hpw hcc)⟩
        · exact Or.inr ⟨hvD, h2, Or.inr ⟨rfl, rfl⟩⟩
      · refine ⟨hu, ?_⟩
        by_cases huD : u ∈ D'
        · exact Or.inl ⟨huD, (hku huD).1 e i (hcu e i hpw hcc)⟩
        · exact Or.inr ⟨huD, h2, Or.inl ⟨rfl, rfl⟩⟩
    · rw [ite_n _ _ hfw]
      exact ⟨hD' _ h1 hfw, Or.inl ⟨h1, h2⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨hx, h1⟩ | ⟨hx, h1, h1c⟩ <;> rcases h2 with ⟨hx', h2⟩ | ⟨hx', h2, h2c⟩
    · exact Or.inl ⟨hx, h.envR x hx e i e' i' h1 h2⟩
    · exact absurd hx hx'
    · exact absurd hx' hx
    · refine Or.inr ⟨hx, h.envR w hw e i e' i' h1 h2, ?_⟩
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hxu', hc2⟩ | ⟨hxv', hc2⟩
      · exact Or.inl ⟨hxu, hcr true e i e' i' hc1 hc2⟩
      · exact absurd (hxu.symm.trans hxv') huv
      · exact absurd (hxu'.symm.trans hxv) huv
      · exact Or.inr ⟨hxv, hcr false e i e' i' hc1 hc2⟩
  · intro x _ e i h1
    rcases h1 with ⟨hx, h1⟩ | ⟨_, h1, h1c⟩
    · exact h.envP x hx e i h1
    · have hpw := h.envP w hw e i h1
      rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩
      · rw [hxu]; exact hcu e i hpw hc1
      · rw [hxv]; exact hcv e i hpw hc1
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    have hc' : (if x ∈ D' then c x else c w) = (if y ∈ D' then c y else c w) := hc
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, h1c⟩ <;> rcases h2 with ⟨hy', h2⟩ | ⟨hy', h2, h2c⟩
    · rw [hc2a x hx', hc2a y hy'] at hc'
      exact h.s1 x hx' y hy' hxy hc' e i h1 h2
    · rw [hc2a x hx', hc2b y hy'] at hc'
      exact h.s1 x hx' w hw hxw hc' e i h1 h2
    · rw [hc2b x hx', hc2a y hy'] at hc'
      exact h.s1 w hw y hy' (Ne.symm hyw) hc' e i h1 h2
    · rcases h1c with ⟨hxu, hc1⟩ | ⟨hxv, hc1⟩ <;> rcases h2c with ⟨hyu, hc2⟩ | ⟨hyv, hc2⟩
      · exact hxy (hxu.trans hyu.symm)
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · rw [hc1] at hc2; exact Bool.noConfusion hc2
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    have hc' : 1 ≤ (if x ∈ D' then c x else c w) := hc
    show Pi (if x ∈ D' then c x else c w) e i
    rcases h1 with ⟨hx', h1⟩ | ⟨hx', h1, _⟩
    · rw [hc2a x hx'] at hc' ⊢
      exact h.s2 x hx' hc' e i h1
    · rw [hc2b x hx'] at hc' ⊢
      exact h.s2 w hw hc' e i h1
  · exact h.piR
  · intro n e i hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n e i hn h1
    show ∃ y ∈ D, 1 ≤ (if y ∈ D' then c y else c w) ∧ (if y ∈ D' then c y else c w) ≤ n ∧ Pc y e i
    by_cases hyw : y = w
    · rw [hyw] at h3 h4 h5
      cases hcc : cc e i
      · refine ⟨v, hv, ?_, ?_, hcv e i h5 hcc⟩
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact (hkv hvD).2.1
          · rw [hc2b v hvD]; exact h3
        · by_cases hvD : v ∈ D'
          · rw [hc2a v hvD]; exact le_trans ((hkv hvD).2.2 h3) h4
          · rw [hc2b v hvD]; exact h4
      · refine ⟨u, hu, ?_, ?_, hcu e i h5 hcc⟩
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact (hku huD).2.1
          · rw [hc2b u huD]; exact h3
        · by_cases huD : u ∈ D'
          · rw [hc2a u huD]; exact le_trans ((hku huD).2.2 h3) h4
          · rw [hc2b u huD]; exact h4
    · exact ⟨y, hD' y hy hyw, by rw [hc2a y hy]; exact h3, by rw [hc2a y hy]; exact h4, h5⟩
  · intro x _
    show (if x ∈ D' then c x else c w) ≤ j
    by_cases hx' : x ∈ D'
    · rw [hc2a x hx']; exact h.lab x hx'
    · rw [hc2b x hx']; exact h.lab w hw

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

theorem Reach.ks {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (f : ℕ → ℕ → ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      KS D j f env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h using Reach.ind with
  | done k => exact ⟨0, _, _, _, _, ks_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, f, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = size at hj hsz
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      ks_prom hK u v w (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hD' : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hfin : ∃ (f2 : ℕ → ℕ → ℕ) (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ),
        KS D j2 f2 env3 c3 Pi2 := by
      rcases hw with rfl | rfl
      · exact hK2.step u v (u &&& v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv
      · exact hK2.step u v (u ||| v) hu hv huv hwD (Finset.mem_insert_self _ _) hD'
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv
    obtain ⟨f2, env3, c3, hK3⟩ := hfin
    refine ⟨j2, f2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

def MS (l : List ℕ) (j : ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (PiM : ℕ → ℕ → Prop) : Prop :=
  (∀ q, q < 144 → ∃ x ∈ l, Env x q) ∧
  (∀ x ∈ l, IsRect (Env x)) ∧
  (∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False) ∧
  (∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q) ∧
  (∀ n, IsRect (PiM n)) ∧
  (∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, c x ≤ j)

theorem MS.own {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ q, q < 144 → ∃ x ∈ l, Env x q := h.1

theorem MS.envR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, IsRect (Env x) := h.2.1

theorem MS.envB {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ q, Env x q → q < 144 ∧ (rectW x).testBit q = true := h.2.2.1

theorem MS.s1 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → ∀ q, Env x q → Env y q → False := h.2.2.2.1

theorem MS.s2 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, 1 ≤ c x → ∀ q, Env x q → PiM (c x) q := h.2.2.2.2.1

theorem MS.piR {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n, IsRect (PiM n) := h.2.2.2.2.2.1

theorem MS.s3 {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ n q, 1 ≤ n → PiM n q → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ n ∧ (rectW y).testBit q = true := h.2.2.2.2.2.2.1

theorem MS.lab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop} (h : MS l j Env c PiM) :
    ∀ x ∈ l, c x ≤ j := h.2.2.2.2.2.2.2

theorem rect_conv (S : ℕ → ℕ → Prop) (hS : IsRect2 S) :
    IsRect (fun q => q < 144 ∧ S (q / 12) (12 + q % 12)) := by
  intro e i e' i' he hi he' hi' h1 h2
  have h1' : S ((12 * e + i) / 12) (12 + (12 * e + i) % 12) := h1.2
  have h2' : S ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) := h2.2
  have e1 : (12 * e + i) / 12 = e := by omega
  have e2 : (12 * e + i) % 12 = i := by omega
  have e3 : (12 * e' + i') / 12 = e' := by omega
  have e4 : (12 * e' + i') % 12 = i' := by omega
  have e5 : (12 * e + i') / 12 = e := by omega
  have e6 : (12 * e + i') % 12 = i' := by omega
  rw [e1, e2] at h1'
  rw [e3, e4] at h2'
  show 12 * e + i' < 144 ∧ S ((12 * e + i') / 12) (12 + (12 * e + i') % 12)
  rw [e5, e6]
  exact ⟨by omega, hS _ _ _ _ h1' h2'⟩

theorem pc_bit (x q : ℕ) (hq : q < 144) (h : Pc x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

theorem KS.toMS {l : List ℕ} {j : ℕ} {f : ℕ → ℕ → ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : KS l.toFinset j f env c Pi) :
    MS l j (fun x q => q < 144 ∧ env x (q / 12) (12 + q % 12)) c
      (fun n q => q < 144 ∧ Pi n (q / 12) (12 + q % 12)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨h1, h2⟩ := h.own (q / 12) (12 + q % 12) (by omega) (by omega)
    exact ⟨_, List.mem_toFinset.mp h1, hq, h2⟩
  · intro x hx
    exact rect_conv _ (h.envR x (List.mem_toFinset.mpr hx))
  · intro x hx q hq
    exact ⟨hq.1, pc_bit x q hq.1 (h.envP x (List.mem_toFinset.mpr hx) _ _ hq.2)⟩
  · intro x hx y hy hxy hc q h1 h2
    exact h.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hc _ _ h1.2 h2.2
  · intro x hx hc q h1
    exact ⟨h1.1, h.s2 x (List.mem_toFinset.mpr hx) hc _ _ h1.2⟩
  · intro n
    exact rect_conv _ (h.piR n)
  · intro n q hn h1
    obtain ⟨y, hy, h3, h4, h5⟩ := h.s3 n _ _ hn h1.2
    exact ⟨y, List.mem_toFinset.mp hy, h3, h4, pc_bit y q h1.1 h5⟩
  · intro x hx
    exact h.lab x (List.mem_toFinset.mpr hx)

theorem MS.priv_env {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true → Env y q := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true → Env y x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hM.own x hx
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hz y hy hzz
        ⟨(hM.envB z hz x hzq).2, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hM.envR y hy (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

theorem MS.validLab {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (K : ℕ) (hK : j ≤ K) : ValidLab l K c := by
  refine ⟨fun x hx => le_trans (hM.lab x hx) hK, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hc
    exact land_disj _ _ (fun q h1 h2 =>
      hM.s1 x hx y hy hxy hc q (hM.priv_env x hx q h1) (hM.priv_env y hy q h2))
  · intro i U hi hU q hq
    obtain ⟨_, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have hp1 := hM.s2 x1 hx1 (by omega) _ (hM.priv_env x1 hx1 _ hb1)
    have hp2 := hM.s2 x2 hx2 (by omega) _ (hM.priv_env x2 hx2 _ hb2)
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR i (q / 12) a e' (q % 12) (by omega) ha he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    exact hM.s3 i q hi h3
  · intro x hx q hq
    exact (hM.envB x hx q (hM.priv_env x hx q hq)).2

theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  exact ⟨c, hK.toMS.validLab _ (by
    show j ≤ (k + 1) - l.length
    omega)⟩

def fld (x i : ℕ) : ℕ := Nat.land (Nat.shiftRight x (Nat.mul 144 i)) full

def put (x i v : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft v (Nat.mul 144 i))

def subM (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

def chkA (bc hs cs K : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, pre =>
    subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
    chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))

def tryL (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 =>
    (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0 &&
      (chkA bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a) K K 0 &&
        cont (put us (Nat.sub K n) h)
          (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
          (put cs (Nat.sub K n) a))) ||
    tryL K bc a h cont us hs cs n

def orA : List ℕ → ℕ
  | [] => 0
  | it :: r => Nat.lor (fld it 0) (orA r)

def go (K base : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [] => fun _ _ _ => true
  | it :: rest => fun us hs cs =>
    tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs (Nat.succ K)

def vs (t t2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
      (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)

def fcov (t t2 : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)

def degI (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: l => cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))

def insD (all : List ℕ) (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: l => cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)

def sortD (all : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: l => insD all x (sortD all l)

theorem insD_perm (all : List ℕ) (x : ℕ) : ∀ l : List ℕ, (insD all x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y l ih =>
    unfold insD
    cases Nat.blt (degI y all) (degI x all)
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y l)
    · exact List.Perm.refl _

theorem sortD_perm (all : List ℕ) : ∀ l : List ℕ, (sortD all l).Perm l := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons x l ih => exact (insD_perm all x _).trans (List.Perm.cons x ih)

def classP3 (K t t2 : ℕ) (as : List ℕ) : Bool :=
  go K (fcov t t2 as)
    (cond (Nat.blt 1 K) (sortD (vs t t2 as) (vs t t2 as)) (vs t t2 as)) 0 0 0

def classP2 (K : ℕ) (as : List ℕ) (t : ℕ) : Bool := classP3 K t (tw (as.map (priv t)) 0 0) as

def classP (l : List ℕ) (k : ℕ) : Bool :=
  classP2 (Nat.sub (Nat.succ k) l.length) (l.map rectW) (tw (l.map rectW) 0 0)
def chkA' (bc hs cs K n : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true)
    (fun n ih pre => band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (ih (Nat.lor pre (fld cs (Nat.sub K n))))) n

theorem chkA'_eq (bc hs cs K n : ℕ) : ∀ pre : ℕ, chkA' bc hs cs K n pre = chkA bc hs cs K n pre := by
  induction n with
  | zero => intro pre; rfl
  | succ n ih =>
    intro pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) =
      (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))) &&
        chkA bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n))))
    rw [ih, band_eq]

def tryL' (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryL'_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryL' K bc a h cont us hs cs n = tryL K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkA' bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K K 0)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      (tryL' K bc a h cont us hs cs n) = tryL K bc a h cont us hs cs (n + 1)
    rw [ih, bor_eq, band_eq, band_eq, chkA'_eq]
    rfl

def orA' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun it _ ih => Nat.lor (fld it 0) ih) l

theorem orA'_eq (l : List ℕ) : orA' l = orA l := by
  induction l with
  | nil => rfl
  | cons it r ih => show Nat.lor (fld it 0) (orA' r) = Nat.lor (fld it 0) (orA r); rw [ih]

def go' (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem go'_eq (K base : ℕ) (l : List ℕ) : go' K base l = go K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest) us hs cs
      (Nat.succ K) = tryL K (Nat.lor base (orA rest)) (fld it 0) (fld it 1) (go K base rest) us hs cs
      (Nat.succ K)
    rw [ih, orA'_eq, tryL'_eq]

def vs' (t t2 : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: ih) ih
      (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem vs'_eq (t t2 : ℕ) (l : List ℕ) : vs' t t2 l = vs t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (put (Nat.land a full) 1 (priv t a) :: vs' t t2 l) (vs' t t2 l)
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (vs t t2 l)
        (put (Nat.land a full) 1 (priv t a) :: vs t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def fcov' (t t2 : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (Nat.beq (Nat.land (priv t a) t2) 0)) l

theorem fcov'_eq (t t2 : ℕ) (l : List ℕ) : fcov' t t2 l = fcov t t2 l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (fcov' t t2 l) (Nat.lor a (fcov' t t2 l))
      (Nat.beq (Nat.land (priv t a) t2) 0) =
      cond (Nat.beq (Nat.land (priv t a) t2) 0) (Nat.lor a (fcov t t2 l)) (fcov t t2 l)
    rw [ih]
    cases Nat.beq (Nat.land (priv t a) t2) 0 <;> rfl

def degI' (x : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun y _ ih => @Bool.rec (fun _ => ℕ) (Nat.succ ih) ih
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0)) l

theorem degI'_eq (x : ℕ) (l : List ℕ) : degI' x l = degI x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => ℕ) (Nat.succ (degI' x l)) (degI' x l)
      (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) =
      cond (Nat.beq (Nat.land (fld y 1) (fld x 1)) 0) (degI x l) (Nat.succ (degI x l))
    rw [ih]
    cases Nat.beq (Nat.land (fld y 1) (fld x 1)) 0 <;> rfl

def insD' (all : List ℕ) (x : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [x]
    (fun y t ih => @Bool.rec (fun _ => List ℕ) (y :: ih) (x :: y :: t)
      (Nat.blt (degI' y all) (degI' x all))) l

theorem insD'_eq (all : List ℕ) (x : ℕ) (l : List ℕ) : insD' all x l = insD all x l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show @Bool.rec (fun _ => List ℕ) (y :: insD' all x l) (x :: y :: l)
      (Nat.blt (degI' y all) (degI' x all)) =
      cond (Nat.blt (degI y all) (degI x all)) (x :: y :: l) (y :: insD all x l)
    rw [ih, degI'_eq, degI'_eq]
    cases Nat.blt (degI y all) (degI x all) <;> rfl

def sortD' (all : List ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih => insD' all x ih) l

theorem sortD'_eq (all : List ℕ) (l : List ℕ) : sortD' all l = sortD all l := by
  induction l with
  | nil => rfl
  | cons x l ih => show insD' all x (sortD' all l) = insD all x (sortD all l); rw [ih, insD'_eq]

def mapP' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapP'_eq (t : ℕ) (l : List ℕ) : mapP' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapP' t l = priv t a :: l.map (priv t); rw [ih]

def classQ (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      go' K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classP' (l : List ℕ) (k : ℕ) : Bool := classQ (Nat.sub (Nat.succ k) (l.length)) (mapW' l)

theorem classP'_eq (l : List ℕ) (k : ℕ) : classP' l k = classP l k := by
  show go' _ (fcov' _ _ (mapW' l))
    (@Bool.rec (fun _ => List ℕ) (vs' _ _ (mapW' l)) (sortD' (vs' _ _ (mapW' l)) (vs' _ _ (mapW' l)))
      (Nat.blt 1 (Nat.sub (Nat.succ k) (l.length)))) 0 0 0 = classP l k
  rw [mapW'_eq, tw'_eq, mapP'_eq, tw'_eq, go'_eq, fcov'_eq, vs'_eq, sortD'_eq]
  unfold classP classP2 classP3
  cases Nat.blt 1 (Nat.sub (Nat.succ k) l.length) <;> rfl

def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)

def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0

def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0

def ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, isConf l x → c x ≤ K) ∧
  (l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)) ∧
  (∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i))

theorem ClassLab.le {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ x ∈ l, isConf l x → c x ≤ K := h.1

theorem ClassLab.ne {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0) := h.2.1

theorem ClassLab.cov {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (h : ClassLab l K c) :
    ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true →
          ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i) := h.2.2

theorem ValidLab.classLab {l : List ℕ} {K : ℕ} {c : ℕ → ℕ} (hnd : l.Nodup)
    (h : ValidLab l K c) : ClassLab l K c := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨fun x hx _ => h1 x hx, ?_, ?_⟩
  · have hnd' : l.Pairwise (fun x y => x ≠ y) := hnd
    exact List.Pairwise.imp_of_mem (fun hx hy hxy _ _ hc => h2 _ hx _ hy hxy hc) hnd'
  · intro i U hi1 _ hU q hq
    obtain ⟨y, hy, hc1, hc2, hb⟩ :=
      h3 i U hi1 (fun r hr => (hU r hr).imp (fun x hx => ⟨hx.1, hx.2.2⟩)) q hq
    exact ⟨y, hy, hb, fun _ => ⟨hc1, hc2⟩⟩

theorem fld_tb (x i q : ℕ) :
    (fld x i).testBit q = (x.testBit (144 * i + q) && decide (q < 144)) := by
  unfold fld
  rw [tb_land, full_tb]
  show ((x >>> (144 * i)).testBit q && decide (q < 144)) = _
  rw [Nat.testBit_shiftRight]

theorem put_tb (x i v r : ℕ) :
    (put x i v).testBit r = (x.testBit r || (decide (144 * i ≤ r) && v.testBit (r - 144 * i))) := by
  unfold put
  rw [tb_lor]
  show (x.testBit r || (v <<< (144 * i)).testBit r) = _
  rw [Nat.testBit_shiftLeft]

theorem fld_lt (x i q : ℕ) (h : (fld x i).testBit q = true) : q < 144 := by
  rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem fld_zero (j q : ℕ) : (fld 0 j).testBit q = false := by
  rw [fld_tb, Nat.zero_testBit]
  rfl

theorem fld_put_same (x i v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) :
    (fld (put x i v) i).testBit q = ((fld x i).testBit q || v.testBit q) := by
  rw [fld_tb, put_tb, fld_tb]
  have e : 144 * i + q - 144 * i = q := by omega
  have e2 : decide (144 * i ≤ 144 * i + q) = true := decide_eq_true (by omega)
  rw [e, e2]
  cases h : v.testBit q
  · simp
  · have e3 : decide (q < 144) = true := decide_eq_true (hv q h)
    rw [e3]
    simp

theorem fld_put_ne (x i j v q : ℕ) (hv : ∀ r, v.testBit r = true → r < 144) (hij : j ≠ i) :
    (fld (put x i v) j).testBit q = (fld x j).testBit q := by
  rw [fld_tb, put_tb, fld_tb]
  by_cases hq : q < 144
  · have e : (decide (144 * i ≤ 144 * j + q) && v.testBit (144 * j + q - 144 * i)) = false := by
      by_cases hle : 144 * i ≤ 144 * j + q
      · have hb : v.testBit (144 * j + q - 144 * i) = false := by
          cases hc : v.testBit (144 * j + q - 144 * i)
          · rfl
          · have := hv _ hc
            omega
        rw [hb]
        exact Bool.and_false _
      · rw [decide_eq_false hle]
        rfl
    rw [e, Bool.or_false]
  · rw [decide_eq_false hq, Bool.and_false, Bool.and_false]

theorem land_zero_tb (a b q : ℕ) (h : Nat.land a b = 0) (ha : a.testBit q = true)
    (hb : b.testBit q = true) : False := by
  have e := tb_land a b q
  rw [h, ha, hb, Nat.zero_testBit] at e
  exact Bool.noConfusion e

theorem chkA_true (bc hs cs K : ℕ)
    (G : ∀ i, 1 ≤ i → i ≤ K → ∀ q, (fld hs i).testBit q = true →
      bc.testBit q = true ∨ ∃ j, 1 ≤ j ∧ j ≤ i ∧ (fld cs j).testBit q = true) :
    ∀ n pre : ℕ, n ≤ K →
      (∀ j, 1 ≤ j → j + n ≤ K → ∀ q, (fld cs j).testBit q = true → pre.testBit q = true) →
      chkA bc hs cs K n pre = true := by
  intro n
  induction n with
  | zero => intro pre _ _; rfl
  | succ n ih =>
    intro pre hn hpre
    show (subM (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) &&
      chkA bc hs cs K n (Nat.lor pre (fld cs (K - n)))) = true
    rw [Bool.and_eq_true]
    constructor
    · have e : Nat.land (fld hs (K - n)) (Nat.lor bc (Nat.lor pre (fld cs (K - n)))) =
          fld hs (K - n) := by
        apply land_sub
        intro q hq
        rw [tb_lor, tb_lor]
        rcases G (K - n) (by omega) (by omega) q hq with h | ⟨j, hj1, hj2, hj⟩
        · rw [h]; rfl
        · by_cases hj' : j = K - n
          · subst hj'; rw [hj]; simp
          · rw [hpre j hj1 (by omega) q hj]; simp
      unfold subM
      rw [e]
      exact Nat.beq_refl _
    · apply ih _ (by omega)
      intro j hj1 hj2 q hq
      rw [tb_lor]
      by_cases hj' : j = K - n
      · subst hj'; rw [hq]; simp
      · rw [hpre j hj1 (by omega) q hq]; simp

theorem tryL_true (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs j : ℕ)
    (h1 : Nat.land (fld us j) h = 0)
    (h2 : chkA bc (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) K K 0 = true)
    (h3 : cont (put us j h) (put hs j (hull (Nat.lor (fld us j) h))) (put cs j a) = true) :
    ∀ n : ℕ, j ≤ K → K - j < n → tryL K bc a h cont us hs cs n = true := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro hj hn
    show ((Nat.beq (Nat.land (fld us (K - n)) h) 0 &&
      (chkA bc (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a) K K 0 &&
        cont (put us (K - n) h)
          (put hs (K - n) (hull (Nat.lor (fld us (K - n)) h)))
          (put cs (K - n) a))) ||
      tryL K bc a h cont us hs cs n) = true
    by_cases e : K - j = n
    · have e2 : K - n = j := by omega
      rw [e2, h1, h2, h3]
      rfl
    · rw [ih hj (by omega)]
      exact Bool.or_true _

theorem orA_tb (q : ℕ) : ∀ (rest : List (ℕ × ℕ)), ∀ p ∈ rest, (fld p.1 0).testBit q = true →
    (orA (rest.map Prod.fst)).testBit q = true := by
  intro rest
  induction rest with
  | nil => intro p hp; simp at hp
  | cons r rest ih =>
    intro p hp hb
    show (Nat.lor (fld r.1 0) (orA (rest.map Prod.fst))).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [hb]; rfl
    · rw [ih p hp hb]; exact Bool.or_true _

theorem go_inv (K base : ℕ) (M : ℕ × ℕ → Prop)
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, M p ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    ∀ (rest : List (ℕ × ℕ)) (us hs cs : ℕ),
      (∀ p ∈ rest, M p) → (∀ p ∈ rest, p.2 ≤ K) →
      rest.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (∀ r ∈ rest, ∀ q, (fld us r.2).testBit q = true → (fld r.1 1).testBit q = true → False) →
      (∀ j q, (fld us j).testBit q = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true) →
      (∀ j q, (fld hs j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true) →
      (∀ p, M p → p ∈ rest ∨ ∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
      go K base (rest.map Prod.fst) us hs cs = true := by
  intro rest
  induction rest with
  | nil => intro us hs cs _ _ _ _ _ _ _; rfl
  | cons it rest ih =>
    intro us hs cs hM hK hP Ius Ius2 Ihs Ics
    show tryL K (Nat.lor base (orA (rest.map Prod.fst))) (fld it.1 0) (fld it.1 1)
      (go K base (rest.map Prod.fst)) us hs cs (Nat.succ K) = true
    have hit : it ∈ it :: rest := List.mem_cons_self
    have bh : ∀ r, (fld it.1 1).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have ba : ∀ r, (fld it.1 0).testBit r = true → r < 144 := fun r => fld_lt _ _ r
    have bH : ∀ r, (hull (Nat.lor (fld us it.2) (fld it.1 1))).testBit r = true → r < 144 :=
      fun r hr => (hull_spec _ r hr).1
    have Fus : ∀ j q, (fld (put us it.2 (fld it.1 1)) j).testBit q = true →
        ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ius2 _ q hq
        · exact ⟨it, hM it hit, rfl, hq⟩
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius2 j q hq
    have Fhs : ∀ j q,
        (fld (put hs it.2 (hull (Nat.lor (fld us it.2) (fld it.1 1)))) j).testBit q = true →
        ∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, M p ∧ p.2 = j ∧ (fld p.1 1).testBit r = true) ∧
          (hull U).testBit q = true := by
      intro j q hq
      by_cases hj : j = it.2
      · subst hj
        rw [fld_put_same _ _ _ _ bH, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact Ihs _ q hq
        · refine ⟨Nat.lor (fld us it.2) (fld it.1 1), ?_, hq⟩
          intro r hr
          rw [tb_lor, Bool.or_eq_true] at hr
          rcases hr with hr | hr
          · exact Ius2 _ r hr
          · exact ⟨it, hM it hit, rfl, hr⟩
      · rw [fld_put_ne _ _ _ _ _ bH hj] at hq
        exact Ihs j q hq
    have Fcs : ∀ p, M p → p ∈ rest ∨
        ∀ q, (fld p.1 0).testBit q = true →
          (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
      intro p hp
      have key : (∀ q, (fld p.1 0).testBit q = true → (fld cs p.2).testBit q = true) →
          ∀ q, (fld p.1 0).testBit q = true →
            (fld (put cs it.2 (fld it.1 0)) p.2).testBit q = true := by
        intro hold q hq
        by_cases hj : p.2 = it.2
        · rw [hj, fld_put_same _ _ _ _ ba, ← hj, hold q hq]
          rfl
        · rw [fld_put_ne _ _ _ _ _ ba hj]
          exact hold q hq
      rcases Ics p hp with hin | hold
      · rcases List.mem_cons.mp hin with rfl | hin
        · right
          intro q hq
          rw [fld_put_same _ _ _ _ ba, hq]
          exact Bool.or_true _
        · exact Or.inl hin
      · exact Or.inr (key hold)
    have hP' := List.pairwise_cons.mp hP
    apply tryL_true K _ _ _ _ us hs cs it.2 ?_ ?_ ?_ (Nat.succ K) (hK it hit)
      (Nat.lt_succ_of_le (Nat.sub_le _ _))
    · exact land_disj _ _ (Ius it hit)
    · apply chkA_true _ _ _ _ ?_ K 0 (Nat.le_refl _)
      · intro j hj1 hj2; omega
      · intro i hi1 hi2 q hq
        rcases h2 i hi1 hi2 q (Fhs i q hq) with hb | ⟨p, hp, hp1, hp2, hpq⟩
        · left
          rw [tb_lor, hb]
          rfl
        · rcases Fcs p hp with hin | hc
          · left
            rw [tb_lor, orA_tb q rest p hin hpq]
            exact Bool.or_true _
          · exact Or.inr ⟨p.2, hp1, hp2, hc q hpq⟩
    · apply ih _ _ _ (fun p hp => hM p (List.mem_cons_of_mem _ hp))
        (fun p hp => hK p (List.mem_cons_of_mem _ hp)) hP'.2 ?_ Fus Fhs Fcs
      intro r hr q hq hrq
      by_cases hj : r.2 = it.2
      · rw [hj, fld_put_same _ _ _ _ bh, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · rw [← hj] at hq
          exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq
        · exact land_zero_tb _ _ q (hP'.1 r hr hj.symm) hq hrq
      · rw [fld_put_ne _ _ _ _ _ bh hj] at hq
        exact Ius r (List.mem_cons_of_mem _ hr) q hq hrq

theorem perm_map_lift {α β : Type} (f : α → β) {l1 l2 : List β} (h : l1.Perm l2) :
    ∀ ps : List α, ps.map f = l1 → ∃ ps' : List α, ps'.Perm ps ∧ ps'.map f = l2 := by
  induction h with
  | nil => intro ps hps; exact ⟨ps, List.Perm.refl _, hps⟩
  | cons x _ ih =>
    intro ps hps
    rcases ps with _ | ⟨p, ps⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      obtain ⟨qs, hq1, hq2⟩ := ih ps hps.2
      refine ⟨p :: qs, List.Perm.cons p hq1, ?_⟩
      rw [List.map_cons, hq2, hps.1]
  | swap x y l =>
    intro ps hps
    rcases ps with _ | ⟨p, _ | ⟨q, r⟩⟩
    · simp at hps
    · rw [List.map_cons, List.cons.injEq] at hps
      simp at hps
    · rw [List.map_cons, List.map_cons, List.cons.injEq, List.cons.injEq] at hps
      refine ⟨q :: p :: r, List.Perm.swap _ _ _, ?_⟩
      rw [List.map_cons, List.map_cons, hps.1, hps.2.1, hps.2.2]
  | trans _ _ ih1 ih2 =>
    intro ps hps
    obtain ⟨qs, a, b⟩ := ih1 ps hps
    obtain ⟨rs, c, d⟩ := ih2 qs b
    exact ⟨rs, c.trans a, d⟩

theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)
    (hperm : its.Perm (all.map Prod.fst))
    (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true →
          ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨
        ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true := by
  obtain ⟨ps, hps, hmap⟩ := perm_map_lift Prod.fst hperm.symm all rfl
  rw [← hmap]
  have hsym : ∀ {p r : ℕ × ℕ}, (p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0) →
      (r.2 = p.2 → Nat.land (fld r.1 1) (fld p.1 1) = 0) := by
    intro p r h e
    have h' := h e.symm
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h' hb ha
  apply go_inv K base (fun p => p ∈ all) h2 ps 0 0 0
  · exact fun p hp => hps.mem_iff.mp hp
  · exact fun p hp => hK p (hps.mem_iff.mp hp)
  · exact (hps.pairwise_iff hsym).mpr h1
  · intro r _ q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · intro j q hq
    rw [fld_zero] at hq
    exact Bool.noConfusion hq
  · exact fun p hp => Or.inl (hps.mem_iff.mpr hp)

theorem vs_eq (t t2 : ℕ) : ∀ l : List ℕ, vs t t2 (l.map rectW) =
    (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => put (Nat.land (rectW x) full) 1 (priv t (rectW x))) := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    show cond (Nat.beq (Nat.land (priv t (rectW x)) t2) 0) (vs t t2 (l.map rectW))
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)) :: vs t t2 (l.map rectW)) = _
    rw [ih]
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rw [List.filter_cons_of_pos (by rw [hb]; rfl)]
      rfl
    · rw [List.filter_cons_of_neg (by rw [hb]; exact Bool.noConfusion)]
      rfl

theorem fcov_tb (t t2 q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as,
    Nat.beq (Nat.land (priv t a) t2) 0 = true → a.testBit q = true →
    (fcov t t2 as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hb hq
    show (cond (Nat.beq (Nat.land (priv t b) t2) 0) (Nat.lor b (fcov t t2 as))
      (fcov t t2 as)).testBit q = true
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]
      show (Nat.lor a (fcov t t2 as)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have := ih a ha hb hq
      cases Nat.beq (Nat.land (priv t b) t2) 0
      · exact this
      · show (Nat.lor b (fcov t t2 as)).testBit q = true
        rw [tb_lor, this]
        exact Bool.or_true _

theorem item_tb1 (a h q : ℕ) (hh : (fld (put (Nat.land a full) 1 h) 1).testBit q = true) :
    h.testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb] at hh
  have e : 144 * 1 + q - 144 * 1 = q := by omega
  have e1 : decide (144 * 1 + q < 144) = false := decide_eq_false (by omega)
  rw [e, e1, Bool.and_false, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true] at hh
  exact hh.1.2

theorem item_tb0 (a h q : ℕ) (hq : q < 144) (ha : a.testBit q = true) :
    (fld (put (Nat.land a full) 1 h) 0).testBit q = true := by
  rw [fld_tb, put_tb, tb_land, full_tb]
  have e : 144 * 0 + q = q := by omega
  rw [e, ha, decide_eq_true hq]
  rfl

theorem beq0_false {n : ℕ} (h : Nat.beq n 0 = false) : n ≠ 0 := by
  intro e
  rw [e] at h
  exact Bool.noConfusion h

theorem classP3_of_lab (K t t2 : ℕ) (l : List ℕ) (c : ℕ → ℕ)
    (hle : ∀ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 → c x ≤ K)
    (hne : l.Pairwise (fun x y => Nat.land (priv t (rectW x)) t2 ≠ 0 →
      Nat.land (priv t (rectW y)) t2 ≠ 0 → c x = c y →
      Nat.land (priv t (rectW x)) (priv t (rectW y)) = 0))
    (hcov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
      (∀ r, U.testBit r = true → ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧ c x = i ∧
        (priv t (rectW x)).testBit r = true) →
      ∀ q, (hull U).testBit q = true → ∃ y ∈ l, (rectW y).testBit q = true ∧
        (Nat.land (priv t (rectW y)) t2 ≠ 0 → 1 ≤ c y ∧ c y ≤ i)) :
    classP3 K t t2 (l.map rectW) = true := by
  have hmem : ∀ p : ℕ × ℕ,
      p ∈ (l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) →
      ∃ x ∈ l, Nat.land (priv t (rectW x)) t2 ≠ 0 ∧
        p = (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x) := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    refine ⟨x, hx1, ?_, rfl⟩
    apply beq0_false
    cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
    · rfl
    · rw [hb] at hx2
      exact Bool.noConfusion hx2
  unfold classP3
  apply go_complete K _
    ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
      (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)))
  · have e : ((l.filter (fun x => !(Nat.beq (Nat.land (priv t (rectW x)) t2) 0))).map
        (fun x => (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x))).map Prod.fst =
        vs t t2 (l.map rectW) := by
      rw [vs_eq, List.map_map]
      rfl
    rw [e]
    cases Nat.blt 1 K
    · exact List.Perm.refl _
    · exact sortD_perm _ _
  · intro p hp
    obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
    exact hle x hx hc
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.Pairwise.filter _ hne)
    intro x y hx hy hxy hc
    have hx' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hx)
    have hy' := hmem _ (List.mem_map_of_mem (f := fun x =>
      (put (Nat.land (rectW x) full) 1 (priv t (rectW x)), c x)) hy)
    obtain ⟨x', _, hcx, ex⟩ := hx'
    obtain ⟨y', _, hcy, ey⟩ := hy'
    have ex1 := congrArg Prod.fst ex
    have ey1 := congrArg Prod.fst ey
    have ex2 := congrArg Prod.snd ex
    have ey2 := congrArg Prod.snd ey
    have hcx' : Nat.land (priv t (rectW x)) t2 ≠ 0 := by
      have hx2 := (List.mem_filter.mp hx).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW x)) t2) 0
      · rfl
      · rw [hb] at hx2
        exact Bool.noConfusion hx2
    have hcy' : Nat.land (priv t (rectW y)) t2 ≠ 0 := by
      have hy2 := (List.mem_filter.mp hy).2
      apply beq0_false
      cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
      · rfl
      · rw [hb] at hy2
        exact Bool.noConfusion hy2
    have h0 := hxy hcx' hcy' hc
    apply land_disj
    intro q ha hb
    exact land_zero_tb _ _ q h0 (item_tb1 _ _ q ha) (item_tb1 _ _ q hb)
  · intro i hi1 hi2 q hq
    obtain ⟨U, hU, hUq⟩ := hq
    have hq144 : q < 144 := (hull_spec U q hUq).1
    obtain ⟨y, hy, hyq, hyc⟩ := hcov i U hi1 hi2 (by
      intro r hr
      obtain ⟨p, hp, hpi, hpr⟩ := hU r hr
      obtain ⟨x, hx, hc, rfl⟩ := hmem p hp
      exact ⟨x, hx, hc, hpi, item_tb1 _ _ r hpr⟩) q hUq
    cases hb : Nat.beq (Nat.land (priv t (rectW y)) t2) 0
    · right
      have hc := hyc (beq0_false hb)
      refine ⟨(put (Nat.land (rectW y) full) 1 (priv t (rectW y)), c y), ?_, hc.1, hc.2,
        item_tb0 _ _ q hq144 hyq⟩
      apply List.mem_map_of_mem
      apply List.mem_filter.mpr
      refine ⟨hy, ?_⟩
      rw [hb]
      rfl
    · left
      exact fcov_tb t t2 q _ (rectW y) (List.mem_map_of_mem hy) hb hyq

theorem classP_of_classLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ)
    (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP3_of_lab _ _ _ l c h.le h.ne h.cov

theorem classP_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true :=
  classP_of_classLab l k c (h.classLab hnd)

theorem classP'_of_validLab (l : List ℕ) (k : ℕ) (c : ℕ → ℕ) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true := by
  rw [classP'_eq]
  exact classP_of_validLab l k c hnd h

theorem reachMore {m : Bool} {S : Finset Nat} {k : Nat} (h : Reach m S k) : Reach m S (k+1) := by
  induction h using Reach.ind with
  | done k => exact Or.inl rfl
  | step D k u v w ka kb hu hv gate hd hb tail ih =>
    exact Or.inr ⟨u,v,w,ka,kb,hu,hv,gate,hd,hb,ih⟩

theorem reachPad {m : Bool} {S : Finset Nat} {k cap : Nat}
    (le : k ≤ cap) (h : Reach m S k) : Reach m S cap := by
  induction le with
  | refl => exact h
  | step _ ih => exact reachMore ih

def forceWord (w : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (k 0) (fun n _ => k (n + 1)) w

theorem forceWordEq (w : Nat) (k : Nat → Bool) : forceWord w k = k w := by
  cases w <;> rfl

def forceColumns (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun f => f [])
    (fun a _ next f => forceWord a (fun w => next (fun tail => f (w :: tail)))) ws) k

theorem forceColumnsEq (ws : List Nat) (k : List Nat → Bool) : forceColumns ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons a ws ih =>
    change forceWord a (fun w => forceColumns ws (fun tail => k (w :: tail))) = _
    rw [forceWordEq, ih]

def tryFast (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : Bool :=
  Nat.rec false (fun i more =>
    let j := K - i
    forceWord (fld us j) (fun old =>
      if Nat.beq (old &&& h) 0 then
        forceWord (hull (old ||| h)) (fun box =>
          forceWord (put hs j box) (fun boxes =>
            forceWord (put cs j a) (fun covered =>
              (chkA' base boxes covered K K 0 && cont (put us j h) boxes covered) || more)))
      else more)) n

theorem tryFastEq (K base a h : Nat) (cont : Nat → Nat → Nat → Bool)
    (us hs cs n : Nat) : tryFast K base a h cont us hs cs n = tryL' K base a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    let j := K-i
    let old := fld us j
    let box := hull (old ||| h)
    let boxes := put hs j box
    let covered := put cs j a
    change forceWord old (fun prev => if Nat.beq (prev &&& h) 0 then
      forceWord (hull (prev ||| h)) (fun shape =>
        forceWord (put hs j shape) (fun saved =>
          forceWord covered (fun bank =>
            (chkA' base saved bank K K 0 && cont (put us j h) saved bank) ||
              tryFast K base a h cont us hs cs i))) else tryFast K base a h cont us hs cs i)
      = bor (band (Nat.beq (old &&& h) 0)
        (band (chkA' base boxes covered K K 0) (cont (put us j h) boxes covered)))
        (tryL' K base a h cont us hs cs i)
    simp only [forceWordEq, ih, bor_eq, band_eq]
    cases Nat.beq (old &&& h) 0 <;> rfl

def goFast (K base : Nat) (items : List Nat) : Nat → Nat → Nat → Bool :=
  List.rec (fun _ _ _ => true)
    (fun item rest run us hs cs =>
      forceWord (base ||| orA' rest) (fun cover =>
        tryFast K cover (fld item 0) (fld item 1) run us hs cs (K+1))) items

theorem goFastEq (K base : Nat) (items : List Nat) : goFast K base items = go' K base items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    funext us hs cs
    change forceWord (base ||| orA' rest) (fun cover =>
      tryFast K cover (fld item 0) (fld item 1) (goFast K base rest) us hs cs (K+1)) =
      tryL' K (base ||| orA' rest) (fld item 0) (fld item 1) (go' K base rest) us hs cs (K+1)
    rw [forceWordEq, tryFastEq, ih]

def classQFast (K : Nat) (as : List Nat) : Bool :=
  forceWord (tw' as 0 0) fun t =>
    forceColumns (mapP' t as) fun ps =>
      forceWord (tw' ps 0 0) fun t2 =>
        forceColumns (vs' t t2 as) fun items =>
          forceWord (fcov' t t2 as) fun cover =>
            goFast K cover (cond (Nat.blt 1 K) (sortD' items items) items) 0 0 0

theorem classQFastEq (K : Nat) (as : List Nat) : classQFast K as = classQ K as := by
  simp only [classQFast, forceWordEq, forceColumnsEq, goFastEq, classQ]
  cases Nat.blt 1 K <;> rfl

def forceClass (ws : List Nat) (fuel : Nat) : Bool :=
  forceColumns (mapW' ws) (classQFast (fuel + 1 - ws.length))

theorem forceClassEq (ws : List Nat) (fuel : Nat) : forceClass ws fuel = classP' ws fuel := by
  simp only [forceClass, forceColumnsEq, classQFastEq, classP']
  rfl

noncomputable def packedClassTerm : {f : List Nat → Nat → Bool // f = forceClass} := by
  refine ⟨?f, ?proof⟩
  case proof =>
    delta forceClass classQFast forceColumns forceWord goFast tryFast chkA' fld put subM hull hullC rowsOf colsOf orS orSL rowM full
      band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rectRowMask rectRepeat rect' tb' orA' sortD' insD' degI'
    beta_reduce
    exact rfl

noncomputable def packedClass : List Nat → Nat → Bool := packedClassTerm.1

theorem packedClassEq : packedClass = classP' := by
  unfold packedClass
  rw [packedClassTerm.2]
  funext ws fuel
  exact forceClassEq ws fuel

def orFast (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ acc => rectW' w ||| acc) ws

theorem orFastEq (ws : List Nat) : orFast ws = orR ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change rectW' w ||| orFast ws = rectW w ||| orR ws
    rw [rectW'_eq, ih]

def fastRectColumn (ws : List Nat) : Bool :=
  forceColumns (mapW' ws) fun rs =>
    forceWord (tw' rs 0 0) fun twice => hullsOK' twice rs 0

theorem fastRectColumnEq (ws : List Nat) : fastRectColumn ws = rectOK1 ws := by
  simp only [fastRectColumn, forceColumnsEq, forceWordEq, mapW'_eq, hullsOK'_eq, tw'_eq, rectOK1, avOK1]

noncomputable def fastRectTerm : {f : List Nat → Bool // f = fastRectColumn} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta fastRectColumn forceColumns forceWord mapW' hullsOK' tw' priv hull hullC rowsOf colsOf orS orSL rowM full rectW'
      rect' tb' band bor bnot
    beta_reduce
    exact rfl

noncomputable def fastRect := fastRectTerm.1

theorem fastRectEq (ws : List Nat) : fastRect ws = rectOK1 ws :=
  congrFun fastRectTerm.2 ws |>.trans (fastRectColumnEq ws)

end PackedRect

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

def MonoAuto (target : Nat) (stock : List Nat) (map : Fin rows → Fin rows) : Prop :=
  Function.Surjective map ∧ relabel map target = target ∧
    stock.toFinset.image (relabel map) = stock.toFinset

theorem monoImage {map : Fin rows → Fin rows} {target : Nat} {stock : List Nat}
    (auto : MonoAuto target stock map) (stockMasked : ∀ w ∈ stock, Masked (fullMask rows) w)
    {k : Nat} {S : Finset Nat}
    (stateMasked : ∀ w ∈ S, Masked (fullMask rows) w)
    (run : MonoPlan false (fullMask rows) target stock k S) :
    MonoPlan false (fullMask rows) target stock k (S.image (relabel map)) := by
  let f := relabel map
  have inj {a b : Nat} (ha : Masked (fullMask rows) a) (hb : Masked (fullMask rows) b) :
      f a = f b → a = b := relabelInj map auto.1 ha hb
  have maskConst : Masked (fullMask rows) (fullMask rows) := by simp [Masked]
  have zeroConst : Masked (fullMask rows) 0 := by simp [Masked]
  have proper {w : Nat} (hm : Masked (fullMask rows) w) (hp : properWord (fullMask rows) w) :
      properWord (fullMask rows) (f w) := by
    refine ⟨fun h => hp.1 (inj hm zeroConst (h.trans (relabelZero map).symm)),
      fun h => hp.2 (inj hm maskConst (h.trans (relabelMask map).symm))⟩
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := run
    change (Finset.image f {target}) = {target} ∧ _
    rw [Finset.image_singleton, show f target = target from auto.2.1]
    exact ⟨rfl, hp⟩
  | succ k ih =>
    obtain ⟨U,a,b,op,rfl,pa,pb,ab,fresh,old,_,tail⟩ := run
    let v := binWord op a b
    have ma := stateMasked a (Finset.mem_insert_self ..)
    have mb := stateMasked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked (fullMask rows) v := by
      have av : ∀ w ∈ [a,b], Masked (fullMask rows) w := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl) <;> assumption
      apply maskedGate av
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have childMasked : ∀ w ∈ insert v U, Masked (fullMask rows) w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hU
      · exact mv
      · exact stateMasked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have mapV : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have freshMap : f v ∉ (insert a (insert b U)).image f := by
      intro hh
      obtain ⟨w, hw, hEq⟩ := Finset.mem_image.mp hh
      have eq := inj (stateMasked _ hw) mv hEq
      change v ∉ _ at fresh
      exact fresh (eq ▸ hw)
    have oldMap : f v ∉ stock := by
      intro hm
      have he : f v ∈ stock.toFinset.image f := by
        rw [auto.2.2]
        exact List.mem_toFinset.mpr hm
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp he
      have wm := List.mem_toFinset.mp hw
      have heq := inj (stockMasked _ wm) mv eq
      change v ∉ stock at old
      exact old (heq ▸ wm)
    have next := ih childMasked tail
    change MonoPlan false (fullMask rows) target stock (k+1) ((insert a (insert b U)).image f)
    refine ⟨U.image f,f a,f b,op,by simp only [Finset.image_insert],proper ma pa,proper mb pb,
      fun h => ab (inj ma mb h),?_,?_,by simp [DominanceRule],?_⟩
    · rwa [← mapV]
    · rwa [← mapV]
    · rw [Finset.image_insert] at next
      change MonoPlan false (fullMask rows) target stock k (insert (f v) (U.image f)) at next
      rw [mapV] at next
      exact next

def KWAuto (target : Nat) (stock : List Nat) (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) : Prop :=
  MonoAuto target stock move.2 ∧
    ∀ w, Masked (fullMask 24) w → mixMove move.1 w = relabel move.2 w

def imageWords (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove move.1 w) next) ws

theorem imageWordsSet (move : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (ws : List Nat)
    (agree : ∀ w ∈ ws, mixMove move.1 w = relabel move.2 w) :
    (imageWords move ws).toFinset = ws.toFinset.image (relabel move.2) := by
  induction ws with
  | nil => simp [imageWords]
  | cons w ws ih =>
    change (insertWord (mixMove move.1 w) (imageWords move ws)).toFinset = _
    rw [insertWordSet, ih (fun w h => agree w (List.mem_cons_of_mem _ h)),
      agree w (by simp), List.toFinset_cons, Finset.image_insert]

def kwMove (fuel : Nat) (ws : List Nat) (x y w : Nat) (keep : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel - 1, insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)), [(w,x,y)])

theorem binaryTransition {mask fuel : Nat} {x y : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hf : fuel ≠ 0)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (p : properWord mask (binWord d x y)) :
    ∃ a b keep child, a < b ∧ b < ws.length ∧ keep < 4 ∧
      childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) = some child ∧
      ws.getD a 0 = x ∧ ws.getD b 0 = y ∧ child.2.1 = (kwMove fuel ws x y (binWord d x y) keep).2.1 ∧
      child.1 = fuel - 1 ∧ child.2.2.head?.map Prod.fst = some (binWord d x y) ∧ child.2.1.Nodup ∧ child.2.1.toFinset = insert (binWord d x y) U := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨a, b, keep, child, hab, hb, keepLt, ?_, ?_⟩
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) hf keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨hx, hy, by simp [child, kwMove, rest, v, bx, by'], rfl, rfl, insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), ?_⟩
    change (insertWord v rest).toFinset = insert v U
    rw [insertWordSet, keepPairSet nd xy he]

theorem monoPlanPacked {enabled : Bool} {stock : List Nat} {k : Nat} {S : Finset Nat}
    (h : MonoPlan enabled 16777215 4095 stock k S) :
    PackedRect.Reach false S k := by
  induction k generalizing S with
  | zero => exact h.1
  | succ k ih =>
    obtain ⟨U,a,b,op,eq,pa,pb,ab,fresh,old,rule,tail⟩ := h
    have allowed : ∀ d ∈ S, PackedRect.blk false (binWord op a b) d = false := by
      intro d hd
      apply Bool.eq_false_iff.mpr
      intro h
      have e : binWord op a b = d := by simpa [PackedRect.blk] using h
      exact fresh (e.symm ▸ hd)
    have ha : a ∈ S := by rw [eq]; simp
    have hb : b ∈ S := by rw [eq]; simp
    have opEq : binWord op a b = a &&& b ∨ binWord op a b = a ||| b := by
      cases op <;> simp [binWord]
    apply Or.inr
    refine ⟨a,b,binWord op a b,decide (a ∈ U),decide (b ∈ U),ha,hb,opEq,allowed,trivial,?_⟩
    rw [keepFilterEq ab eq]
    exact ih tail

theorem packedValidClass {enabled : Bool} {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan enabled 16777215 4095 stock k ws.toFinset) :
    PackedRect.covR (PackedRect.orR ws) = true ∧
      (if ws.length == fuel + 1 then PackedRect.rectOK1 ws else PackedRect.classP' ws fuel) = true := by
  have packed := monoPlanPacked plan
  have grow : PackedRect.Reach false ws.toFinset fuel := by
    exact PackedRect.reachPad cap packed
  have cover : PackedRect.covR (PackedRect.orR ws) = true := by
    cases h : PackedRect.covR (PackedRect.orR ws)
    · exact False.elim (PackedRect.cover_sound h grow)
    · rfl
  refine ⟨cover, ?_⟩
  by_cases hlen : ws.length = fuel + 1
  · simp [hlen, PackedRect.rectOK1_sound nd hlen grow]
  · obtain ⟨c, hc⟩ := PackedRect.reach_validLab nd grow
    simp [hlen, PackedRect.classP'_of_validLab _ _ c nd hc]

def MonoViable (enabled : Bool) (mask target : Nat) (stock : List Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ (∀ w ∈ state.2.1, Masked mask w) ∧
    ∃ k, k ≤ state.1 ∧ MonoPlan enabled mask target stock k state.2.1.toFinset

def monoBlocked (dom : Bool) (mask target : Nat) (stock : List Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match child.2.2.head? with
  | none => true
  | some (w, _, _) =>
    stock.contains w || (dom && (dominanceB mask target 0 w || dominanceB mask target mask w ||
      (state.2.1 ++ stock).any (fun d => dominanceB mask target d w)))

theorem monoBlockedClear {dom : Bool} {stock : List Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {w : Nat} (value : child.2.2.head?.map Prod.fst = some w) (fresh : w ∉ stock)
    (rule : DominanceRule dom mask target stock state.2.1.toFinset w) :
    monoBlocked dom mask target stock state child = false := by
  cases eq : child.2.2.head? with
  | none => simp [eq] at value
  | some recipe =>
    unfold monoBlocked
    rw [eq]
    obtain ⟨v,a,b⟩ := recipe
    have ev : v = w := by simpa [eq] using value
    subst v
    have absent : stock.contains w = false := by simpa using fresh
    change (stock.contains w || _) = false
    rw [absent, Bool.false_or]
    cases enabled : dom
    · rfl
    have zero : dominanceB mask target 0 w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inl rfl)) (dominanceB_spec.mp h))
    have one : dominanceB mask target mask w = false :=
      Bool.eq_false_iff.mpr (fun h => rule enabled _ (Or.inr (Or.inr (Or.inl rfl))) (dominanceB_spec.mp h))
    have bank : (state.2.1 ++ stock).any (fun d => dominanceB mask target d w) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨d, hd, dc⟩ := List.any_eq_true.mp h
      rcases List.mem_append.mp hd with hl | hs
      · exact rule enabled d (Or.inl (List.mem_toFinset.mpr hl)) (dominanceB_spec.mp dc)
      · exact rule enabled d (Or.inr (Or.inr (Or.inr hs))) (dominanceB_spec.mp dc)
    simp [enabled, zero, one, bank]

theorem monoProgress {dom : Bool} {stock : List Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : MonoViable dom mask target stock state) :
    target ∈ state.2.1 ∨ ∃ a b op keep child, a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4 ∧
      childState mask (gateToken a b op keep) state = some child ∧
      monoBlocked dom mask target stock state child = false ∧
      let x := state.2.1.getD a 0
      let y := state.2.1.getD b 0
      let w := if op == 0 then x &&& y else x ||| y
      properWord mask w ∧ w ∉ state.2.1 ∧ w ∉ stock ∧
      child.2.1 = (kwMove state.1 state.2.1 x y w keep).2.1 ∧
      child.1 = state.1 - 1 ∧ MonoViable dom mask target stock child := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := h
  cases k with
  | zero =>
    exact Or.inl (List.mem_toFinset.mp (by rw [plan.1]; simp))
  | succ k =>
    right
    obtain ⟨U,x,y,d,he,px,py,xy,fresh,old,rule,tail⟩ := plan
    have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
    have ne : ws.idxOf x ≠ ws.idxOf y := by
      intro h
      apply xy
      rw [← getWord xm, h, getWord ym]
    have advance {x y : Nat} (eq : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
        (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ ws.toFinset)
        (old : binWord d x y ∉ stock) (rule : DominanceRule dom mask target stock ws.toFinset (binWord d x y))
        (tail : MonoPlan dom mask target stock k (insert (binWord d x y) U)) :
        ∃ a b op keep child, a < b ∧ b < ws.length ∧ op < 2 ∧ keep < 4 ∧
          childState mask (gateToken a b op keep) (fuel, ws, history) = some child ∧
          monoBlocked dom mask target stock (fuel, ws, history) child = false ∧
          let left := ws.getD a 0
          let right := ws.getD b 0
          let w := if op == 0 then left &&& right else left ||| right
          properWord mask w ∧ w ∉ ws ∧ w ∉ stock ∧
          child.2.1 = (kwMove fuel ws left right w keep).2.1 ∧
          child.1 = fuel - 1 ∧ MonoViable dom mask target stock child := by
      have pf := liveWordProper (monoPlanLive tail) _ (Finset.mem_insert_self ..)
      have hf : fuel ≠ 0 := by change k + 1 ≤ fuel at cap; omega
      obtain ⟨a,b,keep,child,hab,hb,hk,eval,hx,hy,words,budget,val,nodup,childSet⟩ :=
        binaryTransition (fuel := fuel) (history := history) nd width hf eq xy ordered (by simpa only [← eq] using fresh) pf
      refine ⟨a,b,if d then 1 else 0,keep,child,hab,hb,by cases d <;> decide,hk,eval,
        monoBlockedClear val old rule,?_,?_,?_,?_,budget,nodup,?_,k,?_,?_⟩
      · simp only [hx,hy]; cases d <;> exact pf
      · simp only [hx,hy,← List.mem_toFinset]; cases d <;> exact fresh
      · simp only [hx,hy]; cases d <;> exact old
      · simp only [hx,hy]; cases d <;> exact words
      · intro w hw
        have hm := List.mem_toFinset.mpr hw
        rw [childSet] at hm
        rcases Finset.mem_insert.mp hm with rfl | hU
        · have av : ∀ w ∈ ws, Masked mask w := masked
          apply maskedGate av
          have hx : x ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          have hy : y ∈ ws := by rw [← List.mem_toFinset,eq]; simp
          exact Or.inr ⟨x,y,Or.inr (Or.inr hx),Or.inr (Or.inr hy),by cases d <;> simp [binWord]⟩
        · apply masked
          rw [← List.mem_toFinset, eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)
      · rw [budget]
        change k + 1 ≤ fuel at cap
        omega
      · rwa [childSet]
    by_cases order : ws.idxOf x < ws.idxOf y
    · exact advance he xy order fresh old rule tail
    · apply advance (x := y) (y := x)
      · rw [he, Finset.insert_comm]
      · exact xy.symm
      · omega
      · simpa only [binWord_comm d y x] using fresh
      · simpa only [binWord_comm d y x] using old
      · simpa only [binWord_comm d y x] using rule
      · simpa only [binWord_comm d y x] using tail

def kwTableSize (table : (Nat × Nat × (Nat → List Nat))) : Nat := table.1

def unpackKW (dictionary fieldBits width word : Nat) : List Nat :=
  (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun i next data =>
      let slot := unpack data fieldBits i
      if slot == 0 then [] else unpack dictionary 24 (slot-1) :: next data) width) word

def packKW (width : Nat) (ws : List Nat) : Nat :=
  let packed := (List.rec (motive := fun _ => Nat → Nat) id
    (fun w _ next acc => next ((acc <<< 24) ||| w)) ws) 0
  packed <<< (24 * (width - ws.length))

def kwLookup (table : (Nat × Nat × (Nat → List Nat))) (i : Nat) : Option (List Nat) :=
  if i < kwTableSize table then some (table.2.2 i) else none

theorem kwLookupInside {table : (Nat × Nat × (Nat → List Nat))} {i : Nat} {ws : List Nat}
    (lookup : kwLookup table i = some ws) : i < kwTableSize table := by
  by_contra! h
  simp [kwLookup, Nat.not_lt.mpr h] at lookup

def kwWordsEq (a b : List Nat) : Bool :=
  (List.rec (motive := fun _ => List Nat → Bool)
    (fun ys => List.rec true (fun _ _ _ => false) ys)
    (fun x _ next ys => List.rec false (fun y tail _ => Nat.beq x y && next tail) ys) a) b

theorem kwWordsEqSpec {a b : List Nat} (h : kwWordsEq a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [kwWordsEq]
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys =>
      change (Nat.beq x y && kwWordsEq xs ys) = true at h
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      rw [Nat.beq_eq.mp head, ih tail]

def kwSearch (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) (limit lo hi : Nat) : Bool :=
  let packed := packKW entries.2.1 key
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo + hi) / 2
        let stored := packKW entries.2.1 (entries.2.2 mid)
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then next lo mid else next (mid + 1) hi
      else false) limit) lo hi

def kwFind (entries : (Nat × Nat × (Nat → List Nat))) (key : List Nat) : Bool :=
  kwSearch entries key (entries.1.log2 + 2) 0 entries.1

theorem kwSearchSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} {limit lo hi : Nat}
    (ok : kwSearch entries key limit lo hi = true) : ∃ i : Nat, kwLookup entries i = some key := by
  induction limit generalizing lo hi with
  | zero => contradiction
  | succ limit ih =>
    let mid := (lo + hi) / 2
    let stored := packKW entries.2.1 (entries.2.2 mid)
    let packed := packKW entries.2.1 key
    change (if Nat.blt lo hi then
        if Nat.beq packed stored then
          match kwLookup entries mid with
          | none => false
          | some ws => kwWordsEq key ws
        else if Nat.blt packed stored then kwSearch entries key limit lo mid
          else kwSearch entries key limit (mid + 1) hi
      else false) = true at ok
    split at ok
    · split at ok
      · split at ok
        · contradiction
        next ws entry =>
          have eq : key = ws := kwWordsEqSpec ok
          exact ⟨mid, by rwa [eq]⟩
      · split at ok <;> exact ih ok
    · contradiction

theorem kwFindSpec {entries : (Nat × Nat × (Nat → List Nat))} {key : List Nat} (ok : kwFind entries key = true) :
    ∃ i : Nat, kwLookup entries i = some key := kwSearchSpec ok

def kwReferences (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat))) (ws : List Nat) : Bool :=
  (kwFind entries ws || kwFind memo ws) ||
    maps.any (fun f => let image := imageWords f ws; kwFind entries image || kwFind memo image)

def kwHintFind (packed budget lo hi token : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next first endAt =>
      if Nat.blt first endAt then
        let mid := (first + endAt) / 2
        let entry := (packed >>> (34 * mid)) &&& ((1 <<< 34) - 1)
        let code := entry >>> 18
        if Nat.beq code token then entry &&& ((1 <<< 18) - 1)
        else if Nat.blt token code then next first mid else next (mid + 1) endAt
      else 0) budget) lo hi

def kwHintLookup (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Nat) : Bool :=
  if hint == 0 then false
  else
    let code := hint - 1
    let table := if (code / 16) % 2 == 0 then entries else memo
    match kwLookup table (code / 32) with
    | none => false
    | some stored =>
      let transform := code % 16
      if transform == 0 then kwWordsEq ws stored
      else
        match maps[transform - 1]? with
        | none => false
        | some f => kwWordsEq (imageWords f ws) stored

theorem kwHintSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Nat} (ok : kwHintLookup maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  unfold kwHintLookup at ok
  split at ok
  · contradiction
  next good =>
    let index := (hint - 1) / 32
    let table := if (hint - 1) / 16 % 2 == 0 then entries else memo
    change (match kwLookup table index with
      | none => false
      | some stored =>
        if (hint - 1) % 16 == 0 then kwWordsEq ws stored
        else match maps[(hint - 1) % 16 - 1]? with
             | none => false
             | some f => kwWordsEq (imageWords f ws) stored) = true at ok
    split at ok
    · contradiction
    next stored found =>
      have member : kwLookup entries index = some stored ∨ kwLookup memo index = some stored := by
        unfold table at found
        split at found
        · exact Or.inl found
        · exact Or.inr found
      refine ⟨stored,index,member,?_⟩
      split at ok
      · exact Or.inl (kwWordsEqSpec ok).symm
      · split at ok
        · contradiction
        next f hf =>
          exact Or.inr ⟨f,List.mem_of_getElem? hf,(kwWordsEqSpec ok).symm⟩

def kwReferenceCheck (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))) (entries memo : (Nat × Nat × (Nat → List Nat)))
    (ws : List Nat) (hint : Option Nat) : Bool :=
  match hint with
  | none => kwReferences maps entries memo ws
  | some code => kwHintLookup maps entries memo ws code

theorem kwReferenceSpec {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {entries memo : (Nat × Nat × (Nat → List Nat))}
    {ws : List Nat} {hint : Option Nat}
    (ok : kwReferenceCheck maps entries memo ws hint = true) :
    ∃ key i, (kwLookup entries i = some key ∨ kwLookup memo i = some key) ∧
      (key = ws ∨ ∃ f ∈ maps, key = imageWords f ws) := by
  cases hint with
  | some code => exact kwHintSpec ok
  | none =>
    have ref {key : List Nat} (lookup : (kwFind entries key || kwFind memo key) = true) :
        ∃ i, kwLookup entries i = some key ∨ kwLookup memo i = some key := by
      rcases Bool.or_eq_true_iff.mp lookup with he | hm
      · obtain ⟨i,hi⟩ := kwFindSpec he; exact ⟨i,Or.inl hi⟩
      · obtain ⟨i,hi⟩ := kwFindSpec hm; exact ⟨i,Or.inr hi⟩
    rcases Bool.or_eq_true_iff.mp ok with base | image
    · obtain ⟨i,hi⟩ := ref base
      exact ⟨ws,i,hi,Or.inl rfl⟩
    · obtain ⟨f,hf,hm⟩ := List.any_eq_true.mp image
      obtain ⟨i,hi⟩ := ref hm
      exact ⟨_,i,hi,Or.inr ⟨f,hf,rfl⟩⟩

noncomputable def kwColor (fuel : Nat) (ws : List Nat) : Bool :=
  if ws.length == fuel + 1 then PackedRect.fastRect ws else PackedRect.packedClass ws fuel

noncomputable def kwPruned (fuel : Nat) (ws : List Nat) : Bool :=
  ws.length > fuel + 1 || !kwColor fuel ws || !PackedRect.covR (PackedRect.orFast ws)

noncomputable def kwClosed (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (hint : Option Nat := none) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 || !PackedRect.covR (PackedRect.orFast ws) ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps entries memo ws hint || !kwColor fuel ws))

def kwSortedAfter (previous : Nat) (ws : List Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ next prior => Nat.blt prior w && next w) ws) previous

theorem kwSortedSpec {previous : Nat} {ws : List Nat} (valid : kwSortedAfter previous ws = true) :
    (previous :: ws).Pairwise (· < ·) := by
  induction ws generalizing previous with
  | nil => simp
  | cons w tail ih =>
    change (Nat.blt previous w && kwSortedAfter w tail) = true at valid
    obtain ⟨less, sorted⟩ := Bool.and_eq_true_iff.mp valid
    exact List.Pairwise.cons_cons_of_trans (Nat.blt_eq.mp less) (ih sorted)

def kwStateValid (ws : List Nat) : Bool :=
  kwSortedAfter 0 ws && (ws.all fun w => w &&& 16777215 == w)

theorem kwStateValidSpec {ws : List Nat} (valid : kwStateValid ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked 16777215 w := by
  simp only [kwStateValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Masked] at valid
  refine ⟨?_, valid.2⟩
  exact (List.pairwise_cons.mp (kwSortedSpec valid.1)).2.imp (fun h => Nat.ne_of_lt h)

noncomputable def kwAfterCover (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  ws.length > fuel + 1 ||
    (!ws.contains 4095 && (fuel == 0 || kwReferenceCheck maps next memo ws (some hint) || !kwColor fuel ws))

def kwCoverRest (ws : List Nat) (x y : Nat) : Nat :=
  List.rec 0 (fun w _ next => if w == x || w == y then next else PackedRect.rectW' w ||| next) ws

def kwCoverAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  let left := if keep.testBit 0 then PackedRect.rectW' x else 0
  let right := if keep.testBit 1 then PackedRect.rectW' y else 0
  (rest ||| PackedRect.rectW' out) ||| (left ||| right)

def kwForceWord (word : Nat) (cont : Nat → Bool) : Bool :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem kwForceWordEq (word : Nat) (cont : Nat → Bool) :
    kwForceWord word cont = cont word := by cases word <;> rfl

def kwForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => kwForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem kwForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    kwForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change kwForceWord w (fun v => kwForceWords ws (fun rest => cont (v :: rest))) = _
    rw [kwForceWordEq, ih]

def kwRetainedCount (size keep : Nat) : Nat :=
  (size + 1 - (if keep.testBit 0 then 0 else 1)) - (if keep.testBit 1 then 0 else 1)

def kwCachedRest (ws cols : List Nat) (x y : Nat) : Nat :=
  (List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
    (fun w _ more cs => List.rec 0 (fun c tail _ =>
      if Nat.beq w x || Nat.beq w y then more tail else Nat.lor c (more tail)) cs) ws) cols

theorem kwCachedRestEq (ws : List Nat) (x y : Nat) :
    kwCachedRest ws (PackedRect.mapW' ws) x y = kwCoverRest ws x y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (if Nat.beq w x || Nat.beq w y then kwCachedRest ws (PackedRect.mapW' ws) x y
      else PackedRect.rectW' w ||| kwCachedRest ws (PackedRect.mapW' ws) x y) = _
    rw [ih]
    rfl

def kwCachedAdd (rest x y out : Nat) (keep : Nat) : Nat :=
  (rest ||| out) ||| ((if keep.testBit 0 then x else 0) ||| (if keep.testBit 1 then y else 0))

theorem kwCachedAddEq {ws : List Nat} {a b : Nat} (ha : a < ws.length) (hb : b < ws.length)
    (rest out keep : Nat) :
    kwCachedAdd rest ((PackedRect.mapW' ws).getD a 0) ((PackedRect.mapW' ws).getD b 0)
      (PackedRect.rectW' out) keep = kwCoverAdd rest (ws.getD a 0) (ws.getD b 0) out keep := by
  rw [PackedRect.mapW'_eq]
  simp only [kwCachedAdd, kwCoverAdd, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.map_some,
    Option.getD_some, PackedRect.rectW'_eq]

def kwScanWords (check : Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w _ rest i => check i w && rest (i+1)) ws) start

theorem kwScanAt {check : Nat → Nat → Bool} {ws : List Nat} {start i : Nat}
    (ok : kwScanWords check ws start = true) (inside : i < ws.length) :
    check (start+i) (ws.getD i 0) = true := by
  induction ws generalizing start i with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero => exact head
    | succ i =>
      have e : start+i.succ = (start+1)+i := by omega
      rw [e]
      exact ih tail (by simpa using inside)

def kwScanPairs (check : Nat → Nat → Nat → Nat → Bool) (ws : List Nat) (start : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun w tail rest i => kwScanWords (check i w) tail (i+1) && rest (i+1)) ws) start

theorem kwScanPairAt {check : Nat → Nat → Nat → Nat → Bool} {ws : List Nat} {start a b : Nat}
    (ok : kwScanPairs check ws start = true) (lt : a < b) (inside : b < ws.length) :
    check (start+a) (ws.getD a 0) (start+b) (ws.getD b 0) = true := by
  induction ws generalizing start a b with
  | nil => simp at inside
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases b with
    | zero => omega
    | succ b =>
      have eb : start+b.succ = (start+1)+b := by omega
      rw [eb]
      cases a with
      | zero => exact kwScanAt head (by simpa using inside)
      | succ a =>
        have ea : start+a.succ = (start+1)+a := by omega
        rw [ea]
        exact ih tail (by omega) (by simpa using inside)

noncomputable def kwCheckState (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (next memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) (ws : List Nat) (hints : Nat → Nat) : Bool :=
  let n := ws.length
  kwStateValid ws && (n ≤ 64) && !ws.contains 4095 &&
    kwForceWords (PackedRect.mapW' ws) (fun columns =>
      kwScanPairs (fun a x b y =>
          kwForceWord (kwCachedRest ws columns x y) (fun rest =>
            treeBlock 0 2 (fun op =>
              let z := if op == 0 then x &&& y else x ||| y
              (z == 0 || z == 16777215 || stock.contains z || ws.contains z) ||
                kwForceWord (PackedRect.rectW' z) (fun out =>
                  treeBlock 0 4 (fun keep =>
                    (kwRetainedCount n keep > (fuel-1)+1) ||
                    !PackedRect.covR (kwCachedAdd rest (columns.getD a 0) (columns.getD b 0) out keep) ||
                    kwForceWords (kwMove fuel ws x y z keep).2.1
                      (fun child => kwAfterCover maps next memo (fuel-1) child (hints (gateToken a b op keep)))))))) ws 0)

noncomputable def kwFastStateTerm :
    {f : Bool → List Nat → List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) → (Nat × Nat × (Nat → List Nat)) → (Nat × Nat × (Nat → List Nat)) →
      Nat → List Nat → (Nat → Nat) → Bool // f = kwCheckState} := by
  refine ⟨?algorithm, ?proof⟩
  case proof =>
    delta kwCheckState treeBlock kwScanPairs kwScanWords kwCachedRest kwCachedAdd PackedRect.mapW' PackedRect.rectW' PackedRect.rectRowMask PackedRect.rectRepeat kwAfterCover kwReferenceCheck kwHintLookup
      kwMove keepWord insertWord kwWordsEq imageWords mixMove mixStep kwForceWords kwForceWord kwColor kwLookup kwTableSize packKW unpackKW
    beta_reduce
    exact rfl

noncomputable def kwFastState := kwFastStateTerm.1

theorem kwFastStateEq : kwFastState = kwCheckState := kwFastStateTerm.2

noncomputable def kwCheckNodeIn (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (here next memo : (Nat × Nat × (Nat → List Nat))) (hints : Nat → Nat → Nat) (fuel i : Nat) : Bool :=
  match kwLookup here i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwFastState dom stock maps next memo fuel known (hints i))

noncomputable def kwCheckNode (dom : Bool) (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (hints : (Nat → Nat → Nat → Nat)) (fuel i : Nat) : Bool :=
  kwCheckNodeIn dom stock maps (levels fuel) (levels (fuel-1)) (memo (fuel-1)) (hints fuel) fuel i

noncomputable def kwCheckRoots (stock : List Nat) (maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)))
    (entries memo : (Nat × Nat × (Nat → List Nat))) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) fun token =>
    kwClosed maps entries memo (rootState stock fuel token)

theorem kwLocal {stock ws : List Nat} {k fuel : Nat}
    (nd : ws.Nodup) (cap : k ≤ fuel)
    (plan : MonoPlan false 16777215 4095 stock k ws.toFinset) :
    ¬ ws.length > fuel + 1 ∧ PackedRect.covR (PackedRect.orFast ws) = true ∧ kwColor fuel ws = true := by
  obtain ⟨cover, coloring⟩ := packedValidClass nd cap plan
  have card := (liveWordSize (monoPlanLive plan)).2
  rw [List.toFinset_card_of_nodup nd] at card
  exact ⟨by omega, by simpa only [PackedRect.orFastEq] using cover,
    by simpa only [kwColor, PackedRect.fastRectEq, PackedRect.packedClassEq] using coloring⟩

noncomputable def kwCheckMemoIn (table : (Nat × Nat × (Nat → List Nat))) (fuel i : Nat) : Bool :=
  match kwLookup table i with
  | none => false
  | some ws => kwForceWords ws (fun known => kwStateValid known && kwPruned fuel known)

noncomputable def kwCheckMemo (memo : (Nat → (Nat × Nat × (Nat → List Nat)))) (fuel i : Nat) : Bool :=
  kwCheckMemoIn (memo fuel) fuel i

theorem kwMemoSound {stock : List Nat} {memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {fuel : Nat}
    (certified : treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ (i : Nat) (ws : List Nat), kwLookup (memo fuel) i = some ws → ∀ k ≤ fuel,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro i ws hm k cap plan
  have inside := kwLookupInside hm
  have checked := treeBlock_at certified (Nat.zero_le i) (by simpa using inside)
  simp only [kwCheckMemo, kwCheckMemoIn, hm, kwForceWordsEq, Bool.and_eq_true] at checked
  have ⟨card, cover, color⟩ := kwLocal (kwStateValidSpec checked.1).1 cap plan
  simp [kwPruned, card, cover, color] at checked

theorem kwClosedSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    {entries memo : (Nat × Nat × (Nat → List Nat))} {state : (Nat × List Nat × List (Nat × Nat × Nat))} {hint : Option Nat}
    (refutes : ∀ (i : Nat) (ws : List Nat), kwLookup entries i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (refuteMemo : ∀ (i : Nat) (ws : List Nat), kwLookup memo i = some ws → ∀ k ≤ state.1,
      ¬ MonoPlan false 16777215 4095 stock k ws.toFinset)
    (closed : kwClosed maps entries memo state hint = true)
    (viable : MonoViable false 16777215 4095 stock state) : False := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨nd, masked, k, cap, plan⟩ := viable
  change k ≤ fuel at cap
  obtain ⟨card, cover, color⟩ := kwLocal nd cap plan
  simp only [kwClosed, card, decide_false, cover, color, Bool.not_true, Bool.false_or,
    Bool.or_false, Bool.and_eq_true] at closed
  rcases Bool.or_eq_true_iff.mp closed.2 with hz | refs
  · have h0 : k = 0 := by rw [beq_iff_eq] at hz; omega
    subst k
    have mem : 4095 ∈ ws.toFinset := by rw [plan.1]; simp
    have absent : 4095 ∉ ws := by simpa using closed.1
    exact absent (List.mem_toFinset.mp mem)
  · obtain ⟨key,i,lookup,equiv⟩ := kwReferenceSpec refs
    have possible : MonoPlan false 16777215 4095 stock k key.toFinset := by
      rcases equiv with rfl | ⟨f,hf,rfl⟩
      · exact plan
      · rw [imageWordsSet f ws (fun w hw => (autos f hf).2 w (masked w hw))]
        exact monoImage (autos f hf).1 stockMasked (fun w hw => masked w (List.mem_toFinset.mp hw)) plan
    rcases lookup with hi | hi
    · exact refutes i key hi k cap possible
    · exact refuteMemo i key hi k cap possible

theorem kwUnionBit (ws : List Nat) (i : Nat) :
    (PackedRect.orFast ws).testBit i = true ↔ ∃ w ∈ ws, (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [PackedRect.orFast]
  | cons w ws ih =>
    change (PackedRect.rectW' w ||| PackedRect.orFast ws).testBit i = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨v,hv,ht⟩)
      · exact ⟨w, Or.inl rfl, h⟩
      · exact ⟨v, Or.inr hv, ht⟩
    · rintro ⟨v,rfl | hv, ht⟩
      · exact Or.inl ht
      · exact Or.inr ⟨v,hv,ht⟩

theorem kwRestBit (ws : List Nat) (x y : Nat) (i : Nat) :
    (kwCoverRest ws x y).testBit i = true ↔
      ∃ w ∈ ws, w ≠ x ∧ w ≠ y ∧ (PackedRect.rectW' w).testBit i = true := by
  induction ws with
  | nil => simp [kwCoverRest]
  | cons w ws ih =>
    change (if w == x || w == y then kwCoverRest ws x y
        else PackedRect.rectW' w ||| kwCoverRest ws x y).testBit i = true ↔ _
    by_cases hx : w = x <;> by_cases hy : w = y <;>
      simp only [hx, hy, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true, or_true, true_or,
        or_false, false_or, ↓reduceIte, Nat.testBit_or, ih, List.mem_cons]
    all_goals grind

theorem kwCoverChild {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (nd : ws.Nodup) (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwCoverAdd (kwCoverRest ws x y) x y w keep =
      PackedRect.orFast (kwMove fuel ws x y w keep).2.1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  unfold kwMove
  simp only [kwCoverAdd, kwUnionBit, insertWordMem, Bool.or_eq_true, Nat.testBit_or, kwRestBit]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, keepWord, Bool.false_eq_true, ite_true, ite_false, Nat.zero_testBit,
      or_false, false_or, nd.mem_erase_iff, (nd.erase x).mem_erase_iff] <;> grind

theorem insertWordLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change (if w ≤ x then w :: x :: xs else x :: insertWord w xs).length = _
    split <;> simp [ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem kwChildLength {ws : List Nat} {x y w : Nat} {keep fuel : Nat}
    (xy : x ≠ y) (hx : x ∈ ws) (hy : y ∈ ws) :
    kwRetainedCount ws.length keep = (kwMove fuel ws x y w keep).2.1.length := by
  have hy' : y ∈ ws.erase x := (List.mem_erase_of_ne xy.symm).mpr hy
  have lb : 0 < (ws.erase x).length := List.length_pos_of_mem hy'
  rw [List.length_erase_of_mem hx] at lb
  change (ws.length + 1 - (if keep.testBit 0 then 0 else 1)) -
    (if keep.testBit 1 then 0 else 1) =
      (insertWord w (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws))).length
  simp only [insertWordLength]
  cases left : keep.testBit 0 <;> cases right : keep.testBit 1 <;>
    simp only [left, right, Bool.false_eq_true, ite_true, ite_false, keepWord,
      List.length_erase_of_mem hx, List.length_erase_of_mem hy, List.length_erase_of_mem hy',
      Nat.sub_zero] <;> omega

theorem kwChildFrontier {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {next memo : (Nat × Nat × (Nat → List Nat))} {hints : Nat → Nat} {fuel a b op keep : Nat} {ws : List Nat} {child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (checked : kwCheckState false stock maps next memo fuel ws hints = true)
    (ab : a < b) (hb : b < ws.length) (hop : op < 2) (hk : keep < 4)
    (out : Nat) (outEq : out = if op == 0 then ws.getD a 0 &&& ws.getD b 0 else ws.getD a 0 ||| ws.getD b 0)
    (proper : properWord 16777215 out) (fresh : out ∉ ws) (new : out ∉ stock)
    (childFuel : child.1 = fuel - 1)
    (childWords : child.2.1 = (kwMove fuel ws (ws.getD a 0) (ws.getD b 0) out keep).2.1) :
    kwClosed maps next memo child (some (hints (gateToken a b op keep))) = true := by
  simp only [kwCheckState, kwForceWordsEq, Bool.and_eq_true, decide_eq_true_eq] at checked
  have nd := (kwStateValidSpec checked.1.1.1).1
  have pair := kwScanPairAt checked.2 ab hb
  have hv := pair
  simp only [Nat.zero_add] at hv
  rw [kwForceWordEq] at hv
  have opv := treeBlock_at hv (i := op) (Nat.zero_le _) (by omega)
  let x := ws.getD a 0
  let y := ws.getD b 0
  have hx : x ∈ ws := by
    simpa [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]
      using List.getElem_mem (l := ws) (show a < ws.length by omega)
  have hy : y ∈ ws := by
    simpa [y, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb] using List.getElem_mem (l := ws) hb
  have xy : x ≠ y := by
    intro e
    simp [x,y,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,List.getElem?_eq_getElem (show a < ws.length by omega)] at e
    exact (Nat.ne_of_lt ab) (nd.getElem_inj_iff.mp e)
  rw [← outEq, kwForceWordEq] at opv
  have ok := treeBlock_at (by
    simpa [proper.1, proper.2, fresh, new] using opv) (i := keep) (Nat.zero_le _) (by simpa using hk)
  have addEq (rest w keep : Nat) := kwCachedAddEq (Nat.lt_trans ab hb) hb rest w keep
  simp only [List.getD_eq_getElem?_getD] at addEq
  rw [kwCachedRestEq, addEq] at ok
  change (decide (kwRetainedCount ws.length keep > (fuel-1)+1) ||
    !PackedRect.covR (kwCoverAdd (kwCoverRest ws x y) x y out keep) ||
    kwAfterCover maps next memo (fuel-1) (kwMove fuel ws x y out keep).2.1
      (hints (gateToken a b op keep))) = true at ok
  rw [kwChildLength (w := out) (fuel := fuel) xy hx hy,
    kwCoverChild (fuel := fuel) nd xy hx hy, ← childWords] at ok
  rcases Bool.or_eq_true_iff.mp ok with quick | rest
  · rcases Bool.or_eq_true_iff.mp quick with card | cut
    · rcases child with ⟨f,words,history⟩
      have cap : f = fuel - 1 := childFuel
      subst f
      unfold kwClosed
      exact Bool.or_eq_true_iff.mpr (Or.inl (Bool.or_eq_true_iff.mpr (Or.inl card)))
    · rcases child with ⟨f,words,history⟩
      simp [kwClosed, cut]
  · rcases child with ⟨f,words,history⟩
    change f = fuel - 1 at childFuel
    change words = _ at childWords
    change kwAfterCover maps next memo (fuel-1) words (hints (gateToken a b op keep)) = true at rest
    unfold kwAfterCover at rest
    rcases Bool.or_eq_true_iff.mp rest with tooMany | closed
    · simp [kwClosed, childFuel, tooMany]
    · unfold kwClosed
      rw [childFuel]
      exact Bool.or_eq_true_iff.mpr (Or.inr closed)

theorem kwLevelSound {stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))}
    {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)} {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    ∀ fuel ≤ budget, ∀ (i : Nat) (ws : List Nat), kwLookup (levels fuel) i = some ws →
      ∀ k ≤ fuel, ¬ MonoPlan false 16777215 4095 stock k ws.toFinset := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ih =>
    intro bf i ws fromLevel k cap plan
    have inside := kwLookupInside fromLevel
    have checked := treeBlock_at (certified fuel bf) (Nat.zero_le i) (by simpa using inside)
    have ok : kwCheckState false stock maps (levels (fuel-1)) (memo (fuel-1)) fuel ws (hints fuel i) = true := by
      simpa only [kwCheckNode, kwCheckNodeIn, kwFastStateEq, kwForceWordsEq, fromLevel] using checked
    have components := ok
    simp only [kwCheckState, Bool.and_eq_true, decide_eq_true_eq] at components
    obtain ⟨nd, masked⟩ := kwStateValidSpec components.1.1.1
    have width := components.1.1.2
    have absent : 4095 ∉ ws := by simpa using components.1.2
    have v : MonoViable false 16777215 4095 stock (fuel, ws, []) := ⟨nd,masked,k,cap,plan⟩
    have fuelPos : 0 < fuel := by
      by_contra! empty
      have kz : k = 0 := by omega
      subst k
      exact absent (List.mem_toFinset.mp (by rw [plan.1]; simp))
    rcases monoProgress width v with hit | ⟨a,b,op,keep,child,ab,hb,hop,hk,eval,allow,hproper,hfresh,hnew,childWords,childFuel,childOK⟩
    · exact absent hit
    have childClosed := kwChildFrontier ok ab hb hop hk _ rfl hproper hfresh hnew childFuel childWords
    apply kwClosedSound autos stockMasked _ _ childClosed childOK
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact ih (fuel-1) (by omega) (by omega) j ys found k' bound
    · intro j ys found k' bound
      change child.1 = fuel - 1 at childFuel
      rw [childFuel] at bound
      exact kwMemoSound (certMemo (fuel-1) (by omega)) j ys found k' bound

theorem lowerKW {roots stock : List Nat} {maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24))} {levels memo : (Nat → (Nat × Nat × (Nat → List Nat)))} {hints : (Nat → Nat → Nat → Nat)}
    {budget : Nat}
    (autos : ∀ f ∈ maps, KWAuto 4095 stock f)
    (stockMasked : ∀ w ∈ stock, Masked 16777215 w)
    (rootMasked : ∀ w ∈ roots, Masked 16777215 w)
    (stockNd : stock.Nodup) (stockSub : ∀ w ∈ stock, w ∈ roots)
    (cover : ∀ w ∈ roots, properWord 16777215 w → w ∈ stock)
    (rootCheck : kwCheckRoots stock maps (levels budget) (memo budget) budget = true)
    (certified : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (levels fuel))
      (kwCheckNode false stock maps levels memo hints fuel) = true)
    (certMemo : ∀ fuel ≤ budget, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true) :
    MonoLower 16777215 roots 4095 (budget + 1) := by
  intro values build hit
  by_contra! short
  obtain ⟨k,S,hk,plan,sub⟩ := extractMonoPlan stockSub rootMasked (monoAdmissible build) hit
    (by unfold properWord; decide : properWord 16777215 4095)
  have stockCovers : S ⊆ stock.toFinset := by
    intro w hw
    exact List.mem_toFinset.mpr (cover w (sub w hw) (liveWordProper (monoPlanLive plan) w hw))
  obtain ⟨token, ht, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr stockCovers] at eq
  have ok := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using ht)
  apply kwClosedSound (state := rootState stock budget token) (memo := memo budget) autos stockMasked
    (kwLevelSound autos stockMasked certified certMemo budget (Nat.le_refl _))
    (kwMemoSound (certMemo budget (Nat.le_refl _))) ok
  have sublist := rootWordSublist stock token
  refine ⟨sublist.nodup stockNd, fun w hw => stockMasked w (sublist.subset hw), k, ?_, ?_⟩
  · change k ≤ budget
    omega
  · change MonoPlan false 16777215 4095 stock k (rootWords stock token).toFinset
    rwa [eq]

theorem monoBuildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : MonoBuilds mask small values) :
    MonoBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨a,b,ha,hb,g⟩ := build.1
    refine ⟨⟨a,b,availableWeaken supply ha,availableWeaken supply hb,g⟩, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

def repGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | _ => 0

def repStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [repGateVal bank g]

theorem repGetDBit {rows : Nat} (bank : List (BitVec rows)) (i k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem repAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem repOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem repGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (repGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repAndBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k
  · simp only [repGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, repOrBit, List.map_map]
    congr 1; apply List.map_congr_left; intro k _; exact repGetDBit bank i.val k

theorem repFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl repStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (repStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [repStep, List.map_append, List.map_cons, List.map_nil,
        repGateBit bank i g (hmon g List.mem_cons_self).1]
    rw [ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg')), hstep]

theorem repMonoOfAv {mask : Nat} {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : MonoGate mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem repGateMono {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    MonoGate (fullMask rows) (bank.map BitVec.toNat) (repGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [repGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact repMonoOfAv (by simpa [repGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact repMonoOfAv (by simpa [repGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [repGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

theorem repMonoBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hmon : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ MonoBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl repStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := repGateVal bank g
    have hg := hmon g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (repStep bank g) (fun g' hg' => hmon g' (List.mem_cons_of_mem _ hg'))
    have eq : (repStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [repStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨repGateMono bank g hg.1 hg.2, monoBuildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

theorem repLowerOnRows {n m q : Nat} (rows : Fin q → Fin n × Fin m)
    (raw : List (BitVec q)) (goal : BitVec q) (minimum : Nat)
    (A : Fin n → Fin m → Bool)
    (inputs : ∀ i : Fin q, raw.map (fun w => w.getLsbD i.val) =
      PEqualNP.Represents.oneEach (rows i).1 (rows i).2)
    (output : ∀ i : Fin q, goal.getLsbD i.val = A (rows i).1 (rows i).2)
    (lower : MonoLower (fullMask q) (raw.map BitVec.toNat) goal.toNat minimum)
    (k : Nat) (h : PEqualNP.Represents.RepSizeAtMost A k) : minimum ≤ k := by
  obtain ⟨C, monotone, size, represents⟩ := h
  obtain ⟨values, length, builds, subset⟩ := repMonoBuilds raw C.gates monotone
  let bank := C.gates.foldl repStep raw
  have equal : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let i : Fin q := ⟨j, hj⟩
    have hbits := repFoldBits raw i C.gates monotone
    have eval : (C.wires (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false =
        A (rows i).1 (rows i).2 := represents _ _
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun l => w.getD l false)])
      (PEqualNP.Represents.oneEach (rows i).1 (rows i).2)).getD C.output false = _ at eval
    rw [← inputs i, ← hbits] at eval
    change (bank.getD C.output 0).getLsbD i.val = goal.getLsbD i.val
    rw [output i, ← eval, ← repGetDBit]
  have available : AvailableWord (fullMask q) (values ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← equal, List.getD_eq_getElem?_getD]
    cases member : bank[C.output]? with
    | none => exact Or.inl rfl
    | some w => exact Or.inr (Or.inr (subset w (List.mem_of_getElem? member)))
  have bound := lower values builds available
  have gateCount : C.gates.length ≤ k := size
  omega


end PEqualNP.Outside.V_meta_124578__k15

namespace PEqualNP.Outside.V_meta_124578__k15.Probe
open PEqualNP.Outside.V_meta_124578__k15


def stock : List Nat := [33409,148994,533572,589864,1085444,2117656,4521986,6302080,8650833,9570592]

def bank : List Nat := [1085444,6302080,589864,8650833,148994,0,533572,9570592,33409,2117656,4521986,0]

abbrev c0 : Nat := 8650833
abbrev c1 : Nat := 33409
abbrev c2 : Nat := 148994
abbrev c3 : Nat := 6302080
abbrev c4 : Nat := 4521986
abbrev c5 : Nat := 9570592
abbrev c6 : Nat := 599148
abbrev c7 : Nat := 2117656
abbrev c8 : Nat := 1085444
abbrev c9 : Nat := 533572
abbrev c10 : Nat := 2250266
abbrev c11 : Nat := 6893036
abbrev c12 : Nat := 589864
abbrev c13 : Nat := 9832817
abbrev c14 : Nat := 1086085
abbrev c15 : Nat := 632557
abbrev c16 : Nat := 5055598
abbrev c17 : Nat := 3199004
abbrev c18 : Nat := 2151065
abbrev c19 : Nat := 9249917
abbrev c20 : Nat := 12910675
abbrev c21 : Nat := 3199645
abbrev c22 : Nat := 9607460
abbrev c23 : Nat := 6322584
abbrev c24 : Nat := 9604001
abbrev c25 : Nat := 8684241
abbrev c26 : Nat := 4555395
abbrev c27 : Nat := 9736277
abbrev c28 : Nat := 623273
abbrev c29 : Nat := 13444223
abbrev c30 : Nat := 5055558
abbrev c31 : Nat := 9869685
abbrev c32 : Nat := 2716796
abbrev c33 : Nat := 9736917
abbrev c34 : Nat := 9608101
abbrev c35 : Nat := 1234438
abbrev c36 : Nat := 9588514
abbrev c37 : Nat := 6913532
abbrev c38 : Nat := 3331614
abbrev c39 : Nat := 1685229
abbrev c40 : Nat := 9850739
abbrev c41 : Nat := 6847964
abbrev c42 : Nat := 6455194
abbrev c43 : Nat := 5608071

def item8 {α : Type} (i : Nat) (a b c d e f g h : α) : α :=
  if i.testBit 2 then
    if i.testBit 1 then (if i.testBit 0 then h else g) else (if i.testBit 0 then f else e)
  else
    if i.testBit 1 then (if i.testBit 0 then d else c) else (if i.testBit 0 then b else a)

def read5 (i : Nat) : List Nat := (item8 i ([c1,c2,c21,c11,c13,c29]) ([c1,c14,c10,c11,c13,c29]) ([c15,c14,c10,c11,c13,c20]) ([]) ([]) ([]) ([]) ([]))

def table5 : Nat × Nat × (Nat → List Nat) := (3,6,read5)

def read6 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c6,c21,c3,c13,c29]) ([c1,c2,c6,c21,c11,c13,c20]) ([c1,c2,c8,c18,c11,c13,c29]) ([c1,c2,c14,c7,c11,c13,c29]) ([c1,c2,c18,c4,c11,c19,c31]) ([c1,c2,c18,c16,c11,c0,c31]) ([c1,c2,c18,c11,c0,c22,c29]) ([c1,c2,c17,c11,c13,c29]))) ((item8 i ([c1,c2,c21,c4,c11,c19,c13]) ([c1,c2,c21,c16,c11,c0,c13]) ([c1,c2,c21,c11,c0,c5,c29]) ([c1,c6,c14,c10,c3,c13,c29]) ([c1,c6,c14,c10,c11,c13,c20]) ([c1,c15,c8,c10,c11,c13,c20]) ([c1,c15,c10,c11,c0,c22,c20]) ([c1,c8,c10,c11,c13,c29]))) ((item8 i ([c1,c14,c10,c4,c11,c19,c13]) ([c1,c14,c10,c16,c11,c0,c13]) ([c1,c14,c10,c11,c0,c5,c29]) ([c1,c10,c16,c11,c0,c25,c22]) ([c1,c10,c11,c0,c22,c29]) ([c2,c15,c14,c7,c11,c13,c20]) ([c2,c15,c21,c4,c37,c0,c5]) ([c2,c14,c21,c4,c11,c19,c13]))) ((item8 i ([c2,c14,c21,c16,c11,c0,c13]) ([c2,c14,c21,c11,c0,c5,c29]) ([c2,c18,c16,c11,c0,c25,c22]) ([c2,c21,c16,c11,c0,c25,c5]) ([c2,c21,c16,c11,c0,c5,c33]) ([c6,c15,c14,c10,c3,c13,c20]) ([c15,c14,c10,c4,c11,c0,c13]) ([c15,c14,c10,c4,c37,c0,c5]))) ((item8 i ([c15,c14,c10,c11,c0,c5,c20]) ([c15,c10,c21,c4,c11,c0,c5]) ([c15,c10,c4,c3,c25,c19,c22]) ([c14,c10,c16,c11,c0,c25,c5]) ([]) ([]) ([]) ([]))) ([]) ([]) ([]))

def table6 : Nat × Nat × (Nat → List Nat) := (36,7,read6)

def read7B0 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c6,c15,c17,c3,c13,c20]) ([c1,c2,c6,c8,c18,c3,c13,c29]) ([c1,c2,c6,c8,c18,c11,c13,c20]) ([c1,c2,c6,c14,c7,c3,c13,c29]) ([c1,c2,c6,c14,c7,c11,c13,c20]) ([c1,c2,c6,c18,c4,c3,c19,c31]) ([c1,c2,c6,c18,c4,c11,c0,c31]) ([c1,c2,c6,c18,c4,c11,c13,c31]))) ((item8 i ([c1,c2,c6,c18,c16,c3,c0,c31]) ([c1,c2,c6,c18,c16,c3,c13,c31]) ([c1,c2,c6,c18,c3,c0,c22,c29]) ([c1,c2,c6,c18,c11,c0,c22,c20]) ([c1,c2,c6,c17,c4,c37,c0,c24]) ([c1,c2,c6,c17,c16,c23,c0,c24]) ([c1,c2,c6,c17,c3,c13,c29]) ([c1,c2,c6,c17,c11,c13,c20]))) ((item8 i ([c1,c2,c6,c21,c4,c3,c19,c13]) ([c1,c2,c6,c21,c4,c11,c0,c13]) ([c1,c2,c6,c21,c4,c37,c0,c5]) ([c1,c2,c6,c21,c16,c3,c0,c13]) ([c1,c2,c6,c21,c16,c23,c0,c5]) ([c1,c2,c6,c21,c3,c0,c5,c29]) ([c1,c2,c6,c21,c3,c13,c20]) ([c1,c2,c6,c21,c11,c0,c5,c20]))) ((item8 i ([c1,c2,c15,c8,c7,c11,c13,c20]) ([c1,c2,c15,c7,c4,c3,c19,c31]) ([c1,c2,c15,c7,c4,c11,c0,c31]) ([c1,c2,c15,c7,c4,c11,c13,c31]) ([c1,c2,c15,c7,c11,c0,c22,c20]) ([c1,c2,c15,c17,c4,c3,c19,c13]) ([c1,c2,c15,c17,c4,c37,c0,c5]) ([c1,c2,c8,c7,c11,c13,c29]))) ((item8 i ([c1,c2,c8,c18,c4,c11,c19,c13]) ([c1,c2,c8,c18,c16,c11,c0,c13]) ([c1,c2,c8,c18,c11,c0,c5,c29]) ([c1,c2,c14,c7,c4,c11,c19,c13]) ([c1,c2,c14,c7,c16,c11,c0,c13]) ([c1,c2,c14,c7,c11,c0,c5,c29]) ([c1,c2,c7,c4,c11,c0,c19,c34]) ([c1,c2,c7,c4,c11,c25,c19,c22]))) ((item8 i ([c1,c2,c7,c4,c11,c19,c5,c33]) ([c1,c2,c7,c4,c11,c19,c24,c27]) ([c1,c2,c7,c4,c11,c19,c31]) ([c1,c2,c7,c16,c11,c0,c25,c22]) ([c1,c2,c7,c16,c11,c0,c5,c33]) ([c1,c2,c7,c16,c11,c0,c24,c27]) ([c1,c2,c7,c16,c11,c0,c34]) ([c1,c2,c7,c16,c11,c0,c31]))) ((item8 i ([c1,c2,c7,c11,c0,c22,c29]) ([c1,c2,c18,c4,c11,c0,c19,c22]) ([c1,c2,c18,c4,c11,c19,c5,c27]) ([c1,c2,c18,c16,c11,c0,c5,c27]) ([c1,c2,c18,c16,c11,c0,c22]) ([c1,c2,c32,c17,c16,c3,c0,c24]) ([c1,c2,c32,c21,c16,c3,c0,c5]) ([c1,c2,c17,c4,c11,c0,c19,c24]))) ((item8 i ([c1,c2,c17,c4,c11,c25,c19,c5]) ([c1,c2,c17,c4,c11,c19,c13]) ([c1,c2,c17,c16,c11,c0,c25,c5]) ([c1,c2,c17,c16,c11,c0,c24]) ([c1,c2,c17,c16,c11,c0,c13]) ([c1,c2,c17,c11,c0,c5,c29]) ([c1,c2,c21,c4,c11,c0,c19,c5]) ([c1,c2,c21,c16,c11,c0,c5]))))

def read7B8 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c6,c15,c8,c10,c3,c13,c20]) ([c1,c6,c15,c10,c3,c0,c22,c20]) ([c1,c6,c8,c10,c4,c37,c0,c24]) ([c1,c6,c8,c10,c16,c23,c0,c24]) ([c1,c6,c8,c10,c3,c13,c29]) ([c1,c6,c8,c10,c11,c13,c20]) ([c1,c6,c14,c10,c4,c3,c19,c13]) ([c1,c6,c14,c10,c4,c11,c0,c13]))) ((item8 i ([c1,c6,c14,c10,c4,c37,c0,c5]) ([c1,c6,c14,c10,c16,c3,c0,c13]) ([c1,c6,c14,c10,c16,c23,c0,c5]) ([c1,c6,c14,c10,c3,c0,c5,c29]) ([c1,c6,c14,c10,c3,c13,c20]) ([c1,c6,c14,c10,c11,c0,c5,c20]) ([c1,c6,c10,c17,c4,c11,c0,c24]) ([c1,c6,c10,c17,c16,c3,c0,c24]))) ((item8 i ([c1,c6,c10,c21,c4,c11,c0,c5]) ([c1,c6,c10,c21,c16,c3,c0,c5]) ([c1,c6,c10,c4,c3,c25,c19,c22]) ([c1,c6,c10,c4,c11,c0,c25,c22]) ([c1,c6,c10,c26,c3,c0,c19,c22]) ([c1,c6,c10,c26,c11,c0,c22]) ([c1,c6,c10,c16,c3,c0,c25,c22]) ([c1,c6,c10,5089007,c3,c0,c22]))) ((item8 i ([c1,c6,c10,c3,c0,c22,c29]) ([c1,c6,c10,c11,c0,c22,c20]) ([c1,c15,c8,c10,c4,c11,c0,c13]) ([c1,c15,c8,c10,c4,c37,c0,c5]) ([c1,c15,c8,c10,c11,c0,c5,c20]) ([c1,c15,c7,c10,c4,c11,c0,c22]) ([c1,c15,c10,c17,c4,c11,c0,c5]) ([c1,c15,c10,c38,c4,c11,c0,c5]))) ((item8 i ([c1,c15,c10,c38,c16,c3,c0,c5]) ([c1,c15,c10,c4,c3,c0,c19,c22]) ([c1,c15,c10,c4,c11,c0,c22]) ([c1,c8,c10,c32,c16,c3,c0,c24]) ([c1,c8,c10,c4,c11,c19,c13]) ([c1,c8,c10,c16,c11,c0,c25,c5]) ([c1,c8,c10,c16,c11,c0,c13]) ([c1,c8,c10,c11,c0,c5,c29]))) ((item8 i ([c1,c14,c10,c32,c16,c3,c0,c5]) ([c1,c14,c10,c4,c11,c0,c19,c5]) ([c1,c14,c10,c16,c11,c0,c5]) ([c1,c10,c4,c11,c0,c19,c22]) ([c1,c10,c16,c11,c0,c22]) ([c2,c6,c15,c14,c7,c3,c13,c20]) ([c2,c6,c15,c17,c4,c23,c0,c24]) ([c2,c6,c15,c21,c4,c23,c0,c5]))) ((item8 i ([c2,c6,c14,c21,c4,c3,c19,c13]) ([c2,c6,c14,c21,c4,c11,c0,c13]) ([c2,c6,c14,c21,c16,c3,c0,c13]) ([c2,c6,c14,c21,c3,c0,c5,c29]) ([c2,c6,c14,c21,c11,c0,c5,c20]) ([c2,c6,c7,c26,c11,c0,c24,c27]) ([c2,c6,c7,c26,c11,c0,c34]) ([c2,c6,c7,c43,c11,c0,c34]))) ((item8 i ([c2,c6,c18,c4,c11,c0,c25,c22]) ([c2,c6,c18,c16,c3,c0,c25,c22]) ([c2,c6,c17,c26,c11,c0,c24]) ([c2,c6,c21,c4,c11,c0,c25,c5]) ([c2,c6,c21,c4,c11,c0,c5,c33]) ([c2,c6,c21,c16,c3,c0,c25,c5]) ([c2,c6,c21,c16,c3,c0,c5,c33]) ([c2,c28,c15,c8,c4,c23,c41,c13]))))

def read7B16 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c2,c28,c8,c30,c23,c41,c13]) ([c2,c15,c8,c18,c4,c37,c0,c5]) ([c2,c15,c14,c7,c4,c3,c19,c13]) ([c2,c15,c14,c7,c4,c11,c0,c13]) ([c2,c15,c14,c7,c4,c37,c0,c5]) ([c2,c15,c14,c7,c11,c0,c5,c20]) ([c2,c15,c7,c18,c4,c11,c0,c22]) ([c2,c15,c7,c21,c4,c11,c0,c5]))) ((item8 i ([c2,c15,c7,c4,c3,c25,c19,c22]) ([c2,c15,c7,c4,c3,c19,c5,c33]) ([c2,c15,c7,c16,c3,c0,c34]) ([c2,c15,c18,c17,c4,c11,c0,c5]) ([c2,c15,c18,c21,c4,c11,c0,c5]) ([c2,c15,c18,c4,c11,c0,c22]) ([c2,c15,c32,c21,c4,c3,c0,c5]) ([c2,c15,c17,c21,c4,c11,c0,c5]))) ((item8 i ([c2,c15,c17,c4,c3,c25,c19,c5]) ([c2,c15,c21,c4,c11,c0,c5]) ([c2,c8,c18,c16,c11,c0,c25,c5]) ([c2,c14,c39,c7,c4,c3,c19,c13]) ([c2,c14,c7,c4,c11,c0,c19,c34]) ([c2,c14,c7,c4,c11,c25,c19,c5]) ([c2,c14,c7,c4,c11,c19,c5,c33]) ([c2,c14,c7,c4,c11,c19,c13]))) ((item8 i ([c2,c14,c7,c16,c11,c0,c25,c5]) ([c2,c14,c7,c16,c11,c0,c5,c33]) ([c2,c14,c7,c16,c11,c0,c34]) ([c2,c14,c7,c16,c11,c0,c13]) ([c2,c14,c7,c11,c0,c5,c29]) ([c2,c14,c21,c4,c11,c0,c19,c5]) ([c2,c14,c21,c16,c11,c0,c5]) ([c2,c39,c7,c21,c4,c11,c0,c5]))) ((item8 i ([c2,c39,c7,c4,c3,c19,c5,c33]) ([c2,c39,c21,c4,c11,c0,c5]) ([c9,c28,c8,c4,c23,c42,c13,c40]) ([c9,c28,c35,c4,c23,c42,c13]) ([c6,c15,c8,c10,c4,c23,c0,c24]) ([c6,c15,c14,c10,c4,c3,c0,c13]) ([c6,c15,c14,c10,c4,c23,c0,c5]) ([c6,c15,c14,c10,c3,c0,c5,c20]))) ((item8 i ([c6,c15,c10,c17,c4,c3,c0,c24]) ([c6,c15,c10,c21,c4,c3,c0,c5]) ([c6,c15,c10,c4,c3,c0,c25,c22]) ([c6,c14,c10,c4,c11,c0,c25,c5]) ([c6,c14,c10,c26,c3,c0,c19,c5]) ([c6,c14,c10,c26,c11,c0,c5]) ([c6,c14,c10,c16,c3,c0,c25,c5]) ([c15,c8,c18,c10,c4,c11,c0,c5]))) ((item8 i ([c15,c8,c10,c4,c3,c25,c19,c5]) ([c15,c14,c7,c10,c4,c11,c0,c5]) ([c15,c14,c10,c32,c4,c3,c0,c5]) ([c15,c14,c10,c4,c11,c0,c5]) ([]) ([]) ([]) ([]))) ([]))

def read7 (i : Nat) : List Nat := (item8 (i >>> 6) (read7B0 i) (read7B8 i) (read7B16 i) ([]) ([]) ([]) ([]) ([]))

def table7 : Nat × Nat × (Nat → List Nat) := (180,8,read7)

def read8B0 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c9,c12,c21,c3,c13,c20]) ([c1,c2,c12,c8,c30,c23,c41,c13]) ([c1,c2,c12,c7,c30,c3,c0,9570660]) ([c1,c2,c12,2117724,c30,c3,c0,c5]) ([c1,c2,c6,c15,c8,c7,c3,c13,c20]) ([c1,c2,c6,c15,c7,c4,c3,c0,c31]) ([c1,c2,c6,c15,c7,c4,c3,c13,c31]) ([c1,c2,c6,c15,c7,c3,c0,c22,c20]))) ((item8 i ([c1,c2,c6,c15,c17,c4,c3,c0,c13]) ([c1,c2,c6,c15,c17,c4,c23,c0,c5]) ([c1,c2,c6,c15,c17,c3,c0,c5,c20]) ([c1,c2,c6,c8,c7,c4,c37,c0,c24]) ([c1,c2,c6,c8,c7,c16,c23,c0,c24]) ([c1,c2,c6,c8,c7,c3,c13,c29]) ([c1,c2,c6,c8,c7,c11,c13,c20]) ([c1,c2,c6,c8,c18,c4,c3,c19,c13]))) ((item8 i ([c1,c2,c6,c8,c18,c4,c11,c0,c13]) ([c1,c2,c6,c8,c18,c4,c11,c13]) ([c1,c2,c6,c8,c18,c4,c37,c0,c5]) ([c1,c2,c6,c8,c18,c16,c3,c0,c13]) ([c1,c2,c6,c8,c18,c16,c3,c13]) ([c1,c2,c6,c8,c18,c16,c23,c0,c5]) ([c1,c2,c6,c8,c18,c3,c0,c5,c29]) ([c1,c2,c6,c8,c18,c3,c13,c20]))) ((item8 i ([c1,c2,c6,c8,c18,c11,c0,c5,c20]) ([c1,c2,c6,c14,c7,c4,c3,c19,c13]) ([c1,c2,c6,c14,c7,c4,c11,c0,c13]) ([c1,c2,c6,c14,c7,c4,c11,c13]) ([c1,c2,c6,c14,c7,c4,c37,c0,c5]) ([c1,c2,c6,c14,c7,c16,c3,c0,c13]) ([c1,c2,c6,c14,c7,c16,c3,c13]) ([c1,c2,c6,c14,c7,c16,c23,c0,c5]))) ((item8 i ([c1,c2,c6,c14,c7,c3,c0,c5,c29]) ([c1,c2,c6,c14,c7,c3,c13,c20]) ([c1,c2,c6,c14,c7,c11,c0,c5,c20]) ([c1,c2,c6,c7,c18,c4,c11,c0,c22]) ([c1,c2,c6,c7,c18,c16,c3,c0,c22]) ([c1,c2,c6,c7,c17,c4,c11,c0,c24]) ([c1,c2,c6,c7,c17,c16,c3,c0,c24]) ([c1,c2,c6,c7,c21,c4,c11,c0,c5]))) ((item8 i ([c1,c2,c6,c7,c21,c16,c3,c0,c5]) ([c1,c2,c6,c7,c4,c3,c0,c19,c34]) ([c1,c2,c6,c7,c4,c3,c25,c19,c22]) ([c1,c2,c6,c7,c4,c3,c19,c5,c33]) ([c1,c2,c6,c7,c4,c3,c19,c24,c27]) ([c1,c2,c6,c7,c4,c3,c19,c31]) ([c1,c2,c6,c7,c4,c11,c0,c25,c22]) ([c1,c2,c6,c7,c4,c11,c0,c5,c33]))) ((item8 i ([c1,c2,c6,c7,c4,c11,c0,c24,c27]) ([c1,c2,c6,c7,c4,c11,c0,c34]) ([c1,c2,c6,c7,c4,c11,c0,c31]) ([c1,c2,c6,c7,c4,c11,c13,c31]) ([c1,c2,c6,c7,c26,c3,c0,c19,c22]) ([c1,c2,c6,c7,c26,c3,c19,c5,c27]) ([c1,c2,c6,c7,c26,c3,c13,c31]) ([c1,c2,c6,c7,c26,c11,c0,c5,c27]))) ((item8 i ([c1,c2,c6,c7,c26,c11,c0,c22]) ([c1,c2,c6,c7,c16,c3,c0,c25,c22]) ([c1,c2,c6,c7,c16,c3,c0,c5,c33]) ([c1,c2,c6,c7,c16,c3,c0,c24,c27]) ([c1,c2,c6,c7,c16,c3,c0,c34]) ([c1,c2,c6,c7,c16,c3,c0,c31]) ([c1,c2,c6,c7,c16,c3,c13,c31]) ([c1,c2,c6,c7,5089007,c3,c0,c5,c27]))))

def read8B8 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c6,c7,5089007,c3,c0,c22]) ([c1,c2,c6,c7,c3,c0,c22,c29]) ([c1,c2,c6,c7,c11,c0,c22,c20]) ([c1,c2,c6,c18,c17,c4,c11,c0,c5]) ([c1,c2,c6,c18,c17,c16,c3,c0,c5]) ([c1,c2,c6,c18,c21,c4,c11,c0,c5]) ([c1,c2,c6,c18,c21,c16,c3,c0,c5]) ([c1,c2,c6,c18,c4,c3,c0,c19,c22]))) ((item8 i ([c1,c2,c6,c18,c4,c3,c0,c31]) ([c1,c2,c6,c18,c4,c3,c19,c5,c27]) ([c1,c2,c6,c18,c4,c3,c13,c31]) ([c1,c2,c6,c18,c4,c11,c0,c5,c27]) ([c1,c2,c6,c18,c4,c11,c0,c22]) ([c1,c2,c6,c18,c16,c3,c0,c5,c27]) ([c1,c2,c6,c18,c16,c3,c0,c22]) ([c1,c2,c6,c18,c3,c0,c22,c20]))) ((item8 i ([c1,c2,c6,c32,c17,c4,c3,c0,c24]) ([c1,c2,c6,c32,c17,c26,c3,c0,c5]) ([c1,c2,c6,c32,c21,c4,c3,c0,c5]) ([c1,c2,c6,c17,c21,c4,c11,c0,c5]) ([c1,c2,c6,c17,c21,c16,c3,c0,c5]) ([c1,c2,c6,c17,c4,c3,c0,c19,c24]) ([c1,c2,c6,c17,c4,c3,c25,c19,c5]) ([c1,c2,c6,c17,c4,c3,c19,c13]))) ((item8 i ([c1,c2,c6,c17,c4,c23,c0,c24]) ([c1,c2,c6,c17,c4,c11,c0,c25,c5]) ([c1,c2,c6,c17,c4,c11,c0,c24]) ([c1,c2,c6,c17,c4,c11,c0,c13]) ([c1,c2,c6,c17,c4,c37,c0,c5]) ([c1,c2,c6,c17,c26,c3,c0,c19,c5]) ([c1,c2,c6,c17,c26,c23,c0,c5]) ([c1,c2,c6,c17,c26,c11,c0,c5]))) ((item8 i ([c1,c2,c6,c17,c16,c3,c0,c25,c5]) ([c1,c2,c6,c17,c16,c3,c0,c24]) ([c1,c2,c6,c17,c16,c3,c0,c13]) ([c1,c2,c6,c17,c16,c23,c0,c5]) ([c1,c2,c6,c17,c3,c0,c5,c29]) ([c1,c2,c6,c17,c3,c13,c20]) ([c1,c2,c6,c17,c11,c0,c5,c20]) ([c1,c2,c6,c21,c4,c3,c0,c19,c5]))) ((item8 i ([c1,c2,c6,c21,c4,c3,c0,c13]) ([c1,c2,c6,c21,c4,c23,c0,c5]) ([c1,c2,c6,c21,c4,c11,c0,c5]) ([c1,c2,c6,c21,c16,c3,c0,c5]) ([c1,c2,c6,c21,c3,c0,c5,c20]) ([c1,c2,c15,c8,c7,c4,c3,c19,c13]) ([c1,c2,c15,c8,c7,c4,c11,c0,c13]) ([c1,c2,c15,c8,c7,c4,c11,c13]))) ((item8 i ([c1,c2,c15,c8,c7,c4,c37,c0,c5]) ([c1,c2,c15,c8,c7,c11,c0,c5,c20]) ([c1,c2,c15,c7,c17,c4,c11,c0,c5]) ([c1,c2,c15,c7,c4,c3,c0,c19,c22]) ([c1,c2,c15,c7,c4,c3,c19,c5,c27]) ([c1,c2,c15,c7,c4,c11,c0,c5,c27]) ([c1,c2,c15,c7,c4,c11,c0,c22]) ([c1,c2,c15,c7,c16,c3,c0,c22]))) ((item8 i ([c1,c2,c15,c32,c17,c4,c3,c0,c5]) ([c1,c2,c15,c17,c4,c3,c0,c19,c5]) ([c1,c2,c15,c17,c4,c11,c0,c5]) ([c1,c2,c8,c7,c32,c16,c3,c0,c24]) ([c1,c2,c8,c7,c4,c11,c0,c19,c24]) ([c1,c2,c8,c7,c4,c11,c25,c19,c5]) ([c1,c2,c8,c7,c4,c11,c19,c13]) ([c1,c2,c8,c7,c16,c11,c0,c25,c5]))))

def read8B16 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c8,c7,c16,c11,c0,c24]) ([c1,c2,c8,c7,c16,c11,c0,c13]) ([c1,c2,c8,c7,c11,c0,c5,c29]) ([c1,c2,c8,c18,c32,c16,c3,c0,c5]) ([c1,c2,c8,c18,c4,c11,c0,c19,c5]) ([c1,c2,c8,c18,c16,c11,c0,c5]) ([c1,c2,c14,c7,c32,c16,c3,c0,c5]) ([c1,c2,c14,c7,c4,c11,c0,c19,c5]))) ((item8 i ([c1,c2,c14,c7,c16,c11,c0,c5]) ([c1,c2,c7,c4,c11,c0,c19,c22]) ([c1,c2,c7,c4,c11,c19,c5,c27]) ([c1,c2,c7,c16,c11,c0,c5,c27]) ([c1,c2,c7,c16,c11,c0,c22]) ([c1,c2,c32,c17,c16,c3,c0,c5]) ([c1,c2,c17,c4,c11,c0,c19,c5]) ([c1,c2,c17,c16,c11,c0,c5]))) ((item8 i ([c1,149062,c12,c7,c30,c3,c0,c5]) ([c1,c9,c12,c8,c10,c3,c13,13444183]) ([c1,c9,c12,c8,c10,c3,c40,c20]) ([c1,c9,c12,c8,c4,c23,c42,c13,c40]) ([c1,c9,c12,c14,c10,c3,c13,c20]) ([c1,c9,c12,c35,c10,c3,c13,c20]) ([c1,c9,c12,c35,c4,c23,c42,c13]) ([c1,c9,c12,c10,c38,c3,c13,c20]))) ((item8 i ([c1,c9,c12,c10,c3,c36,c27,c20]) ([c1,c6,c15,c8,c10,c4,c3,c0,c13]) ([c1,c6,c15,c8,c10,c4,c23,c0,c5]) ([c1,c6,c15,c8,c10,c3,c0,c5,c20]) ([c1,c6,c15,c7,c10,c4,c3,c0,c22]) ([c1,c6,c15,c10,c17,c4,c3,c0,c5]) ([c1,c6,c15,c10,c38,c4,c3,c0,c5]) ([c1,c6,c15,c10,c4,c3,c0,c22]))) ((item8 i ([c1,c6,c8,c7,c10,c4,c11,c0,c24]) ([c1,c6,c8,c7,c10,c16,c3,c0,c24]) ([c1,c6,c8,c18,c10,c4,c11,c0,c5]) ([c1,c6,c8,c18,c10,c16,c3,c0,c5]) ([c1,c6,c8,c10,c32,c4,c3,c0,c24]) ([c1,c6,c8,c10,c32,c26,c3,c0,c5]) ([c1,c6,c8,c10,c4,c3,c25,c19,c5]) ([c1,c6,c8,c10,c4,c3,c19,c13]))) ((item8 i ([c1,c6,c8,c10,c4,c23,c0,c24]) ([c1,c6,c8,c10,c4,c11,c0,c25,c5]) ([c1,c6,c8,c10,c4,c11,c0,c13]) ([c1,c6,c8,c10,c4,c37,c0,c5]) ([c1,c6,c8,c10,c26,c3,c0,c19,c5]) ([c1,c6,c8,c10,c26,c23,c0,c5]) ([c1,c6,c8,c10,c26,c11,c0,c5]) ([c1,c6,c8,c10,c16,c3,c0,c25,c5]))) ((item8 i ([c1,c6,c8,c10,c16,c3,c0,c13]) ([c1,c6,c8,c10,c16,c23,c0,c5]) ([c1,c6,c8,c10,5089007,c3,c0,c5]) ([c1,c6,c8,c10,c3,c0,c5,c29]) ([c1,c6,c8,c10,c3,c13,c20]) ([c1,c6,c8,c10,c11,c0,c5,c20]) ([c1,c6,c14,c7,c10,c4,c11,c0,c5]) ([c1,c6,c14,c7,c10,c16,c3,c0,c5]))) ((item8 i ([c1,c6,c14,c10,c32,c4,c3,c0,c5]) ([c1,c6,c14,c10,c4,c3,c0,c19,c5]) ([c1,c6,c14,c10,c4,c3,c0,c13]) ([c1,c6,c14,c10,c4,c23,c0,c5]) ([c1,c6,c14,c10,c4,c11,c0,c5]) ([c1,c6,c14,c10,c16,c3,c0,c5]) ([c1,c6,c14,c10,c3,c0,c5,c20]) ([c1,c6,c7,c10,c4,c11,c0,c22]))))

def read8B24 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c6,c7,c10,c26,c3,c0,c22]) ([c1,c6,c7,c10,c16,c3,c0,c22]) ([c1,c6,c10,c17,c4,c3,c0,c24]) ([c1,c6,c10,c17,c4,c11,c0,c5]) ([c1,c6,c10,c17,c26,c3,c0,c5]) ([c1,c6,c10,c17,c16,c3,c0,c5]) ([c1,c6,c10,c21,c4,c3,c0,c5]) ([c1,c6,c10,c38,c4,c11,c0,c5]))) ((item8 i ([c1,c6,c10,c38,c26,c3,c0,c5]) ([c1,c6,c10,c38,c16,c3,c0,c5]) ([c1,c6,c10,c4,c3,c0,c25,c22]) ([c1,c6,c10,c4,c3,c0,c19,c22]) ([c1,c6,c10,c4,c11,c0,c22]) ([c1,c6,c10,c26,c3,c0,c22]) ([c1,c6,c10,c16,c3,c0,c22]) ([c1,c6,c10,c3,c0,c22,c20]))) ((item8 i ([c1,c15,c8,c7,c10,c4,c11,c0,c5]) ([c1,c15,c8,c10,c32,c4,c3,c0,c5]) ([c1,c15,c8,c10,c4,c3,c0,c19,c5]) ([c1,c15,c8,c10,c4,c11,c0,c5]) ([c1,c15,c8,c10,c16,c3,c0,c5]) ([c1,c8,c10,c32,c16,c3,c0,c5]) ([c1,c8,c10,c4,c11,c0,c19,c5]) ([c1,c8,c10,c16,c11,c0,c5]))) ((item8 i ([c2,c9,c28,c15,c8,c4,c23,c13]) ([c2,c9,c28,c8,c4,c23,c42,c13]) ([c2,c9,c28,c8,c4,c23,c41,c13]) ([c2,c9,c28,c8,c4,c23,c13,c40]) ([c2,c9,c28,c8,c30,c23,c13]) ([c2,c9,c28,c35,c4,c23,c13]) ([c2,c6,c15,c8,c7,c4,c23,c0,c24]) ([c2,c6,c15,c8,c18,c4,c23,c0,c5]))) ((item8 i ([c2,c6,c15,c14,c7,c4,c3,c0,c13]) ([c2,c6,c15,c14,c7,c4,c3,c13]) ([c2,c6,c15,c14,c7,c4,c23,c0,c5]) ([c2,c6,c15,c14,c7,c3,c0,c5,c20]) ([c2,c6,c15,c7,c18,c4,c3,c0,c22]) ([c2,c6,c15,c7,c17,c4,c3,c0,c24]) ([c2,c6,c15,c7,c21,c4,c3,c0,c5]) ([c2,c6,c15,c7,c4,c3,c0,c25,c22]))) ((item8 i ([c2,c6,c15,c7,c4,c3,c0,c5,c33]) ([c2,c6,c15,c7,c4,c3,c0,c24,c27]) ([c2,c6,c15,c7,c4,c3,c0,c34]) ([c2,c6,c15,c18,c17,c4,c3,c0,c5]) ([c2,c6,c15,c18,c21,c4,c3,c0,c5]) ([c2,c6,c15,c18,c4,c3,c0,c22]) ([c2,c6,c15,c17,c21,c4,c3,c0,c5]) ([c2,c6,c15,c17,c4,c3,c0,c25,c5]))) ((item8 i ([c2,c6,c15,c17,c4,c3,c0,c24]) ([c2,c6,c15,c21,c4,c3,c0,c5]) ([c2,c6,c8,c7,c26,c11,c0,c24]) ([c2,c6,c8,c18,c4,c11,c0,c25,c5]) ([c2,c6,c8,c18,c16,c3,c0,c25,c5]) ([c2,c6,c14,c39,c7,c4,c3,c0,c13]) ([c2,c6,c14,c39,c7,c3,c0,c5,c20]) ([c2,c6,c14,c7,c21,c4,c11,c0,c5]))) ((item8 i ([c2,c6,c14,c7,c21,c16,c3,c0,c5]) ([c2,c6,c14,c7,c4,c3,c0,c19,c34]) ([c2,c6,c14,c7,c4,c3,c25,c19,c5]) ([c2,c6,c14,c7,c4,c3,c19,c5,c33]) ([c2,c6,c14,c7,c4,c3,c19,c13]) ([c2,c6,c14,c7,c4,c11,c0,c25,c5]) ([c2,c6,c14,c7,c4,c11,c0,c5,c33]) ([c2,c6,c14,c7,c4,c11,c0,c24]))))

def read8B32 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c2,c6,c14,c7,c4,c11,c0,c34]) ([c2,c6,c14,c7,c4,c11,c0,c13]) ([c2,c6,c14,c7,c26,c3,c0,c19,c5]) ([c2,c6,c14,c7,c26,c11,c0,c5]) ([c2,c6,c14,c7,c16,c3,c0,c25,c5]) ([c2,c6,c14,c7,c16,c3,c0,c5,c33]) ([c2,c6,c14,c7,c16,c3,c0,c24]) ([c2,c6,c14,c7,c16,c3,c0,c34]))) ((item8 i ([c2,c6,c14,c7,c16,c3,c0,c13]) ([c2,c6,c14,c7,c43,c3,c0,c19,c5]) ([c2,c6,c14,c7,c43,c11,c0,c5]) ([c2,c6,c14,c7,c3,c0,c5,c29]) ([c2,c6,c14,c7,c11,c0,c5,c20]) ([c2,c6,c14,c21,c4,c3,c0,c19,c5]) ([c2,c6,c14,c21,c4,c3,c0,c13]) ([c2,c6,c14,c21,c4,c11,c0,c5]))) ((item8 i ([c2,c6,c14,c21,c16,c3,c0,c5]) ([c2,c6,c14,c21,c3,c0,c5,c20]) ([c2,c6,c39,c7,c21,c4,c3,c0,c5]) ([c2,c6,c39,c7,c4,c3,c0,c5,c33]) ([c2,c6,c39,c7,c4,c3,c0,c34]) ([c2,c6,c39,c21,c4,c3,c0,c5]) ([c2,c6,c7,c26,c3,c0,c24,c27]) ([c2,c6,c7,c26,c3,c0,c34]))) ((item8 i ([c2,c6,c7,c43,c3,c0,c34]) ([c2,c6,c18,c4,c3,c0,c25,c22]) ([c2,c6,c17,c26,c3,c0,c24]) ([c2,c6,c21,c4,c3,c0,c25,c5]) ([c2,c6,c21,c4,c3,c0,c5,c33]) ([c2,c28,c15,c8,c4,c23,c41,c0,c5]) ([c2,c28,c8,c30,c23,c41,c0,c5]) ([c2,c15,c8,c7,c18,c4,c11,c0,c5]))) ((item8 i ([c2,c15,c8,c7,c4,c3,c25,c19,c5]) ([c2,c15,c8,c7,c16,c3,c0,c24]) ([c2,c15,c8,c18,c32,c4,c3,c0,c5]) ([c2,c15,c8,c18,c4,c11,c0,c5]) ([c2,c15,c14,c7,c32,c4,c3,c0,c5]) ([c2,c15,c14,c7,c4,c3,c0,c19,c5]) ([c2,c15,c14,c7,c4,c11,c0,c5]) ([c2,c15,c14,c7,c16,c3,c0,c5]))) ((item8 i ([c2,c14,c39,c7,c4,c3,c0,c19,c5]) ([c2,c14,c39,c7,c4,c11,c0,c5]) ([c2,c14,c7,c4,c11,c0,c19,c5]) ([c2,c14,c7,c16,c11,c0,c5]) ([c9,c28,c8,c7,5079723,c3,c0,c36,c40]) ([c9,c28,c35,c4,c23,c42,c0,c5]) ([c9,c28,c7,5079723,c3,c0,c36,9625382]) ([c6,c15,c8,c7,c10,c4,c3,c0,c24]))) ((item8 i ([c6,c15,c8,c18,c10,c4,c3,c0,c5]) ([c6,c15,c8,c10,c4,c3,c0,c25,c5]) ([c6,c15,c14,c7,c10,c4,c3,c0,c5]) ([c6,c15,c14,c10,c4,c3,c0,c5]) ([c6,c14,c10,c4,c3,c0,c25,c5]) ([c6,c14,c10,c26,c3,c0,c5]) ([]) ([]))) ([]))

def read8 (i : Nat) : List Nat := (item8 (i >>> 6) (read8B0 i) (read8B8 i) (read8B16 i) (read8B24 i) (read8B32 i) ([]) ([]) ([]))

def table8 : Nat × Nat × (Nat → List Nat) := (310,9,read8)

def read9B0 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([68,c1,c2,c12,c7,c30,c3,c0,c5]) ([1092,c1,c2,c12,c7,c4,c3,c0,c5]) ([c1,c2,c9,c12,c8,c7,c3,c13,13444183]) ([c1,c2,c9,c12,c8,c7,c3,c40,c20]) ([c1,c2,c9,c12,c8,c18,c3,c13,c20]) ([c1,c2,c9,c12,c8,c10,c3,c13,c20]) ([c1,c2,c9,c12,c8,c4,c23,c42,c13]) ([c1,c2,c9,c12,c8,c4,c23,c41,c13]))) ((item8 i ([c1,c2,c9,c12,c8,c4,c23,c13,c40]) ([c1,c2,c9,c12,c8,c30,c23,c13]) ([c1,c2,c9,c12,c14,c7,c3,c13,c20]) ([c1,c2,c9,c12,c35,c7,c3,c13,c20]) ([c1,c2,c9,c12,c35,c4,c23,c13]) ([c1,c2,c9,c12,c7,c4,c3,c0,9570660]) ([c1,c2,c9,c12,c7,c4,c3,c13,9887607]) ([c1,c2,c9,c12,c7,c26,c3,c13,c31]))) ((item8 i ([c1,c2,c9,c12,c7,c30,c3,c13,c31]) ([c1,c2,c9,c12,c7,c3,c36,c27,c20]) ([c1,c2,c9,c12,2117724,c4,c3,c0,c5]) ([c1,c2,c9,c12,c18,c4,c3,c0,c31]) ([c1,c2,c9,c12,c18,c4,c3,c13,c31]) ([c1,c2,c9,c12,c18,c3,c0,c22,c20]) ([c1,c2,c9,c12,c10,c3,c5,c27,c20]) ([c1,c2,c9,c12,c17,c4,c23,c0,c24]))) ((item8 i ([c1,c2,c9,c12,c17,c26,c23,c0,c5]) ([c1,c2,c9,c12,c17,c30,c23,c0,c5]) ([c1,c2,c9,c12,c17,c3,c13,c20]) ([c1,c2,c9,c12,c21,c4,c3,c0,c13]) ([c1,c2,c9,c12,c21,c4,c23,c0,c5]) ([c1,c2,c9,c12,c21,c3,c0,c5,c20]) ([c1,c2,c12,c8,c30,c23,c41,c0,c5]) ([c1,c2,c12,2651228,c17,c30,c3,c0,c5]))) ((item8 i ([c1,c2,c6,c15,c8,c7,c4,c3,c0,c13]) ([c1,c2,c6,c15,c8,c7,c4,c3,c13]) ([c1,c2,c6,c15,c8,c7,c4,c23,c0,c5]) ([c1,c2,c6,c15,c8,c7,c3,c0,c5,c20]) ([c1,c2,c6,c15,c7,c17,c4,c3,c0,c5]) ([c1,c2,c6,c15,c7,c4,c3,c0,c5,c27]) ([c1,c2,c6,c15,c7,c4,c3,c0,c22]) ([c1,c2,c6,c15,c17,c4,c3,c0,c5]))) ((item8 i ([c1,c2,c6,c8,c7,c18,c4,c11,c0,c5]) ([c1,c2,c6,c8,c7,c18,c16,c3,c0,c5]) ([c1,c2,c6,c8,c7,c32,c4,c3,c0,c24]) ([c1,c2,c6,c8,c7,c32,c26,c3,c0,c5]) ([c1,c2,c6,c8,c7,c4,c3,c0,c19,c24]) ([c1,c2,c6,c8,c7,c4,c3,c25,c19,c5]) ([c1,c2,c6,c8,c7,c4,c3,c19,c13]) ([c1,c2,c6,c8,c7,c4,c23,c0,c24]))) ((item8 i ([c1,c2,c6,c8,c7,c4,c11,c0,c25,c5]) ([c1,c2,c6,c8,c7,c4,c11,c0,c24]) ([c1,c2,c6,c8,c7,c4,c11,c0,c13]) ([c1,c2,c6,c8,c7,c4,c11,c13]) ([c1,c2,c6,c8,c7,c4,c37,c0,c5]) ([c1,c2,c6,c8,c7,c26,c3,c0,c19,c5]) ([c1,c2,c6,c8,c7,c26,c3,c13]) ([c1,c2,c6,c8,c7,c26,c23,c0,c5]))) ((item8 i ([c1,c2,c6,c8,c7,c26,c11,c0,c5]) ([c1,c2,c6,c8,c7,c16,c3,c0,c25,c5]) ([c1,c2,c6,c8,c7,c16,c3,c0,c24]) ([c1,c2,c6,c8,c7,c16,c3,c0,c13]) ([c1,c2,c6,c8,c7,c16,c3,c13]) ([c1,c2,c6,c8,c7,c16,c23,c0,c5]) ([c1,c2,c6,c8,c7,5089007,c3,c0,c5]) ([c1,c2,c6,c8,c7,c3,c0,c5,c29]))))

def read9B8 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c6,c8,c7,c3,c13,c20]) ([c1,c2,c6,c8,c7,c11,c0,c5,c20]) ([c1,c2,c6,c8,c18,c32,c4,c3,c0,c5]) ([c1,c2,c6,c8,c18,c4,c3,c0,c19,c5]) ([c1,c2,c6,c8,c18,c4,c3,c0,c13]) ([c1,c2,c6,c8,c18,c4,c3,c13]) ([c1,c2,c6,c8,c18,c4,c23,c0,c5]) ([c1,c2,c6,c8,c18,c4,c11,c0,c5]))) ((item8 i ([c1,c2,c6,c8,c18,c16,c3,c0,c5]) ([c1,c2,c6,c8,c18,c3,c0,c5,c20]) ([c1,c2,c6,c14,c7,c32,c4,c3,c0,c5]) ([c1,c2,c6,c14,c7,c4,c3,c0,c19,c5]) ([c1,c2,c6,c14,c7,c4,c3,c0,c13]) ([c1,c2,c6,c14,c7,c4,c3,c13]) ([c1,c2,c6,c14,c7,c4,c23,c0,c5]) ([c1,c2,c6,c14,c7,c4,c11,c0,c5]))) ((item8 i ([c1,c2,c6,c14,c7,c16,c3,c0,c5]) ([c1,c2,c6,c14,c7,c3,c0,c5,c20]) ([c1,c2,c6,c7,c18,c4,c3,c0,c22]) ([c1,c2,c6,c7,c17,c4,c3,c0,c24]) ([c1,c2,c6,c7,c17,c4,c11,c0,c5]) ([c1,c2,c6,c7,c17,c26,c3,c0,c5]) ([c1,c2,c6,c7,c17,c16,c3,c0,c5]) ([c1,c2,c6,c7,c21,c4,c3,c0,c5]))) ((item8 i ([c1,c2,c6,c7,c4,c3,c0,c25,c22]) ([c1,c2,c6,c7,c4,c3,c0,c19,c22]) ([c1,c2,c6,c7,c4,c3,c0,c5,c33]) ([c1,c2,c6,c7,c4,c3,c0,c24,c27]) ([c1,c2,c6,c7,c4,c3,c0,c34]) ([c1,c2,c6,c7,c4,c3,c0,c31]) ([c1,c2,c6,c7,c4,c3,c19,c5,c27]) ([c1,c2,c6,c7,c4,c3,c13,c31]))) ((item8 i ([c1,c2,c6,c7,c4,c11,c0,c5,c27]) ([c1,c2,c6,c7,c4,c11,c0,c22]) ([c1,c2,c6,c7,c26,c3,c0,c5,c27]) ([c1,c2,c6,c7,c26,c3,c0,c22]) ([c1,c2,c6,c7,c16,c3,c0,c5,c27]) ([c1,c2,c6,c7,c16,c3,c0,c22]) ([c1,c2,c6,c7,c3,c0,c22,c20]) ([c1,c2,c6,c18,c17,c4,c3,c0,c5]))) ((item8 i ([c1,c2,c6,c18,c21,c4,c3,c0,c5]) ([c1,c2,c6,c18,c4,c3,c0,c5,c27]) ([c1,c2,c6,c18,c4,c3,c0,c22]) ([c1,c2,c6,c32,c17,c4,c3,c0,c5]) ([c1,c2,c6,c17,c21,c4,c3,c0,c5]) ([c1,c2,c6,c17,c4,c3,c0,c25,c5]) ([c1,c2,c6,c17,c4,c3,c0,c19,c5]) ([c1,c2,c6,c17,c4,c3,c0,c24]))) ((item8 i ([c1,c2,c6,c17,c4,c3,c0,c13]) ([c1,c2,c6,c17,c4,c23,c0,c5]) ([c1,c2,c6,c17,c4,c11,c0,c5]) ([c1,c2,c6,c17,c26,c3,c0,c5]) ([c1,c2,c6,c17,c16,c3,c0,c5]) ([c1,c2,c6,c17,c3,c0,c5,c20]) ([c1,c2,c6,c21,c4,c3,c0,c5]) ([c1,c2,c15,c8,c7,c32,c4,c3,c0,c5]))) ((item8 i ([c1,c2,c15,c8,c7,c4,c3,c0,c19,c5]) ([c1,c2,c15,c8,c7,c4,c11,c0,c5]) ([c1,c2,c15,c8,c7,c16,c3,c0,c5]) ([c1,c2,c8,c7,c32,c16,c3,c0,c5]) ([c1,c2,c8,c7,c4,c11,c0,c19,c5]) ([c1,c2,c8,c7,c16,c11,c0,c5]) ([c1,149062,c9,c12,c7,c4,c3,c0,c5]) ([c1,c9,c12,c8,c10,c4,c3,c0,c40]))))

def read9B16 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c9,c12,c8,c10,c4,c3,9184341,c13]) ([c1,c9,c12,c8,c10,c4,c23,c0,c24]) ([c1,c9,c12,c8,c10,c26,c23,c0,c5]) ([c1,c9,c12,c8,c10,c30,c3,c0,c13]) ([c1,c9,c12,c8,c10,c30,c23,c0,c5]) ([c1,c9,c12,c8,c10,c3,c0,c5,13444183]) ([c1,c9,c12,c8,c10,c3,c0,c36,c20]) ([c1,c9,c12,c8,c10,c3,8799827,c5,c20]))) ((item8 i ([c1,c9,c12,c8,c10,c3,c5,10901083,c20]) ([c1,c9,c12,c8,c10,c3,c13,c20]) ([c1,c9,c12,c14,c10,c4,c3,c0,c13]) ([c1,c9,c12,c14,c10,c4,c23,c0,c5]) ([c1,c9,c12,c14,c10,c3,c0,c5,c20]) ([c1,c9,c12,c35,c10,c4,c3,c0,c13]) ([c1,c9,c12,c35,c10,c3,c0,c5,c20]) ([c1,c9,c12,c35,c4,c23,c42,c0,c5]))) ((item8 i ([c1,c9,c12,c7,c10,c26,c3,c0,c22]) ([c1,c9,c12,c7,c4,c3,c0,c36,9887607]) ([c1,c9,c12,c10,c17,c4,c3,c0,c24]) ([c1,c9,c12,c10,c17,c26,c3,c0,c5]) ([c1,c9,c12,c10,c17,c30,c3,c0,c5]) ([c1,c9,c12,c10,c21,c4,c3,c0,c5]) ([c1,c9,c12,c10,c38,c4,c3,c0,c13]) ([c1,c9,c12,c10,c38,c26,c3,c0,c5]))) ((item8 i ([c1,c9,c12,c10,c38,c30,c3,c0,c5]) ([c1,c9,c12,c10,c38,c3,c0,c5,c20]) ([c1,c9,c12,c10,c4,c3,c0,c25,c22]) ([c1,c9,c12,c10,c4,c3,c0,c36,c27]) ([c1,c9,c12,c10,c26,c3,c0,c22]) ([c1,c9,c12,c10,c3,c0,c22,c20]) ([c1,c9,c12,c10,c3,c5,c27,c20]) ([c1,c9,c12,2782814,c38,c4,c3,c0,c5]))) ((item8 i ([c1,c12,c8,c10,2651228,c30,c3,c0,c5]) ([c1,c12,c8,c10,2782814,c30,c3,c0,c5]) ([c1,c6,c15,c8,c7,c10,c4,c3,c0,c5]) ([c1,c6,c15,c8,c10,c4,c3,c0,c5]) ([c1,c6,c8,c7,c10,c4,c3,c0,c24]) ([c1,c6,c8,c7,c10,c4,c11,c0,c5]) ([c1,c6,c8,c7,c10,c26,c3,c0,c5]) ([c1,c6,c8,c7,c10,c16,c3,c0,c5]))) ((item8 i ([c1,c6,c8,c18,c10,c4,c3,c0,c5]) ([c1,c6,c8,c10,c32,c4,c3,c0,c5]) ([c1,c6,c8,c10,c4,c3,c0,c25,c5]) ([c1,c6,c8,c10,c4,c3,c0,c19,c5]) ([c1,c6,c8,c10,c4,c3,c0,c13]) ([c1,c6,c8,c10,c4,c23,c0,c5]) ([c1,c6,c8,c10,c4,c11,c0,c5]) ([c1,c6,c8,c10,c26,c3,c0,c5]))) ((item8 i ([c1,c6,c8,c10,c16,c3,c0,c5]) ([c1,c6,c8,c10,c3,c0,c5,c20]) ([c1,c6,c14,c7,c10,c4,c3,c0,c5]) ([c1,c6,c14,c10,c4,c3,c0,c5]) ([c1,c6,c7,c10,c4,c3,c0,c22]) ([c1,c6,c10,c17,c4,c3,c0,c5]) ([c1,c6,c10,c38,c4,c3,c0,c5]) ([c1,c6,c10,c4,c3,c0,c22]))) ((item8 i ([c2,c9,c12,c14,c21,c4,c3,c0,c13]) ([c2,c9,c12,c14,c21,c3,c0,c5,c20]) ([c2,c9,c12,c7,c26,c3,c0,c24,c27]) ([c2,c9,c12,c7,c26,c3,c0,c34]) ([c2,c9,c12,c7,c43,c3,c0,c34]) ([c2,c9,c12,c18,c4,c3,c0,c25,c22]) ([c2,c9,c12,c17,c26,c3,c0,c24]) ([c2,c9,c12,c21,c4,c3,c0,c25,c5]))))

def read9B24 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c2,c9,c12,c21,c4,c3,c0,c5,c33]) ([c2,c9,c28,c15,c8,c7,c4,c3,c13]) ([c2,c9,c28,c15,c8,c4,c23,c0,c5]) ([c2,c9,c28,c8,c7,c4,c3,c13,c40]) ([c2,c9,c28,c8,c7,c30,c3,c13]) ([c2,c9,c28,c8,c7,5089007,c3,c0,c5]) ([c2,c9,c28,c8,c4,c23,c42,c0,c5]) ([c2,c9,c28,c8,c4,c23,c41,c0,c5]))) ((item8 i ([c2,c9,c28,c8,c4,c23,c13]) ([c2,c9,c28,c8,c30,c23,c0,c5]) ([c2,c9,c28,c35,c7,c4,c3,c13]) ([c2,c9,c28,c35,c7,5079723,c3,c0,c5]) ([c2,c9,c28,c35,c4,c23,c0,c5]) ([c2,c6,c15,c8,c7,c18,c4,c3,c0,c5]) ([c2,c6,c15,c8,c7,c4,c3,c0,c25,c5]) ([c2,c6,c15,c8,c7,c4,c3,c0,c24]))) ((item8 i ([c2,c6,c15,c8,c18,c4,c3,c0,c5]) ([c2,c6,c15,c14,c7,c4,c3,c0,c5]) ([c2,c6,c8,c7,c26,c3,c0,c24]) ([c2,c6,c8,c18,c4,c3,c0,c25,c5]) ([c2,c6,c14,c39,c7,c4,c3,c0,c5]) ([c2,c6,c14,c7,c21,c4,c3,c0,c5]) ([c2,c6,c14,c7,c4,c3,c0,c25,c5]) ([c2,c6,c14,c7,c4,c3,c0,c19,c5]))) ((item8 i ([c2,c6,c14,c7,c4,c3,c0,c5,c33]) ([c2,c6,c14,c7,c4,c3,c0,c24]) ([c2,c6,c14,c7,c4,c3,c0,c34]) ([c2,c6,c14,c7,c4,c3,c0,c13]) ([c2,c6,c14,c7,c4,c11,c0,c5]) ([c2,c6,c14,c7,c26,c3,c0,c5]) ([c2,c6,c14,c7,c16,c3,c0,c5]) ([c2,c6,c14,c7,c43,c3,c0,c5]))) ((item8 i ([c2,c6,c14,c7,c3,c0,c5,c20]) ([c2,c6,c14,c21,c4,c3,c0,c5]) ([c9,c12,c14,c10,c4,c3,c0,c25,c5]) ([c9,c12,c14,c10,c26,c3,c0,c5]) ([c9,c28,c8,c7,c4,c3,c0,c36,c40]) ([c9,c28,c8,c7,5079723,c3,c0,c36]) ([c9,c28,c7,c4,c3,c0,c36,9625382]) ([]))) ([]) ([]) ([]))

def read9 (i : Nat) : List Nat := (item8 (i >>> 6) (read9B0 i) (read9B8 i) (read9B16 i) (read9B24 i) ([]) ([]) ([]) ([]))

def table9 : Nat × Nat × (Nat → List Nat) := (231,10,read9)

def read10B0 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([68,c1,c2,c9,c12,c7,c4,c3,c0,c5]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,c40]) ([c1,c2,c9,c12,c8,c7,c4,c3,9184341,c13]) ([c1,c2,c9,c12,c8,c7,c4,c3,c13,c40]) ([c1,c2,c9,c12,c8,c7,c4,c23,c0,c24]) ([c1,c2,c9,c12,c8,c7,c26,c3,c13]) ([c1,c2,c9,c12,c8,c7,c26,c23,c0,c5]) ([c1,c2,c9,c12,c8,c7,c30,c3,c0,c13]))) ((item8 i ([c1,c2,c9,c12,c8,c7,c30,c3,c13]) ([c1,c2,c9,c12,c8,c7,c30,c23,c0,c5]) ([c1,c2,c9,c12,c8,c7,c3,c0,c5,13444183]) ([c1,c2,c9,c12,c8,c7,c3,c0,c36,c20]) ([c1,c2,c9,c12,c8,c7,c3,8799827,c5,c20]) ([c1,c2,c9,c12,c8,c7,c3,c13,c20]) ([c1,c2,c9,c12,c8,c18,c4,c3,c0,c13]) ([c1,c2,c9,c12,c8,c18,c4,c3,c13]))) ((item8 i ([c1,c2,c9,c12,c8,c18,c4,c23,c0,c5]) ([c1,c2,c9,c12,c8,c18,c3,c0,c5,c20]) ([c1,c2,c9,c12,c8,c10,c4,c3,c0,c13]) ([c1,c2,c9,c12,c8,c10,c3,c0,c5,c20]) ([c1,c2,c9,c12,c8,c4,c23,c42,c0,c5]) ([c1,c2,c9,c12,c8,c4,c23,c41,c0,c5]) ([c1,c2,c9,c12,c8,c4,c23,c13]) ([c1,c2,c9,c12,c8,c30,c23,c0,c5]))) ((item8 i ([c1,c2,c9,c12,c14,c7,c4,c3,c0,c13]) ([c1,c2,c9,c12,c14,c7,c4,c3,c13]) ([c1,c2,c9,c12,c14,c7,c4,c23,c0,c5]) ([c1,c2,c9,c12,c14,c7,c3,c0,c5,c20]) ([c1,c2,c9,c12,c35,c7,c4,c3,c0,c13]) ([c1,c2,c9,c12,c35,c7,c4,c3,c13]) ([c1,c2,c9,c12,c35,c7,c3,c0,c5,c20]) ([c1,c2,c9,c12,c35,c4,c23,c0,c5]))) ((item8 i ([c1,c2,c9,c12,c7,c18,c4,c3,c0,c22]) ([c1,c2,c9,c12,c7,c17,c4,c3,c0,c24]) ([c1,c2,c9,c12,c7,c17,c26,c3,c0,c5]) ([c1,c2,c9,c12,c7,c17,c30,c3,c0,c5]) ([c1,c2,c9,c12,c7,c21,c4,c3,c0,c5]) ([c1,c2,c9,c12,c7,c4,c3,c0,c25,c22]) ([c1,c2,c9,c12,c7,c4,c3,c0,c5,c33]) ([c1,c2,c9,c12,c7,c4,c3,c0,c5,9885271]))) ((item8 i ([c1,c2,c9,c12,c7,c4,c3,c0,c36,c27]) ([c1,c2,c9,c12,c7,c4,c3,c0,c24,c27]) ([c1,c2,c9,c12,c7,c4,c3,c0,c34]) ([c1,c2,c9,c12,c7,c4,c3,c0,c31]) ([c1,c2,c9,c12,c7,c4,c3,9184341,c5,c27]) ([c1,c2,c9,c12,c7,c4,c3,c13,c31]) ([c1,c2,c9,c12,c7,c26,c3,c0,c5,c27]) ([c1,c2,c9,c12,c7,c26,c3,c0,c22]))) ((item8 i ([c1,c2,c9,c12,c7,c30,c3,c0,c5,c27]) ([c1,c2,c9,c12,c7,c3,c0,c22,c20]) ([c1,c2,c9,c12,c7,c3,c5,c27,c20]) ([c1,c2,c9,c12,c18,c17,c4,c3,c0,c5]) ([c1,c2,c9,c12,c18,c21,c4,c3,c0,c5]) ([c1,c2,c9,c12,c18,c4,c3,c0,c5,c27]) ([c1,c2,c9,c12,c18,c4,c3,c0,c22]) ([c1,c2,c9,c12,c10,c4,c3,c0,c5,c27]))) ((item8 i ([c1,c2,c9,c12,2651228,c17,c4,c3,c0,c5]) ([c1,c2,c9,c12,c17,c21,c4,c3,c0,c5]) ([c1,c2,c9,c12,c17,c4,c3,c0,c25,c5]) ([c1,c2,c9,c12,c17,c4,c3,c0,c24]) ([c1,c2,c9,c12,c17,c4,c3,c0,c13]) ([c1,c2,c9,c12,c17,c4,c23,c0,c5]) ([c1,c2,c9,c12,c17,c26,c3,c0,c5]) ([c1,c2,c9,c12,c17,c3,c0,c5,c20]))))

def read10B8 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c9,c12,c21,c4,c3,c0,c5]) ([c1,c2,c12,c8,c7,2651228,c30,c3,c0,c5]) ([c1,c2,c6,c15,c8,c7,c4,c3,c0,c5]) ([c1,c2,c6,c8,c7,c18,c4,c3,c0,c5]) ([c1,c2,c6,c8,c7,c32,c4,c3,c0,c5]) ([c1,c2,c6,c8,c7,c4,c3,c0,c25,c5]) ([c1,c2,c6,c8,c7,c4,c3,c0,c19,c5]) ([c1,c2,c6,c8,c7,c4,c3,c0,c24]))) ((item8 i ([c1,c2,c6,c8,c7,c4,c3,c0,c13]) ([c1,c2,c6,c8,c7,c4,c3,c13]) ([c1,c2,c6,c8,c7,c4,c23,c0,c5]) ([c1,c2,c6,c8,c7,c4,c11,c0,c5]) ([c1,c2,c6,c8,c7,c26,c3,c0,c5]) ([c1,c2,c6,c8,c7,c16,c3,c0,c5]) ([c1,c2,c6,c8,c7,c3,c0,c5,c20]) ([c1,c2,c6,c8,c18,c4,c3,c0,c5]))) ((item8 i ([c1,c2,c6,c14,c7,c4,c3,c0,c5]) ([c1,c2,c6,c7,c17,c4,c3,c0,c5]) ([c1,c2,c6,c7,c4,c3,c0,c5,c27]) ([c1,c2,c6,c7,c4,c3,c0,c22]) ([c1,c2,c6,c17,c4,c3,c0,c5]) ([c1,c9,c12,c8,c7,c10,c4,c3,c0,c24]) ([c1,c9,c12,c8,c7,c10,c26,c3,c0,c5]) ([c1,c9,c12,c8,c7,c10,c30,c3,c0,c5]))) ((item8 i ([c1,c9,c12,c8,c7,c4,c3,c0,8799827,c36]) ([c1,c9,c12,c8,c7,c4,c3,c0,c36,c40]) ([c1,c9,c12,c8,c18,c10,c4,c3,c0,c5]) ([c1,c9,c12,c8,c10,2651228,c4,c3,c0,c5]) ([c1,c9,c12,c8,c10,2782814,c4,c3,c0,c5]) ([c1,c9,c12,c8,c10,c4,c3,c0,c25,c5]) ([c1,c9,c12,c8,c10,c4,c3,c0,8799827,c5]) ([c1,c9,c12,c8,c10,c4,c3,c0,9184341,c5]))) ((item8 i ([c1,c9,c12,c8,c10,c4,c3,c0,c5,10901083]) ([c1,c9,c12,c8,c10,c4,c3,c0,c36]) ([c1,c9,c12,c8,c10,c4,c3,c0,c13]) ([c1,c9,c12,c8,c10,c4,c23,c0,c5]) ([c1,c9,c12,c8,c10,c26,c3,c0,c5]) ([c1,c9,c12,c8,c10,c30,c3,c0,c5]) ([c1,c9,c12,c8,c10,c3,c0,c5,c20]) ([c1,c9,c12,c14,c7,c10,c4,c3,c0,c5]))) ((item8 i ([c1,c9,c12,c14,c10,c4,c3,c0,c5]) ([c1,c9,c12,c35,c10,c4,c3,c0,c5]) ([c1,c9,c12,c7,c10,c4,c3,c0,c22]) ([c1,c9,c12,c7,c4,c3,c0,c36,9625382]) ([c1,c9,c12,c7,c4,c3,c0,c36,c27]) ([c1,c9,c12,c10,c17,c4,c3,c0,c5]) ([c1,c9,c12,c10,c38,c4,c3,c0,c5]) ([c1,c9,c12,c10,c4,c3,c0,c5,c27]))) ((item8 i ([c1,c9,c12,c10,c4,c3,c0,c22]) ([c1,c6,c8,c7,c10,c4,c3,c0,c5]) ([c1,c6,c8,c10,c4,c3,c0,c5]) ([c2,c9,c12,c8,c7,c26,c3,c0,c24]) ([c2,c9,c12,c8,c18,c4,c3,c0,c25,c5]) ([c2,c9,c12,c14,c7,c21,c4,c3,c0,c5]) ([c2,c9,c12,c14,c7,c4,c3,c0,c25,c5]) ([c2,c9,c12,c14,c7,c4,c3,c0,c5,c33]))) ((item8 i ([c2,c9,c12,c14,c7,c4,c3,c0,c24]) ([c2,c9,c12,c14,c7,c4,c3,c0,c34]) ([c2,c9,c12,c14,c7,c4,c3,c0,c13]) ([c2,c9,c12,c14,c7,c26,c3,c0,c5]) ([c2,c9,c12,c14,c7,c43,c3,c0,c5]) ([c2,c9,c12,c14,c7,c3,c0,c5,c20]) ([c2,c9,c12,c14,c21,c4,c3,c0,c5]) ([c2,c9,c28,c15,c8,c7,c4,c3,c0,c5]))))

def read10B16 (i : Nat) : List Nat := (item8 i ([c2,c9,c28,c8,c7,c4,c3,c13]) ([c2,c9,c28,c8,c7,c30,c3,c0,c5]) ([c2,c9,c28,c8,c7,5079723,c3,c0,c5]) ([c2,c9,c28,c8,c4,c23,c0,c5]) ([c2,c9,c28,c14,c7,c4,c3,c0,c5]) ([c2,c9,c28,c35,c7,c4,c3,c0,c5]) ([c2,c6,c14,c7,c4,c3,c0,c5]) ([c9,c28,c8,c7,c4,c3,c0,c36]))

def read10 (i : Nat) : List Nat := (item8 (i >>> 6) (read10B0 i) (read10B8 i) (read10B16 i) ([]) ([]) ([]) ([]) ([]))

def table10 : Nat × Nat × (Nat → List Nat) := (136,10,read10)

def read11 (i : Nat) : List Nat := (item8 (i >>> 3) ((item8 i ([c1,c2,c9,c12,c8,c7,c18,c4,c3,c0,c5]) ([c1,c2,c9,c12,c8,c7,2651228,c4,c3,c0,c5]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,c25,c5]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,8799827,c5]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,9184341,c5]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,c36]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,c24]) ([c1,c2,c9,c12,c8,c7,c4,c3,c0,c13]))) ((item8 i ([c1,c2,c9,c12,c8,c7,c4,c3,c13]) ([c1,c2,c9,c12,c8,c7,c4,c23,c0,c5]) ([c1,c2,c9,c12,c8,c7,c26,c3,c0,c5]) ([c1,c2,c9,c12,c8,c7,c30,c3,c0,c5]) ([c1,c2,c9,c12,c8,c7,c3,c0,c5,c20]) ([c1,c2,c9,c12,c8,c18,c4,c3,c0,c5]) ([c1,c2,c9,c12,c8,c10,c4,c3,c0,c5]) ([c1,c2,c9,c12,c8,c4,c23,c0,c5]))) ((item8 i ([c1,c2,c9,c12,c14,c7,c4,c3,c0,c5]) ([c1,c2,c9,c12,c35,c7,c4,c3,c0,c5]) ([c1,c2,c9,c12,c7,c17,c4,c3,c0,c5]) ([c1,c2,c9,c12,c7,c4,c3,c0,c5,c27]) ([c1,c2,c9,c12,c7,c4,c3,c0,c22]) ([c1,c2,c9,c12,c17,c4,c3,c0,c5]) ([c1,c2,c9,c28,c8,c7,c4,c3,c0,c5]) ([c1,c2,c6,c8,c7,c4,c3,c0,c5]))) ((item8 i ([c1,c9,c12,c8,c7,c10,c4,c3,c0,c5]) ([c1,c9,c12,c8,c7,c4,c3,c0,c36]) ([c1,c9,c12,c8,c10,c4,c3,c0,c5]) ([c2,c9,c12,c14,c7,c4,c3,c0,c5]) ([c2,c9,c28,c8,c7,c4,c3,c0,c5]) ([]) ([]) ([]))) ([]) ([]) ([]) ([]))

def table11 : Nat × Nat × (Nat → List Nat) := (29,11,read11)

def read12 (i : Nat) : List Nat := [c1,c2,c9,c12,c8,c7,c4,c3,c0,c5]

def table12 : Nat × Nat × (Nat → List Nat) := (1,10,read12)

def emptyTable : Nat × Nat × (Nat → List Nat) := (0,0,fun _ => [])

def levels : Nat → Nat × Nat × (Nat → List Nat)
  | 5 => table5
  | 6 => table6
  | 7 => table7
  | 8 => table8
  | 9 => table9
  | 10 => table10
  | 11 => table11
  | 12 => table12
  | _ => emptyTable

def memo (_ : Nat) := emptyTable

def maps : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 24 → Fin 24)) := []

def hints5 (i : Nat) : Nat → Nat := fun _ => 0

def hints6 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (if Nat.beq z 1588 then 1 else 0)) (fun z => (if Nat.beq z 1612 then 1 else 0)) (fun z => (if Nat.beq z 1576 then 1 else 0)) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 808 then 33 else 0) else (if Nat.beq z 1576 then 1 else 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 29 then 1 else 0)))) ((item8 i (fun z => (if Nat.beq z 2368 then 1 else 0)) (fun z => (if Nat.beq z 2368 then 1 else 0)) (fun z => (if Nat.beq z 3136 then 1 else 0)) (fun z => (if Nat.beq z 820 then 33 else 0)) (fun z => (if Nat.blt z 844 then (if Nat.beq z 16 then 65 else 0) else (if Nat.beq z 844 then 33 else 0))) (fun z => (if Nat.beq z 28 then 65 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 17 then 33 else 0)))) ((item8 i (fun z => (if Nat.beq z 2368 then 33 else 0)) (fun z => (if Nat.beq z 2368 then 33 else 0)) (fun z => (if Nat.beq z 3136 then 33 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 40 then 65 else 0)) (fun _ => 0) (fun _ => 0))) ((item8 i (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 52 then 65 else 0)) (fun z => (if Nat.beq z 2368 then 65 else 0)) (fun _ => 0))) ((item8 i (fun z => (if Nat.beq z 3136 then 65 else 0)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints7B0 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun _ => 0) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 1600 then 65 else 0) else (if Nat.beq z 2356 then 1 else 0))) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 1624 then 65 else 0) else (if Nat.beq z 2356 then 33 else 0))) (fun z => ((0x100000c0400 >>> (4 * (z % 17))) &&& 15) * 32 - 31) (fun z => ((0xb08800000d00000 >>> (5 * (z % 17))) &&& 31) * 32 - 31) (fun z => (if Nat.beq z 1600 then 129 else 0)) (fun z => (if Nat.blt z 1612 then (if Nat.beq z 1588 then 161 else 0) else (if Nat.beq z 1612 then 129 else 0))) (fun _ => 0))) ((item8 i (fun z => (if Nat.beq z 1600 then 161 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 1588 then 193 else 0)) (fun z => (if Nat.beq z 1624 then 193 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.blt z 1588 then (if Nat.beq z 41 then 1 else 0) else (if Nat.beq z 1588 then 225 else 0))) (fun z => (if Nat.blt z 1612 then (if Nat.beq z 41 then 33 else 0) else (if Nat.beq z 1612 then 225 else 0))))) ((item8 i (fun z => (if Nat.blt z 3148 then (if Nat.beq z 1600 then 257 else 0) else (if Nat.beq z 3148 then 1 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x20000 64) 0x9a0) >>> (4 * (z % 23))) &&& 15) * 32 - 31) (fun z => (if Nat.beq z 28 then 705 else 0)) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 1600 then 289 else 0) else (if Nat.beq z 3148 then 1 else 0))) (fun _ => 0) (fun z => (if Nat.blt z 3916 then (if Nat.beq z 1588 then 321 else 0) else (if Nat.beq z 3916 then 1 else 0))) (fun z => (if Nat.blt z 1613 then (if Nat.beq z 1589 then 33 else 0) else (if Nat.beq z 1613 then 1 else 0))) (fun z => (if Nat.blt z 3916 then (if Nat.beq z 1624 then 321 else 0) else (if Nat.beq z 3916 then 33 else 0))))) ((item8 i (fun z => (if Nat.blt z 820 then (if Nat.beq z 40 then 673 else 0) else (if Nat.beq z 820 then 417 else 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 808 then 449 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 40 then 705 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0xc000000 64) 0x8000000100080000) >>> (5 * (z % 23))) &&& 31) * 32 - 31))) ((item8 i (fun z => ((0x50009300 >>> (4 * (z % 11))) &&& 15) * 32 - 31) (fun z => ((0x6000a300 >>> (4 * (z % 11))) &&& 15) * 32 - 31) (fun z => ((0x70b000003000000 >>> (4 * (z % 17))) &&& 15) * 32 - 31) (fun z => ((0x22049000 >>> (5 * (z % 11))) &&& 31) * 32 - 31) (fun z => ((0x24051000 >>> (5 * (z % 11))) &&& 31) * 32 - 31) (fun z => ((0xb000000100098000 >>> (5 * (z % 23))) &&& 31) * 32 - 31) (fun _ => 0) (fun _ => 0))) ((item8 i (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 29 then 129 else 0)) (fun z => (if Nat.blt z 796 then (if Nat.beq z 28 then 833 else 0) else (if Nat.beq z 796 then 609 else 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 29 then 161 else 0)))) ((item8 i (fun z => (if Nat.blt z 796 then (if Nat.beq z 29 then 193 else 0) else (if Nat.beq z 796 then 641 else 0))) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 2380 then 193 else 0) else (if Nat.beq z 3928 then 129 else 0))) (fun z => (if Nat.beq z 4696 then 129 else 0)) (fun z => (if Nat.beq z 4696 then 161 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x7d80060000 64) 0x0) >>> (5 * (z % 47))) &&& 31) * 32 - 31) (fun _ => 0) (fun _ => 0) (fun _ => 0))) ((item8 i (fun _ => 0) (fun z => (if Nat.blt z 2368 then (if Nat.beq z 29 then 257 else 0) else (if Nat.beq z 2368 then 225 else 0))) (fun z => (if Nat.beq z 28 then 865 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 2368 then (if Nat.beq z 29 then 289 else 0) else (if Nat.beq z 2368 then 225 else 0))) (fun z => (if Nat.blt z 3136 then (if Nat.beq z 29 then 321 else 0) else (if Nat.beq z 3136 then 225 else 0))) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 2380 then 321 else 0) else (if Nat.beq z 3928 then 257 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xbe000a0000 64) 0x0) >>> (5 * (z % 47))) &&& 31) * 32 - 31))))

def hints7B8 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (if Nat.blt z 832 then (if Nat.beq z 40 then 929 else 0) else (if Nat.beq z 832 then 417 else 0))) (fun z => (if Nat.beq z 820 then 449 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.blt z 820 then (if Nat.beq z 29 then 353 else 0) else (if Nat.beq z 820 then 481 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x1c00000 64) 0x8000d) >>> (5 * (z % 29))) &&& 31) * 32 - 31) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 832 then 513 else 0) else (if Nat.beq z 3148 then 353 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x680128801f0000 64) 0x0) >>> (5 * (z % 25))) &&& 31) * 32 - 31))) ((item8 i (fun z => (if Nat.beq z 16 then 993 else 0)) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 832 then 545 else 0) else (if Nat.beq z 3148 then 353 else 0))) (fun _ => 0) (fun z => (if Nat.blt z 3916 then (if Nat.beq z 820 then 577 else 0) else (if Nat.beq z 3916 then 353 else 0))) (fun z => ((0xc00000001a0003c0 >>> (5 * (z % 17))) &&& 31) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2100000d00 64) 0x13000) >>> (6 * (z % 61))) &&& 63) * 32 - 31) (fun _ => 0) (fun _ => 0))) ((item8 i (fun z => (if Nat.beq z 16 then 1057 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 16 then 1089 else 0)) (fun z => (if Nat.beq z 808 then 609 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 820 then 609 else 0)) (fun _ => 0))) ((item8 i (fun z => (if Nat.beq z 808 then 641 else 0)) (fun z => (if Nat.blt z 844 then (if Nat.beq z 17 then 449 else 0) else (if Nat.beq z 844 then 641 else 0))) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 28 then 961 else 0) else (if Nat.beq z 3148 then 417 else 0))) (fun z => (if Nat.beq z 28 then 993 else 0)) (fun z => ((0x3a100f >>> (6 * (z % 13))) &&& 63) * 32 - 31) (fun _ => 0) (fun z => (if Nat.beq z 40 then 1057 else 0)) (fun _ => 0))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 64 then 1089 else 0)) (fun z => (if Nat.beq z 2370 then 449 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 2368 then (if Nat.beq z 17 then 513 else 0) else (if Nat.beq z 2368 then 481 else 0))) (fun z => (if Nat.blt z 856 then (if Nat.beq z 16 then 1121 else 0) else (if Nat.beq z 856 then 609 else 0))) (fun z => (if Nat.blt z 2368 then (if Nat.beq z 17 then 545 else 0) else (if Nat.beq z 2368 then 481 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x15002600000 64) 0x1000000) >>> (5 * (z % 29))) &&& 31) * 32 - 31))) ((item8 i (fun _ => 0) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 2380 then 577 else 0) else (if Nat.beq z 3928 then 513 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x1390001200000000 64) 0x0) >>> (6 * (z % 47))) &&& 63) * 32 - 31) (fun z => (if Nat.beq z 1600 then 641 else 0)) (fun z => (if Nat.blt z 1590 then (if Nat.beq z 55 then 609 else 0) else (if Nat.beq z 1590 then 641 else 0))) (fun z => (if Nat.blt z 832 then (if Nat.beq z 52 then 929 else 0) else (if Nat.beq z 832 then 673 else 0))) (fun _ => 0) (fun z => (if Nat.beq z 832 then 705 else 0)))) ((item8 i (fun z => (if Nat.beq z 832 then 737 else 0)) (fun z => (if Nat.blt z 844 then (if Nat.beq z 820 then 769 else 0) else (if Nat.beq z 844 then 737 else 0))) (fun z => (if Nat.beq z 832 then 769 else 0)) (fun z => (if Nat.beq z 820 then 801 else 0)) (fun z => (if Nat.beq z 856 then 801 else 0)) (fun _ => 0) (fun _ => 0) (fun _ => 0))) ((item8 i (fun z => (if Nat.beq z 808 then 833 else 0)) (fun z => (if Nat.beq z 820 then 833 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 808 then 865 else 0)) (fun z => (if Nat.beq z 808 then 897 else 0)) (fun z => (if Nat.beq z 820 then 865 else 0)) (fun z => (if Nat.beq z 820 then 897 else 0)) (fun _ => 0))))

def hints7B16 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 1576 then 705 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 40 then 961 else 0) else (if Nat.beq z 3148 then 673 else 0))) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 40 then 993 else 0) else (if Nat.beq z 1576 then 705 else 0))) (fun z => (if Nat.blt z 3916 then (if Nat.beq z 40 then 1025 else 0) else (if Nat.beq z 3916 then 673 else 0))) (fun _ => 0) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 28 then 1057 else 0) else (if Nat.beq z 1600 then 705 else 0))))) ((item8 i (fun z => (if Nat.beq z 28 then 1089 else 0)) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 1600 then 705 else 0)) (fun _ => 0))) ((item8 i (fun _ => 0) (fun _ => 0) (fun z => (if Nat.blt z 856 then (if Nat.beq z 796 then 865 else 0) else (if Nat.beq z 856 then 833 else 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 797 then 737 else 0)))) ((item8 i (fun z => (if Nat.blt z 796 then (if Nat.beq z 28 then 1121 else 0) else (if Nat.beq z 796 then 865 else 0))) (fun z => (if Nat.beq z 796 then 897 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 797 then 769 else 0)) (fun z => (if Nat.beq z 797 then 801 else 0)) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 2380 then 801 else 0) else (if Nat.beq z 3928 then 737 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x3a00680 64) 0xc8000) >>> (5 * (z % 19))) &&& 31) * 32 - 31) (fun _ => 0))) ((item8 i (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 64 then 961 else 0) else (if Nat.beq z 3148 then 929 else 0))) (fun z => (if Nat.beq z 64 then 993 else 0)) (fun z => (if Nat.blt z 3916 then (if Nat.beq z 52 then 1025 else 0) else (if Nat.beq z 3916 then 929 else 0))))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 64 then 1057 else 0)) (fun z => (if Nat.beq z 64 then 1089 else 0)) (fun z => (if Nat.beq z 40 then 1121 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 52 then 1121 else 0)) (fun z => (if Nat.beq z 796 then 1057 else 0)))) ((item8 i (fun z => (if Nat.beq z 856 then 1089 else 0)) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 796 then 1057 else 0) else (if Nat.beq z 1600 then 993 else 0))) (fun z => (if Nat.beq z 2368 then 993 else 0)) (fun z => (if Nat.blt z 3917 then (if Nat.beq z 2370 then 1025 else 0) else (if Nat.beq z 3917 then 961 else 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))) (fun _ => 0))

def hints7 (i : Nat) : Nat → Nat := (item8 (i >>> 6) (hints7B0 i) (hints7B8 i) (hints7B16 i) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints8B0 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (if Nat.beq z 1576 then 705 else 0)) (fun z => (if Nat.beq z 28 then 4097 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft 0x41006400000000 64) 0x100000000003700) >>> (7 * (z % 17))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1624 then (if Nat.beq z 1612 then 833 else 0) else (if Nat.beq z 1624 then 801 else 0))) (fun z => (if Nat.beq z 1612 then 865 else 0)) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 820 then 2081 else 0) else (if Nat.beq z 1600 then 897 else 0))))) ((item8 i (fun z => (if Nat.blt z 3928 then (if Nat.beq z 1624 then 929 else 0) else (if Nat.beq z 3928 then 1 else 0))) (fun z => ((0x70007c0000003780 >>> (7 * (z % 11))) &&& 127) * 32 - 31) (fun z => (if Nat.beq z 4696 then 1 else 0)) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 820 then 2113 else 0) else (if Nat.beq z 2356 then 385 else 0))) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 820 then 2145 else 0) else (if Nat.beq z 2356 then 417 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8000400 64) 0x11400000100) 64) 0xf) >>> (7 * (z % 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 64) 0x40008c8000000400) 64) 0x6640000000000) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2100001 64) 0x1000180000000080) >>> (6 * (z % 17))) &&& 63) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x1 64) 0x28401c00000220c0) >>> (6 * (z % 17))) &&& 63) * 32 - 31) (fun z => (if Nat.beq z 2394 then 225 else 0)) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 28 then 4129 else 0) else (if Nat.beq z 2356 then 577 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x2200001 64) 0x4000240000000080) >>> (6 * (z % 17))) &&& 63) * 32 - 31) (fun z => (if Nat.beq z 2394 then 289 else 0)) (fun z => (if Nat.beq z 2356 then 641 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0xb01 64) 0x6000000002023000) >>> (6 * (z % 17))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x3000000004 64) 0x17) >>> (5 * (z % 31))) &&& 31) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x1 64) 0x80000000038c000c) >>> (6 * (z % 23))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24 64) 0x4000000008300) 64) 0x47000011) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x84122400 64) 0x4800250500) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft 0x8500 64) 0x49000013) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25140094000000 64) 0x0) 64) 0x100000000000) >>> (7 * (z % 53))) &&& 127) * 32 - 31) (fun _ => 0) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 820 then 2369 else 0) else (if Nat.beq z 2356 then 641 else 0))))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x980130000580 64) 0x40000000) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4d000 64) 0x0) 64) 0x5f7000000284) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x4e00000000180000 64) 0x860526000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 28 then 4289 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 2380 then (if Nat.beq z 808 then 2497 else 0) else (if Nat.beq z 2380 then 385 else 0))) (fun z => ((0x280e6c00000 >>> (7 * (z % 11))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x88005100 64) 0x13) >>> (8 * (z % 17))) &&& 255) * 32 - 31))) ((item8 i (fun z => ((0x29156e00000 >>> (7 * (z % 11))) &&& 127) * 32 - 31) (fun z => (if Nat.beq z 1600 then 1217 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x89005300 64) 0x280000) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 28 then 4385 else 0) else (if Nat.beq z 1600 then 1281 else 0))) (fun z => (if Nat.beq z 1600 then 1313 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x600000000 64) 0x1a00002b) >>> (6 * (z % 25))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x28000000059500 64) 0x1e4000) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1612 then (if Nat.beq z 1588 then 1409 else 0) else (if Nat.beq z 1612 then 1281 else 0))))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x2a01d80005c000 64) 0x0) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => ((0x1dc0270001780 >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x700000000000 64) 0x1b00002bc00) >>> (6 * (z % 23))) &&& 63) * 32 - 31) (fun z => (if Nat.blt z 41 then (if Nat.beq z 29 then 865 else 0) else (if Nat.beq z 41 then 225 else 0))) (fun z => (if Nat.beq z 808 then 2689 else 0)) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 88 then 3745 else 0)))) ((item8 i (fun z => (if Nat.blt z 808 then (if Nat.beq z 88 then 3777 else 0) else (if Nat.beq z 808 then 2721 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xf40000000000 64) 0x570000000000002c) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (if Nat.beq z 1600 then 1409 else 0)) (fun z => (if Nat.beq z 1600 then 1441 else 0)) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 28 then 4417 else 0) else (if Nat.beq z 1600 then 1473 else 0))) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 41 then 257 else 0) else (if Nat.beq z 1600 then 1505 else 0))) (fun z => (if Nat.beq z 41 then 289 else 0)) (fun _ => 0))))

def hints8B8 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (if Nat.beq z 808 then 2785 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x5 64) 0xd900000310000000) >>> (7 * (z &&& 15))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 64) 0xc400000000) 64) 0x74000b400000) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (if Nat.beq z 28 then 4449 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 28 then 4481 else 0)) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft 0x2c 64) 0x6000000032000) >>> (6 * (z % 47))) &&& 63) * 32 - 31))) ((item8 i (fun z => ((0x700000000006900 >>> (4 * (z % 23))) &&& 15) * 32 - 31) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 1600 then 1601 else 0) else (if Nat.beq z 5476 then 161 else 0))) (fun z => (if Nat.blt z 1601 then (if Nat.beq z 1589 then 289 else 0) else (if Nat.beq z 1601 then 225 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x33000000d0 64) 0x7000000) >>> (6 * (z % 19))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00008e00000000 64) 0x0) 64) 0x7900003500000000) 64) 0x3200000000070000) >>> (8 * ((z + (z >>> 6)) &&& 31))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 1600 then 1633 else 0) else (if Nat.beq z 5476 then 257 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2c000000 64) 0x1a800003d) 64) 0x4800000000) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1625 then (if Nat.beq z 1589 then 353 else 0) else (if Nat.beq z 1625 then 321 else 0))))) ((item8 i (fun z => (if Nat.blt z 2380 then (if Nat.beq z 1600 then 1697 else 0) else (if Nat.beq z 2380 then 385 else 0))) (fun _ => 0) (fun z => ((0x8f371300000000 >>> (8 * (z % 11))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 28 then 4577 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 1600 then 1761 else 0)) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 28 then 4609 else 0) else (if Nat.beq z 1600 then 1793 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xf011000000e8000 64) 0x1e000000000) >>> (6 * (z % 23))) &&& 63) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x3800000000 64) 0x37800000680) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xf801db900000 64) 0x0) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => ((0x1ec0380001e00 >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x40000000001 64) 0x2000f4000000003a) >>> (6 * (z % 31))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x1 64) 0xf000009800d00000) >>> (5 * (z % 17))) &&& 31) * 32 - 31) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 88 then 3905 else 0)))) ((item8 i (fun z => (if Nat.blt z 1600 then (if Nat.beq z 40 then 4001 else 0) else (if Nat.beq z 1600 then 1857 else 0))) (fun z => (if Nat.beq z 1600 then 1889 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0xf00 64) 0x50000000000003d) >>> (6 * (z &&& 31))) &&& 63) * 32 - 31) (fun z => (if Nat.blt z 89 then (if Nat.beq z 41 then 641 else 0) else (if Nat.beq z 89 then 417 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x3e00000000000f00 64) 0x580000000000000) >>> (6 * (z &&& 31))) &&& 63) * 32 - 31) (fun z => ((0x5c1000000001e1 >>> (5 * (z % 31))) &&& 31) * 32 - 31) (fun z => ((0xf80000000610000 >>> (6 * (z % 19))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x58 64) 0x1100000003f000) >>> (6 * (z % 47))) &&& 63) * 32 - 31))) ((item8 i (fun z => ((0x8ca8005c00 >>> (5 * (z % 11))) &&& 31) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x5400000000 64) 0x38000000980) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x927c3f1800 64) 0x120040) >>> (8 * ((z + (z >>> 3)) % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x58000000 64) 0x20000003f) 64) 0xa000000000) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xb000 64) 0x5c0006000) >>> (5 * (z % 23))) &&& 31) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x1a0000 64) 0x83001e) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => ((0x1b84005b00001900 >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 2394 then 865 else 0)))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x82 64) 0x855c0000001f0000) >>> (8 * (z % 11))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x195d00001d00 64) 0x8600000000000000) 64) 0x0) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x8c0000000000005f 64) 0x1f0000880000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x890000 64) 0x62000000001a) >>> (8 * (z % 11))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 100 then 4385 else 0) else (if Nat.beq z 5476 then 801 else 0))) (fun z => (if Nat.beq z 5476 then 833 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b5e006300 64) 0x1d0000) 64) 0x87008e000000) 64) 0x0) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 88 then 4417 else 0)))) ((item8 i (fun z => (if Nat.blt z 2380 then (if Nat.beq z 52 then 4545 else 0) else (if Nat.beq z 2380 then 961 else 0))) (fun z => (if Nat.blt z 4708 then (if Nat.beq z 76 then 4609 else 0) else (if Nat.beq z 4708 then 929 else 0))) (fun z => (if Nat.blt z 42 then (if Nat.beq z 40 then 4641 else 0) else (if Nat.beq z 42 then 4577 else 0))) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 808 then 3169 else 0) else (if Nat.beq z 1576 then 1697 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x2a9c 64) 0xe00) >>> (6 * (z % 25))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x29003996000000 64) 0x2800000000) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2498003a0000 64) 0x2000) 64) 0x2b00210000) 64) 0x650000) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x99003b002c 64) 0x0) 64) 0x2d00009300) 64) 0x660000) >>> (8 * (z % 31))) &&& 255) * 32 - 31))))

def hints8B16 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => ((0xb80000000bfc >>> (6 * ((z + (z >>> 6)) &&& 15))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x259c003d0000 64) 0x2000) 64) 0x3000220000) 64) 0x670000) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9d00006800 64) 0x3100) 64) 0x23003e0000) 64) 0x2026) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1576 then 1729 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x3f03384000000 64) 0x23000032000) >>> (6 * (z % 19))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000000 64) 0x0) 64) 0x35) 64) 0x93000000) 64) 0x2234000000002300) >>> (8 * (z % 67))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 808 then 3329 else 0) else (if Nat.beq z 1576 then 1729 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x292624963f006a00 64) 0x2700000000000000) >>> (8 * ((z + (z >>> 9)) &&& 15))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2500006b00 64) 0x992d260000) 64) 0x400000) 64) 0x2f) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3600000 64) 0x509c00000000) 64) 0x18b25600000) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcc000002b0000 64) 0x2900000000) 64) 0x2a000000) >>> (6 * (z % 73))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd000000300000 64) 0x2d00000000) 64) 0x2e000000) >>> (6 * (z % 73))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbc0000001a800 64) 0x2c01b4000000) 64) 0x0) 64) 0x18b00000000) >>> (7 * (z % 43))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 89 then (if Nat.beq z 41 then 1729 else 0) else (if Nat.beq z 89 then 1697 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xe7800000 64) 0xfbfe80000) >>> (6 * (z % 25))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d80000 64) 0x0) 64) 0x3c7b000000001f00) >>> (7 * (z % 23))) &&& 127) * 32 - 31))) ((item8 i (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun z => (if Nat.beq z 28 then 5185 else 0)) (fun z => (if Nat.beq z 796 then 2433 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 28 then 5217 else 0)) (fun _ => 0))) ((item8 i (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft 0x4100000000005b 64) 0xa60000) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x5c 64) 0xa50000a70000) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x410000004200 64) 0xa800000000000000) 64) 0x5d00000000000000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 844 then 2977 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0xa90000005f000000 64) 0xaa00) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 844 then (if Nat.beq z 832 then 3073 else 0) else (if Nat.beq z 844 then 3041 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42000000620000 64) 0xab00) 64) 0x6300005800) >>> (8 * (z % 23))) &&& 255) * 32 - 31))) ((item8 i (fun z => (if Nat.blt z 2380 then (if Nat.beq z 1576 then 2497 else 0) else (if Nat.beq z 2380 then 2113 else 0))) (fun z => ((0x6400022000002800 >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 16 then 5601 else 0) else (if Nat.beq z 1576 then 2561 else 0))) (fun z => (if Nat.beq z 1576 then 2593 else 0)) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 832 then 3169 else 0) else (if Nat.beq z 3148 then 2113 else 0))) (fun _ => 0) (fun z => (if Nat.blt z 1636 then (if Nat.beq z 16 then 5633 else 0) else (if Nat.beq z 1636 then 2625 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x23c500000 64) 0x65) >>> (7 * (z &&& 15))) &&& 127) * 32 - 31))) ((item8 i (fun z => ((0x440000a54300 >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xac00 64) 0x66540000) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4600024000 64) 0x650000000000) 64) 0x2d80000000000000) 64) 0x67) >>> (7 * (z % 41))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2e00000218001240 64) 0x0) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1636 then (if Nat.beq z 28 then 5505 else 0) else (if Nat.beq z 1636 then 2689 else 0))) (fun _ => 0) (fun z => (if Nat.blt z 1624 then (if Nat.beq z 28 then 5537 else 0) else (if Nat.beq z 1624 then 2721 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x57000000 64) 0x66000000af000000) >>> (8 * (z % 25))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x67000004a00000 64) 0x8a00000) >>> (7 * (z % 17))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 89 then (if Nat.beq z 29 then 2369 else 0) else (if Nat.beq z 89 then 2145 else 0))) (fun z => (if Nat.beq z 1624 then 2785 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x59000000001300 64) 0xd114000) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x1362 64) 0x8000000460000041) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2ec6000005a00000 64) 0x1a004e0000000) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => ((0xb24951000000 >>> (8 * (z % 11))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x5200034 64) 0x800000000000004b) >>> (7 * (z % 17))) &&& 127) * 32 - 31))) ((item8 i (fun z => ((0x6900b30000490000 >>> (8 * (z % 11))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x4c0047 64) 0x6a00000000ad0000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4d004a4700a60000 64) 0x48) 64) 0x0) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => ((0x4b0000a74900 >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4800000000 64) 0xae0000ac004e00b4) 64) 0x6b) 64) 0x6a0000000000) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b0000004a00 64) 0x0) 64) 0x4c000000) 64) 0xaf0000000000) >>> (8 * (z % 73))) &&& 255) * 32 - 31) (fun z => ((0x4c4d4e000000a800 >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 17 then 2977 else 0)))))

def hints8B24 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun _ => 0) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x500000a90000 64) 0x4f) 64) 0x0) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2f809e0000000000 64) 0x510000000) >>> (7 * (z % 37))) &&& 127) * 32 - 31) (fun _ => 0) (fun z => (if Nat.blt z 89 then (if Nat.beq z 41 then 2593 else 0) else (if Nat.beq z 89 then 2529 else 0))) (fun z => ((0x520000aa5100 >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 17 then 3041 else 0)))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 17 then 3073 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x540000ab0000 64) 0x5753) 64) 0x0) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6c000 64) 0x3155a60000000000) 64) 0x2c800000000) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6c0 64) 0x0) 64) 0x3180016800001580) 64) 0x2a0001b4000) >>> (7 * (z % 31))) &&& 127) * 32 - 31) (fun z => ((0x58aa000000158000 >>> (7 * (z % 9))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6d000 64) 0x2c) 64) 0xaf64000) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x840 64) 0x2c800002d) 64) 0x0) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x5fb2000000 64) 0xb0005e0000005c) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 28 then 5697 else 0) else (if Nat.beq z 3148 then 2913 else 0))) (fun z => (if Nat.blt z 1636 then (if Nat.beq z 76 then 5633 else 0) else (if Nat.beq z 1636 then 3105 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5d0000 64) 0xb400006300) 64) 0x5b00006000000000) 64) 0x0) 64) 0x0) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1578 then 3073 else 0)) (fun z => (if Nat.blt z 89 then (if Nat.beq z 17 then 3329 else 0) else (if Nat.beq z 89 then 3169 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x3500000006800000 64) 0x1976000000000) >>> (7 * (z % 37))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x358000033ed00000 64) 0xcda0000) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31))) ((item8 i (fun z => (if Nat.beq z 846 then 4065 else 0)) (fun z => (if Nat.blt z 90 then (if Nat.beq z 40 then 5217 else 0) else (if Nat.beq z 90 then 5185 else 0))) (fun z => (if Nat.blt z 820 then (if Nat.beq z 798 then 4065 else 0) else (if Nat.beq z 820 then 4097 else 0))) (fun z => (if Nat.beq z 66 then 5185 else 0)) (fun z => (if Nat.beq z 834 then 4097 else 0)) (fun z => (if Nat.beq z 66 then 5217 else 0)) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 52 then 5249 else 0) else (if Nat.beq z 2356 then 3521 else 0))) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 844 then 4129 else 0) else (if Nat.beq z 2356 then 3553 else 0))))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6e0084 64) 0x0) 64) 0xa6830000000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft 0x85700000 64) 0xa700) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6e000000000000 64) 0x86a8000000) 64) 0x0) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 844 then 4289 else 0)) (fun z => (if Nat.blt z 2380 then (if Nat.beq z 40 then 5377 else 0) else (if Nat.beq z 2380 then 3521 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaa88 64) 0x70000000) 64) 0x8f000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 844 then (if Nat.beq z 40 then 5441 else 0) else (if Nat.beq z 844 then 4353 else 0))))) ((item8 i (fun z => (if Nat.beq z 844 then 4385 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 820 then 4417 else 0)) (fun z => (if Nat.beq z 844 then 4449 else 0)) (fun z => (if Nat.beq z 844 then 4481 else 0)) (fun z => (if Nat.beq z 832 then 4513 else 0)) (fun z => (if Nat.beq z 844 then 4577 else 0)) (fun z => (if Nat.beq z 844 then 4609 else 0)))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 832 then 4641 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x1dc07b00000 64) 0x760000000) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x9300007c00000000 64) 0x79000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x7e00000000 64) 0x937a000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 856 then 4705 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 796 then 5089 else 0)))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 832 then 4737 else 0)) (fun z => (if Nat.beq z 832 then 4769 else 0)) (fun z => (if Nat.blt z 832 then (if Nat.beq z 796 then 5121 else 0) else (if Nat.beq z 832 then 4801 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x94000000007100 64) 0x98) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7c0000 64) 0x96) 64) 0x99ac0000) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x7d009a 64) 0x97000000) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun _ => 0))))

def hints8B32 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x9b000000009500 64) 0x7800000000000000) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x7200009c 64) 0x98000000) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 40 then 5505 else 0)) (fun z => (if Nat.blt z 1624 then (if Nat.beq z 40 then 5537 else 0) else (if Nat.beq z 1624 then 3777 else 0))) (fun z => ((0x7e0099af >>> (8 * ((z + (z >>> 9)) &&& 7))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 832 then 4897 else 0) else (if Nat.beq z 1576 then 4033 else 0))) (fun _ => 0) (fun z => (if Nat.beq z 832 then 4929 else 0)))) ((item8 i (fun z => (if Nat.blt z 1577 then (if Nat.beq z 832 then 4961 else 0) else (if Nat.beq z 1577 then 3649 else 0))) (fun _ => 0) (fun z => (if Nat.beq z 1624 then 3809 else 0)) (fun z => (if Nat.blt z 1577 then (if Nat.beq z 820 then 4993 else 0) else (if Nat.beq z 1577 then 3681 else 0))) (fun z => (if Nat.blt z 1577 then (if Nat.beq z 856 then 4993 else 0) else (if Nat.beq z 1577 then 3713 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x740071 64) 0x9e00000000000000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x7100000 64) 0x39800000072) >>> (7 * (z % 17))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7200000000 64) 0x7d750000) 64) 0xa2000000009f) 64) 0x9e0000000000) >>> (8 * (z % 29))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7f00000000000000 64) 0x9f00000074730000) 64) 0x0) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 857 then (if Nat.beq z 821 then 3713 else 0) else (if Nat.beq z 857 then 3681 else 0))) (fun z => (if Nat.beq z 844 then 5089 else 0)) (fun z => (if Nat.beq z 844 then 5121 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 832 then 5153 else 0)) (fun z => (if Nat.beq z 821 then 3745 else 0)) (fun z => (if Nat.beq z 821 then 3777 else 0)))) ((item8 i (fun z => (if Nat.beq z 821 then 3809 else 0)) (fun z => (if Nat.blt z 821 then (if Nat.beq z 809 then 3873 else 0) else (if Nat.beq z 821 then 3841 else 0))) (fun z => (if Nat.beq z 821 then 3905 else 0)) (fun z => (if Nat.blt z 821 then (if Nat.beq z 809 then 4001 else 0) else (if Nat.beq z 821 then 3937 else 0))) (fun z => (if Nat.blt z 821 then (if Nat.beq z 809 then 4033 else 0) else (if Nat.beq z 821 then 3969 else 0))) (fun z => (if Nat.beq z 5476 then 4065 else 0)) (fun z => (if Nat.beq z 4696 then 4097 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88000000000000 64) 0x87b08c0000) 64) 0x820000) >>> (8 * (z % 29))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x8a009100000000 64) 0xb1008900000000) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1624 then 4417 else 0)) (fun z => (if Nat.blt z 3148 then (if Nat.beq z 1576 then 4545 else 0) else (if Nat.beq z 3148 then 4129 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x8d009200008e00 64) 0x0) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x85 64) 0xb38f0000) 64) 0x0) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 4708 then (if Nat.beq z 1612 then 4385 else 0) else (if Nat.beq z 4708 then 4161 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x860000b200b400 64) 0x88009200000000) 64) 0x840000000085) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1624 then 4417 else 0)))) ((item8 i (fun z => (if Nat.blt z 4708 then (if Nat.beq z 844 then 5121 else 0) else (if Nat.beq z 4708 then 4705 else 0))) (fun z => (if Nat.blt z 810 then (if Nat.beq z 808 then 5153 else 0) else (if Nat.beq z 810 then 5089 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x980000 64) 0x9e0000009d000000) 64) 0x95970000000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9b00000000 64) 0x9f000000009a0000) 64) 0x0) 64) 0x9d9c00000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun _ => 0) (fun z => (if Nat.beq z 4696 then 5217 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 2380 then (if Nat.beq z 1576 then 5377 else 0) else (if Nat.beq z 2380 then 5249 else 0))))) ((item8 i (fun z => (if Nat.blt z 1576 then (if Nat.beq z 76 then 5601 else 0) else (if Nat.beq z 1576 then 5409 else 0))) (fun z => (if Nat.blt z 1636 then (if Nat.beq z 76 then 5633 else 0) else (if Nat.beq z 1636 then 5441 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xaa000000b2 64) 0xb30000000000a7) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xa800000000a600 64) 0xb4) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 53 then (if Nat.beq z 41 then 5569 else 0) else (if Nat.beq z 53 then 5473 else 0))) (fun z => (if Nat.blt z 67 then (if Nat.beq z 53 then 5537 else 0) else (if Nat.beq z 67 then 5505 else 0))) (fun _ => 0) (fun _ => 0))) (fun _ => 0))

def hints8 (i : Nat) : Nat → Nat := (item8 (i >>> 6) (hints8B0 i) (hints8B8 i) (hints8B16 i) (hints8B24 i) (hints8B32 i) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints9B0 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => ((0x91040003 >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun _ => 0) (fun z => (if Nat.beq z 832 then 4641 else 0)) (fun z => (if Nat.beq z 832 then 4673 else 0)) (fun z => (if Nat.blt z 3136 then (if Nat.beq z 1576 then 737 else 0) else (if Nat.beq z 3136 then 1 else 0))) (fun z => (if Nat.blt z 856 then (if Nat.beq z 820 then 4769 else 0) else (if Nat.beq z 856 then 4673 else 0))) (fun z => ((0x940097000000da >>> (8 * (z &&& 7))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 1600 then (if Nat.beq z 40 then 6977 else 0) else (if Nat.beq z 1600 then 33 else 0))))) ((item8 i (fun z => (if Nat.blt z 846 then (if Nat.beq z 40 then 7009 else 0) else (if Nat.beq z 846 then 4705 else 0))) (fun z => (if Nat.blt z 1614 then (if Nat.beq z 40 then 7041 else 0) else (if Nat.beq z 1614 then 33 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x1000000 64) 0x9500000000002200) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 832 then 4769 else 0)) (fun z => (if Nat.blt z 846 then (if Nat.beq z 40 then 7073 else 0) else (if Nat.beq z 846 then 4801 else 0))) (fun z => (if Nat.beq z 1600 then 65 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 1576 then 1729 else 0)))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 820 then 4865 else 0)) (fun z => (if Nat.beq z 1600 then 97 else 0)) (fun z => (if Nat.beq z 1576 then 2305 else 0)) (fun z => (if Nat.beq z 1576 then 2369 else 0)) (fun z => (if Nat.beq z 1576 then 2529 else 0)) (fun z => (if Nat.beq z 844 then 4865 else 0)) (fun z => (if Nat.beq z 1576 then 2817 else 0)))) ((item8 i (fun z => (if Nat.beq z 1576 then 3009 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 53 then 1 else 0) else (if Nat.beq z 1576 then 3233 else 0))) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 1576 then 3329 else 0) else (if Nat.beq z 3928 then 1 else 0))) (fun z => (if Nat.beq z 1576 then 3361 else 0)) (fun z => (if Nat.blt z 4696 then (if Nat.beq z 1576 then 3457 else 0) else (if Nat.beq z 4696 then 1 else 0))) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 28 then 9153 else 0) else (if Nat.beq z 5476 then 33 else 0))) (fun _ => 0))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6e0000050000 64) 0x6006f00) 64) 0x900000000) 64) 0x9ae1000000) 64) 0x0) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x70 64) 0x700e200000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdf00 64) 0xe300009b00000000) 64) 0x0) 64) 0xe0000a00000071) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5 64) 0xe400009c00007200) 64) 0x8000000) 64) 0xb00000000) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa0000e600 64) 0xec79000000000000) 64) 0x9e) 64) 0xe7000000000073) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xea76000000e97500 64) 0x400000000006) >>> (8 * (z % 17))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe8000000 64) 0x0) 64) 0x87400000600) 64) 0x9d00a00000410000) 64) 0x77000000000000) 64) 0xe5ebee0000780000) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7a000000 64) 0xf10000) 64) 0x7b000000eff0) 64) 0xf20000000000000b) 64) 0x900) >>> (8 * (z % 37))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa3000a000240000 64) 0x4c000000) 64) 0x1100000900000000) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa400290025 64) 0x840000160000) 64) 0x45000000000000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7c00 64) 0xc00000000a5) 64) 0x5100000000000000) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 820 then 5281 else 0) else (if Nat.beq z 2356 then 2593 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x1580 64) 0x1f552d) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f6005380 64) 0x15c000000) 64) 0x24200001f8562c) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1afd 64) 0x0) 64) 0x6e000000a858) 64) 0x7f00002e000000) 64) 0x0) 64) 0xe000000000010) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xa90d000000590000 64) 0xdf0000000c000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2f0000000000 64) 0xf40080003000) 64) 0xaa007e0000fe00) 64) 0x5a) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10000000007d0 64) 0x0) 64) 0x50898005b000300) 64) 0x1900000000000) 64) 0x79a04620000) 64) 0x0) >>> (9 * (z % 53))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x37020000000000 64) 0x1fc000000000de0) 64) 0x1565c000000) 64) 0x1980000000000) 64) 0x208000000) 64) 0x3c0000000000011) >>> (9 * (z % 53))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x380000d0e 64) 0x9000000000) >>> (7 * (z &&& 15))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d0000 64) 0xac000000005d0c00) 64) 0x1371000000000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x206005680 64) 0x178000000) 64) 0x6a36) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (if Nat.beq z 2394 then 1729 else 0)) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 820 then 5537 else 0) else (if Nat.beq z 2356 then 3009 else 0))))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaf1c00000008200 64) 0x0) 64) 0x18000390000000f3) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1050000000000 64) 0x0) 64) 0x16) 64) 0x1d00000000020) 64) 0x1d) 64) 0x985ea00000000000) >>> (9 * (z % 47))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1070000000000 64) 0x1a7c00000012) 64) 0x2000f40000000004) 64) 0xe0031000003c0000) 64) 0x1020000000000000) 64) 0x2880000) >>> (9 * (z % 41))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3d090000000000 64) 0x0) 64) 0x16263002080) 64) 0x1f00000000000) 64) 0x0) 64) 0x380000000000014) >>> (9 * (z % 53))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x3 64) 0xf7c0000540000000) >>> (6 * (z &&& 15))) &&& 63) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200000 64) 0xb200000000640d00) 64) 0x1600000000000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x410000 64) 0xb3000040) >>> (8 * (z % 19))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5c0 64) 0x418000000072d) 64) 0x86180000) 64) 0x8400000000065) >>> (9 * (z % 31))) &&& 511) * 32 - 31))))

def hints9B8 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18 64) 0x0) 64) 0x22000000b5) 64) 0x660f000000050e00) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe40 64) 0x83000640) 64) 0x7ad) 64) 0x800000008e1a0000) 64) 0x8600000000067) >>> (9 * (z % 31))) &&& 511) * 32 - 31) (fun z => ((0x53002102723 >>> (9 * (z % 7))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x10000000680000 64) 0x170000000085484a) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x60014000 64) 0x2480000080000000) 64) 0x8e9) >>> (7 * (z % 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x900012c0 64) 0xa80) >>> (7 * (z &&& 15))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xe0130000000000 64) 0x6a00001600) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e8850 64) 0x12) 64) 0x400118006b000000) 64) 0x2684424000000) 64) 0x218981900) 64) 0x0) >>> (9 * (z % 53))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf50000000000 64) 0x47006c) 64) 0x8600004f141500) 64) 0x4e17) 64) 0x0) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb800000019000 64) 0x300000000000) 64) 0x2800000006d) >>> (7 * (z % 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7400005c80 64) 0x14c000000) 64) 0x24a000021c0000) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7dc0c00005d06 64) 0x80000001a0000010) 64) 0x8024c0000220542c) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbb00000000 64) 0x1b0000000000) 64) 0x69e10022001e1a) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xe21c0000000000 64) 0x1f00) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xbc200000006a0000 64) 0xe30000001d000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1d14000d704 64) 0x1180000) 64) 0x0) 64) 0x2200000000) 64) 0x0) 64) 0xc800b7002f4012) 64) 0x70006c3830000020) 64) 0x890000000000000) 64) 0x7f000000000) 64) 0x0) >>> (9 * (z % 79))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa50e 64) 0x6c5c0017c0000000) 64) 0xf07c0000000) 64) 0x3d0000001070) 64) 0x4200000ec012) 64) 0x8004140000000000) 64) 0x1000000004480) 64) 0x0) 64) 0x0) >>> (9 * ((z + (z >>> 9)) &&& 63))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22000000 64) 0x0) 64) 0x2100000000bf) 64) 0x6d2300000000e400) >>> (8 * (z % 29))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x240000000000 64) 0xe50000002500) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe6000000000000 64) 0x0) 64) 0x2659000051c3) 64) 0x2700) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc400730026000000 64) 0x28) 64) 0x5d00000000) 64) 0x4400000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x5f000052c5 64) 0x0) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc600000027000000 64) 0x8e000000000029) 64) 0x6400000000) 64) 0x4500000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7000000000000 64) 0x0) 64) 0x286a000053c7) 64) 0x2900) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d0e 64) 0x856000000000cb00) 64) 0x1d000000005e00) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2a 64) 0x2e00004800) 64) 0x4200) 64) 0x74000000002b) 64) 0x0) 64) 0xcc00008a0000) 64) 0x35) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x3b2c0000000000 64) 0xe90000003000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 64) 0x5a0000000000000) 64) 0x1d4000045c6200) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x150f 64) 0x4000000000000000) 64) 0x1d600004606400) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x4900f970000000 64) 0x180000001980) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x750000000000 64) 0x2e0000002c000000) 64) 0x3600000000) 64) 0x2d00000000008b4a) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x4b00fc00000000 64) 0x1c0006e01a00) >>> (7 * (z % 25))) &&& 127) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8c760000000000 64) 0x3300000030000000) 64) 0x8b3800000000) 64) 0x310000000000004c) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8d00390000000000 64) 0x24004d00) 64) 0x0) 64) 0x770000003300) 64) 0x32) 64) 0x4300008a) 64) 0xc02fcd0000000000) >>> (8 * (z % 73))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8b8000000000e 64) 0x0) 64) 0x1b1000000) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x118000008 64) 0x2000000000001a80) 64) 0x30400ce00) 64) 0x7200) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e0000003b000000 64) 0x4000000000) 64) 0x3c00000000008c4e) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25004f00 64) 0x3d00003e00) 64) 0x7800003a0000) 64) 0x4200000000000000) 64) 0xc200cf00008d0000) 64) 0x41) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x420000500043 64) 0xd00008) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xec440000000000 64) 0x4500) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0xed460000000000 64) 0x4700) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2500000004e00000 64) 0x26490000000) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1240 64) 0x2413) 64) 0xc000000000000000) 64) 0x1dc008d0009a50) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x795251000000 64) 0x53) 64) 0x5d00008e00) 64) 0x0) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xef540000000000 64) 0x5500) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e18 64) 0x4ae0000000000000) 64) 0x1e00000000b400) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6800 64) 0x0) 64) 0x577a0000000000) 64) 0x0) 64) 0x65000058) 64) 0x565e0000008f0000) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2b18 64) 0x8000000000000000) 64) 0x1e2000046cb600) >>> (9 * (z % 25))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x12000000 64) 0x3180000) 64) 0x2c6600034) 64) 0x8000000000002e00) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc80000014000000 64) 0x0) 64) 0x5fb20000001740) 64) 0x6a0000000) >>> (7 * (z % 37))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7b005b000000 64) 0x60000067005a5c) 64) 0x54006b0000) 64) 0x90000000008f0000) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5e0000 64) 0x0) 64) 0x46c0000001800000) >>> (9 * (z % 41))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x61000000650000 64) 0x0) 64) 0x6300000000000000) 64) 0x0) 64) 0x620000000055906c) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x16000000 64) 0x32800003380000) 64) 0x6600036) 64) 0x8000000000000000) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1a40 64) 0x341b) 64) 0x0) 64) 0x1e4008e000d66d) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd20000000009280 64) 0x0) 64) 0x1e4000038c8c0000) >>> (9 * (z % 25))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x908024c00699b 64) 0x80000001e8000000) 64) 0xe875) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1270000000003 64) 0x9000e20000000000) 64) 0x1dc006f38000e) 64) 0x6003d80000760000) 64) 0x2400092000000000) 64) 0x34400d4) >>> (9 * (z % 41))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0000035 64) 0x4000000002500091) 64) 0x0) >>> (9 * (z % 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x840000 64) 0x8e00007c00) 64) 0x870000d6000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10a000022800000 64) 0x1f9112) 64) 0xb000011e00000000) 64) 0x22) 64) 0xc000041801ae7f3e) 64) 0x8000000000000000) >>> (9 * (z % 47))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10c000000000004 64) 0x8000000000001132) 64) 0xc000000000002040) 64) 0x8d0000) 64) 0x8000000000041) 64) 0x23000d8000010600) >>> (9 * (z % 67))) &&& 511) * 32 - 31) (fun z => (if Nat.beq z 1600 then 4609 else 0)) (fun z => (if Nat.beq z 3928 then 4673 else 0)))))

def hints9B16 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (if Nat.beq z 3928 then 4641 else 0)) (fun z => (if Nat.beq z 796 then 5377 else 0)) (fun z => (if Nat.beq z 796 then 5537 else 0)) (fun z => (if Nat.beq z 3928 then 4641 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 4696 then 4641 else 0)) (fun z => (if Nat.blt z 4696 then (if Nat.beq z 2380 then 4865 else 0) else (if Nat.beq z 4696 then 4673 else 0))) (fun z => (if Nat.beq z 4696 then 4673 else 0)))) ((item8 i (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb500009200 64) 0x98000000000000) 64) 0x9500) 64) 0x0) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 796 then 5953 else 0) else (if Nat.beq z 3928 then 4737 else 0))) (fun z => (if Nat.beq z 796 then 5985 else 0)) (fun z => (if Nat.blt z 4696 then (if Nat.beq z 796 then 6081 else 0) else (if Nat.beq z 4696 then 4737 else 0))) (fun z => (if Nat.beq z 3928 then 4769 else 0)) (fun z => (if Nat.beq z 4696 then 4769 else 0)) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 28 then 9633 else 0) else (if Nat.beq z 5476 then 4801 else 0))))) ((item8 i (fun z => (if Nat.beq z 796 then 6145 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 796 then 6209 else 0)) (fun z => (if Nat.beq z 796 then 6273 else 0)) (fun _ => 0) (fun z => (if Nat.beq z 796 then 6337 else 0)) (fun z => (if Nat.beq z 3928 then 4833 else 0)) (fun z => (if Nat.beq z 796 then 6401 else 0)))) ((item8 i (fun _ => 0) (fun z => (if Nat.beq z 4696 then 4833 else 0)) (fun z => (if Nat.beq z 796 then 6465 else 0)) (fun z => (if Nat.beq z 3148 then 4865 else 0)) (fun z => (if Nat.beq z 796 then 6561 else 0)) (fun z => (if Nat.beq z 796 then 6625 else 0)) (fun _ => 0) (fun _ => 0))) ((item8 i (fun _ => 0) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9 64) 0xb000026000988000) 64) 0x6880) 64) 0x998013ad24f) 64) 0x0) >>> (9 * (z % 29))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa00 64) 0x350000) 64) 0x4f8000000000000) 64) 0x35401320000) 64) 0x1669c69) 64) 0x80000009a0013400) >>> (9 * (z % 37))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c000000000 64) 0x142a9000014ac300) 64) 0x14400) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb70000000000 64) 0xd100) 64) 0xac0000a3c4) 64) 0xa1c000000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xae0000a6c5 64) 0xc100000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd600b800a2000000 64) 0xc6000000000000) 64) 0xb2000000c2) 64) 0xa400000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c400000000 64) 0x146000000000c700) 64) 0x14800) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb9a6a5000000 64) 0xd6d200) 64) 0x0) 64) 0xac000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x53800013 64) 0x5000000000000000) 64) 0x554c800000000) 64) 0xcb58) 64) 0x0) >>> (9 * (z % 37))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcc00000000d700 64) 0xa7ba0000000000) 64) 0xd300) 64) 0xb40000a8) 64) 0xad000000000000) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbba800000000 64) 0x9a0000ab) 64) 0xb500) 64) 0xb100000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbc0000000000 64) 0x9b0000ac) 64) 0xae0000) 64) 0xb2a9000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xaa000000b60000 64) 0xbd0000d7cd00) 64) 0xab0000c80000d400) 64) 0xaf00000000) 64) 0xd8) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x13 64) 0x60000000ce000016) 64) 0x6000000000005680) 64) 0x324000000) 64) 0x15e00) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbe000000b1cf 64) 0xb3000000d500) 64) 0xb0b4000000ca0000) 64) 0xd8) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbf0000000000 64) 0xb600009c000000) 64) 0xb5d00000b4000000) 64) 0x0) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4cc00000000 64) 0x16ebc0000172c700) 64) 0x17000) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9 64) 0xa8000000002e8000) 64) 0x0) 64) 0x4d000bd0000) 64) 0x5faee6c0000) 64) 0xbe000000000) >>> (9 * (z % 43))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9d0000c0 64) 0xc10000) 64) 0xc200000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9e000000 64) 0xc4c500000000) 64) 0xc30000000000c6c7) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9f0000c8 64) 0xc90000) 64) 0xca00000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcdd0a000cbce 64) 0xcccf00) 64) 0x0) >>> (8 * (z % 25))) &&& 255) * 32 - 31))) ((item8 i (fun z => (if Nat.beq z 796 then 8641 else 0)) (fun z => (if Nat.beq z 796 then 8737 else 0)) (fun z => (if Nat.beq z 796 then 8897 else 0)) (fun z => (if Nat.beq z 796 then 8929 else 0)) (fun z => (if Nat.beq z 796 then 8961 else 0)) (fun z => (if Nat.beq z 796 then 8993 else 0)) (fun z => (if Nat.beq z 796 then 9025 else 0)) (fun z => (if Nat.beq z 796 then 9057 else 0)))))

def hints9B24 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (if Nat.beq z 796 then 9089 else 0)) (fun z => (if Nat.beq z 3928 then 6913 else 0)) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 846 then 9121 else 0) else (if Nat.beq z 5476 then 6913 else 0))) (fun z => (if Nat.beq z 3148 then 7009 else 0)) (fun z => (if Nat.beq z 3148 then 7041 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 40 then 9633 else 0) else (if Nat.beq z 5476 then 6945 else 0))) (fun z => ((0xdb8f800011e >>> (9 * (z % 19))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xda000000000000 64) 0xd9db0000000000) 64) 0x0) 64) 0xdd00dcde00000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 4696 then (if Nat.beq z 834 then 9153 else 0) else (if Nat.beq z 4696 then 7041 else 0))) (fun z => (if Nat.beq z 3148 then 7073 else 0)) (fun _ => 0) (fun z => (if Nat.blt z 4696 then (if Nat.beq z 66 then 9633 else 0) else (if Nat.beq z 4696 then 7073 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe 64) 0x988000) 64) 0x7380000009000) 64) 0x1cb2376) 64) 0x0) >>> (9 * (z % 29))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4c 64) 0x80000003a4000000) 64) 0x7400242f0) >>> (9 * (z % 19))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4880000980000 64) 0x37dd6000000) 64) 0x75) 64) 0x39800f1) >>> (9 * (z % 31))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x3b8012400 64) 0x3b400f2) >>> (9 * (z % 19))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x39c00 64) 0xf292ccc013400000) 64) 0x70b880000000) 64) 0xeb0000000000) 64) 0x1c800003a4000) 64) 0x930000000000000) 64) 0x7180000000000) 64) 0x24e0000000000000) 64) 0x25000) >>> (9 * ((z + (z >>> 9)) &&& 63))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x118000000 64) 0x45) 64) 0xc000000000011b00) 64) 0x1e600) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4700 64) 0x7a00000000000) 64) 0x11a7a) 64) 0x8000000000000000) >>> (9 * (z % 37))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2280 64) 0x9480226008b0000) 64) 0x7b00) 64) 0x254000000000008a) 64) 0x800000000001ee00) >>> (9 * ((z + (z >>> 9)) &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44c00f90000 64) 0x1f00000) 64) 0x0) >>> (9 * (z % 19))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20 64) 0xafb0000000009a80) 64) 0xfe00) 64) 0x23800) >>> (9 * (z % 25))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10 64) 0xc000000000850000) 64) 0x12b003f000009480) 64) 0x1f400873f4000000) 64) 0x0) >>> (9 * (z % 29))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f9068a00 64) 0x11d00000000000) 64) 0x1fe00000000000) >>> (9 * (z % 23))) &&& 511) * 32 - 31) (fun z => (if Nat.blt z 833 then (if Nat.beq z 821 then 8385 else 0) else (if Nat.beq z 833 then 8161 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7d00 64) 0x22a0000000000000) 64) 0x21119000020200) >>> (9 * (z &&& 15))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fa00000000 64) 0xf68780000000000) 64) 0x2040000000000000) 64) 0x21200) >>> (9 * (z % 41))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a80102000 64) 0x42c00000) 64) 0xf) 64) 0x880c400000000025) 64) 0x80000001fe000000) 64) 0x0) 64) 0x21b2b) >>> (9 * (z % 47))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x118000000 64) 0x8180) 64) 0x13600) 64) 0x20800) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x42000007c802220 64) 0x106000000) 64) 0x9600) 64) 0x86424000000) 64) 0x0) >>> (9 * (z % 43))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x119000000 64) 0x8500) 64) 0x0) 64) 0x21600) >>> (9 * (z &&& 31))) &&& 511) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4480000004340 64) 0x0) 64) 0x86000000000) 64) 0xf7) >>> (9 * (z % 47))) &&& 511) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x880000000004580 64) 0x89000010f8880) 64) 0x438000000) 64) 0x4740000) >>> (9 * (z % 31))) &&& 511) * 32 - 31) (fun z => (if Nat.beq z 16 then 9857 else 0)) (fun z => (if Nat.beq z 16 then 9889 else 0)) (fun z => (if Nat.beq z 821 then 9601 else 0)) (fun z => (if Nat.blt z 4699 then (if Nat.beq z 1626 then 9665 else 0) else (if Nat.beq z 4699 then 9601 else 0))) (fun z => (if Nat.beq z 809 then 9665 else 0)) (fun _ => 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints9 (i : Nat) : Nat → Nat := (item8 (i >>> 6) (hints9B0 i) (hints9B8 i) (hints9B16 i) (hints9B24 i) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints10B0 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x4c00e00000 64) 0x80fe00000) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 4708 then (if Nat.beq z 832 then 4065 else 0) else (if Nat.beq z 4708 then 97 else 0))) (fun z => (if Nat.blt z 4708 then (if Nat.beq z 832 then 4097 else 0) else (if Nat.beq z 4708 then 65 else 0))) (fun z => ((0x90000c40f0000 >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => ((0x8200000030001800 >>> (8 * (z % 11))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 3174 then (if Nat.beq z 1576 then 1729 else 0) else (if Nat.beq z 3174 then 481 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x3800000019 64) 0x8300000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 4708 then (if Nat.beq z 832 then 4193 else 0) else (if Nat.beq z 4708 then 65 else 0))))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa 64) 0x0) 64) 0xc5) 64) 0x11000000000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 3136 then (if Nat.beq z 832 then 4225 else 0) else (if Nat.beq z 3136 then 801 else 0))) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 832 then 4257 else 0) else (if Nat.beq z 5476 then 65 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0x12 64) 0x400000087) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 832 then 4321 else 0) else (if Nat.beq z 5476 then 97 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3000000000000 64) 0xb0000001b00) 64) 0x68a0000000000) 64) 0x4000000050c41) >>> (8 * ((z + (z >>> 6)) &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x14000000000000 64) 0x450000005000001c) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 3174 then (if Nat.beq z 1576 then 2209 else 0) else (if Nat.beq z 3174 then 641 else 0))))) ((item8 i (fun z => (if Nat.blt z 3136 then (if Nat.beq z 1576 then 2241 else 0) else (if Nat.beq z 3136 then 897 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1280000000005000 64) 0x580) 64) 0xf000000000) >>> (7 * (z % 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8e00000080 64) 0x0) 64) 0x600000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8700 64) 0x1700000000000000) 64) 0x8f880000000006) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xc7 64) 0x9000000007) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8 64) 0xc8) 64) 0x1f) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700 64) 0x8) 64) 0x0) 64) 0xa0009) 64) 0xd000000c9000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x1f0000000000ca 64) 0xa00000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft 0x1c00000b 64) 0x8b00000000004d00) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1576 then 2465 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x4f0000001d 64) 0x8c00000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x520000001e 64) 0x8d000b0000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 4708 then (if Nat.beq z 832 then 4513 else 0) else (if Nat.beq z 4708 then 353 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd 64) 0x0) 64) 0xcb) 64) 0xf000000000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 5476 then (if Nat.beq z 832 then 4545 else 0) else (if Nat.beq z 5476 then 353 else 0))) (fun z => ((0x90000d000000cd >>> (8 * (z &&& 7))) &&& 255) * 32 - 31))) ((item8 i (fun z => (if Nat.beq z 1576 then 2625 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x540000 64) 0x0) 64) 0x18000093) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x9400005600001900 64) 0x0) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2000001a00 64) 0x95) >>> (8 * ((z + (z >>> 6)) &&& 63))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x9600005800001d00 64) 0x0) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x590000 64) 0xbe000000) 64) 0x9b) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1576 then 2881 else 0)) (fun z => (if Nat.beq z 1644 then 33 else 0)))) ((item8 i (fun z => (if Nat.blt z 3928 then (if Nat.beq z 820 then 4961 else 0) else (if Nat.beq z 3928 then 545 else 0))) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 64 then 5953 else 0) else (if Nat.beq z 1576 then 2913 else 0))) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 64 then 5985 else 0) else (if Nat.beq z 1576 then 2945 else 0))) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 53 then 609 else 0) else (if Nat.beq z 1576 then 2977 else 0))) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30001e00000004 64) 0x0) 64) 0x540002200000) >>> (7 * (z % 47))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 100 then 5953 else 0) else (if Nat.beq z 1576 then 3137 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x91009d00000000 64) 0x64) 64) 0xbc00000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31))) ((item8 i (fun z => (if Nat.beq z 1644 then 1 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0x67 64) 0x169e00000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x120000000000 64) 0x179f00000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 1576 then 3297 else 0)) (fun z => (if Nat.beq z 1576 then 3329 else 0)) (fun z => (if Nat.blt z 6256 then (if Nat.beq z 1576 then 3361 else 0) else (if Nat.beq z 6256 then 609 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6b0000000000be 64) 0x16) 64) 0x1400) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 3928 then (if Nat.beq z 868 then 4961 else 0) else (if Nat.beq z 3928 then 705 else 0))))) ((item8 i (fun z => (if Nat.beq z 1612 then 993 else 0)) (fun z => (if Nat.beq z 1576 then 3457 else 0)) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 52 then 6113 else 0) else (if Nat.beq z 1576 then 3489 else 0))) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 64 then 6081 else 0) else (if Nat.beq z 1576 then 3553 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b0000e00000 64) 0x0) 64) 0x7100000000000000) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x39000000000006 64) 0x4000000000000000) 64) 0x30740003400000) >>> (7 * (z % 47))) &&& 127) * 32 - 31) (fun z => (if Nat.blt z 1576 then (if Nat.beq z 100 then 6081 else 0) else (if Nat.beq z 1576 then 3681 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1b0000f00000 64) 0x0) 64) 0x7600000000000000) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31))))

def hints10B8 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x770000000000c0 64) 0x1e) 64) 0x1c00) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 820 then 5121 else 0) else (if Nat.beq z 2356 then 993 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x25ce28d1 64) 0x2479000000003f) 64) 0xd200000000) 64) 0x7a00000000000000) 64) 0x7b000021) 64) 0x2227d02300007800) 64) 0x26cf000000) 64) 0x0) 64) 0xa300a40000) >>> (8 * (z % 83))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x43290000 64) 0xce000000006800) 64) 0x2a000000000000) 64) 0x4700000053000000) 64) 0xa9000000000058) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x430000000000 64) 0x2b000000354b00) 64) 0x0) 64) 0x780000000000) 64) 0xaa) 64) 0x6c2c0000) 64) 0x7c00000000) >>> (8 * (z % 67))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5b002e0000 64) 0xcf000000006e00) 64) 0x31000000000000) 64) 0xd4000000593a0000) 64) 0xab0000d7000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e4cd8 64) 0x0) 64) 0x795a000000ac) 64) 0x7d2d360000) 64) 0x6f000000002f0000) 64) 0x4044005f00000000) >>> (8 * ((z + (z >>> 8)) % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd3 64) 0x3b5d000000) 64) 0x2b5c00) 64) 0xda) 64) 0x0) 64) 0xd0000000000000) 64) 0x2da50000) 64) 0x540070000000) 64) 0x320000000030) >>> (8 * (z % 67))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4ddc 64) 0x2f000000) 64) 0x210000000000ad71) 64) 0x330000005e000000) 64) 0x3c000000) 64) 0x41000000000045) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44000370 64) 0x18000000d0000000) 64) 0x46000000000f40) 64) 0x4e0000000) >>> (7 * (z % 37))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2300003830007200 64) 0x35000000000047) 64) 0x3e0000) 64) 0xae004f00000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7e00000000000061 64) 0x0) 64) 0x3900) 64) 0x0) 64) 0x2900480000000033) 64) 0x34000055007350dd) 64) 0x350000) 64) 0x7a000000007d) 64) 0xa600af000000) 64) 0x42003200000000) 64) 0x316200) >>> (8 * (z % 89))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3764 64) 0x380000a700b000) 64) 0x63000000000000) 64) 0x0) 64) 0x360000) 64) 0xde) 64) 0x3900560074) 64) 0x3f) 64) 0xd300) 64) 0x2c000000000000) 64) 0x0) >>> (8 * (z % 83))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6600003f00 64) 0x400000657c00) 64) 0x2a00490000000000) 64) 0x51df) 64) 0x0) 64) 0x7b3b00000000) 64) 0x570075a83ab100) 64) 0x3e0000) 64) 0x7e0000003c3d00) >>> (8 * (z % 73))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000000000052e1 64) 0x41) 64) 0x240000000000b276) 64) 0x0) 64) 0x42000000) 64) 0x670000000000004a) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44000000 64) 0x4546d40069007700) 64) 0xd1486b00000000) 64) 0x4a000000006a4900) 64) 0x0) 64) 0x0) >>> (8 * ((z + (z >>> 8)) % 53))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4d4e5d 64) 0x4f0000b300b400) 64) 0x5b0000000000de) 64) 0x0) 64) 0x4c0000) 64) 0x0) 64) 0x5000580077) 64) 0xd2520000000051) 64) 0xda00) 64) 0x4b000000000000) 64) 0xd700000000000000) >>> (8 * (z % 83))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6800 64) 0x0) 64) 0x25720000006c0000) 64) 0x560000) 64) 0x550000000000b600) 64) 0x5458000057000000) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x173500019400 64) 0x4c000000) 64) 0x5e0000000000) 64) 0xbe0000000000) 64) 0xb78c000c200000) >>> (7 * (z % 47))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x5e535d6b00 64) 0x66000000000059) 64) 0x2700000000000000) 64) 0x5a00) 64) 0xb500b800) 64) 0x64000062006700) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x71dbc3b8001d400 64) 0x6e50000000) 64) 0x0) 64) 0x3780000000000000) 64) 0x1d0000e603b00) >>> (7 * (z % 47))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xa500000082 64) 0x9300000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xa700000083 64) 0x9400000091) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => ((0x850000a1000095 >>> (8 * (z % 19))) &&& 255) * 32 - 31))) ((item8 i (fun _ => 0) (fun z => (if Nat.blt z 2416 then (if Nat.beq z 28 then 7297 else 0) else (if Nat.beq z 2416 then 4641 else 0))) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 796 then 5377 else 0) else (if Nat.beq z 2356 then 4769 else 0))) (fun z => (if Nat.beq z 844 then 5121 else 0)) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 844 then 5153 else 0) else (if Nat.beq z 2356 then 5089 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xab000000e3 64) 0x9b) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 6256 then (if Nat.beq z 3928 then 4321 else 0) else (if Nat.beq z 6256 then 4065 else 0))) (fun z => (if Nat.blt z 5488 then (if Nat.beq z 3940 then 4257 else 0) else (if Nat.beq z 5488 then 4097 else 0))))) ((item8 i (fun z => (if Nat.beq z 3928 then 4353 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800000 64) 0x9c87) 64) 0x0) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xad0000818a 64) 0x97000000000000) 64) 0x8b00) 64) 0x8400) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x85000000008cae 64) 0x82000000830000) >>> (8 * ((z + (z >>> 6)) &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xb0000000e4 64) 0x98009d00000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa2990000 64) 0x840000) 64) 0x86) 64) 0x0) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9f 64) 0xb20000890000) 64) 0x8a000000008d0000) 64) 0x9e00009a8600) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xb30000008c 64) 0x9600000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb4e40000008d8b 64) 0x0) 64) 0xe300000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 5477 then (if Nat.beq z 3930 then 4545 else 0) else (if Nat.beq z 5477 then 4513 else 0))) (fun z => (if Nat.blt z 796 then (if Nat.beq z 65 then 4609 else 0) else (if Nat.beq z 796 then 5761 else 0))) (fun z => (if Nat.blt z 4709 then (if Nat.beq z 28 then 7361 else 0) else (if Nat.beq z 4709 then 4641 else 0))) (fun z => (if Nat.beq z 5477 then 4641 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x94 64) 0x9300b600) 64) 0x959600000000) 64) 0x0) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb70000000000 64) 0x980000000000a099) 64) 0x9a0000970000) >>> (8 * (z % 25))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 3148 then 5057 else 0)))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9db8009e009b00 64) 0x0) 64) 0x0) >>> (8 * (z % 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xa600000000a900 64) 0xb5000000a80000) 64) 0xaeb3000000b600) 64) 0xa3a70000) 64) 0xaa0000) 64) 0xa500000000000000) >>> (8 * (z % 47))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xab000000b20000 64) 0xb400ac00b800) 64) 0xad0000b7a4000000) 64) 0xafb000000000) 64) 0xb100) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd300bb0000 64) 0xbf00000000) 64) 0x0) 64) 0xbc00000000) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xd400000000 64) 0xc0000000be) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (if Nat.beq z 796 then 6817 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft 0xd7000000c00000 64) 0xe3000000000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 2356 then (if Nat.beq z 796 then 6913 else 0) else (if Nat.beq z 2356 then 6145 else 0))))) ((item8 i (fun z => (if Nat.beq z 796 then 6945 else 0)) (fun z => (if Nat.blt z 2368 then (if Nat.beq z 796 then 6977 else 0) else (if Nat.beq z 2368 then 6017 else 0))) (fun z => (if Nat.blt z 2357 then (if Nat.beq z 796 then 7009 else 0) else (if Nat.beq z 2357 then 5889 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft 0xde00bc00000000 64) 0xe4000000000000) >>> (8 * (z % 23))) &&& 255) * 32 - 31) (fun z => (if Nat.blt z 2404 then (if Nat.beq z 796 then 7137 else 0) else (if Nat.beq z 2404 then 6017 else 0))) (fun z => (if Nat.blt z 2357 then (if Nat.beq z 796 then 7169 else 0) else (if Nat.beq z 2357 then 5921 else 0))) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb90000 64) 0xc1ba) 64) 0xe200) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xc6000000c3 64) 0xc2) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31))))

def hints10B16 (i : Nat) : Nat → Nat := (item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc20000c500c400 64) 0x0) 64) 0xcbc9000000) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xca00000000 64) 0xc50000c600) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xcc00 64) 0xe60000c600) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc70000 64) 0xc900c300000000) 64) 0xc800000000000000) 64) 0xcacd) >>> (8 * (z % 41))) &&& 255) * 32 - 31) (fun _ => 0) (fun z => (((Nat.lor (Nat.shiftLeft 0xcd00000000 64) 0xcb0000cc00) >>> (8 * (z &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe000 64) 0xdb0000) 64) 0xd6d8e2000000d5d9) 64) 0xdd) 64) 0xe1dc0000) 64) 0xdf00000000) >>> (8 * (z % 43))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xe600 64) 0xe7e500) >>> (8 * (z % 29))) &&& 255) * 32 - 31))

def hints10 (i : Nat) : Nat → Nat := (item8 (i >>> 6) (hints10B0 i) (hints10B8 i) (hints10B16 i) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints11 (i : Nat) : Nat → Nat := (item8 (i >>> 3) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a01080000 64) 0x220000068000) 64) 0xb6000000002200) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0xb80000000021 64) 0x1c80) >>> (7 * (z % 19))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1300000 64) 0x1d400076013) 64) 0x80bc0000001de300) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x2c80000000004014 64) 0xdbe000000000000) >>> (7 * (z % 25))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x30 64) 0x0) 64) 0xb000000000000) 64) 0x2d0000060) >>> (7 * (z &&& 31))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb23 64) 0x0) 64) 0x620000129) >>> (7 * (z % 23))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8803c000000 64) 0x5403a0000000480) 64) 0x0) 64) 0x2b0500000000003c) 64) 0x80000000000ac000) >>> (7 * (z % 43))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7b00000000600 64) 0xe0000000924f18) 64) 0x10000000000) 64) 0x740001000000000) 64) 0xf0001e) 64) 0x80000002c0000019) >>> (7 * (z % 53))) &&& 127) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e1a0000000000 64) 0x2e000400004a0081) 64) 0x170000) 64) 0x0) 64) 0x900060000) 64) 0x0) 64) 0x10000000000000) >>> (8 * (z % 59))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x960320 64) 0x0) 64) 0x71400000000) 64) 0x110001f) 64) 0xa00000000001b) >>> (7 * (z % 53))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8c03f000000 64) 0x5e00000000004d0) 64) 0x1d00000000300000) 64) 0x2b87ca000000003e) 64) 0xc0000) >>> (7 * (z % 43))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x310b000000000082 64) 0x5800660000000000) 64) 0x0) 64) 0x0) 64) 0x4224000000) 64) 0xa18000008090000) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x160000039f800000 64) 0x320002) 64) 0x7800000a67000000) 64) 0x660000000000003) 64) 0xe000000000000000) 64) 0x60e000000000009) 64) 0x40000000d0000000) >>> (7 * ((z + (z >>> 3)) &&& 63))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xd4041000000 64) 0x6c0000000000500) 64) 0x243c800000) 64) 0x75000000000000) 64) 0xdc000) >>> (7 * (z % 43))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x18800000000000 64) 0x1c5f0003500000) 64) 0x500) 64) 0x4c0000000000) >>> (7 * (z % 47))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x15008420 64) 0x18000000000000) 64) 0x160000170000) >>> (8 * (z % 23))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2b00 64) 0x790000001c00) 64) 0x2700000077510085) 64) 0x1b000000) 64) 0x0) 64) 0x7c00) 64) 0x25004168) 64) 0x690000191a0000) >>> (8 * (z % 59))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28002000001d1e00 64) 0x1f006a0000000086) 64) 0x0) >>> (8 * ((z + (z >>> 6)) &&& 31))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe400 64) 0x8c0000) 64) 0x29000003700449) 64) 0x400048000007c000) 64) 0xd00000000000) >>> (7 * (z % 47))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14 64) 0xc000000000000e38) 64) 0x10001780) 64) 0x0) 64) 0x1b00500002d0000) 64) 0x53b400) 64) 0x589c0006) 64) 0x600031000000000a) 64) 0x8000000000000000) 64) 0x0) >>> (7 * (z % 83))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2b0000 64) 0xa89800) 64) 0xd) 64) 0x603880000000000b) 64) 0x3000000) 64) 0x3200000000084037) >>> (7 * (z % 53))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe9ec10000000000 64) 0x80f000001540) 64) 0x7e0003b0000000) >>> (7 * (z % 29))) &&& 127) * 32 - 31) (fun z => (if Nat.beq z 52 then 4225 else 0)) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x494a54 64) 0x4b000072007300) 64) 0x53000000004d00) 64) 0x0) 64) 0x4400500000470000) 64) 0x5187) 64) 0x4c00520055) 64) 0x43004f000000004e) 64) 0x480000) 64) 0x45000000000046) 64) 0x0) >>> (8 * (z % 83))) &&& 255) * 32 - 31))) ((item8 i (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb0000000 64) 0x37000000000e40) 64) 0x5bc800000d6000) 64) 0xb800068af58000) >>> (7 * (z % 37))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft 0x88006d0000 64) 0x5a6c000000000000) >>> (8 * (z &&& 15))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3000de03280 64) 0xce0000000) 64) 0x0) 64) 0xcc03480000000) 64) 0x1c6e8000000000) 64) 0x18c0700000000000) 64) 0x5e00000) 64) 0x1cc000c200000) >>> (7 * (z % 79))) &&& 127) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7d0000000000 64) 0x76007f00) 64) 0x7a007b0000) 64) 0x78007e) 64) 0x8700) >>> (8 * (z % 53))) &&& 255) * 32 - 31) (fun z => (((Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x880000 64) 0x80000082000000) 64) 0x830000) 64) 0x8684000081) >>> (8 * (z % 37))) &&& 255) * 32 - 31) (fun _ => 0) (fun _ => 0) (fun _ => 0))) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))

def hints12 (i : Nat) : Nat → Nat := fun z => kwHintFind (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x61c400 64) 0xe118700040449980) 64) 0x1810f59004843d60) 64) 0x1e10c7000a04319) 64) 0x802610c420090431) 64) 0x2a10667002041) 64) 0x9340161064300084) 64) 0x18a002e103710028) 64) 0x40dc003210367001) 64) 0x840d080301034100) 64) 0x7040d00034103350) 64) 0x88401c400c10067) 64) 0x10401340141004) 64) 0x300004010401a100) 64) 0x350080400d003610) 64) 0x2900b0400a00381) 6 0 29 z

def hints : Nat → Nat → Nat → Nat
  | 5 => hints5
  | 6 => hints6
  | 7 => hints7
  | 8 => hints8
  | 9 => hints9
  | 10 => hints10
  | 11 => hints11
  | 12 => hints12
  | _ => fun _ _ => 0

end PEqualNP.Outside.V_meta_124578__k15.Probe


namespace PEqualNP.Outside.V_meta_124578__k15.Probe
open PEqualNP.Outside.V_meta_124578__k15

noncomputable def rootCheck (i : Nat) := kwClosed maps (levels 12) (memo 12) (rootState stock 12 i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB0 : treeBlock 0 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB32 : treeBlock 32 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB64 : treeBlock 64 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB96 : treeBlock 96 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB128 : treeBlock 128 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB160 : treeBlock 160 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB192 : treeBlock 192 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB224 : treeBlock 224 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB256 : treeBlock 256 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB288 : treeBlock 288 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB320 : treeBlock 320 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB352 : treeBlock 352 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB384 : treeBlock 384 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB416 : treeBlock 416 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB448 : treeBlock 448 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB480 : treeBlock 480 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB512 : treeBlock 512 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB544 : treeBlock 544 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB576 : treeBlock 576 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB608 : treeBlock 608 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB640 : treeBlock 640 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB672 : treeBlock 672 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB704 : treeBlock 704 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB736 : treeBlock 736 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB768 : treeBlock 768 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB800 : treeBlock 800 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB832 : treeBlock 832 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB864 : treeBlock 864 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB896 : treeBlock 896 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB928 : treeBlock 928 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB960 : treeBlock 960 32 rootCheck = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rootsB992 : treeBlock 992 32 rootCheck = true := by decide +kernel

theorem roots : treeBlock 0 1024 rootCheck = true := (@treeBlock_merge 0 512 512 rootCheck (@treeBlock_merge 0 256 256 rootCheck (@treeBlock_merge 0 128 128 rootCheck (@treeBlock_merge 0 64 64 rootCheck (@treeBlock_merge 0 32 32 rootCheck rootsB0 rootsB32) (@treeBlock_merge 64 32 32 rootCheck rootsB64 rootsB96)) (@treeBlock_merge 128 64 64 rootCheck (@treeBlock_merge 128 32 32 rootCheck rootsB128 rootsB160) (@treeBlock_merge 192 32 32 rootCheck rootsB192 rootsB224))) (@treeBlock_merge 256 128 128 rootCheck (@treeBlock_merge 256 64 64 rootCheck (@treeBlock_merge 256 32 32 rootCheck rootsB256 rootsB288) (@treeBlock_merge 320 32 32 rootCheck rootsB320 rootsB352)) (@treeBlock_merge 384 64 64 rootCheck (@treeBlock_merge 384 32 32 rootCheck rootsB384 rootsB416) (@treeBlock_merge 448 32 32 rootCheck rootsB448 rootsB480)))) (@treeBlock_merge 512 256 256 rootCheck (@treeBlock_merge 512 128 128 rootCheck (@treeBlock_merge 512 64 64 rootCheck (@treeBlock_merge 512 32 32 rootCheck rootsB512 rootsB544) (@treeBlock_merge 576 32 32 rootCheck rootsB576 rootsB608)) (@treeBlock_merge 640 64 64 rootCheck (@treeBlock_merge 640 32 32 rootCheck rootsB640 rootsB672) (@treeBlock_merge 704 32 32 rootCheck rootsB704 rootsB736))) (@treeBlock_merge 768 128 128 rootCheck (@treeBlock_merge 768 64 64 rootCheck (@treeBlock_merge 768 32 32 rootCheck rootsB768 rootsB800) (@treeBlock_merge 832 32 32 rootCheck rootsB832 rootsB864)) (@treeBlock_merge 896 64 64 rootCheck (@treeBlock_merge 896 32 32 rootCheck rootsB896 rootsB928) (@treeBlock_merge 960 32 32 rootCheck rootsB960 rootsB992)))))

noncomputable def check5 := kwCheckNodeIn false stock maps table5 (levels (5-1)) emptyTable (hints 5) 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level5B0 : treeBlock 0 3 check5 = true := by decide +kernel

theorem level5 : treeBlock 0 3 check5 = true := level5B0

noncomputable def check6 := kwCheckNodeIn false stock maps table6 (levels (6-1)) emptyTable (hints 6) 6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level6B0 : treeBlock 0 12 check6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level6B12 : treeBlock 12 12 check6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level6B24 : treeBlock 24 12 check6 = true := by decide +kernel

theorem level6 : treeBlock 0 36 check6 = true := (@treeBlock_merge 0 12 24 check6 level6B0 (@treeBlock_merge 12 12 12 check6 level6B12 level6B24))

noncomputable def check7 := kwCheckNodeIn false stock maps table7 (levels (7-1)) emptyTable (hints 7) 7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B0 : treeBlock 0 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B12 : treeBlock 12 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B24 : treeBlock 24 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B36 : treeBlock 36 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B48 : treeBlock 48 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B60 : treeBlock 60 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B72 : treeBlock 72 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B84 : treeBlock 84 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B96 : treeBlock 96 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B108 : treeBlock 108 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B120 : treeBlock 120 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B132 : treeBlock 132 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B144 : treeBlock 144 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B156 : treeBlock 156 12 check7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level7B168 : treeBlock 168 12 check7 = true := by decide +kernel

theorem level7 : treeBlock 0 180 check7 = true := (@treeBlock_merge 0 84 96 check7 (@treeBlock_merge 0 36 48 check7 (@treeBlock_merge 0 12 24 check7 level7B0 (@treeBlock_merge 12 12 12 check7 level7B12 level7B24)) (@treeBlock_merge 36 24 24 check7 (@treeBlock_merge 36 12 12 check7 level7B36 level7B48) (@treeBlock_merge 60 12 12 check7 level7B60 level7B72))) (@treeBlock_merge 84 48 48 check7 (@treeBlock_merge 84 24 24 check7 (@treeBlock_merge 84 12 12 check7 level7B84 level7B96) (@treeBlock_merge 108 12 12 check7 level7B108 level7B120)) (@treeBlock_merge 132 24 24 check7 (@treeBlock_merge 132 12 12 check7 level7B132 level7B144) (@treeBlock_merge 156 12 12 check7 level7B156 level7B168))))

noncomputable def check8 := kwCheckNodeIn false stock maps table8 (levels (8-1)) emptyTable (hints 8) 8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B0 : treeBlock 0 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B12 : treeBlock 12 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B24 : treeBlock 24 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B36 : treeBlock 36 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B48 : treeBlock 48 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B60 : treeBlock 60 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B72 : treeBlock 72 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B84 : treeBlock 84 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B96 : treeBlock 96 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B108 : treeBlock 108 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B120 : treeBlock 120 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B132 : treeBlock 132 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B144 : treeBlock 144 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B156 : treeBlock 156 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B168 : treeBlock 168 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B180 : treeBlock 180 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B192 : treeBlock 192 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B204 : treeBlock 204 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B216 : treeBlock 216 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B228 : treeBlock 228 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B240 : treeBlock 240 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B252 : treeBlock 252 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B264 : treeBlock 264 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B276 : treeBlock 276 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B288 : treeBlock 288 12 check8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level8B300 : treeBlock 300 10 check8 = true := by decide +kernel

theorem level8 : treeBlock 0 310 check8 = true := (@treeBlock_merge 0 156 154 check8 (@treeBlock_merge 0 72 84 check8 (@treeBlock_merge 0 36 36 check8 (@treeBlock_merge 0 12 24 check8 level8B0 (@treeBlock_merge 12 12 12 check8 level8B12 level8B24)) (@treeBlock_merge 36 12 24 check8 level8B36 (@treeBlock_merge 48 12 12 check8 level8B48 level8B60))) (@treeBlock_merge 72 36 48 check8 (@treeBlock_merge 72 12 24 check8 level8B72 (@treeBlock_merge 84 12 12 check8 level8B84 level8B96)) (@treeBlock_merge 108 24 24 check8 (@treeBlock_merge 108 12 12 check8 level8B108 level8B120) (@treeBlock_merge 132 12 12 check8 level8B132 level8B144)))) (@treeBlock_merge 156 72 82 check8 (@treeBlock_merge 156 36 36 check8 (@treeBlock_merge 156 12 24 check8 level8B156 (@treeBlock_merge 168 12 12 check8 level8B168 level8B180)) (@treeBlock_merge 192 12 24 check8 level8B192 (@treeBlock_merge 204 12 12 check8 level8B204 level8B216))) (@treeBlock_merge 228 36 46 check8 (@treeBlock_merge 228 12 24 check8 level8B228 (@treeBlock_merge 240 12 12 check8 level8B240 level8B252)) (@treeBlock_merge 264 24 22 check8 (@treeBlock_merge 264 12 12 check8 level8B264 level8B276) (@treeBlock_merge 288 12 10 check8 level8B288 level8B300)))))

noncomputable def check9 := kwCheckNodeIn false stock maps table9 (levels (9-1)) emptyTable (hints 9) 9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B0 : treeBlock 0 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B12 : treeBlock 12 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B24 : treeBlock 24 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B36 : treeBlock 36 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B48 : treeBlock 48 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B60 : treeBlock 60 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B72 : treeBlock 72 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B84 : treeBlock 84 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B96 : treeBlock 96 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B108 : treeBlock 108 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B120 : treeBlock 120 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B132 : treeBlock 132 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B144 : treeBlock 144 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B156 : treeBlock 156 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B168 : treeBlock 168 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B180 : treeBlock 180 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B192 : treeBlock 192 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B204 : treeBlock 204 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B216 : treeBlock 216 12 check9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level9B228 : treeBlock 228 3 check9 = true := by decide +kernel

theorem level9 : treeBlock 0 231 check9 = true := (@treeBlock_merge 0 120 111 check9 (@treeBlock_merge 0 60 60 check9 (@treeBlock_merge 0 24 36 check9 (@treeBlock_merge 0 12 12 check9 level9B0 level9B12) (@treeBlock_merge 24 12 24 check9 level9B24 (@treeBlock_merge 36 12 12 check9 level9B36 level9B48))) (@treeBlock_merge 60 24 36 check9 (@treeBlock_merge 60 12 12 check9 level9B60 level9B72) (@treeBlock_merge 84 12 24 check9 level9B84 (@treeBlock_merge 96 12 12 check9 level9B96 level9B108)))) (@treeBlock_merge 120 60 51 check9 (@treeBlock_merge 120 24 36 check9 (@treeBlock_merge 120 12 12 check9 level9B120 level9B132) (@treeBlock_merge 144 12 24 check9 level9B144 (@treeBlock_merge 156 12 12 check9 level9B156 level9B168))) (@treeBlock_merge 180 24 27 check9 (@treeBlock_merge 180 12 12 check9 level9B180 level9B192) (@treeBlock_merge 204 12 15 check9 level9B204 (@treeBlock_merge 216 12 3 check9 level9B216 level9B228)))))

noncomputable def check10 := kwCheckNodeIn false stock maps table10 (levels (10-1)) emptyTable (hints 10) 10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B0 : treeBlock 0 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B12 : treeBlock 12 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B24 : treeBlock 24 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B36 : treeBlock 36 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B48 : treeBlock 48 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B60 : treeBlock 60 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B72 : treeBlock 72 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B84 : treeBlock 84 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B96 : treeBlock 96 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B108 : treeBlock 108 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B120 : treeBlock 120 12 check10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level10B132 : treeBlock 132 4 check10 = true := by decide +kernel

theorem level10 : treeBlock 0 136 check10 = true := (@treeBlock_merge 0 72 64 check10 (@treeBlock_merge 0 36 36 check10 (@treeBlock_merge 0 12 24 check10 level10B0 (@treeBlock_merge 12 12 12 check10 level10B12 level10B24)) (@treeBlock_merge 36 12 24 check10 level10B36 (@treeBlock_merge 48 12 12 check10 level10B48 level10B60))) (@treeBlock_merge 72 36 28 check10 (@treeBlock_merge 72 12 24 check10 level10B72 (@treeBlock_merge 84 12 12 check10 level10B84 level10B96)) (@treeBlock_merge 108 12 16 check10 level10B108 (@treeBlock_merge 120 12 4 check10 level10B120 level10B132))))

noncomputable def check11 := kwCheckNodeIn false stock maps table11 (levels (11-1)) emptyTable (hints 11) 11

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level11B0 : treeBlock 0 12 check11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level11B12 : treeBlock 12 12 check11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level11B24 : treeBlock 24 5 check11 = true := by decide +kernel

theorem level11 : treeBlock 0 29 check11 = true := (@treeBlock_merge 0 12 17 check11 level11B0 (@treeBlock_merge 12 12 5 check11 level11B12 level11B24))

noncomputable def check12 := kwCheckNodeIn false stock maps table12 (levels (12-1)) emptyTable (hints 12) 12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem level12B0 : treeBlock 0 1 check12 = true := by decide +kernel

theorem level12 : treeBlock 0 1 check12 = true := level12B0

theorem certified : ∀ fuel ≤ 12, treeBlock 0 (kwTableSize (levels fuel)) (kwCheckNode false stock maps levels memo hints fuel) = true := by
  intro fuel cap
  interval_cases fuel
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact rfl
  · exact level5
  · exact level6
  · exact level7
  · exact level8
  · exact level9
  · exact level10
  · exact level11
  · exact level12

theorem memoCertified : ∀ fuel ≤ 12, treeBlock 0 (kwTableSize (memo fuel)) (kwCheckMemo memo fuel) = true := by intro _ _; rfl

theorem autos : ∀ f ∈ maps, KWAuto 4095 stock f := by simp [maps]

theorem lower : MonoLower 16777215 bank 4095 13 := by
  apply lowerKW autos _ _ _ _ _ roots certified memoCertified
  · simp only [stock,List.mem_cons,List.not_mem_nil,or_false,Masked]; intro w h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [bank,List.mem_cons,List.not_mem_nil,or_false,Masked]; intro w h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · unfold stock; decide +kernel
  · simp only [stock,List.mem_cons,List.not_mem_nil,or_false]; intro w h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [bank,List.mem_cons,List.not_mem_nil,or_false,properWord]; intro w h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.V_meta_124578__k15.Probe

namespace PEqualNP.Outside.V_meta_124578__k15.Probe
open PEqualNP.Outside.V_meta_124578__k15

def samples (i : Fin 24) : Fin 6 × Fin 6 := ([(4,5),(1,3),(2,1),(5,4),(4,4),(5,0),(4,1),(0,5),(0,0),(1,5),(1,1),(0,0),(2,4),(0,1),(1,4),(2,5),(5,3),(1,0),(4,3),(5,1),(2,0),(0,4),(0,3),(4,0)] : List (Fin 6 × Fin 6)).getD i.val (0,0)
def bits : List (BitVec 24) := [6302080,148994,1085444,0,8650833,589864,9570592,533572,0,4521986,2117656,33409]
theorem transfer (lower : MonoLower 16777215 bank 4095 13) (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun i j : Fin 6 => Nat.testBit 19102182053 (6*i.val+j.val)) C) : 15 ≤ C.size := by
  by_contra! small
  have hs : C.size ≤ 14 := by omega
  obtain ⟨s', h1, h2⟩ := RepInduced.induced 6 6 14
    (fun i j : Fin 6 => Nat.testBit 19102182053 (6*i.val+j.val))
    ({0,1,2,4,5} : Finset (Fin 6)) ({0,1,3,4,5} : Finset (Fin 6)) (by decide) (by decide) (by decide) ⟨C,hm,hs,hr⟩
  have c1 : (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6,
      Nat.testBit 19102182053 (6 * a.val + b.val) = true ∧
      ∃ a' : Fin 6, Nat.testBit 19102182053 (6 * a'.val + b.val) = false)).card = 6 := by decide
  have c2 : (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6,
      Nat.testBit 19102182053 (6 * a.val + b.val) = true ∧
      ∃ b' : Fin 6, Nat.testBit 19102182053 (6 * a.val + b'.val) = false)).card = 6 := by decide
  have c3 : (({0,1,2,4,5} : Finset (Fin 6)).filter (fun a => ∃ b ∈ ({0,1,3,4,5} : Finset (Fin 6)),
      Nat.testBit 19102182053 (6 * a.val + b.val) = true)).card = 5 := by decide
  have c4 : (({0,1,3,4,5} : Finset (Fin 6)).filter (fun b => ∃ a ∈ ({0,1,2,4,5} : Finset (Fin 6)),
      Nat.testBit 19102182053 (6 * a.val + b.val) = true)).card = 5 := by decide
  rw [c1, c2, c3, c4] at h2
  have supplies : (bits.map BitVec.toNat).all (fun w => bank.contains w) = true := by decide +kernel
  have lower' : MonoLower 16777215 (bits.map BitVec.toNat) 4095 13 :=
    monoLowerWeaken lower (by
      intro w hw
      exact Or.inr (Or.inr (List.contains_iff_mem.mp (List.all_eq_true.mp supplies w hw))))
  have h := repLowerOnRows samples bits (4095 : BitVec 24) 13 (fun u v : Fin 6 => Nat.testBit 19102182053 (6 * u.val + v.val) && decide (u ∈ ({0,1,2,4,5} : Finset (Fin 6))) && decide (v ∈ ({0,1,3,4,5} : Finset (Fin 6))))
    (by decide +kernel) (by decide +kernel) lower' s' h1
  omega
end PEqualNP.Outside.V_meta_124578__k15.Probe

namespace PEqualNP.Outside.V_meta_124578__k15.Upper

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [1, 9]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [1, 16]⟩, ⟨.or, [15, 17]⟩, ⟨.and, [13, 18]⟩, ⟨.or, [2, 17]⟩, ⟨.and, [7, 20]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [15, 22]⟩, ⟨.or, [21, 23]⟩, ⟨.or, [19, 24]⟩, ⟨.or, [12, 25]⟩], 26⟩

theorem proof :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro gate used
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_124578__k15.Upper

theorem PEqualNP.Outside.V_meta_124578__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19102182053 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨PEqualNP.Outside.V_meta_124578__k15.Upper.proof, ?_⟩
  intro C hm _ hr
  exact PEqualNP.Outside.V_meta_124578__k15.Probe.transfer PEqualNP.Outside.V_meta_124578__k15.Probe.lower C hm hr
