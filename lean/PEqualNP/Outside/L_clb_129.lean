import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_129_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open PEqualNP.NotBracket

def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma evalWires_append (gs₁ gs₂ : List Gate) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) := by
  unfold evalWires
  rw [List.foldl_append]

lemma evalWires_length (gs : List Gate) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g tl ih =>
    simp only [evalWires, List.foldl_cons]
    have := ih (x ++ [g.op.eval (g.inputs.map fun i => x.getD i false)])
    unfold evalWires at this
    rw [this, List.length_append, List.length_singleton, List.length_cons]
    omega

lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
    List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]

lemma getD_append_singleton_last {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (le_refl _)]
  simp

lemma evalWires_snoc_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (evalWires (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (evalWires gs x).getD i false) := by
  rw [evalWires_append]
  unfold evalWires
  simp only [List.foldl_cons, List.foldl_nil]
  rw [← evalWires_length gs x]
  exact getD_append_singleton_last (evalWires gs x) _ false

lemma getD_of_le {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD, List.getElem?_eq_none hi]

lemma evalWires_snoc_old (gs : List Gate) (g : Gate) (x : List Bool) {i : ℕ}
    (hi : i < x.length + gs.length) :
    (evalWires (gs ++ [g]) x).getD i false = (evalWires gs x).getD i false := by
  rw [evalWires_append]
  change (evalWires gs x ++ [g.op.eval (g.inputs.map fun k => (evalWires gs x).getD k false)]).getD i false = _
  apply getD_append_left
  rw [evalWires_length]
  exact hi

lemma gateOp_eval_mono {op : GateOp} (hop : op = GateOp.and ∨ op = GateOp.or)
    {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length)
    (hle : ∀ i (hi : i < l₁.length), l₁[i] = true → l₂[i]'(hlen ▸ hi) = true) :
    op.eval l₁ = true → op.eval l₂ = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, id_eq]
    intro h1 b hb
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, rfl⟩
    have hi1 : i < l₁.length := hlen ▸ hi
    exact hle i hi1 (h1 l₁[i] (List.getElem_mem hi1))
  · simp only [GateOp.eval, List.any_eq_true, id_eq]
    rintro ⟨b, hb, rfl⟩
    rcases List.mem_iff_getElem.mp hb with ⟨i, hi, heq⟩
    exact ⟨l₂[i]'(hlen ▸ hi), List.getElem_mem _, hle i hi heq⟩

lemma exists_rise_between {L : ℕ} (v : Fin (L + 1) → Bool)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L)
    (ha0 : v ⟨a, by omega⟩ = false) (hb1 : v ⟨b, by omega⟩ = true) :
    ∃ s : Fin L, a ≤ s.val ∧ s.val < b ∧ v s.castSucc = false ∧ v s.succ = true := by
  induction b with
  | zero =>
    have ha' : a = 0 := by omega
    subst ha'
    rw [ha0] at hb1
    exact Bool.noConfusion hb1
  | succ b' ih =>
    by_cases heq : a = b' + 1
    · subst heq
      rw [ha0] at hb1
      exact Bool.noConfusion hb1
    · have hab' : a ≤ b' := by omega
      cases hvb' : v ⟨b', by omega⟩
      · refine ⟨⟨b', by omega⟩, hab', by dsimp; omega, hvb', hb1⟩
      · rcases ih hab' (by omega) ha0 hvb' with ⟨s, hs1, hs2, hs3, hs4⟩
        exact ⟨s, hs1, by omega, hs3, hs4⟩

lemma card_le_of_between {L : ℕ} (A D : Finset (Fin L))
    (hbet : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁.val < a₂.val → ∃ d ∈ D, a₁.val < d.val ∧ d.val < a₂.val) :
    A.card ≤ D.card + 1 := by
  by_cases hA : A.Nonempty
  · set m := A.max' hA
    have hm : m ∈ A := Finset.max'_mem A hA
    set A' := A.erase m
    have hcardA : A'.card + 1 = A.card := Finset.card_erase_add_one hm
    have hex : ∀ a ∈ A', ∃ d ∈ D, a.val < d.val ∧ d.val < m.val := by
      intro a ha
      have hne : a ≠ m := (Finset.mem_erase.mp ha).1
      have haA : a ∈ A := Finset.mem_of_mem_erase ha
      have hle : a ≤ m := Finset.le_max' A a haA
      have hlt : a.val < m.val := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
      exact hbet a haA m hm hlt
    let f : Fin L → Fin L := fun a =>
      if h : (D.filter (fun d => a.val < d.val)).Nonempty then
        (D.filter (fun d => a.val < d.val)).min' h
      else a
    have hf_mem : ∀ a ∈ A', f a ∈ D := by
      intro a ha
      rcases hex a ha with ⟨d, hd, hlt, _⟩
      have hne : (D.filter (fun d => a.val < d.val)).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨hd, hlt⟩⟩
      simp only [f, hne, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    have hf_lt : ∀ a₁ ∈ A', ∀ a₂ ∈ A', a₁.val < a₂.val → (f a₁).val < (f a₂).val := by
      intro a₁ ha₁ a₂ ha₂ hlt
      rcases hbet a₁ (Finset.mem_of_mem_erase ha₁) a₂ (Finset.mem_of_mem_erase ha₂) hlt with
        ⟨d, hd, hd1, hd2⟩
      have hne1 : (D.filter (fun x => a₁.val < x.val)).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨hd, hd1⟩⟩
      rcases hex a₂ ha₂ with ⟨d₂, hd₂, hd₂1, _⟩
      have hne2 : (D.filter (fun x => a₂.val < x.val)).Nonempty :=
        ⟨d₂, Finset.mem_filter.mpr ⟨hd₂, hd₂1⟩⟩
      have h1 : (f a₁).val ≤ d.val := by
        simp only [f, hne1, ↓reduceDIte]
        exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨hd, hd1⟩)
      have h2 : a₂.val < (f a₂).val := by
        simp only [f, hne2, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hne2)).2
      omega
    have hf_inj : Set.InjOn f (A' : Set (Fin L)) := by
      intro a₁ ha₁ a₂ ha₂ hfeq
      by_contra hne
      have ha₁' : a₁ ∈ A' := Finset.mem_coe.mp ha₁
      have ha₂' : a₂ ∈ A' := Finset.mem_coe.mp ha₂
      have hne_val : a₁.val ≠ a₂.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hlt
      · have := hf_lt a₁ ha₁' a₂ ha₂' hlt; rw [hfeq] at this; omega
      · have := hf_lt a₂ ha₂' a₁ ha₁' hlt; rw [hfeq] at this; omega
    have hle : A'.card ≤ D.card := by
      calc A'.card = (A'.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ D.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

def drops {I L : ℕ} (xs : Fin (L + 1) → List Bool) (gs : List Gate) : Finset (Fin L) :=
  Finset.univ.filter (fun t : Fin L =>
    ∃ w < I + gs.length,
      (evalWires gs (xs t.castSucc)).getD w false = true ∧
      (evalWires gs (xs t.succ)).getD w false = false)

lemma markov_drops_bound {I L : ℕ} (xs : Fin (L + 1) → List Bool)
    (hlen : ∀ t : Fin (L + 1), (xs t).length = I)
    (hmono : ∀ t : Fin L, ∀ w < I,
      (xs t.castSucc).getD w false = true → (xs t.succ).getD w false = true) :
    ∀ gs : List Gate,
      (∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) →
      (drops (I := I) xs gs).card + 1 ≤ 2 ^ notCount ⟨gs, 0⟩ := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    have hemp : drops (I := I) xs [] = ∅ := by
      ext t
      simp only [drops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_exists, List.length_nil, Nat.add_zero]
      rintro w ⟨hw, h1, h2⟩
      exact Bool.noConfusion ((hmono t w hw h1).symm.trans h2)
    rw [hemp]
    simp [notCount]
  | append_singleton gs g ih =>
    intro hfan
    have hfan_pre : ∀ g' ∈ gs, (g'.op = .and ∨ g'.op = .or ∨ g'.op = .not) ∧ g'.inputs.length ≤ 2 :=
      fun g' hg' => hfan g' (List.mem_append_left _ hg')
    have hg_fan := hfan g (List.mem_append_right _ (List.mem_singleton_self g))
    have hih := ih hfan_pre
    set D := drops (I := I) xs gs
    set v : Fin (L + 1) → Bool := fun t => (evalWires (gs ++ [g]) (xs t)).getD (I + gs.length) false
    set newD : Finset (Fin L) := Finset.univ.filter (fun t : Fin L => v t.castSucc = true ∧ v t.succ = false)
    have hsplit : drops (I := I) xs (gs ++ [g]) = D ∪ newD := by
      ext t
      simp only [drops, D, newD, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        List.length_append, List.length_singleton]
      constructor
      · rintro ⟨w, hw, h1, h2⟩
        by_cases hlt : w < I + gs.length
        · left
          refine ⟨w, hlt, ?_, ?_⟩
          · rwa [evalWires_snoc_old gs g (xs t.castSucc) (by rw [hlen]; exact hlt)] at h1
          · rwa [evalWires_snoc_old gs g (xs t.succ) (by rw [hlen]; exact hlt)] at h2
        · have heq : w = I + gs.length := by omega
          subst heq
          exact Or.inr ⟨h1, h2⟩
      · rintro (⟨w, hw, h1, h2⟩ | ⟨h1, h2⟩)
        · refine ⟨w, by omega, ?_, ?_⟩
          · rw [evalWires_snoc_old gs g (xs t.castSucc) (by rw [hlen]; exact hw)]; exact h1
          · rw [evalWires_snoc_old gs g (xs t.succ) (by rw [hlen]; exact hw)]; exact h2
        · exact ⟨I + gs.length, by omega, h1, h2⟩
    have hv_eq : ∀ t : Fin (L + 1),
        v t = g.op.eval (g.inputs.map fun i => (evalWires gs (xs t)).getD i false) := by
      intro t
      dsimp only [v]
      rw [← hlen t]
      exact evalWires_snoc_last gs g (xs t)
    rcases hg_fan.1 with hop | hop | hop
    · have hnc : notCount ⟨gs ++ [g], 0⟩ = notCount ⟨gs, 0⟩ := by
        unfold notCount
        simp [List.filter_append, hop]
      have hsub : newD ⊆ D := by
        intro t ht
        simp only [newD, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra hnd
        have hnondec : ∀ i : ℕ, (evalWires gs (xs t.castSucc)).getD i false = true →
            (evalWires gs (xs t.succ)).getD i false = true := by
          intro i hi
          by_cases hilt : i < I + gs.length
          · cases h2 : (evalWires gs (xs t.succ)).getD i false
            · exfalso
              apply hnd
              simp only [D, drops, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨i, hilt, hi, h2⟩
            · rfl
          · rw [getD_of_le _ _ (by rw [evalWires_length, hlen]; omega)] at hi
            exact Bool.noConfusion hi
        have htrue : v t.succ = true := by
          have h1 := ht.1
          rw [hv_eq] at h1 ⊢
          refine gateOp_eval_mono (Or.inl hop) (by simp) (fun idx hidx hval => ?_) h1
          simp only [List.length_map] at hidx
          simp only [List.getElem_map] at hval ⊢
          exact hnondec g.inputs[idx] hval
        rw [ht.2] at htrue
        exact Bool.noConfusion htrue
      rw [hsplit, Finset.union_eq_left.mpr hsub, hnc]
      exact hih
    · have hnc : notCount ⟨gs ++ [g], 0⟩ = notCount ⟨gs, 0⟩ := by
        unfold notCount
        simp [List.filter_append, hop]
      have hsub : newD ⊆ D := by
        intro t ht
        simp only [newD, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        by_contra hnd
        have hnondec : ∀ i : ℕ, (evalWires gs (xs t.castSucc)).getD i false = true →
            (evalWires gs (xs t.succ)).getD i false = true := by
          intro i hi
          by_cases hilt : i < I + gs.length
          · cases h2 : (evalWires gs (xs t.succ)).getD i false
            · exfalso
              apply hnd
              simp only [D, drops, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨i, hilt, hi, h2⟩
            · rfl
          · rw [getD_of_le _ _ (by rw [evalWires_length, hlen]; omega)] at hi
            exact Bool.noConfusion hi
        have htrue : v t.succ = true := by
          have h1 := ht.1
          rw [hv_eq] at h1 ⊢
          refine gateOp_eval_mono (Or.inr hop) (by simp) (fun idx hidx hval => ?_) h1
          simp only [List.length_map] at hidx
          simp only [List.getElem_map] at hval ⊢
          exact hnondec g.inputs[idx] hval
        rw [ht.2] at htrue
        exact Bool.noConfusion htrue
      rw [hsplit, Finset.union_eq_left.mpr hsub, hnc]
      exact hih
    · have hnc : notCount ⟨gs ++ [g], 0⟩ = notCount ⟨gs, 0⟩ + 1 := by
        unfold notCount
        simp [List.filter_append, hop]
      set A := newD \ D
      have hbet : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁.val < a₂.val → ∃ d ∈ D, a₁.val < d.val ∧ d.val < a₂.val := by
        intro a₁ ha₁ a₂ ha₂ hlt
        have ha₁' := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₁).1
        have ha₂' := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₂).1
        rcases exists_rise_between v (a := a₁.val + 1) (b := a₂.val) (by omega) (by omega)
            ha₁'.2.2 ha₂'.2.1 with ⟨s, hs1, hs2, hsf, hst⟩
        refine ⟨s, ?_, by omega, hs2⟩
        rw [hv_eq, hop] at hsf hst
        cases hin : g.inputs with
        | nil =>
          simp [hin, GateOp.eval] at hsf
        | cons w0 _ =>
          simp only [hin, List.map_cons, GateOp.eval, List.headD_cons, Bool.not_eq_false',
            Bool.not_eq_true'] at hsf hst
          have hw0_lt : w0 < I + gs.length := by
            by_contra hge
            rw [getD_of_le _ _ (by rw [evalWires_length, hlen]; omega)] at hsf
            exact Bool.noConfusion hsf
          simp only [D, drops, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨w0, hw0_lt, hsf, hst⟩
      have hA_le : A.card ≤ D.card + 1 := card_le_of_between A D hbet
      have hunion : D ∪ newD = D ∪ A := by
        ext x; simp only [A, Finset.mem_union, Finset.mem_sdiff]; tauto
      have hcard_u : (D ∪ newD).card ≤ D.card + A.card := by
        rw [hunion]; exact Finset.card_union_le D A
      rw [hsplit, hnc, Nat.pow_succ]
      omega

lemma length_flatten_ofFn {α : Type*} {n m : ℕ} (f : Fin n → Fin m → α) :
    (List.ofFn (fun i : Fin n => List.ofFn (f i))).flatten.length = n * m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    rw [Nat.succ_mul, Nat.add_comm]

lemma forall₂_ofFn {α β : Type*} {R : α → β → Prop} {m : ℕ} {f : Fin m → α} {g : Fin m → β}
    (h : ∀ i, R (f i) (g i)) : List.Forall₂ R (List.ofFn f) (List.ofFn g) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih fun i => h i.succ)

lemma forall₂_append {α β : Type*} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact List.Forall₂.cons ha ih

lemma forall₂_flatten {α β : Type*} {R : α → β → Prop} {l₁ : List (List α)} {l₂ : List (List β)}
    (h : List.Forall₂ (List.Forall₂ R) l₁ l₂) : List.Forall₂ R l₁.flatten l₂.flatten := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons ha _ ih =>
    rw [List.flatten_cons, List.flatten_cons]
    exact forall₂_append ha ih

lemma forall₂_getD {R : Bool → Bool → Prop} {l₁ l₂ : List Bool}
    (h : List.Forall₂ R l₁ l₂) {idx : ℕ} (hidx : idx < l₁.length) :
    R (l₁.getD idx false) (l₂.getD idx false) := by
  induction h generalizing idx with
  | nil => simp at hidx
  | cons ha _ ih =>
    cases idx with
    | zero => simpa using ha
    | succ k =>
      simp only [List.length_cons] at hidx
      simpa using ih (by omega)

lemma rank_unique {N : ℕ} (S : Finset (Fin N)) {z₁ z₂ : Fin N}
    (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (heq : (S.filter (fun y => y.val < z₁.val)).card = (S.filter (fun y => y.val < z₂.val)).card) :
    z₁ = z₂ := by
  by_contra hne
  have hne_val : z₁.val ≠ z₂.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hlt
  · have hss : S.filter (fun y => y.val < z₁.val) ⊂ S.filter (fun y => y.val < z₂.val) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨z₁, Finset.mem_filter.mpr ⟨hz₁, hlt⟩, ?_⟩
        simp
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hylt⟩
        exact Finset.mem_filter.mpr ⟨hyS, by omega⟩
    have := Finset.card_lt_card hss
    omega
  · have hss : S.filter (fun y => y.val < z₂.val) ⊂ S.filter (fun y => y.val < z₁.val) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨z₂, Finset.mem_filter.mpr ⟨hz₂, hlt⟩, ?_⟩
        simp
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hylt⟩
        exact Finset.mem_filter.mpr ⟨hyS, by omega⟩
    have := Finset.card_lt_card hss
    omega

lemma sum_bits_eq (n x : ℕ) (hx : x < 2 ^ n) :
    (∑ r : Fin n, if x.testBit r.val then 2 ^ r.val else 0) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hx' : x / 2 < 2 ^ n := by
      rw [Nat.pow_succ] at hx
      omega
    have hrec := ih (x / 2) hx'
    have hsum : (∑ r : Fin n, if x.testBit r.succ.val then 2 ^ r.succ.val else 0) =
        2 * (∑ r : Fin n, if (x / 2).testBit r.val then 2 ^ r.val else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      have htb : x.testBit (r.val + 1) = (x / 2).testBit r.val := by
        simpa [Nat.pow_one, Nat.add_comm] using (Nat.testBit_div_two_pow (x := x) (n := 1) (i := r.val)).symm
      simp only [Fin.val_succ, htb, Nat.pow_succ]
      split_ifs <;> ring
    rw [hsum, hrec]
    simp only [Fin.val_zero, Nat.pow_zero, Nat.testBit_zero]
    by_cases hmod : x % 2 = 1
    · simp only [hmod, decide_true, ↓reduceIte]; omega
    · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

lemma exists_bit_drop {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hlt : a < b) :
    ∃ r : Fin n, b.testBit r.val = true ∧ a.testBit r.val = false := by
  by_contra hall
  push Not at hall
  have hle : b ≤ a := by
    rw [← sum_bits_eq n b hb, ← sum_bits_eq n a ha]
    apply Finset.sum_le_sum
    intro r _
    cases hbr : b.testBit r.val
    · simp
    · have har : a.testBit r.val = true := by
        cases h : a.testBit r.val
        · exact absurd h (hall r hbr)
        · rfl
      simp [har]
  omega

def patVal (k w : ℕ) (hkw : k ≤ w + 1) (pat : Fin (w + 1) → Bool) : ℕ :=
  ∑ j : Fin k, if pat ⟨j.val, by omega⟩ then 2 ^ (k - 1 - j.val) else 0

lemma patVal_eq_of_testBit {k w v : ℕ} (hkw : k ≤ w + 1) (hv : v < 2 ^ k)
    (pat : Fin (w + 1) → Bool)
    (hpat : ∀ j : Fin k, pat ⟨j.val, by omega⟩ = v.testBit (k - 1 - j.val)) :
    patVal k w hkw pat = v := by
  unfold patVal
  have h1 : (∑ j : Fin k, if pat ⟨j.val, by omega⟩ then 2 ^ (k - 1 - j.val) else 0) =
      ∑ j : Fin k, if v.testBit (k - 1 - j.val) then 2 ^ (k - 1 - j.val) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hpat j]
  rw [h1]
  have h2 : (∑ j : Fin k, if v.testBit (k - 1 - j.val) then 2 ^ (k - 1 - j.val) else 0) =
      ∑ r : Fin k, if v.testBit r.val then 2 ^ r.val else 0 := by
    refine Fintype.sum_equiv (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev) _ _ (fun j => ?_)
    have hsub : k - (j.val + 1) = k - 1 - j.val := by omega
    simp [Fin.val_rev, hsub]
  rw [h2]
  exact sum_bits_eq k v hv

def packBlocks (k : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, v => packBlocks k m (fun i => v i.castSucc) * 2 ^ k + v (Fin.last m)

lemma packBlocks_lt (k m : ℕ) (v : Fin m → ℕ) (hv : ∀ i, v i < 2 ^ k) :
    packBlocks k m v < 2 ^ (m * k) := by
  induction m with
  | zero => simp [packBlocks]
  | succ m ih =>
    dsimp only [packBlocks]
    have h1 := ih (fun i => v i.castSucc) (fun i => hv i.castSucc)
    have h2 := hv (Fin.last m)
    rw [Nat.succ_mul, Nat.pow_add]
    have h3 : (packBlocks k m (fun i => v i.castSucc) + 1) * 2 ^ k ≤ 2 ^ (m * k) * 2 ^ k :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega

lemma packBlocks_get (k m : ℕ) (v : Fin m → ℕ) (hv : ∀ i, v i < 2 ^ k) (idx : Fin m) :
    (packBlocks k m v / 2 ^ ((m - 1 - idx.val) * k)) % 2 ^ k = v idx := by
  induction m with
  | zero => exact idx.elim0
  | succ m ih =>
    dsimp only [packBlocks]
    by_cases hlast : idx.val = m
    · have heq : idx = Fin.last m := Fin.ext hlast
      subst heq
      have h0 : m + 1 - 1 - m = 0 := by omega
      have hsub : (m + 1 - 1 - m) * k = 0 := by rw [h0, Nat.zero_mul]
      simp only [Fin.val_last, hsub, Nat.pow_zero, Nat.div_one]
      rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt (hv (Fin.last m))]
    · have hilt : idx.val < m := by omega
      let i : Fin m := ⟨idx.val, hilt⟩
      have heq : idx = i.castSucc := Fin.ext rfl
      rw [heq]
      have hpow : (m + 1 - 1 - i.castSucc.val) * k = k + (m - 1 - i.val) * k := by
        simp only [Fin.val_castSucc]
        have : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hpow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      have hdiv : (packBlocks k m (fun j => v j.castSucc) * 2 ^ k + v (Fin.last m)) / 2 ^ k =
          packBlocks k m (fun j => v j.castSucc) := by
        rw [Nat.mul_comm _ (2 ^ k), Nat.mul_add_div (Nat.two_pow_pos k),
          Nat.div_eq_of_lt (hv (Fin.last m)), Nat.add_zero]
      rw [hdiv]
      exact ih (fun j => v j.castSucc) (fun j => hv j.castSucc) i

lemma packBlocks_unpack (k m X : ℕ) (hX : X < 2 ^ (m * k)) :
    packBlocks k m (fun idx : Fin m => (X / 2 ^ ((m - 1 - idx.val) * k)) % 2 ^ k) = X := by
  induction m generalizing X with
  | zero =>
    simp only [Nat.zero_mul, Nat.pow_zero] at hX
    simp [packBlocks]; omega
  | succ m ih =>
    dsimp only [packBlocks]
    have hX' : X / 2 ^ k < 2 ^ (m * k) := by
      rw [Nat.succ_mul, Nat.pow_add] at hX
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hfn : (fun i : Fin m => (X / 2 ^ ((m + 1 - 1 - i.castSucc.val) * k)) % 2 ^ k) =
        (fun i : Fin m => ((X / 2 ^ k) / 2 ^ ((m - 1 - i.val) * k)) % 2 ^ k) := by
      funext i
      have hpow : (m + 1 - 1 - i.castSucc.val) * k = k + (m - 1 - i.val) * k := by
        simp only [Fin.val_castSucc]
        have : m + 1 - 1 - i.val = (m - 1 - i.val) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hpow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [hfn, ih (X / 2 ^ k) hX']
    have hlast : (m + 1 - 1 - (Fin.last m).val) * k = 0 := by simp
    rw [hlast, Nat.pow_zero, Nat.div_one, Nat.mul_comm]
    exact Nat.div_add_mod X (2 ^ k)

lemma packBlocks_mono (k m : ℕ) {v₁ v₂ : Fin m → ℕ}
    (h1 : ∀ i, v₁ i < 2 ^ k) (h2 : ∀ i, v₂ i < 2 ^ k)
    (hle : ∀ i, v₁ i ≤ v₂ i) : packBlocks k m v₁ ≤ packBlocks k m v₂ := by
  induction m with
  | zero => simp [packBlocks]
  | succ m ih =>
    dsimp only [packBlocks]
    have hpre := ih (fun i => h1 i.castSucc) (fun i => h2 i.castSucc) (fun i => hle i.castSucc)
    have hlast := hle (Fin.last m)
    have hmul : packBlocks k m (fun i => v₁ i.castSucc) * 2 ^ k ≤
        packBlocks k m (fun i => v₂ i.castSucc) * 2 ^ k := Nat.mul_le_mul_right _ hpre
    omega

lemma packBlocks_lt_of_le_exists_lt (k m : ℕ) {v₁ v₂ : Fin m → ℕ}
    (h1 : ∀ i, v₁ i < 2 ^ k) (h2 : ∀ i, v₂ i < 2 ^ k)
    (hle : ∀ i, v₁ i ≤ v₂ i) (hex : ∃ i, v₁ i < v₂ i) :
    packBlocks k m v₁ < packBlocks k m v₂ := by
  induction m with
  | zero => rcases hex with ⟨i, _⟩; exact i.elim0
  | succ m ih =>
    dsimp only [packBlocks]
    rcases hex with ⟨i, hi⟩
    by_cases hlast : i.val = m
    · have heq : i = Fin.last m := Fin.ext hlast
      subst heq
      have hpre := packBlocks_mono k m (fun j => h1 j.castSucc) (fun j => h2 j.castSucc)
        (fun j => hle j.castSucc)
      have hmul := Nat.mul_le_mul_right (2 ^ k) hpre
      omega
    · have hilt : i.val < m := by omega
      let i' : Fin m := ⟨i.val, hilt⟩
      have heq : i = i'.castSucc := Fin.ext rfl
      rw [heq] at hi
      have hpre := ih (fun j => h1 j.castSucc) (fun j => h2 j.castSucc)
        (fun j => hle j.castSucc) ⟨i', hi⟩
      have hmul : (packBlocks k m (fun j => v₁ j.castSucc) + 1) * 2 ^ k ≤
          packBlocks k m (fun j => v₂ j.castSucc) * 2 ^ k := Nat.mul_le_mul_right _ hpre
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hv1 := h1 (Fin.last m)
      omega

lemma packBlocks_prefix_le_imp {k m : ℕ} {v₁ v₂ : Fin (m + 1) → ℕ}
    (h1 : ∀ i, v₁ i < 2 ^ k) (h2 : ∀ i, v₂ i < 2 ^ k)
    (hpre : ∀ i : Fin m, v₂ i.castSucc ≤ v₁ i.castSucc)
    (hle : packBlocks k (m + 1) v₁ ≤ packBlocks k (m + 1) v₂) :
    (∀ i : Fin m, v₁ i.castSucc = v₂ i.castSucc) ∧ v₁ (Fin.last m) ≤ v₂ (Fin.last m) := by
  dsimp only [packBlocks] at hle
  have hpm := packBlocks_mono k m (fun i => h2 i.castSucc) (fun i => h1 i.castSucc) hpre
  have hpeq : packBlocks k m (fun i => v₁ i.castSucc) = packBlocks k m (fun i => v₂ i.castSucc) := by
    by_contra hne
    have hgt : packBlocks k m (fun i => v₂ i.castSucc) < packBlocks k m (fun i => v₁ i.castSucc) := by omega
    have hmul : (packBlocks k m (fun i => v₂ i.castSucc) + 1) * 2 ^ k ≤
        packBlocks k m (fun i => v₁ i.castSucc) * 2 ^ k := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have := h2 (Fin.last m)
    omega
  have hlast : v₁ (Fin.last m) ≤ v₂ (Fin.last m) := by rw [hpeq] at hle; omega
  refine ⟨fun i => ?_, hlast⟩
  by_contra hne
  have hlt : v₂ i.castSucc < v₁ i.castSucc := lt_of_le_of_ne (hpre i) (Ne.symm hne)
  have hplt := packBlocks_lt_of_le_exists_lt k m (fun j => h2 j.castSucc) (fun j => h1 j.castSucc) hpre ⟨i, hlt⟩
  omega

lemma packBlocks_prefix_eq_of_le {k m : ℕ} (hm : 0 < m) {v₁ v₂ : Fin m → ℕ}
    (h1 : ∀ i, v₁ i < 2 ^ k) (h2 : ∀ i, v₂ i < 2 ^ k)
    (hpre : ∀ i : Fin m, i.val + 1 < m → v₂ i ≤ v₁ i)
    (hle : packBlocks k m v₁ ≤ packBlocks k m v₂) :
    (∀ i : Fin m, i.val + 1 < m → v₁ i = v₂ i) ∧ v₁ ⟨m - 1, by omega⟩ ≤ v₂ ⟨m - 1, by omega⟩ := by
  cases m with
  | zero => omega
  | succ m' =>
    have h := packBlocks_prefix_le_imp h1 h2 (fun i => hpre i.castSucc (by simp [i.isLt])) hle
    refine ⟨fun i hi => ?_, h.2⟩
    exact h.1 ⟨i.val, by omega⟩

lemma mod_eq_of_high_bits_false {x b d : ℕ} (_hbd : b ≤ d) (hx : x < 2 ^ d)
    (hzero : ∀ r, b ≤ r → r < d → x.testBit r = false) : x < 2 ^ b := by
  have heq : x = x % 2 ^ b := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow]
    by_cases hrb : r < b
    · simp [hrb]
    · simp only [hrb, decide_false, Bool.false_and]
      by_cases hrd : r < d
      · exact hzero r (by omega) hrd
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [heq]
  exact Nat.mod_lt x (Nat.two_pow_pos b)

lemma main_proof : ¬ (∃ (n w : ℕ) (hn : 0 < n) (q : Fin (2 ^ n)),
  let I := n * 2 ^ (w + 1)
  ∃ (C : Circuit) (outBit : Fin n → Fin (I + C.size)),
    FanInTwo C ∧
    ReadsBack I C ∧
    (∀ table : Fin n → (Fin (w + 1) → Bool) → Bool,
      let inputs := (List.ofFn (fun i : Fin n => List.ofFn (fun pat : Fin (2 ^ (w + 1)) =>
        table i (fun j => pat.val.testBit j.val)))).flatten
      let sols := (Finset.univ : Finset (Fin (2 ^ n))).filter (fun z => ∀ i : Fin n,
        table i (fun j => z.val.testBit (n - 1 - ((i.val + j.val) % n))) = true)
      q.val < sols.card → ∃ z ∈ sols,
        (sols.filter (fun y => y.val < z.val)).card = q.val ∧
        ∀ pos : Fin n, (C.wires inputs).getD (outBit pos).val false =
          z.val.testBit (n - 1 - pos.val)) ∧
    ∃ k b : ℕ, 0 < k ∧ k ≤ w + 1 ∧ k + b ≤ n ∧ q.val < 2 ^ (k + b) ∧
      2 ^ notCount C <
        1 + ((n - b) / k) * (2 ^ k - 1) - q.val / 2 ^ b) := by
  rintro ⟨n, w, hn, q, C, outBit, hfan, _hreads, hsel, k, b, hk0, hkw, hkbn, hq_lt, hnot_lt⟩
  let I := n * 2 ^ (w + 1)
  set m := (n - b) / k
  set D := 2 ^ k - 1
  set q0 := q.val / 2 ^ b
  set r0 := q.val % 2 ^ b
  have hm_pos : 0 < m := Nat.div_pos (by omega) hk0
  have hmk_le_nb : m * k ≤ n - b := Nat.div_mul_le_self (n - b) k
  have hmk_b_le : m * k + b ≤ n := by omega
  have h2k_ge : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk0
    simpa using this
  have hD_pos : 0 < D := by omega
  have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hq0_lt_2k : q0 < 2 ^ k := by
    have h1 : q.val < 2 ^ b * 2 ^ k := by
      rw [← Nat.pow_add, Nat.add_comm]; exact hq_lt
    exact Nat.div_lt_of_lt_mul h1
  have hq0_le_D : q0 ≤ D := by omega
  have hr0_lt : r0 < 2 ^ b := Nat.mod_lt q.val h2b_pos
  have hq_decomp : q0 * 2 ^ b + r0 = q.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod q.val (2 ^ b)
  have hmD_ge_q0 : q0 ≤ m * D := by
    calc q0 ≤ 1 * D := by omega
      _ ≤ m * D := Nat.mul_le_mul_right D hm_pos
  set L := m * D - q0
  have hL_succ : 1 + m * D - q0 = L + 1 := by omega
  set m' := m - 1
  have hm_eq : m = m' + 1 := by omega
  set rem := n - m * k
  have hb_le_rem : b ≤ rem := by omega
  have h2b_le_2rem : 2 ^ b ≤ 2 ^ rem := Nat.pow_le_pow_right (by omega) hb_le_rem
  let thr : ℕ → Fin m → ℕ := fun u idx => min D ((m - idx.val) * D - u)
  have hthr_le_D : ∀ u idx, thr u idx ≤ D := fun u idx => Nat.min_le_left _ _
  have hthr_lt_2k : ∀ u idx, thr u idx < 2 ^ k := fun u idx => by
    have := hthr_le_D u idx; omega
  have hthr_anti : ∀ u₁ u₂ idx, u₁ ≤ u₂ → thr u₂ idx ≤ thr u₁ idx := by
    intro u₁ u₂ idx hu
    dsimp only [thr]
    have : (m - idx.val) * D - u₂ ≤ (m - idx.val) * D - u₁ := Nat.sub_le_sub_left hu _
    omega
  let mkTable : ℕ → Fin n → (Fin (w + 1) → Bool) → Bool := fun u i pat =>
    if h1 : i.val % k = 0 ∧ i.val / k < m then
      decide (thr u ⟨i.val / k, h1.2⟩ ≤ patVal k w hkw pat)
    else if m * k ≤ i.val ∧ i.val < n - b then
      !(pat ⟨0, by omega⟩)
    else true
  let mkInputs : ℕ → List Bool := fun u =>
    (List.ofFn (fun i : Fin n => List.ofFn (fun pat : Fin (2 ^ (w + 1)) =>
      mkTable u i (fun j => pat.val.testBit j.val)))).flatten
  let solsOf : ℕ → Finset (Fin (2 ^ n)) := fun u =>
    (Finset.univ : Finset (Fin (2 ^ n))).filter (fun z => ∀ i : Fin n,
      mkTable u i (fun j => z.val.testBit (n - 1 - ((i.val + j.val) % n))) = true)
  let blk : ℕ → Fin m → ℕ := fun z idx =>
    (z / 2 ^ (n - (idx.val + 1) * k)) % 2 ^ k
  have hblk_lt : ∀ z idx, blk z idx < 2 ^ k := fun z idx =>
    Nat.mod_lt _ (Nat.two_pow_pos k)
  have hblk_testBit : ∀ z (idx : Fin m) (j : Fin k),
      (blk z idx).testBit (k - 1 - j.val) = z.testBit (n - 1 - (idx.val * k + j.val)) := by
    intro z idx j
    dsimp only [blk]
    rw [Nat.testBit_mod_two_pow]
    have hlt : k - 1 - j.val < k := by omega
    simp only [hlt, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    congr 1
    have h1 : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
    have h2 : (idx.val + 1) * k = idx.val * k + k := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpatVal_window : ∀ z (idx : Fin m),
      patVal k w hkw (fun j => z.testBit (n - 1 - ((idx.val * k + j.val) % n))) = blk z idx := by
    intro z idx
    apply patVal_eq_of_testBit hkw (hblk_lt z idx)
    intro j
    have hlt_n : idx.val * k + j.val < n := by
      have h1 : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [Nat.mod_eq_of_lt hlt_n, hblk_testBit z idx j]
  have hsols_iff : ∀ u (z : Fin (2 ^ n)),
      z ∈ solsOf u ↔
        (∀ idx : Fin m, thr u idx ≤ blk z.val idx) ∧
        (∀ r : ℕ, b ≤ r → r < rem → z.val.testBit r = false) := by
    intro u z
    simp only [solsOf, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      constructor
      · intro idx
        have hlt_n : idx.val * k < n := by
          have h1 : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        let i0 : Fin n := ⟨idx.val * k, hlt_n⟩
        have h := hz i0
        have hi0_mod : i0.val % k = 0 := Nat.mul_mod_left idx.val k
        have hi0_div : i0.val / k = idx.val := Nat.mul_div_cancel idx.val hk0
        have hc : i0.val % k = 0 ∧ i0.val / k < m := ⟨hi0_mod, by rw [hi0_div]; exact idx.isLt⟩
        dsimp only [mkTable] at h
        rw [dite_eq_left hc] at h
        simp only [decide_eq_true_eq] at h
        have hidx_eq : (⟨i0.val / k, hc.2⟩ : Fin m) = idx := Fin.ext hi0_div
        rw [hidx_eq] at h
        have hpw := hpatVal_window z.val idx
        simpa only [i0, hpw] using h
      · intro r hbr hrrem
        let i0 : Fin n := ⟨n - 1 - r, by omega⟩
        have h := hz i0
        have hi0_ge : m * k ≤ i0.val := by dsimp only [i0]; omega
        have hi0_lt : i0.val < n - b := by dsimp only [i0]; omega
        have hnc : ¬ (i0.val % k = 0 ∧ i0.val / k < m) := by
          rintro ⟨_, hd⟩
          have : i0.val / k * k < m * k := by
            have : (i0.val / k + 1) * k ≤ m * k := Nat.mul_le_mul_right k hd
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          have hdm := Nat.div_add_mod i0.val k
          have hmlt := Nat.mod_lt i0.val hk0
          have : i0.val < m * k := by
            have : (i0.val / k + 1) * k ≤ m * k := Nat.mul_le_mul_right k hd
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at this
            omega
          omega
        dsimp only [mkTable] at h
        rw [dite_eq_right hnc, ite_eq_left ⟨hi0_ge, hi0_lt⟩] at h
        simp only [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt, Bool.not_eq_true'] at h
        have hr_eq : n - 1 - i0.val = r := by dsimp only [i0]; omega
        rwa [hr_eq] at h
    · rintro ⟨hblk_ge, hpad⟩ i
      dsimp only [mkTable]
      by_cases h1 : i.val % k = 0 ∧ i.val / k < m
      · rw [dite_eq_left h1]
        simp only [decide_eq_true_eq]
        let idx : Fin m := ⟨i.val / k, h1.2⟩
        have hi_eq : i.val = idx.val * k := by
          have := Nat.div_add_mod i.val k
          rw [h1.1, Nat.add_zero, Nat.mul_comm] at this
          exact this.symm
        have hpw := hpatVal_window z.val idx
        have hidx_eq : (⟨i.val / k, h1.2⟩ : Fin m) = idx := rfl
        rw [hidx_eq]
        simpa only [hi_eq, hpw] using hblk_ge idx
      · rw [dite_eq_right h1]
        by_cases h2 : m * k ≤ i.val ∧ i.val < n - b
        · rw [ite_eq_left h2]
          simp only [Nat.add_zero, Nat.mod_eq_of_lt i.isLt, Bool.not_eq_true']
          exact hpad (n - 1 - i.val) (by omega) (by omega)
        · rw [ite_eq_right h2]
  let mkVal : (Fin m → ℕ) → ℕ → ℕ := fun v s => packBlocks k m v * 2 ^ rem + s
  have hmkVal_lt : ∀ v s, (∀ idx, v idx < 2 ^ k) → s < 2 ^ b → mkVal v s < 2 ^ n := by
    intro v s hv hs
    dsimp only [mkVal]
    have hp := packBlocks_lt k m v hv
    have hs' : s < 2 ^ rem := lt_of_lt_of_le hs h2b_le_2rem
    have hmul : (packBlocks k m v + 1) * 2 ^ rem ≤ 2 ^ (m * k) * 2 ^ rem :=
      Nat.mul_le_mul_right _ hp
    rw [Nat.add_mul, Nat.one_mul, ← Nat.pow_add] at hmul
    have hsum : m * k + rem = n := by omega
    rw [hsum] at hmul
    omega
  have hmkVal_blk : ∀ v s, (∀ idx, v idx < 2 ^ k) → s < 2 ^ b → ∀ idx : Fin m,
      blk (mkVal v s) idx = v idx := by
    intro v s hv hs idx
    dsimp only [blk, mkVal]
    have hs' : s < 2 ^ rem := lt_of_lt_of_le hs h2b_le_2rem
    have hexp : n - (idx.val + 1) * k = rem + (m - 1 - idx.val) * k := by
      have h1 : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
      have h2 : (m - 1 - idx.val) * k + (idx.val + 1) * k = m * k := by
        rw [← Nat.add_mul]
        congr 1; omega
      omega
    rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have hdiv : (packBlocks k m v * 2 ^ rem + s) / 2 ^ rem = packBlocks k m v := by
      rw [Nat.mul_comm _ (2 ^ rem), Nat.mul_add_div (Nat.two_pow_pos rem),
        Nat.div_eq_of_lt hs', Nat.add_zero]
    rw [hdiv]
    exact packBlocks_get k m v hv idx
  have hmkVal_pad : ∀ v s, s < 2 ^ b → ∀ r, b ≤ r → r < rem → (mkVal v s).testBit r = false := by
    intro v s hs r hbr hrrem
    dsimp only [mkVal]
    have hs' : s < 2 ^ rem := lt_of_lt_of_le hs h2b_le_2rem
    have hmod : (packBlocks k m v * 2 ^ rem + s) % 2 ^ rem = s := by
      rw [Nat.mul_comm _ (2 ^ rem), Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
    have htb : (packBlocks k m v * 2 ^ rem + s).testBit r =
        ((packBlocks k m v * 2 ^ rem + s) % 2 ^ rem).testBit r := by
      rw [Nat.testBit_mod_two_pow]; simp [hrrem]
    rw [htb, hmod]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) hbr))
  have hmkVal_mod : ∀ v s, s < 2 ^ b → mkVal v s % 2 ^ b = s := by
    intro v s hs
    dsimp only [mkVal]
    have hdvd : 2 ^ rem = 2 ^ b * 2 ^ (rem - b) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hdvd, ← Nat.mul_assoc, Nat.mul_comm (packBlocks k m v) (2 ^ b), Nat.mul_assoc,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have hdecomp_sol : ∀ z : Fin (2 ^ n),
      (∀ r, b ≤ r → r < rem → z.val.testBit r = false) →
      z.val = mkVal (blk z.val) (z.val % 2 ^ b) := by
    intro z hpad
    dsimp only [mkVal]
    have hmod_lt : z.val % 2 ^ rem < 2 ^ b := by
      apply mod_eq_of_high_bits_false hb_le_rem (Nat.mod_lt _ (Nat.two_pow_pos rem))
      intro r hbr hrrem
      rw [Nat.testBit_mod_two_pow]
      simp [hrrem, hpad r hbr hrrem]
    have hmod_eq : z.val % 2 ^ rem = z.val % 2 ^ b := by
      have hdvd : 2 ^ b ∣ 2 ^ rem := Nat.pow_dvd_pow 2 hb_le_rem
      rw [← Nat.mod_mod_of_dvd z.val hdvd, Nat.mod_eq_of_lt hmod_lt]
    have hdiv_lt : z.val / 2 ^ rem < 2 ^ (m * k) := by
      apply Nat.div_lt_of_lt_mul
      rw [← Nat.pow_add]
      have : rem + m * k = n := by omega
      rw [this]; exact z.isLt
    have hblk_eq : blk z.val = fun idx : Fin m =>
        ((z.val / 2 ^ rem) / 2 ^ ((m - 1 - idx.val) * k)) % 2 ^ k := by
      funext idx
      dsimp only [blk]
      have hexp : n - (idx.val + 1) * k = rem + (m - 1 - idx.val) * k := by
        have h1 : (idx.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k idx.isLt
        have h2 : (m - 1 - idx.val) * k + (idx.val + 1) * k = m * k := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      rw [hexp, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [hblk_eq, packBlocks_unpack k m (z.val / 2 ^ rem) hdiv_lt, ← hmod_eq, Nat.mul_comm]
    exact (Nat.div_add_mod z.val (2 ^ rem)).symm
  let lastIdx : Fin m := ⟨m - 1, by omega⟩
  let zVec : ℕ → Fin m → ℕ := fun u idx =>
    if idx = lastIdx then thr u lastIdx + q0 else thr u idx
  have hzVec_lt : ∀ u, q0 ≤ u → ∀ idx : Fin m, zVec u idx < 2 ^ k := by
    intro u hu idx
    dsimp only [zVec]
    by_cases h : idx = lastIdx
    · rw [ite_eq_left h]
      have h1 : thr u lastIdx = D - u := by
        dsimp only [thr, lastIdx]
        have : (m - (m - 1)) * D = D := by
          have : m - (m - 1) = 1 := by omega
          rw [this, Nat.one_mul]
        rw [this]
        omega
      rw [h1]
      omega
    · rw [ite_eq_right h]
      exact hthr_lt_2k u idx
  let zCand : ℕ → Fin (2 ^ n) := fun u =>
    if hu : q0 ≤ u then ⟨mkVal (zVec u) r0, hmkVal_lt (zVec u) r0 (hzVec_lt u hu) hr0_lt⟩
    else ⟨0, Nat.two_pow_pos n⟩
  have hzCand_spec : ∀ u, q0 ≤ u →
      zCand u ∈ solsOf u ∧
      ((solsOf u).filter (fun y => y.val < (zCand u).val)).card = q.val := by
    intro u hu
    have hz_val : (zCand u).val = mkVal (zVec u) r0 := by simp [zCand, hu]
    have hz_mem : zCand u ∈ solsOf u := by
      rw [hsols_iff]
      constructor
      · intro idx
        rw [hz_val, hmkVal_blk (zVec u) r0 (hzVec_lt u hu) hr0_lt idx]
        dsimp only [zVec]
        split_ifs with h
        · rw [h]; exact Nat.le_add_right _ _
        · exact le_rfl
      · intro r hbr hrrem
        rw [hz_val]
        exact hmkVal_pad (zVec u) r0 hr0_lt r hbr hrrem
    refine ⟨hz_mem, ?_⟩
    have hcard : ((solsOf u).filter (fun y => y.val < (zCand u).val)).card =
        (Finset.range q.val).card := by
      apply Finset.card_bij
        (fun y _ => (blk y.val lastIdx - thr u lastIdx) * 2 ^ b + y.val % 2 ^ b)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
        rcases hy with ⟨hy_sol, hy_lt⟩
        rcases (hsols_iff u y).mp hy_sol with ⟨hy_blk, hy_pad⟩
        have hy_dec := hdecomp_sol y hy_pad
        rw [hy_dec, hz_val] at hy_lt
        dsimp only [mkVal] at hy_lt
        have hsy_lt : y.val % 2 ^ b < 2 ^ rem :=
          lt_of_lt_of_le (Nat.mod_lt _ h2b_pos) h2b_le_2rem
        have hr0_lt_rem : r0 < 2 ^ rem := lt_of_lt_of_le hr0_lt h2b_le_2rem
        have hpack_le : packBlocks k m (blk y.val) ≤ packBlocks k m (zVec u) := by
          by_contra hgt
          have hgt' : packBlocks k m (zVec u) + 1 ≤ packBlocks k m (blk y.val) := by omega
          have hmul : (packBlocks k m (zVec u) + 1) * 2 ^ rem ≤
              packBlocks k m (blk y.val) * 2 ^ rem := Nat.mul_le_mul_right _ hgt'
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        have hpre_ge : ∀ i : Fin m, i.val + 1 < m → zVec u i ≤ blk y.val i := by
          intro i hi
          have hne : i ≠ lastIdx := by intro heq; rw [heq] at hi; dsimp only [lastIdx] at hi; omega
          simp only [zVec, hne, ↓reduceIte]
          exact hy_blk i
        rcases packBlocks_prefix_eq_of_le hm_pos (hblk_lt y.val) (hzVec_lt u hu) hpre_ge hpack_le with
          ⟨hpre_eq, hlast_le⟩
        change blk y.val lastIdx ≤ zVec u lastIdx at hlast_le
        have hlast_z : zVec u lastIdx = thr u lastIdx + q0 := by simp [zVec]
        rw [hlast_z] at hlast_le
        have hlast_ge : thr u lastIdx ≤ blk y.val lastIdx := hy_blk lastIdx
        have hdy_le : blk y.val lastIdx - thr u lastIdx ≤ q0 := by omega
        by_cases hdy_lt : blk y.val lastIdx - thr u lastIdx < q0
        · have hmul : (blk y.val lastIdx - thr u lastIdx + 1) * 2 ^ b ≤ q0 * 2 ^ b :=
            Nat.mul_le_mul_right _ hdy_lt
          rw [Nat.add_mul, Nat.one_mul] at hmul
          have hmod_lt : y.val % 2 ^ b < 2 ^ b := Nat.mod_lt _ h2b_pos
          omega
        · have hdy_eq : blk y.val lastIdx = thr u lastIdx + q0 := by omega
          have hvec_eq : blk y.val = zVec u := by
            funext i
            by_cases hi : i.val + 1 < m
            · exact hpre_eq i hi
            · have heq : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
              subst heq
              rw [hlast_z, hdy_eq]
          rw [hvec_eq] at hy_lt
          have hsy_lt_r0 : y.val % 2 ^ b < r0 := by omega
          have hsub_eq : blk y.val lastIdx - thr u lastIdx = q0 := by omega
          rw [hsub_eq]
          omega
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Finset.mem_filter] at hy₁ hy₂
        rcases (hsols_iff u y₁).mp hy₁.1 with ⟨hy₁_blk, hy₁_pad⟩
        rcases (hsols_iff u y₂).mp hy₂.1 with ⟨hy₂_blk, hy₂_pad⟩
        have h1_dec := hdecomp_sol y₁ hy₁_pad
        have h2_dec := hdecomp_sol y₂ hy₂_pad
        have hget_pre : ∀ y : Fin (2 ^ n), y ∈ solsOf u → y.val < (zCand u).val →
            ∀ i : Fin m, i.val + 1 < m → blk y.val i = thr u i := by
          intro y hys hylt i hi
          rcases (hsols_iff u y).mp hys with ⟨hyb, hyp⟩
          have hdec := hdecomp_sol y hyp
          rw [hdec, hz_val] at hylt
          dsimp only [mkVal] at hylt
          have hr0_rem : r0 < 2 ^ rem := lt_of_lt_of_le hr0_lt h2b_le_2rem
          have hpack_le : packBlocks k m (blk y.val) ≤ packBlocks k m (zVec u) := by
            by_contra hgt
            have hgt' : packBlocks k m (zVec u) + 1 ≤ packBlocks k m (blk y.val) := by omega
            have hmul : (packBlocks k m (zVec u) + 1) * 2 ^ rem ≤
                packBlocks k m (blk y.val) * 2 ^ rem := Nat.mul_le_mul_right _ hgt'
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          have hpre_ge : ∀ j : Fin m, j.val + 1 < m → zVec u j ≤ blk y.val j := by
            intro j hj
            have hne : j ≠ lastIdx := by intro h; rw [h] at hj; dsimp only [lastIdx] at hj; omega
            simp only [zVec, hne, ↓reduceIte]
            exact hyb j
          have hpeq := (packBlocks_prefix_eq_of_le hm_pos (hblk_lt y.val) (hzVec_lt u hu) hpre_ge hpack_le).1 i hi
          have hne : i ≠ lastIdx := by intro h; rw [h] at hi; dsimp only [lastIdx] at hi; omega
          simpa only [zVec, hne, ↓reduceIte] using hpeq
        have hdiv := congrArg (fun t => t / 2 ^ b) heq
        have hmod := congrArg (fun t => t % 2 ^ b) heq
        simp only [Nat.mul_comm _ (2 ^ b)] at hdiv hmod
        rw [Nat.mul_add_div h2b_pos, Nat.mul_add_div h2b_pos,
          Nat.div_eq_of_lt (Nat.mod_lt _ h2b_pos), Nat.div_eq_of_lt (Nat.mod_lt _ h2b_pos),
          Nat.add_zero, Nat.add_zero] at hdiv
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_mod, Nat.mod_mod] at hmod
        have hlast_eq : blk y₁.val lastIdx = blk y₂.val lastIdx := by
          have := hy₁_blk lastIdx
          have := hy₂_blk lastIdx
          omega
        have hblk_eq : blk y₁.val = blk y₂.val := by
          funext i
          by_cases hi : i.val + 1 < m
          · rw [hget_pre y₁ hy₁.1 hy₁.2 i hi, hget_pre y₂ hy₂.1 hy₂.2 i hi]
          · have heqi : i = lastIdx := Fin.ext (by dsimp only [lastIdx]; omega)
            subst heqi
            exact hlast_eq
        apply Fin.ext
        rw [h1_dec, h2_dec, hblk_eq, hmod]
      · intro a ha
        simp only [Finset.mem_range] at ha
        let aq := a / 2 ^ b
        let ar := a % 2 ^ b
        have har_lt : ar < 2 ^ b := Nat.mod_lt a h2b_pos
        have ha_dec : aq * 2 ^ b + ar = a := by rw [Nat.mul_comm]; exact Nat.div_add_mod a (2 ^ b)
        have haq_le : aq ≤ q0 := by
          by_contra hgt
          have hgt' : q0 + 1 ≤ aq := by omega
          have hmul : (q0 + 1) * 2 ^ b ≤ aq * 2 ^ b := Nat.mul_le_mul_right _ hgt'
          rw [Nat.add_mul, Nat.one_mul] at hmul
          omega
        let yVec : Fin m → ℕ := fun idx =>
          if idx = lastIdx then thr u lastIdx + aq else thr u idx
        have hyVec_lt : ∀ idx : Fin m, yVec idx < 2 ^ k := by
          intro idx
          dsimp only [yVec]
          by_cases h : idx = lastIdx
          · rw [ite_eq_left h]
            have h1 := hzVec_lt u hu lastIdx
            simp only [zVec, ↓reduceIte] at h1
            omega
          · rw [ite_eq_right h]; exact hthr_lt_2k u idx
        let y : Fin (2 ^ n) := ⟨mkVal yVec ar, hmkVal_lt yVec ar hyVec_lt har_lt⟩
        have hy_blk : ∀ idx : Fin m, blk y.val idx = yVec idx :=
          hmkVal_blk yVec ar hyVec_lt har_lt
        have hy_mod : y.val % 2 ^ b = ar := hmkVal_mod yVec ar har_lt
        have hy_sol : y ∈ solsOf u := by
          rw [hsols_iff]
          constructor
          · intro idx
            rw [hy_blk idx]
            dsimp only [yVec]
            split_ifs with h
            · rw [h]; exact Nat.le_add_right _ _
            · exact le_rfl
          · intro r hbr hrrem
            exact hmkVal_pad yVec ar har_lt r hbr hrrem
        have hy_lt : y.val < (zCand u).val := by
          rw [hz_val]
          change mkVal yVec ar < mkVal (zVec u) r0
          dsimp only [mkVal]
          by_cases haq_lt : aq < q0
          · have hpack_lt : packBlocks k m yVec < packBlocks k m (zVec u) := by
              apply packBlocks_lt_of_le_exists_lt k m hyVec_lt (hzVec_lt u hu)
              · intro idx; dsimp only [yVec, zVec]; split_ifs <;> omega
              · refine ⟨lastIdx, ?_⟩; simp only [yVec, zVec, ↓reduceIte]; omega
            have hmul : (packBlocks k m yVec + 1) * 2 ^ rem ≤
                packBlocks k m (zVec u) * 2 ^ rem := Nat.mul_le_mul_right _ hpack_lt
            rw [Nat.add_mul, Nat.one_mul] at hmul
            have har_rem : ar < 2 ^ rem := lt_of_lt_of_le har_lt h2b_le_2rem
            omega
          · have haq_eq : aq = q0 := by omega
            have hvec_eq : yVec = zVec u := by
              funext idx; dsimp only [yVec, zVec]; split_ifs <;> omega
            rw [hvec_eq]
            have har_lt_r0 : ar < r0 := by rw [haq_eq] at ha_dec; omega
            omega
        refine ⟨y, Finset.mem_filter.mpr ⟨hy_sol, hy_lt⟩, ?_⟩
        rw [hy_blk lastIdx, hy_mod]
        simp only [yVec, ↓reduceIte]
        rw [Nat.add_sub_cancel_left, ha_dec]
    rw [hcard, Finset.card_range]
  have hzCand_step_lt : ∀ u, q0 ≤ u → u < m * D → (zCand (u + 1)).val < (zCand u).val := by
    intro u hu hum
    have hu1 : q0 ≤ u + 1 := by omega
    simp only [zCand, hu, hu1, ↓reduceDIte]
    dsimp only [mkVal]
    have hpack_lt : packBlocks k m (zVec (u + 1)) < packBlocks k m (zVec u) := by
      apply packBlocks_lt_of_le_exists_lt k m (hzVec_lt (u + 1) hu1) (hzVec_lt u hu)
      · intro idx
        dsimp only [zVec]
        split_ifs
        · have := hthr_anti u (u + 1) lastIdx (by omega); omega
        · exact hthr_anti u (u + 1) idx (by omega)
      · obtain ⟨p, hp_eq⟩ : ∃ p, p = u / D := ⟨u / D, rfl⟩
        have hp_lt : p < m := by rw [hp_eq]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        let idx : Fin m := ⟨m - 1 - p, by omega⟩
        have hmidx : m - idx.val = p + 1 := by dsimp only [idx]; omega
        have hpD_le : p * D ≤ u := by rw [hp_eq, Nat.mul_comm]; exact Nat.mul_div_le u D
        have hpD_gt : u < (p + 1) * D := by
          have hdm := Nat.div_add_mod u D
          have hmlt := Nat.mod_lt u hD_pos
          rw [← hp_eq] at hdm
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p D]
          omega
        have hthr_u : thr u idx = (p + 1) * D - u := by
          dsimp only [thr]
          rw [hmidx]
          have : (p + 1) * D - u ≤ D := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        have hthr_u1 : thr (u + 1) idx = (p + 1) * D - (u + 1) := by
          dsimp only [thr]
          rw [hmidx]
          have : (p + 1) * D - (u + 1) ≤ D := by rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        have hlt_thr : thr (u + 1) idx < thr u idx := by rw [hthr_u, hthr_u1]; omega
        refine ⟨idx, ?_⟩
        dsimp only [zVec]
        split_ifs with h
        · rw [h] at hlt_thr; omega
        · exact hlt_thr
    have hmul : (packBlocks k m (zVec (u + 1)) + 1) * 2 ^ rem ≤
        packBlocks k m (zVec u) * 2 ^ rem := Nat.mul_le_mul_right _ hpack_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hr0_rem : r0 < 2 ^ rem := lt_of_lt_of_le hr0_lt h2b_le_2rem
    omega
  have hcircuit_eq : ∀ u, q0 ≤ u → ∀ pos : Fin n,
      (C.wires (mkInputs u)).getD (outBit pos).val false = (zCand u).val.testBit (n - 1 - pos.val) := by
    intro u hu
    rcases hzCand_spec u hu with ⟨hz_mem, hz_rank⟩
    have hcard_gt : q.val < (solsOf u).card := by
      have hss : (solsOf u).filter (fun y => y.val < (zCand u).val) ⊂ solsOf u := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        refine ⟨zCand u, hz_mem, ?_⟩
        simp
      have := Finset.card_lt_card hss
      omega
    rcases hsel (mkTable u) hcard_gt with ⟨z', hz'_mem, hz'_rank, hz'_out⟩
    have heq_z : z' = zCand u := rank_unique (solsOf u) hz'_mem hz_mem (hz'_rank.trans hz_rank.symm)
    rw [heq_z] at hz'_out
    exact hz'_out
  let xs : Fin (L + 1) → List Bool := fun t => mkInputs (q0 + t.val)
  have hxs_len : ∀ t : Fin (L + 1), (xs t).length = I := fun t =>
    length_flatten_ofFn (fun i : Fin n => fun pat : Fin (2 ^ (w + 1)) =>
      mkTable (q0 + t.val) i (fun j => pat.val.testBit j.val))
  have hxs_mono : ∀ t : Fin L, ∀ idx < I,
      (xs t.castSucc).getD idx false = true → (xs t.succ).getD idx false = true := by
    intro t idx hidx
    have hfor2 : List.Forall₂ (fun a b => a = true → b = true) (xs t.castSucc) (xs t.succ) := by
      apply forall₂_flatten
      apply forall₂_ofFn
      intro i
      apply forall₂_ofFn
      intro pat
      dsimp only [mkTable]
      split_ifs with h1 h2
      · simp only [decide_eq_true_eq]
        intro hle
        have hanti := hthr_anti (q0 + t.castSucc.val) (q0 + t.succ.val) ⟨i.val / k, h1.2⟩
          (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
        omega
      · exact id
      · exact id
    exact forall₂_getD hfor2 (by rw [hxs_len]; exact hidx)
  have hdrops_all : drops (I := I) xs C.gates = Finset.univ := by
    ext t
    simp only [drops, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have ht_lt : t.val < L := t.isLt
    let u := q0 + t.val
    have hu_ge : q0 ≤ u := by omega
    have hu_lt : u < m * D := by omega
    have hz_lt := hzCand_step_lt u hu_ge hu_lt
    rcases exists_bit_drop (zCand (u + 1)).isLt (zCand u).isLt hz_lt with ⟨r, hr_hi, hr_lo⟩
    let pos : Fin n := ⟨n - 1 - r.val, by omega⟩
    have hpos_bit : n - 1 - pos.val = r.val := by dsimp only [pos]; omega
    refine ⟨(outBit pos).val, (outBit pos).isLt, ?_, ?_⟩
    · change (C.wires (xs t.castSucc)).getD (outBit pos).val false = true
      have h1 := hcircuit_eq u hu_ge pos
      simpa only [xs, Fin.val_castSucc, u, hpos_bit, hr_hi] using h1
    · change (C.wires (xs t.succ)).getD (outBit pos).val false = false
      have h2 := hcircuit_eq (u + 1) (by omega) pos
      have hu1_eq : q0 + t.succ.val = u + 1 := by simp only [Fin.val_succ, u]; omega
      simpa only [xs, hu1_eq, hpos_bit, hr_lo] using h2
  have hfan' : ∀ g ∈ C.gates, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    rcases hfan g hg with ⟨hop, hlen⟩
    exact ⟨by simpa using hop, hlen⟩
  have hbound := markov_drops_bound xs hxs_len hxs_mono C.gates hfan'
  rw [hdrops_all, Finset.card_univ, Fintype.card_fin] at hbound
  have hnc_eq : notCount ⟨C.gates, 0⟩ = notCount C := rfl
  rw [hnc_eq] at hbound
  omega

end PEqualNP.Outside.L_clb_129_aux

theorem PEqualNP.Outside.L_clb_129 : (¬ (∃ (n w : ℕ) (hn : 0 < n) (q : Fin (2 ^ n)),
  let I := n * 2 ^ (w + 1)
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (outBit : Fin n → Fin (I + C.size)),
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack I C ∧
    (∀ table : Fin n → (Fin (w + 1) → Bool) → Bool,
      let inputs := (List.ofFn (fun i : Fin n => List.ofFn (fun pat : Fin (2 ^ (w + 1)) =>
        table i (fun j => pat.val.testBit j.val)))).flatten
      let sols := (Finset.univ : Finset (Fin (2 ^ n))).filter (fun z => ∀ i : Fin n,
        table i (fun j => z.val.testBit (n - 1 - ((i.val + j.val) % n))) = true)
      q.val < sols.card → ∃ z ∈ sols,
        (sols.filter (fun y => y.val < z.val)).card = q.val ∧
        ∀ pos : Fin n, (C.wires inputs).getD (outBit pos).val false =
          z.val.testBit (n - 1 - pos.val)) ∧
    ∃ k b : ℕ, 0 < k ∧ k ≤ w + 1 ∧ k + b ≤ n ∧ q.val < 2 ^ (k + b) ∧
      2 ^ PEqualNP.NotBracket.notCount C <
        1 + ((n - b) / k) * (2 ^ k - 1) - q.val / 2 ^ b)) :=
  PEqualNP.Outside.L_clb_129_aux.main_proof
