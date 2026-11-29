import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60450

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

/- Monotone circuits -/

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def run (L : List Gate) (W : List Bool) : List Bool := L.foldl step W

theorem wires_eq (C : Circuit) (X : List Bool) : C.wires X = run C.gates X := rfl

theorem run_cons (g : Gate) (L : List Gate) (W : List Bool) : run (g :: L) W = run L (step W g) := rfl

theorem run_append (A B : List Gate) (W : List Bool) : run (A ++ B) W = run B (run A W) := by
  simp [run, List.foldl_append]

theorem step_length (W : List Bool) (g : Gate) : (step W g).length = W.length + 1 := by
  simp [step]

theorem run_length : ∀ (L : List Gate) (W : List Bool), (run L W).length = W.length + L.length
  | [], W => by simp [run]
  | g :: L, W => by
    rw [run_cons, run_length L, step_length, List.length_cons]; omega

theorem getD_snoc_lt (W : List Bool) (v : Bool) (i : ℕ) (h : i < W.length) :
    (W ++ [v]).getD i false = W.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_snoc_eq (W : List Bool) (v : Bool) : (W ++ [v]).getD W.length false = v := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_ge (W : List Bool) (i : ℕ) (h : W.length ≤ i) : W.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem run_getD_lt : ∀ (L : List Gate) (W : List Bool) (i : ℕ), i < W.length →
    (run L W).getD i false = W.getD i false
  | [], _, _, _ => rfl
  | g :: L, W, i, h => by
    rw [run_cons, run_getD_lt L _ i (by rw [step_length]; omega)]
    exact getD_snoc_lt _ _ _ h

theorem mono_run : ∀ (L : List Gate) (W W' : List Bool),
    (∀ g ∈ L, g.op = GateOp.and ∨ g.op = GateOp.or) → W'.length = W.length →
    (∀ i, W.getD i false = true → W'.getD i false = true) →
    ∀ i, (run L W).getD i false = true → (run L W').getD i false = true
  | [], _, _, _, _, h => h
  | g :: L, W, W', ha, hl, h => by
    rw [run_cons, run_cons]
    apply mono_run L _ _ (fun g' hg' => ha g' (List.mem_cons_of_mem _ hg'))
    · rw [step_length, step_length, hl]
    · intro i
      have hv : g.op.eval (g.inputs.map fun i => W.getD i false) = true →
          g.op.eval (g.inputs.map fun i => W'.getD i false) = true := by
        rcases ha g List.mem_cons_self with ho | ho
        · rw [ho]
          simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp, id]
          intro hh x hx; exact h _ (hh x hx)
        · rw [ho]
          simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp, id]
          rintro ⟨x, hx, hh⟩; exact ⟨x, hx, h _ hh⟩
      unfold step
      rcases Nat.lt_trichotomy i W.length with h1 | h1 | h1
      · rw [getD_snoc_lt _ _ _ h1, getD_snoc_lt _ _ _ (hl ▸ h1)]; exact h i
      · rw [h1, getD_snoc_eq, ← hl, getD_snoc_eq]; exact hv
      · rw [getD_ge _ _ (by simp; omega)]; simp

/- Building monotone circuits over a list of input functions -/

def Good (N : ℕ) (gs : List Gate) : Prop :=
  (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2) ∧
  (∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < N + j)

theorem good_nil (N : ℕ) : Good N [] := ⟨by simp, by simp⟩

theorem good_snoc (N : ℕ) (gs : List Gate) (g : Gate) (h : Good N gs)
    (ho : g.op = GateOp.and ∨ g.op = GateOp.or) (h2 : g.inputs.length ≤ 2)
    (hi : ∀ i ∈ g.inputs, i < N + gs.length) : Good N (gs ++ [g]) := by
  constructor
  · intro g' hg'
    rcases List.mem_append.mp hg' with h' | h'
    · exact h.1 g' h'
    · rw [List.mem_singleton.mp h']; exact ⟨ho, h2⟩
  · intro j hj i hij
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j gs.length with h1 | h1
    · have e : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = gs.getD j ⟨GateOp.or, []⟩ := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
      rw [e] at hij
      exact h.2 j h1 i hij
    · have hje : j = gs.length := by omega
      have e : (gs ++ [g]).getD j ⟨GateOp.or, []⟩ = g := by
        subst hje
        simp [List.getD_eq_getElem?_getD]
      rw [e] at hij
      rw [hje]; exact hi i hij

section Build

variable {α : Type} (L : List (α → Bool))

def inp (x : α) : List Bool := L.map (fun g => g x)

def Reach (f : α → Bool) : Prop :=
  ∀ gs : List Gate, Good L.length gs → ∃ ext : List Gate, Good L.length (gs ++ ext) ∧
    ∃ j < L.length + (gs ++ ext).length, ∀ x, (run (gs ++ ext) (inp L x)).getD j false = f x

theorem inp_length (x : α) : (inp L x).length = L.length := by simp [inp]

theorem reach_input (f : α → Bool) (hf : f ∈ L) : Reach L f := by
  intro gs hg
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hf
  refine ⟨[], by simpa using hg, j, by omega, fun x => ?_⟩
  rw [run_getD_lt _ _ _ (by rw [inp_length]; exact hj)]
  simp [inp, List.getD_eq_getElem?_getD, hj, e]

theorem reach_gate (op : GateOp) (ho : op = GateOp.and ∨ op = GateOp.or) (f g : α → Bool)
    (hf : Reach L f) (hg : Reach L g) : Reach L (fun x => op.eval [f x, g x]) := by
  intro gs hgs
  obtain ⟨e1, h1, j1, hj1, v1⟩ := hf gs hgs
  obtain ⟨e2, h2, j2, hj2, v2⟩ := hg (gs ++ e1) h1
  have h3 := good_snoc L.length (gs ++ e1 ++ e2) ⟨op, [j1, j2]⟩ h2 ho (by simp) (by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · rw [List.length_append]; omega
    · exact hj2)
  refine ⟨e1 ++ e2 ++ [⟨op, [j1, j2]⟩], by simpa [List.append_assoc] using h3,
    L.length + (gs ++ e1 ++ e2).length,
    by simp only [List.length_append, List.length_singleton]; omega, fun x => ?_⟩
  have eq : gs ++ (e1 ++ e2 ++ [⟨op, [j1, j2]⟩]) = (gs ++ e1 ++ e2) ++ [⟨op, [j1, j2]⟩] := by
    simp [List.append_assoc]
  rw [eq, run_append]
  have hlen : (run (gs ++ e1 ++ e2) (inp L x)).length = L.length + (gs ++ e1 ++ e2).length := by
    rw [run_length, inp_length]
  change (step (run (gs ++ e1 ++ e2) (inp L x)) ⟨op, [j1, j2]⟩).getD _ false = _
  unfold step
  rw [← hlen, getD_snoc_eq]
  have a1 : (run (gs ++ e1 ++ e2) (inp L x)).getD j1 false = f x := by
    rw [run_append, run_getD_lt _ _ _ (by rw [run_length, inp_length]; exact hj1)]
    exact v1 x
  have a2 : (run (gs ++ e1 ++ e2) (inp L x)).getD j2 false = g x := v2 x
  simp only [List.map_cons, List.map_nil, a1, a2]

theorem reach_and (f g : α → Bool) (hf : Reach L f) (hg : Reach L g) :
    Reach L (fun x => f x && g x) := by
  have h := reach_gate L GateOp.and (Or.inl rfl) f g hf hg
  simpa [GateOp.eval] using h

theorem reach_or (f g : α → Bool) (hf : Reach L f) (hg : Reach L g) :
    Reach L (fun x => f x || g x) := by
  have h := reach_gate L GateOp.or (Or.inr rfl) f g hf hg
  simpa [GateOp.eval] using h

theorem reach_all {β : Type} (f : β → α → Bool) (ht : Reach L (fun _ => true)) :
    ∀ l : List β, (∀ b ∈ l, Reach L (f b)) → Reach L (fun x => l.all (fun b => f b x))
  | [], _ => by simpa using ht
  | b :: l, h => by
    have := reach_and L _ _ (h b List.mem_cons_self)
      (reach_all f ht l (fun c hc => h c (List.mem_cons_of_mem _ hc)))
    simpa using this

theorem reach_any {β : Type} (f : β → α → Bool) (hf : Reach L (fun _ => false)) :
    ∀ l : List β, (∀ b ∈ l, Reach L (f b)) → Reach L (fun x => l.any (fun b => f b x))
  | [], _ => by simpa using hf
  | b :: l, h => by
    have := reach_or L _ _ (h b List.mem_cons_self)
      (reach_any f hf l (fun c hc => h c (List.mem_cons_of_mem _ hc)))
    simpa using this

end Build

/- The keeps criterion -/

theorem keeps_iff {n : ℕ} (A : Finset (Finset (Fin n)))
    (neg : Fin n → Finset (Fin n) → Bool) (negT : ∀ i x, neg i x = true ↔ i ∉ x)
    (bit : Fin n → Finset (Fin n) → Bool) (bitT : ∀ i x, bit i x = true ↔ i ∈ x)
    (Lst : Finset (Fin n) → List (Finset (Fin n) → Bool))
    (hmem : ∀ S, ∀ g ∈ Lst S, g = (fun _ => false) ∨ g = (fun _ => true) ∨
      (∃ i : Fin n, g = bit i) ∨ ∃ k ∈ S, g = neg k)
    (hF : ∀ S, (fun _ => false) ∈ Lst S) (hT : ∀ S, (fun _ => true) ∈ Lst S)
    (hbit : ∀ S, ∀ i : Fin n, bit i ∈ Lst S)
    (hn : ∀ S, ∀ k ∈ S, neg k ∈ Lst S)
    (need : Finset (Finset (Fin n) → Bool)) (hneed : ∀ f, f ∈ need ↔ ∃ i, f = neg i) :
    (∀ (S : Finset (Fin n)) (p : Nat),
      (∃ C : Circuit, Monotone2 C ∧ ReadsBack (Lst S).length C ∧
        C.output < (Lst S).length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < (Lst S).length + C.size,
          ∀ x ∈ A, (C.wires ((Lst S).map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ↔
    ∀ i : Fin n, ∃ x : Finset (Fin n), i ∉ x ∧ x ∈ A ∧ insert i x ∈ A := by
  constructor
  · intro h i
    by_contra hc
    push Not at hc
    set S : Finset (Fin n) := Finset.univ.erase i with hS
    set L := Lst S with hL
    have ht : Reach L (fun _ => true) := reach_input L _ (hT S)
    have hf : Reach L (fun _ => false) := reach_input L _ (hF S)
    let atoms (x : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
      (x.toList.map bit) ++
        ((Finset.univ.filter fun k => k ∉ x ∧ k ≠ i).toList.map fun k => neg k)
    let term (x y : Finset (Fin n)) : Bool := (atoms x).all (fun g => g y)
    have hterm : ∀ x, Reach L (term x) := by
      intro x
      refine reach_all L (fun g => g) ht (atoms x) ?_
      intro g hg
      rcases List.mem_append.mp hg with h' | h'
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h'
        exact reach_input L _ (hbit S j)
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h'
        rw [Finset.mem_toList, Finset.mem_filter] at hk
        exact reach_input L _ (hn S k (by rw [hS]; exact Finset.mem_erase.mpr ⟨hk.2.2, Finset.mem_univ _⟩))
    let xs := (A.filter fun x => i ∉ x).toList
    have hbig : Reach L (fun y => xs.any (fun x => term x y)) :=
      reach_any L term hf xs (fun x _ => hterm x)
    obtain ⟨gs, hg, j, hj, hv⟩ := hbig [] (good_nil _)
    rw [List.nil_append] at hg hj hv
    have hval : ∀ y ∈ A, xs.any (fun x => term x y) = neg i y := by
      intro y hy
      rw [Bool.eq_iff_iff, List.any_eq_true, negT]
      constructor
      · rintro ⟨x, hx, hxy⟩ hiy
        simp only [xs, Finset.mem_toList, Finset.mem_filter] at hx
        simp only [term, List.all_eq_true] at hxy
        have hsub : x ⊆ y := by
          intro a ha
          have := hxy (bit a) (List.mem_append_left _
            (List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩))
          exact (bitT _ _).mp this
        have hrest : ∀ a ∈ y, a ≠ i → a ∈ x := by
          intro a ha hai
          by_contra hax
          have := hxy (neg a) (List.mem_append_right _ (List.mem_map.mpr
            ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, hai⟩), rfl⟩))
          exact (negT _ _).mp this ha
        have hye : y = insert i x := by
          ext a
          rw [Finset.mem_insert]
          constructor
          · intro ha
            by_cases hai : a = i
            · exact Or.inl hai
            · exact Or.inr (hrest a ha hai)
          · rintro (rfl | ha)
            · exact hiy
            · exact hsub ha
        exact hc x hx.2 hx.1 (hye ▸ hy)
      · intro hiy
        refine ⟨y, by simp [xs, hy, hiy], ?_⟩
        simp only [term, List.all_eq_true]
        intro g hg'
        rcases List.mem_append.mp hg' with h' | h'
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h'
          exact (bitT _ _).mpr (Finset.mem_toList.mp ha)
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h'
          rw [Finset.mem_toList, Finset.mem_filter] at hk
          exact (negT _ _).mpr hk.2.1
    have hpos : 0 < L.length := List.length_pos_of_mem (hF S)
    have hex := (h S gs.length).mp ⟨⟨gs, 0⟩, (by
        intro g hg'
        obtain ⟨a, b⟩ := hg.1 g hg'
        exact ⟨by rcases a with a | a <;> simp [a], b⟩), (by
        intro k hk a ha
        exact hg.2 k hk a ha), (by change 0 < L.length + gs.length; omega), le_refl _, (by
        intro f hfn
        obtain ⟨k, rfl⟩ := (hneed f).mp hfn
        by_cases hki : k = i
        · subst hki
          refine ⟨j, hj, fun y hy => ?_⟩
          rw [← hval y hy]
          exact hv y
        · have hk : neg k ∈ L := hn S k (by rw [hS]; exact Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩)
          obtain ⟨a, ha, e⟩ := List.getElem_of_mem hk
          refine ⟨a, by change a < L.length + gs.length; omega, fun y _ => ?_⟩
          change (run gs (inp L y)).getD a false = _
          rw [run_getD_lt _ _ _ (by rw [inp_length]; exact ha)]
          simp [inp, List.getD_eq_getElem?_getD, ha, e])⟩
    have := hex.1 i
    rw [hS] at this
    exact (Finset.mem_erase.mp this).1 rfl
  · intro h S p
    constructor
    · rintro ⟨C, hm, _, _, _, hc⟩
      have hall : ∀ i : Fin n, i ∈ S := by
        intro i
        by_contra hiS
        obtain ⟨x, hix, hxA, hyA⟩ := h i
        obtain ⟨j, _, hv⟩ := hc (neg i) ((hneed _).mpr ⟨i, rfl⟩)
        have h1 := hv x hxA
        have h2 := hv (insert i x) hyA
        rw [(negT i x).mpr hix] at h1
        have n2 : neg i (insert i x) = false := by
          rw [Bool.eq_false_iff]
          exact fun q => (negT _ _).mp q (Finset.mem_insert_self _ _)
        rw [n2] at h2
        rw [wires_eq] at h1 h2
        have hmono := mono_run C.gates ((Lst S).map (fun g => g x))
          ((Lst S).map (fun g => g (insert i x)))
          (fun g hg => by
            have := (hm g hg).1
            simpa using this)
          (by simp) (by
            intro a ha
            rcases Nat.lt_or_ge a (Lst S).length with hlt | hge
            · have ex : ∀ z, ((Lst S).map (fun g => g z)).getD a false = (Lst S)[a] z := by
                intro z; simp [List.getD_eq_getElem?_getD, hlt]
              rw [ex] at ha ⊢
              rcases hmem S _ (List.getElem_mem hlt) with e | e | ⟨b, e⟩ | ⟨k, hk, e⟩
              · rw [e] at ha; exact absurd ha (by simp)
              · rw [e]
              · rw [e] at ha ⊢
                exact (bitT _ _).mpr (Finset.mem_insert_of_mem ((bitT _ _).mp ha))
              · rw [e] at ha ⊢
                have hki : k ≠ i := fun q => hiS (q ▸ hk)
                refine (negT _ _).mpr (fun q => ?_)
                rcases Finset.mem_insert.mp q with q | q
                · exact hki q
                · exact (negT _ _).mp ha q
            · rw [getD_ge _ _ (by simpa using hge)] at ha
              exact absurd ha (by simp))
          j h1
        rw [h2] at hmono
        exact absurd hmono (by simp)
      refine ⟨hall, ?_⟩
      have : S = Finset.univ := Finset.eq_univ_of_forall hall
      rw [this, Finset.card_univ, Fintype.card_fin]
      omega
    · rintro ⟨hall, _⟩
      have hpos : 0 < (Lst S).length := List.length_pos_of_mem (hF S)
      refine ⟨⟨[], 0⟩, (by intro g hg; simp at hg), (by intro k hk; simp at hk),
        (by change 0 < (Lst S).length + 0; omega), Nat.zero_le _, ?_⟩
      intro f hfn
      obtain ⟨k, rfl⟩ := (hneed f).mp hfn
      obtain ⟨a, ha, e⟩ := List.getElem_of_mem (hn S k (hall k))
      refine ⟨a, by change a < (Lst S).length + 0; omega, fun y _ => ?_⟩
      change ((Lst S).map (fun g => g y)).getD a false = _
      simp [List.getD_eq_getElem?_getD, ha, e]

/- Breaking cost -/

theorem sum_split {n : ℕ} (i : Fin n) (f : Finset (Fin n) → ℕ) :
    ∑ x, f x = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), (f x + f (insert i x)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => i ∉ x) f]
  congr 1
  refine Finset.sum_nbij' (fun x => x.erase i) (fun x => insert i x) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp
  · intro x _; simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    exact Finset.insert_erase hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.erase_insert hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
    rw [Finset.insert_erase hx]

def cost {n : ℕ} (w : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => i ∉ x), min (w x) (w (insert i x))

theorem break_iff {n : ℕ} (w : Finset (Fin n) → ℕ) (D : ℕ) :
    (∀ lost : Finset (Fin n) → ℕ, (∑ x, lost x) < D → ∀ i : Fin n, ∃ x : Finset (Fin n),
      i ∉ x ∧ lost x < w x ∧ lost (insert i x) < w (insert i x)) ↔ ∀ i, D ≤ cost w i := by
  constructor
  · intro h i
    by_contra hc
    let lost : Finset (Fin n) → ℕ := fun x =>
      if i ∈ x then (if w x < w (x.erase i) then w x else 0)
      else (if w x ≤ w (insert i x) then w x else 0)
    have hsum : ∑ x, lost x = cost w i := by
      rw [sum_split i]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hix : i ∉ x := (Finset.mem_filter.mp hx).2
      simp only [lost, if_neg hix, if_pos (Finset.mem_insert_self i x), Finset.erase_insert hix]
      split_ifs <;> omega
    obtain ⟨x, hix, h1, h2⟩ := h lost (by omega) i
    simp only [lost, if_neg hix, if_pos (Finset.mem_insert_self i x), Finset.erase_insert hix] at h1 h2
    split_ifs at h1 h2 <;> omega
  · intro h lost hl i
    by_contra hc
    have : cost w i ≤ ∑ x, lost x := by
      rw [sum_split i lost]
      refine Finset.sum_le_sum (fun x hx => ?_)
      have hix : i ∉ x := (Finset.mem_filter.mp hx).2
      by_contra hlt
      exact hc ⟨x, hix, by omega, by omega⟩
    have := h i
    omega

def flipAt {n : ℕ} (b : Fin n) (x : Finset (Fin n)) : Finset (Fin n) :=
  if b ∈ x then x.erase b else insert b x

theorem flip_flip {n : ℕ} (b : Fin n) (x : Finset (Fin n)) : flipAt b (flipAt b x) = x := by
  unfold flipAt
  by_cases h : b ∈ x
  · simp [h, Finset.insert_erase h]
  · simp [h]

theorem mem_flip {n : ℕ} (b i : Fin n) (h : i ≠ b) (x : Finset (Fin n)) : i ∈ flipAt b x ↔ i ∈ x := by
  unfold flipAt
  split_ifs <;> simp [h]

theorem flip_insert {n : ℕ} (b i : Fin n) (h : i ≠ b) (x : Finset (Fin n)) :
    flipAt b (insert i x) = insert i (flipAt b x) := by
  unfold flipAt
  have : b ∈ insert i x ↔ b ∈ x := by simp [Ne.symm h]
  by_cases hb : b ∈ x
  · rw [if_pos (this.mpr hb), if_pos hb, Finset.erase_insert_of_ne h]
  · rw [if_neg (fun q => hb (this.mp q)), if_neg hb, Finset.insert_comm]

theorem cost_min {n : ℕ} (b : Fin n) (w : Finset (Fin n) → ℕ) (m : ℕ)
    (hw : ∀ x, w x + w (flipAt b x) = m) (i : Fin n) : cost w b ≤ cost w i := by
  by_cases hib : i = b
  · rw [hib]
  let g : Finset (Fin n) → ℕ := fun x => min (w x) (m - w x)
  have hg : ∀ x, g (flipAt b x) = g x := by
    intro x
    have := hw x
    simp only [g]; omega
  have h1 : ∑ x, g x = 2 * cost w b := by
    rw [sum_split b g, cost, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hbx : b ∉ x := (Finset.mem_filter.mp hx).2
    have e : flipAt b x = insert b x := if_neg hbx
    have := hg x
    have := hw x
    rw [e] at *
    simp only [g] at *
    omega
  have h2 : cost w i = ∑ x ∈ Finset.univ.filter (fun x => i ∉ x),
      min (w (flipAt b x)) (w (flipAt b (insert i x))) := by
    unfold cost
    refine Finset.sum_nbij' (flipAt b) (flipAt b) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simpa [mem_flip b i hib] using hx
    · intro x hx
      simpa [mem_flip b i hib] using hx
    · intro x _; exact flip_flip b x
    · intro x _; exact flip_flip b x
    · intro x _
      simp only [flip_insert b i hib, flip_flip]
  have h3 : ∑ x, g x ≤ cost w i + cost w i := by
    conv_rhs => arg 2; rw [h2]
    rw [sum_split i g, cost, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ => ?_)
    have a := hw x
    have c := hw (insert i x)
    simp only [g]
    omega
  omega

/- The coefficients -/

def phi (h t : ℕ) : ℕ := max t (h - 1 - t)

def coef (h s : ℕ) : ℤ := ∑ t ∈ Finset.range (s + 1), (-1) ^ (s - t) * (s.choose t : ℤ) * (phi h t : ℤ)

theorem newton (h t : ℕ) : (phi h t : ℤ) = ∑ s ∈ Finset.range (t + 1), (t.choose s : ℤ) * coef h s := by
  have a := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun u => (phi h u : ℤ)) t 0
  simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at a
  rw [a]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [fwdDiff_iter_eq_sum_shift]
  simp [coef]

def jmp (r : ℕ) : ℕ :=
  if r % 2 = 1 then Nat.choose (r-1) ((r-1)/2) else Nat.choose (r-2) ((r-2)/2) / (r/2)

theorem alt_lin (n : ℕ) : ∑ t ∈ Finset.range (n + 3), (-1 : ℤ) ^ t * ((n+2).choose t : ℤ) * (t : ℤ) = 0 := by
  rw [Finset.sum_range_succ']
  have e : ∀ k ∈ Finset.range (n + 2),
      (-1 : ℤ) ^ (k+1) * ((n+2).choose (k+1) : ℤ) * ((k+1 : ℕ) : ℤ)
      = -((n : ℤ)+2) * ((-1) ^ k * ((n+1).choose k : ℤ)) := by
    intro k _
    have h := Nat.add_one_mul_choose_eq (n+1) k
    have h' : ((n : ℤ) + 2) * ((n+1).choose k : ℤ) = ((n+2).choose (k+1) : ℤ) * ((k : ℤ)+1) := by
      exact_mod_cast h
    push_cast
    rw [pow_succ]
    linear_combination (-1 : ℤ) ^ k * h'
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  simp

theorem trunc (n : ℕ) : ∀ m : ℕ,
    ∑ t ∈ Finset.range (m + 1), (-1 : ℤ) ^ t * ((n+2).choose t : ℤ) * ((n : ℤ) + 1 - 2 * t)
    = (-1) ^ m * (2 * ((n : ℤ)+2) * (n.choose m : ℤ) - ((n : ℤ)+3) * ((n+1).choose m : ℤ))
  | 0 => by simp; ring
  | m+1 => by
    rw [Finset.sum_range_succ, trunc n m]
    have h := Nat.choose_mul_succ_eq (n+1) (m+1)
    have h' : ((n+1).choose (m+1) : ℤ) * ((n : ℤ)+2) = ((n+2).choose (m+1) : ℤ) * ((n : ℤ)+1-m) := by
      rcases Nat.lt_or_ge (n+1) m with hlt | hge
      · rw [Nat.choose_eq_zero_of_lt (show n+1 < m+1 by omega),
          Nat.choose_eq_zero_of_lt (show n+2 < m+1 by omega)]
        simp
      · have e : n + 1 + 1 - (m + 1) = n + 1 - m := by omega
        rw [e] at h
        have := congrArg (fun z : ℕ => (z : ℤ)) h
        simp only [Nat.cast_mul, Nat.cast_sub hge, Nat.cast_add, Nat.cast_one] at this
        linear_combination this
    have p1 : ((n+1).choose (m+1) : ℤ) = (n.choose m : ℤ) + (n.choose (m+1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ n m
    have p2 : ((n+2).choose (m+1) : ℤ) = ((n+1).choose m : ℤ) + ((n+1).choose (m+1) : ℤ) := by
      exact_mod_cast Nat.choose_succ_succ (n+1) m
    push_cast
    rw [pow_succ]
    linear_combination (-1 : ℤ) ^ m * 2 * h' - (-1 : ℤ) ^ m * 2 * ((n : ℤ)+2) * p1
      + (-1 : ℤ) ^ m * ((n : ℤ)+3) * p2

theorem coef_value (n : ℕ) : coef (n+2) (n+2) = (-1) ^ (n+2) *
    ((-1) ^ (n/2) * (2 * ((n : ℤ)+2) * (n.choose (n/2) : ℤ) - ((n : ℤ)+3) * ((n+1).choose (n/2) : ℤ))) := by
  rw [← trunc n (n/2)]
  have e : ∀ t ∈ Finset.range (n+2+1),
      (-1 : ℤ) ^ (n+2 - t) * ((n+2).choose t : ℤ) * (phi (n+2) t : ℤ)
      = (-1) ^ (n+2) * ((-1) ^ t * ((n+2).choose t : ℤ) * (t : ℤ)
        + if t < n/2+1 then (-1) ^ t * ((n+2).choose t : ℤ) * ((n : ℤ) + 1 - 2 * t) else 0) := by
    intro t ht
    have ht' : t ≤ n+2 := by have := Finset.mem_range.mp ht; omega
    have sg : (-1 : ℤ) ^ (n+2 - t) = (-1) ^ (n+2) * (-1) ^ t := by
      have : (-1 : ℤ) ^ (n+2) = (-1) ^ (n+2-t) * (-1) ^ t := by
        rw [← pow_add, Nat.sub_add_cancel ht']
      rw [this, mul_assoc, ← mul_pow]
      simp
    have ph : (phi (n+2) t : ℤ) = (t : ℤ) + if t < n/2+1 then ((n : ℤ) + 1 - 2 * t) else 0 := by
      unfold phi
      split_ifs with h
      · have : max t (n+2-1-t) = n+1-t := by omega
        rw [this]; omega
      · have : max t (n+2-1-t) = t := by omega
        rw [this]; simp
    rw [sg, ph]
    split_ifs <;> ring
  unfold coef
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_add_distrib, alt_lin, zero_add,
    ← Finset.sum_filter]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem coef_abs (r : ℕ) (hr : 1 ≤ r) : (coef r r).natAbs = jmp r ∧ 0 < jmp r := by
  rcases Nat.lt_or_ge r 2 with h2 | h2
  · have : r = 1 := by omega
    subst this
    decide
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
  rw [coef_value, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  simp only [Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  rcases Nat.even_or_odd' n with ⟨p, rfl | rfl⟩
  · have e1 : 2 * p / 2 = p := by omega
    have hj : jmp (2*p+2) = catalan p := by
      unfold jmp
      rw [if_neg (by omega)]
      have a : 2*p+2-2 = 2*p := by omega
      have b : (2*p+2)/2 = p+1 := by omega
      rw [a, e1, b, catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
    have hc : (p+1) * catalan p = (2*p).choose p := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact succ_mul_catalan_eq_centralBinom p
    have hc2 : (2*p+1).choose p = (2*p+1) * catalan p := by
      have h := Nat.choose_mul_succ_eq (2*p) p
      have a : 2*p+1-p = p+1 := by omega
      rw [a, ← hc] at h
      have : (2*p+1).choose p * (p+1) = ((2*p+1) * catalan p) * (p+1) := by
        rw [← h]; ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos p) this
    have hpos : 0 < catalan p := by
      have := Nat.choose_pos (show p ≤ 2*p by omega)
      rw [← hc] at this
      exact Nat.pos_of_mul_pos_left this
    rw [e1, hj]
    refine ⟨?_, hpos⟩
    have : (2 * (((2*p : ℕ) : ℤ)+2) * ((2*p).choose p : ℤ) - (((2*p : ℕ) : ℤ)+3) * ((2*p+1).choose p : ℤ))
        = (catalan p : ℤ) := by
      rw [← hc, hc2]; push_cast; ring
    rw [this, Int.natAbs_natCast]
  · have e1 : (2 * p + 1) / 2 = p := by omega
    have hsym : (2*p+2).choose (p+1) = 2 * (2*p+1).choose p := by
      have h := Nat.choose_succ_succ (2*p+1) p
      have s := Nat.choose_symm_of_eq_add (show 2*p+1 = (p+1) + p by omega)
      simp only [Nat.succ_eq_add_one] at h
      rw [show 2*p+2 = 2*p+1+1 by omega, h, s]; omega
    have hj : jmp (2*p+1+2) = 2 * (2*p+1).choose p := by
      unfold jmp
      rw [if_pos (by omega)]
      have a : 2*p+1+2-1 = 2*p+2 := by omega
      have b : (2*p+2)/2 = p+1 := by omega
      rw [a, b, hsym]
    have hc : (2*p+2).choose p * (p+2) = (2*p+1).choose p * (2*p+2) := by
      have h := Nat.choose_mul_succ_eq (2*p+1) p
      have a : 2*p+1+1-p = p+2 := by omega
      rw [a] at h
      exact h.symm
    have hc' : ((2*p+2).choose p : ℤ) * ((p : ℤ)+2) = ((2*p+1).choose p : ℤ) * (2*(p : ℤ)+2) := by
      exact_mod_cast hc
    have hpos : 0 < (2*p+1).choose p := Nat.choose_pos (by omega)
    rw [e1, hj]
    refine ⟨?_, by omega⟩
    have : (2 * (((2*p+1 : ℕ) : ℤ)+2) * ((2*p+1).choose p : ℤ)
        - (((2*p+1 : ℕ) : ℤ)+3) * ((2*p+1+1).choose p : ℤ))
        = ((2 * (2*p+1).choose p : ℕ) : ℤ) := by
      rw [show 2*p+1+1 = 2*p+2 by omega]
      push_cast
      linear_combination (-2 : ℤ) * hc'
    rw [this, Int.natAbs_natCast]

/- Incidence counts -/

section Count

variable {J V : Type} [DecidableEq V]

def cnt (A : Finset J) (F : J → Finset V) (T : Finset V) : ℤ :=
  ∑ j ∈ A, if T ⊆ F j then 1 else 0

def part (A : Finset J) (F : J → Finset V) (H U : Finset V) : ℤ :=
  ∑ j ∈ A, if F j ∩ H = U then 1 else 0

def val (A : Finset J) (F : J → Finset V) (H : Finset V) : ℤ :=
  ∑ j ∈ A, (phi H.card (F j ∩ H).card : ℤ)

theorem val_eq (A : Finset J) (F : J → Finset V) (H : Finset V) :
    val A F H = ∑ T ∈ H.powerset, coef H.card T.card * cnt A F T := by
  unfold val cnt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [newton]
  have e : ∑ T ∈ H.powerset, coef H.card T.card * (if T ⊆ F j then (1:ℤ) else 0)
      = ∑ T ∈ (F j ∩ H).powerset, coef H.card T.card := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff, and_comm]
  rw [e, Finset.sum_powerset_apply_card (fun s => coef H.card s)]
  simp [nsmul_eq_mul]

theorem inclusion_exclusion (X H U : Finset V) (hU : U ⊆ H) :
    (if X ∩ H = U then (1:ℤ) else 0)
    = ∑ W ∈ (H \ U).powerset, (-1) ^ W.card * (if U ∪ W ⊆ X then (1:ℤ) else 0) := by
  by_cases h : U ⊆ X
  · have e : ∑ W ∈ (H \ U).powerset, (-1 : ℤ) ^ W.card * (if U ∪ W ⊆ X then (1:ℤ) else 0)
        = ∑ W ∈ ((H \ U) ∩ X).powerset, (-1 : ℤ) ^ W.card := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext W
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff,
        Finset.union_subset_iff, h, true_and]
    rw [e, Finset.sum_powerset_neg_one_pow_card]
    have : X ∩ H = U ↔ (H \ U) ∩ X = ∅ := by
      constructor
      · intro q
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        rw [Finset.mem_inter, Finset.mem_sdiff] at ha
        exact ha.1.2 (q ▸ Finset.mem_inter.mpr ⟨ha.2, ha.1.1⟩)
      · intro q
        ext a
        rw [Finset.mem_inter]
        constructor
        · intro ⟨a1, a2⟩
          by_contra c
          have : a ∈ (H \ U) ∩ X := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨a2, c⟩, a1⟩
          rw [q] at this
          simp at this
        · intro a1
          exact ⟨h a1, hU a1⟩
    simp only [this]
  · have h1 : X ∩ H ≠ U := fun q => h (q ▸ Finset.inter_subset_left)
    rw [if_neg h1, eq_comm]
    refine Finset.sum_eq_zero (fun W _ => ?_)
    rw [if_neg (fun q => h (Finset.union_subset_iff.mp q).1), mul_zero]

theorem part_eq (A : Finset J) (F : J → Finset V) (H U : Finset V) (hU : U ⊆ H) :
    part A F H U = ∑ W ∈ (H \ U).powerset, (-1) ^ W.card * cnt A F (U ∪ W) := by
  unfold part cnt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => inclusion_exclusion (F j) H U hU)

theorem part_diff (A : Finset J) (F G : J → Finset V) (H U : Finset V) (hU : U ⊆ H)
    (low : ∀ T : Finset V, T.card < H.card → cnt A F T = cnt A G T) :
    part A F H U - part A G H U = (-1) ^ (H \ U).card * (cnt A F H - cnt A G H) := by
  rw [part_eq A F H U hU, part_eq A G H U hU, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single (H \ U)]
  · rw [Finset.union_sdiff_of_subset hU]; ring
  · intro W hW hne
    rw [Finset.mem_powerset] at hW
    have : (U ∪ W).card < H.card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset (Finset.union_subset hU (hW.trans Finset.sdiff_subset))).mpr ?_
      obtain ⟨a, ha, hna⟩ := Finset.exists_of_ssubset (hW.ssubset_of_ne hne)
      rw [Finset.mem_sdiff] at ha
      exact ⟨a, ha.1, fun q => (Finset.mem_union.mp q).elim ha.2 hna⟩
    rw [low _ this]; ring
  · intro h
    exact absurd (Finset.mem_powerset_self _) h

theorem sum_part (A : Finset J) (F : J → Finset V) (H : Finset V) :
    ∑ U ∈ H.powerset, part A F H U = (A.card : ℤ) := by
  unfold part
  rw [Finset.sum_comm]
  have : ∀ j ∈ A, ∑ U ∈ H.powerset, (if F j ∩ H = U then (1:ℤ) else 0) = 1 := by
    intro j _
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
  rw [Finset.sum_congr rfl this]
  simp

theorem part_nonneg (A : Finset J) (F : J → Finset V) (H U : Finset V) : 0 ≤ part A F H U := by
  unfold part
  exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

theorem size_bound (A : Finset J) (F G : J → Finset V) (H : Finset V) (hH : 1 ≤ H.card)
    (low : ∀ T : Finset V, T.card < H.card → cnt A F T = cnt A G T) :
    (cnt A F H - cnt A G H).natAbs * 2 ^ (H.card - 1) ≤ A.card := by
  have h1 : ∀ U ∈ H.powerset, |cnt A F H - cnt A G H| ≤ part A F H U + part A G H U := by
    intro U hU
    have d := part_diff A F G H U (Finset.mem_powerset.mp hU) low
    have a : |part A F H U - part A G H U| = |cnt A F H - cnt A G H| := by
      rw [d, abs_mul, abs_pow]; simp
    rw [← a, abs_le]
    have := part_nonneg A F H U
    have := part_nonneg A G H U
    constructor <;> omega
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_const, Finset.card_powerset, Finset.sum_add_distrib, sum_part, sum_part,
    nsmul_eq_mul, Int.abs_eq_natAbs] at h2
  have h3 : 2 ^ H.card * (cnt A F H - cnt A G H).natAbs ≤ A.card + A.card := by exact_mod_cast h2
  have h4 : 2 ^ H.card = 2 * 2 ^ (H.card - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hH]
  rw [h4, mul_assoc, mul_comm (2 ^ (H.card - 1))] at h3
  omega

theorem alt_choose (N E : Finset V) (h : E ⊆ N) :
    ∑ Z ∈ E.powerset, (-1 : ℤ) ^ Z.card * ((N \ Z).card.choose E.card : ℤ) = 1 := by
  have e : ∀ Z ∈ E.powerset, (-1 : ℤ) ^ Z.card * ((N \ Z).card.choose E.card : ℤ)
      = ∑ S ∈ N.powersetCard E.card, if Z ⊆ E \ S then (-1 : ℤ) ^ Z.card else 0 := by
    intro Z hZ
    rw [Finset.mem_powerset] at hZ
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (N.powersetCard E.card).filter (fun S => Z ⊆ E \ S) = (N \ Z).powersetCard E.card := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
      constructor
      · rintro ⟨⟨a, b⟩, _, d⟩
        exact ⟨⟨a, d.symm⟩, b⟩
      · rintro ⟨⟨a, d⟩, b⟩
        exact ⟨⟨a, b⟩, hZ, d.symm⟩
    rw [this, Finset.card_powersetCard]
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  have e2 : ∀ S ∈ N.powersetCard E.card,
      (∑ Z ∈ E.powerset, if Z ⊆ E \ S then (-1 : ℤ) ^ Z.card else 0) = if S = E then 1 else 0 := by
    intro S hS
    rw [← Finset.sum_filter]
    have : E.powerset.filter (fun Z => Z ⊆ E \ S) = (E \ S).powerset := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun q => q.2, fun q => ⟨q.trans Finset.sdiff_subset, q⟩⟩
    rw [this, Finset.sum_powerset_neg_one_pow_card]
    have : E \ S = ∅ ↔ S = E := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      constructor
      · intro q
        exact (Finset.eq_of_subset_of_card_le q (Finset.mem_powersetCard.mp hS).2.le).symm
      · rintro rfl; exact Finset.Subset.refl _
    simp only [this]
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq',
    if_pos (Finset.mem_powersetCard.mpr ⟨h, rfl⟩)]

theorem exists_changed [Fintype V] (A : Finset J) (F G : J → Finset V) (H U : Finset V) (hU : U ⊆ H)
    (k : ℕ) (hF : ∀ j ∈ A, (F j).card = k) (hG : ∀ j ∈ A, (G j).card = k) (hk : H.card ≤ k)
    (low : ∀ T : Finset V, T.card < H.card → cnt A F T = cnt A G T)
    (hd : cnt A F H ≠ cnt A G H) :
    ∃ W : Finset V, Disjoint W H ∧ (U ∪ W).card = H.card ∧ cnt A F (U ∪ W) ≠ cnt A G (U ∪ W) := by
  set e := H.card - U.card with he
  set Vs := (Finset.univ \ H).powersetCard e with hVs
  have key : ∀ F : J → Finset V, (∀ j ∈ A, (F j).card = k) →
      ∑ W ∈ Vs, cnt A F (U ∪ W)
      = ∑ T ∈ H.powerset, part A F H T * (if U ⊆ T then ((k - T.card).choose e : ℤ) else 0) := by
    intro F hF
    unfold cnt part
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := H.powerset)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have r : ∑ T ∈ H.powerset, (if F j ∩ H = T then (1:ℤ) else 0)
          * (if U ⊆ T then ((k - T.card).choose e : ℤ) else 0)
        = if U ⊆ F j ∩ H then ((k - (F j ∩ H).card).choose e : ℤ) else 0 := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_powerset.mpr Finset.inter_subset_right)]
    rw [r]
    by_cases h : U ⊆ F j
    · rw [if_pos (Finset.subset_inter h hU)]
      have s : Vs.filter (fun W => U ∪ W ⊆ F j) = (F j \ H).powersetCard e := by
        ext W
        simp only [hVs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
          Finset.union_subset_iff, h, true_and, Finset.subset_univ]
        tauto
      rw [← Finset.sum_filter, s, Finset.sum_const, Finset.card_powersetCard]
      have c := Finset.card_sdiff_add_card_inter (F j) H
      rw [hF j hj] at c
      have : (F j \ H).card = k - (F j ∩ H).card := by omega
      simp [this]
    · rw [if_neg (fun q => h (q.trans Finset.inter_subset_left))]
      refine Finset.sum_eq_zero (fun W _ => ?_)
      rw [if_neg (fun q => h (Finset.union_subset_iff.mp q).1)]
  have hU' : U.card ≤ H.card := Finset.card_le_card hU
  have hE : (H \ U).card = e := by rw [Finset.card_sdiff_of_subset hU]
  have total : ∑ W ∈ Vs, cnt A F (U ∪ W) - ∑ W ∈ Vs, cnt A G (U ∪ W)
      = (-1) ^ e * (cnt A F H - cnt A G H) := by
    rw [key F hF, key G hG, ← Finset.sum_sub_distrib]
    have m : ∀ T : Finset V,
        (part A F H T * (if U ⊆ T then ((k - T.card).choose e : ℤ) else 0))
        - (part A G H T * (if U ⊆ T then ((k - T.card).choose e : ℤ) else 0))
        = if U ⊆ T then (part A F H T - part A G H T) * ((k - T.card).choose e : ℤ) else 0 := by
      intro T
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun T _ => m T), ← Finset.sum_filter]
    have re : ∑ T ∈ H.powerset.filter (fun T => U ⊆ T),
          (part A F H T - part A G H T) * ((k - T.card).choose e : ℤ)
        = ∑ Z ∈ (H \ U).powerset,
          (part A F H (U ∪ Z) - part A G H (U ∪ Z)) * ((k - (U ∪ Z).card).choose e : ℤ) := by
      refine Finset.sum_nbij' (fun T => T \ U) (fun Z => U ∪ Z) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl _))
      · intro Z hZ
        rw [Finset.mem_powerset] at hZ
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hU (hZ.trans Finset.sdiff_subset), Finset.subset_union_left⟩
      · intro T hT
        rw [Finset.mem_filter] at hT
        exact Finset.union_sdiff_of_subset hT.2
      · intro Z hZ
        rw [Finset.mem_powerset] at hZ
        exact Finset.union_sdiff_cancel_left (Finset.disjoint_of_subset_right hZ Finset.disjoint_sdiff)
      · intro T hT
        rw [Finset.mem_filter] at hT
        simp only [Finset.union_sdiff_of_subset hT.2]
    rw [re]
    have each : ∀ Z ∈ (H \ U).powerset,
        (part A F H (U ∪ Z) - part A G H (U ∪ Z)) * ((k - (U ∪ Z).card).choose e : ℤ)
        = ((-1) ^ e * (cnt A F H - cnt A G H)) *
          ((-1) ^ Z.card * (((Finset.range (k - U.card)).card - Z.card).choose e : ℤ)) := by
      intro Z hZ
      rw [Finset.mem_powerset] at hZ
      have hZU : Disjoint U Z := Finset.disjoint_of_subset_right hZ Finset.disjoint_sdiff
      have hUZ : U ∪ Z ⊆ H := Finset.union_subset hU (hZ.trans Finset.sdiff_subset)
      have c1 : (U ∪ Z).card = U.card + Z.card := Finset.card_union_of_disjoint hZU
      have c2 : (H \ (U ∪ Z)).card = e - Z.card := by
        rw [Finset.card_sdiff_of_subset hUZ, c1]; omega
      have c3 : Z.card ≤ e := hE ▸ Finset.card_le_card hZ
      have sg : (-1 : ℤ) ^ (e - Z.card) = (-1) ^ e * (-1) ^ Z.card := by
        have : (-1 : ℤ) ^ e = (-1) ^ (e - Z.card) * (-1) ^ Z.card := by
          rw [← pow_add, Nat.sub_add_cancel c3]
        rw [this, mul_assoc, ← mul_pow]
        simp
      rw [part_diff A F G H (U ∪ Z) hUZ low, c2, sg, Finset.card_range, c1, Nat.sub_add_eq]
      ring
    rw [Finset.sum_congr rfl each, ← Finset.mul_sum]
    have one : ∑ Z ∈ (H \ U).powerset,
        (-1 : ℤ) ^ Z.card * (((Finset.range (k - U.card)).card - Z.card).choose e : ℤ) = 1 := by
      have hle : (H \ U).card ≤ (Finset.range (k - U.card)).card := by
        rw [Finset.card_range, hE]; omega
      obtain ⟨E, hEs, hEc⟩ := Finset.exists_subset_card_eq hle
      have a := alt_choose (Finset.range (k - U.card)) E hEs
      rw [Finset.sum_powerset_apply_card (fun z => (-1 : ℤ) ^ z *
        (((Finset.range (k - U.card)).card - z).choose e : ℤ))]
      have b : ∑ Z ∈ E.powerset, (-1 : ℤ) ^ Z.card *
          (((Finset.range (k - U.card)).card - Z.card).choose e : ℤ) = 1 := by
        refine Eq.trans ?_ a
        refine Finset.sum_congr rfl (fun Z hZ => ?_)
        rw [Finset.mem_powerset] at hZ
        rw [Finset.card_sdiff_of_subset (hZ.trans hEs), hEc, hE]
      rw [Finset.sum_powerset_apply_card (fun z => (-1 : ℤ) ^ z *
        (((Finset.range (k - U.card)).card - z).choose e : ℤ)), hEc] at b
      exact b
    rw [one, mul_one]
  have : ∃ W ∈ Vs, cnt A F (U ∪ W) ≠ cnt A G (U ∪ W) := by
    by_contra c
    push Not at c
    rw [Finset.sum_congr rfl c, sub_self] at total
    have : cnt A F H - cnt A G H = 0 := by
      rcases mul_eq_zero.mp total.symm with h | h
      · exact absurd h (pow_ne_zero _ (by norm_num))
      · exact h
    exact hd (by omega)
  obtain ⟨W, hW, hne⟩ := this
  rw [hVs, Finset.mem_powersetCard, Finset.subset_sdiff] at hW
  refine ⟨W, hW.1.2, ?_, hne⟩
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hU hW.1.2.symm), hW.2]
  omega

end Count

/- The extremal construction -/

section Pairs

variable {r K : ℕ} (a c : Fin r → Fin K) (R : Finset (Fin K))

def pick (e : Finset (Fin r)) (i : Fin r) : Fin K := if i ∈ e then c i else a i

def chosen (e : Finset (Fin r)) : Finset (Fin K) := Finset.univ.image (pick a c e)

variable (ha : Function.Injective a) (hc : Function.Injective c) (hac : ∀ i j, a i ≠ c j)
  (hRa : ∀ i, a i ∉ R) (hRc : ∀ i, c i ∉ R)

include ha hc hac

theorem pick_eq_a (e : Finset (Fin r)) (i j : Fin r) : pick a c e j = a i ↔ j = i ∧ i ∉ e := by
  unfold pick
  split_ifs with h
  · constructor
    · intro q; exact absurd q.symm (hac i j)
    · rintro ⟨rfl, q⟩; exact absurd h q
  · constructor
    · intro q; have := ha q; subst this; exact ⟨rfl, h⟩
    · rintro ⟨rfl, _⟩; rfl

theorem pick_eq_c (e : Finset (Fin r)) (i j : Fin r) : pick a c e j = c i ↔ j = i ∧ i ∈ e := by
  unfold pick
  split_ifs with h
  · constructor
    · intro q; have := hc q; subst this; exact ⟨rfl, h⟩
    · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro q; exact absurd q (hac j i)
    · rintro ⟨rfl, q⟩; exact absurd q h

theorem pick_inj (e : Finset (Fin r)) : Function.Injective (pick a c e) := by
  intro i j h
  by_cases hj : j ∈ e
  · have : pick a c e j = c j := if_pos hj
    rw [this] at h
    exact ((pick_eq_c a c ha hc hac e j i).mp h).1
  · have : pick a c e j = a j := if_neg hj
    rw [this] at h
    exact ((pick_eq_a a c ha hc hac e j i).mp h).1

theorem chosen_card (e : Finset (Fin r)) : (chosen a c e).card = r := by
  rw [chosen, Finset.card_image_of_injective _ (pick_inj a c ha hc hac e)]
  simp

theorem chosen_a (e : Finset (Fin r)) (i : Fin r) : a i ∈ chosen a c e ↔ i ∉ e := by
  simp only [chosen, Finset.mem_image, Finset.mem_univ, true_and, pick_eq_a a c ha hc hac]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨i, rfl, h⟩

theorem chosen_c (e : Finset (Fin r)) (i : Fin r) : c i ∈ chosen a c e ↔ i ∈ e := by
  simp only [chosen, Finset.mem_image, Finset.mem_univ, true_and, pick_eq_c a c ha hc hac]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨i, rfl, h⟩

def sgn (T : Finset (Fin K)) : ℤ :=
  ∑ e : Finset (Fin r), (-1) ^ e.card * (if T ⊆ chosen a c e ∪ R then 1 else 0)

omit ha hc hac in
theorem toggle_sign (i : Fin r) (e : Finset (Fin r)) :
    (-1 : ℤ) ^ (symmDiff e {i}).card = -(-1) ^ e.card := by
  by_cases h : i ∈ e
  · have : symmDiff e {i} = e.erase i := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj]
    rw [this]
    have := Finset.card_erase_add_one h
    rw [← this, pow_succ]; ring
  · have : symmDiff e {i} = insert i e := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj]
    rw [this, Finset.card_insert_of_notMem h, pow_succ]; ring

include hRa hRc in
theorem sgn_zero (T : Finset (Fin K)) (i : Fin r) (h1 : a i ∉ T) (h2 : c i ∉ T) :
    sgn a c R T = 0 := by
  have inv : ∀ e : Finset (Fin r), (T ⊆ chosen a c (symmDiff e {i}) ∪ R) ↔ (T ⊆ chosen a c e ∪ R) := by
    have one : ∀ e e' : Finset (Fin r), (∀ j, j ≠ i → (j ∈ e ↔ j ∈ e')) →
        T ⊆ chosen a c e ∪ R → T ⊆ chosen a c e' ∪ R := by
      intro e e' hee h x hx
      rcases Finset.mem_union.mp (h hx) with q | q
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp q
        have hji : j ≠ i := by
          intro q'
          subst q'
          unfold pick at hx
          split_ifs at hx
          · exact h2 hx
          · exact h1 hx
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩)
        unfold pick
        simp only [hee j hji]
      · exact Finset.mem_union_right _ q
    intro e
    have s : ∀ j, j ≠ i → (j ∈ symmDiff e {i} ↔ j ∈ e) := by
      intro j hj
      simp [Finset.mem_symmDiff, hj]
    exact ⟨one _ _ s, one _ _ (fun j hj => (s j hj).symm)⟩
  have : sgn a c R T = -sgn a c R T := by
    unfold sgn
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' (fun e => symmDiff e {i}) (fun e => symmDiff e {i})
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun e _ => symmDiff_symmDiff_cancel_right _ _)
      (fun e _ => symmDiff_symmDiff_cancel_right _ _) (fun e _ => ?_)
    simp only [inv e, toggle_sign]
    ring
  omega

include hRa hRc in
theorem sgn_chosen (e0 : Finset (Fin r)) : sgn a c R (chosen a c e0) = (-1) ^ e0.card := by
  unfold sgn
  rw [Finset.sum_eq_single e0]
  · rw [if_pos Finset.subset_union_left, mul_one]
  · intro e _ hne
    rw [if_neg, mul_zero]
    intro h
    apply hne
    ext i
    by_cases hi : i ∈ e0
    · have : c i ∈ chosen a c e0 := (chosen_c a c ha hc hac e0 i).mpr hi
      rcases Finset.mem_union.mp (h this) with q | q
      · exact iff_of_true ((chosen_c a c ha hc hac e i).mp q) hi
      · exact absurd q (hRc i)
    · have : a i ∈ chosen a c e0 := (chosen_a a c ha hc hac e0 i).mpr hi
      rcases Finset.mem_union.mp (h this) with q | q
      · exact iff_of_false ((chosen_a a c ha hc hac e i).mp q) hi
      · exact absurd q (hRa i)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hits_all (T : Finset (Fin K)) (hT : T.card = r) (h : ∀ i, a i ∈ T ∨ c i ∈ T) :
    ∃ e, T = chosen a c e := by
  refine ⟨Finset.univ.filter (fun i => c i ∈ T), ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    unfold pick
    split_ifs with q
    · exact (Finset.mem_filter.mp q).2
    · rcases h i with h' | h'
      · exact h'
      · exact absurd (show i ∈ Finset.univ.filter (fun i => c i ∈ T) from
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩) q
  · rw [chosen_card a c ha hc hac, hT]

include hRa hRc in
theorem sgn_low (T : Finset (Fin K)) (hT : T.card < r) : sgn a c R T = 0 := by
  have : ∃ i, a i ∉ T ∧ c i ∉ T := by
    by_contra q
    have h : ∀ i, a i ∈ T ∨ c i ∈ T := by
      intro i
      by_contra z
      push Not at z
      exact q ⟨i, z⟩
    have : (chosen a c (Finset.univ.filter (fun i => c i ∈ T))) ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      unfold pick
      split_ifs with q
      · exact (Finset.mem_filter.mp q).2
      · rcases h i with h' | h'
        · exact h'
        · exact absurd (show i ∈ Finset.univ.filter (fun i => c i ∈ T) from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩) q
    have := Finset.card_le_card this
    rw [chosen_card a c ha hc hac] at this
    omega
  obtain ⟨i, h1, h2⟩ := this
  exact sgn_zero a c R ha hc hac hRa hRc T i h1 h2

include hRa hRc in
theorem sgn_top (T : Finset (Fin K)) (hT : T.card = r) :
    sgn a c R T ≠ 0 ↔ ∃ e, T = chosen a c e := by
  constructor
  · intro h
    refine hits_all a c ha hc hac T hT (fun i => ?_)
    by_contra z
    push Not at z
    exact h (sgn_zero a c R ha hc hac hRa hRc T i z.1 z.2)
  · rintro ⟨e, rfl⟩
    rw [sgn_chosen a c R ha hc hac hRa hRc]
    exact pow_ne_zero _ (by norm_num)

end Pairs

theorem half_card (r : ℕ) (hr : 1 ≤ r) :
    (Finset.univ.filter (fun e : Finset (Fin r) => Even e.card)).card = 2 ^ (r - 1) ∧
    (Finset.univ.filter (fun e : Finset (Fin r) => ¬ Even e.card)).card = 2 ^ (r - 1) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun e : Finset (Fin r) => Even e.card)
  have h2 : ∑ e : Finset (Fin r), (-1 : ℤ) ^ e.card = 0 := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    rw [← Finset.powerset_univ, Finset.sum_powerset_neg_one_pow_card,
      if_neg Finset.univ_nonempty.ne_empty]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Finset (Fin r) => Even e.card),
    Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2.neg_one_pow),
    Finset.sum_congr rfl (fun e he =>
      (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp he).2).neg_one_pow)] at h2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h2
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
  have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr]
  omega

theorem bank_exists {J : Type} [Fintype J] [DecidableEq J] {V : Type} [DecidableEq V]
    {β : Type} [DecidableEq β] (A : Finset J) (q : ℕ) (E : Finset β) (B : β → Finset V)
    (k : ℕ) (hB : ∀ e ∈ E, (B e).card = k) (hA : A.card = q * E.card) :
    ∃ F : J → Finset V, (∀ j ∈ A, (F j).card = k) ∧ (∀ j, j ∉ A → F j = ∅) ∧
      ∀ T, cnt A F T = (q : ℤ) * ∑ e ∈ E, if T ⊆ B e then 1 else 0 := by
  have eqv : A ≃ Fin q × E := Fintype.equivOfCardEq (by simp [hA])
  refine ⟨fun j => if h : j ∈ A then B (eqv ⟨j, h⟩).2.1 else ∅, ?_, ?_, ?_⟩
  · intro j hj
    simp only [dif_pos hj]
    exact hB _ (eqv ⟨j, hj⟩).2.2
  · intro j hj
    simp only [dif_neg hj]
  · intro T
    unfold cnt
    rw [← Finset.sum_coe_sort A, ← Finset.sum_coe_sort E]
    have : ∀ j : A, (if T ⊆ (if h : (j:J) ∈ A then B (eqv ⟨j, h⟩).2.1 else ∅) then (1:ℤ) else 0)
        = (fun p : Fin q × E => if T ⊆ B p.2.1 then (1:ℤ) else 0) (eqv j) := by
      intro j
      simp only [dif_pos j.2, Subtype.coe_eta]
    simp only [this]
    rw [Equiv.sum_comp eqv (fun p : Fin q × E => if T ⊆ B p.2.1 then (1:ℤ) else 0),
      Fintype.sum_prod_type]
    simp

theorem extremal {J : Type} [Fintype J] [DecidableEq J] (k r q : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (qpos : 0 < q) (hP : q * 2 ^ (r-1) ≤ Fintype.card J) :
    ∃ (A : Finset J) (F G : J → Finset (Fin (2*k+1))) (Ts : Finset (Finset (Fin (2*k+1)))),
      A.card = q * 2 ^ (r-1) ∧ (∀ j ∈ A, (F j).card = k) ∧ (∀ j, j ∉ A → F j = ∅) ∧
      (∀ j ∈ A, (G j).card = k) ∧ (∀ j, j ∉ A → G j = ∅) ∧
      (∀ T, T.card < r → cnt A F T = cnt A G T) ∧ Ts.card = 2 ^ r ∧
      (∀ T, T.card = r → (cnt A F T ≠ cnt A G T ↔ T ∈ Ts)) ∧
      (∀ T ∈ Ts, T.card = r ∧ (cnt A F T - cnt A G T).natAbs = q) := by
  let a : Fin r → Fin (2*k+1) := fun i => ⟨i.val, by have := i.2; omega⟩
  let c : Fin r → Fin (2*k+1) := fun i => ⟨r + i.val, by have := i.2; omega⟩
  let R : Finset (Fin (2*k+1)) := Finset.univ.image (fun i : Fin (k - r) => ⟨2*r + i.val, by have := i.2; omega⟩)
  have ha : Function.Injective a := by
    intro i j h
    exact Fin.ext (by simpa [a] using h)
  have hc : Function.Injective c := by
    intro i j h
    exact Fin.ext (by simpa [c] using h)
  have hac : ∀ i j, a i ≠ c j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [a, c] at this
    have := i.2
    omega
  have hRa : ∀ i, a i ∉ R := by
    intro i h
    obtain ⟨x, _, e⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val e
    simp only [a] at this
    have := i.2
    omega
  have hRc : ∀ i, c i ∉ R := by
    intro i h
    obtain ⟨x, _, e⟩ := Finset.mem_image.mp h
    have := congrArg Fin.val e
    simp only [c] at this
    have := i.2
    omega
  have hRcard : R.card = k - r := by
    simp only [R]
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h
      exact Fin.ext (by simpa using h)
  have hB : ∀ e : Finset (Fin r), (chosen a c e ∪ R).card = k := by
    intro e
    have d : Disjoint (chosen a c e) R := by
      rw [Finset.disjoint_left]
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      unfold pick
      split_ifs
      · exact hRc i
      · exact hRa i
    rw [Finset.card_union_of_disjoint d, chosen_card a c ha hc hac, hRcard]
    omega
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset J))
    (n := q * 2 ^ (r-1)) (by rw [Finset.card_univ]; exact hP)
  obtain ⟨h0, h1⟩ := half_card r hr
  obtain ⟨F, F1, F2, F3⟩ := bank_exists A q _ (fun e => chosen a c e ∪ R) k (fun e _ => hB e)
    (by rw [h0]; exact hA)
  obtain ⟨G, G1, G2, G3⟩ := bank_exists A q _ (fun e => chosen a c e ∪ R) k (fun e _ => hB e)
    (by rw [h1]; exact hA)
  have diff : ∀ T, cnt A F T - cnt A G T = (q:ℤ) * sgn a c R T := by
    intro T
    rw [F3, G3, ← mul_sub]
    congr 1
    unfold sgn
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : Finset (Fin r) => Even e.card),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun e he => ?_)
      rw [(Finset.mem_filter.mp he).2.neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl (fun e he => ?_)
      rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp he).2).neg_one_pow, neg_one_mul]
  have hq : ∀ T : Finset (Fin (2*k+1)), (cnt A F T ≠ cnt A G T ↔ sgn a c R T ≠ 0) := by
    intro T
    rw [← sub_ne_zero, diff, mul_ne_zero_iff]
    exact ⟨fun h => h.2, fun h => ⟨by exact_mod_cast qpos.ne', h⟩⟩
  refine ⟨A, F, G, Finset.univ.image (chosen a c), hA, F1, F2, G1, G2, ?_, ?_, ?_, ?_⟩
  · intro T hT
    have := diff T
    rw [sgn_low a c R ha hc hac hRa hRc T hT, mul_zero] at this
    omega
  · rw [Finset.card_image_of_injective]
    · simp
    · intro e e' h
      ext i
      rw [← chosen_c a c ha hc hac e i, ← chosen_c a c ha hc hac e' i, h]
  · intro T hT
    rw [hq, sgn_top a c R ha hc hac hRa hRc T hT]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  · intro T hT
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨chosen_card a c ha hc hac e, ?_⟩
    rw [diff, sgn_chosen a c R ha hc hac hRa hRc, Int.natAbs_mul, Int.natAbs_pow]
    simp

/- The score -/

theorem lo_hi_block {n P : ℕ} (b : Fin n) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x})
    (c : Finset (Fin P)) (j : Fin P) :
    ((row j).val ∈ c.image (fun j => (row j).val) ∪ (Finset.univ \ c).image (fun j => insert b (row j).val)
      ↔ j ∈ c) ∧
    (insert b (row j).val ∈ c.image (fun j => (row j).val) ∪
      (Finset.univ \ c).image (fun j => insert b (row j).val) ↔ j ∉ c) := by
  have inj : ∀ a d : Fin P, (row a).val = (row d).val → a = d :=
    fun a d h => row.injective (Subtype.ext h)
  have ne : ∀ a d : Fin P, (row a).val ≠ insert b (row d).val := by
    intro a d h
    exact (row a).2 (h ▸ Finset.mem_insert_self _ _)
  have inj2 : ∀ a d : Fin P, insert b (row a).val = insert b (row d).val → a = d := by
    intro a d h
    apply inj
    have := congrArg (fun s => Finset.erase s b) h
    simpa [Finset.erase_insert (row a).2, Finset.erase_insert (row d).2] using this
  constructor
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, e⟩ | ⟨a, _, e⟩)
      · exact inj _ _ e ▸ ha
      · exact absurd e.symm (ne _ _)
    · intro h; exact Or.inl ⟨j, h, rfl⟩
  · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (⟨a, _, e⟩ | ⟨a, ha, e⟩)
      · exact absurd e (ne _ _)
      · exact inj2 _ _ e ▸ (Finset.mem_sdiff.mp ha).2
    · intro h
      exact Or.inr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem score_formula {n P K : ℕ} (b : Fin n) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x})
    (block : Finset (Fin P) → Finset (Finset (Fin n)))
    (hblock : ∀ c, block c = c.image (fun j => (row j).val) ∪
      (Finset.univ \ c).image (fun j => insert b (row j).val))
    (F : Fin P → Finset (Fin K)) (H : Finset (Fin K))
    (C : Fin K → Finset (Fin P)) (hC : ∀ i j, j ∈ C i ↔ i ∈ F j)
    (w : Finset (Fin n) → ℕ)
    (S : Finset (Fin n) → Finset (Fin K))
    (hS : ∀ x i, i ∈ S x ↔ i ∉ H ∧ x ∈ block (C i)) (hwS : ∀ x, w x = (S x).card) :
    (∀ i, cost w b ≤ cost w i) ∧
      cost w b = ∑ j : Fin P, min (F j \ H).card (K - H.card - (F j \ H).card) := by
  have lo : ∀ j, S (row j).val = F j \ H := by
    intro j
    ext i
    rw [hS, hblock, (lo_hi_block b row (C i) j).1, hC, Finset.mem_sdiff, and_comm]
  have hi : ∀ j, S (insert b (row j).val) = Hᶜ \ (F j \ H) := by
    intro j
    ext i
    rw [hS, hblock, (lo_hi_block b row (C i) j).2, hC, Finset.mem_sdiff, Finset.mem_sdiff,
      Finset.mem_compl]
    tauto
  have hm : ∀ j, w (row j).val + w (insert b (row j).val) = K - H.card := by
    intro j
    rw [hwS, hwS, lo, hi]
    have sub : F j \ H ⊆ Hᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    rw [add_comm, Finset.card_sdiff_add_card_eq_card sub, Finset.card_compl, Fintype.card_fin]
  have hflip : ∀ x, w x + w (flipAt b x) = K - H.card := by
    intro x
    by_cases hx : b ∈ x
    · have e : flipAt b x = x.erase b := if_pos hx
      have h := hm (row.symm ⟨x.erase b, Finset.notMem_erase _ _⟩)
      simp only [Equiv.apply_symm_apply, Finset.insert_erase hx] at h
      rw [e]; omega
    · have e : flipAt b x = insert b x := if_neg hx
      have h := hm (row.symm ⟨x, hx⟩)
      simp only [Equiv.apply_symm_apply] at h
      rw [e]; exact h
  refine ⟨fun i => cost_min b w _ hflip i, ?_⟩
  unfold cost
  rw [Finset.sum_subtype (p := fun x => b ∉ x) (Finset.univ.filter (fun x => b ∉ x)) (by simp)
    (fun x => min (w x) (w (insert b x))), ← Equiv.sum_comp row]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h1 := hm j
  have h2 : w (row j).val = (F j \ H).card := by rw [hwS, lo]
  have h3 : w (insert b (row j).val) = K - H.card - (F j \ H).card := by omega
  rw [h2, h3]

theorem score_sum {J : Type} [Fintype J] [DecidableEq J] (k r : ℕ) (hrk : r ≤ k)
    (A : Finset J) (F : J → Finset (Fin (2*k+1)))
    (hA : ∀ j ∈ A, (F j).card = k) (h0 : ∀ j, j ∉ A → F j = ∅)
    (H : Finset (Fin (2*k+1))) (hH : H.card ≤ r) :
    ((∑ j : J, min (F j \ H).card (2*k+1 - H.card - (F j \ H).card) : ℕ) : ℤ)
      = (k : ℤ) * A.card - val A F H := by
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  swap
  · intro j _ hj
    rw [h0 j hj]
    simp
  unfold val
  rw [mul_comm (k : ℤ), ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have c := Finset.card_sdiff_add_card_inter (F j) H
  rw [hA j hj] at c
  have t1 : (F j ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
  have e : min (F j \ H).card (2*k+1 - H.card - (F j \ H).card) + phi H.card (F j ∩ H).card = k := by
    unfold phi; omega
  omega

theorem final {J : Type} [Fintype J] [DecidableEq J] (k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (score : (J → Finset (Fin (2*k+1))) → Finset (Fin (2*k+1)) → ℕ)
    (hscore : ∀ A F, (∀ j ∈ A, (F j).card = k) → (∀ j, j ∉ A → F j = ∅) →
      ∀ H : Finset (Fin (2*k+1)), H.card ≤ r → (score F H : ℤ) = (k : ℤ) * A.card - val A F H)
    (E : Finset (Finset (Fin (2*k+1)))) (hE : ∀ H, H ∈ E ↔ H.card = r)
    (changed : (J → Finset (Fin (2*k+1))) → (J → Finset (Fin (2*k+1))) → Finset (Finset (Fin (2*k+1))))
    (hch : ∀ F G H, H ∈ changed F G ↔ H ∈ E ∧ score F H ≠ score G H) :
    (∀ (A : Finset J) (F G : J → Finset (Fin (2*k+1))),
      ((∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅) →
      ((∀ j ∈ A, (G j).card = k) ∧ ∀ j, j ∉ A → G j = ∅) →
      (∀ H : Finset (Fin (2*k+1)), H.card < r → score F H = score G H) → ∀ H ∈ E,
        ∃ q : ℕ, Nat.dist (score F H) (score G H) = q * jmp r ∧
          q * 2^(r-1) ≤ A.card ∧ (0 < q → 2^r ≤ (changed F G).card)) ∧
    (∀ q : ℕ, 0 < q → q * 2^(r-1) ≤ Fintype.card J →
      ∃ (A : Finset J) (F G : J → Finset (Fin (2*k+1))),
        A.card = q * 2^(r-1) ∧ ((∀ j ∈ A, (F j).card = k) ∧ ∀ j, j ∉ A → F j = ∅) ∧
        ((∀ j ∈ A, (G j).card = k) ∧ ∀ j, j ∉ A → G j = ∅) ∧
        (∀ H : Finset (Fin (2*k+1)), H.card < r → score F H = score G H) ∧
        (changed F G).card = 2^r ∧
        ∀ H ∈ changed F G, Nat.dist (score F H) (score G H) = q * jmp r) := by
  have dist_eq : ∀ (x y : ℕ) (z : ℤ), (x : ℤ) - y = z → Nat.dist x y = z.natAbs := by
    intro x y z h
    unfold Nat.dist
    omega
  have dval : ∀ (A : Finset J) (F G : J → Finset (Fin (2*k+1))) (H : Finset (Fin (2*k+1))),
      (∀ T, T.card < H.card → cnt A F T = cnt A G T) →
      val A F H - val A G H = coef H.card H.card * (cnt A F H - cnt A G H) := by
    intro A F G H low
    rw [val_eq, val_eq, ← Finset.sum_sub_distrib, Finset.sum_eq_single H]
    · ring
    · intro T hT hne
      rw [low T (Finset.card_lt_card ((Finset.mem_powerset.mp hT).ssubset_of_ne hne)), sub_self]
    · intro h; exact absurd (Finset.mem_powerset_self _) h
  have top : ∀ (A : Finset J) (F G : J → Finset (Fin (2*k+1))),
      (∀ j ∈ A, (F j).card = k) → (∀ j, j ∉ A → F j = ∅) →
      (∀ j ∈ A, (G j).card = k) → (∀ j, j ∉ A → G j = ∅) →
      (∀ T : Finset (Fin (2*k+1)), T.card < r → cnt A F T = cnt A G T) →
      ∀ H : Finset (Fin (2*k+1)), H.card = r →
        Nat.dist (score F H) (score G H) = (cnt A F H - cnt A G H).natAbs * jmp r := by
    intro A F G a1 a2 b1 b2 low H hH
    have d := dval A F G H (fun T hT => low T (hH ▸ hT))
    rw [hH] at d
    have s1 := hscore A F a1 a2 H hH.le
    have s2 := hscore A G b1 b2 H hH.le
    rw [dist_eq _ _ (-(coef r r * (cnt A F H - cnt A G H))) (by rw [s1, s2, ← d]; ring),
      Int.natAbs_neg, Int.natAbs_mul, (coef_abs r hr).1, mul_comm]
  have jpos := (coef_abs r hr).2
  have ne_of : ∀ (A : Finset J) (F G : J → Finset (Fin (2*k+1))) (H : Finset (Fin (2*k+1))),
      Nat.dist (score F H) (score G H) = (cnt A F H - cnt A G H).natAbs * jmp r →
      (score F H ≠ score G H ↔ cnt A F H ≠ cnt A G H) := by
    intro A F G H h
    constructor
    · intro hne q
      rw [q, sub_self] at h
      simp only [Int.natAbs_zero, zero_mul] at h
      exact hne (Nat.eq_of_dist_eq_zero h)
    · intro hne q
      rw [q, Nat.dist_self] at h
      rcases Nat.mul_eq_zero.mp h.symm with z | z
      · omega
      · omega
  constructor
  · intro A F G ⟨a1, a2⟩ ⟨b1, b2⟩ before H hHE
    have hH : H.card = r := (hE H).mp hHE
    have low : ∀ m, ∀ T : Finset (Fin (2*k+1)), T.card = m → m < r → cnt A F T = cnt A G T := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro T hT hm
        rcases Nat.eq_zero_or_pos m with m0 | mpos
        · have : T = ∅ := Finset.card_eq_zero.mp (hT.trans m0)
          subst this
          simp [cnt]
        have d := dval A F G T (fun U hU => ih U.card (hT ▸ hU) U rfl (by omega))
        have s1 := hscore A F a1 a2 T (by omega)
        have s2 := hscore A G b1 b2 T (by omega)
        have e := before T (by omega)
        rw [e, s2] at s1
        have z : coef T.card T.card * (cnt A F T - cnt A G T) = 0 := by omega
        have c := coef_abs m mpos
        rw [hT] at z
        rcases mul_eq_zero.mp z with z | z
        · rw [z] at c
          simp only [Int.natAbs_zero] at c
          omega
        · omega
    have low' : ∀ T : Finset (Fin (2*k+1)), T.card < r → cnt A F T = cnt A G T :=
      fun T hT => low T.card T rfl hT
    refine ⟨(cnt A F H - cnt A G H).natAbs, top A F G a1 a2 b1 b2 low' H hH, ?_, ?_⟩
    · have := size_bound A F G H (by omega) (fun T hT => low' T (hH ▸ hT))
      rwa [hH] at this
    · intro hq
      have hd : cnt A F H ≠ cnt A G H := by
        intro q
        rw [q, sub_self] at hq
        simp at hq
      have ex : ∀ U ∈ H.powerset, ∃ T ∈ changed F G, T ∩ H = U := by
        intro U hU
        rw [Finset.mem_powerset] at hU
        obtain ⟨W, w1, w2, w3⟩ := exists_changed A F G H U hU k a1 b1 (by omega)
          (fun T hT => low' T (hH ▸ hT)) hd
        have c : (U ∪ W).card = r := w2.trans hH
        refine ⟨U ∪ W, (hch _ _ _).mpr ⟨(hE _).mpr c, ?_⟩, ?_⟩
        · exact (ne_of A F G _ (top A F G a1 a2 b1 b2 low' _ c)).mpr w3
        · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hU,
            Finset.disjoint_iff_inter_eq_empty.mp w1, Finset.union_empty]
      have sub : H.powerset ⊆ (changed F G).image (fun T => T ∩ H) := by
        intro U hU
        exact Finset.mem_image.mpr (ex U hU)
      have := (Finset.card_le_card sub).trans Finset.card_image_le
      rwa [Finset.card_powerset, hH] at this
  · intro q qpos hP
    obtain ⟨A, F, G, Ts, hA, a1, a2, b1, b2, low, hTs, hiff, hval⟩ :=
      extremal (J := J) k r q hr hrk qpos hP
    have t := top A F G a1 a2 b1 b2 low
    have chEq : changed F G = Ts := by
      ext H
      rw [hch, hE]
      constructor
      · rintro ⟨c, h⟩
        exact (hiff H c).mp ((ne_of A F G H (t H c)).mp h)
      · intro h
        have c := (hval H h).1
        exact ⟨c, (ne_of A F G H (t H c)).mpr ((hiff H c).mpr h)⟩
    refine ⟨A, F, G, hA, ⟨a1, a2⟩, ⟨b1, b2⟩, ?_, by rw [chEq]; exact hTs, ?_⟩
    · intro H hH
      have d := dval A F G H (fun T hT => low T (hT.trans hH))
      rw [low H hH, sub_self, mul_zero] at d
      have s1 := hscore A F a1 a2 H hH.le
      have s2 := hscore A G b1 b2 H hH.le
      omega
    · intro H hH
      rw [chEq] at hH
      have c := (hval H hH).1
      rw [t H c, (hval H hH).2]

end PEqualNP.Outside.L_meta_60450

theorem PEqualNP.Outside.L_meta_60450 : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k r : Nat, 1 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let jump := if r % 2 = 1 then Nat.choose (r-1) ((r-1)/2)
          else Nat.choose (r-2) ((r-2)/2) / (r/2)
        let changed := fun (F G : Fin P → Finset (Fin K)) => E.filter (fun H => score F H ≠ score G H)
        (∀ (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)),
          bank A F → bank A G → before F G → ∀ H ∈ E,
            ∃ q : Nat, Nat.dist (score F H) (score G H) = q*jump ∧
              q*2^(r-1) ≤ A.card ∧ (0 < q → 2^r ≤ (changed F G).card)) ∧
        (∀ q : Nat, 0 < q → q*2^(r-1) ≤ P →
          ∃ (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)),
            A.card = q*2^(r-1) ∧ bank A F ∧ bank A G ∧ before F G ∧
            (changed F G).card = 2^r ∧
            ∀ H ∈ changed F G, Nat.dist (score F H) (score G H) = q*jump) := by
  intro n W bit neg raw need keeps valid b P row lo hi block k r hr hrk K E bank score before jump
    changed
  have hj : jump = PEqualNP.Outside.L_meta_60450.jmp r := by
    simp only [jump, PEqualNP.Outside.L_meta_60450.jmp]
    split_ifs <;> rfl
  have negT : ∀ (i : Fin n) (x : W), neg i x = true ↔ i ∉ x := by
    intro i x
    simp only [neg, bit, Bool.not_eq_true', decide_eq_false_iff_not]
  have bitT : ∀ (i : Fin n) (x : W), bit i x = true ↔ i ∈ x := by
    intro i x
    simp only [bit, decide_eq_true_eq]
  have hkeeps : ∀ A : Finset W, keeps A ↔
      ∀ i : Fin n, ∃ x : Finset (Fin n), i ∉ x ∧ x ∈ A ∧ insert i x ∈ A := by
    intro A
    letI : DecidableEq (W → Bool) := fun a b => Classical.propDecidable (a = b)
    let Lst : W → List (W → Bool) := fun S => (raw ∪ S.image neg).toList
    refine PEqualNP.Outside.L_meta_60450.keeps_iff A neg negT bit bitT Lst ?_ ?_ ?_ ?_ ?_ need ?_
    · intro S g hg
      have hg' : g ∈ _ ∨ g ∈ _ := Finset.mem_union.mp (Finset.mem_toList.mp hg)
      rcases hg' with h1 | h1
      · rcases Finset.mem_union.mp h1 with h2 | h2
        · rcases Finset.mem_insert.mp h2 with h3 | h3
          · exact Or.inl h3
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp h3))
        · obtain ⟨i, _, e⟩ := Finset.mem_image.mp h2
          exact Or.inr (Or.inr (Or.inl ⟨i, e.symm⟩))
      · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h1
        exact Or.inr (Or.inr (Or.inr ⟨i, hi, e.symm⟩))
    · intro S
      exact Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_self _ _)))
    · intro S
      exact Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
    · intro S i
      exact Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    · intro S i hi
      exact Finset.mem_toList.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    · intro f
      simp only [need, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  have hvalid : ∀ (D : ℕ) (w : W → ℕ), valid D w ↔
      ∀ i, D ≤ PEqualNP.Outside.L_meta_60450.cost w i := by
    intro D w
    rw [← PEqualNP.Outside.L_meta_60450.break_iff w D]
    refine forall_congr' (fun lost => imp_congr Iff.rfl ?_)
    rw [hkeeps]
    refine forall_congr' (fun i => exists_congr (fun x => and_congr Iff.rfl ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hscore0 : ∀ (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)),
      score F H = ∑ j : Fin P, min (F j \ H).card (K - H.card - (F j \ H).card) := by
    intro F H
    let C : Fin K → Finset (Fin P) := by
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      exact fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
    let S : W → Finset (Fin K) := by
      letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
      exact fun x : W => Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))
    let w : W → ℕ := fun x => (S x).card
    have key := PEqualNP.Outside.L_meta_60450.score_formula b row block
      (fun c => by
        ext x
        simp only [block, lo, hi, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
        try convert Iff.rfl)
      F H C (fun i j => by simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]) w
      S (fun x i => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]) (fun x => rfl)
    obtain ⟨hmin, heq⟩ := key
    have hle : PEqualNP.Outside.L_meta_60450.cost w b ≤ K * P := by
      rw [heq]
      refine (Finset.sum_le_sum (g := fun _ => K) (fun j _ => ?_)).trans ?_
      · exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hset : @Finset.filter ℕ (fun d => valid d w) (fun d => Classical.propDecidable _)
          (Finset.Icc 1 (K*P))
        = Finset.Icc 1 (PEqualNP.Outside.L_meta_60450.cost w b) := by
      ext d
      refine (@Finset.mem_filter ℕ (fun d => valid d w) (fun d => Classical.propDecidable _)
        (Finset.Icc 1 (K*P)) d).trans ?_
      rw [Finset.mem_Icc, Finset.mem_Icc, hvalid]
      constructor
      · rintro ⟨⟨h1, _⟩, h⟩
        exact ⟨h1, h b⟩
      · rintro ⟨h1, h⟩
        exact ⟨⟨h1, h.trans hle⟩, fun i => h.trans (hmin i)⟩
    change (@Finset.filter ℕ (fun d => valid d w) (fun d => Classical.propDecidable _)
          (Finset.Icc 1 (K*P))).card = _
    rw [hset, Nat.card_Icc, ← heq]
    exact Nat.add_sub_cancel _ _
  have main := PEqualNP.Outside.L_meta_60450.final (J := Fin P) k r hr hrk score
    (fun A F hA h0 H hH => by
      rw [hscore0]
      exact PEqualNP.Outside.L_meta_60450.score_sum k r hrk A F hA h0 H hH)
    E (fun H => by simp only [E, Finset.mem_powersetCard, Finset.subset_univ, true_and])
    changed (fun F G H => by simp only [changed, Finset.mem_filter])
  rw [Fintype.card_fin] at main
  rw [hj]
  exact main
