import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_062_aux

open PEqualNP.CircuitLowerBounds

def W (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_concat (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_concat]; simp [ih]; omega

theorem W_prefix (A B : List Gate) (x : List Bool) : ∃ T, W (A ++ B) x = W A x ++ T := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton B g ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨T ++ [g.op.eval (g.inputs.map fun i => (W (A ++ B) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_concat, hT, List.append_assoc]

theorem W_getD_prefix (A B : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length + A.length) :
    (W (A ++ B) x).getD i false = (W A x).getD i false := by
  obtain ⟨T, hT⟩ := W_prefix A B x
  have h : i < (W A x).length := by rw [W_length]; exact hi
  rw [hT, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem W_input (A : List Gate) (x : List Bool) (i : Nat) (hi : i < x.length) :
    (W A x).getD i false = x.getD i false := by
  have := W_getD_prefix [] A x i (by simpa using hi)
  simpa [W] using this

theorem W_last (A : List Gate) (g : Gate) (x : List Bool) :
    (W (A ++ [g]) x).getD (x.length + A.length) false =
      g.op.eval (g.inputs.map fun i => (W A x).getD i false) := by
  rw [W_concat, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [W_length]), W_length]
  simp

theorem W_beyond (A : List Gate) (x : List Bool) (i : Nat) (hi : x.length + A.length ≤ i) :
    (W A x).getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [W_length]; exact hi)]
  rfl

theorem supp (N : Nat) (gs : List Gate) (h2 : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ S : Finset Nat, ∃ T : Finset Nat, T ⊆ Finset.range N ∧ T.card ≤ S.card + gs.length ∧
      ∀ x y : List Bool, x.length = N → y.length = N →
        (∀ i ∈ T, x.getD i false = y.getD i false) →
        ∀ o ∈ S, (W gs x).getD o false = (W gs y).getD o false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro S
    refine ⟨S.filter (fun i => i < N), ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_filter] at hi
      exact Finset.mem_range.mpr hi.2
    · simpa using Finset.card_filter_le S _
    · intro x y hx hy h o ho
      by_cases hoN : o < N
      · simpa [W] using h o (Finset.mem_filter.mpr ⟨ho, hoN⟩)
      · rw [W_beyond [] x o (by simp; omega), W_beyond [] y o (by simp; omega)]
  | append_singleton gs g ih =>
    intro S
    have hg2 : g.inputs.length ≤ 2 := h2 g (by simp)
    have ih' := ih (fun a ha => h2 a (List.mem_append_left _ ha))
    by_cases hS : N + gs.length ∈ S
    · obtain ⟨T, hT1, hT2, hT3⟩ := ih' (S.erase (N + gs.length) ∪ g.inputs.toFinset)
      refine ⟨T, hT1, ?_, ?_⟩
      · have h1 : (S.erase (N + gs.length) ∪ g.inputs.toFinset).card ≤
            (S.erase (N + gs.length)).card + g.inputs.toFinset.card := Finset.card_union_le _ _
        have h3 : g.inputs.toFinset.card ≤ g.inputs.length := List.toFinset_card_le _
        have h4 : (S.erase (N + gs.length)).card + 1 = S.card := Finset.card_erase_add_one hS
        simp only [List.length_append, List.length_singleton]
        omega
      · intro x y hx hy h o ho
        have key := hT3 x y hx hy h
        rcases lt_trichotomy o (N + gs.length) with hlt | heq | hgt
        · rw [W_getD_prefix _ _ _ _ (by omega), W_getD_prefix _ _ _ _ (by omega)]
          exact key o (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨by omega, ho⟩))
        · subst heq
          have ex := W_last gs g x
          have ey := W_last gs g y
          rw [hx] at ex
          rw [hy] at ey
          rw [ex, ey]
          congr 1
          apply List.map_congr_left
          intro i hi
          exact key i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
        · rw [W_beyond _ x o (by simp; omega), W_beyond _ y o (by simp; omega)]
    · obtain ⟨T, hT1, hT2, hT3⟩ := ih' S
      refine ⟨T, hT1, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]
        omega
      · intro x y hx hy h o ho
        have key := hT3 x y hx hy h
        rcases lt_trichotomy o (N + gs.length) with hlt | heq | hgt
        · rw [W_getD_prefix _ _ _ _ (by omega), W_getD_prefix _ _ _ _ (by omega)]
          exact key o ho
        · subst heq
          exact absurd ho hS
        · rw [W_beyond _ x o (by simp; omega), W_beyond _ y o (by simp; omega)]

theorem supp_out (N : Nat) (C : Circuit) (h2 : ∀ g ∈ C.gates, g.inputs.length ≤ 2) :
    ∃ T : Finset Nat, T ⊆ Finset.range N ∧ T.card ≤ C.size + 1 ∧
      ∀ x y : List Bool, x.length = N → y.length = N →
        (∀ i ∈ T, x.getD i false = y.getD i false) → C.eval x = C.eval y := by
  obtain ⟨T, h1, h2', h3⟩ := supp N C.gates h2 {C.output}
  refine ⟨T, h1, ?_, ?_⟩
  · simp only [Finset.card_singleton] at h2'
    unfold Circuit.size
    omega
  · intro x y hx hy h
    exact h3 x y hx hy h C.output (by simp)

def chainG (op : GateOp) : Nat → Nat → List Nat → List Gate
  | _, _, [] => []
  | base, acc, i :: r => Gate.mk op [acc, i] :: chainG op (base + 1) base r

def chainOut : Nat → Nat → List Nat → Nat
  | _, acc, [] => acc
  | base, _, _ :: r => chainOut (base + 1) base r

theorem chainG_length (op : GateOp) (L : List Nat) : ∀ base acc, (chainG op base acc L).length = L.length := by
  induction L with
  | nil => intro base acc; rfl
  | cons i r ih => intro base acc; simp [chainG, ih]

theorem chainOut_eq (L : List Nat) : ∀ base acc, chainOut base acc L = if L = [] then acc else base + L.length - 1 := by
  induction L with
  | nil => intro base acc; rfl
  | cons i r ih =>
    intro base acc
    simp only [chainOut, ih]
    by_cases hr : r = []
    · simp [hr]
    · simp [hr]

theorem chainG_mem (op : GateOp) (L : List Nat) : ∀ base acc, ∀ g ∈ chainG op base acc L, g.op = op ∧ g.inputs.length = 2 := by
  induction L with
  | nil => intro base acc g hg; simp [chainG] at hg
  | cons i r ih =>
    intro base acc g hg
    simp only [chainG, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨rfl, rfl⟩
    · exact ih _ _ g hg

theorem all_congr' (L : List Nat) (f g : Nat → Bool) (h : ∀ i ∈ L, f i = g i) : L.all f = L.all g := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem any_congr' (L : List Nat) (f g : Nat → Bool) (h : ∀ i ∈ L, f i = g i) : L.any f = L.any g := by
  induction L with
  | nil => rfl
  | cons a r ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem chain_and (L : List Nat) : ∀ (A : List Gate) (x : List Bool) (acc : Nat),
    acc < x.length + A.length → (∀ i ∈ L, i < x.length + A.length) →
    (W (A ++ chainG GateOp.and (x.length + A.length) acc L) x).getD (chainOut (x.length + A.length) acc L) false =
      ((W A x).getD acc false && L.all (fun i => (W A x).getD i false)) := by
  induction L with
  | nil =>
    intro A x acc hacc hL
    simp [chainG, chainOut]
  | cons i r ih =>
    intro A x acc hacc hL
    have e : A ++ chainG GateOp.and (x.length + A.length) acc (i :: r) =
        (A ++ [Gate.mk GateOp.and [acc, i]]) ++ chainG GateOp.and (x.length + (A ++ [Gate.mk GateOp.and [acc, i]]).length) (x.length + A.length) r := by
      simp [chainG, Nat.add_assoc]
    have e2 : chainOut (x.length + A.length) acc (i :: r) =
        chainOut (x.length + (A ++ [Gate.mk GateOp.and [acc, i]]).length) (x.length + A.length) r := by
      simp [chainOut, Nat.add_assoc]
    rw [e, e2, ih (A ++ [Gate.mk GateOp.and [acc, i]]) x (x.length + A.length) (by simp)
      (fun j hj => by have := hL j (List.mem_cons_of_mem _ hj); simp; omega)]
    rw [W_last]
    have hi := hL i (by simp)
    have hr : r.all (fun j => (W (A ++ [Gate.mk GateOp.and [acc, i]]) x).getD j false) =
        r.all (fun j => (W A x).getD j false) := by
      apply all_congr'
      intro j hj
      exact W_getD_prefix _ _ _ _ (hL j (List.mem_cons_of_mem _ hj))
    rw [hr]
    simp [GateOp.eval, Bool.and_assoc]

theorem chain_or (L : List Nat) : ∀ (A : List Gate) (x : List Bool) (acc : Nat),
    acc < x.length + A.length → (∀ i ∈ L, i < x.length + A.length) →
    (W (A ++ chainG GateOp.or (x.length + A.length) acc L) x).getD (chainOut (x.length + A.length) acc L) false =
      ((W A x).getD acc false || L.any (fun i => (W A x).getD i false)) := by
  induction L with
  | nil =>
    intro A x acc hacc hL
    simp [chainG, chainOut]
  | cons i r ih =>
    intro A x acc hacc hL
    have e : A ++ chainG GateOp.or (x.length + A.length) acc (i :: r) =
        (A ++ [Gate.mk GateOp.or [acc, i]]) ++ chainG GateOp.or (x.length + (A ++ [Gate.mk GateOp.or [acc, i]]).length) (x.length + A.length) r := by
      simp [chainG, Nat.add_assoc]
    have e2 : chainOut (x.length + A.length) acc (i :: r) =
        chainOut (x.length + (A ++ [Gate.mk GateOp.or [acc, i]]).length) (x.length + A.length) r := by
      simp [chainOut, Nat.add_assoc]
    rw [e, e2, ih (A ++ [Gate.mk GateOp.or [acc, i]]) x (x.length + A.length) (by simp)
      (fun j hj => by have := hL j (List.mem_cons_of_mem _ hj); simp; omega)]
    rw [W_last]
    have hi := hL i (by simp)
    have hr : r.any (fun j => (W (A ++ [Gate.mk GateOp.or [acc, i]]) x).getD j false) =
        r.any (fun j => (W A x).getD j false) := by
      apply any_congr'
      intro j hj
      exact W_getD_prefix _ _ _ _ (hL j (List.mem_cons_of_mem _ hj))
    rw [hr]
    simp [GateOp.eval, Bool.or_assoc]

theorem ofFn_getD {n : Nat} (x : Fin n → Bool) (j : Nat) :
    (List.ofFn x).getD j false = if h : j < n then x ⟨j, h⟩ else false := by
  by_cases h : j < n
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

theorem lower (n s : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∀ i : Fin n, x i = true)) s) : n ≤ s + 1 := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨T, hT1, hT2, hT3⟩ := supp_out n C (fun g hg => (hfan g hg).2)
  have hall : Finset.range n ⊆ T := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_contra hiT
    have := hT3 (List.ofFn (fun _ : Fin n => true)) (List.ofFn (fun j : Fin n => decide (j.val ≠ i)))
      (by simp) (by simp) (by
        intro j hj
        rw [ofFn_getD, ofFn_getD]
        by_cases hjn : j < n
        · have : j ≠ i := fun e => hiT (e ▸ hj)
          simp [hjn, this]
        · simp [hjn])
    rw [hev, hev] at this
    have h1 : decide (∀ j : Fin n, (fun _ : Fin n => true) j = true) = true := by simp
    have h2 : decide (∀ j : Fin n, (fun j : Fin n => decide (j.val ≠ i)) j = true) = false := by
      simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨⟨i, hi'⟩, by simp⟩
    dsimp only at this
    rw [h1, h2] at this
    exact absurd this (by simp)
  have := Finset.card_le_card hall
  simp only [Finset.card_range] at this
  unfold Circuit.size at hT2 hsz
  omega

theorem upper (n s : Nat) (hn : 1 ≤ n) (h : n ≤ s + 1) :
    PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∀ i : Fin n, x i = true)) s := by
  refine ⟨⟨chainG GateOp.and n 0 (List.range' 1 (n - 1)), chainOut n 0 (List.range' 1 (n - 1))⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := chainG_mem _ _ _ _ g hg
    exact ⟨by rw [h1]; simp, by omega⟩
  · simp [Circuit.size, chainG_length]; omega
  · intro x
    have := chain_and (List.range' 1 (n - 1)) [] (List.ofFn x) 0 (by simp; omega)
      (by intro i hi; simp [List.mem_range'] at hi ⊢; omega)
    simp only [List.length_ofFn, List.length_nil, Nat.add_zero, List.nil_append] at this
    simp only [Circuit.eval, wires_eq]
    rw [this]
    simp only [W, List.foldl_nil, ofFn_getD]
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range']
    constructor
    · rintro ⟨h0, hr⟩ i
      by_cases hi : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this]; simpa [show 0 < n by omega] using h0
      · have := hr i.val ⟨i.val - 1, by omega, by omega⟩
        simpa [i.isLt] using this
    · intro hx
      refine ⟨by simp [show 0 < n by omega, hx], ?_⟩
      rintro i ⟨k, hk, rfl⟩
      simp [hx]
      omega

end PEqualNP.Outside.L_meta_062_aux

theorem PEqualNP.Outside.L_meta_062 :
∀ n s : ℕ, 1 ≤ n → (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => decide (∀ i : Fin n, x i = true)) s ↔ n ≤ s + 1) := by
  intro n s hn
  exact ⟨PEqualNP.Outside.L_meta_062_aux.lower n s, PEqualNP.Outside.L_meta_062_aux.upper n s hn⟩
