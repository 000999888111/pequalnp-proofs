import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1617

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity (Monotone2)
open PEqualNP.MetaComplexity.NestedCover (ReadsBack)

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (x : List Bool) : List Bool := gs.foldl stepW x

lemma wires_eq (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

lemma W_append (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = stepW (W gs x) g := by
  simp [W, List.foldl_append]

lemma W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W]
  | append_singleton gs g ih => rw [W_append]; simp [stepW, ih]; omega

lemma W_getD_lt (gs : List Gate) (g : Gate) (x : List Bool) (k : ℕ)
    (hk : k < (W gs x).length) : (W (gs ++ [g]) x).getD k false = (W gs x).getD k false := by
  rw [W_append, stepW]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma W_getD_last (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_append, stepW]
  have := W_length gs x
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp [this]

lemma W_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (x y : List Bool) (hxy : ∀ k, x.getD k false = true → y.getD k false = true)
    (hlen : x.length = y.length) :
    ∀ k, (W gs x).getD k false = true → (W gs y).getD k false = true := by
  induction gs using List.reverseRecOn with
  | nil => simpa [W] using hxy
  | append_singleton gs g ih =>
    have ih := ih (fun g' hg' => hgs g' (List.mem_append_left _ hg'))
    intro k hk
    have hlx := W_length gs x
    have hly := W_length gs y
    by_cases hlt : k < x.length + gs.length
    · rw [W_getD_lt gs g x k (by omega)] at hk
      rw [W_getD_lt gs g y k (by omega)]
      exact ih k hk
    by_cases heq : k = x.length + gs.length
    · subst heq
      rw [W_getD_last] at hk
      rw [hlen, W_getD_last]
      have hop := hgs g (List.mem_append_right _ (List.mem_singleton_self g))
      rcases hop with hop | hop <;> rw [hop] at hk ⊢ <;>
        simp only [GateOp.eval, List.all_map, List.any_map, List.all_eq_true,
          List.any_eq_true, Function.comp, id] at hk ⊢
      · intro i hi; exact ih i (hk i hi)
      · obtain ⟨i, hi, h⟩ := hk; exact ⟨i, hi, ih i h⟩
    · exfalso
      have : (W (gs ++ [g]) x).length = x.length + gs.length + 1 := by
        rw [W_length]; simp; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hk
      simp at hk

def inp (n : ℕ) (b : Fin n → Bool) : List Bool := List.ofFn b ++ [false, true]

lemma inp_length (n : ℕ) (b : Fin n → Bool) : (inp n b).length = n + 2 := by simp [inp]

lemma inp_lt (n : ℕ) (b : Fin n → Bool) (s : ℕ) (hs : s < n) :
    (inp n b).getD s false = b ⟨s, hs⟩ := by
  rw [inp, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hs])]
  simp [hs]

lemma inp_false (n : ℕ) (b : Fin n → Bool) : (inp n b).getD n false = false := by
  simp [inp, List.getD_eq_getElem?_getD]

lemma inp_true (n : ℕ) (b : Fin n → Bool) : (inp n b).getD (n+1) false = true := by
  simp [inp, List.getD_eq_getElem?_getD]

lemma inp_mono {n : ℕ} (b c : Fin n → Bool) (h : ∀ j, b j = true → c j = true) :
    ∀ k, (inp n b).getD k false = true → (inp n c).getD k false = true := by
  intro k hk
  rcases Nat.lt_or_ge k n with hkn | hkn
  · rw [inp_lt _ _ _ hkn] at hk ⊢; exact h _ hk
  · rcases Nat.lt_or_ge k (n+2) with hk2 | hk2
    · rcases (show k = n ∨ k = n + 1 by omega) with rfl | rfl
      · rw [inp_false] at hk; exact absurd hk (by simp)
      · rw [inp_true]
    · exfalso
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [inp_length]; omega)] at hk
      simp at hk

lemma wire_mono {n : ℕ} (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C)
    (b c : Fin n → Bool) (h : ∀ j, b j = true → c j = true) (w : ℕ) :
    (C.wires (inp n b)).getD w false = true → (C.wires (inp n c)).getD w false = true := by
  have := W_mono C.gates (fun g hg => by
      have := (hC g hg).1
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this)
    (inp n b) (inp n c) (inp_mono b c h) (by simp [inp_length])
  exact this w

lemma supp_aux (w : ℕ) (gs : List Gate) :
    (∀ g ∈ gs, g.inputs.length ≤ 2) →
    (∀ j, j < gs.length → ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < w + j) →
    ∀ T : Finset ℕ, (∀ t ∈ T, t < w + gs.length) →
    ∃ S : Finset ℕ, (∀ s ∈ S, s < w) ∧ S.card ≤ T.card + gs.length ∧
      ∀ x y : List Bool, x.length = w → y.length = w →
        (∀ s ∈ S, x.getD s false = y.getD s false) →
        ∀ t ∈ T, (W gs x).getD t false = (W gs y).getD t false := by
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ _ T hT
    exact ⟨T, by simpa using hT, by simp, fun x y _ _ h t ht => by simpa [W] using h t ht⟩
  | append_singleton gs g ih =>
    intro hfan hrb T hT
    have hfan' : ∀ g' ∈ gs, g'.inputs.length ≤ 2 :=
      fun g' hg' => hfan g' (List.mem_append_left _ hg')
    have hrb' : ∀ j, j < gs.length → ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < w + j := by
      intro j hj i hi
      have := hrb j (by simp; omega) i
      rw [List.getD_append _ _ _ _ hj] at this
      exact this hi
    have hg : ∀ i ∈ g.inputs, i < w + gs.length := by
      intro i hi
      have := hrb gs.length (by simp) i
      rw [List.getD_append_right _ _ _ _ le_rfl] at this
      exact this (by simpa using hi)
    have hlen : (gs ++ [g]).length = gs.length + 1 := by simp
    by_cases htop : w + gs.length ∈ T
    · have hT' : ∀ t ∈ T.erase (w + gs.length) ∪ g.inputs.toFinset, t < w + gs.length := by
        intro t ht
        rcases Finset.mem_union.mp ht with ht | ht
        · have h1 := hT t (Finset.mem_of_mem_erase ht)
          have h2 := Finset.ne_of_mem_erase ht
          rw [hlen] at h1; omega
        · exact hg t (List.mem_toFinset.mp ht)
      obtain ⟨S, hS, hcard, hval⟩ := ih hfan' hrb' _ hT'
      refine ⟨S, hS, ?_, ?_⟩
      · have h1 : (T.erase (w + gs.length) ∪ g.inputs.toFinset).card ≤
            (T.erase (w + gs.length)).card + g.inputs.toFinset.card := Finset.card_union_le _ _
        have h2 : (T.erase (w + gs.length)).card = T.card - 1 := Finset.card_erase_of_mem htop
        have h3 : g.inputs.toFinset.card ≤ g.inputs.length := List.toFinset_card_le _
        have h4 := hfan g (by simp)
        have h5 : 0 < T.card := Finset.card_pos.mpr ⟨_, htop⟩
        rw [hlen]; omega
      · intro x y hx hy hxy t ht
        have hv := hval x y hx hy hxy
        by_cases hte : t = w + gs.length
        · subst hte
          have e1 := W_getD_last gs g x
          have e2 := W_getD_last gs g y
          rw [hx] at e1; rw [hy] at e2
          rw [e1, e2]
          congr 1
          apply List.map_congr_left
          intro i hi
          exact hv i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
        · have htl : t < w + gs.length := by
            have := hT t ht
            rw [hlen] at this; omega
          rw [W_getD_lt _ _ _ _ (by rw [W_length]; omega),
            W_getD_lt _ _ _ _ (by rw [W_length]; omega)]
          exact hv t (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hte, ht⟩))
    · have hT' : ∀ t ∈ T, t < w + gs.length := by
        intro t ht
        have h1 := hT t ht
        have h2 : t ≠ w + gs.length := fun h => htop (h ▸ ht)
        rw [hlen] at h1; omega
      obtain ⟨S, hS, hcard, hval⟩ := ih hfan' hrb' T hT'
      refine ⟨S, hS, by rw [hlen]; omega, ?_⟩
      intro x y hx hy hxy t ht
      have htl := hT' t ht
      rw [W_getD_lt _ _ _ _ (by rw [W_length]; omega),
        W_getD_lt _ _ _ _ (by rw [W_length]; omega)]
      exact hval x y hx hy hxy t ht

lemma supp_circ (w : ℕ) (C : Circuit) (hm : Monotone2 C) (hrb : ReadsBack w C)
    (ho : C.output < w + C.size) :
    ∃ S : Finset ℕ, (∀ s ∈ S, s < w) ∧ S.card ≤ C.size + 1 ∧
      ∀ x y : List Bool, x.length = w → y.length = w →
        (∀ s ∈ S, x.getD s false = y.getD s false) → C.eval x = C.eval y := by
  obtain ⟨S, hS, hc, hv⟩ := supp_aux w C.gates (fun g hg => (hm g hg).2) hrb {C.output}
    (by simpa [Circuit.size] using ho)
  refine ⟨S, hS, ?_, fun x y hx hy h => hv x y hx hy h _ (Finset.mem_singleton_self _)⟩
  simpa [Circuit.size, add_comm] using hc

lemma inp_agree {n : ℕ} (x x' : Fin n → Bool) (S : Finset ℕ) (hS : ∀ s ∈ S, s < n + 2)
    (h : ∀ j : Fin n, j.val ∈ S → x j = x' j) :
    ∀ s ∈ S, (inp n x).getD s false = (inp n x').getD s false := by
  intro s hs
  have := hS s hs
  rcases Nat.lt_or_ge s n with h1 | h1
  · rw [inp_lt _ _ _ h1, inp_lt _ _ _ h1]; exact h ⟨s, h1⟩ hs
  · rcases (show s = n ∨ s = n+1 by omega) with rfl | rfl
    · rw [inp_false, inp_false]
    · rw [inp_true, inp_true]

lemma ys_agree {n : ℕ} (x x' : Fin n → Bool) (b b' : Bool) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s < n + 3)
    (h : ∀ j : Fin n, j.val ∈ S → x j = x' j) (hb : n + 2 ∈ S → b = b') :
    ∀ s ∈ S, (inp n x ++ [b]).getD s false = (inp n x' ++ [b']).getD s false := by
  intro s hs
  have := hS s hs
  rcases Nat.lt_or_ge s (n+2) with h1 | h1
  · rw [List.getD_append _ _ _ _ (by rw [inp_length]; exact h1),
      List.getD_append _ _ _ _ (by rw [inp_length]; exact h1)]
    rcases Nat.lt_or_ge s n with h2 | h2
    · rw [inp_lt _ _ _ h2, inp_lt _ _ _ h2]; exact h ⟨s, h2⟩ hs
    · rcases (show s = n ∨ s = n+1 by omega) with rfl | rfl
      · rw [inp_false, inp_false]
      · rw [inp_true, inp_true]
  · have : s = n + 2 := by omega
    subst this
    rw [List.getD_append_right _ _ _ _ (by rw [inp_length]),
      List.getD_append_right _ _ _ _ (by rw [inp_length])]
    simp [inp_length, hb hs]

theorem lower {n m : ℕ} (owner : Fin n → Fin m) (hsurj : Function.Surjective owner) (j0 : Fin n)
    (r : ℕ) (hr : ∀ (i : Fin m) (K : Finset (Fin n)), (∀ j, j ∈ K → owner j = i) → K.card ≤ r)
    (P A B : Circuit)
    (hP : Monotone2 P ∧ ReadsBack (n+2) P ∧ P.output < n+2+P.size)
    (hA : Monotone2 A ∧ ReadsBack (n+3) A ∧ A.output < n+3+A.size)
    (hB : Monotone2 B ∧ ReadsBack (n+3) B ∧ B.output < n+3+B.size)
    (hAe : ∀ x : Fin n → Bool, A.eval (inp n x ++ [P.eval (inp n x)]) = (List.ofFn x).all id)
    (hBe : ∀ x : Fin n → Bool, B.eval (inp n x ++ [P.eval (inp n x)]) = true ↔
      ∃ i : Fin m, ∀ j, owner j = i → x j = true) :
    2 * n - r - 1 ≤ P.size + A.size + B.size := by
  classical
  obtain ⟨SP, hSP, hcP, hvP⟩ := supp_circ (n+2) P hP.1 hP.2.1 hP.2.2
  obtain ⟨SA, hSA, hcA, hvA⟩ := supp_circ (n+3) A hA.1 hA.2.1 hA.2.2
  obtain ⟨SB, hSB, hcB, hvB⟩ := supp_circ (n+3) B hB.1 hB.2.1 hB.2.2
  obtain ⟨p, hp⟩ : ∃ p : (Fin n → Bool) → Bool, ∀ x, p x = P.eval (inp n x) := ⟨_, fun _ => rfl⟩
  simp only [← hp] at hAe hBe
  have depP : ∀ x x' : Fin n → Bool, (∀ j : Fin n, j.val ∈ SP → x j = x' j) → p x = p x' := by
    intro x x' h
    rw [hp, hp]
    exact hvP _ _ (inp_length _ _) (inp_length _ _) (inp_agree x x' SP hSP h)
  have depA : ∀ x x' : Fin n → Bool, (∀ j : Fin n, j.val ∈ SA → x j = x' j) →
      (n + 2 ∈ SA → p x = p x') → (List.ofFn x).all id = (List.ofFn x').all id := by
    intro x x' h hb
    rw [← hAe x, ← hAe x']
    exact hvA _ _ (by simp [inp_length]) (by simp [inp_length]) (ys_agree x x' _ _ SA hSA h hb)
  have depB : ∀ x x' : Fin n → Bool, (∀ j : Fin n, j.val ∈ SB → x j = x' j) →
      (n + 2 ∈ SB → p x = p x') →
      ((∃ i : Fin m, ∀ j, owner j = i → x j = true) ↔
        (∃ i : Fin m, ∀ j, owner j = i → x' j = true)) := by
    intro x x' h hb
    rw [← hBe x, ← hBe x',
      hvB _ _ (by simp [inp_length]) (by simp [inp_length]) (ys_agree x x' _ _ SB hSB h hb)]
  have monoP : ∀ x x' : Fin n → Bool, (∀ j, x j = true → x' j = true) →
      p x = true → p x' = true := by
    intro x x' h
    rw [hp, hp]
    exact wire_mono P hP.1 x x' h P.output
  obtain ⟨one, hone⟩ : ∃ one : Fin n → Bool, ∀ j, one j = true := ⟨fun _ => true, fun _ => rfl⟩
  have allone : (List.ofFn one).all id = true := by
    simp [List.all_eq_true, hone]
  have allupd : ∀ j, (List.ofFn (Function.update one j false)).all id = false := by
    intro j
    rw [Bool.eq_false_iff]
    intro h
    simp only [List.all_eq_true, List.mem_ofFn, id] at h
    have := h _ ⟨j, rfl⟩
    simp at this
  have factA : ∀ j : Fin n, j.val ∉ SA →
      n + 2 ∈ SA ∧ p (Function.update one j false) = false ∧ j.val ∈ SP := by
    intro j hj
    have h1 : ¬ (n + 2 ∈ SA → p one = p (Function.update one j false)) := by
      intro hb
      have := depA one (Function.update one j false)
        (fun j' hj' => by
          rw [Function.update_of_ne]; rintro rfl; exact hj hj') hb
      rw [allone, allupd] at this
      exact absurd this (by simp)
    push Not at h1
    obtain ⟨h2, h3⟩ := h1
    have h4 : p (Function.update one j false) = false := by
      by_contra hc
      have hc' : p (Function.update one j false) = true := by simpa using hc
      have := monoP _ one (fun j' _ => hone j') hc'
      exact h3 (by rw [this, hc'])
    refine ⟨h2, h4, ?_⟩
    by_contra hjP
    exact h3 (depP one _ (fun j' hj' => by
      rw [Function.update_of_ne]; rintro rfl; exact hjP hj'))
  obtain ⟨ind, hind⟩ : ∃ ind : Fin m → Fin n → Bool, ∀ i j, ind i j = true ↔ owner j = i :=
    ⟨fun i j => decide (owner j = i), fun i j => by simp⟩
  have Btrue : ∀ i, ∃ i', ∀ j, owner j = i' → ind i j = true :=
    fun i => ⟨i, fun j hj => (hind i j).mpr hj⟩
  have Bfalse : ∀ u : Fin n, ¬ ∃ i', ∀ j, owner j = i' →
      Function.update (ind (owner u)) u false j = true := by
    rintro u ⟨i', h⟩
    obtain ⟨j', rfl⟩ := hsurj i'
    have h1 := h j' rfl
    by_cases e : j' = u
    · subst e; simp at h1
    · rw [Function.update_of_ne e] at h1
      have h2 := h u ((hind _ _).mp h1).symm
      simp at h2
  have factB : ∀ u : Fin n, u.val ∉ SB →
      n + 2 ∈ SB ∧ p (ind (owner u)) ≠ p (Function.update (ind (owner u)) u false) := by
    intro u hu
    by_contra hc
    have hb : n + 2 ∈ SB → p (ind (owner u)) = p (Function.update (ind (owner u)) u false) := by
      intro h; by_contra h'; exact hc ⟨h, h'⟩
    have := depB (ind (owner u)) (Function.update (ind (owner u)) u false)
      (fun j' hj' => by
        rw [Function.update_of_ne]; rintro rfl; exact hu hj') hb
    exact Bfalse u (this.mp (Btrue _))
  have factB' : ∀ u : Fin n, u.val ∉ SB → u.val ∈ SP := by
    intro u hu
    by_contra hjP
    exact (factB u hu).2 (depP _ _ (fun j' hj' => by
      rw [Function.update_of_ne]; rintro rfl; exact hjP hj'))
  have hXA : (Finset.univ.filter (fun j : Fin n => j.val ∈ SA)).card ≤ (SA.erase (n+2)).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      have hj' : j.val ∈ SA := by simpa using hj
      have := j.isLt
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨hj', by omega⟩
    · exact Fin.val_injective.injOn
  have hXB : (Finset.univ.filter (fun j : Fin n => j.val ∈ SB)).card ≤ (SB.erase (n+2)).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      have hj' : j.val ∈ SB := by simpa using hj
      have := j.isLt
      simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
      exact ⟨hj', by omega⟩
    · exact Fin.val_injective.injOn
  have hXUA : (Finset.univ.filter (fun j : Fin n => j.val ∈ SA)).card +
      (Finset.univ.filter (fun j : Fin n => j.val ∉ SA)).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j : Fin n => j.val ∈ SA)
    simpa using this
  have hXUB : (Finset.univ.filter (fun j : Fin n => j.val ∈ SB)).card +
      (Finset.univ.filter (fun j : Fin n => j.val ∉ SB)).card = n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j : Fin n => j.val ∈ SB)
    simpa using this
  generalize hUA : Finset.univ.filter (fun j : Fin n => j.val ∉ SA) = UA at hXUA
  generalize hUB : Finset.univ.filter (fun j : Fin n => j.val ∉ SB) = UB at hXUB
  have mUA : ∀ j, j ∈ UA ↔ j.val ∉ SA := by intro j; rw [← hUA]; simp
  have mUB : ∀ j, j ∈ UB ↔ j.val ∉ SB := by intro j; rw [← hUB]; simp
  have hUP : (UA ∪ UB).card ≤ SP.card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hj) with h | h
      · exact Finset.mem_coe.mpr (factA j ((mUA j).mp h)).2.2
      · exact Finset.mem_coe.mpr (factB' j ((mUB j).mp h))
    · exact Fin.val_injective.injOn
  have hU : (UA ∩ UB).card ≤ r := by
    rcases (UA ∩ UB).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · simp [h]
    · apply hr (owner u)
      intro u' hu'
      by_contra hne
      have huA := (mUA u).mp (Finset.mem_inter.mp hu).1
      have huB := (mUB u).mp (Finset.mem_inter.mp hu).2
      have hu'A := (mUA u').mp (Finset.mem_inter.mp hu').1
      obtain ⟨_, hz, _⟩ := factA u' hu'A
      have hK : p (ind (owner u)) = false := by
        by_contra hc
        have hc' : p (ind (owner u)) = true := by simpa using hc
        have := monoP _ (Function.update one u' false) (fun j hj => by
          by_cases e : j = u'
          · subst e; exact absurd ((hind _ _).mp hj) hne
          · rw [Function.update_of_ne e]; exact hone j) hc'
        rw [hz] at this; exact absurd this (by simp)
      have hK0 : p (Function.update (ind (owner u)) u false) = false := by
        by_contra hc
        have hc' : p (Function.update (ind (owner u)) u false) = true := by simpa using hc
        have := monoP _ (ind (owner u)) (fun j hj => by
          by_cases e : j = u
          · subst e; simp at hj
          · rwa [Function.update_of_ne e] at hj) hc'
        rw [hK] at this; exact absurd this (by simp)
      exact (factB u huB).2 (by rw [hK, hK0])
  have hr1 : 1 ≤ r := by
    have := hr (owner j0) {j0} (by simp)
    simpa using this
  have cA : (SA.erase (n+2)).card ≤ SA.card := Finset.card_erase_le
  have cB : (SB.erase (n+2)).card ≤ SB.card := Finset.card_erase_le
  have cA' : n + 2 ∈ SA → (SA.erase (n+2)).card + 1 ≤ SA.card := fun h => by
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨_, h⟩
    omega
  have cB' : n + 2 ∈ SB → (SB.erase (n+2)).card + 1 ≤ SB.card := fun h => by
    rw [Finset.card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨_, h⟩
    omega
  have eA : UA.Nonempty → n + 2 ∈ SA := fun ⟨j, hj⟩ => (factA j ((mUA j).mp hj)).1
  have eB : UB.Nonempty → n + 2 ∈ SB := fun ⟨j, hj⟩ => (factB j ((mUB j).mp hj)).1
  have hui := Finset.card_union_add_card_inter UA UB
  have hi1 : (UA ∩ UB).card ≤ UA.card := Finset.card_le_card Finset.inter_subset_left
  have hi2 : (UA ∩ UB).card ≤ UB.card := Finset.card_le_card Finset.inter_subset_right
  by_cases ha : UA.Nonempty
  · have ha1 := cA' (eA ha)
    have ha2 := Finset.card_pos.mpr ha
    by_cases hb : UB.Nonempty
    · have hb1 := cB' (eB hb)
      have hb2 := Finset.card_pos.mpr hb
      omega
    · have hb0 : UB.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at hb; simp [hb]
      omega
  · have ha0 : UA.card = 0 := by
      rw [Finset.not_nonempty_iff_eq_empty] at ha; simp [ha]
    by_cases hb : UB.Nonempty
    · have hb1 := cB' (eB hb)
      have hb2 := Finset.card_pos.mpr hb
      omega
    · have hb0 : UB.card = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty] at hb; simp [hb]
      omega

def Sched {X : Type} (w : ℕ) (inp : X → List Bool) (k : ℕ) (S : Set (X → Bool)) : Prop :=
  ∃ gs : List Gate, gs.length = k ∧ ReadsBack w ⟨gs, 0⟩ ∧ Monotone2 ⟨gs, 0⟩ ∧
    ∀ f ∈ S, ∃ i : ℕ, i < w + k ∧ ∀ x, (W gs (inp x)).getD i false = f x

lemma Sched.start {X : Type} (w : ℕ) (inp : X → List Bool) (S : Set (X → Bool))
    (h : ∀ f ∈ S, ∃ i : ℕ, i < w ∧ ∀ x, (inp x).getD i false = f x) : Sched w inp 0 S := by
  refine ⟨[], rfl, by simp [ReadsBack], by simp [Monotone2], fun f hf => ?_⟩
  obtain ⟨i, hi, hv⟩ := h f hf
  exact ⟨i, by omega, fun x => by simpa [W] using hv x⟩

lemma Sched.push {X : Type} {w : ℕ} {inp : X → List Bool} (hinp : ∀ x, (inp x).length = w)
    {k : ℕ} {S : Set (X → Bool)} (h : Sched w inp k S) (isAnd : Bool) (f g : X → Bool)
    (hf : f ∈ S) (hg : g ∈ S) :
    Sched w inp (k+1) (insert (fun x => if isAnd then (f x && g x) else (f x || g x)) S) := by
  obtain ⟨gs, hk, hrb, hm, hw⟩ := h
  obtain ⟨i, hi, hiv⟩ := hw f hf
  obtain ⟨j, hj, hjv⟩ := hw g hg
  obtain ⟨G, hG⟩ : ∃ G : Gate, G = ⟨if isAnd then GateOp.and else GateOp.or, [i, j]⟩ := ⟨_, rfl⟩
  refine ⟨gs ++ [G], by simp [hk], ?_, ?_, ?_⟩
  · intro t ht a ha
    change t < (gs ++ [G]).length at ht
    change a ∈ ((gs ++ [G]).getD t ⟨GateOp.or, []⟩).inputs at ha
    by_cases ht' : t < gs.length
    · rw [List.getD_append _ _ _ _ ht'] at ha
      exact hrb t ht' a ha
    · have heq : t = gs.length := by
        simp at ht; omega
      subst heq
      rw [List.getD_append_right _ _ _ _ le_rfl] at ha
      have : a = i ∨ a = j := by simpa [hG] using ha
      rcases this with rfl | rfl <;> omega
  · intro g' hg'
    change g' ∈ gs ++ [G] at hg'
    rcases List.mem_append.mp hg' with hg' | hg'
    · exact hm g' hg'
    · have : g' = G := List.mem_singleton.mp hg'
      subst this
      cases isAnd <;> simp [hG]
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · refine ⟨w + k, by omega, fun x => ?_⟩
      have := W_getD_last gs G (inp x)
      rw [hinp x, hk] at this
      rw [this]
      cases isAnd <;> simp [hG, GateOp.eval, ← hiv x, ← hjv x]
    · obtain ⟨i', hi', hv'⟩ := hw q hq
      refine ⟨i', by omega, fun x => ?_⟩
      rw [W_getD_lt _ _ _ _ (by rw [W_length, hinp x, hk]; exact hi'), hv' x]

lemma Sched.extract {X : Type} {w : ℕ} {inp : X → List Bool}
    {k : ℕ} {S : Set (X → Bool)} (h : Sched w inp k S) (f : X → Bool) (hf : f ∈ S) :
    ∃ C : Circuit, (Monotone2 C ∧ ReadsBack w C ∧ C.output < w + C.size) ∧ C.size = k ∧
      ∀ x, C.eval (inp x) = f x := by
  obtain ⟨gs, hk, hrb, hm, hw⟩ := h
  obtain ⟨i, hi, hiv⟩ := hw f hf
  exact ⟨⟨gs, i⟩, ⟨hm, hrb, by simpa [Circuit.size, hk] using hi⟩, hk, hiv⟩

lemma andFold {X : Type} {w : ℕ} {inp : X → List Bool} (hinp : ∀ x, (inp x).length = w)
    (L : List (X → Bool)) :
    ∀ (k : ℕ) (S : Set (X → Bool)) (acc : X → Bool), Sched w inp k S → acc ∈ S →
      (∀ f ∈ L, f ∈ S) →
      ∃ T, S ⊆ T ∧ (fun x => acc x && L.all (fun f => f x)) ∈ T ∧
        Sched w inp (k + L.length) T := by
  induction L with
  | nil =>
    intro k S acc h hacc _
    refine ⟨S, le_rfl, ?_, by simpa using h⟩
    have : (fun x => acc x && ([] : List (X → Bool)).all (fun f => f x)) = acc := by
      funext x; simp
    rw [this]; exact hacc
  | cons f L ih =>
    intro k S acc h hacc hL
    have h1 := Sched.push hinp h true acc f hacc (hL f List.mem_cons_self)
    obtain ⟨T, hT, hmem, hs⟩ := ih (k+1) _ (fun x => acc x && f x) h1
      (Set.mem_insert _ _)
      (fun g hg => Set.mem_insert_of_mem _ (hL g (List.mem_cons_of_mem _ hg)))
    refine ⟨T, (Set.subset_insert _ _).trans hT, ?_, ?_⟩
    · have : (fun x => acc x && (f :: L).all (fun f => f x)) =
          (fun x => (acc x && f x) && L.all (fun f => f x)) := by
        funext x; simp [Bool.and_assoc]
      rw [this]; exact hmem
    · have : k + (f :: L).length = k + 1 + L.length := by simp; omega
      rw [this]; exact hs

lemma andList {X : Type} {w : ℕ} {inp : X → List Bool} (hinp : ∀ x, (inp x).length = w)
    (L : List (X → Bool)) (hne : L ≠ [])
    (k : ℕ) (S : Set (X → Bool)) (h : Sched w inp k S) (hL : ∀ f ∈ L, f ∈ S) :
    ∃ T, S ⊆ T ∧ (fun x => L.all (fun f => f x)) ∈ T ∧ Sched w inp (k + (L.length - 1)) T := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a L =>
    obtain ⟨T, hT, hmem, hs⟩ := andFold hinp L k S a h (hL a List.mem_cons_self)
      (fun g hg => hL g (List.mem_cons_of_mem _ hg))
    refine ⟨T, hT, ?_, by simpa using hs⟩
    have : (fun x => (a :: L).all (fun f => f x)) = (fun x => a x && L.all (fun f => f x)) := by
      funext x; simp
    rw [this]; exact hmem

lemma orFold {X : Type} {w : ℕ} {inp : X → List Bool} (hinp : ∀ x, (inp x).length = w)
    (LL : List (List (X → Bool))) :
    ∀ (k : ℕ) (S : Set (X → Bool)) (acc : X → Bool), Sched w inp k S → acc ∈ S →
      (∀ L ∈ LL, L ≠ [] ∧ ∀ f ∈ L, f ∈ S) →
      ∃ T, S ⊆ T ∧ (fun x => acc x || LL.any (fun L => L.all (fun f => f x))) ∈ T ∧
        Sched w inp (k + (LL.map List.length).sum) T := by
  induction LL with
  | nil =>
    intro k S acc h hacc _
    refine ⟨S, le_rfl, ?_, by simpa using h⟩
    have : (fun x => acc x || ([] : List (List (X → Bool))).any
        (fun L => L.all (fun f => f x))) = acc := by
      funext x; simp
    rw [this]; exact hacc
  | cons L LL ih =>
    intro k S acc h hacc hLL
    obtain ⟨hLne, hLS⟩ := hLL L List.mem_cons_self
    obtain ⟨T1, hT1, hm1, hs1⟩ := andList hinp L hLne k S h hLS
    have h1 := Sched.push hinp hs1 false acc _ (hT1 hacc) hm1
    obtain ⟨T, hT, hmem, hs⟩ := ih _ _ (fun x => acc x || L.all (fun f => f x)) h1
      (Set.mem_insert _ _)
      (fun L' hL' => ⟨(hLL L' (List.mem_cons_of_mem _ hL')).1, fun g hg =>
        Set.mem_insert_of_mem _ (hT1 ((hLL L' (List.mem_cons_of_mem _ hL')).2 g hg))⟩)
    refine ⟨T, hT1.trans ((Set.subset_insert _ _).trans hT), ?_, ?_⟩
    · have : (fun x => acc x || (L :: LL).any (fun L => L.all (fun f => f x))) =
          (fun x => (acc x || L.all (fun f => f x)) || LL.any (fun L => L.all (fun f => f x))) := by
        funext x; simp [Bool.or_assoc]
      rw [this]; exact hmem
    · have hpos : 0 < L.length := List.length_pos_iff.mpr hLne
      have : k + ((L :: LL).map List.length).sum =
          k + (L.length - 1) + 1 + (LL.map List.length).sum := by
        simp; omega
      rw [this]; exact hs

theorem upper {n m : ℕ} (blocks : Fin m → Finset (Fin n)) (hne : ∀ i, (blocks i).Nonempty)
    (hsum : ∑ i, (blocks i).card = n) (i0 : Fin m) :
    ∃ P A B : Circuit,
      (Monotone2 P ∧ ReadsBack (n+2) P ∧ P.output < n+2+P.size) ∧
      (Monotone2 A ∧ ReadsBack (n+3) A ∧ A.output < n+3+A.size) ∧
      (Monotone2 B ∧ ReadsBack (n+3) B ∧ B.output < n+3+B.size) ∧
      P.size + A.size + B.size ≤ 2 * n - (blocks i0).card - 1 ∧
      ∀ x : Fin n → Bool,
        A.eval (inp n x ++ [P.eval (inp n x)]) = (List.ofFn x).all id ∧
        (B.eval (inp n x ++ [P.eval (inp n x)]) = true ↔
          ∃ i : Fin m, ∀ j ∈ blocks i, x j = true) := by
  classical
  obtain ⟨bit, hbit⟩ : ∃ bit : Fin n → (Fin n → Bool) → Bool, ∀ j x, bit j x = x j :=
    ⟨fun j x => x j, fun _ _ => rfl⟩
  obtain ⟨sig, hsig⟩ : ∃ sig : Fin m → List ((Fin n → Bool) → Bool),
      ∀ i, sig i = (blocks i).toList.map bit := ⟨_, fun _ => rfl⟩
  have sig_len : ∀ i, (sig i).length = (blocks i).card := by
    intro i; rw [hsig]; simp
  have sig_all : ∀ i x, (sig i).all (fun f => f x) = true ↔ ∀ j ∈ blocks i, x j = true := by
    intro i x; rw [hsig]; simp [List.all_eq_true, hbit]
  have sig_ne : ∀ i, sig i ≠ [] := by
    intro i h
    have h1 := sig_len i
    rw [h, List.length_nil] at h1
    have h2 := Finset.card_pos.mpr (hne i)
    omega
  have hcard0 : (blocks i0).card ≤ n := by
    exact le_of_le_of_eq (Finset.single_le_sum (f := fun i => (blocks i).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)) hsum
  have hpos0 := Finset.card_pos.mpr (hne i0)

  have h0 : Sched (n+2) (inp n) 0 (Set.range bit) := by
    apply Sched.start
    rintro f ⟨j, rfl⟩
    exact ⟨j.val, by have := j.isLt; omega, fun x => by rw [inp_lt _ _ _ j.isLt, hbit]⟩
  obtain ⟨TP, hTP, hpm, hsP⟩ := andList (inp_length n) (sig i0) (sig_ne i0) 0 _ h0
    (by intro f hf; rw [hsig] at hf; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact ⟨j, rfl⟩)
  obtain ⟨P, hPl, hPs, hPe⟩ := hsP.extract _ hpm

  have hinp2 : ∀ x : Fin n → Bool, (inp n x ++ [P.eval (inp n x)]).length = n + 3 := by
    intro x; simp [inp_length]
  have h2 : Sched (n+3) (fun x : Fin n → Bool => inp n x ++ [P.eval (inp n x)]) 0
      (insert (fun x => (sig i0).all (fun f => f x)) (Set.range bit)) := by
    apply Sched.start
    intro f hf
    rcases Set.mem_insert_iff.mp hf with rfl | ⟨j, rfl⟩
    · refine ⟨n + 2, by omega, fun x => ?_⟩
      rw [List.getD_append_right _ _ _ _ (by rw [inp_length])]
      simp [inp_length, hPe x]
    · refine ⟨j.val, by have := j.isLt; omega, fun x => ?_⟩
      rw [List.getD_append _ _ _ _ (by rw [inp_length]; have := j.isLt; omega),
        inp_lt _ _ _ j.isLt, hbit]

  obtain ⟨TA, hTA, hAm, hsA⟩ := andFold hinp2 ((Finset.univ \ blocks i0).toList.map bit) 0 _
    (fun x => (sig i0).all (fun f => f x)) h2 (Set.mem_insert _ _)
    (by intro f hf; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  obtain ⟨A, hAl, hAs, hAe⟩ := hsA.extract _ hAm

  obtain ⟨TB, hTB, hBm, hsB⟩ := orFold hinp2 ((Finset.univ.erase i0).toList.map sig) 0 _
    (fun x => (sig i0).all (fun f => f x)) h2 (Set.mem_insert _ _)
    (by intro L hL; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
        refine ⟨sig_ne i, fun f hf => ?_⟩
        rw [hsig] at hf; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
        exact Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  obtain ⟨B, hBl, hBs, hBe⟩ := hsB.extract _ hBm
  refine ⟨P, A, B, hPl, hAl, hBl, ?_, fun x => ⟨?_, ?_⟩⟩
  · have e1 : ((Finset.univ \ blocks i0).toList.map bit).length = n - (blocks i0).card := by
      simp [Finset.card_univ_sdiff]
    have e2 : (((Finset.univ.erase i0).toList.map sig).map List.length).sum =
        n - (blocks i0).card := by
      rw [List.map_map]
      have : (List.length ∘ sig) = fun i => (blocks i).card := by
        funext i; exact sig_len i
      rw [this, Finset.sum_map_toList]
      have := Finset.add_sum_erase Finset.univ (fun i => (blocks i).card) (Finset.mem_univ i0)
      omega
    rw [hPs, hAs, hBs, e1, e2, sig_len]
    omega
  · rw [hAe x, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, sig_all, List.all_eq_true, List.mem_map, Finset.mem_toList,
      Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_ofFn, id]
    constructor
    · rintro ⟨h1, h2⟩ b ⟨j, rfl⟩
      by_cases hj : j ∈ blocks i0
      · exact h1 j hj
      · have := h2 (bit j) ⟨j, hj, rfl⟩
        rwa [hbit] at this
    · intro h
      refine ⟨fun j _ => h _ ⟨j, rfl⟩, ?_⟩
      rintro f ⟨j, _, rfl⟩
      rw [hbit]; exact h _ ⟨j, rfl⟩
  · rw [hBe x]
    simp only [Bool.or_eq_true, sig_all, List.any_eq_true, List.mem_map, Finset.mem_toList,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (h | ⟨L, ⟨i, _, rfl⟩, h⟩)
      · exact ⟨i0, h⟩
      · exact ⟨i, (sig_all i x).mp h⟩
    · rintro ⟨i, h⟩
      by_cases hi : i = i0
      · subst hi; exact Or.inl h
      · exact Or.inr ⟨sig i, ⟨i, hi, rfl⟩, (sig_all i x).mpr h⟩

end PEqualNP.Outside.L_lib_1617

theorem PEqualNP.Outside.L_lib_1617 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (n m : Nat) (owner : Fin n → Fin m), 1 ≤ m → Function.Surjective owner →
  let blocks := fun i : Fin m => Finset.univ.filter (fun j : Fin n => owner j = i)
  let r := Finset.univ.sup (fun i : Fin m => (blocks i).card)
  let raw := fun x : Fin n → Bool => List.ofFn x ++ [false,true]
  let block := fun (i : Fin m) (x : Fin n → Bool) => decide (∀ j ∈ blocks i, x j = true)
  let legal := fun (w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack w C ∧
    C.output < w+C.size
  let budget := fun s : Nat => ∃ P A B : PEqualNP.CircuitLowerBounds.Circuit,
    legal (n+2) P ∧ legal (n+3) A ∧ legal (n+3) B ∧
    P.size+A.size+B.size ≤ s ∧ ∀ x : Fin n → Bool,
      let ys := raw x ++ [P.eval (raw x)]
      A.eval ys = (List.ofFn x).all id ∧
      B.eval ys = decide (∃ i : Fin m, block i x = true)
  ∀ s : Nat, budget s ↔ 2*n-r-1 ≤ s) := by
  intro n m owner hm hsurj blocks r raw block legal budget s
  have hne : ∀ i, (blocks i).Nonempty := by
    intro i
    obtain ⟨j, hj⟩ := hsurj i
    exact ⟨j, by simp [blocks, hj]⟩
  have hsum : ∑ i, (blocks i).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin m))) (f := owner) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine Eq.trans ?_ h.symm
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    ext j
    simp [blocks]
  constructor
  · rintro ⟨P, A, B, hP, hA, hB, hsz, hev⟩
    have j0 : Fin n := (hsurj ⟨0, by omega⟩).choose
    refine le_trans ?_ hsz
    refine PEqualNP.Outside.L_lib_1617.lower owner hsurj j0 r ?_ P A B hP hA hB
      (fun x => (hev x).1) (fun x => ?_)
    · intro i K hK
      refine le_trans (Finset.card_le_card (t := blocks i) ?_)
        (Finset.le_sup (f := fun i : Fin m => (blocks i).card) (Finset.mem_univ i))
      intro j hj
      simp [blocks, hK j hj]
    · have h2 := (hev x).2
      change B.eval (PEqualNP.Outside.L_lib_1617.inp n x ++
        [P.eval (PEqualNP.Outside.L_lib_1617.inp n x)]) = _ at h2
      rw [h2]
      simp [block, blocks]
  · intro hs
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin m))
      Finset.univ_nonempty (fun i : Fin m => (blocks i).card)
    obtain ⟨P, A, B, hP, hA, hB, hsz, hev⟩ :=
      PEqualNP.Outside.L_lib_1617.upper blocks hne hsum i0
    refine ⟨P, A, B, hP, hA, hB, ?_, fun x => ⟨(hev x).1, ?_⟩⟩
    · have : r = (blocks i0).card := hi0
      omega
    · have := (hev x).2
      rw [Bool.eq_iff_iff]
      refine this.trans ?_
      simp [block]
