import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60945

open PEqualNP.CircuitLowerBounds

theorem cover_sub {k n : ℕ} (hk : 2 ≤ k) (B W0 : Finset (Fin k → Fin n))
    (x : Fin k → Finset (Fin n)) (hBx : ∀ b ∈ B, ∀ i, b i ∈ x i)
    (hcl : ∀ t ∈ W0, (∀ i, t i ∈ x i) → t ∈ B)
    (hcov : ∀ b ∈ B, ∀ i, ∃ t ∈ W0, t i = b i) :
    ∃ V : Finset (Fin k → Fin n), V ⊆ B ∧ V.card ≤ W0.card * (k - 1) ∧
      ∀ b ∈ B, ∀ i, ∃ t ∈ V, t i = b i := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hK : 1 ≤ K := by omega
  have hpick : ∀ l : Fin (K + 1) × Fin n, ∃ b : Fin (K + 1) → Fin n,
      (∃ b' ∈ B, b' l.1 = l.2) → (b ∈ B ∧ b l.1 = l.2) := by
    intro l
    by_cases h : ∃ b' ∈ B, b' l.1 = l.2
    · obtain ⟨b', hb', e⟩ := h
      exact ⟨b', fun _ => ⟨hb', e⟩⟩
    · exact ⟨fun _ => l.2, fun h' => absurd h' h⟩
  choose pick hpk using hpick
  obtain ⟨Win, hWin⟩ : ∃ Win : Finset (Fin (K + 1) → Fin n), Win = W0.filter (fun t => t ∈ B) := ⟨_, rfl⟩
  obtain ⟨Wout, hWout⟩ : ∃ Wout : Finset (Fin (K + 1) → Fin n), Wout = W0.filter (fun t => ¬ t ∈ B) :=
    ⟨_, rfl⟩
  have hsplit : Win.card + Wout.card = W0.card := by
    rw [hWin, hWout]
    exact Finset.card_filter_add_card_filter_not _
  have hWinB : Win ⊆ B := by
    intro t ht
    rw [hWin] at ht
    exact (Finset.mem_filter.mp ht).2
  have hex : ∀ t : Fin (K + 1) → Fin n, ∃ c : Fin (K + 1), t ∈ Wout → t c ∉ x c := by
    intro t
    by_cases h : t ∈ Wout
    · rw [hWout] at h
      obtain ⟨h0, h1⟩ := Finset.mem_filter.mp h
      by_cases h2 : ∀ i, t i ∈ x i
      · exact absurd (hcl t h0 h2) h1
      · push Not at h2
        obtain ⟨c, hc⟩ := h2
        exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose cx hcx using hex
  obtain ⟨NS, hNS⟩ : ∃ NS : Finset (Fin (K + 1) → Fin n) → Finset (Fin (K + 1) × Fin n),
      ∀ S l, l ∈ NS S ↔ ((∃ b' ∈ B, b' l.1 = l.2) ∧ ¬ ∃ t ∈ S, t l.1 = l.2) :=
    ⟨fun S => Finset.univ.filter (fun l => (∃ b' ∈ B, b' l.1 = l.2) ∧ ¬ ∃ t ∈ S, t l.1 = l.2), by
      intro S l
      simp⟩
  have hA : ∀ S : Finset (Fin (K + 1) → Fin n), S ⊆ B →
      (S ∪ (NS S).image pick ⊆ B) ∧ (∀ b ∈ B, ∀ i, ∃ t ∈ S ∪ (NS S).image pick, t i = b i) ∧
        (S ∪ (NS S).image pick).card ≤ S.card + (NS S).card := by
    intro S hS
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.union_subset hS
      intro t ht
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
      exact (hpk l ((hNS S l).mp hl).1).1
    · intro b hb i
      by_cases hc : ∃ t ∈ S, t i = b i
      · obtain ⟨t, ht, e⟩ := hc
        exact ⟨t, Finset.mem_union_left _ ht, e⟩
      · have hl : (i, b i) ∈ NS S := (hNS S (i, b i)).mpr ⟨⟨b, hb, rfl⟩, hc⟩
        exact ⟨pick (i, b i), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl),
          (hpk (i, b i) ⟨b, hb, rfl⟩).2⟩
    · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  have hfrom : ∀ l ∈ NS Win, ∃ t ∈ Wout, t l.1 = l.2 ∧ cx t ≠ l.1 := by
    intro l hl
    obtain ⟨⟨b', hb', e⟩, hno⟩ := (hNS Win l).mp hl
    obtain ⟨t, ht, e2⟩ := hcov b' hb' l.1
    have htB : t ∉ B := by
      intro htB
      exact hno ⟨t, by rw [hWin]; exact Finset.mem_filter.mpr ⟨ht, htB⟩, e2.trans e⟩
    have htO : t ∈ Wout := by rw [hWout]; exact Finset.mem_filter.mpr ⟨ht, htB⟩
    refine ⟨t, htO, e2.trans e, ?_⟩
    intro hc
    have h1 := hcx t htO
    rw [hc, e2] at h1
    exact h1 (hBx b' hb' l.1)
  have hcount1 : (NS Win).card ≤ Wout.card * K := by
    have hsub : NS Win ⊆ Wout.biUnion (fun t => (Finset.univ.erase (cx t)).image (fun i => (i, t i))) := by
      intro l hl
      obtain ⟨t, htO, e, hc⟩ := hfrom l hl
      refine Finset.mem_biUnion.mpr ⟨t, htO, Finset.mem_image.mpr ⟨l.1, ?_, ?_⟩⟩
      · exact Finset.mem_erase.mpr ⟨fun h => hc h.symm, Finset.mem_univ _⟩
      · rw [e]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have : ∀ t ∈ Wout, ((Finset.univ.erase (cx t)).image (fun i => (i, t i))).card ≤ K := by
      intro t _
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul _ _ _ this
  obtain ⟨h1, h3, h4⟩ := hA Win hWinB
  refine ⟨_, h1, ?_, h3⟩
  have h5 : Win.card ≤ Win.card * K := Nat.le_mul_of_pos_right _ hK
  have h6 : W0.card * K = Win.card * K + Wout.card * K := by rw [← hsplit, Nat.add_mul]
  omega

def W (gs : List Gate) (x : List Bool) : List Bool := Circuit.wires ⟨gs, 0⟩ x

theorem W_nil (x : List Bool) : W [] x = x := rfl

theorem W_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    W (gs ++ [g]) x = W gs x ++ [g.op.eval (g.inputs.map fun i => (W gs x).getD i false)] := by
  simp [W, Circuit.wires, List.foldl_append]

theorem W_length (gs : List Gate) (x : List Bool) : (W gs x).length = x.length + gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [W_nil]
  | append_singleton gs g ih => rw [W_snoc]; simp [ih]; omega

theorem W_prefix (gs ex : List Gate) (x : List Bool) : ∃ t, W (gs ++ ex) x = W gs x ++ t := by
  induction ex using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t ++ [g.op.eval (g.inputs.map fun i => (W (gs ++ ex) x).getD i false)], ?_⟩
    rw [← List.append_assoc, W_snoc, ht, List.append_assoc]

theorem W_stable (gs ex : List Gate) (x : List Bool) (j : ℕ) (hj : j < x.length + gs.length) :
    (W (gs ++ ex) x).getD j false = (W gs x).getD j false := by
  obtain ⟨t, ht⟩ := W_prefix gs ex x
  rw [ht, List.getD_append _ _ _ _ (by rw [W_length]; exact hj)]

theorem W_input (ex : List Gate) (x : List Bool) (b : ℕ) (hb : b < x.length) :
    (W ex x).getD b false = x.getD b false := by
  simpa [W_nil] using W_stable [] ex x b (by simpa using hb)

theorem top_val (gs : List Gate) (g : Gate) (x : List Bool) :
    (W (gs ++ [g]) x).getD (x.length + gs.length) false =
      g.op.eval (g.inputs.map fun i => (W gs x).getD i false) := by
  rw [W_snoc, List.getD_append_right _ _ _ _ (by rw [W_length])]
  have e0 : x.length + gs.length - (W gs x).length = 0 := by rw [W_length]; omega
  rw [e0, List.getD_cons_zero]

theorem W_append (pre gs : List Gate) (x : List Bool) : W (pre ++ gs) x = W gs (W pre x) := by
  simp [W, Circuit.wires, List.foldl_append]

def OK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j (h : j < gs.length), (gs[j].op = GateOp.and ∨ gs[j].op = GateOp.or ∨ gs[j].op = GateOp.not) ∧ gs[j].inputs.length ≤ 2 ∧
    ∀ i ∈ gs[j].inputs, i < N + j

theorem OK_nil (N : ℕ) : OK N [] := by
  intro j h
  simp at h

theorem OK_snoc (N : ℕ) (gs : List Gate) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (u v : ℕ)
    (hok : OK N gs) (hu : u < N + gs.length) (hv : v < N + gs.length) : OK N (gs ++ [⟨op, [u, v]⟩]) := by
  intro j h
  by_cases hj : j < gs.length
  · rw [List.getElem_append_left hj]
    exact hok j hj
  · have e : j = gs.length := by
      rw [List.length_append, List.length_singleton] at h
      omega
    subst e
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine ⟨hop, by simp, ?_⟩
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hu
    · exact hv

theorem OK_ops (N : ℕ) (gs : List Gate) (hok : OK N gs) :
    ∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧
    g.inputs.length ≤ 2 := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  exact ⟨(hok j hj).1, (hok j hj).2.1⟩

theorem and_eval (l : List Bool) : GateOp.and.eval l = true ↔ ∀ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem or_eval (l : List Bool) : GateOp.or.eval l = true ↔ ∃ b ∈ l, b = true := by
  simp [GateOp.eval]

theorem eval_step (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : Bool) (r : List Bool) :
    op.eval (op.eval [a, b] :: r) = op.eval (a :: b :: r) := by
  rcases hop with rfl | rfl
  · simp [GateOp.eval, Bool.and_assoc]
  · simp [GateOp.eval, Bool.or_assoc]

theorem chain (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) :
    ∀ (l : List ℕ) (gs : List Gate) (w0 : ℕ), OK N gs → w0 < N + gs.length →
      (∀ t ∈ l, t < N + gs.length) →
      ∃ (ext : List Gate) (w : ℕ), OK N (gs ++ ext) ∧ ext.length = l.length ∧ w < N + gs.length + ext.length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD w false = op.eval ((w0 :: l).map fun t => (W gs x).getD t false) := by
  intro l
  induction l with
  | nil =>
    intro gs w0 hok hw0 _
    refine ⟨[], w0, by simpa using hok, rfl, by simpa using hw0, by simp, ?_⟩
    intro x _
    rcases hop with rfl | rfl <;> simp [GateOp.eval]
  | cons t l ih =>
    intro gs w0 hok hw0 hl
    have ht : t < N + gs.length := hl t (by simp)
    have hop3 : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not := by
      rcases hop with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨ext, w, hok', hlen, hw, hex, hv⟩ := ih (gs ++ [⟨op, [w0, t]⟩]) (N + gs.length)
      (OK_snoc N gs op hop3 w0 t hok hw0 ht) (by simp)
      (fun t' ht' => by
        have := hl t' (List.mem_cons_of_mem _ ht')
        rw [List.length_append, List.length_singleton]
        omega)
    have eapp : gs ++ [⟨op, [w0, t]⟩] ++ ext = gs ++ (⟨op, [w0, t]⟩ :: ext) := by simp
    refine ⟨⟨op, [w0, t]⟩ :: ext, w, by rw [← eapp]; exact hok', by simp [hlen], ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton] at hw
      rw [List.length_cons]
      omega
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact hex g hg
    · intro x hx
      rw [← eapp, hv x hx]
      have htop := top_val gs ⟨op, [w0, t]⟩ x
      rw [hx] at htop
      have hmap : (l.map fun t' => (W (gs ++ [⟨op, [w0, t]⟩]) x).getD t' false) =
          l.map fun t' => (W gs x).getD t' false := by
        apply List.map_congr_left
        intro t' ht'
        exact W_stable gs _ x t' (by rw [hx]; exact hl t' (List.mem_cons_of_mem _ ht'))
      rw [List.map_cons, htop, hmap]
      simp only [List.map_cons, List.map_nil]
      exact eval_step op hop _ _ _

theorem multi (N : ℕ) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) {ι : Type} [DecidableEq ι]
    (L : ι → List ℕ) : ∀ (T : Finset ι) (gs : List Gate) (c0 : ℕ), OK N gs → c0 < N + gs.length →
      (∀ a ∈ T, ∀ t ∈ L a, t < N + gs.length) →
      ∃ (ext : List Gate) (wire : ι → ℕ), OK N (gs ++ ext) ∧ ext.length = ∑ a ∈ T, (L a).length ∧
        (∀ g ∈ ext, g.op = op) ∧ ∀ a ∈ T, wire a < N + gs.length + ext.length ∧ ∀ x : List Bool, x.length = N →
          (W (gs ++ ext) x).getD (wire a) false = op.eval ((c0 :: L a).map fun t => (W gs x).getD t false) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro gs c0 hok _ _
    exact ⟨[], fun _ => 0, by simpa using hok, by simp, by simp, by simp⟩
  | insert a T ha ih =>
    intro gs c0 hok hc hL
    obtain ⟨ext, wire, hok1, hlen1, hex1, hw1⟩ := ih gs c0 hok hc
      (fun a' ha' => hL a' (Finset.mem_insert_of_mem ha'))
    obtain ⟨ext2, w, hok2, hlen2, hw, hex2, hv⟩ := chain N op hop (L a) (gs ++ ext) c0 hok1
      (by rw [List.length_append]; omega)
      (fun t ht => by
        have := hL a (Finset.mem_insert_self a T) t ht
        rw [List.length_append]
        omega)
    refine ⟨ext ++ ext2, Function.update wire a w, by rw [← List.append_assoc]; exact hok2, ?_, ?_, ?_⟩
    · rw [Finset.sum_insert ha, List.length_append, hlen1, hlen2]
      omega
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact hex1 g h
      · exact hex2 g h
    · intro a' ha'
      by_cases e : a' = a
      · subst e
        rw [Function.update_self]
        refine ⟨by rw [List.length_append] at hw ⊢; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, hv x hx]
        congr 1
        apply List.map_congr_left
        intro t ht
        refine W_stable gs ext x t ?_
        rw [hx]
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hc
        · exact hL a' (Finset.mem_insert_self a' T) t ht
      · rw [Function.update_of_ne e]
        obtain ⟨hb, hv'⟩ := hw1 a' (Finset.mem_of_mem_insert_of_ne ha' e)
        refine ⟨by rw [List.length_append]; omega, ?_⟩
        intro x hx
        rw [← List.append_assoc, W_stable (gs ++ ext) ext2 x (wire a') (by
          rw [hx, List.length_append]
          omega), hv' x hx]

theorem wmono : ∀ gs : List Gate, (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) →
    ∀ x y : List Bool, x.length = y.length → (∀ t, x.getD t false = true → y.getD t false = true) →
    ∀ t, (W gs x).getD t false = true → (W gs y).getD t false = true := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ x y _ hxy t
    simpa [W_nil] using hxy t
  | append_singleton gs g ih =>
    intro hops x y hlen hxy t
    have ih' := ih (fun g' hg' => hops g' (List.mem_append_left _ hg')) x y hlen hxy
    have hl : (W gs x).length = (W gs y).length := by rw [W_length, W_length, hlen]
    rw [W_snoc, W_snoc]
    by_cases ht : t < (W gs x).length
    · rw [List.getD_append _ _ _ _ ht, List.getD_append _ _ _ _ (hl ▸ ht)]
      exact ih' t
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
      by_cases h0 : t - (W gs y).length = 0
      · rw [h0, List.getD_cons_zero, List.getD_cons_zero]
        rcases hops g (by simp) with hg | hg
        · rw [hg, and_eval, and_eval]
          intro h b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ih' i (h _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
        · rw [hg, or_eval, or_eval]
          rintro ⟨b, hb, hbt⟩
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
          exact ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, ih' i hbt⟩
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hd]
        simp

theorem flat_len (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.length = k * n := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
    ring

theorem flat_get (n : ℕ) : ∀ (k : ℕ) (f : Fin k → Fin n → Bool) (i : Fin k) (j : Fin n),
    (List.ofFn (fun i => List.ofFn (fun j => f i j))).flatten.getD (i.val * n + j.val) false = f i j := by
  intro k
  induction k with
  | zero => intro f i; exact i.elim0
  | succ k ih =>
    intro f i j
    rw [List.ofFn_succ, List.flatten_cons]
    induction i using Fin.cases with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simp)]
      simp
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by
        rw [List.length_ofFn, Fin.val_succ]
        nlinarith)]
      have e : (i.succ.val * n + j.val) - (List.ofFn (fun j => f 0 j)).length = i.val * n + j.val := by
        rw [List.length_ofFn, Fin.val_succ, Nat.add_mul, Nat.one_mul]
        omega
      rw [e]
      exact ih (fun i j => f i.succ j) i j

def inp (k n : ℕ) (x : Fin k → Finset (Fin n)) : List Bool :=
  (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false, true]

theorem inp_len (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).length = k * n + 2 := by
  rw [inp, List.length_append, flat_len]
  rfl

theorem idx_lt {k n : ℕ} (i : Fin k) (j : Fin n) : i.val * n + j.val < k * n := by
  have h1 : (i.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n i.2
  have h2 := j.2
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem inp_lab (k n : ℕ) (x : Fin k → Finset (Fin n)) (i : Fin k) (j : Fin n) :
    (inp k n x).getD (i.val * n + j.val) false = decide (j ∈ x i) := by
  rw [inp, List.getD_append _ _ _ _ (by rw [flat_len]; exact idx_lt i j)]
  exact flat_get n k (fun i j => decide (j ∈ x i)) i j

theorem inp_false (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n) false = false := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]), flat_len]
  simp

theorem inp_true (k n : ℕ) (x : Fin k → Finset (Fin n)) : (inp k n x).getD (k * n + 1) false = true := by
  rw [inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len]
  simp

theorem inp_mono (k n : ℕ) (x y : Fin k → Finset (Fin n)) (hxy : ∀ i, x i ⊆ y i) :
    ∀ t, (inp k n x).getD t false = true → (inp k n y).getD t false = true := by
  intro t
  by_cases ht : t < k * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at ht
      · exact h
    have hi : t / n < k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact ht
    have e : t = (⟨t / n, hi⟩ : Fin k).val * n + (⟨t % n, Nat.mod_lt t hn⟩ : Fin n).val := by
      show t = t / n * n + t % n
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod t n).symm
    rw [e, inp_lab, inp_lab]
    intro h
    exact decide_eq_true (hxy _ (of_decide_eq_true h))
  · rw [inp, inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega),
      List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len, flat_len]
    exact id

theorem fiber_count {k n : ℕ} (F : Finset (Fin k → Fin n)) :
    ∑ ij : Fin k × Fin n, (F.filter (fun a => a ij.1 = ij.2)).card = k * F.card := by
  classical
  rw [Fintype.sum_prod_type]
  have h : ∀ i : Fin k, ∑ j : Fin n, (F.filter (fun a => a i = j)).card = F.card := by
    intro i
    exact (Finset.card_eq_sum_card_fiberwise (s := F) (f := fun a : Fin k → Fin n => a i) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)).symm
  simp [h]

theorem ncApp (G T : List Gate) (a b c : ℕ) : PEqualNP.NotBracket.notCount ⟨G ++ T, a⟩ =
    PEqualNP.NotBracket.notCount ⟨G, b⟩ + PEqualNP.NotBracket.notCount ⟨T, c⟩ := by
  simp [PEqualNP.NotBracket.notCount, List.filter_append]

theorem ncOneNot (g : Gate) (a : ℕ) (h : g.op = GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 1 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem ncOneOther (g : Gate) (a : ℕ) (h : g.op ≠ GateOp.not) :
    PEqualNP.NotBracket.notCount ⟨[g], a⟩ = 0 := by
  simp [PEqualNP.NotBracket.notCount, h]

theorem nc_zero (gs : List Gate) (a : ℕ) (h : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    PEqualNP.NotBracket.notCount ⟨gs, a⟩ = 0 := by
  induction gs with
  | nil => simp [PEqualNP.NotBracket.notCount]
  | cons g gs ih =>
    have e := ncApp [g] gs a a a
    rw [List.singleton_append] at e
    rw [e, ih (fun g' hg' => h g' (List.mem_cons_of_mem _ hg')),
      ncOneOther g a (by rcases h g (by simp) with h' | h' <;> simp [h'])]

theorem nc_pos (gs : List Gate) (g : Gate) (hg : g ∈ gs) (h : g.op = GateOp.not) :
    1 ≤ PEqualNP.NotBracket.notCount ⟨gs, 0⟩ := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
  have e1 := ncApp s (g :: t) 0 0 0
  have e2 := ncApp [g] t 0 0 0
  rw [List.singleton_append] at e2
  rw [e1, e2, ncOneNot g 0 h]
  omega

theorem split_not : ∀ gs : List Gate,
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) →
    PEqualNP.NotBracket.notCount ⟨gs, 0⟩ ≤ 1 →
    (∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) ∨
    ∃ (pre : List Gate) (g : Gate) (suf : List Gate), gs = pre ++ g :: suf ∧ g.op = GateOp.not ∧
      (∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or) ∧
      (∀ g' ∈ suf, g'.op = GateOp.and ∨ g'.op = GateOp.or) := by
  intro gs
  induction gs with
  | nil =>
    intro _ _
    left
    simp
  | cons g gs ih =>
    intro hops hnc
    have e := ncApp [g] gs 0 0 0
    rw [List.singleton_append] at e
    have hops' : ∀ g' ∈ gs, g'.op = GateOp.and ∨ g'.op = GateOp.or ∨ g'.op = GateOp.not :=
      fun g' hg' => hops g' (List.mem_cons_of_mem _ hg')
    by_cases hg : g.op = GateOp.not
    · rw [e, ncOneNot g 0 hg] at hnc
      right
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro g' hg'
      rcases hops' g' hg' with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have := nc_pos gs g' hg' h
        omega
    · rw [e, ncOneOther g 0 hg] at hnc
      have hgao : g.op = GateOp.and ∨ g.op = GateOp.or := by
        rcases hops g (by simp) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h hg
      rcases ih hops' (by omega) with h | ⟨pre, g0, suf, rfl, h1, h2, h3⟩
      · left
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hgao
        · exact h g' hg'
      · right
        refine ⟨g :: pre, g0, suf, rfl, h1, ?_, h3⟩
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · exact hgao
        · exact h2 g' hg'

theorem mono_split (pre suf : List Gate) (g : Gate)
    (hpre : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (hsuf : ∀ g' ∈ suf, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ t, x.getD t false = true → y.getD t false = true)
    (htop : (W (pre ++ [g]) x).getD (x.length + pre.length) false = true →
      (W (pre ++ [g]) y).getD (x.length + pre.length) false = true) :
    ∀ t, (W (pre ++ g :: suf) x).getD t false = true → (W (pre ++ g :: suf) y).getD t false = true := by
  have e : pre ++ g :: suf = (pre ++ [g]) ++ suf := by simp
  rw [e, W_append (pre ++ [g]) suf x, W_append (pre ++ [g]) suf y]
  apply wmono suf hsuf
  · rw [W_length, W_length, hlen]
  · intro t
    by_cases ht : t < x.length + pre.length
    · rw [W_stable pre [g] x t ht, W_stable pre [g] y t (hlen ▸ ht)]
      exact wmono pre hpre x y hlen hxy t
    · by_cases ht2 : t = x.length + pre.length
      · subst ht2
        exact htop
      · intro h
        rw [List.getD_eq_default _ _ (by
          rw [W_length, List.length_append, List.length_singleton]
          omega)] at h
        exact absurd h (by simp)

theorem anti_top (pre : List Gate) (g : Gate) (hg : g.op = GateOp.not)
    (hpre : ∀ g' ∈ pre, g'.op = GateOp.and ∨ g'.op = GateOp.or)
    (x y : List Bool) (hlen : x.length = y.length)
    (hxy : ∀ t, x.getD t false = true → y.getD t false = true) :
    (W (pre ++ [g]) y).getD (x.length + pre.length) false = true →
      (W (pre ++ [g]) x).getD (x.length + pre.length) false = true := by
  have h1 := top_val pre g x
  have h2 := top_val pre g y
  rw [← hlen] at h2
  rw [h1, h2, hg]
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons r rs =>
    simp only [GateOp.eval, List.map_cons, List.headD_cons]
    intro h
    cases hx : (W pre x).getD r false
    · rfl
    · have := wmono pre hpre x y hlen hxy r hx
      rw [this] at h
      exact absurd h (by simp)

theorem cert_abs {k n w : ℕ} (F : Finset (Fin k → Fin n))
    (val : (Fin k → Finset (Fin n)) → Fin k → Fin n → Bool) (top : (Fin k → Finset (Fin n)) → Bool)
    (hrep : ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧ ((∃ a ∈ F, ∀ i, a i ∈ x i) → V.Nonempty) ∧
      ∀ i j, (val x i j = true ↔ ∃ a ∈ V, a i = j))
    (hmono : ∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → (top x = true → top y = true) →
      ∀ i j, val x i j = true → val y i j = true)
    (hanti : ∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → top y = true → top x = true) :
    ∃ u : Fin k → Finset (Fin n),
      (∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i) ∧
      ∀ x : Fin k → Finset (Fin n), (∀ a ∈ F, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
        ∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  classical
  have hlow : ∀ x : Fin k → Finset (Fin n), top x = true →
      ∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
    intro x hx
    obtain ⟨Vx, h1, h2, -, h4⟩ := hrep x
    refine ⟨Vx, h1, h2, ?_⟩
    intro a haF hax i
    obtain ⟨Va, g1, -, g3, g4⟩ := hrep (fun i => {a i})
    obtain ⟨a', ha'⟩ := g3 ⟨a, haF, fun i => Finset.mem_singleton_self _⟩
    have ea : a' = a := funext (fun i => Finset.mem_singleton.mp ((g1 a' ha').2 i))
    subst ea
    have hs := (g4 i (a' i)).mpr ⟨a', ha', rfl⟩
    exact (h4 i (a' i)).mp (hmono _ x (fun i => Finset.singleton_subset_iff.mpr (hax i)) (fun _ => hx)
      i (a' i) hs)
  by_cases hall : ∀ x, top x = true
  · exact ⟨fun _ => ∅, hlow _ (hall _), fun x _ => hlow x (hall x)⟩
  · obtain ⟨x1, hx1⟩ := not_forall.mp hall
    have hT : ¬ top (fun _ => Finset.univ) = true :=
      fun h => hx1 (hanti x1 _ (fun i => Finset.subset_univ _) h)
    obtain ⟨VT, t1, t2, -, t4⟩ := hrep (fun _ => Finset.univ)
    refine ⟨fun i => Finset.univ.filter (fun j => val (fun _ => Finset.univ) i j = true),
      ⟨VT, ?_, t2, ?_⟩, ?_⟩
    · intro a ha
      exact ⟨(t1 a ha).1, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (t4 i (a i)).mpr ⟨a, ha, rfl⟩⟩⟩
    · intro a _ hau i
      exact (t4 i (a i)).mp (Finset.mem_filter.mp (hau i)).2
    · intro x hdis
      by_cases hx : top x = true
      · exact hlow x hx
      · obtain ⟨Vx, h1, h2, h3, h4⟩ := hrep x
        have hVe : Vx = ∅ := by
          by_contra hne
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          refine hdis a (h1 a ha).1 (fun i => ?_) (h1 a ha).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono x _ (fun i => Finset.subset_univ _)
            (fun h => absurd h hx) i (a i) ((h4 i (a i)).mpr ⟨a, ha, rfl⟩)⟩
        refine ⟨∅, by simp, by simp, ?_⟩
        intro a haF hax i
        have := h3 ⟨a, haF, hax⟩
        rw [hVe] at this
        exact absurd this (by simp)

theorem lower {k n w : ℕ} (F : Finset (Fin k → Fin n)) (C : Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hnc : PEqualNP.NotBracket.notCount C ≤ 1)
    (tap : Fin k → Fin n → ℕ)
    (hrep : ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧ ((∃ a ∈ F, ∀ i, a i ∈ x i) → V.Nonempty) ∧
      ∀ i j, ((W C.gates (inp k n x)).getD (tap i j) false = true ↔ ∃ a ∈ V, a i = j)) :
    ∃ u : Fin k → Finset (Fin n),
      (∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i) ∧
      ∀ x : Fin k → Finset (Fin n), (∀ a ∈ F, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
        ∃ V : Finset (Fin k → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  have hops3 : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have h1 := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1
  have hnc' : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ ≤ 1 := hnc
  rcases split_not C.gates hops3 hnc' with h0 | ⟨pre, g, suf, hgs, hg, hpre, hsuf⟩
  · apply cert_abs F (fun x i j => (W C.gates (inp k n x)).getD (tap i j) false) (fun _ => true) hrep
    · intro x y hxy _ i j h
      exact wmono C.gates h0 _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) _ h
    · intro _ _ _ _
      rfl
  · rw [hgs] at hrep
    apply cert_abs F (fun x i j => (W (pre ++ g :: suf) (inp k n x)).getD (tap i j) false)
      (fun x => (W (pre ++ [g]) (inp k n x)).getD ((inp k n x).length + pre.length) false) hrep
    · intro x y hxy htop i j h
      refine mono_split pre suf g hpre hsuf _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) ?_ _ h
      intro h'
      have := htop h'
      rw [inp_len] at this ⊢
      exact this
    · intro x y hxy h
      have h' : (W (pre ++ [g]) (inp k n y)).getD ((inp k n x).length + pre.length) false = true := by
        rw [inp_len] at h ⊢
        exact h
      exact anti_top pre g hg hpre _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) h'

theorem construct1 {k n : ℕ} (F Bu : Finset (Fin k → Fin n)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : Fin k → Fin n → ℕ), OK (k * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ ≤ 1 ∧
      gs.length ≤ (2 * k + 3) * F.card + 1 ∧ out < k * n + 2 + gs.length ∧
      (∀ i j, tap i j < k * n + 2 + gs.length) ∧
      ∀ x : Fin k → Finset (Fin n),
        ((W gs (inp k n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) ∧
        ∀ i j, ((W gs (inp k n x)).getD (tap i j) false = true ↔
          ∃ a ∈ F, (∀ i, a i ∈ x i) ∧ a i = j ∧ (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
  classical
  obtain ⟨g1, w1, hok1, hlen1, hop1, hw1⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin k → Fin n => List.ofFn (fun i : Fin k => i.val * n + (a i).val)) F [] (k * n + 1)
    (OK_nil _) (by simp) (by
      intro a _ t ht
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
      have := idx_lt i (a i)
      simp only [List.length_nil]
      omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hok1 hw1
  have hT : ∀ a ∈ F, ∀ x : Fin k → Finset (Fin n),
      ((W g1 (inp k n x)).getD (w1 a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha x
    rw [(hw1 a ha).2 _ (inp_len k n x), and_eval]
    constructor
    · intro h i
      have h1 := h _ (List.mem_map.mpr ⟨i.val * n + (a i).val,
        List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), rfl⟩)
      rw [W_nil, inp_lab] at h1
      exact of_decide_eq_true h1
    · intro h b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_nil, inp_true]
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
        rw [W_nil, inp_lab]
        exact decide_eq_true (h i)
  obtain ⟨g2, wg, hok2, hlen2, hwg, hop2, hvg⟩ := chain (k * n + 2) GateOp.or (Or.inr rfl)
    ((F.filter (fun a => a ∈ Bu)).toList.map w1) g1 (k * n) hok1 (by omega) (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rw [Finset.mem_toList] at ha
      exact (hw1 a (Finset.mem_filter.mp ha).1).1)
  have hG : ∀ x : Fin k → Finset (Fin n), ((W (g1 ++ g2) (inp k n x)).getD wg false = true ↔
      ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) := by
    intro x
    rw [hvg _ (inp_len k n x), or_eval]
    constructor
    · rintro ⟨b, hb, hbt⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_input g1 _ _ (by rw [inp_len]; omega), inp_false] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        rw [Finset.mem_toList] at ha
        obtain ⟨haF, haB⟩ := Finset.mem_filter.mp ha
        exact ⟨a, haF, haB, (hT a haF x).mp hbt⟩
    · rintro ⟨a, haF, haB, hax⟩
      exact ⟨_, List.mem_map.mpr ⟨w1 a, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨haF, haB⟩), rfl⟩), rfl⟩, (hT a haF x).mpr hax⟩
  have hok3 : OK (k * n + 2) (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]]) :=
    OK_snoc _ _ GateOp.not (Or.inr (Or.inr rfl)) wg wg hok2 (by rw [List.length_append]; omega)
      (by rw [List.length_append]; omega)
  have hN : ∀ x : Fin k → Finset (Fin n),
      ((W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]]) (inp k n x)).getD (k * n + 2 + (g1 ++ g2).length) false = true ↔
        ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) := by
    intro x
    have htop := top_val (g1 ++ g2) (Gate.mk GateOp.not [wg, wg]) (inp k n x)
    rw [inp_len] at htop
    rw [htop, ← hG x]
    simp [GateOp.eval]
  obtain ⟨g4, w4, hok4, hlen4, hop4, hw4⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin k → Fin n => [w1 a]) (F.filter (fun a => a ∉ Bu)) (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]])
    (k * n + 2 + (g1 ++ g2).length) hok3 (by simp) (by
      intro a ha t ht
      rw [List.mem_singleton] at ht
      subst ht
      have := (hw1 a (Finset.mem_filter.mp ha).1).1
      simp only [List.length_append, List.length_singleton]
      omega)
  have hst : ∀ a ∈ F, ∀ (ex : List Gate) (x : Fin k → Finset (Fin n)),
      ((W (g1 ++ ex) (inp k n x)).getD (w1 a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha ex x
    rw [W_stable g1 ex _ _ (by rw [inp_len]; exact (hw1 a ha).1)]
    exact hT a ha x
  have hS4 : ∀ a ∈ F, a ∉ Bu → ∀ x : Fin k → Finset (Fin n),
      ((W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (w4 a) false = true ↔
        (¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i) ∧ ∀ i, a i ∈ x i) := by
    intro a haF haB x
    rw [(hw4 a (Finset.mem_filter.mpr ⟨haF, haB⟩)).2 _ (inp_len k n x), and_eval]
    have e1 := hst a haF (g2 ++ [Gate.mk GateOp.not [wg, wg]]) x
    rw [← List.append_assoc] at e1
    constructor
    · intro h
      exact ⟨(hN x).mp (h _ (by simp)), e1.mp (h _ (by simp))⟩
    · rintro ⟨h1, h2⟩ b hb
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hN x).mpr h1
      · exact e1.mpr h2
  obtain ⟨S, hSdef⟩ : ∃ S : (Fin k → Fin n) → ℕ, ∀ a, S a = if a ∈ Bu then w1 a else w4 a :=
    ⟨_, fun _ => rfl⟩
  have hSb : ∀ a ∈ F, S a < k * n + 2 + (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4).length := by
    intro a ha
    rw [hSdef]
    split_ifs with h
    · have := (hw1 a ha).1
      simp only [List.length_append]
      omega
    · have := (hw4 a (Finset.mem_filter.mpr ⟨ha, h⟩)).1
      simp only [List.length_append] at this ⊢
      omega
  have hS : ∀ a ∈ F, ∀ x : Fin k → Finset (Fin n),
      ((W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (S a) false = true ↔
        (∀ i, a i ∈ x i) ∧ (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
    intro a ha x
    rw [hSdef]
    split_ifs with h
    · have e1 := hst a ha (g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) x
      rw [← List.append_assoc, ← List.append_assoc] at e1
      rw [e1]
      exact ⟨fun h' => ⟨h', Or.inl h⟩, fun h' => h'.1⟩
    · rw [hS4 a ha h x]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, Or.inr h1⟩
      · rintro ⟨h2, h1 | h1⟩
        · exact absurd h1 h
        · exact ⟨h1, h2⟩
  obtain ⟨g5, w5, hok5, hlen5, hop5, hw5⟩ := multi (k * n + 2) GateOp.or (Or.inr rfl)
    (fun o : Option (Fin k × Fin n) =>
      o.elim (F.toList.map w1) (fun ij => (F.filter (fun a => a ij.1 = ij.2)).toList.map S)) Finset.univ
    (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (k * n) hok4 (by omega) (by
      intro o _ t ht
      cases o with
      | none =>
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        have := (hw1 a (Finset.mem_toList.mp ha)).1
        simp only [List.length_append]
        omega
      | some ij =>
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        exact hSb a (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).1)
  have hfalse : ∀ x : Fin k → Finset (Fin n),
      (W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (k * n) false = false := by
    intro x
    rw [W_input _ _ _ (by rw [inp_len]; omega), inp_false]
  refine ⟨g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4 ++ g5, w5 none, fun i j => w5 (some (i, j)), hok5,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncApp _ g5 _ 0 0, ncApp _ g4 _ 0 0, ncApp _ [Gate.mk GateOp.not [wg, wg]] _ 0 0, ncApp g1 g2 _ 0 0,
      nc_zero g1 0 (fun g hg => Or.inl (hop1 g hg)), nc_zero g2 0 (fun g hg => Or.inr (hop2 g hg)),
      nc_zero g4 0 (fun g hg => Or.inl (hop4 g hg)), nc_zero g5 0 (fun g hg => Or.inr (hop5 g hg)),
      ncOneNot _ 0 rfl]
  · have h2 : (F.filter (fun a => a ∈ Bu)).card ≤ F.card := Finset.card_filter_le _ _
    have h4 : (F.filter (fun a => a ∉ Bu)).card ≤ F.card := Finset.card_filter_le _ _
    simp only [List.length_append, hlen1, hlen2, hlen4, hlen5, Fintype.sum_option,
      List.length_ofFn, Finset.sum_const, smul_eq_mul, List.length_map, Finset.length_toList,
      Option.elim_none, Option.elim_some, List.length_cons, List.length_nil, fiber_count]
    nlinarith
  · have := (hw5 none (Finset.mem_univ _)).1
    simp only [List.length_append] at this ⊢
    omega
  · intro i j
    show w5 (some (i, j)) < _
    have := (hw5 (some (i, j)) (Finset.mem_univ _)).1
    simp only [List.length_append] at this ⊢
    omega
  · intro x
    refine ⟨?_, ?_⟩
    · rw [(hw5 none (Finset.mem_univ _)).2 _ (inp_len k n x), or_eval]
      simp only [Option.elim_none]
      constructor
      · rintro ⟨b, hb, hbt⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [hfalse] at hbt
          exact absurd hbt (by simp)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
          have haF := Finset.mem_toList.mp ha
          have e1 := hst a haF (g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) x
          rw [← List.append_assoc, ← List.append_assoc] at e1
          exact ⟨a, haF, e1.mp hbt⟩
      · rintro ⟨a, haF, hax⟩
        have e1 := hst a haF (g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) x
        rw [← List.append_assoc, ← List.append_assoc] at e1
        exact ⟨_, List.mem_map.mpr ⟨w1 a, List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨a, Finset.mem_toList.mpr haF, rfl⟩), rfl⟩, e1.mpr hax⟩
    · intro i j
      show (W _ _).getD (w5 (some (i, j))) false = true ↔ _
      rw [(hw5 (some (i, j)) (Finset.mem_univ _)).2 _ (inp_len k n x), or_eval]
      simp only [Option.elim_some]
      constructor
      · rintro ⟨b, hb, hbt⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_cons.mp ht with rfl | ht
        · rw [hfalse] at hbt
          exact absurd hbt (by simp)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
          obtain ⟨haF, haj⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ha)
          obtain ⟨h1, h2⟩ := (hS a haF x).mp hbt
          exact ⟨a, haF, h1, haj, h2⟩
      · rintro ⟨a, haF, h1, haj, h2⟩
        exact ⟨_, List.mem_map.mpr ⟨S a, List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨a, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨haF, haj⟩), rfl⟩), rfl⟩,
          (hS a haF x).mpr ⟨h1, h2⟩⟩

theorem upper {n w : ℕ} (F : Finset (Fin 2 → Fin n)) (u : Fin 2 → Finset (Fin n))
    (hu : ∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
      ∀ a ∈ F.filter (fun a => ∀ i, a i ∈ u i), ∀ i, ∃ t ∈ V, t i = a i)
    (hx : ∀ x : Fin 2 → Finset (Fin n),
      Disjoint (F.filter (fun a => ∀ i, a i ∈ u i)) (F.filter (fun a => ∀ i, a i ∈ x i)) →
      ∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
        ∀ a ∈ F.filter (fun a => ∀ i, a i ∈ x i), ∀ i, ∃ t ∈ V, t i = a i) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n + 2) C ∧ C.output < 2 * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      ∃ tap : Fin 2 → Fin n → Fin (2 * n + 2 + C.size), ∀ x : Fin 2 → Finset (Fin n),
        (C.eval (inp 2 n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        ∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          (V.Nonempty ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
          ∀ i j, ((C.wires (inp 2 n x)).getD (tap i j).val false = true ↔ ∃ a ∈ V, a i = j)) ∧
      C.size ≤ 8 * (F.card + 1) := by
  classical
  obtain ⟨Vu, hVu, hcu, hcovu⟩ := hu
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap, hval⟩ :=
    construct1 F (F.filter (fun a => ∀ i, a i ∈ u i))
  have hops := OK_ops _ gs hok
  refine ⟨⟨gs, out⟩, ⟨?_, ?_, hout, hnc, ⟨fun i j => ⟨tap i j, htap i j⟩, ?_⟩⟩, ?_⟩
  · intro g hg
    refine ⟨?_, (hops g hg).2⟩
    rcases (hops g hg).1 with h | h | h <;> simp [h]
  · intro j hj i hi
    have hj' : j < gs.length := hj
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ j = gs[j] := by
      show gs.getD j _ = gs[j]
      rw [List.getD_eq_getElem _ _ hj']
    rw [e] at hi
    exact (hok j hj').2.2 i hi
  · intro x
    obtain ⟨ho, ht⟩ := hval x
    have hbox : (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty ↔ ∃ a ∈ F, ∀ i, a i ∈ x i := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
      · rintro ⟨a, h1, h2⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hbox]
      exact ho
    · by_cases hg : ∃ b ∈ F, b ∈ F.filter (fun a => ∀ i, a i ∈ u i) ∧ ∀ i, b i ∈ x i
      · obtain ⟨V, hVB, hVc, hVcov⟩ := cover_sub (Nat.le_refl 2)
          ((F.filter (fun a => ∀ i, a i ∈ u i)).filter (fun a => ∀ i, a i ∈ x i)) Vu x
          (fun b hb => (Finset.mem_filter.mp hb).2)
          (fun t ht' hxt => Finset.mem_filter.mpr ⟨hVu ht', hxt⟩)
          (fun b hb i => hcovu b (Finset.mem_filter.mp hb).1 i)
        have hVx : V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) := by
          intro a ha
          have h1 := Finset.mem_filter.mp (hVB ha)
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
        obtain ⟨b, hbF, hbu, hbx⟩ := hg
        have hbB : b ∈ (F.filter (fun a => ∀ i, a i ∈ u i)).filter (fun a => ∀ i, a i ∈ x i) :=
          Finset.mem_filter.mpr ⟨hbu, hbx⟩
        have hVw : V.card ≤ w := by
          have e21 : Vu.card * (2 - 1) = Vu.card := by simp
          rw [e21] at hVc
          exact hVc.trans hcu
        refine ⟨V, hVx, hVw, ⟨fun h => h.mono hVx, fun _ => ?_⟩, ?_⟩
        · obtain ⟨t, ht', -⟩ := hVcov b hbB 0
          exact ⟨t, ht'⟩
        · intro i j
          show (W gs (inp 2 n x)).getD (tap i j) false = true ↔ _
          rw [ht i j]
          constructor
          · rintro ⟨a, haF, hax, rfl, h2 | h2⟩
            · exact hVcov a (Finset.mem_filter.mpr ⟨h2, hax⟩) i
            · exact absurd ⟨b, hbF, hbu, hbx⟩ h2
          · rintro ⟨a, ha, rfl⟩
            have h1 := Finset.mem_filter.mp (hVB ha)
            exact ⟨a, (Finset.mem_filter.mp h1.1).1, h1.2, rfl, Or.inl h1.1⟩
      · have hdis : Disjoint (F.filter (fun a => ∀ i, a i ∈ u i)) (F.filter (fun a => ∀ i, a i ∈ x i)) := by
          rw [Finset.disjoint_left]
          intro a hau hax
          exact hg ⟨a, (Finset.mem_filter.mp hau).1, hau, (Finset.mem_filter.mp hax).2⟩
        obtain ⟨V, hVx, hVc, hVcov⟩ := hx x hdis
        refine ⟨V, hVx, hVc, ⟨fun h => h.mono hVx, ?_⟩, ?_⟩
        · rintro ⟨a, ha⟩
          obtain ⟨t, ht', -⟩ := hVcov a ha 0
          exact ⟨t, ht'⟩
        · intro i j
          show (W gs (inp 2 n x)).getD (tap i j) false = true ↔ _
          rw [ht i j]
          constructor
          · rintro ⟨a, haF, hax, rfl, -⟩
            exact hVcov a (Finset.mem_filter.mpr ⟨haF, hax⟩) i
          · rintro ⟨a, ha, rfl⟩
            have h1 := Finset.mem_filter.mp (hVx ha)
            exact ⟨a, h1.1, h1.2, rfl, Or.inr hg⟩
  · show gs.length ≤ _
    omega

theorem mono_cover {k n w : ℕ} (F : Finset (Fin k → Fin n)) (gs : List Gate)
    (hops : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) (tap : Fin k → Fin n → ℕ)
    (hrep : ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧ ((∃ a ∈ F, ∀ i, a i ∈ x i) → V.Nonempty) ∧
      ∀ i j, ((W gs (inp k n x)).getD (tap i j) false = true ↔ ∃ a ∈ V, a i = j)) :
    ∀ x : Fin k → Finset (Fin n), ∃ V : Finset (Fin k → Fin n),
      (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
      ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i := by
  intro x
  obtain ⟨Wx, h1, h2, -, h4⟩ := hrep x
  refine ⟨Wx, h1, h2, ?_⟩
  intro a haF hax i
  obtain ⟨Wa, g1, -, g3, g4⟩ := hrep (fun i => {a i})
  obtain ⟨a', ha'⟩ := g3 ⟨a, haF, fun i => Finset.mem_singleton_self _⟩
  have ea : a' = a := funext (fun i => Finset.mem_singleton.mp ((g1 a' ha').2 i))
  subst ea
  have hs := (g4 i (a' i)).mpr ⟨a', ha', rfl⟩
  have hb := wmono gs hops _ _ (by rw [inp_len, inp_len])
    (inp_mono k n (fun i => {a' i}) x (fun i => Finset.singleton_subset_iff.mpr (hax i))) _ hs
  exact (h4 i (a' i)).mp hb

theorem construct0 {k n : ℕ} (F : Finset (Fin k → Fin n)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : Fin k → Fin n → ℕ), OK (k * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ = 0 ∧
      gs.length = (2 * k + 1) * F.card ∧ out < k * n + 2 + gs.length ∧
      (∀ i j, tap i j < k * n + 2 + gs.length) ∧
      ∀ x : Fin k → Finset (Fin n),
        ((W gs (inp k n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) ∧
        ∀ i j, ((W gs (inp k n x)).getD (tap i j) false = true ↔ ∃ a ∈ F, (∀ i, a i ∈ x i) ∧ a i = j) := by
  classical
  obtain ⟨g1, w1, hok1, hlen1, hop1, hw1⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a : Fin k → Fin n => List.ofFn (fun i : Fin k => i.val * n + (a i).val)) F [] (k * n + 1)
    (OK_nil _) (by simp) (by
      intro a _ t ht
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
      have := idx_lt i (a i)
      simp only [List.length_nil]
      omega)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hok1 hw1
  have hT : ∀ a ∈ F, ∀ x : Fin k → Finset (Fin n),
      ((W g1 (inp k n x)).getD (w1 a) false = true ↔ ∀ i, a i ∈ x i) := by
    intro a ha x
    rw [(hw1 a ha).2 _ (inp_len k n x), and_eval]
    constructor
    · intro h i
      have h1 := h _ (List.mem_map.mpr ⟨i.val * n + (a i).val,
        List.mem_cons_of_mem _ ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩), rfl⟩)
      rw [W_nil, inp_lab] at h1
      exact of_decide_eq_true h1
    · intro h b hb
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_nil, inp_true]
      · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ht
        rw [W_nil, inp_lab]
        exact decide_eq_true (h i)
  obtain ⟨g2, w2, hok2, hlen2, hop2, hw2⟩ := multi (k * n + 2) GateOp.or (Or.inr rfl)
    (fun o : Option (Fin k × Fin n) =>
      ((o.elim F (fun ij => F.filter (fun a => a ij.1 = ij.2))).toList.map w1)) Finset.univ g1 (k * n) hok1
    (by omega) (by
      intro o _ t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rw [Finset.mem_toList] at ha
      have haF : a ∈ F := by
        cases o with
        | none => exact ha
        | some ij => exact (Finset.mem_filter.mp ha).1
      exact (hw1 a haF).1)
  have hval : ∀ (o : Option (Fin k × Fin n)) (x : Fin k → Finset (Fin n)),
      ((W (g1 ++ g2) (inp k n x)).getD (w2 o) false = true ↔
        ∃ a ∈ o.elim F (fun ij => F.filter (fun a => a ij.1 = ij.2)), ∀ i, a i ∈ x i) := by
    intro o x
    have hsub : ∀ a ∈ o.elim F (fun ij => F.filter (fun a => a ij.1 = ij.2)), a ∈ F := by
      intro a ha
      cases o with
      | none => exact ha
      | some ij => exact (Finset.mem_filter.mp ha).1
    rw [(hw2 o (Finset.mem_univ _)).2 _ (inp_len k n x), or_eval]
    constructor
    · rintro ⟨b, hb, hbt⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [W_input g1 _ _ (by rw [inp_len]; omega), inp_false] at hbt
        exact absurd hbt (by simp)
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
        rw [Finset.mem_toList] at ha
        exact ⟨a, ha, (hT a (hsub a ha) x).mp hbt⟩
    · rintro ⟨a, ha, hax⟩
      exact ⟨_, List.mem_map.mpr ⟨w1 a, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨a, Finset.mem_toList.mpr ha, rfl⟩), rfl⟩, (hT a (hsub a ha) x).mpr hax⟩
  refine ⟨g1 ++ g2, w2 none, fun i j => w2 (some (i, j)), hok2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncApp g1 g2 _ 0 0, nc_zero g1 0 (fun g hg => Or.inl (hop1 g hg)),
      nc_zero g2 0 (fun g hg => Or.inr (hop2 g hg))]
  · rw [List.length_append, hlen1, hlen2, Fintype.sum_option]
    simp only [List.length_ofFn, Finset.sum_const, smul_eq_mul, List.length_map, Finset.length_toList,
      Option.elim_none, Option.elim_some]
    rw [fiber_count]
    ring
  · rw [List.length_append]
    have := (hw2 none (Finset.mem_univ _)).1
    omega
  · intro i j
    show w2 (some (i, j)) < _
    rw [List.length_append]
    have := (hw2 (some (i, j)) (Finset.mem_univ _)).1
    omega
  · intro x
    refine ⟨by simpa using hval none x, ?_⟩
    intro i j
    rw [hval (some (i, j)) x]
    simp only [Option.elim_some, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨h1, h2⟩, h3⟩
      exact ⟨a, h1, h3, h2⟩
    · rintro ⟨a, h1, h3, h2⟩
      exact ⟨a, ⟨h1, h2⟩, h3⟩

theorem zero_lower {n w : ℕ} (F : Finset (Fin 2 → Fin n)) (C : Circuit)
    (hC : PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n + 2) C ∧ C.output < 2 * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C ≤ 0 ∧
      ∃ tap : Fin 2 → Fin n → Fin (2 * n + 2 + C.size), ∀ x : Fin 2 → Finset (Fin n),
        (C.eval (inp 2 n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        ∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          (V.Nonempty ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
          ∀ i j, ((C.wires (inp 2 n x)).getD (tap i j).val false = true ↔ ∃ a ∈ V, a i = j)) :
    ∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ w ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i := by
  obtain ⟨hfan, -, -, hnot, tap, hrep⟩ := hC
  have hnot0 : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ = 0 := Nat.le_zero.mp hnot
  have hops : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have h1 := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · have := nc_pos C.gates g hg h
      omega
  obtain ⟨V, h1, h2, h3⟩ := mono_cover F C.gates hops (fun i j => (tap i j).val) (fun x => by
    obtain ⟨-, V, hVB, hVc, hne, ht⟩ := hrep x
    refine ⟨V, fun a ha => ⟨(Finset.mem_filter.mp (hVB ha)).1, (Finset.mem_filter.mp (hVB ha)).2⟩, hVc,
      ?_, ht⟩
    rintro ⟨a, h1, h2⟩
    exact hne.mpr ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩) (fun _ => Finset.univ)
  exact ⟨V, fun a ha => (h1 a ha).1, h2, fun a ha i => h3 a ha (fun _ => Finset.mem_univ _) i⟩

theorem zero_upper {n q w : ℕ} (hqw : q ≤ w) (F : Finset (Fin 2 → Fin n))
    (hfit : ∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ q ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) :
    ∃ C : Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n + 2) C ∧ C.output < 2 * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C ≤ 0 ∧
      ∃ tap : Fin 2 → Fin n → Fin (2 * n + 2 + C.size), ∀ x : Fin 2 → Finset (Fin n),
        (C.eval (inp 2 n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        ∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          (V.Nonempty ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
          ∀ i j, ((C.wires (inp 2 n x)).getD (tap i j).val false = true ↔ ∃ a ∈ V, a i = j) := by
  obtain ⟨V0, hV0, hc0, hcov0⟩ := hfit
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap, hval⟩ := construct0 F
  have hops := OK_ops _ gs hok
  refine ⟨⟨gs, out⟩, ?_, ?_, hout, Nat.le_of_eq hnc, ⟨fun i j => ⟨tap i j, htap i j⟩, ?_⟩⟩
  · intro g hg
    refine ⟨?_, (hops g hg).2⟩
    rcases (hops g hg).1 with h | h | h <;> simp [h]
  · intro j hj i hi
    have hj' : j < gs.length := hj
    have e : PEqualNP.MetaComplexity.NestedCover.gateAt ⟨gs, out⟩ j = gs[j] := by
      show gs.getD j _ = gs[j]
      rw [List.getD_eq_getElem _ _ hj']
    rw [e] at hi
    exact (hok j hj').2.2 i hi
  · intro x
    obtain ⟨ho, ht⟩ := hval x
    have hbox : (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty ↔ ∃ a ∈ F, ∀ i, a i ∈ x i := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
      · rintro ⟨a, h1, h2⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine ⟨?_, ?_⟩
    · rw [hbox]
      exact ho
    · obtain ⟨V, hVB, hVc, hVcov⟩ := cover_sub (Nat.le_refl 2) (F.filter (fun a => ∀ i, a i ∈ x i)) V0 x
        (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun t ht' hx => Finset.mem_filter.mpr ⟨hV0 ht', hx⟩)
        (fun b hb i => hcov0 b (Finset.mem_filter.mp hb).1 i)
      have hVw : V.card ≤ w := by
        have e21 : V0.card * (2 - 1) = V0.card := by simp
        rw [e21] at hVc
        omega
      refine ⟨V, hVB, hVw, ⟨fun h => h.mono hVB, ?_⟩, ?_⟩
      · rintro ⟨a, ha⟩
        obtain ⟨t, ht', -⟩ := hVcov a ha 0
        exact ⟨t, ht'⟩
      · intro i j
        show (W gs (inp 2 n x)).getD (tap i j) false = true ↔ _
        rw [ht i j]
        constructor
        · rintro ⟨a, h1, h2, rfl⟩
          exact hVcov a (Finset.mem_filter.mpr ⟨h1, h2⟩) i
        · rintro ⟨a, ha, rfl⟩
          have := Finset.mem_filter.mp (hVB ha)
          exact ⟨a, this.1, this.2, rfl⟩

def mk {n : ℕ} (a b : Fin n) : Fin 2 → Fin n := fun c => if c = 0 then a else b

theorem mk0 {n : ℕ} (a b : Fin n) : mk a b 0 = a := rfl

theorem mk1 {n : ℕ} (a b : Fin n) : mk a b 1 = b := rfl

theorem two (c : Fin 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

theorem ext2 {n : ℕ} (a b : Fin 2 → Fin n) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext c
  rcases two c with rfl | rfl
  · exact h0
  · exact h1

theorem mk_eta {n : ℕ} (a : Fin 2 → Fin n) : mk (a 0) (a 1) = a := ext2 _ _ rfl rfl

def Cert {n : ℕ} (F : Finset (Fin 2 → Fin n)) (w : ℕ) : Prop :=
  ∃ u : Fin 2 → Finset (Fin n),
    (∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
      ∀ a ∈ F.filter (fun a => ∀ i, a i ∈ u i), ∀ i, ∃ t ∈ V, t i = a i) ∧
    ∀ x : Fin 2 → Finset (Fin n),
      Disjoint (F.filter (fun a => ∀ i, a i ∈ u i)) (F.filter (fun a => ∀ i, a i ∈ x i)) →
      ∃ V : Finset (Fin 2 → Fin n), V ⊆ F.filter (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
        ∀ a ∈ F.filter (fun a => ∀ i, a i ∈ x i), ∀ i, ∃ t ∈ V, t i = a i

theorem Cert_intro {n : ℕ} (F : Finset (Fin 2 → Fin n)) (w : ℕ) (u : Fin 2 → Finset (Fin n))
    (V : Finset (Fin 2 → Fin n)) (hV : ∀ t ∈ V, t ∈ F ∧ ∀ i, t i ∈ u i) (hc : V.card ≤ w)
    (hcov : ∀ a ∈ F, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i)
    (hx : ∀ x : Fin 2 → Finset (Fin n), (∀ a ∈ F, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
      ∃ V' : Finset (Fin 2 → Fin n), (∀ t ∈ V', t ∈ F ∧ ∀ i, t i ∈ x i) ∧ V'.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V', t i = a i) : Cert F w := by
  refine ⟨u, ⟨V, fun t ht => Finset.mem_filter.mpr (hV t ht), hc,
    fun a ha i => hcov a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 i⟩, fun x hdis => ?_⟩
  obtain ⟨V', h1, h2, h3⟩ := hx x (fun a ha hau hax =>
    Finset.disjoint_left.mp hdis (Finset.mem_filter.mpr ⟨ha, hau⟩) (Finset.mem_filter.mpr ⟨ha, hax⟩))
  exact ⟨V', fun t ht => Finset.mem_filter.mpr (h1 t ht), h2,
    fun a ha i => h3 a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 i⟩

theorem lemA {n q : ℕ} (F C : Finset (Fin 2 → Fin n)) (hCF : C ⊆ F) (hCc : C.card ≤ q)
    (hcov : ∀ a ∈ F, ∀ i, ∃ t ∈ C, t i = a i)
    (hmin : ∀ w, (∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ w ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) →
      q ≤ w)
    (t1 t2 : Fin 2 → Fin n) (h1 : t1 ∈ C) (h2 : t2 ∈ C) (hne : t1 ≠ t2) (s : Fin 2) (hs : t1 s = t2 s) :
    Cert F (q - 1) := by
  classical
  obtain ⟨s', hall⟩ : ∃ s' : Fin 2, ∀ i : Fin 2, i = s ∨ i = s' := by
    rcases two s with rfl | rfl
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hcard1 : (C.erase t1).card = C.card - 1 := Finset.card_erase_of_mem h1
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨t1, h1⟩
  have h2e : t2 ∈ C.erase t1 := Finset.mem_erase.mpr ⟨fun h => hne h.symm, h2⟩
  have hpriv : ∀ t ∈ C, t s' = t1 s' → t = t1 := by
    intro t3 h3 e3
    by_contra hne3
    have := hmin (C.card - 1) ⟨C.erase t1, (Finset.erase_subset _ _).trans hCF, by rw [hcard1], by
      intro a ha i
      obtain ⟨t, ht, e⟩ := hcov a ha i
      by_cases htt : t = t1
      · rw [htt] at e
        rcases hall i with hi | hi
        · rw [hi] at e ⊢
          exact ⟨t2, h2e, by rw [← hs]; exact e⟩
        · rw [hi] at e ⊢
          exact ⟨t3, Finset.mem_erase.mpr ⟨hne3, h3⟩, by rw [e3]; exact e⟩
      · exact ⟨t, Finset.mem_erase.mpr ⟨htt, ht⟩, e⟩⟩
    omega
  refine Cert_intro F (q - 1) (fun c => if c = s' then Finset.univ.erase (t1 s') else Finset.univ)
    (C.erase t1) ?_ (by omega) ?_ ?_
  · intro t ht
    obtain ⟨htne, htC⟩ := Finset.mem_erase.mp ht
    refine ⟨hCF htC, fun i => ?_⟩
    by_cases hi : i = s'
    · rw [ite_eq_left hi, hi]
      exact Finset.mem_erase.mpr ⟨fun h => htne (hpriv t htC h), Finset.mem_univ _⟩
    · rw [ite_eq_right hi]
      exact Finset.mem_univ _
  · intro a ha hau i
    obtain ⟨t, ht, e⟩ := hcov a ha i
    by_cases htt : t = t1
    · rw [htt] at e
      rcases hall i with hi | hi
      · rw [hi] at e ⊢
        exact ⟨t2, h2e, by rw [← hs]; exact e⟩
      · exfalso
        rw [hi] at e
        have := hau s'
        rw [ite_eq_left rfl] at this
        exact (Finset.ne_of_mem_erase this) e.symm
    · exact ⟨t, Finset.mem_erase.mpr ⟨htt, ht⟩, e⟩
  · intro x hdis
    have hl : ∀ a ∈ F, (∀ i, a i ∈ x i) → a s' = t1 s' := by
      intro a ha hax
      by_contra hne'
      refine hdis a ha (fun i => ?_) hax
      by_cases hi : i = s'
      · rw [ite_eq_left hi, hi]
        exact Finset.mem_erase.mpr ⟨hne', Finset.mem_univ _⟩
      · rw [ite_eq_right hi]
        exact Finset.mem_univ _
    refine ⟨F.filter (fun a => ∀ i, a i ∈ x i),
      fun t ht => ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩, ?_,
      fun a ha hax i => ⟨a, Finset.mem_filter.mpr ⟨ha, hax⟩, rfl⟩⟩
    have hle : (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ ((C.erase t1).image (fun t => t s)).card := by
      apply Finset.card_le_card_of_injOn (fun a => a s)
      · intro a ha
        obtain ⟨haF, hax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        obtain ⟨t, ht, e⟩ := hcov a haF s
        apply Finset.mem_coe.mpr
        by_cases htt : t = t1
        · rw [htt] at e
          exact Finset.mem_image.mpr ⟨t2, h2e, by rw [← hs]; exact e⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨htt, ht⟩, e⟩
      · intro a ha a' ha' e
        obtain ⟨haF, hax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        obtain ⟨haF', hax'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha')
        funext i
        rcases hall i with hi | hi
        · rw [hi]
          exact e
        · rw [hi, hl a haF hax, hl a' haF' hax']
    have h3 := hle.trans Finset.card_image_le
    omega

theorem lemB {n q : ℕ} (F C : Finset (Fin 2 → Fin n)) (hCF : C ⊆ F) (hCc : C.card ≤ q)
    (hcov : ∀ a ∈ F, ∀ i, ∃ t ∈ C, t i = a i)
    (hmin : ∀ w, (∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ w ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) →
      q ≤ w)
    (i j : Fin 2 → Fin n) (hi : i ∈ C) (hj : j ∈ C) (hji : mk (j 0) (i 1) ∈ F)
    (hij : mk (i 0) (j 1) ∉ F) : Cert F (q - 1) := by
  classical
  by_cases hA : ∃ t1 ∈ C, ∃ t2 ∈ C, t1 ≠ t2 ∧ ∃ s : Fin 2, t1 s = t2 s
  · obtain ⟨t1, h1, t2, h2, hne, s, hs⟩ := hA
    exact lemA F C hCF hCc hcov hmin t1 t2 h1 h2 hne s hs
  have hM : ∀ t1 ∈ C, ∀ t2 ∈ C, ∀ s : Fin 2, t1 s = t2 s → t1 = t2 := by
    intro t1 h1 t2 h2 s hs
    by_contra hne
    exact hA ⟨t1, h1, t2, h2, hne, s, hs⟩
  have hne : i ≠ j := by
    intro h
    rw [← h, mk_eta] at hij
    exact hij (hCF hi)
  have hp : ∀ (c : Fin 2) (a : Fin 2 → Fin n), ∃ t : Fin 2 → Fin n, a ∈ F → (t ∈ C ∧ t c = a c) := by
    intro c a
    by_cases ha : a ∈ F
    · obtain ⟨t, ht, e⟩ := hcov a ha c
      exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose par hpar using hp
  have hi0 : j 0 ≠ i 0 := fun h => hne (hM i hi j hj 0 h.symm)
  have hi1 : i 1 ≠ j 1 := fun h => hne (hM i hi j hj 1 h)
  have hc1 : (C.erase i).card = C.card - 1 := Finset.card_erase_of_mem hi
  have hjm : j ∈ C.erase i := Finset.mem_erase.mpr ⟨fun h => hne h.symm, hj⟩
  have hc2 : ((C.erase i).erase j).card = (C.erase i).card - 1 := Finset.card_erase_of_mem hjm
  have hc3 : 1 ≤ (C.erase i).card := Finset.card_pos.mpr ⟨j, hjm⟩
  have hc4 : (C.erase j).card = C.card - 1 := Finset.card_erase_of_mem hj
  have hu : ∀ a : Fin 2 → Fin n, (∀ c, a c ∈ (fun c : Fin 2 =>
      if c = 0 then Finset.univ.erase (i 0) else Finset.univ.erase (j 1)) c) ↔ (a 0 ≠ i 0 ∧ a 1 ≠ j 1) := by
    intro a
    constructor
    · intro h
      exact ⟨Finset.ne_of_mem_erase (h 0), Finset.ne_of_mem_erase (h 1)⟩
    · rintro ⟨h0, h1⟩ c
      rcases two c with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩
      · exact Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩
  refine Cert_intro F (q - 1) (fun c => if c = 0 then Finset.univ.erase (i 0) else Finset.univ.erase (j 1))
    (insert (mk (j 0) (i 1)) ((C.erase i).erase j)) ?_ ?_ ?_ ?_
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨hji, (hu _).mpr ⟨hi0, hi1⟩⟩
    · obtain ⟨htj, ht'⟩ := Finset.mem_erase.mp ht
      obtain ⟨hti, htC⟩ := Finset.mem_erase.mp ht'
      exact ⟨hCF htC, (hu _).mpr ⟨fun h => hti (hM t htC i hi 0 h), fun h => htj (hM t htC j hj 1 h)⟩⟩
  · have := Finset.card_insert_le (mk (j 0) (i 1)) ((C.erase i).erase j)
    omega
  · intro a ha hau c
    obtain ⟨h0, h1⟩ := (hu a).mp hau
    obtain ⟨t, ht, e⟩ := hcov a ha c
    by_cases hti : t = i
    · rw [hti] at e
      rcases two c with rfl | rfl
      · exact absurd e.symm h0
      · exact ⟨mk (j 0) (i 1), Finset.mem_insert_self _ _, e⟩
    · by_cases htj : t = j
      · rw [htj] at e
        rcases two c with rfl | rfl
        · exact ⟨mk (j 0) (i 1), Finset.mem_insert_self _ _, e⟩
        · exact absurd e.symm h1
      · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨htj, Finset.mem_erase.mpr ⟨hti, ht⟩⟩), e⟩
  · intro x hdis
    have hdis' : ∀ a ∈ F, a 0 ≠ i 0 → a 1 ≠ j 1 → ¬ ∀ c, a c ∈ x c :=
      fun a ha h0 h1 => hdis a ha ((hu a).mpr ⟨h0, h1⟩)
    have hx01 : ∀ a ∈ F, (∀ c, a c ∈ x c) → a 0 ≠ i 0 → a 1 = j 1 := by
      intro a ha hax h0
      by_contra h1
      exact hdis' a ha h0 h1 hax
    refine ⟨F.filter (fun a => ∀ c, a c ∈ x c),
      fun t ht => ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩, ?_,
      fun a ha hax c => ⟨a, Finset.mem_filter.mpr ⟨ha, hax⟩, rfl⟩⟩
    obtain ⟨phi, hphi⟩ : ∃ phi : (Fin 2 → Fin n) → (Fin 2 → Fin n),
        ∀ a, phi a = if a 0 = i 0 then par 1 a else par 0 a := ⟨_, fun _ => rfl⟩
    have hnj : ∀ a ∈ F, a 0 = i 0 → a 1 ≠ j 1 := by
      intro a ha h0 h1
      rw [← h0, ← h1, mk_eta] at hij
      exact hij ha
    have hmix : ∀ a ∈ F, (∀ c, a c ∈ x c) → ∀ a' ∈ F, (∀ c, a' c ∈ x c) → a 0 = i 0 → a' 0 ≠ i 0 →
        par 1 a ≠ par 0 a' := by
      intro a ha hax a' ha' hax' h0 h0' e
      have ht1 := hpar 1 a ha
      have ht0 := hpar 0 a' ha'
      refine hdis' (par 1 a) (hCF ht1.1) ?_ ?_ (fun c => ?_)
      · rw [e, ht0.2]
        exact h0'
      · rw [ht1.2]
        exact hnj a ha h0
      · rcases two c with rfl | rfl
        · rw [e, ht0.2]
          exact hax' 0
        · rw [ht1.2]
          exact hax 1
    have hinj : ∀ a ∈ F, (∀ c, a c ∈ x c) → ∀ a' ∈ F, (∀ c, a' c ∈ x c) → phi a = phi a' → a = a' := by
      intro a ha hax a' ha' hax' e
      rw [hphi, hphi] at e
      by_cases h0 : a 0 = i 0
      · by_cases h0' : a' 0 = i 0
        · rw [ite_eq_left h0, ite_eq_left h0'] at e
          refine ext2 a a' (h0.trans h0'.symm) ?_
          rw [← (hpar 1 a ha).2, ← (hpar 1 a' ha').2, e]
        · rw [ite_eq_left h0, ite_eq_right h0'] at e
          exact absurd e (hmix a ha hax a' ha' hax' h0 h0')
      · by_cases h0' : a' 0 = i 0
        · rw [ite_eq_right h0, ite_eq_left h0'] at e
          exact absurd e.symm (hmix a' ha' hax' a ha hax h0' h0)
        · rw [ite_eq_right h0, ite_eq_right h0'] at e
          refine ext2 a a' ?_ ((hx01 a ha hax h0).trans (hx01 a' ha' hax' h0').symm)
          rw [← (hpar 0 a ha).2, ← (hpar 0 a' ha').2, e]
    have hmapC : ∀ a ∈ F, phi a ∈ C := by
      intro a ha
      rw [hphi]
      split_ifs
      · exact (hpar 1 a ha).1
      · exact (hpar 0 a ha).1
    have hinjOn : Set.InjOn phi (F.filter (fun a => ∀ c, a c ∈ x c) : Finset (Fin 2 → Fin n)) := by
      intro a ha a' ha' e
      obtain ⟨haF, hax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨haF', hax'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha')
      exact hinj a haF hax a' haF' hax' e
    by_cases hI : ∃ a ∈ F, (∀ c, a c ∈ x c) ∧ phi a = i
    · have hJ : ∀ a' ∈ F, (∀ c, a' c ∈ x c) → phi a' ≠ j := by
        intro a' ha' hax' e'
        obtain ⟨a, ha, hax, e⟩ := hI
        rw [hphi] at e e'
        have hi1x : i 1 ∈ x 1 := by
          by_cases h0 : a 0 = i 0
          · rw [ite_eq_left h0] at e
            have := (hpar 1 a ha).2
            rw [e] at this
            rw [this]
            exact hax 1
          · rw [ite_eq_right h0] at e
            have := (hpar 0 a ha).2
            rw [e] at this
            exact absurd this.symm h0
        have hj0x : j 0 ∈ x 0 := by
          by_cases h0 : a' 0 = i 0
          · rw [ite_eq_left h0] at e'
            have := (hpar 1 a' ha').2
            rw [e'] at this
            exact absurd this.symm (hnj a' ha' h0)
          · rw [ite_eq_right h0] at e'
            have := (hpar 0 a' ha').2
            rw [e'] at this
            rw [this]
            exact hax' 0
        refine hdis' (mk (j 0) (i 1)) hji hi0 hi1 (fun c => ?_)
        rcases two c with rfl | rfl
        · exact hj0x
        · exact hi1x
      have hle : (F.filter (fun a => ∀ c, a c ∈ x c)).card ≤ (C.erase j).card := by
        apply Finset.card_le_card_of_injOn phi ?_ hinjOn
        intro a ha
        obtain ⟨haF, hax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hJ a haF hax, hmapC a haF⟩)
      omega
    · have hle : (F.filter (fun a => ∀ c, a c ∈ x c)).card ≤ (C.erase i).card := by
        apply Finset.card_le_card_of_injOn phi ?_ hinjOn
        intro a ha
        obtain ⟨haF, hax⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun e => hI ⟨a, haF, hax, e⟩, hmapC a haF⟩)
      omega

theorem lemC {n q : ℕ} (F C : Finset (Fin 2 → Fin n)) (hCF : C ⊆ F) (hCc : C.card ≤ q)
    (hcov : ∀ a ∈ F, ∀ i, ∃ t ∈ C, t i = a i)
    (p r : Fin 2 → Fin n) (hp : p ∈ C) (hr : r ∈ C) (hpr : mk (p 0) (r 1) ∉ F)
    (hsym : ∀ i ∈ C, ∀ j ∈ C, mk (i 0) (j 1) ∈ F → mk (j 0) (i 1) ∈ F)
    (htr : ∀ a ∈ C, ∀ k ∈ C, ∀ c ∈ C, mk (a 0) (k 1) ∈ F → mk (k 0) (c 1) ∈ F → mk (a 0) (c 1) ∈ F) :
    Cert F (q - 1) := by
  classical
  have hpF : ∀ (c : Fin 2) (a : Fin 2 → Fin n), ∃ t : Fin 2 → Fin n, a ∈ F → (t ∈ C ∧ t c = a c) := by
    intro c a
    by_cases ha : a ∈ F
    · obtain ⟨t, ht, e⟩ := hcov a ha c
      exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨a, fun h => absurd h ha⟩
  choose par hpar using hpF
  have hpp : mk (p 0) (p 1) ∈ F := by
    rw [mk_eta]
    exact hCF hp
  have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hu : ∀ a : Fin 2 → Fin n, (∀ c, a c ∈ (fun c : Fin 2 =>
      if c = 0 then Finset.univ.filter (fun v => mk v (p 1) ∈ F)
      else Finset.univ.filter (fun v => mk (p 0) v ∈ F)) c) ↔
        (mk (a 0) (p 1) ∈ F ∧ mk (p 0) (a 1) ∈ F) := by
    intro a
    constructor
    · intro h
      exact ⟨(Finset.mem_filter.mp (h 0)).2, (Finset.mem_filter.mp (h 1)).2⟩
    · rintro ⟨h0, h1⟩ c
      rcases two c with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  refine Cert_intro F (q - 1) (fun c => if c = 0 then Finset.univ.filter (fun v => mk v (p 1) ∈ F)
    else Finset.univ.filter (fun v => mk (p 0) v ∈ F)) (C.filter (fun t => mk (p 0) (t 1) ∈ F)) ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htC, hpt⟩ := Finset.mem_filter.mp ht
    exact ⟨hCF htC, (hu t).mpr ⟨hsym p hp t htC hpt, hpt⟩⟩
  · have hsub : C.filter (fun t => mk (p 0) (t 1) ∈ F) ⊆ C.erase r := by
      intro t ht
      obtain ⟨htC, hpt⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_erase.mpr ⟨?_, htC⟩
      intro h
      rw [h] at hpt
      exact hpr hpt
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hr] at h1
    omega
  · intro a ha hau c
    obtain ⟨h0, h1⟩ := (hu a).mp hau
    obtain ⟨t, ht, e⟩ := hcov a ha c
    refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, e⟩
    rcases two c with rfl | rfl
    · exact hsym t ht p hp (by rw [e]; exact h0)
    · rw [e]
      exact h1
  · intro x hdis
    have hcovx : ∀ b ∈ F.filter (fun a => ∀ c, a c ∈ x c), ∀ c,
        ∃ t ∈ C.filter (fun t => mk (p 0) (t 1) ∉ F), t c = b c := by
      intro b hb c
      obtain ⟨hbF, hbx⟩ := Finset.mem_filter.mp hb
      have ht0 := hpar 0 b hbF
      have ht1 := hpar 1 b hbF
      have hcr : mk ((par 0 b) 0) ((par 1 b) 1) ∈ F := by
        rw [ht0.2, ht1.2, mk_eta]
        exact hbF
      have key : mk (p 0) ((par 0 b) 1) ∈ F → mk (p 0) ((par 1 b) 1) ∈ F → False := by
        intro k0 k1
        refine hdis b hbF ((hu b).mpr ⟨?_, ?_⟩) hbx
        · have := hsym p hp _ ht0.1 k0
          rw [ht0.2] at this
          exact this
        · rw [ht1.2] at k1
          exact k1
      have hno0 : mk (p 0) ((par 0 b) 1) ∉ F := fun k0 => key k0 (htr p hp _ ht0.1 _ ht1.1 k0 hcr)
      have hno1 : mk (p 0) ((par 1 b) 1) ∉ F := by
        intro k1
        have s1 := hsym p hp _ ht1.1 k1
        have s2 := htr _ ht0.1 _ ht1.1 p hp hcr s1
        exact key (hsym _ ht0.1 p hp s2) k1
      rcases two c with rfl | rfl
      · exact ⟨par 0 b, Finset.mem_filter.mpr ⟨ht0.1, hno0⟩, ht0.2⟩
      · exact ⟨par 1 b, Finset.mem_filter.mpr ⟨ht1.1, hno1⟩, ht1.2⟩
    obtain ⟨V, hVB, hVc, hVcov⟩ := cover_sub (Nat.le_refl 2) (F.filter (fun a => ∀ c, a c ∈ x c))
      (C.filter (fun t => mk (p 0) (t 1) ∉ F)) x (fun b hb => (Finset.mem_filter.mp hb).2)
      (fun t ht hxt => Finset.mem_filter.mpr ⟨hCF (Finset.mem_filter.mp ht).1, hxt⟩) hcovx
    refine ⟨V, fun t ht => ⟨(Finset.mem_filter.mp (hVB ht)).1, (Finset.mem_filter.mp (hVB ht)).2⟩, ?_,
      fun a ha hax c => hVcov a (Finset.mem_filter.mpr ⟨ha, hax⟩) c⟩
    have hsub : C.filter (fun t => mk (p 0) (t 1) ∉ F) ⊆ C.erase p := by
      intro t ht
      obtain ⟨htC, hpt⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_erase.mpr ⟨?_, htC⟩
      intro h
      rw [h] at hpt
      exact hpt hpp
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp] at h1
    have e21 : (C.filter (fun t => mk (p 0) (t 1) ∉ F)).card * (2 - 1) =
        (C.filter (fun t => mk (p 0) (t 1) ∉ F)).card := by simp
    rw [e21] at hVc
    omega

theorem forward {n q : ℕ} (F : Finset (Fin 2 → Fin n))
    (hfit : ∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ q ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i)
    (hmin : ∀ w, (∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ w ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) →
      q ≤ w)
    (hns : ¬ ((F.image (fun a => a 0)).card = (F.image (fun a => a 1)).card ∧
      ∀ a : Fin 2 → Fin n, a 0 ∈ F.image (fun a => a 0) → a 1 ∈ F.image (fun a => a 1) → a ∈ F)) :
    Cert F (q - 1) := by
  classical
  obtain ⟨C, hCF, hCc, hcov⟩ := hfit
  by_cases hB : ∃ i ∈ C, ∃ j ∈ C, mk (j 0) (i 1) ∈ F ∧ mk (i 0) (j 1) ∉ F
  · obtain ⟨i, hi, j, hj, h1, h2⟩ := hB
    exact lemB F C hCF hCc hcov hmin i j hi hj h1 h2
  have hsym : ∀ i ∈ C, ∀ j ∈ C, mk (i 0) (j 1) ∈ F → mk (j 0) (i 1) ∈ F := by
    intro i hi j hj h
    by_contra hc
    exact hB ⟨j, hj, i, hi, h, hc⟩
  by_cases hA : ∃ t1 ∈ C, ∃ t2 ∈ C, t1 ≠ t2 ∧ ∃ s : Fin 2, t1 s = t2 s
  · obtain ⟨t1, h1, t2, h2, hne, s, hs⟩ := hA
    exact lemA F C hCF hCc hcov hmin t1 t2 h1 h2 hne s hs
  have hM : ∀ t1 ∈ C, ∀ t2 ∈ C, ∀ s : Fin 2, t1 s = t2 s → t1 = t2 := by
    intro t1 h1 t2 h2 s hs
    by_contra hne
    exact hA ⟨t1, h1, t2, h2, hne, s, hs⟩
  by_cases hT : ∃ a ∈ C, ∃ k ∈ C, ∃ c ∈ C, mk (a 0) (k 1) ∈ F ∧ mk (k 0) (c 1) ∈ F ∧ mk (a 0) (c 1) ∉ F
  · obtain ⟨a, ha, k, hk, c, hc, h1, h2, h3⟩ := hT
    have hak : a ≠ k := by
      intro h
      rw [h] at h3
      exact h3 h2
    have hkc : k ≠ c := by
      intro h
      rw [h] at h1
      exact h3 h1
    have hac : a ≠ c := by
      intro h
      rw [← h, mk_eta] at h3
      exact h3 (hCF ha)
    have hka : mk (k 0) (a 1) ∈ F := hsym a ha k hk h1
    have hkm : k ∈ C.erase a := Finset.mem_erase.mpr ⟨fun h => hak h.symm, hk⟩
    have hc1 : (C.erase a).card = C.card - 1 := Finset.card_erase_of_mem ha
    have hc2 : ((C.erase a).erase k).card = (C.erase a).card - 1 := Finset.card_erase_of_mem hkm
    have hc3 : 1 ≤ (C.erase a).card := Finset.card_pos.mpr ⟨k, hkm⟩
    have hc4 : 1 ≤ C.card := Finset.card_pos.mpr ⟨a, ha⟩
    refine lemB F (insert (mk (a 0) (k 1)) (insert (mk (k 0) (a 1)) ((C.erase a).erase k))) ?_ ?_ ?_ hmin
      (mk (a 0) (k 1)) c (Finset.mem_insert_self _ _) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h1
      · rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hka
        · exact hCF (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
    · have e1 := Finset.card_insert_le (mk (a 0) (k 1)) (insert (mk (k 0) (a 1)) ((C.erase a).erase k))
      have e2 := Finset.card_insert_le (mk (k 0) (a 1)) ((C.erase a).erase k)
      omega
    · intro b hb i
      obtain ⟨t, ht, e⟩ := hcov b hb i
      by_cases hta : t = a
      · rw [hta] at e
        rcases two i with rfl | rfl
        · exact ⟨mk (a 0) (k 1), Finset.mem_insert_self _ _, e⟩
        · exact ⟨mk (k 0) (a 1), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), e⟩
      · by_cases htk : t = k
        · rw [htk] at e
          rcases two i with rfl | rfl
          · exact ⟨mk (k 0) (a 1), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), e⟩
          · exact ⟨mk (a 0) (k 1), Finset.mem_insert_self _ _, e⟩
        · exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨htk, Finset.mem_erase.mpr ⟨hta, ht⟩⟩)), e⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h => hkc h.symm, Finset.mem_erase.mpr ⟨fun h => hac h.symm, hc⟩⟩))
    · show mk (c 0) (k 1) ∈ F
      exact hsym k hk c hc h2
    · show mk (a 0) (c 1) ∉ F
      exact h3
  · have htr : ∀ a ∈ C, ∀ k ∈ C, ∀ c ∈ C, mk (a 0) (k 1) ∈ F → mk (k 0) (c 1) ∈ F →
        mk (a 0) (c 1) ∈ F := by
      intro a ha k hk c hc h1 h2
      by_contra h3
      exact hT ⟨a, ha, k, hk, c, hc, h1, h2, h3⟩
    have hside : ∀ s : Fin 2, F.image (fun a => a s) = C.image (fun a => a s) := by
      intro s
      ext v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨t, ht, e⟩ := hcov a ha s
        exact ⟨t, ht, e⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, hCF ht, rfl⟩
    have hcardS : ∀ s : Fin 2, (F.image (fun a => a s)).card = C.card := by
      intro s
      rw [hside s]
      exact Finset.card_image_of_injOn (fun t1 h1 t2 h2 e => hM t1 h1 t2 h2 s e)
    have hnc : ¬ ∀ a : Fin 2 → Fin n, a 0 ∈ F.image (fun a => a 0) → a 1 ∈ F.image (fun a => a 1) →
        a ∈ F := fun h => hns ⟨by rw [hcardS 0, hcardS 1], h⟩
    obtain ⟨a, ha⟩ := not_forall.mp hnc
    have ha0 : a 0 ∈ F.image (fun a => a 0) := by
      by_contra h
      exact ha (fun h' => absurd h' h)
    have ha1 : a 1 ∈ F.image (fun a => a 1) := by
      by_contra h
      exact ha (fun _ h' => absurd h' h)
    have haF : a ∉ F := fun h => ha (fun _ _ => h)
    rw [hside 0] at ha0
    rw [hside 1] at ha1
    obtain ⟨p, hp, ep⟩ := Finset.mem_image.mp ha0
    obtain ⟨r, hr, er⟩ := Finset.mem_image.mp ha1
    have ep' : p 0 = a 0 := ep
    have er' : r 1 = a 1 := er
    exact lemC F C hCF hCc hcov p r hp hr (by rw [ep', er', mk_eta]; exact haF) hsym htr

theorem square_blocks {n q w : ℕ} (F : Finset (Fin 2 → Fin n))
    (hmin : ∀ w, (∃ V : Finset (Fin 2 → Fin n), V ⊆ F ∧ V.card ≤ w ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ V, t i = a i) →
      q ≤ w)
    (hsq : (F.image (fun a => a 0)).card = (F.image (fun a => a 1)).card ∧
      ∀ a : Fin 2 → Fin n, a 0 ∈ F.image (fun a => a 0) → a 1 ∈ F.image (fun a => a 1) → a ∈ F)
    (hw : w < q)
    (hcert : ∃ u : Fin 2 → Finset (Fin n),
      (∃ V : Finset (Fin 2 → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ u i) ∧ V.card ≤ w ∧
        ∀ a ∈ F, (∀ i, a i ∈ u i) → ∀ i, ∃ t ∈ V, t i = a i) ∧
      ∀ x : Fin 2 → Finset (Fin n), (∀ a ∈ F, (∀ i, a i ∈ u i) → ¬ ∀ i, a i ∈ x i) →
        ∃ V : Finset (Fin 2 → Fin n), (∀ a ∈ V, a ∈ F ∧ ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          ∀ a ∈ F, (∀ i, a i ∈ x i) → ∀ i, ∃ t ∈ V, t i = a i) : False := by
  classical
  obtain ⟨hce, hcomp⟩ := hsq
  have hqm : q ≤ (F.image (fun a => a 0)).card := by
    apply hmin
    obtain ⟨e⟩ : Nonempty ((F.image (fun a => a 0)) ≃ (F.image (fun a => a 1))) :=
      ⟨Finset.equivOfCardEq hce⟩
    refine ⟨(F.image (fun a => a 0)).attach.image (fun v => mk v.1 (e v).1), ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
      exact hcomp (mk v.1 (e v).1) v.2 (e v).2
    · exact Finset.card_image_le.trans (by rw [Finset.card_attach])
    · intro a ha c
      rcases two c with rfl | rfl
      · have h0 : a 0 ∈ F.image (fun a => a 0) := Finset.mem_image_of_mem _ ha
        exact ⟨mk (a 0) (e ⟨a 0, h0⟩).1, Finset.mem_image.mpr ⟨⟨a 0, h0⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · have h1 : a 1 ∈ F.image (fun a => a 1) := Finset.mem_image_of_mem _ ha
        refine ⟨mk (e.symm ⟨a 1, h1⟩).1 (a 1), Finset.mem_image.mpr ⟨e.symm ⟨a 1, h1⟩,
          Finset.mem_attach _ _, ?_⟩, rfl⟩
        rw [Equiv.apply_symm_apply]
  obtain ⟨u, ⟨V, hV, hVc, hVcov⟩, hx⟩ := hcert
  by_cases hbu : ∃ a0 ∈ F, ∀ i, a0 i ∈ u i
  · obtain ⟨a0, ha0, ha0u⟩ := hbu
    by_cases hS1 : ∀ b ∈ F.image (fun a => a 1), b ∈ u 1
    · have hle : (F.image (fun a => a 1)).card ≤ V.card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun t : Fin 2 → Fin n => t 1))
        intro b hb
        have hbF : mk (a0 0) b ∈ F := hcomp (mk (a0 0) b) (Finset.mem_image.mpr ⟨a0, ha0, rfl⟩) hb
        obtain ⟨t, ht, e⟩ := hVcov (mk (a0 0) b) hbF (fun c => by
          rcases two c with rfl | rfl
          · exact ha0u 0
          · exact hS1 b hb) 1
        exact Finset.mem_image.mpr ⟨t, ht, e⟩
      omega
    · obtain ⟨b, hb⟩ := not_forall.mp hS1
      have hb1 : b ∈ F.image (fun a => a 1) := by
        by_contra h
        exact hb (fun h' => absurd h' h)
      have hb2 : b ∉ u 1 := fun h => hb (fun _ => h)
      obtain ⟨V', hV', hVc', hVcov'⟩ := hx (fun c => if c = 0 then Finset.univ else {b}) (by
        intro a _ hau hax
        have e : a 1 = b := Finset.mem_singleton.mp (hax 1)
        exact hb2 (e ▸ hau 1))
      have hle : (F.image (fun a => a 0)).card ≤ V'.card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun t : Fin 2 → Fin n => t 0))
        intro a0' ha0'
        have hF' : mk a0' b ∈ F := hcomp (mk a0' b) ha0' hb1
        obtain ⟨t, ht, e⟩ := hVcov' (mk a0' b) hF' (fun c => by
          rcases two c with rfl | rfl
          · exact Finset.mem_univ _
          · exact Finset.mem_singleton_self _) 0
        exact Finset.mem_image.mpr ⟨t, ht, e⟩
      omega
  · obtain ⟨V', hV', hVc', hVcov'⟩ := hx (fun _ => Finset.univ) (fun a ha hau _ => hbu ⟨a, ha, hau⟩)
    have := hmin w ⟨V', fun t ht => (hV' t ht).1, hVc',
      fun a ha i => hVcov' a ha (fun _ => Finset.mem_univ _) i⟩
    omega

end PEqualNP.Outside.L_meta_60945

theorem PEqualNP.Outside.L_meta_60945 :
∀ (n q : Nat) (F : Finset (Fin 2 → Fin n)),
  let D := Fin 2 → Fin n
  let M := Fin 2 → Finset (Fin n)
  let box := fun (x : M) => F.filter (fun a => ∀ i, a i ∈ x i)
  let fits := fun (w : Nat) => ∃ W : Finset D,
    W ⊆ F ∧ W.card ≤ w ∧ ∀ a ∈ F, ∀ i, ∃ t ∈ W, t i = a i
  let side := fun (i : Fin 2) => F.image (fun a => a i)
  let square := (side 0).card = (side 1).card ∧
    ∀ a : D, a 0 ∈ side 0 → a 1 ∈ side 1 → a ∈ F
  let b := 2*n+2
  let works := fun (r w : Nat) (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ r ∧
    ∃ tap : Fin 2 → Fin n → Fin (b+C.size), ∀ x : M,
      let z := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      (C.eval z = true ↔ (box x).Nonempty) ∧ ∃ W : Finset D,
        W ⊆ box x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (box x).Nonempty) ∧
        ∀ i j, ((C.wires z).getD (tap i j).val false = true ↔ ∃ a ∈ W, a i = j)
  fits q → (∀ w, fits w → q ≤ w) →
    (∀ w, (∃ C, works 0 w C) ↔ q ≤ w) ∧
    ((∃ w C, w < q ∧ works 1 w C) ↔ ¬square) ∧
    (¬square → ∃ C, works 1 (q-1) C ∧ C.size ≤ 8*(F.card+1)) := by
  intro n q F
  dsimp only
  intro hfit hmin
  have hsave : ¬ ((F.image (fun a => a 0)).card = (F.image (fun a => a 1)).card ∧
      ∀ a : Fin 2 → Fin n, a 0 ∈ F.image (fun a => a 0) → a 1 ∈ F.image (fun a => a 1) → a ∈ F) →
      1 ≤ q ∧ PEqualNP.Outside.L_meta_60945.Cert F (q - 1) := by
    intro hns
    refine ⟨?_, PEqualNP.Outside.L_meta_60945.forward F hfit hmin hns⟩
    by_contra h0
    apply hns
    obtain ⟨V, hVF, hVc, hVcov⟩ := hfit
    have hVe : V = ∅ := Finset.card_eq_zero.mp (by omega)
    have hFe : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro a ha
      obtain ⟨t, ht, -⟩ := hVcov a ha 0
      rw [hVe] at ht
      exact absurd ht (by simp)
    subst hFe
    simp
  refine ⟨fun w => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨C, hC⟩
    exact hmin w (PEqualNP.Outside.L_meta_60945.zero_lower F C hC)
  · intro hqw
    exact PEqualNP.Outside.L_meta_60945.zero_upper hqw F hfit
  · rintro ⟨w, C, hw, hfan, -, -, hnc, tap, hrep⟩ hsq
    refine PEqualNP.Outside.L_meta_60945.square_blocks F hmin hsq hw
      (PEqualNP.Outside.L_meta_60945.lower F C hfan hnc (fun i j => (tap i j).val) (fun x => ?_))
    obtain ⟨-, V, hVB, hVc, hne, ht⟩ := hrep x
    refine ⟨V, fun a ha => ⟨(Finset.mem_filter.mp (hVB ha)).1, (Finset.mem_filter.mp (hVB ha)).2⟩, hVc,
      ?_, ht⟩
    rintro ⟨a, h1, h2⟩
    exact hne.mpr ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
  · intro hns
    obtain ⟨hq, u, hu, hx⟩ := hsave hns
    obtain ⟨C, hC, -⟩ := PEqualNP.Outside.L_meta_60945.upper F u hu hx
    exact ⟨q - 1, C, by omega, hC⟩
  · intro hns
    obtain ⟨-, u, hu, hx⟩ := hsave hns
    exact PEqualNP.Outside.L_meta_60945.upper F u hu hx
