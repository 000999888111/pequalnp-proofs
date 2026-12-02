import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60946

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

def Sem (k n : ℕ) (gs : List Gate) (w : ℕ) (f : (Fin k → Finset (Fin n)) → Prop) : Prop :=
  w < k * n + 2 + gs.length ∧ ∀ x, ((W gs (inp k n x)).getD w false = true ↔ f x)

theorem Sem_mono {k n : ℕ} {gs : List Gate} {w : ℕ} {f : (Fin k → Finset (Fin n)) → Prop}
    (h : Sem k n gs w f) (ext : List Gate) : Sem k n (gs ++ ext) w f := by
  refine ⟨by rw [List.length_append]; have := h.1; omega, fun x => ?_⟩
  rw [W_stable gs ext _ _ (by rw [inp_len]; exact h.1)]
  exact h.2 x

theorem Sem_iff {k n : ℕ} {gs : List Gate} {w : ℕ} {f f' : (Fin k → Finset (Fin n)) → Prop}
    (h : Sem k n gs w f) (hf : ∀ x, f x ↔ f' x) : Sem k n gs w f' :=
  ⟨h.1, fun x => (h.2 x).trans (hf x)⟩

theorem Sem_in {k n : ℕ} (gs : List Gate) (c : Fin k) (v : Fin n) :
    Sem k n gs (c.val * n + v.val) (fun x => v ∈ x c) := by
  refine ⟨by have := idx_lt c v; omega, fun x => ?_⟩
  rw [W_input gs _ _ (by rw [inp_len]; have := idx_lt c v; omega), inp_lab]
  exact decide_eq_true_iff

theorem Sem_false {k n : ℕ} (gs : List Gate) : Sem k n gs (k * n) (fun _ => False) := by
  refine ⟨by omega, fun x => ?_⟩
  rw [W_input gs _ _ (by rw [inp_len]; omega), inp_false]
  simp

theorem Sem_true {k n : ℕ} (gs : List Gate) : Sem k n gs (k * n + 1) (fun _ => True) := by
  refine ⟨by omega, fun x => ?_⟩
  rw [W_input gs _ _ (by rw [inp_len]; omega), inp_true]
  simp

theorem semAnd {k n : ℕ} {ι : Type} [DecidableEq ι]
    (L : ι → List (ℕ × ((Fin k → Finset (Fin n)) → Prop))) (T : Finset ι) (gs : List Gate) (c0 : ℕ)
    (f0 : (Fin k → Finset (Fin n)) → Prop) (hok : OK (k * n + 2) gs) (h0 : Sem k n gs c0 f0)
    (hL : ∀ a ∈ T, ∀ p ∈ L a, Sem k n gs p.1 p.2) :
    ∃ (ext : List Gate) (wire : ι → ℕ), OK (k * n + 2) (gs ++ ext) ∧
      ext.length = ∑ a ∈ T, (L a).length ∧ (∀ g ∈ ext, g.op = GateOp.and) ∧
      ∀ a ∈ T, Sem k n (gs ++ ext) (wire a) (fun x => f0 x ∧ ∀ p ∈ L a, p.2 x) := by
  obtain ⟨ext, wire, hok', hlen, hop, hw⟩ := multi (k * n + 2) GateOp.and (Or.inl rfl)
    (fun a => (L a).map Prod.fst) T gs c0 hok h0.1 (by
      intro a ha t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact (hL a ha p hp).1)
  refine ⟨ext, wire, hok', by simpa using hlen, hop, fun a ha => ⟨by rw [List.length_append]; have := (hw a ha).1; omega, fun x => ?_⟩⟩
  rw [(hw a ha).2 _ (inp_len k n x), and_eval]
  constructor
  · intro h
    refine ⟨(h0.2 x).mp (h _ (List.mem_map.mpr ⟨c0, List.mem_cons_self, rfl⟩)), fun p hp => ?_⟩
    exact ((hL a ha p hp).2 x).mp (h _ (List.mem_map.mpr ⟨p.1,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩))
  · rintro ⟨h1, h2⟩ b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (h0.2 x).mpr h1
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact ((hL a ha p hp).2 x).mpr (h2 p hp)

theorem semOr {k n : ℕ} {ι : Type} [DecidableEq ι]
    (L : ι → List (ℕ × ((Fin k → Finset (Fin n)) → Prop))) (T : Finset ι) (gs : List Gate) (c0 : ℕ)
    (f0 : (Fin k → Finset (Fin n)) → Prop) (hok : OK (k * n + 2) gs) (h0 : Sem k n gs c0 f0)
    (hL : ∀ a ∈ T, ∀ p ∈ L a, Sem k n gs p.1 p.2) :
    ∃ (ext : List Gate) (wire : ι → ℕ), OK (k * n + 2) (gs ++ ext) ∧
      ext.length = ∑ a ∈ T, (L a).length ∧ (∀ g ∈ ext, g.op = GateOp.or) ∧
      ∀ a ∈ T, Sem k n (gs ++ ext) (wire a) (fun x => f0 x ∨ ∃ p ∈ L a, p.2 x) := by
  obtain ⟨ext, wire, hok', hlen, hop, hw⟩ := multi (k * n + 2) GateOp.or (Or.inr rfl)
    (fun a => (L a).map Prod.fst) T gs c0 hok h0.1 (by
      intro a ha t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact (hL a ha p hp).1)
  refine ⟨ext, wire, hok', by simpa using hlen, hop, fun a ha => ⟨by rw [List.length_append]; have := (hw a ha).1; omega, fun x => ?_⟩⟩
  rw [(hw a ha).2 _ (inp_len k n x), or_eval]
  constructor
  · rintro ⟨b, hb, hbt⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Or.inl ((h0.2 x).mp hbt)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact Or.inr ⟨p, hp, ((hL a ha p hp).2 x).mp hbt⟩
  · rintro (h1 | ⟨p, hp, h2⟩)
    · exact ⟨_, List.mem_map.mpr ⟨c0, List.mem_cons_self, rfl⟩, (h0.2 x).mpr h1⟩
    · exact ⟨_, List.mem_map.mpr ⟨p.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩,
        ((hL a ha p hp).2 x).mpr h2⟩

theorem semNot {k n : ℕ} (gs : List Gate) (w : ℕ) (f : (Fin k → Finset (Fin n)) → Prop)
    (hok : OK (k * n + 2) gs) (h : Sem k n gs w f) :
    OK (k * n + 2) (gs ++ [Gate.mk GateOp.not [w, w]]) ∧
      Sem k n (gs ++ [Gate.mk GateOp.not [w, w]]) (k * n + 2 + gs.length) (fun x => ¬ f x) := by
  refine ⟨OK_snoc _ _ GateOp.not (Or.inr (Or.inr rfl)) w w hok h.1 h.1, ?_, fun x => ?_⟩
  · rw [List.length_append, List.length_singleton]
    omega
  · have htop := top_val gs (Gate.mk GateOp.not [w, w]) (inp k n x)
    rw [inp_len] at htop
    rw [htop]
    show (GateOp.not.eval ([w, w].map fun i => (W gs (inp k n x)).getD i false) = true) ↔ ¬ f x
    rw [← h.2 x]
    simp [GateOp.eval]

def oth (c : Fin 2) : Fin 2 := if c = 0 then 1 else 0

def Oc {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (i : Fin d) (c : Fin 2)
    (x : Fin 2 → Finset (Fin n)) : Prop := ∃ v ∈ P i c, v ∈ x c

def OUc {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (u : Fin 2 → Finset (Fin n)) (i : Fin d) (c : Fin 2)
    (x : Fin 2 → Finset (Fin n)) : Prop := ∃ v ∈ P i c ∩ u c, v ∈ x c

def NG {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (u : Fin 2 → Finset (Fin n))
    (x : Fin 2 → Finset (Fin n)) : Prop := ¬ ∃ j, OUc P u j 0 x ∧ OUc P u j 1 x

theorem construct_lin {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (u : Fin 2 → Finset (Fin n))
    (ci : Fin 2 → Fin n → Option (Fin d)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : Fin 2 → Fin n → ℕ), OK (2 * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ ≤ 1 ∧
      gs.length ≤ 2 * (∑ ic : Fin d × Fin 2, (P ic.1 ic.2).card) + 12 * d + 4 * n + 1 ∧
      Sem 2 n gs out (fun x => ∃ i, Oc P i 0 x ∧ Oc P i 1 x) ∧
      ∀ c v, Sem 2 n gs (tap c v) (fun x => ∃ i, ci c v = some i ∧ v ∈ x c ∧
        ((NG P u x ∧ Oc P i (oth c) x) ∨ (v ∈ u c ∧ OUc P u i (oth c) x))) := by
  classical
  obtain ⟨e1, wo, hok1, hl1, hop1, h1⟩ := semOr (k := 2) (n := n)
    (fun ic : Fin d × Fin 2 => (P ic.1 ic.2).toList.map
      (fun v => (ic.2.val * n + v.val, fun x : Fin 2 → Finset (Fin n) => v ∈ x ic.2)))
    Finset.univ [] (2 * n) (fun _ => False) (OK_nil _) (Sem_false []) (by
      intro a _ p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      exact Sem_in [] a.2 v)
  simp only [List.nil_append] at hok1 h1
  have ho : ∀ i c, Sem 2 n e1 (wo (i, c)) (Oc P i c) := fun i c =>
    Sem_iff (h1 (i, c) (Finset.mem_univ _)) (fun x => by
      constructor
      · rintro (h | ⟨p, hp, hx⟩)
        · exact absurd h id
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
          exact ⟨v, Finset.mem_toList.mp hv, hx⟩
      · rintro ⟨v, hv, hx⟩
        exact Or.inr ⟨_, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, hx⟩)
  obtain ⟨e2, wou, hok2, hl2, hop2, h2⟩ := semOr (k := 2) (n := n)
    (fun ic : Fin d × Fin 2 => (P ic.1 ic.2 ∩ u ic.2).toList.map
      (fun v => (ic.2.val * n + v.val, fun x : Fin 2 → Finset (Fin n) => v ∈ x ic.2)))
    Finset.univ e1 (2 * n) (fun _ => False) hok1 (Sem_false e1) (by
      intro a _ p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      exact Sem_in e1 a.2 v)
  have hou : ∀ i c, Sem 2 n (e1 ++ e2) (wou (i, c)) (OUc P u i c) := fun i c =>
    Sem_iff (h2 (i, c) (Finset.mem_univ _)) (fun x => by
      constructor
      · rintro (h | ⟨p, hp, hx⟩)
        · exact absurd h id
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
          exact ⟨v, Finset.mem_toList.mp hv, hx⟩
      · rintro ⟨v, hv, hx⟩
        exact Or.inr ⟨_, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr hv, rfl⟩, hx⟩)
  obtain ⟨e3, wl, hok3, hl3, hop3, h3⟩ := semAnd (k := 2) (n := n)
    (fun i : Fin d => [(wou (i, 0), OUc P u i 0), (wou (i, 1), OUc P u i 1)])
    Finset.univ (e1 ++ e2) (2 * n + 1) (fun _ => True) hok2 (Sem_true _) (by
      intro i _ p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hou i 0
      · exact hou i 1)
  have hlu : ∀ i, Sem 2 n (e1 ++ e2 ++ e3) (wl i) (fun x => OUc P u i 0 x ∧ OUc P u i 1 x) := fun i =>
    Sem_iff (h3 i (Finset.mem_univ _)) (fun x => by simp)
  obtain ⟨e4, wg, hok4, hl4, hop4, h4⟩ := semOr (k := 2) (n := n)
    (fun _ : Unit => (Finset.univ : Finset (Fin d)).toList.map
      (fun i => (wl i, fun x : Fin 2 → Finset (Fin n) => OUc P u i 0 x ∧ OUc P u i 1 x)))
    Finset.univ (e1 ++ e2 ++ e3) (2 * n) (fun _ => False) hok3 (Sem_false _) (by
      intro a _ p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact hlu i)
  have hg : Sem 2 n (e1 ++ e2 ++ e3 ++ e4) (wg ()) (fun x => ∃ j, OUc P u j 0 x ∧ OUc P u j 1 x) :=
    Sem_iff (h4 () (Finset.mem_univ _)) (fun x => by
      constructor
      · rintro (h | ⟨p, hp, hx⟩)
        · exact absurd h id
        · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
          exact ⟨i, hx⟩
      · rintro ⟨i, hx⟩
        exact Or.inr ⟨_, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, hx⟩)
  obtain ⟨hok5, hn⟩ := semNot _ _ _ hok4 hg
  have hn' : Sem 2 n (e1 ++ e2 ++ e3 ++ e4 ++ [Gate.mk GateOp.not [wg (), wg ()]])
      (2 * n + 2 + (e1 ++ e2 ++ e3 ++ e4).length) (NG P u) := hn
  obtain ⟨e6, wm, hok6, hl6, hop6, h6⟩ := semAnd (k := 2) (n := n)
    (fun ic : Fin d × Fin 2 => [(wo ic, Oc P ic.1 ic.2)])
    Finset.univ _ _ (NG P u) hok5 hn' (by
      intro ic _ p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact Sem_mono (Sem_mono (Sem_mono (Sem_mono (ho ic.1 ic.2) e2) e3) e4) _)
  have hm : ∀ i c, Sem 2 n (e1 ++ e2 ++ e3 ++ e4 ++ [Gate.mk GateOp.not [wg (), wg ()]] ++ e6) (wm (i, c))
      (fun x => NG P u x ∧ Oc P i c x) := fun i c =>
    Sem_iff (h6 (i, c) (Finset.mem_univ _)) (fun x => by simp)
  obtain ⟨e7, ws, hok7, hl7, hop7, h7⟩ := semOr (k := 2) (n := n)
    (fun ic : Fin d × Fin 2 => [(wm ic, fun x : Fin 2 → Finset (Fin n) => NG P u x ∧ Oc P ic.1 ic.2 x),
      (wou ic, OUc P u ic.1 ic.2)])
    Finset.univ _ (2 * n) (fun _ => False) hok6 (Sem_false _) (by
      intro ic _ p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hm ic.1 ic.2
      · exact Sem_mono (Sem_mono (Sem_mono (Sem_mono (hou ic.1 ic.2) e3) e4) _) e6)
  have hs : ∀ i c, Sem 2 n (e1 ++ e2 ++ e3 ++ e4 ++ [Gate.mk GateOp.not [wg (), wg ()]] ++ e6 ++ e7)
      (ws (i, c)) (fun x => (NG P u x ∧ Oc P i c x) ∨ OUc P u i c x) := fun i c =>
    Sem_iff (h7 (i, c) (Finset.mem_univ _)) (fun x => by simp)
  obtain ⟨e8, wt, hok8, hl8, hop8, h8⟩ := semAnd (k := 2) (n := n)
    (fun cv : Fin 2 × Fin n => (ci cv.1 cv.2).elim [(2 * n, fun _ => False)]
      (fun i => [(cv.1.val * n + cv.2.val, fun x : Fin 2 → Finset (Fin n) => cv.2 ∈ x cv.1),
        if cv.2 ∈ u cv.1 then
          (ws (i, oth cv.1), fun x => (NG P u x ∧ Oc P i (oth cv.1) x) ∨ OUc P u i (oth cv.1) x)
        else (wm (i, oth cv.1), fun x => NG P u x ∧ Oc P i (oth cv.1) x)]))
    Finset.univ _ (2 * n + 1) (fun _ => True) hok7 (Sem_true _) (by
      intro cv _ p hp
      cases hci : ci cv.1 cv.2 with
      | none =>
        rw [hci] at hp
        simp only [Option.elim_none, List.mem_singleton] at hp
        subst hp
        exact Sem_false _
      | some i =>
        rw [hci] at hp
        simp only [Option.elim_some, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact Sem_in _ _ _
        · split_ifs
          · exact hs i (oth cv.1)
          · exact Sem_mono (hm i (oth cv.1)) e7)
  have ht : ∀ c v, Sem 2 n
      (e1 ++ e2 ++ e3 ++ e4 ++ [Gate.mk GateOp.not [wg (), wg ()]] ++ e6 ++ e7 ++ e8) (wt (c, v))
      (fun x => ∃ i, ci c v = some i ∧ v ∈ x c ∧
        ((NG P u x ∧ Oc P i (oth c) x) ∨ (v ∈ u c ∧ OUc P u i (oth c) x))) := fun c v =>
    Sem_iff (h8 (c, v) (Finset.mem_univ _)) (fun x => by
      cases hci : ci c v with
      | none => simp
      | some i =>
        by_cases hv : v ∈ u c
        · simp only [Option.elim_some, hv, ite_true, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, true_and, Option.some.injEq, exists_eq_left']
        · simp only [Option.elim_some, hv, ite_false, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, true_and, Option.some.injEq, exists_eq_left', false_and])
  obtain ⟨e9, wv, hok9, hl9, hop9, h9⟩ := semAnd (k := 2) (n := n)
    (fun i : Fin d => [(wo (i, 0), Oc P i 0), (wo (i, 1), Oc P i 1)])
    Finset.univ _ (2 * n + 1) (fun _ => True) hok8 (Sem_true _) (by
      intro i _ p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact Sem_mono (Sem_mono (Sem_mono (Sem_mono (Sem_mono (Sem_mono (Sem_mono (ho i 0) e2) e3) e4) _)
          e6) e7) e8
      · exact Sem_mono (Sem_mono (Sem_mono (Sem_mono (Sem_mono (Sem_mono (Sem_mono (ho i 1) e2) e3) e4) _)
          e6) e7) e8)
  have hlv : ∀ i, Sem 2 n
      (e1 ++ e2 ++ e3 ++ e4 ++ [Gate.mk GateOp.not [wg (), wg ()]] ++ e6 ++ e7 ++ e8 ++ e9) (wv i)
      (fun x => Oc P i 0 x ∧ Oc P i 1 x) := fun i =>
    Sem_iff (h9 i (Finset.mem_univ _)) (fun x => by simp)
  obtain ⟨e10, wout, hok10, hl10, hop10, h10⟩ := semOr (k := 2) (n := n)
    (fun _ : Unit => (Finset.univ : Finset (Fin d)).toList.map
      (fun i => (wv i, fun x : Fin 2 → Finset (Fin n) => Oc P i 0 x ∧ Oc P i 1 x)))
    Finset.univ _ (2 * n) (fun _ => False) hok9 (Sem_false _) (by
      intro a _ p hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact hlv i)
  refine ⟨_, wout (), fun c v => wt (c, v), hok10, ?_, ?_, ?_, fun c v => Sem_mono (Sem_mono (ht c v) e9) e10⟩
  · rw [ncApp _ e10 _ 0 0, ncApp _ e9 _ 0 0, ncApp _ e8 _ 0 0, ncApp _ e7 _ 0 0, ncApp _ e6 _ 0 0,
      ncApp _ [Gate.mk GateOp.not [wg (), wg ()]] _ 0 0, ncApp _ e4 _ 0 0, ncApp _ e3 _ 0 0,
      ncApp e1 e2 _ 0 0,
      nc_zero e1 0 (fun g hg => Or.inr (hop1 g hg)), nc_zero e2 0 (fun g hg => Or.inr (hop2 g hg)),
      nc_zero e3 0 (fun g hg => Or.inl (hop3 g hg)), nc_zero e4 0 (fun g hg => Or.inr (hop4 g hg)),
      nc_zero e6 0 (fun g hg => Or.inl (hop6 g hg)), nc_zero e7 0 (fun g hg => Or.inr (hop7 g hg)),
      nc_zero e8 0 (fun g hg => Or.inl (hop8 g hg)), nc_zero e9 0 (fun g hg => Or.inl (hop9 g hg)),
      nc_zero e10 0 (fun g hg => Or.inr (hop10 g hg)), ncOneNot _ 0 rfl]
  · have L1 : e1.length = ∑ ic : Fin d × Fin 2, (P ic.1 ic.2).card := by
      rw [hl1]
      simp
    have L2 : e2.length ≤ ∑ ic : Fin d × Fin 2, (P ic.1 ic.2).card := by
      rw [hl2]
      refine Finset.sum_le_sum (fun ic _ => ?_)
      rw [List.length_map, Finset.length_toList]
      exact Finset.card_le_card Finset.inter_subset_left
    have L3 : e3.length = 2 * d := by
      rw [hl3]
      simp [Nat.mul_comm]
    have L4 : e4.length = d := by
      rw [hl4]
      simp
    have L6 : e6.length = 2 * d := by
      rw [hl6]
      simp [Nat.mul_comm]
    have L7 : e7.length = 4 * d := by
      rw [hl7]
      simp
      omega
    have L8 : e8.length ≤ 4 * n := by
      rw [hl8]
      have hb : ∀ cv ∈ (Finset.univ : Finset (Fin 2 × Fin n)),
          ((ci cv.1 cv.2).elim [(2 * n, fun _ : Fin 2 → Finset (Fin n) => False)]
            (fun i => [(cv.1.val * n + cv.2.val, fun x : Fin 2 → Finset (Fin n) => cv.2 ∈ x cv.1),
              if cv.2 ∈ u cv.1 then
                (ws (i, oth cv.1), fun x => (NG P u x ∧ Oc P i (oth cv.1) x) ∨ OUc P u i (oth cv.1) x)
              else (wm (i, oth cv.1), fun x => NG P u x ∧ Oc P i (oth cv.1) x)])).length ≤ 2 := by
        intro cv _
        cases ci cv.1 cv.2 <;> simp
      have := Finset.sum_le_card_nsmul _ _ 2 hb
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at this
      omega
    have L9 : e9.length = 2 * d := by
      rw [hl9]
      simp [Nat.mul_comm]
    have L10 : e10.length = d := by
      rw [hl10]
      simp
    simp only [List.length_append, List.length_singleton]
    omega
  · exact Sem_iff (h10 () (Finset.mem_univ _)) (fun x => by
      constructor
      · rintro (h | ⟨p, hp, hx⟩)
        · exact absurd h id
        · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
          exact ⟨i, hx⟩
      · rintro ⟨i, hx⟩
        exact Or.inr ⟨_, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, hx⟩)

theorem two (c : Fin 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

def mk {n : ℕ} (a b : Fin n) : Fin 2 → Fin n := fun c => if c = 0 then a else b

theorem ext2 {n : ℕ} (a b : Fin 2 → Fin n) (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  funext c
  rcases two c with rfl | rfl
  · exact h0
  · exact h1

def cc {n : ℕ} (P : Fin 2 → Finset (Fin n)) (y : Fin 2 → Finset (Fin n)) : ℕ :=
  if (y 0 ∩ P 0).Nonempty ∧ (y 1 ∩ P 1).Nonempty then max (y 0 ∩ P 0).card (y 1 ∩ P 1).card else 0

theorem cc_sg {n : ℕ} (P y : Fin 2 → Finset (Fin n)) (s g : Fin 2) (hne : s ≠ g) :
    cc P y = if (y s ∩ P s).Nonempty ∧ (y g ∩ P g).Nonempty then max (y s ∩ P s).card (y g ∩ P g).card
      else 0 := by
  rcases two s with rfl | rfl <;> rcases two g with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · unfold cc
    by_cases h : (y 0 ∩ P 0).Nonempty ∧ (y 1 ∩ P 1).Nonempty
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, max_comm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩)]
  · exact absurd rfl hne

theorem coverK' {n : ℕ} (P : Fin 2 → Finset (Fin n)) (s g : Fin 2) (hsg : ∀ c, c = s ∨ c = g) (hne : s ≠ g)
    (hle : (P s).card ≤ (P g).card) (hs : (P s).Nonempty) :
    ∃ V : Finset (Fin 2 → Fin n), (∀ t ∈ V, ∀ c, t c ∈ P c) ∧ V.card ≤ (P g).card ∧
      ∀ c, ∀ v ∈ P c, ∃ t ∈ V, t c = v := by
  classical
  obtain ⟨R', hR', hcard⟩ := Finset.exists_subset_card_eq hle
  obtain ⟨e⟩ : Nonempty ((P s) ≃ R') := ⟨Finset.equivOfCardEq hcard.symm⟩
  obtain ⟨p0, hp0⟩ := hs
  obtain ⟨h, hh⟩ : ∃ h : Fin n → Fin n, (∀ b, h b ∈ P s) ∧ ∀ v (hv : v ∈ P s), h (e ⟨v, hv⟩).1 = v := by
    refine ⟨fun b => if hb : b ∈ R' then (e.symm ⟨b, hb⟩).1 else p0, fun b => ?_, fun v hv => ?_⟩
    · show (if hb : b ∈ R' then (e.symm ⟨b, hb⟩).1 else p0) ∈ P s
      split_ifs
      · exact (e.symm _).2
      · exact hp0
    · show (if hb : (e ⟨v, hv⟩).1 ∈ R' then (e.symm ⟨(e ⟨v, hv⟩).1, hb⟩).1 else p0) = v
      rw [dite_eq_left (e ⟨v, hv⟩).2]
      simp
  refine ⟨(P g).image (fun b => fun c => if c = g then b else h b), ?_, Finset.card_image_le, ?_⟩
  · intro t ht c
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    dsimp only
    rcases hsg c with rfl | rfl
    · rw [ite_eq_right hne]
      exact hh.1 b
    · rw [ite_eq_left rfl]
      exact hb
  · intro c v hv
    rcases hsg c with rfl | rfl
    · refine ⟨_, Finset.mem_image.mpr ⟨(e ⟨v, hv⟩).1, hR' (e ⟨v, hv⟩).2, rfl⟩, ?_⟩
      rw [ite_eq_right hne]
      exact hh.2 v hv
    · refine ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩, ?_⟩
      rw [ite_eq_left rfl]

theorem coverK {n : ℕ} (P : Fin 2 → Finset (Fin n)) (h0 : (P 0).Nonempty) (h1 : (P 1).Nonempty) :
    ∃ V : Finset (Fin 2 → Fin n), (∀ t ∈ V, ∀ c, t c ∈ P c) ∧ V.card ≤ max (P 0).card (P 1).card ∧
      ∀ c, ∀ v ∈ P c, ∃ t ∈ V, t c = v := by
  rcases Nat.le_total (P 0).card (P 1).card with h | h
  · obtain ⟨V, a1, a2, a3⟩ := coverK' P 0 1 two (by decide) h h0
    exact ⟨V, a1, a2.trans (le_max_right _ _), a3⟩
  · obtain ⟨V, a1, a2, a3⟩ := coverK' P 1 0 (fun c => (two c).symm) (by decide) h h1
    exact ⟨V, a1, a2.trans (le_max_left _ _), a3⟩

theorem UB {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (y : Fin 2 → Finset (Fin n)) :
    ∃ V : Finset (Fin 2 → Fin n), (∀ t ∈ V, (∃ i, ∀ c, t c ∈ P i c) ∧ ∀ c, t c ∈ y c) ∧
      V.card ≤ ∑ i, cc (P i) y ∧
      ∀ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) → (∀ c, a c ∈ y c) → ∀ c, ∃ t ∈ V, t c = a c := by
  classical
  have hi : ∀ i : Fin d, ∃ V : Finset (Fin 2 → Fin n), (∀ t ∈ V, ∀ c, t c ∈ y c ∩ P i c) ∧
      V.card ≤ cc (P i) y ∧
      (((y 0 ∩ P i 0).Nonempty ∧ (y 1 ∩ P i 1).Nonempty) → ∀ c, ∀ v ∈ y c ∩ P i c, ∃ t ∈ V, t c = v) := by
    intro i
    by_cases hl : (y 0 ∩ P i 0).Nonempty ∧ (y 1 ∩ P i 1).Nonempty
    · obtain ⟨V, a1, a2, a3⟩ := coverK (fun c => y c ∩ P i c) hl.1 hl.2
      refine ⟨V, a1, ?_, fun _ => a3⟩
      unfold cc
      rw [ite_eq_left hl]
      exact a2
    · exact ⟨∅, by simp, by simp, fun h => absurd h hl⟩
  choose Vi hVi using hi
  refine ⟨Finset.univ.biUnion Vi, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, -, hti⟩ := Finset.mem_biUnion.mp ht
    exact ⟨⟨i, fun c => (Finset.mem_inter.mp ((hVi i).1 t hti c)).2⟩,
      fun c => (Finset.mem_inter.mp ((hVi i).1 t hti c)).1⟩
  · exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => (hVi i).2.1))
  · rintro a ⟨i, hai⟩ hay c
    obtain ⟨t, ht, e⟩ := (hVi i).2.2
      ⟨⟨a 0, Finset.mem_inter.mpr ⟨hay 0, hai 0⟩⟩, ⟨a 1, Finset.mem_inter.mpr ⟨hay 1, hai 1⟩⟩⟩ c (a c)
      (Finset.mem_inter.mpr ⟨hay c, hai c⟩)
    exact ⟨t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩, e⟩

theorem LB {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n))
    (hdis : ∀ i j, i ≠ j → ∀ c, Disjoint (P i c) (P j c)) (y : Fin 2 → Finset (Fin n))
    (V : Finset (Fin 2 → Fin n)) (hV : ∀ t ∈ V, ∃ i, ∀ c, t c ∈ P i c)
    (hcov : ∀ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) → (∀ c, a c ∈ y c) → ∀ c, ∃ t ∈ V, t c = a c) :
    ∑ i, cc (P i) y ≤ V.card := by
  classical
  have huniq : ∀ (t : Fin 2 → Fin n) (i : Fin d) (c : Fin 2), t ∈ V → t c ∈ P i c → t 0 ∈ P i 0 := by
    intro t i c ht htc
    obtain ⟨j, hj⟩ := hV t ht
    by_cases hij : i = j
    · rw [hij]
      exact hj 0
    · exact absurd (Finset.mem_inter.mpr ⟨htc, hj c⟩) (by
        rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j hij c)]
        simp)
  have hterm : ∀ i : Fin d, cc (P i) y ≤ (V.filter (fun t => t 0 ∈ P i 0)).card := by
    intro i
    unfold cc
    split_ifs with hl
    · obtain ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩⟩ := hl
      apply max_le
      · refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun t : Fin 2 → Fin n => t 0))
        intro v hv
        obtain ⟨t, ht, e⟩ := hcov (mk v v1) ⟨i, fun c => by
          rcases two c with rfl | rfl
          · exact (Finset.mem_inter.mp hv).2
          · exact (Finset.mem_inter.mp hv1).2⟩ (fun c => by
          rcases two c with rfl | rfl
          · exact (Finset.mem_inter.mp hv).1
          · exact (Finset.mem_inter.mp hv1).1) 0
        have e' : t 0 = v := e
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, by
          rw [e']
          exact (Finset.mem_inter.mp hv).2⟩, e'⟩
      · refine (Finset.card_le_card ?_).trans (Finset.card_image_le (f := fun t : Fin 2 → Fin n => t 1))
        intro v hv
        obtain ⟨t, ht, e⟩ := hcov (mk v0 v) ⟨i, fun c => by
          rcases two c with rfl | rfl
          · exact (Finset.mem_inter.mp hv0).2
          · exact (Finset.mem_inter.mp hv).2⟩ (fun c => by
          rcases two c with rfl | rfl
          · exact (Finset.mem_inter.mp hv0).1
          · exact (Finset.mem_inter.mp hv).1) 1
        have e' : t 1 = v := e
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, huniq t i 1 ht (by
          rw [e']
          exact (Finset.mem_inter.mp hv).2)⟩, e'⟩
    · exact Nat.zero_le _
  refine (Finset.sum_le_sum (fun i _ => hterm i)).trans ?_
  rw [← Finset.card_biUnion (fun i _ j _ hij => by
    show Disjoint (V.filter (fun t => t 0 ∈ P i 0)) (V.filter (fun t => t 0 ∈ P j 0))
    rw [Finset.disjoint_left]
    intro t hti htj
    exact absurd (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hti).2, (Finset.mem_filter.mp htj).2⟩) (by
      rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j hij 0)]
      simp))]
  refine Finset.card_le_card ?_
  intro t ht
  obtain ⟨i, -, hti⟩ := Finset.mem_biUnion.mp ht
  exact (Finset.mem_filter.mp hti).1

theorem sg_exists {n : ℕ} (P : Fin 2 → Finset (Fin n)) : ∃ s g : Fin 2, s ≠ g ∧ (∀ c, c = s ∨ c = g) ∧
    (P s).card = min (P 0).card (P 1).card ∧ (P g).card = max (P 0).card (P 1).card := by
  rcases Nat.le_total (P 0).card (P 1).card with h | h
  · exact ⟨0, 1, by decide, two, (min_eq_left h).symm, (max_eq_right h).symm⟩
  · exact ⟨1, 0, by decide, fun c => (two c).symm, (min_eq_right h).symm, (max_eq_left h).symm⟩

theorem inter_family {n d : ℕ} (P X : Fin d → Fin 2 → Finset (Fin n))
    (hdis : ∀ i j, i ≠ j → ∀ c, Disjoint (P i c) (P j c)) (hXP : ∀ i c, X i c ⊆ P i c) (i : Fin d) (c : Fin 2) :
    (Finset.univ.biUnion (fun j => X j c)) ∩ P i c = X i c := by
  ext v
  rw [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j, -, hj⟩, hi⟩
    by_cases hij : i = j
    · rw [hij]
      exact hj
    · exact absurd (Finset.mem_inter.mpr ⟨hi, hXP j c hj⟩) (by
        rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j hij c)]
        simp)
  · intro h
    exact ⟨⟨i, Finset.mem_univ _, h⟩, hXP i c h⟩

theorem split_of_cert {n d w : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (hPne : ∀ i c, (P i c).Nonempty)
    (hdis : ∀ i j, i ≠ j → ∀ c, Disjoint (P i c) (P j c)) (u : Fin 2 → Finset (Fin n))
    (hu : ∃ V : Finset (Fin 2 → Fin n), (∀ a ∈ V, (∃ i, ∀ c, a c ∈ P i c) ∧ ∀ c, a c ∈ u c) ∧ V.card ≤ w ∧
      ∀ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) → (∀ c, a c ∈ u c) → ∀ c, ∃ t ∈ V, t c = a c)
    (hx : ∀ x : Fin 2 → Finset (Fin n),
      (∀ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) → (∀ c, a c ∈ u c) → ¬ ∀ c, a c ∈ x c) →
      ∃ V : Finset (Fin 2 → Fin n), (∀ a ∈ V, (∃ i, ∀ c, a c ∈ P i c) ∧ ∀ c, a c ∈ x c) ∧ V.card ≤ w ∧
        ∀ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) → (∀ c, a c ∈ x c) → ∀ c, ∃ t ∈ V, t c = a c) :
    ∃ t : Fin d → ℕ, (∀ i, t i ≤ max (P i 0).card (P i 1).card) ∧
      ∑ i, (if t i = 0 then 0 else max (min (P i 0).card (P i 1).card) (t i)) ≤ w ∧
      ∑ i, (if max (P i 0).card (P i 1).card - t i = 0 then 0
        else max (min (P i 0).card (P i 1).card) (max (P i 0).card (P i 1).card - t i)) ≤ w := by
  classical
  choose s g hsg using (fun i => sg_exists (P i))
  obtain ⟨t, htdef⟩ : ∃ t : Fin d → ℕ, ∀ i, t i =
      if P i (s i) ⊆ u (s i) then (u (g i) ∩ P i (g i)).card else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : Fin d → Fin 2 → Finset (Fin n), ∀ i c, X i c =
      if c = s i then (if P i (s i) ⊆ u (s i) then P i (s i) else P i (s i) \ u (s i))
      else (if P i (s i) ⊆ u (s i) then P i (g i) \ u (g i) else P i (g i)) := ⟨_, fun _ _ => rfl⟩
  have hXs : ∀ i, X i (s i) = if P i (s i) ⊆ u (s i) then P i (s i) else P i (s i) \ u (s i) := by
    intro i
    rw [hXdef, ite_eq_left rfl]
  have hXg : ∀ i, X i (g i) = if P i (s i) ⊆ u (s i) then P i (g i) \ u (g i) else P i (g i) := by
    intro i
    rw [hXdef, ite_eq_right (fun h => (hsg i).1 h.symm)]
  have hXP : ∀ i c, X i c ⊆ P i c := by
    intro i c
    rcases (hsg i).2.1 c with rfl | rfl
    · rw [hXs]
      split_ifs
      · exact Finset.Subset.refl _
      · exact Finset.sdiff_subset
    · rw [hXg]
      split_ifs
      · exact Finset.sdiff_subset
      · exact Finset.Subset.refl _
  have hxP := inter_family P X hdis hXP
  have hgpos : ∀ i, 1 ≤ (P i (g i)).card := fun i => Finset.card_pos.mpr (hPne i (g i))
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    rw [htdef, ← (hsg i).2.2.2]
    split_ifs
    · exact Finset.card_le_card Finset.inter_subset_right
    · exact Nat.zero_le _
  · obtain ⟨V, hV1, hVc, hVcov⟩ := hu
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans ((LB P hdis u V (fun a ha => (hV1 a ha).1) hVcov).trans hVc)
    rw [cc_sg (P i) u (s i) (g i) (hsg i).1, htdef, ← (hsg i).2.2.1]
    by_cases hsub : P i (s i) ⊆ u (s i)
    · rw [ite_eq_left hsub]
      by_cases hr : (u (g i) ∩ P i (g i)).card = 0
      · rw [ite_eq_left hr]
        exact Nat.zero_le _
      · rw [ite_eq_right hr, Finset.inter_eq_right.mpr hsub,
          ite_eq_left ⟨hPne i (s i), Finset.card_pos.mp (Nat.pos_of_ne_zero hr)⟩]
    · rw [ite_eq_right hsub, ite_eq_left rfl]
      exact Nat.zero_le _
  · obtain ⟨V, hV1, hVc, hVcov⟩ := hx (fun c => Finset.univ.biUnion (fun i => X i c)) (by
      rintro a ⟨j, haj⟩ hau hax
      have h1 : a (s j) ∈ X j (s j) := by
        rw [← hxP j (s j)]
        exact Finset.mem_inter.mpr ⟨hax (s j), haj (s j)⟩
      have h2 : a (g j) ∈ X j (g j) := by
        rw [← hxP j (g j)]
        exact Finset.mem_inter.mpr ⟨hax (g j), haj (g j)⟩
      rw [hXs] at h1
      rw [hXg] at h2
      by_cases hsub : P j (s j) ⊆ u (s j)
      · rw [ite_eq_left hsub] at h2
        exact (Finset.mem_sdiff.mp h2).2 (hau (g j))
      · rw [ite_eq_right hsub] at h1
        exact (Finset.mem_sdiff.mp h1).2 (hau (s j)))
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans ((LB P hdis _ V (fun a ha => (hV1 a ha).1) hVcov).trans hVc)
    rw [cc_sg (P i) _ (s i) (g i) (hsg i).1, hxP i (s i), hxP i (g i), hXs, hXg, htdef, ← (hsg i).2.2.1,
      ← (hsg i).2.2.2]
    by_cases hsub : P i (s i) ⊆ u (s i)
    · rw [ite_eq_left hsub, ite_eq_left hsub, ite_eq_left hsub]
      have hcard : (P i (g i) \ u (g i)).card = (P i (g i)).card - (u (g i) ∩ P i (g i)).card := by
        have := Finset.card_sdiff_add_card_inter (P i (g i)) (u (g i))
        rw [Finset.inter_comm] at this
        omega
      rw [← hcard]
      by_cases hq : (P i (g i) \ u (g i)).card = 0
      · rw [ite_eq_left hq]
        exact Nat.zero_le _
      · rw [ite_eq_right hq, ite_eq_left ⟨hPne i (s i), Finset.card_pos.mp (Nat.pos_of_ne_zero hq)⟩]
    · have hne1 : (P i (s i) \ u (s i)).Nonempty ∧ (P i (g i)).Nonempty :=
        ⟨Finset.sdiff_nonempty.mpr hsub, hPne i (g i)⟩
      have hg1 := hgpos i
      have hle : (P i (s i)).card ≤ (P i (g i)).card := by
        rw [(hsg i).2.2.1, (hsg i).2.2.2]
        exact min_le_max
      have hg0 : ¬ (P i (g i)).card = 0 := by omega
      rw [ite_eq_right hsub, ite_eq_right hsub, ite_eq_right hsub, Nat.sub_zero, ite_eq_left hne1,
        ite_eq_right hg0, max_eq_right hle]
      exact le_max_right _ _

theorem oth_ne (c : Fin 2) : oth c ≠ c := by
  revert c
  decide

theorem oth_or (c k : Fin 2) : k = c ∨ k = oth c := by
  revert c k
  decide

theorem sum_card_le {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n))
    (hdis : ∀ i j, i ≠ j → ∀ c, Disjoint (P i c) (P j c)) (c : Fin 2) : ∑ i : Fin d, (P i c).card ≤ n := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij => hdis i j hij c)]
  exact (Finset.card_le_univ _).trans (by simp)

theorem cc_le {n : ℕ} (P y : Fin 2 → Finset (Fin n)) (s g : Fin 2) (hne : s ≠ g) (a b : ℕ)
    (ha : (y s ∩ P s).card ≤ a) (hb : (y g ∩ P g).card ≤ b)
    (h0 : (y s ∩ P s).Nonempty → (y g ∩ P g).Nonempty → b ≠ 0) :
    cc P y ≤ if b = 0 then 0 else max a b := by
  rw [cc_sg P y s g hne]
  by_cases hl : (y s ∩ P s).Nonempty ∧ (y g ∩ P g).Nonempty
  · rw [ite_eq_left hl, ite_eq_right (h0 hl.1 hl.2)]
    exact max_le_max ha hb
  · rw [ite_eq_right hl]
    exact Nat.zero_le _

theorem works_of_split {n d w : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (hPne : ∀ i c, (P i c).Nonempty)
    (hdis : ∀ i j, i ≠ j → ∀ c, Disjoint (P i c) (P j c)) (t : Fin d → ℕ)
    (ht : ∀ i, t i ≤ max (P i 0).card (P i 1).card)
    (h1 : ∑ i, (if t i = 0 then 0 else max (min (P i 0).card (P i 1).card) (t i)) ≤ w)
    (h2 : ∑ i, (if max (P i 0).card (P i 1).card - t i = 0 then 0
        else max (min (P i 0).card (P i 1).card) (max (P i 0).card (P i 1).card - t i)) ≤ w) :
    ∃ (gs : List Gate) (out : ℕ) (tap : Fin 2 → Fin n → ℕ), OK (2 * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ ≤ 1 ∧ gs.length ≤ 20 * (n + 1) ∧
      out < 2 * n + 2 + gs.length ∧ (∀ c v, tap c v < 2 * n + 2 + gs.length) ∧
      ∀ x : Fin 2 → Finset (Fin n),
        ((W gs (inp 2 n x)).getD out false = true ↔
          ∃ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) ∧ ∀ c, a c ∈ x c) ∧
        ∃ V : Finset (Fin 2 → Fin n), (∀ a ∈ V, (∃ i, ∀ c, a c ∈ P i c) ∧ ∀ c, a c ∈ x c) ∧ V.card ≤ w ∧
          ((∃ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) ∧ ∀ c, a c ∈ x c) → V.Nonempty) ∧
          ∀ c v, ((W gs (inp 2 n x)).getD (tap c v) false = true ↔ ∃ a ∈ V, a c = v) := by
  classical
  choose s g hsg using (fun i => sg_exists (P i))
  have hTex : ∀ i, ∃ T : Finset (Fin n), T ⊆ P i (g i) ∧ T.card = t i := by
    intro i
    exact Finset.exists_subset_card_eq (by rw [(hsg i).2.2.2]; exact ht i)
  choose T hT using hTex
  obtain ⟨U, hUdef⟩ : ∃ U : Fin d → Fin 2 → Finset (Fin n), ∀ i c, U i c =
      if t i = 0 then ∅ else if c = s i then P i (s i) else T i := ⟨_, fun _ _ => rfl⟩
  have hUP : ∀ i c, U i c ⊆ P i c := by
    intro i c
    rw [hUdef]
    split_ifs with h0 h1
    · exact Finset.empty_subset _
    · rw [h1]
    · rcases (hsg i).2.1 c with h | h
      · exact absurd h h1
      · rw [h]
        exact (hT i).1
  obtain ⟨u, hudef⟩ : ∃ u : Fin 2 → Finset (Fin n), ∀ c, u c = Finset.univ.biUnion (fun i => U i c) :=
    ⟨_, fun _ => rfl⟩
  have huP : ∀ i c, P i c ∩ u c = U i c := by
    intro i c
    rw [hudef, Finset.inter_comm]
    exact inter_family P U hdis hUP i c
  have hci : ∀ (c : Fin 2) (v : Fin n), ∃ o : Option (Fin d), ∀ i, o = some i ↔ v ∈ P i c := by
    intro c v
    by_cases h : ∃ i, v ∈ P i c
    · obtain ⟨i, hi⟩ := h
      refine ⟨some i, fun j => ⟨fun e => ?_, fun hj => ?_⟩⟩
      · rw [← Option.some.inj e]
        exact hi
      · by_cases hij : i = j
        · rw [hij]
        · exact absurd (Finset.mem_inter.mpr ⟨hi, hj⟩) (by
            rw [Finset.disjoint_iff_inter_eq_empty.mp (hdis i j hij c)]
            simp)
    · exact ⟨none, fun i => ⟨fun e => by simp at e, fun hi => absurd ⟨i, hi⟩ h⟩⟩
  choose ci hcis using hci
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap⟩ := construct_lin P u ci
  have hS : ∑ ic : Fin d × Fin 2, (P ic.1 ic.2).card ≤ 2 * n := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    rw [Finset.sum_add_distrib]
    have := sum_card_le P hdis 0
    have := sum_card_le P hdis 1
    omega
  have hd : d ≤ n := by
    have h0 := sum_card_le P hdis 0
    have h1 : ∑ _i : Fin d, 1 ≤ ∑ i : Fin d, (P i 0).card :=
      Finset.sum_le_sum (fun i _ => Finset.card_pos.mpr (hPne i 0))
    simp at h1
    omega
  have hgpos : ∀ i, 1 ≤ (P i (g i)).card := fun i => Finset.card_pos.mpr (hPne i (g i))
  have hInF : ∀ (i : Fin d) (c : Fin 2) (v v' : Fin n), v ∈ P i c → v' ∈ P i (oth c) →
      ∀ k, (fun k => if k = c then v else v') k ∈ P i k := by
    intro i c v v' hv hv' k
    dsimp only
    rcases oth_or c k with h | h
    · rw [ite_eq_left h, h]
      exact hv
    · rw [ite_eq_right (by rw [h]; exact oth_ne c), h]
      exact hv'
  refine ⟨gs, out, tap, hok, hnc, by omega, hout.1, fun c v => (htap c v).1, fun x => ⟨?_, ?_⟩⟩
  · rw [hout.2 x]
    constructor
    · rintro ⟨i, ⟨v0, hv0, hx0⟩, ⟨v1, hv1, hx1⟩⟩
      refine ⟨mk v0 v1, ⟨i, fun c => ?_⟩, fun c => ?_⟩
      · rcases two c with rfl | rfl
        · exact hv0
        · exact hv1
      · rcases two c with rfl | rfl
        · exact hx0
        · exact hx1
    · rintro ⟨a, ⟨i, hai⟩, hax⟩
      exact ⟨i, ⟨a 0, hai 0, hax 0⟩, ⟨a 1, hai 1, hax 1⟩⟩
  · by_cases hg : ∃ j, OUc P u j 0 x ∧ OUc P u j 1 x
    · obtain ⟨V, hV1, hVc, hVcov⟩ := UB P (fun c => x c ∩ u c)
      refine ⟨V, fun a ha => ⟨(hV1 a ha).1, fun c => (Finset.mem_inter.mp ((hV1 a ha).2 c)).1⟩, ?_,
        fun _ => ?_, fun c v => ?_⟩
      · refine hVc.trans ((Finset.sum_le_sum (fun i _ => ?_)).trans h1)
        have hsub : ∀ c, (x c ∩ u c) ∩ P i c ⊆ U i c := by
          intro c v hv
          rw [← huP i c]
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2⟩
        rw [← (hsg i).2.2.1]
        refine cc_le (P i) _ (s i) (g i) (hsg i).1 _ _ ?_ ?_ ?_
        · refine (Finset.card_le_card (hsub (s i))).trans (Finset.card_le_card (hUP i (s i)))
        · refine (Finset.card_le_card (hsub (g i))).trans ?_
          by_cases h0 : t i = 0
          · rw [hUdef, ite_eq_left h0]
            simp
          · rw [hUdef, ite_eq_right h0, ite_eq_right (fun h => (hsg i).1 h.symm), (hT i).2]
        · rintro ⟨v, hv⟩ - h0
          have := hsub (s i) hv
          rw [hUdef, ite_eq_left h0] at this
          simp at this
      · obtain ⟨j, ⟨v0, hv0, hx0⟩, ⟨v1, hv1, hx1⟩⟩ := hg
        obtain ⟨t', ht', -⟩ := hVcov (mk v0 v1) ⟨j, fun c => by
          rcases two c with rfl | rfl
          · exact (Finset.mem_inter.mp hv0).1
          · exact (Finset.mem_inter.mp hv1).1⟩ (fun c => by
          rcases two c with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hx0, (Finset.mem_inter.mp hv0).2⟩
          · exact Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp hv1).2⟩) 0
        exact ⟨t', ht'⟩
      · rw [(htap c v).2 x]
        constructor
        · rintro ⟨i, hi, hvx, h | ⟨hvu, v', hv', hx'⟩⟩
          · exact absurd hg h.1
          · obtain ⟨t', ht', e⟩ := hVcov (fun k => if k = c then v else v')
              ⟨i, hInF i c v v' ((hcis c v i).mp hi) (Finset.mem_inter.mp hv').1⟩ (fun k => by
                rcases oth_or c k with h | h
                · rw [ite_eq_left h, h]
                  exact Finset.mem_inter.mpr ⟨hvx, hvu⟩
                · rw [ite_eq_right (by rw [h]; exact oth_ne c), h]
                  exact Finset.mem_inter.mpr ⟨hx', (Finset.mem_inter.mp hv').2⟩) c
            refine ⟨t', ht', ?_⟩
            rw [e]
            exact ite_eq_left rfl
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨⟨i, hai⟩, hay⟩ := hV1 a ha
          exact ⟨i, (hcis c (a c) i).mpr (hai c), (Finset.mem_inter.mp (hay c)).1,
            Or.inr ⟨(Finset.mem_inter.mp (hay c)).2, a (oth c),
              Finset.mem_inter.mpr ⟨hai (oth c), (Finset.mem_inter.mp (hay (oth c))).2⟩,
              (Finset.mem_inter.mp (hay (oth c))).1⟩⟩
    · obtain ⟨V, hV1, hVc, hVcov⟩ := UB P x
      refine ⟨V, hV1, ?_, ?_, fun c v => ?_⟩
      · refine hVc.trans ((Finset.sum_le_sum (fun i _ => ?_)).trans h2)
        rw [← (hsg i).2.2.1, ← (hsg i).2.2.2]
        have hsl : (x (s i) ∩ P i (s i)).card ≤ (P i (s i)).card := Finset.card_le_card Finset.inter_subset_right
        have hgi := hgpos i
        have hTc := (hT i).2
        have hTle : (T i).card ≤ (P i (g i)).card := Finset.card_le_card (hT i).1
        by_cases h0 : t i = 0
        · rw [h0, Nat.sub_zero]
          exact cc_le (P i) x (s i) (g i) (hsg i).1 _ _ hsl (Finset.card_le_card Finset.inter_subset_right)
            (fun _ _ => by omega)
        · have hnl : ¬ (OUc P u i (s i) x ∧ OUc P u i (g i) x) := by
            intro h
            apply hg
            refine ⟨i, ?_⟩
            rcases two (s i) with e | e
            · have eg : g i = 1 := by
                rcases two (g i) with e' | e'
                · exact absurd (e.trans e'.symm) (hsg i).1
                · exact e'
              rw [e, eg] at h
              exact h
            · have eg : g i = 0 := by
                rcases two (g i) with e' | e'
                · exact e'
                · exact absurd (e.trans e'.symm) (hsg i).1
              rw [e, eg] at h
              exact ⟨h.2, h.1⟩
          have hUs : U i (s i) = P i (s i) := by rw [hUdef, ite_eq_right h0, ite_eq_left rfl]
          have hUg : U i (g i) = T i := by rw [hUdef, ite_eq_right h0, ite_eq_right (fun h => (hsg i).1 h.symm)]
          have hcase : (x (s i) ∩ P i (s i)).Nonempty → (x (g i) ∩ P i (g i)) ⊆ P i (g i) \ T i := by
            rintro ⟨v, hv⟩ v' hv'
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv').2, fun hvT => ?_⟩
            apply hnl
            refine ⟨⟨v, ?_, (Finset.mem_inter.mp hv).1⟩, ⟨v', ?_, (Finset.mem_inter.mp hv').1⟩⟩
            · rw [huP, hUs]
              exact (Finset.mem_inter.mp hv).2
            · rw [huP, hUg]
              exact hvT
          have hsd : (P i (g i) \ T i).card = (P i (g i)).card - t i := by
            rw [Finset.card_sdiff_of_subset (hT i).1, hTc]
          rw [cc_sg (P i) x (s i) (g i) (hsg i).1]
          by_cases hl : (x (s i) ∩ P i (s i)).Nonempty ∧ (x (g i) ∩ P i (g i)).Nonempty
          · have hle := Finset.card_le_card (hcase hl.1)
            have hpos := Finset.card_pos.mpr hl.2
            rw [hsd] at hle
            rw [ite_eq_left hl, ite_eq_right (by omega)]
            exact max_le_max hsl hle
          · rw [ite_eq_right hl]
            exact Nat.zero_le _
      · rintro ⟨a, hai, hax⟩
        obtain ⟨t', ht', -⟩ := hVcov a hai hax 0
        exact ⟨t', ht'⟩
      · rw [(htap c v).2 x]
        constructor
        · rintro ⟨i, hi, hvx, h⟩
          have hO : Oc P i (oth c) x := by
            rcases h with h | ⟨-, v', hv', hx'⟩
            · exact h.2
            · exact ⟨v', (Finset.mem_inter.mp hv').1, hx'⟩
          obtain ⟨v', hv', hx'⟩ := hO
          obtain ⟨t', ht', e⟩ := hVcov (fun k => if k = c then v else v')
            ⟨i, hInF i c v v' ((hcis c v i).mp hi) hv'⟩ (fun k => by
              rcases oth_or c k with h | h
              · rw [ite_eq_left h, h]
                exact hvx
              · rw [ite_eq_right (by rw [h]; exact oth_ne c), h]
                exact hx') c
          refine ⟨t', ht', ?_⟩
          rw [e]
          exact ite_eq_left rfl
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨⟨i, hai⟩, hay⟩ := hV1 a ha
          exact ⟨i, (hcis c (a c) i).mpr (hai c), hay c,
            Or.inl ⟨hg, a (oth c), hai (oth c), hay (oth c)⟩⟩

theorem val_ne_top (gs : List Gate) (g : Gate) (x : List Bool) (t : ℕ) (ht : t ≠ x.length + gs.length) :
    (W (gs ++ [g]) x).getD t false = (W gs x).getD t false := by
  by_cases h : t < x.length + gs.length
  · exact W_stable gs [g] x t h
  · rw [List.getD_eq_default _ _ (by
      rw [W_length, List.length_append, List.length_singleton]
      omega), List.getD_eq_default _ _ (by
      rw [W_length]
      omega)]

theorem supp_gen (N : ℕ) : ∀ gs : List Gate, (∀ g ∈ gs, g.inputs.length ≤ 2) → ∀ T : Finset ℕ,
    ∃ S : Finset ℕ, S.card ≤ T.card + gs.length ∧
      ∀ x y : List Bool, x.length = N → y.length = N → (∀ p ∈ S, x.getD p false = y.getD p false) →
        ∀ t ∈ T, (W gs x).getD t false = (W gs y).getD t false := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _ T
    exact ⟨T, by simp, fun x y _ _ h t ht => by
      rw [W_nil, W_nil]
      exact h t ht⟩
  | append_singleton gs g ih =>
    intro h2 T
    classical
    have ih' := ih (fun g' hg' => h2 g' (List.mem_append_left _ hg'))
    by_cases htop : N + gs.length ∈ T
    · obtain ⟨S, hS, hdep⟩ := ih' (T.erase (N + gs.length) ∪ g.inputs.toFinset)
      refine ⟨S, ?_, ?_⟩
      · have c1 := Finset.card_union_le (T.erase (N + gs.length)) g.inputs.toFinset
        have c2 := Finset.card_erase_of_mem htop
        have c3 := List.toFinset_card_le g.inputs
        have c4 := h2 g (by simp)
        have c5 : 1 ≤ T.card := Finset.card_pos.mpr ⟨_, htop⟩
        rw [List.length_append, List.length_singleton]
        omega
      · intro x y hx hy hxy t ht
        have hd := hdep x y hx hy hxy
        by_cases e : t = N + gs.length
        · rw [e]
          have t1 := top_val gs g x
          have t2 := top_val gs g y
          rw [hx] at t1
          rw [hy] at t2
          rw [t1, t2]
          congr 1
          apply List.map_congr_left
          intro i hi
          exact hd i (Finset.mem_union_right _ (List.mem_toFinset.mpr hi))
        · rw [val_ne_top gs g x t (by rw [hx]; exact e), val_ne_top gs g y t (by rw [hy]; exact e)]
          exact hd t (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨e, ht⟩))
    · obtain ⟨S, hS, hdep⟩ := ih' T
      refine ⟨S, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      intro x y hx hy hxy t ht
      have e : t ≠ N + gs.length := fun h => htop (h ▸ ht)
      rw [val_ne_top gs g x t (by rw [hx]; exact e), val_ne_top gs g y t (by rw [hy]; exact e)]
      exact hdep x y hx hy hxy t ht

theorem inp_congr (k n : ℕ) (x y : Fin k → Finset (Fin n)) (c0 : Fin k) (v0 : Fin n)
    (h : ∀ c v, (c ≠ c0 ∨ v ≠ v0) → (v ∈ x c ↔ v ∈ y c)) :
    ∀ p, p ≠ c0.val * n + v0.val → (inp k n x).getD p false = (inp k n y).getD p false := by
  intro p hp
  by_cases ht : p < k * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h' | h'
      · subst h'
        simp at ht
      · exact h'
    have hi : p / n < k := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact ht
    have hne : (⟨p / n, hi⟩ : Fin k) ≠ c0 ∨ (⟨p % n, Nat.mod_lt p hn⟩ : Fin n) ≠ v0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      apply hp
      have h1 : p / n = c0.val := congrArg Fin.val hcon.1
      have h2 : p % n = v0.val := congrArg Fin.val hcon.2
      rw [← h1, ← h2, Nat.mul_comm]
      exact (Nat.div_add_mod p n).symm
    have e : p = (⟨p / n, hi⟩ : Fin k).val * n + (⟨p % n, Nat.mod_lt p hn⟩ : Fin n).val := by
      show p = p / n * n + p % n
      rw [Nat.mul_comm]
      exact (Nat.div_add_mod p n).symm
    rw [e, inp_lab, inp_lab]
    exact decide_eq_decide.mpr (h _ _ hne)
  · rw [inp, inp, List.getD_append_right _ _ _ _ (by rw [flat_len]; omega),
      List.getD_append_right _ _ _ _ (by rw [flat_len]; omega), flat_len, flat_len]

theorem floor46 {n d : ℕ} (P : Fin d → Fin 2 → Finset (Fin n)) (hPne : ∀ i c, (P i c).Nonempty)
    (hdis : ∀ i j, i ≠ j → ∀ c, Disjoint (P i c) (P j c)) (gs : List Gate)
    (h2 : ∀ g ∈ gs, g.inputs.length ≤ 2) (out : ℕ)
    (hout : ∀ x : Fin 2 → Finset (Fin n), ((W gs (inp 2 n x)).getD out false = true ↔
      ∃ a : Fin 2 → Fin n, (∃ i, ∀ c, a c ∈ P i c) ∧ ∀ c, a c ∈ x c)) :
    ∑ i, ((P i 0).card + (P i 1).card) ≤ gs.length + 1 := by
  classical
  obtain ⟨S, hS, hdep⟩ := supp_gen (2 * n + 2) gs h2 {out}
  rw [Finset.card_singleton] at hS
  have key : ∀ (i : Fin d) (c : Fin 2) (v : Fin n), v ∈ P i c → c.val * n + v.val ∈ S := by
    intro i c v hv
    by_contra hnot
    obtain ⟨v', hv'⟩ := hPne i (oth c)
    have hx := hdep (inp 2 n (fun k => if k = c then {v} else {v'}))
      (inp 2 n (fun k => if k = c then ∅ else {v'})) (inp_len _ _ _) (inp_len _ _ _)
      (fun p hp => inp_congr 2 n _ _ c v (fun c1 v1 hne => by
        by_cases hc : c1 = c
        · rw [ite_eq_left hc, ite_eq_left hc]
          have hv1 : v1 ≠ v := hne.resolve_left (not_not.mpr hc)
          simp [hv1]
        · rw [ite_eq_right hc, ite_eq_right hc]) p (fun e => hnot (e ▸ hp))) out (Finset.mem_singleton_self _)
    have t1 := (hout (fun k => if k = c then {v} else {v'})).mpr
      ⟨fun k => if k = c then v else v', ⟨i, fun k => by
        show (if k = c then v else v') ∈ P i k
        rcases oth_or c k with h | h
        · rw [ite_eq_left h, h]
          exact hv
        · rw [ite_eq_right (by rw [h]; exact oth_ne c), h]
          exact hv'⟩, fun k => by
        show (if k = c then v else v') ∈ (if k = c then ({v} : Finset (Fin n)) else {v'})
        by_cases h : k = c
        · rw [ite_eq_left h, ite_eq_left h]
          exact Finset.mem_singleton_self _
        · rw [ite_eq_right h, ite_eq_right h]
          exact Finset.mem_singleton_self _⟩
    rw [hx] at t1
    obtain ⟨a, -, hax⟩ := (hout (fun k => if k = c then ∅ else {v'})).mp t1
    have : a c ∈ (if c = c then (∅ : Finset (Fin n)) else {v'}) := hax c
    rw [ite_eq_left rfl] at this
    simp at this
  have hB : ∀ c : Fin 2, ∑ i : Fin d, (P i c).card =
      ((Finset.univ.biUnion (fun i => P i c)).image (fun v : Fin n => c.val * n + v.val)).card := by
    intro c
    rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by
      have hab' : c.val * n + a.val = c.val * n + b.val := hab
      omega)), Finset.card_biUnion (fun i _ j _ hij => hdis i j hij c)]
  have hsub : (Finset.univ.biUnion (fun i => P i 0)).image (fun v : Fin n => (0 : Fin 2).val * n + v.val) ∪
      (Finset.univ.biUnion (fun i => P i 1)).image (fun v : Fin n => (1 : Fin 2).val * n + v.val) ⊆ S := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
      exact key i 0 v hi
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
      exact key i 1 v hi
  have hdisj : Disjoint
      ((Finset.univ.biUnion (fun i => P i 0)).image (fun v : Fin n => (0 : Fin 2).val * n + v.val))
      ((Finset.univ.biUnion (fun i => P i 1)).image (fun v : Fin n => (1 : Fin 2).val * n + v.val)) := by
    rw [Finset.disjoint_left]
    intro p h0 h1
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨v1, -, e⟩ := Finset.mem_image.mp h1
    have hv := v.2
    have e' : (1 : Fin 2).val * n + v1.val = (0 : Fin 2).val * n + v.val := e
    simp at e'
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hB 0, ← hB 1] at hc
  rw [Finset.sum_add_distrib]
  omega

theorem famP {n d : ℕ} (A B : Fin d → Finset (Fin n))
    (hne : ∀ i, (A i).Nonempty ∧ (B i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)) :
    (∀ i (c : Fin 2), ((fun i (c : Fin 2) => if c = 0 then A i else B i) i c).Nonempty) ∧
    (∀ i j, i ≠ j → ∀ c : Fin 2, Disjoint ((fun i (c : Fin 2) => if c = 0 then A i else B i) i c)
      ((fun i (c : Fin 2) => if c = 0 then A i else B i) j c)) ∧
    ∀ a : Fin 2 → Fin n, ((∃ i, a 0 ∈ A i ∧ a 1 ∈ B i) ↔
      ∃ i, ∀ c : Fin 2, a c ∈ (fun i (c : Fin 2) => if c = 0 then A i else B i) i c) := by
  refine ⟨fun i c => ?_, fun i j hij c => ?_, fun a => ⟨?_, ?_⟩⟩
  · rcases two c with rfl | rfl
    · exact (hne i).1
    · exact (hne i).2
  · rcases two c with rfl | rfl
    · exact (hdisj i j hij).1
    · exact (hdisj i j hij).2
  · rintro ⟨i, h0, h1⟩
    refine ⟨i, fun c => ?_⟩
    rcases two c with rfl | rfl
    · exact h0
    · exact h1
  · rintro ⟨i, h⟩
    exact ⟨i, h 0, h 1⟩

theorem upper46 {n d w : ℕ} (A B : Fin d → Finset (Fin n))
    (hne : ∀ i, (A i).Nonempty ∧ (B i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j))
    (hsplit : ∃ t : Fin d → ℕ, (∀ i, t i ≤ max (A i).card (B i).card) ∧
      ∑ i, (if t i = 0 then 0 else max (min (A i).card (B i).card) (t i)) ≤ w ∧
      ∑ i, (if max (A i).card (B i).card - t i = 0 then 0
        else max (min (A i).card (B i).card) (max (A i).card (B i).card - t i)) ≤ w) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (2 * n + 2) C ∧ C.output < 2 * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      ∃ tap : Fin 2 → Fin n → Fin (2 * n + 2 + C.size), ∀ x : Fin 2 → Finset (Fin n),
        (C.eval (inp 2 n x) = true ↔
          ((Finset.univ.filter (fun a : Fin 2 → Fin n => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i)).filter
            (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        ∃ V : Finset (Fin 2 → Fin n),
          V ⊆ (Finset.univ.filter (fun a : Fin 2 → Fin n => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i)).filter
            (fun a => ∀ i, a i ∈ x i) ∧ V.card ≤ w ∧
          (V.Nonempty ↔ ((Finset.univ.filter (fun a : Fin 2 → Fin n => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i)).filter
            (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
          ∀ i j, ((C.wires (inp 2 n x)).getD (tap i j).val false = true ↔ ∃ a ∈ V, a i = j)) ∧
      C.size ≤ 20 * (n + 1) := by
  obtain ⟨hPne, hdis, hF⟩ := famP A B hne hdisj
  obtain ⟨t, ht, h1, h2⟩ := hsplit
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap, hval⟩ :=
    works_of_split (fun i (c : Fin 2) => if c = 0 then A i else B i) hPne hdis t ht h1 h2
  have hops := OK_ops _ gs hok
  have hbox : ∀ x : Fin 2 → Finset (Fin n),
      ((Finset.univ.filter (fun a : Fin 2 → Fin n => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i)).filter
        (fun a => ∀ i, a i ∈ x i)).Nonempty ↔
      ∃ a : Fin 2 → Fin n, (∃ i, ∀ c : Fin 2, a c ∈ (fun i (c : Fin 2) => if c = 0 then A i else B i) i c) ∧
        ∀ c, a c ∈ x c := by
    intro x
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      exact ⟨a, (hF a).mp (Finset.mem_filter.mp ha1).2, ha2⟩
    · rintro ⟨a, ha1, ha2⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF a).mpr ha1⟩, ha2⟩⟩
  refine ⟨⟨gs, out⟩, ⟨?_, ?_, hout, hnc, ⟨fun i j => ⟨tap i j, htap i j⟩, ?_⟩⟩, hlen⟩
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
    obtain ⟨ho, V, hV1, hVc, hVne, hVt⟩ := hval x
    refine ⟨?_, V, ?_, hVc, ⟨?_, ?_⟩, hVt⟩
    · rw [hbox x]
      exact ho
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF a).mpr (hV1 a ha).1⟩,
        (hV1 a ha).2⟩
    · rintro ⟨a, ha⟩
      exact (hbox x).mpr ⟨a, (hV1 a ha).1, (hV1 a ha).2⟩
    · intro h
      exact hVne ((hbox x).mp h)

end PEqualNP.Outside.L_meta_60946

theorem PEqualNP.Outside.L_meta_60946 :
∀ (n d w : Nat) (A B : Fin d → Finset (Fin n)),
  (∀ i, (A i).Nonempty ∧ (B i).Nonempty) →
  (∀ i j, i ≠ j → Disjoint (A i) (A j) ∧ Disjoint (B i) (B j)) →
  let D := Fin 2 → Fin n
  let M := Fin 2 → Finset (Fin n)
  let F := Finset.univ.filter (fun a : D => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i)
  let box := fun (x : M) => F.filter (fun a => ∀ i, a i ∈ x i)
  let sml := fun i => min (A i).card (B i).card
  let big := fun i => max (A i).card (B i).card
  let charge := fun (i : Fin d) (t : Nat) => if t = 0 then 0 else max (sml i) t
  let split := ∃ t : Fin d → Nat, (∀ i, t i ≤ big i) ∧
    Finset.univ.sum (fun i => charge i (t i)) ≤ w ∧
    Finset.univ.sum (fun i => charge i (big i - t i)) ≤ w
  let b := 2*n+2
  let works := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∃ tap : Fin 2 → Fin n → Fin (b+C.size), ∀ x : M,
      let z := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      (C.eval z = true ↔ (box x).Nonempty) ∧ ∃ W : Finset D,
        W ⊆ box x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (box x).Nonempty) ∧
        ∀ i j, ((C.wires z).getD (tap i j).val false = true ↔ ∃ a ∈ W, a i = j)
  ((∃ C, works C) ↔ split) ∧
    (split → ∃ C, works C ∧ C.size ≤ 20*(n+1)) ∧
    (∀ C, works C → Finset.univ.sum (fun i => (A i).card + (B i).card) ≤ C.size+1) := by
  intro n d w A B hne hdisj
  dsimp only
  obtain ⟨hPne, hdis, hF⟩ := PEqualNP.Outside.L_meta_60946.famP A B hne hdisj
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨C, hfan, -, -, hnc, tap, hrep⟩
    obtain ⟨u, ⟨V, v1, v2, v3⟩, hx⟩ := PEqualNP.Outside.L_meta_60946.lower
      (Finset.univ.filter (fun a : Fin 2 → Fin n => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i)) C hfan hnc
      (fun i j => (tap i j).val) (fun x => by
        obtain ⟨-, V, hVB, hVc, hne', ht⟩ := hrep x
        refine ⟨V, fun a ha => ⟨(Finset.mem_filter.mp (hVB ha)).1, (Finset.mem_filter.mp (hVB ha)).2⟩, hVc,
          ?_, ht⟩
        rintro ⟨a, h1, h2⟩
        exact hne'.mpr ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩)
    have hm : ∀ a : Fin 2 → Fin n,
        a ∈ Finset.univ.filter (fun a : Fin 2 → Fin n => ∃ i, a 0 ∈ A i ∧ a 1 ∈ B i) ↔
        ∃ i, ∀ c : Fin 2, a c ∈ (fun i (c : Fin 2) => if c = 0 then A i else B i) i c := by
      intro a
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨-, h⟩
        exact (hF a).mp h
      · intro h
        exact ⟨Finset.mem_univ _, (hF a).mpr h⟩
    exact PEqualNP.Outside.L_meta_60946.split_of_cert (fun i (c : Fin 2) => if c = 0 then A i else B i)
      hPne hdis u
      ⟨V, fun a ha => ⟨(hm a).mp (v1 a ha).1, (v1 a ha).2⟩, v2, fun a ha hau c => v3 a ((hm a).mpr ha) hau c⟩
      (fun x hx' => by
        obtain ⟨V', p1, p2, p3⟩ := hx x (fun a ha hau => hx' a ((hm a).mp ha) hau)
        exact ⟨V', fun a ha => ⟨(hm a).mp (p1 a ha).1, (p1 a ha).2⟩, p2,
          fun a ha hax c => p3 a ((hm a).mpr ha) hax c⟩)
  · intro hsplit
    obtain ⟨C, hC, -⟩ := PEqualNP.Outside.L_meta_60946.upper46 A B hne hdisj hsplit
    exact ⟨C, hC⟩
  · intro hsplit
    exact PEqualNP.Outside.L_meta_60946.upper46 A B hne hdisj hsplit
  · rintro C ⟨hfan, -, -, -, tap, hrep⟩
    refine PEqualNP.Outside.L_meta_60946.floor46 (fun i (c : Fin 2) => if c = 0 then A i else B i)
      hPne hdis C.gates (fun g hg => (hfan g hg).2) C.output (fun x => ?_)
    refine (hrep x).1.trans ?_
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      exact ⟨a, (hF a).mp (Finset.mem_filter.mp ha1).2, ha2⟩
    · rintro ⟨a, ha1, ha2⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hF a).mpr ha1⟩, ha2⟩⟩
