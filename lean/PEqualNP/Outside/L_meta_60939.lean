import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60939

open PEqualNP.CircuitLowerBounds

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

theorem regions {k n : ℕ} (C : Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hnc : PEqualNP.NotBracket.notCount C ≤ 1) :
    ∃ top : (Fin k → Finset (Fin n)) → Bool,
      (∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → (top x = true → top y = true) →
        ∀ t, (W C.gates (inp k n x)).getD t false = true → (W C.gates (inp k n y)).getD t false = true) ∧
      ∀ x y : Fin k → Finset (Fin n), (∀ i, x i ⊆ y i) → top y = true → top x = true := by
  have hops3 : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
    intro g hg
    have h1 := (hfan g hg).1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    exact h1
  have hnc' : PEqualNP.NotBracket.notCount ⟨C.gates, 0⟩ ≤ 1 := hnc
  rcases split_not C.gates hops3 hnc' with h0 | ⟨pre, g, suf, hgs, hg, hpre, hsuf⟩
  · refine ⟨fun _ => true, ?_, ?_⟩
    · intro x y hxy _ t h
      exact wmono C.gates h0 _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) _ h
    · intro _ _ _ _
      rfl
  · rw [hgs]
    refine ⟨fun x => (W (pre ++ [g]) (inp k n x)).getD ((inp k n x).length + pre.length) false, ?_, ?_⟩
    · intro x y hxy htop t h
      dsimp only at htop
      refine mono_split pre suf g hpre hsuf _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) ?_ _ h
      intro h'
      have := htop h'
      rw [inp_len] at this ⊢
      exact this
    · intro x y hxy h
      dsimp only at h ⊢
      have h' : (W (pre ++ [g]) (inp k n y)).getD ((inp k n x).length + pre.length) false = true := by
        rw [inp_len] at h ⊢
        exact h
      exact anti_top pre g hg hpre _ _ (by rw [inp_len, inp_len]) (inp_mono k n x y hxy) h'

theorem lower_joint {k n w : ℕ} (F : Finset (Fin k → Fin n)) (C : Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hnc : PEqualNP.NotBracket.notCount C ≤ 1)
    (tap : (Fin k → Fin n) → ℕ)
    (hrep : ∀ x : Fin k → Finset (Fin n),
      (∀ a, (W C.gates (inp k n x)).getD (tap a) false = true → a ∈ F ∧ ∀ i, a i ∈ x i) ∧
      (Finset.univ.filter (fun a : Fin k → Fin n => (W C.gates (inp k n x)).getD (tap a) false = true)).card ≤ w ∧
      ((∃ a ∈ F, ∀ i, a i ∈ x i) → ∃ a, (W C.gates (inp k n x)).getD (tap a) false = true)) :
    ∃ H : Finset (Fin k → Fin n), H ⊆ F ∧ H.card ≤ w ∧
      ∀ x : Fin k → Finset (Fin n), (∀ a ∈ H, ¬ ∀ i, a i ∈ x i) →
        (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ w := by
  classical
  obtain ⟨top, hmono, hanti⟩ := regions (k := k) (n := n) C hfan hnc
  have hlow : ∀ x : Fin k → Finset (Fin n), top x = true →
      (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ w := by
    intro x hx
    refine (Finset.card_le_card ?_).trans (hrep x).2.1
    intro a ha
    obtain ⟨haF, hax⟩ := Finset.mem_filter.mp ha
    obtain ⟨a', ha'⟩ := (hrep (fun i => {a i})).2.2 ⟨a, haF, fun i => Finset.mem_singleton_self _⟩
    have ea : a' = a :=
      funext (fun i => Finset.mem_singleton.mp (((hrep (fun i => {a i})).1 a' ha').2 i))
    subst ea
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmono _ x (fun i => Finset.singleton_subset_iff.mpr (hax i)) (fun _ => hx) _ ha'⟩
  by_cases hall : ∀ x, top x = true
  · exact ⟨∅, Finset.empty_subset _, by simp, fun x _ => hlow x (hall x)⟩
  · obtain ⟨x1, hx1⟩ := not_forall.mp hall
    have hT : ¬ top (fun _ => Finset.univ) = true :=
      fun h => hx1 (hanti x1 _ (fun i => Finset.subset_univ _) h)
    refine ⟨Finset.univ.filter (fun a : Fin k → Fin n =>
      (W C.gates (inp k n (fun _ => Finset.univ))).getD (tap a) false = true), ?_, (hrep _).2.1, ?_⟩
    · intro a ha
      exact ((hrep _).1 a (Finset.mem_filter.mp ha).2).1
    · intro x hdis
      by_cases hx : top x = true
      · exact hlow x hx
      · have hnone : ∀ a, ¬ (W C.gates (inp k n x)).getD (tap a) false = true := by
          intro a ha
          refine hdis a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩) ((hrep x).1 a ha).2
          exact hmono x _ (fun i => Finset.subset_univ _) (fun h => absurd h hx) _ ha
        have he : F.filter (fun a => ∀ i, a i ∈ x i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro a ha
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
          obtain ⟨a', ha'⟩ := (hrep x).2.2 ⟨a, h1, h2⟩
          exact hnone a' ha'
        rw [he]
        simp

theorem construct2 {k n : ℕ} (F Bu : Finset (Fin k → Fin n)) :
    ∃ (gs : List Gate) (out : ℕ) (tap : (Fin k → Fin n) → ℕ), OK (k * n + 2) gs ∧
      PEqualNP.NotBracket.notCount ⟨gs, out⟩ ≤ 1 ∧
      gs.length ≤ (k + 3) * F.card + 1 ∧ out < k * n + 2 + gs.length ∧
      (∀ a, tap a < k * n + 2 + gs.length) ∧
      ∀ x : Fin k → Finset (Fin n),
        ((W gs (inp k n x)).getD out false = true ↔ ∃ a ∈ F, ∀ i, a i ∈ x i) ∧
        ∀ a, ((W gs (inp k n x)).getD (tap a) false = true ↔
          a ∈ F ∧ (∀ i, a i ∈ x i) ∧ (a ∈ Bu ∨ ¬ ∃ b ∈ F, b ∈ Bu ∧ ∀ i, b i ∈ x i)) := by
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
  have hfalse : ∀ x : Fin k → Finset (Fin n),
      (W (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (inp k n x)).getD (k * n) false = false := by
    intro x
    rw [W_input _ _ _ (by rw [inp_len]; omega), inp_false]
  obtain ⟨g5, wo, hok5, hlen5, hwo, hop5, hvo⟩ := chain (k * n + 2) GateOp.or (Or.inr rfl)
    (F.toList.map w1) (g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4) (k * n) hok4 (by omega) (by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      have := (hw1 a (Finset.mem_toList.mp ha)).1
      simp only [List.length_append]
      omega)
  refine ⟨g1 ++ g2 ++ [Gate.mk GateOp.not [wg, wg]] ++ g4 ++ g5, wo, fun a => if a ∈ F then S a else k * n,
    hok5, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ncApp _ g5 _ 0 0, ncApp _ g4 _ 0 0, ncApp _ [Gate.mk GateOp.not [wg, wg]] _ 0 0, ncApp g1 g2 _ 0 0,
      nc_zero g1 0 (fun g hg => Or.inl (hop1 g hg)), nc_zero g2 0 (fun g hg => Or.inr (hop2 g hg)),
      nc_zero g4 0 (fun g hg => Or.inl (hop4 g hg)), nc_zero g5 0 (fun g hg => Or.inr (hop5 g hg)),
      ncOneNot _ 0 rfl]
  · have h2 : (F.filter (fun a => a ∈ Bu)).card ≤ F.card := Finset.card_filter_le _ _
    have h4 : (F.filter (fun a => a ∉ Bu)).card ≤ F.card := Finset.card_filter_le _ _
    simp only [List.length_append, hlen1, hlen2, hlen4, hlen5, List.length_ofFn, Finset.sum_const,
      smul_eq_mul, List.length_map, Finset.length_toList, List.length_cons, List.length_nil]
    nlinarith
  · simp only [List.length_append] at hwo ⊢
    omega
  · intro a
    show (if a ∈ F then S a else k * n) < _
    split_ifs with h
    · have := hSb a h
      simp only [List.length_append] at this ⊢
      omega
    · omega
  · intro x
    refine ⟨?_, ?_⟩
    · rw [hvo _ (inp_len k n x), or_eval]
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
    · intro a
      show (W _ _).getD (if a ∈ F then S a else k * n) false = true ↔ _
      split_ifs with haF
      · rw [W_stable _ g5 _ _ (by rw [inp_len]; exact hSb a haF), hS a haF x]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨haF, h1, h2⟩
        · rintro ⟨-, h1, h2⟩
          exact ⟨h1, h2⟩
      · rw [W_input _ _ _ (by rw [inp_len]; omega), inp_false]
        constructor
        · intro h
          exact absurd h (by simp)
        · rintro ⟨h, -⟩
          exact absurd h haF

theorem upper2 {k n w : ℕ} (F H : Finset (Fin k → Fin n)) (hHF : H ⊆ F) (hHc : H.card ≤ w)
    (hx : ∀ x : Fin k → Finset (Fin n), Disjoint H (F.filter (fun a => ∀ i, a i ∈ x i)) →
      (F.filter (fun a => ∀ i, a i ∈ x i)).card ≤ w) :
    ∃ C : Circuit, (PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (k * n + 2) C ∧ C.output < k * n + 2 + C.size ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      ∃ tap : (Fin k → Fin n) → Fin (k * n + 2 + C.size), ∀ x : Fin k → Finset (Fin n),
        Finset.univ.filter (fun a : Fin k → Fin n => (C.wires (inp k n x)).getD (tap a).val false = true) ⊆
          F.filter (fun a => ∀ i, a i ∈ x i) ∧
        (Finset.univ.filter (fun a : Fin k → Fin n =>
          (C.wires (inp k n x)).getD (tap a).val false = true)).card ≤ w ∧
        ((Finset.univ.filter (fun a : Fin k → Fin n =>
          (C.wires (inp k n x)).getD (tap a).val false = true)).Nonempty ↔
            (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty) ∧
        (C.eval (inp k n x) = true ↔ (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty)) ∧
      C.size ≤ (k + 4) * (F.card + 1) := by
  classical
  obtain ⟨gs, out, tap, hok, hnc, hlen, hout, htap, hval⟩ := construct2 F H
  have hops := OK_ops _ gs hok
  refine ⟨⟨gs, out⟩, ⟨?_, ?_, hout, hnc, ⟨fun a => ⟨tap a, htap a⟩, ?_⟩⟩, ?_⟩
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
    have hmem : ∀ a : Fin k → Fin n,
        a ∈ Finset.univ.filter (fun a : Fin k → Fin n =>
          (Circuit.wires ⟨gs, out⟩ (inp k n x)).getD (tap a) false = true) ↔
        a ∈ F ∧ (∀ i, a i ∈ x i) ∧ (a ∈ H ∨ ¬ ∃ b ∈ F, b ∈ H ∧ ∀ i, b i ∈ x i) := by
      intro a
      rw [Finset.mem_filter]
      have := ht a
      constructor
      · rintro ⟨-, h⟩
        exact this.mp h
      · intro h
        exact ⟨Finset.mem_univ _, this.mpr h⟩
    have hsub : Finset.univ.filter (fun a : Fin k → Fin n =>
        (Circuit.wires ⟨gs, out⟩ (inp k n x)).getD (tap a) false = true) ⊆
          F.filter (fun a => ∀ i, a i ∈ x i) := by
      intro a ha
      obtain ⟨h1, h2, -⟩ := (hmem a).mp ha
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    have hbox : (F.filter (fun a => ∀ i, a i ∈ x i)).Nonempty ↔ ∃ a ∈ F, ∀ i, a i ∈ x i := by
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
      · rintro ⟨a, h1, h2⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine ⟨hsub, ?_, ⟨fun h => h.mono hsub, ?_⟩, ?_⟩
    · by_cases hg : ∃ b ∈ F, b ∈ H ∧ ∀ i, b i ∈ x i
      · refine (Finset.card_le_card ?_).trans hHc
        intro a ha
        obtain ⟨-, -, h3 | h3⟩ := (hmem a).mp ha
        · exact h3
        · exact absurd hg h3
      · refine (Finset.card_le_card hsub).trans (hx x ?_)
        rw [Finset.disjoint_left]
        intro a haH hax
        exact hg ⟨a, hHF haH, haH, (Finset.mem_filter.mp hax).2⟩
    · rintro ⟨a, ha⟩
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      by_cases hg : ∃ b ∈ F, b ∈ H ∧ ∀ i, b i ∈ x i
      · obtain ⟨b, hbF, hbH, hbx⟩ := hg
        exact ⟨b, (hmem b).mpr ⟨hbF, hbx, Or.inl hbH⟩⟩
      · exact ⟨a, (hmem a).mpr ⟨h1, h2, Or.inr hg⟩⟩
    · rw [hbox]
      exact ho
  · show gs.length ≤ _
    nlinarith

end PEqualNP.Outside.L_meta_60939

theorem PEqualNP.Outside.L_meta_60939 :
∀ (k n w : Nat) (F : Finset (Fin k → Fin n)),
  let D := Fin k → Fin n
  let M := Fin k → Finset (Fin n)
  let box := fun (x : M) => F.filter (fun a => ∀ i, a i ∈ x i)
  let cert := ∃ H : Finset D, H ⊆ F ∧ H.card ≤ w ∧
    ∀ x : M, Disjoint H (box x) → (box x).card ≤ w
  let b := k*n+2
  let works := fun (C : PEqualNP.CircuitLowerBounds.Circuit) =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack b C ∧
    C.output < b+C.size ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    ∃ tap : D → Fin (b+C.size), ∀ x : M,
      let wires := (List.ofFn (fun i => List.ofFn (fun j => decide (j ∈ x i)))).flatten ++ [false,true]
      let W := Finset.univ.filter (fun a : D => (C.wires wires).getD (tap a).val false = true)
      W ⊆ box x ∧ W.card ≤ w ∧ (W.Nonempty ↔ (box x).Nonempty) ∧
      (C.eval wires = true ↔ (box x).Nonempty)
  ((∃ C, works C) ↔ cert) ∧
    (cert → ∃ C, works C ∧ C.size ≤ (k+4)*(F.card+1)) := by
  intro k n w F
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨C, hfan, -, -, hnc, tap, hrep⟩
    obtain ⟨H, h1, h2, h3⟩ := PEqualNP.Outside.L_meta_60939.lower_joint F C hfan hnc
      (fun a => (tap a).val) (fun x => by
        obtain ⟨hsub, hc, hne, -⟩ := hrep x
        refine ⟨fun a ha => ?_, hc, ?_⟩
        · have := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))
          exact ⟨this.1, this.2⟩
        · rintro ⟨a, ha1, ha2⟩
          obtain ⟨a', ha'⟩ := hne.mpr ⟨a, Finset.mem_filter.mpr ⟨ha1, ha2⟩⟩
          exact ⟨a', (Finset.mem_filter.mp ha').2⟩)
    exact ⟨H, h1, h2, fun x hdis => h3 x (fun a ha hax =>
      Finset.disjoint_left.mp hdis ha (Finset.mem_filter.mpr ⟨h1 ha, hax⟩))⟩
  · rintro ⟨H, h1, h2, h3⟩
    obtain ⟨C, hC, -⟩ := PEqualNP.Outside.L_meta_60939.upper2 F H h1 h2 h3
    exact ⟨C, hC⟩
  · rintro ⟨H, h1, h2, h3⟩
    exact PEqualNP.Outside.L_meta_60939.upper2 F H h1 h2 h3
