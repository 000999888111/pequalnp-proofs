import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1861_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

lemma wires_foldl_len (gs : List Gate) (w : List Bool) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w).length =
      w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

lemma wires_foldl_getD_lt (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun k => acc.getD k false)]) w).getD i false =
      w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]).length := by
      rw [List.length_append, List.length_singleton]; omega
    rw [ih _ hlt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma wires_getD_gate (C : Circuit) (inp : List Bool) (j : ℕ)
    (hj : j < C.gates.length) (hrb : ReadsBack inp.length C) :
    (C.wires inp).getD (inp.length + j) false =
      (gateAt C j).op.eval ((gateAt C j).inputs.map fun i => (C.wires inp).getD i false) := by
  let step : List Bool → Gate → List Bool :=
    fun acc g => acc ++ [g.op.eval (g.inputs.map fun k => acc.getD k false)]
  have hsplit : C.gates = C.gates.take j ++ C.gates[j] :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates.drop j = C.gates[j] :: C.gates.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [← h2]; exact h1.symm
  have hg : gateAt C j = C.gates[j] := by
    simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  set w0 := (C.gates.take j).foldl step inp
  have hw0_len : w0.length = inp.length + j := by
    dsimp only [w0]; rw [wires_foldl_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
  have hwires_eq : C.wires inp =
      (C.gates.drop (j + 1)).foldl step (step w0 C.gates[j]) := by
    unfold Circuit.wires
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hval_at : (C.wires inp).getD (inp.length + j) false =
      C.gates[j].op.eval (C.gates[j].inputs.map fun k => w0.getD k false) := by
    rw [hwires_eq]
    have hlt : inp.length + j < (step w0 C.gates[j]).length := by
      dsimp only [step]; rw [List.length_append, List.length_singleton, hw0_len]; omega
    rw [wires_foldl_getD_lt _ _ _ hlt]
    dsimp only [step]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : w0.length ≤ inp.length + j),
      hw0_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hval_at, hg]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hilt : i < inp.length + j := hrb j hj i (hg.symm ▸ hi)
  have hilt0 : i < w0.length := by omega
  rw [hwires_eq]
  have hlt1 : i < (step w0 C.gates[j]).length := by
    dsimp only [step]; rw [List.length_append, List.length_singleton]; omega
  rw [wires_foldl_getD_lt _ _ _ hlt1]
  dsimp only [step]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt0]

lemma wires_input (C : Circuit) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    (C.wires x).getD i false = x.getD i false := wires_foldl_getD_lt C.gates x i hi

lemma wires_append_getD (gs gs' : List Gate) (o o' : ℕ) (x : List Bool) (i : ℕ)
    (hi : i < x.length + gs.length) :
    (Circuit.wires ⟨gs ++ gs', o⟩ x).getD i false = (Circuit.wires ⟨gs, o'⟩ x).getD i false := by
  unfold Circuit.wires
  rw [List.foldl_append]
  apply wires_foldl_getD_lt
  rw [wires_foldl_len]; exact hi

lemma unit_getD (N : ℕ) (l : Fin N) (a : ℕ) (ha : a < N) :
    (List.ofFn (fun h : Fin N => decide (h = l))).getD a false = decide (a = l.val) := by
  simp [List.getD_eq_getElem?_getD, ha, Fin.ext_iff]

def addr (N K : ℕ) (f : ℕ → ℕ → ℕ) (i k : ℕ) : ℕ :=
  if K ≤ k then f i (k - K) else N + i*(K-1) + (K-1-k)

def hgate (N K : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) : Gate :=
  ⟨GateOp.or, [addr N K f (j/(K-1)) (2*(K-1 - j%(K-1))),
               addr N K f (j/(K-1)) (2*(K-1 - j%(K-1))+1)]⟩

def heap (N n K : ℕ) (f : ℕ → ℕ → ℕ) : Circuit :=
  ⟨List.ofFn (fun j : Fin (n*(K-1)) => hgate N K f j.val), 0⟩

lemma heap_len (N n K : ℕ) (f : ℕ → ℕ → ℕ) : (heap N n K f).gates.length = n*(K-1) := by
  simp [heap]

lemma heap_gateAt (N n K : ℕ) (f : ℕ → ℕ → ℕ) (j : ℕ) (hj : j < n*(K-1)) :
    gateAt (heap N n K f) j = hgate N K f j := by
  simp [gateAt, heap, List.getD_eq_getElem?_getD, hj]

lemma idx (M i k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    (i*M + (M-k))/M = i ∧ (i*M+(M-k))%M = M-k := by
  have hM : 0 < M := by omega
  have hlt : M - k < M := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hlt]; simp
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

lemma idx_lt (M n i k : ℕ) (hi : i < n) (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    i*M + (M-k) < n*M := by
  have : (i+1)*M ≤ n*M := Nat.mul_le_mul_right M hi
  rw [Nat.add_mul] at this
  omega

lemma hgate_at (N K : ℕ) (f : ℕ → ℕ → ℕ) (i k : ℕ) (hk1 : 1 ≤ k) (hkM : k ≤ K-1) :
    hgate N K f (i*(K-1) + (K-1-k)) = ⟨GateOp.or, [addr N K f i (2*k), addr N K f i (2*k+1)]⟩ := by
  obtain ⟨h1, h2⟩ := idx (K-1) i k hk1 hkM
  have h3 : K - 1 - (K - 1 - k) = k := by omega
  simp only [hgate, h1, h2, h3]

lemma heap_rb (N n K : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i c, f i c < N) (hK : 2 ≤ K) :
    ReadsBack N (heap N n K f) := by
  intro j hj x hx
  rw [heap_len] at hj
  rw [heap_gateAt _ _ _ _ _ hj] at hx
  have hdm := Nat.div_add_mod' j (K-1)
  have hr : j % (K-1) < K-1 := Nat.mod_lt _ (by omega)
  simp only [hgate, List.mem_cons, List.not_mem_nil, or_false] at hx
  generalize j / (K-1) = i at hx hdm
  generalize j % (K-1) = r at hx hdm hr
  rcases hx with hx | hx <;> subst hx <;> unfold addr <;> generalize i * (K-1) = q at * <;> split_ifs <;> first
    | (have := hf i (2 * (K - 1 - r) - K); omega)
    | (have := hf i (2 * (K - 1 - r) + 1 - K); omega)
    | omega

lemma heap_val (N n K : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i c, f i c < N) (hK : 2 ≤ K)
    (i : ℕ) (hi : i < n) (l : Fin N) :
    ∀ r k, K ≤ k * 2^r → (k+1) * 2^r ≤ 2*K →
    ((heap N n K f).wires (List.ofFn fun x : Fin N => decide (x = l))).getD (addr N K f i k) false
      = decide (∃ c < (k+1)*2^r, k * 2^r ≤ c ∧ f i (c - K) = l.val) := by
  intro r
  induction r with
  | zero =>
    intro k h1 h2
    simp only [pow_zero, Nat.mul_one] at h1 h2 ⊢
    have ha : addr N K f i k = f i (k - K) := by simp [addr, h1]
    rw [ha, wires_input _ _ _ (by simp [hf]), unit_getD _ _ _ (hf _ _)]
    apply decide_eq_decide.mpr
    constructor
    · intro h; exact ⟨k, by omega, by omega, h⟩
    · rintro ⟨c, hc2, hc1, hc⟩
      have : c = k := by omega
      subst this; exact hc
  | succ r ih =>
    intro k h1 h2
    have hP : 1 ≤ 2^r := Nat.one_le_two_pow
    rw [pow_succ] at h1 h2 ⊢
    generalize 2^r = P at h1 h2 hP ih ⊢
    have e1 : k * (P*2) = 2*(k*P) := by ring
    have e2 : (k+1) * (P*2) = 2*(k*P) + 2*P := by ring
    have e3 : (2*k) * P = 2*(k*P) := by ring
    have e4 : (2*k+1) * P = 2*(k*P) + P := by ring
    have e5 : (2*k+1+1) * P = 2*(k*P) + 2*P := by ring
    rw [e1] at h1; rw [e2] at h2; rw [e1, e2]
    have hk : k ≤ k*P := Nat.le_mul_of_pos_right k hP
    have hkK : k < K := by omega
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at h1; omega
      · exact h
    have hA : addr N K f i k = N + (i*(K-1) + (K-1-k)) := by
      simp only [addr, show ¬ K ≤ k by omega, ite_false]; omega
    have hj : i*(K-1) + (K-1-k) < n*(K-1) := idx_lt _ _ _ _ hi hk1 (by omega)
    have hlen : (List.ofFn fun x : Fin N => decide (x = l)).length = N := by simp
    have hg := wires_getD_gate (heap N n K f) (List.ofFn fun x : Fin N => decide (x = l))
      (i*(K-1) + (K-1-k)) (by rw [heap_len]; exact hj) (by rw [hlen]; exact heap_rb N n K f hf hK)
    rw [hlen] at hg
    rw [hA, hg, heap_gateAt _ _ _ _ _ hj, hgate_at _ _ _ _ _ hk1 (by omega)]
    have ih1 := ih (2*k) (by rw [e3]; omega) (by rw [e4]; omega)
    have ih2 := ih (2*k+1) (by rw [e4]; omega) (by rw [e5]; omega)
    simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id, Bool.or_false]
    rw [ih1, ih2, e3, e4, e5]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    generalize k*P = a at *
    constructor
    · rintro (⟨c, hc2, hc1, hc⟩ | ⟨c, hc2, hc1, hc⟩) <;> exact ⟨c, by omega, by omega, hc⟩
    · rintro ⟨c, hc2, hc1, hc⟩
      by_cases hc' : c < 2*a + P
      · exact Or.inl ⟨c, hc', hc1, hc⟩
      · exact Or.inr ⟨c, hc2, by omega, hc⟩

lemma heap_root (N n h : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i c, f i c < N) (hh : 1 ≤ h)
    (i : ℕ) (hi : i < n) (l : Fin N) :
    ((heap N n (2^h) f).wires (List.ofFn fun x : Fin N => decide (x = l))).getD
      (N + i*(2^h-1) + (2^h-1-1)) false = decide (∃ c < 2^h, f i c = l.val) := by
  have hK : 2 ≤ 2^h := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have := heap_val N n (2^h) f hf hK i hi l h 1 (by simp) (by omega)
  have ha : addr N (2^h) f i 1 = N + i*(2^h-1) + (2^h-1-1) := by
    simp only [addr, show ¬ 2^h ≤ 1 by omega, ite_false]
  rw [ha] at this; rw [this]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨c, h2, h1, hc⟩; exact ⟨c - 2^h, by omega, hc⟩
  · rintro ⟨c, hc, hfc⟩
    exact ⟨c + 2^h, by omega, by omega, by simpa using hfc⟩

def level (N h : ℕ) (w : ℕ) : ℕ :=
  if w < N then 0 else h - Nat.log 2 (2^h-1 - (w-N) % (2^h-1))

lemma heap_shallow (N n h : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i c, f i c < N) (hh : 1 ≤ h) :
    ∀ j < (heap N n (2^h) f).size, level N h (N+j) ≤ h ∧
      ∀ w ∈ (gateAt (heap N n (2^h) f) j).inputs, level N h w < level N h (N+j) := by
  intro j hj
  have hK : 2 ≤ 2^h := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  have hj' : j < n*(2^h-1) := by simpa [Circuit.size, heap_len] using hj
  rw [heap_gateAt _ _ _ _ _ hj']
  obtain ⟨i, k, hk1, hkM, rfl⟩ : ∃ i k, 1 ≤ k ∧ k ≤ 2^h-1 ∧ j = i*(2^h-1) + (2^h-1-k) := by
    refine ⟨j/(2^h-1), 2^h-1 - j%(2^h-1), ?_, ?_, ?_⟩
    · have := Nat.mod_lt j (show 0 < 2^h-1 by omega); omega
    · omega
    · have := Nat.mod_lt j (show 0 < 2^h-1 by omega)
      have := Nat.div_add_mod' j (2^h-1); omega
  have hlog : Nat.log 2 k < h := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hlev : level N h (N + (i*(2^h-1) + (2^h-1-k))) = h - Nat.log 2 k := by
    obtain ⟨_, h2⟩ := idx (2^h-1) i k hk1 hkM
    simp only [level, show ¬ N + (i*(2^h-1) + (2^h-1-k)) < N by omega, ite_false,
      Nat.add_sub_cancel_left, h2, show 2^h-1-(2^h-1-k) = k by omega]
  rw [hlev, hgate_at _ _ _ _ _ hk1 hkM]
  refine ⟨Nat.sub_le _ _, ?_⟩
  intro w hw
  have key : ∀ c, k < c → c / 2 = k → level N h (addr N (2^h) f i c) < h - Nat.log 2 k := by
    intro c hc hc2
    unfold addr
    split_ifs with hKc
    · have := hf i (c - 2^h)
      simp only [level, this, ite_true]; omega
    · obtain ⟨_, h2⟩ := idx (2^h-1) i c (by omega) (by omega)
      have hl : Nat.log 2 c = Nat.log 2 k + 1 := by
        rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), hc2]
      simp only [level, show ¬ N + i*(2^h-1) + (2^h-1-c) < N by omega, ite_false,
        show N + i*(2^h-1) + (2^h-1-c) - N = i*(2^h-1) + (2^h-1-c) by omega, h2,
        show 2^h-1-(2^h-1-c) = c by omega, hl]
      omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact key _ (by omega) (by omega)
  · exact key _ (by omega) (by omega)

lemma getD_mem (L : List ℕ) (hL : L ≠ []) (c : ℕ) : L.getD c (L.headD 0) ∈ L := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hc : c < L.length
  · rw [List.getElem?_eq_getElem hc]; exact List.getElem_mem hc
  · rw [List.getElem?_eq_none (by omega)]
    cases L with
    | nil => exact absurd rfl hL
    | cons a L' => simp

lemma getD_surj (L : List ℕ) (K : ℕ) (hL : L.length ≤ K) (x : ℕ) (hx : x ∈ L) :
    ∃ c < K, L.getD c (L.headD 0) = x := by
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
  exact ⟨c, by omega, by simp [List.getD_eq_getElem?_getD, hc]⟩

lemma exists_circ (n h : ℕ) (hn : 1 ≤ n) (hh : 1 ≤ h) (A : Fin n → Finset (Fin n)) (hmem : ∀ i, i ∈ A i)
    (hcard : ∀ i, (A i).card ≤ 2^h) :
    ∃ C : Circuit, (ReadsBack (2*n) C ∧ (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ (b : Bool) (i : Fin n), ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ A i, l.val = 2*j.val + (if j = i then 1 else 0))) ∧
      (∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
        ∀ j < C.size, level (2*n+j) ≤ h ∧ ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)) := by
  let Sset : Fin n → Finset ℕ := fun i => (A i).image (fun j => 2*j.val + if j = i then 1 else 0)
  have hS : ∀ i, Sset i ≠ ∅ := by
    intro i; apply Finset.nonempty_iff_ne_empty.mp
    exact ⟨_, Finset.mem_image_of_mem _ (hmem i)⟩
  have hSlt : ∀ i, ∀ x ∈ Sset i, x < 2*n := by
    intro i x hx
    simp only [Sset, Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    have := j.isLt; split_ifs <;> omega
  have hL : ∀ i, (Sset i).toList ≠ [] := by
    intro i hc; apply hS i; rw [← Finset.toList_eq_nil]; exact hc
  let f : ℕ → ℕ → ℕ := fun i c =>
    if hi : i < n then (Sset ⟨i, hi⟩).toList.getD c ((Sset ⟨i, hi⟩).toList.headD 0) else 0
  have hf : ∀ i c, f i c < 2*n := by
    intro i c
    simp only [f]
    split_ifs with hi
    · exact hSlt _ _ (Finset.mem_toList.mp (getD_mem _ (hL _) c))
    · omega
  have hK : 2 ≤ 2^h := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hh
  refine ⟨heap (2*n) n (2^h) f, ⟨heap_rb _ _ _ f hf hK, ?_, ?_⟩, ⟨level (2*n) h, ?_, heap_shallow _ _ _ f hf hh⟩⟩
  · intro g hg
    simp only [heap, List.mem_ofFn] at hg
    obtain ⟨j, rfl⟩ := hg
    simp [hgate]
  · intro b i
    refine ⟨2*n + i.val*(2^h-1) + (2^h-1-1), ?_, ?_⟩
    · have := idx_lt (2^h-1) n i.val 1 i.isLt le_rfl (by omega)
      simp only [Circuit.size, heap_len]; omega
    · intro l
      rw [heap_root _ _ _ f hf hh _ i.isLt l]
      apply decide_eq_decide.mpr
      have hfi : ∀ c, f i.val c = (Sset i).toList.getD c ((Sset i).toList.headD 0) := by
        intro c; simp [f, i.isLt]
      simp only [hfi]
      constructor
      · rintro ⟨c, _, hc⟩
        have := getD_mem _ (hL i) c
        rw [hc, Finset.mem_toList] at this
        simp only [Sset, Finset.mem_image] at this
        obtain ⟨j, hj, hj2⟩ := this
        exact ⟨j, hj, hj2.symm⟩
      · rintro ⟨j, hj, hj2⟩
        apply getD_surj _ _ (by rw [Finset.length_toList]; exact (Finset.card_image_le).trans (hcard i))
        rw [Finset.mem_toList]
        simp only [Sset, Finset.mem_image]
        exact ⟨j, hj, hj2.symm⟩
  · intro w hw; simp [level, hw]

def beats (t : ℕ) (S : Finset (Finset ℕ)) (z x : ℕ) : Bool :=
  if z/2 = x/2 then decide (z % 2 = 0)
  else if z/2 = t then decide (x % 2 = 0)
  else if x/2 = t then decide (z % 2 = 1)
  else decide ((z % 2 = x % 2 ↔ ({z/2, x/2} : Finset ℕ) ∈ S) ↔ z/2 < x/2)

def bank (n t : ℕ) (S : Finset (Finset ℕ)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun z => z = x ∨ beats t S z.val x.val = true)

lemma beats_total (t : ℕ) (S : Finset (Finset ℕ)) (x y : ℕ) (hxy : x ≠ y) (hx : x < 2*t+1)
    (hy : y < 2*t+1) : beats t S x y = true ∨ beats t S y x = true := by
  have hpc : ({y/2, x/2} : Finset ℕ) = {x/2, y/2} := Finset.pair_comm _ _
  unfold beats
  rw [hpc]
  split_ifs <;> simp only [decide_eq_true_eq] <;> try omega
  have e1 : (x/2 < y/2 ↔ ¬ y/2 < x/2) := by omega
  have e2 : (y%2 = x%2 ↔ x%2 = y%2) := eq_comm
  tauto

lemma indeg (n t : ℕ) (S : Finset (Finset ℕ)) (hn : n ≤ 2*t+1) (x : Fin n) :
    (Finset.univ.filter (fun z : Fin n => z ≠ x ∧ beats t S z.val x.val = true)).card ≤ t := by
  have hx := x.isLt
  let c := if x.val % 2 = 0 then x.val/2 else t
  have hc : c ≤ t := by simp only [c]; split_ifs <;> omega
  calc _ ≤ ((Finset.range (t+1)).erase c).card := by
        apply Finset.card_le_card_of_injOn (fun z : Fin n => z.val/2)
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
          obtain ⟨hzx, hb⟩ := hz
          have hzx' : z.val ≠ x.val := fun h => hzx (Fin.ext h)
          have hz := z.isLt
          simp only [Finset.coe_erase, Finset.coe_range, Set.mem_diff, Set.mem_Iio,
            Set.mem_singleton_iff]
          refine ⟨by omega, ?_⟩
          simp only [c]
          unfold beats at hb
          split_ifs at hb ⊢ <;> simp only [decide_eq_true_eq] at hb <;> omega
        · intro z1 hz1 z2 hz2 he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz1 hz2
          simp only at he
          apply Fin.ext
          by_contra hne
          have h1 := z1.isLt
          have h2 := z2.isLt
          obtain ⟨hzx1, hb1⟩ := hz1
          obtain ⟨hzx2, hb2⟩ := hz2
          have hzx1' : z1.val ≠ x.val := fun h => hzx1 (Fin.ext h)
          have hzx2' : z2.val ≠ x.val := fun h => hzx2 (Fin.ext h)
          unfold beats at hb1 hb2
          rw [he] at hb1
          have hpar : (z1.val % 2 = x.val % 2 ↔ ¬ z2.val % 2 = x.val % 2) := by omega
          split_ifs at hb1 hb2 <;> simp only [decide_eq_true_eq] at hb1 hb2 <;> first | omega | tauto
    _ = t := by
        rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_range]; simp

lemma bank_card (n t : ℕ) (S : Finset (Finset ℕ)) (hn : n ≤ 2*t+1) (x : Fin n) :
    (bank n t S x).card ≤ t + 1 := by
  have hsub : bank n t S x ⊆ insert x
      (Finset.univ.filter (fun z : Fin n => z ≠ x ∧ beats t S z.val x.val = true)) := by
    intro z hz
    simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : z = x
    · exact Or.inl h
    · exact Or.inr ⟨h, hz.resolve_left h⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ + 1 := Finset.card_insert_le _ _
    _ ≤ t + 1 := by have := indeg n t S hn x; omega

lemma beats_pair (t : ℕ) (S : Finset (Finset ℕ)) (p q : ℕ) (hpq : p < q) (hq : q < t) :
    beats t S (2*q) (2*p) = true ↔ ({p, q} : Finset ℕ) ∉ S := by
  have e1 : 2*q/2 = q := by omega
  have e2 : 2*p/2 = p := by omega
  have e3 : 2*q%2 = 0 := by omega
  have e4 : 2*p%2 = 0 := by omega
  simp only [beats, e1, e2, e3, e4, if_neg (show q ≠ p by omega), if_neg (show q ≠ t by omega),
    if_neg (show p ≠ t by omega), decide_eq_true_eq, Finset.pair_comm q p]
  have : ¬ q < p := by omega
  tauto

lemma bank_inj (n t : ℕ) (hn : 2*t ≤ n) :
    Set.InjOn (bank n t) ↑((Finset.range t).powersetCard 2).powerset := by
  intro S hS S' hS' he
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset] at hS hS'
  have key : ∀ p q, p < q → q < t → (({p, q} : Finset ℕ) ∈ S ↔ ({p, q} : Finset ℕ) ∈ S') := by
    intro p q hpq hq
    have hb := congrArg (fun B => (⟨2*q, by omega⟩ : Fin n) ∈ B (⟨2*p, by omega⟩ : Fin n)) he
    simp only [bank, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      show 2*q ≠ 2*p by omega, false_or, eq_iff_iff] at hb
    rw [beats_pair t S p q hpq hq, beats_pair t S' p q hpq hq] at hb
    tauto
  ext e
  constructor
  · intro he1
    have hm := hS he1
    rw [Finset.mem_powersetCard] at hm
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hm.2
    have ha : a < t := by have := hm.1 (by simp : a ∈ ({a, b} : Finset ℕ)); simpa using this
    have hb : b < t := by have := hm.1 (by simp : b ∈ ({a, b} : Finset ℕ)); simpa using this
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact (key a b h hb).mp he1
    · rw [Finset.pair_comm] at he1 ⊢; exact (key b a h ha).mp he1
  · intro he1
    have hm := hS' he1
    rw [Finset.mem_powersetCard] at hm
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hm.2
    have ha : a < t := by have := hm.1 (by simp : a ∈ ({a, b} : Finset ℕ)); simpa using this
    have hb : b < t := by have := hm.1 (by simp : b ∈ ({a, b} : Finset ℕ)); simpa using this
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact (key a b h hb).mpr he1
    · rw [Finset.pair_comm] at he1 ⊢; exact (key b a h ha).mpr he1

def codeCirc (n s : ℕ) (g : Fin s → Fin (2*n+s) × Fin (2*n+s)) : Circuit :=
  ⟨List.ofFn (fun j => (⟨GateOp.or, [(g j).1.val, (g j).2.val]⟩ : Gate)), 0⟩

def lab (n : ℕ) (i j : Fin n) : Fin (2*n) :=
  ⟨2*j.val + (if j = i then 1 else 0), by have := j.isLt; split_ifs <;> omega⟩

def decode (n s : ℕ) (c : (Fin s → Fin (2*n+s) × Fin (2*n+s)) × (Fin n → Fin (2*n+s))) :
    Fin n → Finset (Fin n) :=
  fun i => Finset.univ.filter (fun j =>
    ((codeCirc n s c.1).wires (List.ofFn (fun h : Fin (2*n) => decide (h = lab n i j)))).getD
      (c.2 i).val false = true)

lemma lab_eq (n : ℕ) (i j j' : Fin n) :
    (lab n i j).val = 2*j'.val + (if j' = i then 1 else 0) ↔ j = j' := by
  constructor
  · intro h
    simp only [lab] at h
    by_cases h1 : j = i <;> by_cases h2 : j' = i
    · rw [h1, h2]
    · simp only [h1, h2, if_true, if_false] at h; omega
    · simp only [h1, h2, if_true, if_false] at h; omega
    · simp only [h1, h2, if_false] at h; exact Fin.ext (by omega)
  · rintro rfl; rfl

lemma decode_mem (n s : ℕ) (hn : 1 ≤ n) (A : Fin n → Finset (Fin n)) (C : Circuit)
    (hC : ReadsBack (2*n) C ∧ (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ (b : Bool) (i : Fin n), ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ A i, l.val = 2*j.val + (if j = i then 1 else 0)))
    (hs : C.size ≤ s) : A ∈ Finset.univ.image (decode n s) := by
  obtain ⟨hrb, hor, hw⟩ := hC
  choose w hwlt hwv using hw false
  let pad : List Gate := List.replicate (s - C.size) ⟨GateOp.or, [0, 0]⟩
  have hlen : (C.gates ++ pad).length = s := by
    simp only [List.length_append, List.length_replicate, pad]
    have : C.size = C.gates.length := rfl
    omega
  have hgate : ∀ j : Fin s, ∃ p : Fin (2*n+s) × Fin (2*n+s),
      (C.gates ++ pad)[j.val]'(by omega) = ⟨GateOp.or, [p.1.val, p.2.val]⟩ := by
    intro j
    by_cases hj : j.val < C.gates.length
    · rw [List.getElem_append_left hj]
      obtain ⟨hop, hl⟩ := hor _ (List.getElem_mem hj)
      have hga : gateAt C j.val = C.gates[j.val] := by
        simp [gateAt, List.getD_eq_getElem?_getD, hj]
      have hrd := hrb j.val hj
      rw [hga] at hrd
      revert hop hl hrd
      cases C.gates[j.val] with
      | mk op ins =>
        intro hop hl hrd
        simp only at hop hl hrd
        match ins, hl, hrd with
        | [a, b], _, hrd =>
          have ha := hrd a (by simp)
          have hb := hrd b (by simp)
          have hjs := j.isLt
          exact ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), by rw [hop]⟩
    · rw [List.getElem_append_right (by omega)]
      exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [pad]⟩
  choose g hg using hgate
  have hcirc : codeCirc n s g = ⟨C.gates ++ pad, 0⟩ := by
    simp only [codeCirc, Circuit.mk.injEq, and_true]
    apply List.ext_getElem (by simp [hlen])
    intro j h1 h2
    simp only [List.getElem_ofFn]
    exact (hg ⟨j, by simpa using h1⟩).symm
  let o : Fin n → Fin (2*n+s) := fun i => ⟨w i, by have := hwlt i; omega⟩
  refine Finset.mem_image.mpr ⟨(g, o), Finset.mem_univ _, ?_⟩
  funext i
  ext j
  simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, hcirc, o]
  rw [wires_append_getD C.gates pad 0 C.output _ _ (by simp only [List.length_ofFn]; exact hwlt i)]
  change (C.wires _).getD (w i) false = true ↔ _
  rw [hwv i (lab n i j), decide_eq_true_eq]
  constructor
  · rintro ⟨j', hj', he⟩
    rw [lab_eq] at he; rw [he]; exact hj'
  · intro hj; exact ⟨j, hj, (lab_eq n i j j).mpr rfl⟩

lemma code_card (n s : ℕ) :
    Fintype.card ((Fin s → Fin (2*n+s) × Fin (2*n+s)) × (Fin n → Fin (2*n+s))) =
      (2*n+s)^(2*s+n) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [pow_add, pow_mul, ← sq]

lemma pow_ge (h : ℕ) (h10 : 10 ≤ h) : 64*h ≤ 2^h := by
  induction h, h10 using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

lemma arith (n h : ℕ) (h10 : 10 ≤ h) (hlo : 2^h ≤ n) (hhi : n < 2^(h+1)) :
    2 * (2*n + n*n/(64*h))^(2*(n*n/(64*h)) + n) ≤ 2^((n/2).choose 2) := by
  have hs : n*n/(64*h) * (64*h) ≤ n*n := Nat.div_mul_le_self _ _
  generalize n*n/(64*h) = s at hs ⊢
  have hX := pow_ge h h10
  rw [pow_succ] at hhi
  have h2h : 2^(2*h) = 2^h * 2^h := by rw [two_mul, pow_add]
  generalize 2^h = X at hX hlo hhi h2h
  have hbase : 2*n + s ≤ 2^(2*h) := by
    rw [h2h]
    have e1 : s * 640 ≤ s * (64*h) := Nat.mul_le_mul_left s (by omega)
    have e2 : n * n < (X*2) * (X*2) := Nat.mul_lt_mul'' hhi hhi
    have e3 : 640 * X ≤ X * X := Nat.mul_le_mul_right X (by omega)
    nlinarith
  set t := n/2 with ht
  have ht1 : n ≤ 2*t+1 := by omega
  have ht2 : 2*t ≤ n := by omega
  have hexp : 2*h*(2*s+n) + 1 ≤ t.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
    have e1 : 64*h*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    have e2 : n*n ≤ (2*t+1)*(2*t+1) := Nat.mul_le_mul ht1 ht1
    have e3 : 64*h ≤ n := by omega
    clear_value t
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  calc 2 * (2*n+s)^(2*s+n) ≤ 2 * (2^(2*h))^(2*s+n) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase _)
    _ = 2^(2*h*(2*s+n)+1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ 2^(t.choose 2) := Nat.pow_le_pow_right (by norm_num) hexp

end PEqualNP.Outside.L_lib_1861_aux

open PEqualNP.Outside.L_lib_1861_aux

theorem PEqualNP.Outside.L_lib_1861 : (∀ n : Nat, 3 ≤ n →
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
  ∀ h : Nat, 10 ≤ h → 2^h ≤ n → n < 2^(h+1) →
  ∃ F : Finset (Fin n → Finset (Fin n)),
    2^((n/2).choose 2 - 1) ≤ F.card ∧
    ∀ A ∈ F, let M := fun (_ : Bool) => A
      fits M ∧ (∃ C, makes M C ∧ shallow C h) ∧
        ∀ C, makes M C → n*n < 64*h*C.size) := by
  intro n hn fits makes shallow h h10 hlo hhi
  classical
  have hh : 1 ≤ h := by omega
  have hb1 : 1 ≤ n := by omega
  have hhi' := hhi
  rw [pow_succ] at hhi'
  have ht1 : n ≤ 2*(n/2)+1 := by omega
  have ht2 : 2*(n/2) ≤ n := by omega
  have htX : n/2 + 1 ≤ 2^h := by omega
  let G := ((Finset.range (n/2)).powersetCard 2).powerset.image (bank n (n/2))
  have hG : G.card = 2^((n/2).choose 2) := by
    rw [Finset.card_image_of_injOn (bank_inj n (n/2) ht2), Finset.card_powerset,
      Finset.card_powersetCard, Finset.card_range]
  let good := fun A : Fin n → Finset (Fin n) => ∀ C, makes (fun _ => A) C → n*n < 64*h*C.size
  have hbad : (G.filter (fun A => ¬ good A)).card ≤
      (2*n + n*n/(64*h))^(2*(n*n/(64*h))+n) := by
    calc _ ≤ (Finset.univ.image (decode n (n*n/(64*h)))).card := by
          apply Finset.card_le_card
          intro A hA
          obtain ⟨_, hng⟩ := Finset.mem_filter.mp hA
          obtain ⟨C, hC⟩ := not_forall.mp hng
          obtain ⟨hC1, hC2⟩ := not_imp.mp hC
          refine decode_mem n _ hb1 A C hC1 ?_
          rw [Nat.le_div_iff_mul_le (by positivity), Nat.mul_comm]
          exact Nat.le_of_not_lt hC2
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by rw [Finset.card_univ, code_card]
  have harith := arith n h h10 hlo hhi
  have hsplit := Finset.card_filter_add_card_filter_not (s := G) (p := good)
  rw [hG] at hsplit
  have hpos : 1 ≤ (2*n + n*n/(64*h))^(2*(n*n/(64*h))+n) := Nat.one_le_pow _ _ (by positivity)
  have hCpos : (n/2).choose 2 ≠ 0 := by
    intro h0; rw [h0] at harith; simp at harith; omega
  have hpow : 2^((n/2).choose 2) = 2 * 2^((n/2).choose 2 - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨G.filter good, ?_, ?_⟩
  · linarith
  · intro A hA
    obtain ⟨hAG, hgood⟩ := Finset.mem_filter.mp hA
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hAG
    intro M
    refine ⟨?_, ?_, hgood⟩
    · intro i z hiz
      rcases beats_total (n/2) S z.val i.val (fun h => hiz (Fin.ext h).symm) (by omega) (by omega)
        with hb | hb
      · exact ⟨z, by simp [M, bank, hb], by simp [M, bank],
          iff_of_false (Ne.symm hiz) (fun h => h rfl)⟩
      · exact ⟨i, by simp [M, bank], by simp [M, bank, hb], iff_of_true rfl hiz⟩
    · exact exists_circ n h hb1 hh (bank n (n/2) S) (fun i => by simp [bank])
        (fun i => (bank_card n (n/2) S ht1 i).trans htX)
