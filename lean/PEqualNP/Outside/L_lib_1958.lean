import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1958_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover

def makesP (n : ℕ) (M : Bool → Fin n → Finset (Fin n)) (C : Circuit) : Prop :=
  ReadsBack (2*n) C ∧
    (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
    ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
        decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0))

def shallowP (n : ℕ) (C : Circuit) (h : ℕ) : Prop :=
  ∃ level : ℕ → ℕ, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)

def fitsP {n : ℕ} (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z)

def validP (n d h : ℕ) (M : Bool → Fin n → Finset (Fin n)) : Prop :=
  (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fitsP M ∧ ∃ C, makesP n M C ∧ shallowP n C h

def Good {n : ℕ} (d : ℕ) (B : Bool → Fin n → Finset (Fin n)) : Prop :=
  (∀ b i, i ∈ B b i ∧ (B b i).card = d+1) ∧ ∀ i z, i ≠ z → (z ∈ B false i ↔ i ∉ B true z)

def Tour {n : ℕ} (d : ℕ) (T : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, i ∈ T i ∧ (T i).card = d+1) ∧ ∀ i z, i ≠ z → (z ∈ T i ↔ i ∉ T z)

def cyc {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) : ℕ :=
  (((U ×ˢ U) ×ˢ U).filter (fun p : (Fin n × Fin n) × Fin n =>
    p.1.1 < p.1.2 ∧ p.1.2 < p.2 ∧ decide (p.1.2 ∈ T p.1.1) = decide (p.2 ∈ T p.1.2) ∧
      decide (p.2 ∈ T p.1.2) = decide (p.1.1 ∈ T p.2))).card

/-- tuples (i, j, x, y): i→j, i→x, x→j, j→y, y→i -/
def tupSet {n : ℕ} (T : Fin n → Finset (Fin n)) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun q => q.2.1 ∈ T q.1 ∧ q.1 ≠ q.2.1 ∧ q.2.2.1 ∈ T q.1 ∧ q.1 ≠ q.2.2.1 ∧
    q.2.1 ∈ T q.2.2.1 ∧ q.2.2.1 ≠ q.2.1 ∧ q.2.2.2 ∈ T q.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧
    q.1 ∈ T q.2.2.2 ∧ q.2.2.2 ≠ q.1)

def lostF {n : ℕ} (M B : Bool → Fin n → Finset (Fin n)) : ℕ :=
  Finset.univ.sum (fun i : Fin n => (M false i \ B false i).card + (M true i \ B true i).card)

def Rot {n : ℕ} (d : ℕ) (T : Fin n → Finset (Fin n)) (rank : Fin n ≃ Fin n) : Prop :=
  ∀ i j, i ≠ j → ((rank j).val + n - (rank i).val) % n ≤ d → j ∈ T i

def DefT {n : ℕ} (d : ℕ) (P T : Fin n → Finset (Fin n)) : Prop :=
  (∀ i, P i ⊆ T i) ∧ ∀ T', Tour d T' → (∀ i, P i ⊆ T' i) → T' = T

def costF {n : ℕ} (P : Fin n → Finset (Fin n)) : ℕ :=
  Finset.univ.sum (fun i : Fin n => ((P i).erase i).card)

-- wire folding helpers (copied pattern)
def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def WW (gs : List Gate) (w : List Bool) : List Bool := gs.foldl stepW w

theorem wires_WW (C : Circuit) (x : List Bool) : C.wires x = WW C.gates x := rfl

theorem WW_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    WW (g :: gs) w = WW gs (stepW w g) := rfl

theorem stepW_len (w : List Bool) (g : Gate) : (stepW w g).length = w.length + 1 := by
  simp [stepW]

theorem getD_app_lt' (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_ge' (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem stepW_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (stepW w g).getD i false = w.getD i false := getD_app_lt' w _ i h

theorem stepW_last (w : List Bool) (g : Gate) :
    (stepW w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [stepW, List.getD]

theorem WW_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (WW gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [WW_cons, ih (stepW w g) i (by rw [stepW_len]; omega)]
    exact getD_app_lt' w _ i hi

theorem WW_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (WW gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (WW gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [WW_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepW w g).length := by simp [stepW]
      rw [Nat.add_zero, WW_prefix gs (stepW w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [stepW_last w g]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, WW_prefix gs (stepW w g) i (by simp [stepW]; omega)]
        exact (stepW_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge' w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepW w g) j hj'
      have hl : (stepW w g).length = w.length + 1 := stepW_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem gateAt_eq' {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

theorem ofFn_getD' {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

/-- child wire of heap node `c` of tree `k` -/
def cw (N G : ℕ) (lf : ℕ → ℕ → ℕ) (k c : ℕ) : ℕ :=
  if c < G + 1 then N + (G * k + (G - c)) else lf k (c - (G + 1))

def treeGate (N G : ℕ) (lf : ℕ → ℕ → ℕ) (j : ℕ) : Gate :=
  ⟨GateOp.or, [cw N G lf (j / G) (2 * (G - j % G)), cw N G lf (j / G) (2 * (G - j % G) + 1)]⟩

def treeC (N K G : ℕ) (lf : ℕ → ℕ → ℕ) : Circuit :=
  ⟨(List.range (K * G)).map (treeGate N G lf), 0⟩

theorem treeC_len (N K G : ℕ) (lf : ℕ → ℕ → ℕ) : (treeC N K G lf).gates.length = K * G := by
  simp [treeC]

theorem treeC_gateAt (N K G : ℕ) (lf : ℕ → ℕ → ℕ) (j : ℕ) (hj : j < K * G) :
    gateAt (treeC N K G lf) j = treeGate N G lf j := by
  rw [gateAt_eq' (by rw [treeC_len]; exact hj)]
  simp [treeC]

theorem treeC_getElem (N K G : ℕ) (lf : ℕ → ℕ → ℕ) (j : ℕ) (hj : j < (treeC N K G lf).gates.length) :
    (treeC N K G lf).gates[j] = treeGate N G lf j := by
  simp [treeC]

theorem cw_lt (N G : ℕ) (lf : ℕ → ℕ → ℕ) (hlf : ∀ k t, lf k t < N) (j : ℕ) (hG : 0 < G)
    (c : ℕ) (hc : G - j % G < c) : cw N G lf (j / G) c < N + j := by
  unfold cw
  have hdm := Nat.div_add_mod j G
  have hmod := Nat.mod_lt j hG
  split_ifs with h1
  · generalize G * (j / G) = A at *
    omega
  · have := hlf (j / G) (c - (G + 1)); omega

theorem treeC_readsBack (N K G : ℕ) (lf : ℕ → ℕ → ℕ) (hlf : ∀ k t, lf k t < N) :
    ReadsBack N (treeC N K G lf) := by
  intro j hj i hi
  rw [treeC_len] at hj
  have hG : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h | h
    · subst h; simp at hj
    · exact h
  rw [treeC_gateAt N K G lf j hj] at hi
  simp only [treeGate, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hmod := Nat.mod_lt j hG
  rcases hi with rfl | rfl
  · exact cw_lt N G lf hlf j hG _ (by omega)
  · exact cw_lt N G lf hlf j hG _ (by omega)

/-- value of a heap node -/
theorem node_or (N K G : ℕ) (lf : ℕ → ℕ → ℕ) (hlf : ∀ k t, lf k t < N) (x : List Bool)
    (hx : x.length = N) (k : ℕ) (hk : k < K) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c < G + 1) :
    ((treeC N K G lf).wires x).getD (cw N G lf k c) false =
      (((treeC N K G lf).wires x).getD (cw N G lf k (2*c)) false ||
        ((treeC N K G lf).wires x).getD (cw N G lf k (2*c+1)) false) := by
  have hG : 0 < G := by omega
  set j := G * k + (G - c) with hjdef
  have hjlt : j < K * G := by
    have : G * k + G ≤ K * G := by
      have := Nat.mul_le_mul_left G (show k + 1 ≤ K by omega)
      rw [Nat.mul_add, Nat.mul_one] at this; rw [Nat.mul_comm K G]; exact this
    omega
  have hdiv : j / G = k := by
    rw [hjdef, Nat.add_comm, Nat.add_mul_div_left _ _ hG, Nat.div_eq_of_lt (by omega)]; simp
  have hmod : j % G = G - c := by
    rw [hjdef, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hcw : cw N G lf k c = N + j := by simp [cw, hc2, hjdef]
  rw [hcw, wires_WW]
  have hlen : j < (treeC N K G lf).gates.length := by rw [treeC_len]; exact hjlt
  have key := WW_gate (treeC N K G lf).gates x j hlen
  rw [hx] at key
  rw [key, treeC_getElem N K G lf j hlen]
  simp only [treeGate, hdiv, hmod, show G - (G - c) = c by omega, List.map_cons, List.map_nil]
  have h1 : cw N G lf k (2 * c) < N + j := by
    have := cw_lt N G lf hlf j hG (2*c) (by omega); rwa [hdiv] at this
  have h2 : cw N G lf k (2 * c + 1) < N + j := by
    have := cw_lt N G lf hlf j hG (2*c+1) (by omega); rwa [hdiv] at this
  rw [if_pos h1, if_pos h2]
  cases ((WW (treeC N K G lf).gates x).getD (cw N G lf k (2 * c)) false) <;>
    cases ((WW (treeC N K G lf).gates x).getD (cw N G lf k (2 * c + 1)) false) <;> rfl

theorem node_val (N K h : ℕ) (lf : ℕ → ℕ → ℕ) (hlf : ∀ k t, lf k t < N) (x : List Bool)
    (hx : x.length = N) (k : ℕ) (hk : k < K) :
    ∀ e m c, m + e = h → 2^m ≤ c → c < 2^(m+1) →
      ((treeC N K (2^h - 1) lf).wires x).getD (cw N (2^h - 1) lf k c) false =
        decide (∃ t < 2^e, x.getD (lf k (c * 2^e + t - 2^h)) false = true) := by
  have hQ : 2^h - 1 + 1 = 2^h := Nat.sub_add_cancel (Nat.one_le_two_pow)
  intro e
  induction e with
  | zero =>
    intro m c hm h1 h2
    have hm' : m = h := by omega
    rw [hm'] at h1 h2
    have hc : ¬ c < 2^h - 1 + 1 := by rw [hQ]; omega
    have hcw : cw N (2^h - 1) lf k c = lf k (c - 2^h) := by
      unfold cw; rw [if_neg hc, hQ]
    rw [hcw, wires_WW, WW_prefix _ _ _ (by rw [hx]; exact hlf _ _)]
    simp only [pow_zero, Nat.mul_one]
    cases hv : x.getD (lf k (c - 2^h)) false
    · symm; rw [decide_eq_false_iff_not]
      rintro ⟨t, ht, hv'⟩
      have : t = 0 := by omega
      subst this; simp only [Nat.add_zero] at hv'; rw [hv] at hv'; exact absurd hv' (by simp)
    · symm; rw [decide_eq_true_iff]; exact ⟨0, by omega, by simpa using hv⟩
  | succ e ih =>
    intro m c hm h1 h2
    have hmh : m + 1 ≤ h := by omega
    have hpow : 2^(m+1) ≤ 2^h := Nat.pow_le_pow_right (by norm_num) hmh
    have hc1 : 1 ≤ c := le_trans Nat.one_le_two_pow h1
    have hc2 : c < 2^h - 1 + 1 := by rw [hQ]; omega
    rw [node_or N K (2^h-1) lf hlf x hx k hk c hc1 hc2]
    have e1 := ih (m+1) (2*c) (by omega) (by rw [pow_succ]; omega) (by rw [pow_succ, pow_succ] at *; omega)
    have e2 := ih (m+1) (2*c+1) (by omega) (by rw [pow_succ]; omega) (by rw [pow_succ, pow_succ] at *; omega)
    rw [e1, e2]
    have r1 : ∀ t, 2 * c * 2^e + t = c * 2^(e+1) + t := by intro t; rw [pow_succ]; ring
    have r2 : ∀ t, (2 * c + 1) * 2^e + t = c * 2^(e+1) + (2^e + t) := by intro t; rw [pow_succ]; ring
    simp only [r1, r2]
    have hp : 2^(e+1) = 2^e + 2^e := by rw [pow_succ]; ring
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨t, ht, hv⟩ | ⟨t, ht, hv⟩)
      · exact ⟨t, by omega, hv⟩
      · exact ⟨2^e + t, by omega, hv⟩
    · rintro ⟨t, ht, hv⟩
      by_cases hte : t < 2^e
      · exact Or.inl ⟨t, hte, hv⟩
      · refine Or.inr ⟨t - 2^e, by omega, ?_⟩
        rw [show 2^e + (t - 2^e) = t by omega]; exact hv

theorem tree_lemma (N K h : ℕ) (lf : ℕ → ℕ → ℕ) (hlf : ∀ k t, lf k t < N) :
    ∃ C : Circuit, ReadsBack N C ∧ (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      (∃ level : ℕ → ℕ, (∀ w < N, level w = 0) ∧
        ∀ j < C.size, level (N+j) ≤ h ∧ ∀ w ∈ (gateAt C j).inputs, level w < level (N+j)) ∧
      ∀ k < K, ∃ w < N + C.size, ∀ x : List Bool, x.length = N →
        (C.wires x).getD w false = decide (∃ t < 2^h, x.getD (lf k t) false = true) := by
  set G := 2^h - 1 with hG
  have hQ : G + 1 = 2^h := Nat.sub_add_cancel (Nat.one_le_two_pow)
  refine ⟨treeC N K G lf, treeC_readsBack N K G lf hlf, ?_, ?_, ?_⟩
  · intro g hg
    simp only [treeC, List.mem_map, List.mem_range] at hg
    obtain ⟨j, -, rfl⟩ := hg
    simp [treeGate]
  · refine ⟨fun w => if w < N then 0 else h - Nat.log 2 (G - (w - N) % G), fun w hw => by simp [hw],
      fun j hj => ?_⟩
    have hj' : j < K * G := by rw [Circuit.size, treeC_len] at hj; exact hj
    have hGpos : 0 < G := by
      rcases Nat.eq_zero_or_pos G with h0 | h0
      · rw [h0] at hj'; simp at hj'
      · exact h0
    have hmod := Nat.mod_lt j hGpos
    set p := G - j % G with hp
    have hp1 : 1 ≤ p := by omega
    have hpG : p < 2^h := by omega
    have hlogp : Nat.log 2 p < h := Nat.log_lt_of_lt_pow (by omega) hpG
    have hlev : (if N + j < N then 0 else h - Nat.log 2 (G - (N + j - N) % G)) = h - Nat.log 2 p := by
      rw [if_neg (by omega), show N + j - N = j by omega]
    beta_reduce
    rw [hlev]
    refine ⟨Nat.sub_le _ _, ?_⟩
    rw [treeC_gateAt N K G lf j hj']
    intro w hw
    simp only [treeGate, List.mem_cons, List.not_mem_nil, or_false] at hw
    have hcase : ∀ c, (c = 2 * p ∨ c = 2 * p + 1) → w = cw N G lf (j / G) c →
        (if w < N then 0 else h - Nat.log 2 (G - (w - N) % G)) < h - Nat.log 2 p := by
      intro c hc hwc
      have hlogc : Nat.log 2 c = Nat.log 2 p + 1 := by
        have hc2 : c / 2 = p := by omega
        rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega), hc2]
      unfold cw at hwc
      split_ifs at hwc with hcG
      · have hdm := Nat.div_add_mod j G
        have hwn : ¬ w < N := by omega
        rw [if_neg hwn]
        have hwm : (w - N) % G = G - c := by
          rw [hwc, show N + (G * (j / G) + (G - c)) - N = (G - c) + G * (j / G) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hwm, show G - (G - c) = c by omega, hlogc]
        omega
      · have : w < N := by rw [hwc]; exact hlf _ _
        rw [if_pos this]; omega
    rcases hw with hw | hw
    · exact hcase _ (Or.inl rfl) hw
    · exact hcase _ (Or.inr rfl) hw
  · intro k hk
    refine ⟨cw N G lf k 1, ?_, fun x hx => ?_⟩
    · unfold cw
      split_ifs with h1
      · have : G * k + G ≤ K * G := by
          have := Nat.mul_le_mul_left G (show k + 1 ≤ K by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; rw [Nat.mul_comm K G]; exact this
        rw [Circuit.size, treeC_len]; omega
      · have := hlf k (1 - (G+1)); omega
    · have := node_val N K h lf hlf x hx k hk h 0 1 (by omega) (by simp) (by simp)
      rw [this]
      simp only [Nat.one_mul]
      congr 1
      apply propext
      constructor
      · rintro ⟨t, ht, hv⟩; exact ⟨t, ht, by rwa [show 2^h + t - 2^h = t by omega] at hv⟩
      · rintro ⟨t, ht, hv⟩; exact ⟨t, ht, by rwa [show 2^h + t - 2^h = t by omega]⟩
theorem circuit_exists {n h : ℕ} (hn0 : 0 < n) (S : Bool → Fin n → Finset (Fin n))
    (hne : ∀ b i, i ∈ S b i) (hc : ∀ b i, (S b i).card ≤ 2^h) :
    ∃ C, makesP n S C ∧ shallowP n C h := by
  classical
  have hf : ∀ b i, ∃ f : ℕ → Fin n, (∀ t, f t ∈ S b i) ∧ ∀ j ∈ S b i, ∃ t < 2^h, f t = j := by
    intro b i
    refine ⟨fun t => (S b i).toList.getD t i, fun t => ?_, fun j hj => ?_⟩
    · show (S b i).toList.getD t i ∈ S b i
      by_cases ht : t < (S b i).toList.length
      · rw [List.getD_eq_getElem _ _ ht]
        exact Finset.mem_toList.1 (List.getElem_mem ht)
      · rw [List.getD_eq_default _ _ (by omega)]; exact hne b i
    · obtain ⟨t, ht, e⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hj)
      refine ⟨t, ?_, ?_⟩
      · have := hc b i; rw [Finset.length_toList] at ht; omega
      · show (S b i).toList.getD t i = j
        rw [List.getD_eq_getElem _ _ ht]; exact e
  choose f hf1 hf2 using hf
  let enc : Fin n → Fin n → ℕ := fun i j => 2 * j.val + (if j = i then 1 else 0)
  let lf : ℕ → ℕ → ℕ := fun k t => if hk : k / 2 < n then
      enc ⟨k/2, hk⟩ (f (decide (k % 2 = 1)) ⟨k/2, hk⟩ t) else 0
  have hlf : ∀ k t, lf k t < 2 * n := by
    intro k t
    simp only [lf]
    split_ifs with hk
    · simp only [enc]; have := (f (decide (k % 2 = 1)) ⟨k/2, hk⟩ t).isLt; split_ifs <;> omega
    · omega
  obtain ⟨C, hRB, hOr, hLev, hOut⟩ := tree_lemma (2*n) (2*n) h lf hlf
  refine ⟨C, ⟨hRB, hOr, fun b i => ?_⟩, hLev⟩
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * i.val + (if b then 1 else 0) := ⟨_, rfl⟩
  have hk2 : k / 2 = i.val := by rw [hk]; cases b <;> simp <;> omega
  have hkb : decide (k % 2 = 1) = b := by rw [hk]; cases b <;> simp <;> omega
  obtain ⟨w, hw, hval⟩ := hOut k (by rw [hk]; have := i.isLt; cases b <;> simp <;> omega)
  refine ⟨w, hw, fun l => ?_⟩
  rw [hval _ (by simp)]
  congr 1
  apply propext
  have hlfk : ∀ t, lf k t = enc i (f b i t) := by
    intro t
    have hk' : k / 2 < n := by rw [hk2]; exact i.isLt
    simp only [lf, dif_pos hk']
    have hi : (⟨k/2, hk'⟩ : Fin n) = i := Fin.ext hk2
    rw [hi, hkb]
  have hoh : ∀ t, (List.ofFn (fun h : Fin (2*n) => decide (h = l))).getD (lf k t) false = true ↔
      lf k t = l.val := by
    intro t
    rw [ofFn_getD' _ _ (hlf k t)]
    simp [Fin.ext_iff]
  constructor
  · rintro ⟨t, ht, hv⟩
    rw [hoh, hlfk] at hv
    exact ⟨f b i t, hf1 b i t, hv.symm⟩
  · rintro ⟨j, hj, hl⟩
    obtain ⟨t, ht, hft⟩ := hf2 b i j hj
    refine ⟨t, ht, ?_⟩
    rw [hoh, hlfk, hft]; exact hl.symm

theorem card_pairs1 {n : ℕ} (Q : Fin n → Fin n → Prop) [DecidableRel Q] :
    (((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      (fun p => Q p.1 p.2)).card = ∑ i, ((Finset.univ : Finset (Fin n)).filter (fun z => Q i z)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_product]

theorem valid_iff {n d h : ℕ} (hd : 2 ≤ d) (hn : n = 2*d+1) (hh : d+1 ≤ 2^h)
    (B : Bool → Fin n → Finset (Fin n)) : validP n d h B ↔ Good d B := by
  classical
  constructor
  · rintro ⟨hcard, hfit, -⟩
    have hcov : ∀ i z, i ≠ z → z ∈ B false i ∨ i ∈ B true z := by
      intro i z hiz
      obtain ⟨j, hj1, hj2, hj3⟩ := hfit i z hiz
      by_cases hji : j = i
      · subst hji; right; exact hj2
      · have : j = z := by by_contra hjz; exact hji (hj3.2 hjz)
        subst this; left; exact hj1
    let X := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      (fun p => p.1 ≠ p.2 ∧ p.2 ∈ B false p.1)
    let Y := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
      (fun p => p.1 ≠ p.2 ∧ p.1 ∈ B true p.2)
    have hO : (Finset.univ : Finset (Fin n)).offDiag.card = 2 * (n * d) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      subst hn
      have e : (2*d+1)*(2*d+1) = 2*((2*d+1)*d) + (2*d+1) := by ring
      rw [e, Nat.add_sub_cancel]
    have hsub : (Finset.univ : Finset (Fin n)).offDiag ⊆ X ∪ Y := by
      intro p hp
      have hp' := Finset.mem_offDiag.1 hp
      rcases hcov p.1 p.2 hp'.2.2 with h1 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨by simp, by simp⟩,
          hp'.2.2, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨by simp, by simp⟩,
          hp'.2.2, h1⟩)
    have hXc : X.card = ∑ i, ((B false i).erase i).card := by
      rw [card_pairs1 (fun a b => a ≠ b ∧ b ∈ B false a)]
      congr 1; ext i; congr 1; ext z; simp [Finset.mem_erase] <;> tauto
    have hYc : Y.card = ∑ z, ((B true z).erase z).card := by
      rw [card_pairs1 (fun a b => a ≠ b ∧ a ∈ B true b)]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      congr 1; ext z
      rw [← Finset.card_filter]
      congr 1; ext i; simp [Finset.mem_erase] <;> tauto
    have hle : ∀ b i, ((B b i).erase i).card ≤ d := by
      intro b i
      rw [Finset.card_erase_of_mem (hcard b i).1]; have := (hcard b i).2; omega
    have hsumle : ∀ b, ∑ i, ((B b i).erase i).card ≤ n * d := by
      intro b
      calc ∑ i, ((B b i).erase i).card ≤ ∑ _i : Fin n, d := Finset.sum_le_sum (fun i _ => hle b i)
        _ = n * d := by simp
    have hU := Finset.card_union_add_card_inter X Y
    have hOU := Finset.card_le_card hsub
    have hX1 := hsumle false
    have hY1 := hsumle true
    have hI : (X ∩ Y).card = 0 := by omega
    have hXe : ∑ i, ((B false i).erase i).card = ∑ _i : Fin n, d := by simp; omega
    have hYe : ∑ i, ((B true i).erase i).card = ∑ _i : Fin n, d := by simp; omega
    have hXe' := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle false i)).1 hXe
    have hYe' := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle true i)).1 hYe
    refine ⟨fun b i => ⟨(hcard b i).1, ?_⟩, fun i z hiz => ?_⟩
    · have e := Finset.card_erase_of_mem (hcard b i).1
      have hpos : 0 < (B b i).card := Finset.card_pos.2 ⟨i, (hcard b i).1⟩
      cases b
      · have := hXe' i (Finset.mem_univ _); omega
      · have := hYe' i (Finset.mem_univ _); omega
    · constructor
      · intro h1 h2
        have : (i, z) ∈ X ∩ Y := Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨by simp, hiz, h1⟩,
          Finset.mem_filter.2 ⟨by simp, hiz, h2⟩⟩
        rw [Finset.card_eq_zero] at hI; rw [hI] at this; simp at this
      · intro h2
        rcases hcov i z hiz with h1 | h1
        · exact h1
        · exact absurd h1 h2
  · intro hG
    refine ⟨fun b i => ⟨(hG.1 b i).1, (hG.1 b i).2.le⟩, fun i z hiz => ?_, ?_⟩
    · by_cases hz : z ∈ B false i
      · exact ⟨z, hz, (hG.1 true z).1, ⟨fun h => absurd h.symm hiz, fun h => absurd rfl h⟩⟩
      · have : i ∈ B true z := by
          by_contra hc; exact hz ((hG.2 i z hiz).2 hc)
        exact ⟨i, (hG.1 false i).1, this, ⟨fun _ => hiz, fun _ => rfl⟩⟩
    · exact circuit_exists (by omega) B (fun b i => (hG.1 b i).1) (fun b i => by rw [(hG.1 b i).2]; exact hh)
def inU {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) (a : Fin n) : ℕ :=
  (U.filter (fun x => a ∈ T x ∧ x ≠ a)).card

def outU {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) (a : Fin n) : ℕ :=
  (U.filter (fun x => x ∈ T a ∧ a ≠ x)).card

def cycP {n : ℕ} (T : Fin n → Finset (Fin n)) (a b c : Fin n) : Prop :=
  decide (b ∈ T a) = decide (c ∈ T b) ∧ decide (c ∈ T b) = decide (a ∈ T c)

instance cycP_dec {n : ℕ} (T : Fin n → Finset (Fin n)) (a b c : Fin n) : Decidable (cycP T a b c) :=
  inferInstanceAs (Decidable (decide (b ∈ T a) = decide (c ∈ T b) ∧
    decide (c ∈ T b) = decide (a ∈ T c)))

def eU {n : ℕ} (T : Fin n → Finset (Fin n)) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun y => y ∈ T j ∧ j ≠ y ∧ i ∈ T y ∧ y ≠ i)).card

theorem in_add_out {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) (U : Finset (Fin n))
    (a : Fin n) (ha : a ∈ U) : inU T U a + outU T U a = U.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha,
    ← Finset.card_filter_add_card_filter_not (s := U.erase a) (fun x => a ∈ T x)]
  unfold inU outU
  congr 1
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hxa, hax⟩
      exact ⟨⟨Ne.symm hax, hx⟩, fun h => (hT.2 x a (Ne.symm hax)).1 h hxa⟩
    · rintro ⟨⟨hxa, hx⟩, hn⟩
      refine ⟨hx, ?_, Ne.symm hxa⟩
      by_contra hc; exact hn ((hT.2 x a hxa).2 hc)

theorem sum_in_eq_out {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) :
    ∑ a ∈ U, inU T U a = ∑ a ∈ U, outU T U a := by
  unfold inU outU
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem six_orders {n : ℕ} (a b c : Fin n) :
    (if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0 : ℕ) =
      (if a < b ∧ b < c then 1 else 0) + (if a < c ∧ c < b then 1 else 0) +
      (if b < a ∧ a < c then 1 else 0) + (if b < c ∧ c < a then 1 else 0) +
      (if c < a ∧ a < b then 1 else 0) + (if c < b ∧ b < a then 1 else 0) := by
  simp only [ne_eq, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> omega

theorem cycP_rot {n : ℕ} (T : Fin n → Finset (Fin n)) (a b c : Fin n) :
    cycP T a b c ↔ cycP T b c a := by
  unfold cycP
  generalize decide (b ∈ T a) = p
  generalize decide (c ∈ T b) = q
  generalize decide (a ∈ T c) = r
  cases p <;> cases q <;> cases r <;> simp

theorem mem_flip {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {a b : Fin n} (hab : a ≠ b) :
    a ∈ T b ↔ b ∉ T a := by
  have h1 := hT.2 a b hab
  exact ⟨fun h hb => h1.1 hb h, fun h => by_contra (fun h' => h (h1.2 h'))⟩

theorem cycP_swap {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : cycP T a c b ↔ cycP T a b c := by
  have ha := mem_flip hT hab
  have hb := mem_flip hT hbc
  have hc := mem_flip hT (Ne.symm hac)
  unfold cycP
  simp only [hb, ha, hc]
  by_cases p : b ∈ T a <;> by_cases q : c ∈ T b <;> by_cases r : a ∈ T c <;> simp [p, q, r]

def DI {n : ℕ} (a b c : Fin n) : ℕ := if a ≠ b ∧ b ≠ c ∧ a ≠ c then 1 else 0

def CI {n : ℕ} (T : Fin n → Finset (Fin n)) (a b c : Fin n) : ℕ :=
  if (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ cycP T a b c then 1 else 0

def SI {n : ℕ} (T : Fin n → Finset (Fin n)) (a b c : Fin n) : ℕ :=
  if (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ a ∈ T b ∧ a ∈ T c then 1 else 0

def OI {n : ℕ} (T : Fin n → Finset (Fin n)) (a b c : Fin n) : ℕ :=
  if a < b ∧ b < c ∧ cycP T a b c then 1 else 0

theorem pointA {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) (a b c : Fin n) :
    DI a b c = CI T a b c + SI T a b c + SI T b a c + SI T c a b := by
  unfold DI CI SI
  by_cases hD : a ≠ b ∧ b ≠ c ∧ a ≠ c
  · obtain ⟨hab, hbc, hac⟩ := hD
    have ha := mem_flip hT hab
    have hb := mem_flip hT hbc
    have hc := mem_flip hT hac
    simp only [cycP, ha, hb, hc]
    have hba := Ne.symm hab
    have hcb := Ne.symm hbc
    have hca := Ne.symm hac
    by_cases p : b ∈ T a <;> by_cases q : c ∈ T b <;> by_cases r : c ∈ T a <;>
      simp [p, q, r, hab, hbc, hac, hba, hcb, hca]
  · have e1 : (if (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ cycP T a b c then 1 else 0 : ℕ) = 0 :=
      if_neg (fun h => hD h.1)
    have e2 : (if (a ≠ b ∧ b ≠ c ∧ a ≠ c) ∧ a ∈ T b ∧ a ∈ T c then 1 else 0 : ℕ) = 0 :=
      if_neg (fun h => hD h.1)
    have e3 : (if (b ≠ a ∧ a ≠ c ∧ b ≠ c) ∧ b ∈ T a ∧ b ∈ T c then 1 else 0 : ℕ) = 0 :=
      if_neg (fun h => hD ⟨Ne.symm h.1.1, h.1.2.2, h.1.2.1⟩)
    have e4 : (if (c ≠ a ∧ a ≠ b ∧ c ≠ b) ∧ c ∈ T a ∧ c ∈ T b then 1 else 0 : ℕ) = 0 :=
      if_neg (fun h => hD ⟨h.1.2.1, Ne.symm h.1.2.2, Ne.symm h.1.1⟩)
    rw [if_neg hD, e1, e2, e3, e4]

theorem pointB {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) (a b c : Fin n) :
    CI T a b c = OI T a b c + OI T a c b + OI T b a c + OI T b c a + OI T c a b + OI T c b a := by
  unfold CI OI
  by_cases hD : a ≠ b ∧ b ≠ c ∧ a ≠ c
  · obtain ⟨hab, hbc, hac⟩ := hD
    have e2 : cycP T a c b ↔ cycP T a b c := cycP_swap hT hab hbc hac
    have e4 : cycP T b c a ↔ cycP T a b c := (cycP_rot T a b c).symm
    have e5 : cycP T c a b ↔ cycP T a b c := cycP_rot T c a b
    have e3 : cycP T b a c ↔ cycP T a b c :=
      (cycP_swap hT hbc (Ne.symm hac) (Ne.symm hab)).trans e4
    have e6 : cycP T c b a ↔ cycP T a b c :=
      (cycP_swap hT (Ne.symm hac) hab (Ne.symm hbc)).trans e5
    simp only [e2, e3, e4, e5, e6]
    by_cases hP : cycP T a b c
    · simp only [hP, and_true]
      have := six_orders a b c
      rw [if_pos ⟨hab, hbc, hac⟩] at this ⊢
      exact this
    · simp [hP]
  · have hd' : a.val = b.val ∨ b.val = c.val ∨ a.val = c.val := by
      by_contra hc
      apply hD
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> apply hc <;> simp [e]
    rw [if_neg (fun h => hD h.1)]
    have z : ∀ (x y w : Fin n) (Q : Prop) [Decidable Q], (x.val < y.val → y.val < w.val → False) →
        (if x < y ∧ y < w ∧ Q then 1 else 0 : ℕ) = 0 := by
      intro x y w Q _ h; rw [if_neg]; rintro ⟨h1, h2, -⟩; exact h h1 h2
    rw [z a b c _ (by omega), z a c b _ (by omega), z b a c _ (by omega), z b c a _ (by omega),
      z c a b _ (by omega), z c b a _ (by omega)]

theorem sum3_swap12 {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f b a c = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c := Finset.sum_comm

theorem sum3_swap23 {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a c b = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c :=
  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

theorem sum3_rot1 {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f b c a = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c :=
  (sum3_swap12 s (fun x y z => f x z y)).trans (sum3_swap23 s f)

theorem sum3_rot2 {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f c a b = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c :=
  (sum3_swap23 s (fun x y z => f y x z)).trans (sum3_swap12 s f)

theorem sum3_rev {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Fin n → Fin n → ℕ) :
    ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f c b a = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a b c :=
  (sum3_rot1 s (fun x y z => f y x z)).trans (sum3_swap12 s f)

theorem cyc_eq_sumOI {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) :
    cyc T U = ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, OI T a b c := by
  unfold cyc OI
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
  try rfl

theorem SI_sum {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) (a : Fin n) :
    ∑ b ∈ U, ∑ c ∈ U, SI T a b c = inU T U a * inU T U a - inU T U a := by
  unfold inU
  rw [← Finset.offDiag_card]
  have e : (U.filter (fun x => a ∈ T x ∧ x ≠ a)).offDiag =
      (U ×ˢ U).filter (fun p => (a ≠ p.1 ∧ p.1 ≠ p.2 ∧ a ≠ p.2) ∧ a ∈ T p.1 ∧ a ∈ T p.2) := by
    ext ⟨b, c⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hb, hab, hba⟩, ⟨hc, hac, hca⟩, hbc⟩
      exact ⟨⟨hb, hc⟩, ⟨Ne.symm hba, hbc, Ne.symm hca⟩, hab, hac⟩
    · rintro ⟨⟨hb, hc⟩, ⟨hab, hbc, hac⟩, h1, h2⟩
      exact ⟨⟨hb, h1, Ne.symm hab⟩, ⟨hc, h2, Ne.symm hac⟩, hbc⟩
  rw [e, Finset.card_filter, Finset.sum_product]
  rfl

theorem DI_sum {n : ℕ} (U : Finset (Fin n)) :
    ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, DI a b c = U.card * (U.card - 1) * (U.card - 2) := by
  have h1 : ∀ a ∈ U, ∀ b ∈ U, ∑ c ∈ U, DI a b c = if a ≠ b then U.card - 2 else 0 := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; simp [DI]
    · rw [if_pos hab]
      unfold DI
      rw [← Finset.card_filter]
      have e : U.filter (fun c => a ≠ b ∧ b ≠ c ∧ a ≠ c) = (U.erase a).erase b := by
        ext c; simp only [Finset.mem_filter, Finset.mem_erase]; constructor
        · rintro ⟨hc, -, hbc, hac⟩; exact ⟨Ne.symm hbc, Ne.symm hac, hc⟩
        · rintro ⟨hbc, hac, hc⟩; exact ⟨hc, hab, Ne.symm hbc, Ne.symm hac⟩
      rw [e, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩),
        Finset.card_erase_of_mem ha]
      omega
  have h2 : ∀ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, DI a b c = (U.card - 1) * (U.card - 2) := by
    intro a ha
    rw [Finset.sum_congr rfl (h1 a ha), ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    congr 1
    have e : U.filter (fun b => a ≠ b) = U.erase a := by
      ext b; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩
    rw [e, Finset.card_erase_of_mem ha]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, Nat.mul_assoc]

theorem cyc_identity {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) (U : Finset (Fin n)) :
    6 * cyc T U + 3 * ∑ a ∈ U, (inU T U a * inU T U a - inU T U a) =
      U.card * (U.card - 1) * (U.card - 2) := by
  have hsplit : ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, DI a b c =
      ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, CI T a b c + ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, SI T a b c +
      ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, SI T b a c + ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, SI T c a b := by
    simp only [pointA hT, Finset.sum_add_distrib]
  have hCI : ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, CI T a b c = 6 * cyc T U := by
    simp only [pointB hT, Finset.sum_add_distrib]
    rw [sum3_swap23 U (OI T), sum3_swap12 U (OI T), sum3_rot1 U (OI T), sum3_rot2 U (OI T),
      sum3_rev U (OI T), ← cyc_eq_sumOI]
    ring
  rw [sum3_swap12 U (SI T), sum3_rot2 U (SI T), hCI, DI_sum U] at hsplit
  have hS : ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, SI T a b c = ∑ a ∈ U, (inU T U a * inU T U a - inU T U a) :=
    Finset.sum_congr rfl (fun a _ => SI_sum T U a)
  rw [hS] at hsplit
  omega

theorem tup_card {n : ℕ} (T : Fin n → Finset (Fin n)) :
    (tupSet T).card = ∑ i, ∑ j ∈ (T i).erase i, inU T ((T i).erase i) j * eU T i j := by
  classical
  unfold tupSet
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_subset (Finset.subset_univ ((T i).erase i))]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hA1 : j ∈ T i := (Finset.mem_erase.1 hj).2
    have hA2 : i ≠ j := Ne.symm (Finset.mem_erase.1 hj).1
    calc (∑ x, ∑ y, _) = ∑ x, if (x ∈ T i ∧ i ≠ x ∧ j ∈ T x ∧ x ≠ j) then eU T i j else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hB : x ∈ T i ∧ i ≠ x ∧ j ∈ T x ∧ x ≠ j
          · rw [if_pos hB, eU, Finset.card_filter]
            refine Finset.sum_congr rfl (fun y _ => ?_)
            obtain ⟨b1, b2, b3, b4⟩ := hB
            simp only [hA1, hA2, b1, b2, b3, b4, true_and, ne_eq, not_false_eq_true]
          · rw [if_neg hB]
            refine Finset.sum_eq_zero (fun y _ => ?_)
            rw [if_neg]; intro h; exact hB ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
      _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          congr 1
          unfold inU; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨Ne.symm h2, h1⟩, h3, h4⟩
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h2, Ne.symm h1, h3, h4⟩
  · intro j _ hj
    refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
    rw [if_neg]; intro h; exact hj (Finset.mem_erase.2 ⟨Ne.symm h.2.1, h.1⟩)

theorem vertex_identity {n d : ℕ} (hd : 2 ≤ d) {T : Fin n → Finset (Fin n)} (hT : Tour d T)
    (i : Fin n) :
    3 * (∑ j ∈ (T i).erase i, inU T ((T i).erase i) j * eU T i j) + 6 * cyc T ((T i).erase i) =
      d * (d - 1) * (d + 1) := by
  classical
  set U := (T i).erase i with hU
  have hUc : U.card = d := by
    rw [hU, Finset.card_erase_of_mem (hT.1 i).1, (hT.1 i).2]; rfl
  have hkm : ∀ j ∈ U, inU T U j + outU T U j = d - 1 := fun j hj => by
    rw [in_add_out hT U j hj, hUc]
  have hem : ∀ j ∈ U, eU T i j + outU T U j = d := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    have hjT : j ∈ T i := (Finset.mem_erase.1 hj).2
    have hiTj : i ∉ T j := (hT.2 i j (Ne.symm hji)).1 hjT
    have hcard : ((T j).erase j).card = d := by
      rw [Finset.card_erase_of_mem (hT.1 j).1, (hT.1 j).2]; rfl
    rw [← hcard, ← Finset.card_filter_add_card_filter_not (s := (T j).erase j) (fun y => y ∈ U),
      Nat.add_comm]
    unfold eU outU
    congr 1
    · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    · congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hU]
      constructor
      · rintro ⟨hy, hjy, hiy, hyi⟩
        refine ⟨⟨Ne.symm hjy, hy⟩, ?_⟩
        rintro ⟨-, hyT⟩; exact ((hT.2 y i hyi).1 hiy) hyT
      · rintro ⟨⟨hyj, hy⟩, hn⟩
        have hyi : y ≠ i := fun e => hiTj (e ▸ hy)
        refine ⟨hy, Ne.symm hyj, ?_, hyi⟩
        by_contra hc
        exact hn ⟨hyi, by by_contra hc2; exact hc ((hT.2 y i hyi).2 hc2)⟩
  have he : ∀ j ∈ U, eU T i j = inU T U j + 1 := fun j hj => by
    have := hkm j hj; have := hem j hj; omega
  have h1 : ∑ j ∈ U, inU T U j * eU T i j =
      ∑ j ∈ U, (inU T U j * inU T U j - inU T U j) + 2 * ∑ j ∈ U, inU T U j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [he j hj]
    have := Nat.le_mul_self (inU T U j)
    generalize inU T U j = k at *
    rw [Nat.mul_succ]
    generalize k * k = q at *
    omega
  have h2 : ∑ j ∈ U, inU T U j + ∑ j ∈ U, outU T U j = d * (d - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hkm, Finset.sum_const, hUc, smul_eq_mul]
  have h3 := sum_in_eq_out T U
  have h4 := cyc_identity hT U
  rw [hUc] at h4
  have h5 : d * (d - 1) * (d - 2) + 3 * (d * (d - 1)) = d * (d - 1) * (d + 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    rw [show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega]; ring
  rw [h1]
  generalize d * (d - 1) * (d + 1) = Z at *
  generalize d * (d - 1) * (d - 2) = X at *
  generalize d * (d - 1) = Y at *
  omega

theorem count_identity' {n d : ℕ} (hd : 2 ≤ d) (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)}
    (hT : Tour d T) :
    (tupSet T).card + 2 * Finset.univ.sum (fun i => cyc T ((T i).erase i)) =
      n*d*(d+1)*(d-1)/3 := by
  have h3 : 3 * ((tupSet T).card + 2 * ∑ i, cyc T ((T i).erase i)) =
      n * (d * (d - 1) * (d + 1)) := by
    rw [tup_card]
    have : ∀ i : Fin n, 3 * (∑ j ∈ (T i).erase i, inU T ((T i).erase i) j * eU T i j) +
        3 * (2 * cyc T ((T i).erase i)) = d * (d - 1) * (d + 1) := fun i => by
      have := vertex_identity hd hT i; omega
    rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have e : n*d*(d+1)*(d-1) = n * (d * (d - 1) * (d + 1)) := by ring
  rw [e, ← h3]
  omega
def sw {n : ℕ} (T : Fin n → Finset (Fin n)) (q : Fin n × Fin n × Fin n × Fin n) :
    Bool → Fin n → Finset (Fin n) :=
  fun b v => if b then
      (if v = q.2.2.1 then insert q.1 ((T v).erase q.2.1)
       else if v = q.2.2.2 then insert q.2.1 ((T v).erase q.1) else T v)
    else
      (if v = q.1 then insert q.2.2.2 ((T v).erase q.2.2.1)
       else if v = q.2.1 then insert q.2.2.1 ((T v).erase q.2.2.2) else T v)

theorem sw_f {n : ℕ} (T : Fin n → Finset (Fin n)) (i j x y v : Fin n) :
    sw T (i, j, x, y) false v = if v = i then insert y ((T v).erase x)
      else if v = j then insert x ((T v).erase y) else T v := rfl

theorem sw_t {n : ℕ} (T : Fin n → Finset (Fin n)) (i j x y v : Fin n) :
    sw T (i, j, x, y) true v = if v = x then insert i ((T v).erase j)
      else if v = y then insert j ((T v).erase i) else T v := rfl

theorem tup_mem {n : ℕ} {T : Fin n → Finset (Fin n)} {i j x y : Fin n} :
    (i, j, x, y) ∈ tupSet T ↔ j ∈ T i ∧ i ≠ j ∧ x ∈ T i ∧ i ≠ x ∧ j ∈ T x ∧ x ≠ j ∧
      y ∈ T j ∧ j ≠ y ∧ i ∈ T y ∧ y ≠ i := by
  simp only [tupSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_swap1 {n d : ℕ} {S : Finset (Fin n)} (hS : S.card = d + 1) {a c : Fin n} (ha : a ∈ S)
    (hc : c ∉ S) : (insert c (S.erase a)).card = d + 1 := by
  rw [Finset.card_insert_of_notMem (fun h => hc (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem ha, hS]
  omega

theorem sdiff_swap1 {n : ℕ} {S : Finset (Fin n)} {a c : Fin n} (ha : a ∈ S) (hc : c ∉ S) :
    S \ insert c (S.erase a) = {a} := by
  ext w
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hn⟩; by_contra hwa; exact hn (Or.inr ⟨hwa, hw⟩)
  · rintro rfl
    refine ⟨ha, fun h => ?_⟩
    rcases h with h | h
    · exact hc (h ▸ ha)
    · exact h.1 rfl

theorem good_sw {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {i j x y : Fin n}
    (hq : (i, j, x, y) ∈ tupSet T) : Good d (sw T (i, j, x, y)) := by
  rw [tup_mem] at hq
  obtain ⟨hji, hij, hxi, hix, hjx, hxj, hyj, hjy, hiy, hyi⟩ := hq
  have hxy : x ≠ y := by
    rintro rfl; exact (hT.2 x j hxj).1 hjx hyj
  have niTx : i ∉ T x := (hT.2 i x hix).1 hxi
  have nxTj : x ∉ T j := (hT.2 x j hxj).1 hjx
  have njTy : j ∉ T y := (hT.2 j y hjy).1 hyj
  have nyTi : y ∉ T i := (hT.2 y i hyi).1 hiy
  refine ⟨fun b v => ?_, fun u z huz => ?_⟩
  · cases b
    · rw [sw_f]
      by_cases h1 : v = i
      · rw [if_pos h1, h1]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hix, (hT.1 i).1⟩),
          card_swap1 (hT.1 i).2 hxi nyTi⟩
      · rw [if_neg h1]
        by_cases h2 : v = j
        · rw [if_pos h2, h2]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hjy, (hT.1 j).1⟩),
            card_swap1 (hT.1 j).2 hyj nxTj⟩
        · rw [if_neg h2]; exact hT.1 v
    · rw [sw_t]
      by_cases h1 : v = x
      · rw [if_pos h1, h1]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxj, (hT.1 x).1⟩),
          card_swap1 (hT.1 x).2 hjx niTx⟩
      · rw [if_neg h1]
        by_cases h2 : v = y
        · rw [if_pos h2, h2]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyi, (hT.1 y).1⟩),
            card_swap1 (hT.1 y).2 hiy njTy⟩
        · rw [if_neg h2]; exact hT.1 v
  · have htz := hT.2 u z huz
    rw [sw_f, sw_t]
    by_cases hu1 : u = i
    · subst hu1
      by_cases hz1 : z = x
      · subst hz1; simp [hxy, Ne.symm hxy]
      · by_cases hz2 : z = y
        · subst hz2; simp [hij, Ne.symm hij, hxy, Ne.symm hxy]
        · simp [hz1, hz2, htz]
    · by_cases hu2 : u = j
      · subst hu2
        by_cases hz1 : z = x
        · subst hz1; simp [hu1, Ne.symm hu1]
        · by_cases hz2 : z = y
          · subst hz2; simp [hxy, Ne.symm hxy, hu1, Ne.symm hu1]
          · simp [hz1, hz2, htz, hu1]
      · by_cases hz1 : z = x
        · subst hz1; simp [hu1, hu2, htz]
        · by_cases hz2 : z = y
          · subst hz2; simp [hu1, hu2, htz, hz1]
          · simp [hu1, hu2, hz1, hz2, htz]

theorem lost_sw {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {i j x y : Fin n}
    (hq : (i, j, x, y) ∈ tupSet T) (M : Bool → Fin n → Finset (Fin n)) (hMf : M false = T)
    (hMt : M true = T) : lostF M (sw T (i, j, x, y)) = 4 := by
  rw [tup_mem] at hq
  obtain ⟨hji, hij, hxi, hix, hjx, hxj, hyj, hjy, hiy, hyi⟩ := hq
  have hxy : x ≠ y := by rintro rfl; exact (hT.2 x j hxj).1 hjx hyj
  have niTx : i ∉ T x := (hT.2 i x hix).1 hxi
  have nxTj : x ∉ T j := (hT.2 x j hxj).1 hjx
  have njTy : j ∉ T y := (hT.2 j y hjy).1 hyj
  have nyTi : y ∉ T i := (hT.2 y i hyi).1 hiy
  unfold lostF
  rw [hMf, hMt, Finset.sum_add_distrib]
  have hf : ∑ v, (T v \ sw T (i, j, x, y) false v).card = 2 := by
    rw [Finset.sum_eq_add i j hij]
    · rw [sw_f, sw_f, if_pos rfl, if_neg (Ne.symm hij), if_pos rfl, sdiff_swap1 hxi nyTi,
        sdiff_swap1 hyj nxTj]
      simp
    · intro v _ hv; rw [sw_f, if_neg hv.1, if_neg hv.2, Finset.sdiff_self, Finset.card_empty]
    · intro h; exact absurd (Finset.mem_univ i) h
    · intro h; exact absurd (Finset.mem_univ j) h
  have ht : ∑ v, (T v \ sw T (i, j, x, y) true v).card = 2 := by
    rw [Finset.sum_eq_add x y hxy]
    · rw [sw_t, sw_t, if_pos rfl, if_neg (Ne.symm hxy), if_pos rfl, sdiff_swap1 hjx niTx,
        sdiff_swap1 hiy njTy]
      simp
    · intro v _ hv; rw [sw_t, if_neg hv.1, if_neg hv.2, Finset.sdiff_self, Finset.card_empty]
    · intro h; exact absurd (Finset.mem_univ x) h
    · intro h; exact absurd (Finset.mem_univ y) h
  rw [hf, ht]

theorem sw_inj {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) :
    Set.InjOn (sw T) (tupSet T : Set (Fin n × Fin n × Fin n × Fin n)) := by
  rintro ⟨i, j, x, y⟩ hq ⟨i', j', x', y'⟩ hq' heq
  rw [Finset.mem_coe, tup_mem] at hq hq'
  obtain ⟨hji, hij, hxi, hix, hjx, hxj, hyj, hjy, hiy, hyi⟩ := hq
  obtain ⟨hji', hij', hxi', hix', hjx', hxj', hyj', hjy', hiy', hyi'⟩ := hq'
  have nyTi : y ∉ T i := (hT.2 y i hyi).1 hiy
  have nxTj : x ∉ T j := (hT.2 x j hxj).1 hjx
  have nyTi' : y' ∉ T i' := (hT.2 y' i' hyi').1 hiy'
  have nxTj' : x' ∉ T j' := (hT.2 x' j' hxj').1 hjx'
  have hxy : x ≠ y := by rintro rfl; exact (hT.2 x j hxj).1 hjx hyj
  have hf : ∀ v, sw T (i, j, x, y) false v = sw T (i', j', x', y') false v := fun v => by rw [heq]
  have Bi : sw T (i, j, x, y) false i = insert y ((T i).erase x) := by rw [sw_f, if_pos rfl]
  have Bj : sw T (i, j, x, y) false j = insert x ((T j).erase y) := by
    rw [sw_f, if_neg (Ne.symm hij), if_pos rfl]
  have Bi' : sw T (i', j', x', y') false i' = insert y' ((T i').erase x') := by rw [sw_f, if_pos rfl]
  have Bj' : sw T (i', j', x', y') false j' = insert x' ((T j').erase y') := by
    rw [sw_f, if_neg (Ne.symm hij'), if_pos rfl]
  have mi : sw T (i, j, x, y) false i ≠ T i := by
    rw [Bi]; intro h; exact nyTi (h ▸ Finset.mem_insert_self y _)
  have mj : sw T (i, j, x, y) false j ≠ T j := by
    rw [Bj]; intro h; exact nxTj (h ▸ Finset.mem_insert_self x _)
  have mi' : sw T (i', j', x', y') false i' ≠ T i' := by
    rw [Bi']; intro h; exact nyTi' (h ▸ Finset.mem_insert_self y' _)
  have st : ∀ v, v ≠ i → v ≠ j → sw T (i, j, x, y) false v = T v := fun v h1 h2 => by
    rw [sw_f, if_neg h1, if_neg h2]
  have st' : ∀ v, v ≠ i' → v ≠ j' → sw T (i', j', x', y') false v = T v := fun v h1 h2 => by
    rw [sw_f, if_neg h1, if_neg h2]
  have hi : i = i' ∨ i = j' := by
    by_contra hc; push_neg at hc; exact mi (by rw [hf i, st' i hc.1 hc.2])
  have hi' : i' = i ∨ i' = j := by
    by_contra hc; push_neg at hc; exact mi' (by rw [← hf i', st i' hc.1 hc.2])
  have hjj : j = i' ∨ j = j' := by
    by_contra hc; push_neg at hc; exact mj (by rw [hf j, st' j hc.1 hc.2])
  have e1 : i = i' := by
    rcases hi with h | h
    · exact h
    · rcases hi' with h' | h'
      · exact h'.symm
      · exfalso
        exact (hT.2 i j hij).1 hji (by rw [h, ← h']; exact hji')
  have e2 : j = j' := by
    rcases hjj with h | h
    · exact absurd (h.trans e1.symm).symm hij
    · exact h
  subst e1 e2
  have Bii := hf i
  rw [Bi, Bi'] at Bii
  have e3 : x = x' := by
    by_contra hc
    have : x ∈ insert y' ((T i).erase x') := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hc, hxi⟩)
    rw [← Bii] at this
    rcases Finset.mem_insert.1 this with h | h
    · exact hxy h
    · exact (Finset.mem_erase.1 h).1 rfl
  have e4 : y = y' := by
    have : y ∈ insert y' ((T i).erase x') := by rw [← Bii]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd (Finset.mem_erase.1 h).2 nyTi
  subst e3 e4; rfl

theorem single_of {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) (hc : S.card = 1) :
    S = {a} := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hc
  rw [hb] at ha ⊢; rw [Finset.mem_singleton.1 ha]

theorem rebuild {n : ℕ} {S B : Finset (Fin n)} {a c : Fin n} (h1 : S \ B = {a}) (h2 : B \ S = {c}) :
    insert c (S.erase a) = B := by
  ext w
  have e1 := Finset.ext_iff.1 h1 w
  have e2 := Finset.ext_iff.1 h2 w
  simp only [Finset.mem_sdiff, Finset.mem_singleton] at e1 e2
  simp only [Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro (h | ⟨h, hS⟩)
    · exact (e2.2 h).1
    · by_contra hB; exact h (e1.1 ⟨hS, hB⟩)
  · intro hB
    by_cases hS : w ∈ S
    · right; exact ⟨fun h => (e1.2 h).2 hB, hS⟩
    · left; exact e2.1 ⟨hB, hS⟩

theorem rebuild0 {n : ℕ} {S B : Finset (Fin n)} (h1 : (S \ B).card = 0) (hc : S.card = B.card) :
    S = B := by
  have hsub : S ⊆ B := Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h1)
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

theorem sw_symm {n : ℕ} (T : Fin n → Finset (Fin n)) {i j x y : Fin n} (hij : i ≠ j) (hxy : x ≠ y) :
    sw T (j, i, y, x) = sw T (i, j, x, y) := by
  funext b v
  cases b
  · rw [sw_f, sw_f]
    by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp_all
  · rw [sw_t, sw_t]
    by_cases h1 : v = x <;> by_cases h2 : v = y <;> simp_all

theorem sw_surj {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T)
    (M : Bool → Fin n → Finset (Fin n)) (hMf : M false = T) (hMt : M true = T)
    (B : Bool → Fin n → Finset (Fin n)) (hB : Good d B) (hl : lostF M B = 4) :
    ∃ q ∈ tupSet T, sw T q = B := by
  classical
  have csd : ∀ b v, (T v \ B b v).card = (B b v \ T v).card := by
    intro b v
    have h1 := Finset.card_sdiff_add_card_inter (T v) (B b v)
    have h2 := Finset.card_sdiff_add_card_inter (B b v) (T v)
    rw [Finset.inter_comm] at h2
    rw [(hT.1 v).2] at h1; rw [(hB.1 b v).2] at h2; omega
  let r : Fin n → ℕ := fun v => (T v \ B false v).card
  let s : Fin n → ℕ := fun v => (T v \ B true v).card
  have hsum : ∑ v, r v + ∑ v, s v = 4 := by
    rw [← Finset.sum_add_distrib]; unfold lostF at hl; rw [hMf, hMt] at hl; exact hl
  have hrs : ∑ v, s v = ∑ v, r v := by
    have e1 : ∀ v, s v = ∑ z, if (z ∈ T v ∧ z ∉ B true v) then 1 else 0 := fun v => by
      show (T v \ B true v).card = _
      rw [← Finset.card_filter]; congr 1; ext z; simp
    have e2 : ∀ z, r z = ∑ v, if (v ∈ B false z ∧ v ∉ T z) then 1 else 0 := fun z => by
      show (T z \ B false z).card = _
      rw [csd false z, ← Finset.card_filter]; congr 1; ext v; simp
    rw [Finset.sum_congr rfl (fun v _ => e1 v), Finset.sum_congr rfl (fun z _ => e2 z),
      Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun v _ => ?_))
    have hiff : (z ∈ T v ∧ z ∉ B true v) ↔ (v ∈ B false z ∧ v ∉ T z) := by
      by_cases hvz : v = z
      · rw [hvz]; simp [(hB.1 true z).1, (hT.1 z).1]
      · rw [hT.2 v z hvz, hB.2 z v (Ne.symm hvz)]; tauto
    by_cases hP : z ∈ T v ∧ z ∉ B true v
    · rw [if_pos hP, if_pos (hiff.1 hP)]
    · rw [if_neg hP, if_neg (fun h => hP (hiff.2 h))]
  have hR : ∑ v, r v = 2 := by omega
  have hS : ∑ v, s v = 2 := by omega
  have two_le : ∀ (f : Fin n → ℕ) (a b : Fin n), a ≠ b → f a + f b ≤ ∑ v, f v := fun f a b hab => by
    rw [← Finset.sum_pair hab]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have three_le : ∀ (f : Fin n → ℕ) (a b c : Fin n), a ≠ b → c ≠ a → c ≠ b →
      f a + f b + f c ≤ ∑ v, f v := fun f a b c hab hca hcb => by
    have hc : c ∉ ({a, b} : Finset (Fin n)) := by simp [hca, hcb]
    have := Finset.sum_insert (f := f) hc
    rw [Finset.sum_pair hab] at this
    calc f a + f b + f c = ∑ v ∈ insert c {a, b}, f v := by rw [this]; ring
      _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, r i ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hi)
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (B false i \ T i).card by
    rw [← csd false i]; exact Nat.pos_of_ne_zero hi)
  rw [Finset.mem_sdiff] at hx hy
  obtain ⟨hxT, hxB⟩ := hx
  obtain ⟨hyB, hyT⟩ := hy
  have hix : i ≠ x := fun e => hxB (e ▸ (hB.1 false i).1)
  have hiy : i ≠ y := fun e => hyT (e ▸ (hT.1 i).1)
  have hxy : x ≠ y := fun e => hyT (e ▸ hxT)
  have iBx : i ∈ B true x := by by_contra hc; exact hxB ((hB.2 i x hix).2 hc)
  have niTx : i ∉ T x := (hT.2 i x hix).1 hxT
  have iTy : i ∈ T y := (hT.2 y i (Ne.symm hiy)).2 hyT
  have niBy : i ∉ B true y := (hB.2 i y hiy).1 hyB
  have sx : 1 ≤ s x := by
    show 1 ≤ (T x \ B true x).card
    rw [csd true x]; exact Finset.card_pos.2 ⟨i, Finset.mem_sdiff.2 ⟨iBx, niTx⟩⟩
  have sy : 1 ≤ s y := Finset.card_pos.2 ⟨i, Finset.mem_sdiff.2 ⟨iTy, niBy⟩⟩
  have sxy := two_le s x y hxy
  have sx1 : s x = 1 := by omega
  have sy1 : s y = 1 := by omega
  have s0 : ∀ v, v ≠ x → v ≠ y → s v = 0 := fun v h1 h2 => by
    have := three_le s x y v hxy h1 h2; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (T x \ B true x).card by
    show 0 < s x; omega)
  rw [Finset.mem_sdiff] at hj
  obtain ⟨hjT, hjB⟩ := hj
  have hxj : x ≠ j := fun e => hjB (e ▸ (hB.1 true x).1)
  have xBj : x ∈ B false j := (hB.2 j x (Ne.symm hxj)).2 hjB
  have nxTj : x ∉ T j := (hT.2 x j hxj).1 hjT
  have hij : i ≠ j := fun e => niTx (e ▸ hjT)
  have rj : 1 ≤ r j := by
    show 1 ≤ (T j \ B false j).card
    rw [csd false j]; exact Finset.card_pos.2 ⟨x, Finset.mem_sdiff.2 ⟨xBj, nxTj⟩⟩
  have rij := two_le r i j hij
  have ri1 : r i = 1 := by omega
  have rj1 : r j = 1 := by omega
  have r0 : ∀ v, v ≠ i → v ≠ j → r v = 0 := fun v h1 h2 => by
    have := three_le r i j v hij h1 h2; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.1 (show 0 < (T j \ B false j).card by
    show 0 < r j; omega)
  rw [Finset.mem_sdiff] at hw
  obtain ⟨hwT, hwB⟩ := hw
  have hjw : j ≠ w := fun e => hwB (e ▸ (hB.1 false j).1)
  have jBw : j ∈ B true w := by by_contra hc; exact hwB ((hB.2 j w hjw).2 hc)
  have njTw : j ∉ T w := (hT.2 j w hjw).1 hwT
  have sw1 : s w ≠ 0 := by
    show (T w \ B true w).card ≠ 0
    rw [csd true w]; exact (Finset.card_pos.2 ⟨j, Finset.mem_sdiff.2 ⟨jBw, njTw⟩⟩).ne'
  have hwy : w = y := by
    by_contra hc
    have hwx : w ≠ x := fun e => nxTj (e ▸ hwT)
    exact sw1 (s0 w hwx hc)
  subst hwy
  have hjy : j ≠ w := hjw
  have jBy : j ∈ B true w := jBw
  -- singleton descriptions
  have A1 : T i \ B false i = {x} := single_of (Finset.mem_sdiff.2 ⟨hxT, hxB⟩) ri1
  have A2 : B false i \ T i = {w} := single_of (Finset.mem_sdiff.2 ⟨hyB, hyT⟩) (by rw [← csd]; exact ri1)
  have A3 : T j \ B false j = {w} := single_of (Finset.mem_sdiff.2 ⟨hwT, hwB⟩) rj1
  have A4 : B false j \ T j = {x} := single_of (Finset.mem_sdiff.2 ⟨xBj, nxTj⟩) (by rw [← csd]; exact rj1)
  have A5 : T x \ B true x = {j} := single_of (Finset.mem_sdiff.2 ⟨hjT, hjB⟩) sx1
  have A6 : B true x \ T x = {i} := single_of (Finset.mem_sdiff.2 ⟨iBx, niTx⟩) (by rw [← csd]; exact sx1)
  have A7 : T w \ B true w = {i} := single_of (Finset.mem_sdiff.2 ⟨iTy, niBy⟩) sy1
  have A8 : B true w \ T w = {j} := single_of (Finset.mem_sdiff.2 ⟨jBw, njTw⟩) (by rw [← csd]; exact sy1)
  have hBeq : sw T (i, j, x, w) = B := by
    funext b v
    cases b
    · rw [sw_f]
      by_cases h1 : v = i
      · rw [if_pos h1, h1]; exact rebuild A1 A2
      · rw [if_neg h1]
        by_cases h2 : v = j
        · rw [if_pos h2, h2]; exact rebuild A3 A4
        · rw [if_neg h2]
          exact rebuild0 (r0 v h1 h2) (by rw [(hT.1 v).2, (hB.1 false v).2])
    · rw [sw_t]
      by_cases h1 : v = x
      · rw [if_pos h1, h1]; exact rebuild A5 A6
      · rw [if_neg h1]
        by_cases h2 : v = w
        · rw [if_pos h2, h2]; exact rebuild A7 A8
        · rw [if_neg h2]
          exact rebuild0 (s0 v h1 h2) (by rw [(hT.1 v).2, (hB.1 true v).2])
  have hwi : w ≠ i := Ne.symm hiy
  have hjwT : w ∈ T j := hwT
  by_cases hji : j ∈ T i
  · refine ⟨(i, j, x, w), ?_, hBeq⟩
    rw [tup_mem]
    exact ⟨hji, hij, hxT, hix, hjT, hxj, hjwT, hjy, iTy, hwi⟩
  · refine ⟨(j, i, w, x), ?_, by rw [sw_symm T hij hxy]; exact hBeq⟩
    rw [tup_mem]
    have iTj : i ∈ T j := (hT.2 j i (Ne.symm hij)).2 hji
    exact ⟨iTj, Ne.symm hij, hjwT, hjy, iTy, hwi, hxT, hix, hjT, hxj⟩

theorem F_card' {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T)
    (M : Bool → Fin n → Finset (Fin n)) (hMf : M false = T) (hMt : M true = T)
    (F : Finset (Bool → Fin n → Finset (Fin n)))
    (hF : ∀ B, B ∈ F ↔ Good d B ∧ lostF M B = 4) : F.card = (tupSet T).card := by
  classical
  have hFeq : F = (tupSet T).image (sw T) := by
    ext B
    rw [hF B, Finset.mem_image]
    constructor
    · rintro ⟨hG, hl⟩
      exact sw_surj hT M hMf hMt B hG hl
    · rintro ⟨⟨i, j, x, y⟩, hq, rfl⟩
      exact ⟨good_sw hT hq, lost_sw hT hq M hMf hMt⟩
  rw [hFeq, Finset.card_image_of_injOn (sw_inj hT)]
theorem sumCI {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) (U : Finset (Fin n)) :
    ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, CI T a b c = 6 * cyc T U := by
  simp only [pointB hT, Finset.sum_add_distrib]
  rw [sum3_swap23 U (OI T), sum3_swap12 U (OI T), sum3_rot1 U (OI T), sum3_rot2 U (OI T),
    sum3_rev U (OI T), ← cyc_eq_sumOI]
  ring

theorem noCyc {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U : Finset (Fin n)}
    (h0 : cyc T U = 0) {a b c : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : ¬ cycP T a b c := by
  intro hP
  have hs := sumCI hT U
  rw [h0, Nat.mul_zero] at hs
  have h1 := (Finset.sum_eq_zero_iff.1 hs) a ha
  have h2 := (Finset.sum_eq_zero_iff.1 h1) b hb
  have h3 := (Finset.sum_eq_zero_iff.1 h2) c hc
  unfold CI at h3
  rw [if_pos ⟨⟨hab, hbc, hac⟩, hP⟩] at h3
  exact one_ne_zero h3

theorem trans3 {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U : Finset (Fin n)}
    (h0 : cyc T U = 0) {a b c : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h1 : b ∈ T a) (h2 : c ∈ T b) : c ∈ T a := by
  by_contra h3
  have h4 : a ∈ T c := (mem_flip hT hac).2 h3
  exact noCyc hT h0 ha hb hc hab hbc hac (by simp [cycP, h1, h2, h4])

theorem score_lt {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U : Finset (Fin n)}
    (h0 : cyc T U = 0) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (h : b ∈ T a) :
    outU T U b < outU T U a := by
  unfold outU
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨b, Finset.mem_filter.2 ⟨hb, h, hab⟩, fun hm => (Finset.mem_filter.1 hm).2.2 rfl⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    obtain ⟨hxU, hxT, hbx⟩ := hx
    have hax : a ≠ x := by
      intro e; rw [← e] at hxT; exact (hT.2 a b hab).1 h hxT
    exact ⟨hxU, trans3 hT h0 ha hb hxU hab hbx hax h hxT, hax⟩

theorem score_iff {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U : Finset (Fin n)}
    (h0 : cyc T U = 0) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    b ∈ T a ↔ outU T U b < outU T U a := by
  constructor
  · exact score_lt hT h0 ha hb hab
  · intro h; by_contra hc
    have := score_lt hT h0 hb ha (Ne.symm hab) ((mem_flip hT hab).2 hc)
    omega

theorem score_bound {n : ℕ} (T : Fin n → Finset (Fin n)) (U : Finset (Fin n)) {a : Fin n}
    (ha : a ∈ U) : outU T U a < U.card := by
  unfold outU
  calc (U.filter (fun x => x ∈ T a ∧ a ≠ x)).card ≤ (U.erase a).card := by
        apply Finset.card_le_card; intro x hx
        rw [Finset.mem_filter] at hx; exact Finset.mem_erase.2 ⟨Ne.symm hx.2.2, hx.1⟩
    _ < U.card := Finset.card_erase_lt_of_mem ha

theorem score_inj {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U : Finset (Fin n)}
    (h0 : cyc T U = 0) : Set.InjOn (outU T U) U := by
  intro a ha b hb e
  by_contra hne
  by_cases h : b ∈ T a
  · have := score_lt hT h0 ha hb hne h; omega
  · have := score_lt hT h0 hb ha (Ne.symm hne) ((mem_flip hT hne).2 h); omega

theorem score_count {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U : Finset (Fin n)}
    (h0 : cyc T U = 0) (m : ℕ) (hm : m ≤ U.card) :
    (U.filter (fun b => outU T U b < m)).card = m := by
  have inj := score_inj hT h0
  have himg : U.image (outU T U) = Finset.range U.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hk
      exact Finset.mem_range.2 (score_bound T U ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn inj]
  calc (U.filter (fun b => outU T U b < m)).card
      = ((U.filter (fun b => outU T U b < m)).image (outU T U)).card :=
        (Finset.card_image_of_injOn (Set.InjOn.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
          inj)).symm
    _ = ((U.image (outU T U)).filter (fun k => k < m)).card := by rw [Finset.filter_image]
    _ = ((Finset.range U.card).filter (fun k => k < m)).card := by rw [himg]
    _ = m := by
        rw [show (Finset.range U.card).filter (fun k => k < m) = Finset.range m by
          ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        simp

theorem downset {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) {U D : Finset (Fin n)}
    (h0 : cyc T U = 0) (hDU : D ⊆ U)
    (hdown : ∀ b ∈ D, ∀ b' ∈ U, b' ∈ T b → b ≠ b' → b' ∈ D) :
    D = U.filter (fun b => outU T U b < D.card) := by
  have inj := score_inj hT h0
  have i1 : ∀ b ∈ D, outU T U b < D.card := by
    intro b hb
    by_contra hc
    have hbU := hDU hb
    have hsub : U.filter (fun b' => outU T U b' < outU T U b + 1) ⊆ D := by
      intro b' hb'
      rw [Finset.mem_filter] at hb'
      by_cases e : b' = b
      · rw [e]; exact hb
      · have hne : outU T U b' ≠ outU T U b := fun h => e (inj hb'.1 hbU h)
        exact hdown b hb b' hb'.1 ((score_iff hT h0 hbU hb'.1 (Ne.symm e)).2 (by omega)) (Ne.symm e)
    have := Finset.card_le_card hsub
    rw [score_count hT h0 _ (by have := score_bound T U hbU; omega)] at this
    omega
  have i2 : ∀ b ∈ U, outU T U b < D.card → b ∈ D := by
    intro b hbU hlt
    by_contra hbD
    have hsub : D ⊆ U.filter (fun b' => outU T U b' < outU T U b) := by
      intro b'' hb''
      have hne : b'' ≠ b := fun e => hbD (e ▸ hb'')
      refine Finset.mem_filter.2 ⟨hDU hb'', ?_⟩
      by_contra hc
      have hne2 : outU T U b'' ≠ outU T U b := fun h => hne (inj (hDU hb'') hbU h)
      exact hbD (hdown b'' hb'' b hbU ((score_iff hT h0 (hDU hb'') hbU hne).2 (by omega)) hne)
    have := Finset.card_le_card hsub
    rw [score_count hT h0 _ (le_of_lt (score_bound T U hbU))] at this
    omega
  ext b
  rw [Finset.mem_filter]
  exact ⟨fun hb => ⟨hDU hb, i1 b hb⟩, fun h => i2 b h.1 h.2⟩

theorem off_lin {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
  split_ifs with h
  · rw [show b + n - a = (b - a) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem rot_cyc0 {n d : ℕ} (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)} (hT : Tour d T)
    (rank : Fin n ≃ Fin n) (hr : Rot d T rank) (i : Fin n) : cyc T ((T i).erase i) = 0 := by
  have hrne : ∀ u w : Fin n, u ≠ w → (rank u).val ≠ (rank w).val :=
    fun u w h e => h (rank.injective (Fin.ext e))
  have hchar : ∀ u w, u ≠ w → (w ∈ T u ↔ ((rank w).val + n - (rank u).val) % n ≤ d) := by
    intro u w huw
    constructor
    · intro h; by_contra hc
      have hu := (rank u).isLt
      have hw := (rank w).isLt
      have hne := hrne u w huw
      have := hr w u (Ne.symm huw) (by
        rw [off_lin hu hw] at hc
        rw [off_lin hw hu]
        split_ifs at hc ⊢ <;> omega)
      exact (hT.2 u w huw).1 h this
    · exact hr u w huw
  unfold cyc
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨⟨a, b⟩, c⟩ hm ⟨hab, hbc, hP⟩
  simp only [Finset.mem_product, Finset.mem_erase] at hm
  obtain ⟨⟨⟨hai, haT⟩, ⟨hbi, hbT⟩⟩, ⟨hci, hcT⟩⟩ := hm
  simp only at hab hbc hP
  have hab' : a ≠ b := ne_of_lt hab
  have hbc' : b ≠ c := ne_of_lt hbc
  have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
  simp only [decide_eq_decide] at hP
  obtain ⟨hP1, hP2⟩ := hP
  have pa := (hchar i a (Ne.symm hai)).1 haT
  have pb := (hchar i b (Ne.symm hbi)).1 hbT
  have pc := (hchar i c (Ne.symm hci)).1 hcT
  have ri := (rank i).isLt
  have ra := (rank a).isLt
  have rb := (rank b).isLt
  have rc := (rank c).isLt
  have d1 := hrne a b hab'
  have d2 := hrne b c hbc'
  have d3 := hrne a c hac'
  have d4 := hrne a i hai
  have d5 := hrne b i hbi
  have d6 := hrne c i hci
  rw [off_lin ri ra] at pa
  rw [off_lin ri rb] at pb
  rw [off_lin ri rc] at pc
  by_cases hA : b ∈ T a
  · have hB := hP1.1 hA
    have hC := hP2.1 hB
    have e1 := (hchar a b hab').1 hA
    have e2 := (hchar b c hbc').1 hB
    have e3 := (hchar c a (Ne.symm hac')).1 hC
    rw [off_lin ra rb] at e1
    rw [off_lin rb rc] at e2
    rw [off_lin rc ra] at e3
    split_ifs at pa pb pc e1 e2 e3 <;> omega
  · have hB : c ∉ T b := fun h => hA (hP1.2 h)
    have hC : a ∉ T c := fun h => hB (hP2.2 h)
    have e1 : ¬ _ := fun h => hA ((hchar a b hab').2 h)
    have e2 : ¬ _ := fun h => hB ((hchar b c hbc').2 h)
    have e3 : ¬ _ := fun h => hC ((hchar c a (Ne.symm hac')).2 h)
    rw [off_lin ra rb] at e1
    rw [off_lin rb rc] at e2
    rw [off_lin rc ra] at e3
    split_ifs at pa pb pc e1 e2 e3 <;> omega

theorem cyc0_rot {n d : ℕ} (hd : 2 ≤ d) (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)}
    (hT : Tour d T) (h0 : ∀ i, cyc T ((T i).erase i) = 0) : ∃ rank : Fin n ≃ Fin n, Rot d T rank := by
  classical
  let v0 : Fin n := ⟨0, by omega⟩
  let P := (T v0).erase v0
  let Q := (T v0)ᶜ
  have hPc : P.card = d := by
    show ((T v0).erase v0).card = d
    rw [Finset.card_erase_of_mem (hT.1 v0).1, (hT.1 v0).2]; rfl
  have hQc : Q.card = d := by
    show ((T v0)ᶜ).card = d
    rw [Finset.card_compl, Fintype.card_fin, (hT.1 v0).2]; omega
  have memP : ∀ u, u ∈ P ↔ u ≠ v0 ∧ u ∈ T v0 := fun u => Finset.mem_erase
  have memQ : ∀ u, u ∈ Q ↔ u ∉ T v0 := fun u => Finset.mem_compl
  have hP0 : cyc T P = 0 := h0 v0
  obtain ⟨a0, ha0P, ha0s⟩ : ∃ a ∈ P, outU T P a = 0 := by
    have := score_count hT hP0 1 (by omega)
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [this]; norm_num)
    rw [Finset.mem_filter] at ha
    exact ⟨a, ha.1, by omega⟩
  have ha0 := (memP a0).1 ha0P
  have hQeq : (T a0).erase a0 = Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      rw [Finset.mem_erase] at hu
      obtain ⟨hua, huT⟩ := hu
      rw [memQ]
      intro huv
      by_cases huv0 : u = v0
      · rw [huv0] at huT
        exact (hT.2 v0 a0 (Ne.symm ha0.1)).1 ha0.2 huT
      · have : u ∈ P.filter (fun x => x ∈ T a0 ∧ a0 ≠ x) :=
          Finset.mem_filter.2 ⟨(memP u).2 ⟨huv0, huv⟩, huT, Ne.symm hua⟩
        have hpos : 0 < outU T P a0 := Finset.card_pos.2 ⟨u, this⟩
        omega
    · rw [hQc, Finset.card_erase_of_mem (hT.1 a0).1, (hT.1 a0).2]; omega
  have hQ0 : cyc T Q = 0 := by rw [← hQeq]; exact h0 a0
  -- cross lemma
  have cross : ∀ a ∈ P, ∀ b ∈ Q, (b ∈ T a ↔ outU T P a ≤ outU T Q b) := by
    intro a haP b hbQ
    have ha := (memP a).1 haP
    have hb := (memQ b).1 hbQ
    have hab : a ≠ b := fun e => hb (e ▸ ha.2)
    let D := Q.filter (fun b => a ∈ T b)
    have hDU : D ⊆ Q := Finset.filter_subset _ _
    have hdown : ∀ b ∈ D, ∀ b' ∈ Q, b' ∈ T b → b ≠ b' → b' ∈ D := by
      intro b1 hb1 b' hb'Q hb'T hne
      rw [Finset.mem_filter] at hb1
      refine Finset.mem_filter.2 ⟨hb'Q, ?_⟩
      have hb1' := (memQ b1).1 hb1.1
      have hb'' := (memQ b').1 hb'Q
      have hb1v : b1 ≠ v0 := fun e => hb1' (e ▸ (hT.1 v0).1)
      have hb'v : b' ≠ v0 := fun e => hb'' (e ▸ (hT.1 v0).1)
      have v0T : v0 ∈ T b1 := (hT.2 b1 v0 hb1v).2 hb1'
      have v0T' : v0 ∈ T b' := (hT.2 b' v0 hb'v).2 hb''
      have hav : v0 ≠ a := Ne.symm ha.1
      have hab' : a ≠ b' := fun e => hb'' (e ▸ ha.2)
      by_contra hc
      have hb'a : b' ∈ T a := (hT.2 a b' hab').2 hc
      apply noCyc hT (h0 b1) (a := v0) (b := a) (c := b')
        (Finset.mem_erase.2 ⟨Ne.symm hb1v, v0T⟩)
        (Finset.mem_erase.2 ⟨fun e => hb1' (e ▸ ha.2), hb1.2⟩)
        (Finset.mem_erase.2 ⟨Ne.symm hne, hb'T⟩) hav hab' (Ne.symm hb'v)
      simp [cycP, ha.2, hb'a, v0T']
    have hDc : D.card = outU T P a := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Q) (fun b => b ∈ T a)
      have h2 : (Q.filter (fun b => ¬ b ∈ T a)) = D := by
        ext u; simp only [Finset.mem_filter, D]
        constructor
        · rintro ⟨hu, hn⟩
          have hua : u ≠ a := fun e => (memQ u).1 hu (e ▸ ha.2)
          exact ⟨hu, (hT.2 u a hua).2 hn⟩
        · rintro ⟨hu, hn⟩
          have hua : u ≠ a := fun e => (memQ u).1 hu (e ▸ ha.2)
          exact ⟨hu, (hT.2 u a hua).1 hn⟩
      have h3 : (Q.filter (fun b => b ∈ T a)).card + outU T P a = d := by
        have h4 := Finset.card_filter_add_card_filter_not (s := (T a).erase a) (fun u => u ∈ T v0)
        rw [Finset.card_erase_of_mem (hT.1 a).1, (hT.1 a).2] at h4
        have e1 : ((T a).erase a).filter (fun u => u ∈ T v0) = P.filter (fun x => x ∈ T a ∧ a ≠ x) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_erase, memP]
          constructor
          · rintro ⟨⟨hua, huT⟩, huv⟩
            refine ⟨⟨?_, huv⟩, huT, Ne.symm hua⟩
            intro e; rw [e] at huT; exact (hT.2 v0 a (Ne.symm ha.1)).1 ha.2 huT
          · rintro ⟨⟨-, huv⟩, huT, hau⟩; exact ⟨⟨Ne.symm hau, huT⟩, huv⟩
        have e2 : ((T a).erase a).filter (fun u => ¬ u ∈ T v0) = Q.filter (fun b => b ∈ T a) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_erase, memQ]
          constructor
          · rintro ⟨⟨-, huT⟩, huv⟩; exact ⟨huv, huT⟩
          · rintro ⟨huv, huT⟩; exact ⟨⟨fun e => huv (e ▸ ha.2), huT⟩, huv⟩
        rw [e1, e2] at h4
        unfold outU; omega
      rw [h2, hQc] at h1
      omega
    have hDeq := downset hT hQ0 hDU hdown
    rw [hDc] at hDeq
    constructor
    · intro h
      by_contra hc
      have : b ∈ D := by rw [hDeq]; exact Finset.mem_filter.2 ⟨hbQ, by omega⟩
      rw [Finset.mem_filter] at this
      exact (hT.2 a b hab).1 h this.2
    · intro h
      by_contra hc
      have hbD : b ∈ D := Finset.mem_filter.2 ⟨hbQ, (hT.2 b a (Ne.symm hab)).2 hc⟩
      rw [hDeq, Finset.mem_filter] at hbD
      omega
  -- the rank function
  obtain ⟨rk, hrk_def⟩ : ∃ rk : Fin n → ℕ, ∀ u, rk u = if u = v0 then 0 else
      if u ∈ T v0 then d - outU T P u else 2*d - outU T Q u := ⟨_, fun _ => rfl⟩
  have cls : ∀ u, (u = v0 ∧ rk u = 0) ∨ (u ∈ P ∧ rk u = d - outU T P u ∧ outU T P u < d) ∨
      (u ∈ Q ∧ rk u = 2*d - outU T Q u ∧ outU T Q u < d) := by
    intro u
    by_cases h1 : u = v0
    · left; exact ⟨h1, by rw [hrk_def, if_pos h1]⟩
    · by_cases h2 : u ∈ T v0
      · right; left
        have hu : u ∈ P := (memP u).2 ⟨h1, h2⟩
        refine ⟨hu, by rw [hrk_def, if_neg h1, if_pos h2], ?_⟩
        have := score_bound T P hu; omega
      · right; right
        have hu : u ∈ Q := (memQ u).2 h2
        refine ⟨hu, by rw [hrk_def, if_neg h1, if_neg h2], ?_⟩
        have := score_bound T Q hu; omega
  have rk_lt : ∀ u, rk u < n := by
    intro u; rcases cls u with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> omega
  have Pv : ∀ u ∈ P, u ≠ v0 := fun u hu => ((memP u).1 hu).1
  have Qv : ∀ u ∈ Q, u ≠ v0 := fun u hu e => (memQ u).1 hu (e ▸ (hT.1 v0).1)
  have PQ : ∀ u ∈ P, u ∉ Q := fun u hu hq => (memQ u).1 hq ((memP u).1 hu).2
  let rkF : Fin n → Fin n := fun u => ⟨rk u, rk_lt u⟩
  have injP := score_inj hT hP0
  have injQ := score_inj hT hQ0
  have hinj : Function.Injective rkF := by
    intro u w e
    have e' : rk u = rk w := congrArg Fin.val e
    rcases cls u with ⟨hu, hu'⟩ | ⟨hu, hu', hu''⟩ | ⟨hu, hu', hu''⟩ <;>
      rcases cls w with ⟨hw, hw'⟩ | ⟨hw, hw', hw''⟩ | ⟨hw, hw', hw''⟩
    · rw [hu, hw]
    · omega
    · omega
    · omega
    · exact injP hu hw (by omega)
    · omega
    · omega
    · omega
    · exact injQ hu hw (by omega)
  let rankE : Fin n ≃ Fin n := Equiv.ofBijective rkF (Finite.injective_iff_bijective.1 hinj)
  have hrk : ∀ u, (rankE u).val = rk u := fun u => rfl
  refine ⟨rankE, fun u w huw hoff => ?_⟩
  rw [hrk, hrk, off_lin (rk_lt u) (rk_lt w)] at hoff
  have hrne : rk u ≠ rk w := fun e => huw (hinj (Fin.ext e))
  have scP := fun a ha b hb hab => score_iff hT hP0 (a := a) (b := b) ha hb hab
  have scQ := fun a ha b hb hab => score_iff hT hQ0 (a := a) (b := b) ha hb hab
  rcases cls u with ⟨hu, hu'⟩ | ⟨hu, hu', hu''⟩ | ⟨hu, hu', hu''⟩ <;>
    rcases cls w with ⟨hw, hw'⟩ | ⟨hw, hw', hw''⟩ | ⟨hw, hw', hw''⟩
  · exact absurd (hu.trans hw.symm) huw
  · rw [hu]; exact ((memP w).1 hw).2
  · exfalso; split_ifs at hoff <;> omega
  · exfalso; split_ifs at hoff <;> omega
  · rw [scP u hu w hw huw]; split_ifs at hoff <;> omega
  · rw [cross u hu w hw]; split_ifs at hoff <;> omega
  · rw [hw]; exact (hT.2 u v0 (Qv u hu)).2 ((memQ u).1 hu)
  · have : ¬ (u ∈ T w) := by rw [cross w hw u hu]; split_ifs at hoff <;> omega
    exact (hT.2 u w huw).2 this
  · rw [scQ u hu w hw huw]; split_ifs at hoff <;> omega

theorem cyc_zero_iff_rot' {n d : ℕ} (hd : 2 ≤ d) (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)}
    (hT : Tour d T) :
    (∀ i, cyc T ((T i).erase i) = 0) ↔ ∃ rank, Rot d T rank :=
  ⟨cyc0_rot hd hn hT, fun ⟨rank, hr⟩ i => rot_cyc0 hn hT rank hr i⟩
theorem rot_char {n d : ℕ} (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)} (hT : Tour d T)
    (rank : Fin n ≃ Fin n) (hr : Rot d T rank) (u w : Fin n) (huw : u ≠ w) :
    (w ∈ T u ↔ ((rank w).val + n - (rank u).val) % n ≤ d) := by
  constructor
  · intro h; by_contra hc
    have hu := (rank u).isLt
    have hw := (rank w).isLt
    have hne : (rank u).val ≠ (rank w).val := fun e => huw (rank.injective (Fin.ext e))
    have := hr w u (Ne.symm huw) (by
      rw [off_lin hu hw] at hc
      rw [off_lin hw hu]
      split_ifs at hc ⊢ <;> omega)
    exact (hT.2 u w huw).1 h this
  · exact hr u w huw

theorem count_rank {n : ℕ} (rank : Fin n ≃ Fin n) (lo hi : ℕ) (hhi : hi ≤ n) :
    (Finset.univ.filter (fun v => lo ≤ (rank v).val ∧ (rank v).val < hi)).card = hi - lo := by
  have e1 : (Finset.univ.filter (fun v => lo ≤ (rank v).val ∧ (rank v).val < hi)).map
      (rank.toEmbedding.trans Fin.valEmbedding) = Finset.Ico lo hi := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hk; exact ⟨rank.symm ⟨k, by omega⟩, by simpa using hk, by simp⟩
  rw [← Finset.card_map (rank.toEmbedding.trans Fin.valEmbedding), e1, Nat.card_Ico]

theorem count_pos {n : ℕ} (rank : Fin n ≃ Fin n) (pos : Fin n → ℕ) (hpos : ∀ v, pos v = (rank v).val)
    (lo hi : ℕ) (hhi : hi ≤ n) :
    (Finset.univ.filter (fun v => lo ≤ pos v ∧ pos v < hi)).card = hi - lo := by
  simp only [hpos]; exact count_rank rank lo hi hhi

theorem sum_tri (d : ℕ) : ∑ r ∈ Finset.range (2*d+1), (r - d) = (d+1).choose 2 := by
  rw [show 2*d+1 = (d+1) + d by ring, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun x hx => by rw [Finset.mem_range] at hx; omega), Nat.zero_add]
  have e : ∀ x, d + 1 + x - d = x + 1 := fun x => by omega
  simp only [e]
  have g := Finset.sum_range_id_mul_two (d+1)
  rw [Finset.sum_range_succ'] at g
  rw [Nat.choose_two_right]
  omega

theorem sum_rank {n d : ℕ} (hn : n = 2*d+1) (rank : Fin n ≃ Fin n) :
    ∑ i, ((rank i).val - d) = (d+1).choose 2 := by
  have h1 : ∑ i, ((rank i).val - d) = ∑ r : Fin n, (r.val - d) :=
    Equiv.sum_comp rank (fun r : Fin n => r.val - d)
  have h2 : ∑ r : Fin n, (r.val - d) = ∑ r ∈ Finset.range n, (r - d) :=
    Fin.sum_univ_eq_sum_range (fun r => r - d) n
  rw [h1, h2, hn]; exact sum_tri d

theorem rot_pins' {n d : ℕ} (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)}
    (hT : Tour d T) (rank : Fin n ≃ Fin n) (hr : Rot d T rank) :
    ∃ P, DefT d P T ∧ costF P ≤ (d+1).choose 2 := by
  classical
  refine ⟨fun i => (T i).filter (fun j => (rank j).val < (rank i).val),
    ⟨fun i => Finset.filter_subset _ _, ?_⟩, ?_⟩
  · intro T' hT' hP
    by_contra hne
    have hS : (Finset.univ.filter (fun v => T' v ≠ T v)).Nonempty := by
      by_contra h; apply hne; funext v; by_contra hv
      exact h ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
    obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image _ (fun v => (rank v).val) hS
    rw [Finset.mem_filter] at hv
    have hns : ¬ T' v ⊆ T v := fun hsub =>
      hv.2 (Finset.eq_of_subset_of_card_le hsub (by rw [(hT.1 v).2, (hT'.1 v).2]))
    rw [Finset.not_subset] at hns
    obtain ⟨u, huT', huT⟩ := hns
    have huv : u ≠ v := fun e => huT (e ▸ (hT.1 v).1)
    have hvTu : v ∈ T u := (hT.2 u v huv).2 huT
    have hvT'u : v ∉ T' u := (hT'.2 v u (Ne.symm huv)).1 huT'
    have hnP : v ∉ (T u).filter (fun j => (rank j).val < (rank u).val) := fun h => hvT'u (hP u h)
    rw [Finset.mem_filter] at hnP
    have hrne : (rank u).val ≠ (rank v).val := fun e => huv (rank.injective (Fin.ext e))
    have hlt : (rank u).val < (rank v).val := by
      have : ¬ (rank v).val < (rank u).val := fun h => hnP ⟨hvTu, h⟩
      omega
    have huS : u ∈ Finset.univ.filter (fun v => T' v ≠ T v) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => hvT'u (e ▸ hvTu)⟩
    have := hmin u huS
    omega
  · have hchar := rot_char hn hT rank hr
    unfold costF
    calc _ ≤ ∑ i, ((rank i).val - d) := by
          apply Finset.sum_le_sum; intro i _
          calc ((((T i).filter (fun j => (rank j).val < (rank i).val))).erase i).card
              ≤ ((T i).filter (fun j => (rank j).val < (rank i).val)).card := Finset.card_erase_le
            _ ≤ (Finset.univ.filter (fun j => 0 ≤ (rank j).val ∧ (rank j).val < (rank i).val - d)).card := by
                apply Finset.card_le_card; intro j hj
                rw [Finset.mem_filter] at hj ⊢
                refine ⟨Finset.mem_univ _, Nat.zero_le _, ?_⟩
                have hij : i ≠ j := fun e => by rw [e] at hj; exact lt_irrefl _ hj.2
                have := (hchar i j hij).1 hj.1
                rw [off_lin (rank i).isLt (rank j).isLt] at this
                have h2 := hj.2
                split_ifs at this <;> omega
            _ = (rank i).val - d := by
                rw [count_rank rank _ _ (by have := (rank i).isLt; omega)]; omega
      _ = (d+1).choose 2 := sum_rank hn rank

theorem source_exists {n d : ℕ} {T P : Fin n → Finset (Fin n)} (hT : Tour d T) (hP : DefT d P T)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    ∃ s ∈ S, ∀ u ∈ S, u ≠ s → s ∈ T u → s ∈ P u := by
  classical
  by_contra hcon
  push_neg at hcon
  have hch : ∀ s ∈ S, ∃ u, u ∈ S ∧ u ≠ s ∧ s ∈ T u ∧ s ∉ P u := fun s hs => by
    obtain ⟨u, hu, h⟩ := hcon s hs; exact ⟨u, hu, h⟩
  let f : Fin n → Fin n := fun s => if hs : s ∈ S then Classical.choose (hch s hs) else s
  have hf : ∀ s ∈ S, f s ∈ S ∧ f s ≠ s ∧ s ∈ T (f s) ∧ s ∉ P (f s) := by
    intro s hs
    have := Classical.choose_spec (hch s hs)
    simp only [f, dif_pos hs]
    exact this
  let fam := S.powerset.filter (fun S' => S'.Nonempty ∧ S'.image f ⊆ S')
  have hSfam : S ∈ fam := Finset.mem_filter.2 ⟨Finset.mem_powerset_self S, hS, fun x hx => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hx; exact (hf s hs).1⟩
  obtain ⟨S', hS'fam, hmin⟩ := Finset.exists_min_image fam Finset.card ⟨S, hSfam⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS'fam
  obtain ⟨hS'S, hS'ne, hS'cl⟩ := hS'fam
  have himg : S'.image f = S' := by
    apply Finset.eq_of_subset_of_card_le hS'cl
    apply hmin
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hS'cl.trans hS'S), hS'ne.image f, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image_of_mem f (hS'cl hy)
  have hinj : Set.InjOn f S' := Finset.injOn_of_card_image_eq (by rw [himg])
  have hfS : ∀ s ∈ S', f s ∈ S' ∧ f s ≠ s ∧ s ∈ T (f s) ∧ s ∉ P (f s) := fun s hs =>
    ⟨hS'cl (Finset.mem_image_of_mem f hs), (hf s (hS'S hs)).2⟩
  have hpre : ∀ v ∈ S', ∃ w ∈ S', f w = v := fun v hv => by
    rw [← himg] at hv; obtain ⟨w, hw, e⟩ := Finset.mem_image.1 hv; exact ⟨w, hw, e⟩
  let T' : Fin n → Finset (Fin n) := fun v =>
    (T v).filter (fun w => ¬ (w ∈ S' ∧ f w = v)) ∪ (if v ∈ S' then {f v} else ∅)
  have memT' : ∀ v z, z ∈ T' v ↔ (z ∈ T v ∧ ¬ (z ∈ S' ∧ f z = v)) ∨ (v ∈ S' ∧ z = f v) := by
    intro v z
    simp only [T', Finset.mem_union, Finset.mem_filter]
    split_ifs with hv
    · simp [hv]
    · simp [hv]
  have hT' : Tour d T' := by
    refine ⟨fun v => ⟨?_, ?_⟩, fun u z huz => ?_⟩
    · rw [memT']; left; refine ⟨(hT.1 v).1, fun h => ?_⟩
      exact (hfS v h.1).2.1 h.2
    · by_cases hv : v ∈ S'
      · obtain ⟨w0, hw0, hfw0⟩ := hpre v hv
        have hw0T : w0 ∈ T v := by have := (hfS w0 hw0).2.2.1; rw [hfw0] at this; exact this
        have hX : ((T v).filter (fun w => w ∈ S' ∧ f w = v)) = {w0} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨-, hw, hfw⟩; exact hinj hw hw0 (hfw.trans hfw0.symm)
          · rintro rfl; exact ⟨hw0T, hw0, hfw0⟩
        have hc1 := Finset.card_filter_add_card_filter_not (s := T v) (fun w => w ∈ S' ∧ f w = v)
        rw [hX, Finset.card_singleton, (hT.1 v).2] at hc1
        have hfv : f v ∉ T v := (hT.2 (f v) v (hfS v hv).2.1).1 (hfS v hv).2.2.1
        show ((T v).filter (fun w => ¬ (w ∈ S' ∧ f w = v)) ∪
          (if v ∈ S' then {f v} else ∅)).card = d + 1
        rw [if_pos hv, Finset.card_union_of_disjoint]
        · rw [Finset.card_singleton]; omega
        · rw [Finset.disjoint_singleton_right]; intro h; exact hfv (Finset.mem_filter.1 h).1
      · have hX : (T v).filter (fun w => ¬ (w ∈ S' ∧ f w = v)) = T v := by
          apply Finset.filter_true_of_mem; intro w _ h; exact hv (h.2 ▸ (hfS w h.1).1)
        show ((T v).filter (fun w => ¬ (w ∈ S' ∧ f w = v)) ∪
          (if v ∈ S' then {f v} else ∅)).card = d + 1
        rw [if_neg hv, Finset.union_empty, hX, (hT.1 v).2]
    · rw [memT', memT']
      have hX := hT.2 u z huz
      have hA : (z ∈ S' ∧ f z = u) → z ∈ T u := fun h => by
        have := (hfS z h.1).2.2.1; rwa [h.2] at this
      have hB : (u ∈ S' ∧ f u = z) → u ∈ T z := fun h => by
        have := (hfS u h.1).2.2.1; rwa [h.2] at this
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) h3
        · rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · exact hX.1 h1 h4
          · exact h2 ⟨h4, h5.symm⟩
        · rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · exact h5 ⟨h1, h2.symm⟩
          · exact hX.1 (hA ⟨h4, h5.symm⟩) (hB ⟨h1, h2.symm⟩)
      · intro h
        by_cases hA' : z ∈ S' ∧ f z = u
        · exfalso; exact h (Or.inr ⟨hA'.1, hA'.2.symm⟩)
        · by_cases hzu : z ∈ T u
          · exact Or.inl ⟨hzu, hA'⟩
          · right
            have huz' : u ∈ T z := by by_contra hc; exact hzu (hX.2 hc)
            by_contra hB'
            apply h; left; exact ⟨huz', fun hb => hB' ⟨hb.1, hb.2.symm⟩⟩
  have hPT' : ∀ v, P v ⊆ T' v := by
    intro v p hp
    rw [memT']; left
    refine ⟨hP.1 v hp, fun h => ?_⟩
    have := (hfS p h.1).2.2.2
    rw [h.2] at this; exact this hp
  have hne : T' ≠ T := by
    intro e
    obtain ⟨v, hv⟩ := hS'ne
    have h1 : f v ∈ T' v := (memT' v (f v)).2 (Or.inr ⟨hv, rfl⟩)
    rw [e] at h1
    exact (hT.2 (f v) v (hfS v hv).2.1).1 (hfS v hv).2.2.1 h1
  exact hne (hP.2 T' hT' hPT')

theorem rank_of_sources {n d : ℕ} (hn0 : 0 < n) {T P : Fin n → Finset (Fin n)} (hT : Tour d T)
    (hP : DefT d P T) :
    ∃ rank : Fin n ≃ Fin n, ∀ u w, u ≠ w → w ∈ T u → (rank w).val < (rank u).val → w ∈ P u := by
  classical
  let src : Finset (Fin n) → Fin n := fun R =>
    if h : R.Nonempty then Classical.choose (source_exists hT hP R h) else ⟨0, hn0⟩
  have hsrc : ∀ R : Finset (Fin n), R.Nonempty →
      src R ∈ R ∧ ∀ u ∈ R, u ≠ src R → src R ∈ T u → src R ∈ P u := by
    intro R h
    have := Classical.choose_spec (source_exists hT hP R h)
    simp only [src, dif_pos h]
    exact this
  let R : ℕ → Finset (Fin n) := fun k =>
    Nat.rec (motive := fun _ => Finset (Fin n)) Finset.univ (fun _ Rk => Rk.erase (src Rk)) k
  have hR0 : R 0 = Finset.univ := rfl
  have hRs : ∀ k, R (k+1) = (R k).erase (src (R k)) := fun k => rfl
  have hRc : ∀ k, (R k).card = n - k := by
    intro k; induction k with
    | zero => rw [hR0, Finset.card_univ, Fintype.card_fin]; rfl
    | succ k ih =>
      rw [hRs]
      by_cases h : (R k).Nonempty
      · rw [Finset.card_erase_of_mem (hsrc _ h).1, ih]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.erase_empty, Finset.card_empty]; rw [h, Finset.card_empty] at ih; omega
  have hRanti : ∀ j k, j ≤ k → R k ⊆ R j := by
    intro j k hjk
    induction k with
    | zero => obtain rfl : j = 0 := by omega
              exact Finset.Subset.refl _
    | succ k ih =>
      rcases Nat.lt_or_ge j (k+1) with h | h
      · rw [hRs]; exact (Finset.erase_subset _ _).trans (ih (by omega))
      · obtain rfl : j = k + 1 := by omega
        exact Finset.Subset.refl _
  have hne : ∀ k, k < n → (R k).Nonempty := fun k hk => Finset.card_pos.1 (by rw [hRc]; omega)
  have hmem : ∀ k, k < n → src (R k) ∈ R k := fun k hk => (hsrc _ (hne k hk)).1
  have hnot : ∀ j k, j < k → src (R j) ∉ R k := by
    intro j k hjk h
    have := hRanti (j+1) k hjk h
    rw [hRs] at this
    exact (Finset.mem_erase.1 this).1 rfl
  let sqF : Fin n → Fin n := fun k => src (R k.val)
  have hinj : Function.Injective sqF := by
    intro a b e
    by_contra hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have e' : src (R a.val) = src (R b.val) := e
    rcases Nat.lt_or_gt_of_ne hab' with h | h
    · exact hnot _ _ h (by rw [e']; exact hmem b.val b.isLt)
    · exact hnot _ _ h (by rw [← e']; exact hmem a.val a.isLt)
  let e := Equiv.ofBijective sqF (Finite.injective_iff_bijective.1 hinj)
  refine ⟨e.symm, fun u w huw hwT hlt => ?_⟩
  have hu : src (R (e.symm u).val) = u := e.apply_symm_apply u
  have hw : src (R (e.symm w).val) = w := e.apply_symm_apply w
  have huR : u ∈ R (e.symm w).val := by
    have h1 := hmem (e.symm u).val (e.symm u).isLt
    rw [hu] at h1
    exact hRanti _ _ (le_of_lt hlt) h1
  have key := (hsrc _ (hne _ (e.symm w).isLt)).2 u huR
  rw [hw] at key
  exact key huw hwT

theorem pins_rot' {n d : ℕ} (hd : 2 ≤ d) (hn : n = 2*d+1) {T : Fin n → Finset (Fin n)}
    (hT : Tour d T) (P : Fin n → Finset (Fin n)) (hP : DefT d P T)
    (hc : costF P ≤ (d+1).choose 2) : ∃ rank, Rot d T rank := by
  classical
  obtain ⟨rank, hrank⟩ := rank_of_sources (by omega) hT hP
  refine ⟨rank, ?_⟩
  obtain ⟨pos, hpos⟩ : ∃ pos : Fin n → ℕ, ∀ v, pos v = (rank v).val := ⟨_, fun _ => rfl⟩
  have hpos_lt : ∀ v, pos v < n := fun v => by rw [hpos]; exact (rank v).isLt
  have hpos_inj : ∀ u w, pos u = pos w → u = w := fun u w h => by
    rw [hpos, hpos] at h; exact rank.injective (Fin.ext h)
  have hrk : ∀ u w, u ≠ w → w ∈ T u → pos w < pos u → w ∈ P u := fun u w h1 h2 h3 => by
    rw [hpos, hpos] at h3; exact hrank u w h1 h2 h3
  have cnt := count_pos rank pos hpos
  -- B u : backward wins
  have hsplit : ∀ u, (((T u).erase u).filter (fun w => pos w < pos u)).card +
      (((T u).erase u).filter (fun w => ¬ pos w < pos u)).card = d := by
    intro u
    have h1 := Finset.card_filter_add_card_filter_not (s := (T u).erase u) (fun w => pos w < pos u)
    rw [Finset.card_erase_of_mem (hT.1 u).1, (hT.1 u).2] at h1
    omega
  have hFsub : ∀ u, ((T u).erase u).filter (fun w => ¬ pos w < pos u) ⊆
      Finset.univ.filter (fun w => pos u + 1 ≤ pos w ∧ pos w < n) := by
    intro u w hw
    simp only [Finset.mem_filter, Finset.mem_erase] at hw
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hpos_lt w⟩
    have : pos w ≠ pos u := fun h => hw.1.1 (hpos_inj _ _ h)
    omega
  have hFc : ∀ u, (Finset.univ.filter (fun w => pos u + 1 ≤ pos w ∧ pos w < n)).card =
      n - (pos u + 1) := fun u => cnt _ _ le_rfl
  have hBge : ∀ u, pos u - d ≤ (((T u).erase u).filter (fun w => pos w < pos u)).card := by
    intro u
    have h1 := hsplit u
    have h2 := Finset.card_le_card (hFsub u)
    rw [hFc u] at h2
    have := hpos_lt u
    omega
  have hBP : ∀ u, (((T u).erase u).filter (fun w => pos w < pos u)).card ≤ ((P u).erase u).card := by
    intro u; apply Finset.card_le_card; intro w hw
    simp only [Finset.mem_filter, Finset.mem_erase] at hw
    exact Finset.mem_erase.2 ⟨hw.1.1, hrk u w (Ne.symm hw.1.1) hw.1.2 hw.2⟩
  have hsum1 : ∑ u, (((T u).erase u).filter (fun w => pos w < pos u)).card ≤ (d+1).choose 2 :=
    (Finset.sum_le_sum (fun u _ => hBP u)).trans hc
  have hsum2 : ∑ u, (pos u - d) = (d+1).choose 2 := by
    simp only [hpos]; exact sum_rank hn rank
  have hsum3 := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hBge u)
  have hEq : ∀ u, (((T u).erase u).filter (fun w => pos w < pos u)).card = pos u - d := by
    have := (Finset.sum_eq_sum_iff_of_le (fun u (_ : u ∈ Finset.univ) => hBge u)).1 (by omega)
    exact fun u => (this u (Finset.mem_univ _)).symm
  -- S1: early vertices beat no earlier vertex
  have S1 : ∀ u w, pos u ≤ d → w ∈ T u → u ≠ w → pos u < pos w := by
    intro u w hu hw huw
    have h0 := hEq u
    have hz : pos u - d = 0 := by omega
    rw [hz, Finset.card_eq_zero] at h0
    have : w ∉ ((T u).erase u).filter (fun w => pos w < pos u) := by rw [h0]; simp
    simp only [Finset.mem_filter, Finset.mem_erase, not_and, not_lt] at this
    have h1 := this ⟨Ne.symm huw, hw⟩
    have : pos u ≠ pos w := fun h => huw (hpos_inj _ _ h)
    omega
  -- S2: late vertices beat all later vertices
  have S2 : ∀ u w, d ≤ pos u → pos u < pos w → w ∈ T u := by
    intro u w hu huw
    have h1 := hsplit u
    have h2 := hEq u
    have hFeq := Finset.eq_of_subset_of_card_le (hFsub u) (by rw [hFc u]; have := hpos_lt u; omega)
    have : w ∈ Finset.univ.filter (fun w => pos u + 1 ≤ pos w ∧ pos w < n) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hpos_lt w⟩
    rw [← hFeq] at this
    simp only [Finset.mem_filter, Finset.mem_erase] at this
    exact this.1.2
  -- Fact L
  have FL : ∀ u, pos u < d →
      (Finset.univ.filter (fun w => d < pos w ∧ w ∈ T u)).card = pos u := by
    intro u hu
    have hU : (T u).erase u = Finset.univ.filter (fun w => pos u + 1 ≤ pos w ∧ pos w < d + 1) ∪
        Finset.univ.filter (fun w => d < pos w ∧ w ∈ T u) := by
      ext w
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hwu, hw⟩
        have := S1 u w (by omega) hw (Ne.symm hwu)
        by_cases hwd : pos w ≤ d
        · left; omega
        · right; exact ⟨by omega, hw⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hwu : w ≠ u := fun e => by rw [e] at h1; omega
          refine ⟨hwu, ?_⟩
          by_contra hc
          have := S1 w u (by omega) ((hT.2 w u hwu).2 hc) hwu
          omega
        · exact ⟨fun e => by rw [e] at h1; omega, h2⟩
    have hcard := congrArg Finset.card hU
    rw [Finset.card_erase_of_mem (hT.1 u).1, (hT.1 u).2, Finset.card_union_of_disjoint, cnt _ _ (by omega)]
      at hcard
    · omega
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [Finset.mem_filter] at h1 h2; omega
  -- Fact R
  have FR : ∀ w, d < pos w →
      (Finset.univ.filter (fun u => pos u < d ∧ w ∈ T u)).card = 2 * d - pos w := by
    intro w hw
    have hL := cnt 0 d (by omega)
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun u => 0 ≤ pos u ∧ pos u < d)) (fun u => u ∈ T w)
    rw [hL] at h1
    have e1 : (Finset.univ.filter (fun u => 0 ≤ pos u ∧ pos u < d)).filter (fun u => u ∈ T w) =
        ((T w).erase w).filter (fun u => pos u < pos w) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩
        exact ⟨⟨fun e => by rw [e] at h1; omega, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨Nat.zero_le _, ?_⟩, h2⟩
        by_contra hc
        have := S2 u w (by omega) h3
        exact (hT.2 u w h1).1 this h2
    have e2 : (Finset.univ.filter (fun u => 0 ≤ pos u ∧ pos u < d)).filter (fun u => ¬ u ∈ T w) =
        Finset.univ.filter (fun u => pos u < d ∧ w ∈ T u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h1⟩, h2⟩
        have huw : u ≠ w := fun e => by rw [e] at h1; omega
        exact ⟨h1, (hT.2 u w huw).2 h2⟩
      · rintro ⟨h1, h2⟩
        have huw : u ≠ w := fun e => by rw [e] at h1; omega
        exact ⟨⟨Nat.zero_le _, h1⟩, (hT.2 u w huw).1 h2⟩
    rw [e1, e2, hEq w] at h1
    omega
  -- cross lemma by descending induction
  have cross : ∀ k p, p < d → d - 1 - p = k → ∀ u w, pos u = p → d < pos w →
      (w ∈ T u ↔ pos w ≤ p + d) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p hp hk u w hu hw
      have IH : ∀ p', p < p' → p' < d → ∀ u w, pos u = p' → d < pos w →
          (w ∈ T u ↔ pos w ≤ p' + d) := fun p' h1 h2 => ih (d - 1 - p') (by omega) p' h2 rfl
      have part1 : ∀ w', d < pos w' → p + d < pos w' → w' ∉ T u := by
        intro w' hw1 hw2 hwT
        have hLw := FR w' hw1
        have hM := cnt (pos w' - d) d (by omega)
        have hsub : Finset.univ.filter (fun u' => pos w' - d ≤ pos u' ∧ pos u' < d) ⊆
            Finset.univ.filter (fun u' => pos u' < d ∧ w' ∈ T u') := by
          intro u' hu'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢
          refine ⟨hu'.2, ?_⟩
          exact (IH (pos u') (by omega) hu'.2 u' w' rfl hw1).2 (by omega)
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hLw, hM]; omega)
        have : u ∈ Finset.univ.filter (fun u' => pos u' < d ∧ w' ∈ T u') :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, hwT⟩
        rw [← heq] at this
        simp only [Finset.mem_filter] at this
        omega
      constructor
      · intro hwT; by_contra hc; exact part1 w hw (by omega) hwT
      · intro hle
        have hWu := FL u (by omega)
        have hI := cnt (d + 1) (pos u + d + 1) (by omega)
        have hsub : Finset.univ.filter (fun w' => d < pos w' ∧ w' ∈ T u) ⊆
            Finset.univ.filter (fun w' => d + 1 ≤ pos w' ∧ pos w' < pos u + d + 1) := by
          intro w' hw'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
          refine ⟨by omega, ?_⟩
          by_contra hc
          exact part1 w' hw'.1 (by omega) hw'.2
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hWu, hI]; omega)
        have : w ∈ Finset.univ.filter (fun w' => d + 1 ≤ pos w' ∧ pos w' < pos u + d + 1) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, by omega⟩
        rw [← heq] at this
        exact (Finset.mem_filter.1 this).2.2
  -- conclude
  intro u w huw hoff
  rw [← hpos, ← hpos] at hoff
  rw [off_lin (hpos_lt u) (hpos_lt w)] at hoff
  have hne : pos u ≠ pos w := fun h => huw (hpos_inj _ _ h)
  have hul := hpos_lt u
  have hwl := hpos_lt w
  split_ifs at hoff with hpq
  · by_cases hp : d ≤ pos u
    · exact S2 u w hp (by omega)
    · by_cases hq : pos w ≤ d
      · by_contra hc
        have := S1 w u hq ((hT.2 w u (Ne.symm huw)).2 hc) (Ne.symm huw)
        omega
      · exact (cross _ (pos u) (by omega) rfl u w rfl (by omega)).2 (by omega)
  · have h1 : ¬ (u ∈ T w) := by
      rw [cross _ (pos w) (by omega) rfl w u rfl (by omega)]; omega
    exact (hT.2 u w huw).2 h1
theorem tour_of_good {n d : ℕ} {B : Bool → Fin n → Finset (Fin n)} (hB : Good d B)
    (hs : B false = B true) : Tour d (B false) := by
  refine ⟨fun i => hB.1 false i, fun i z hiz => ?_⟩
  have := hB.2 i z hiz
  rw [← hs] at this
  exact this

theorem good_of_tour {n d : ℕ} {T : Fin n → Finset (Fin n)} (hT : Tour d T) :
    Good d (fun _ => T) :=
  ⟨fun _ i => hT.1 i, fun i z h => hT.2 i z h⟩

theorem misses_iff {n d : ℕ} (T : Fin n → Finset (Fin n)) (rank : Fin n ≃ Fin n) :
    (Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ T i)).card)) = 0 ↔
      Rot d T rank := by
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i j hij hle
    by_contra hj
    have := h i (Finset.mem_univ _)
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact this (Finset.mem_univ j) ⟨hij, hle, hj⟩
  · intro h i _
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j - ⟨hij, hle, hj⟩
    exact hj (h i j hij hle)

end PEqualNP.Outside.L_lib_1958_aux

open PEqualNP.Outside.L_lib_1958_aux in
theorem PEqualNP.Outside.L_lib_1958 : ∀ n : Nat, 1 ≤ n →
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
  ∀ d h : Nat, 2 ≤ d → n = 2*d+1 → d+1 ≤ 2^h →
    let valid := fun (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ b i, i ∈ M b i ∧ (M b i).card ≤ d+1) ∧ fits M ∧
        ∃ C, makes M C ∧ shallow C h
    let lost := fun (M B : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n =>
        (M false i \ B false i).card + (M true i \ B true i).card)
    let near := fun (M : Bool → Fin n → Finset (Fin n))
        (F : Finset (Bool → Fin n → Finset (Fin n))) =>
      ∀ B, B ∈ F ↔ valid B ∧ lost M B = 4
    let cost := fun (P : Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n => ((P i).erase i).card)
    let defines := fun (P : Fin n → Finset (Fin n)) (M : Bool → Fin n → Finset (Fin n)) =>
      (∀ i, P i ⊆ M false i) ∧ ∀ B, valid B → B false = B true → (∀ i, P i ⊆ B false i) → B = M
    let limit := n*d*(d+1)*(d-1)/3
    let misses := fun (rank : Fin n ≃ Fin n) (M : Bool → Fin n → Finset (Fin n)) =>
      Finset.univ.sum (fun i : Fin n => ((Finset.univ : Finset (Fin n)).filter (fun j =>
        i ≠ j ∧ ((rank j).val + n - (rank i).val) % n ≤ d ∧ j ∉ M false i)).card)
    ∀ M, valid M → M false = M true → ∀ F, near M F →
      let cycles := fun (U : Finset (Fin n)) => (((U ×ˢ U) ×ˢ U).filter (fun p =>
        let i := p.1.1
        let j := p.1.2
        let k := p.2
        i < j ∧ j < k ∧
          decide (j ∈ M false i) = decide (k ∈ M false j) ∧
          decide (k ∈ M false j) = decide (i ∈ M false k))).card
      F.card + 2*Finset.univ.sum (fun i : Fin n => cycles ((M false i).erase i)) = limit ∧
      (F.card = limit ↔ ∃ rank, misses rank M = 0) ∧
      (F.card = limit ↔ ∃ P, defines P M ∧ cost P ≤ (d+1).choose 2) := by
  intro n hn fits makes shallow d h hd hnd hh valid lost near cost defines limit misses M hM hsym F hF
    cycles
  classical
  have hvalid : ∀ B, valid B ↔ Good d B := fun B => valid_iff hd hnd hh B
  have hGM : Good d M := (hvalid M).1 hM
  have hTour : Tour d (M false) := tour_of_good hGM hsym
  have hFc : F.card = (tupSet (M false)).card :=
    F_card' hTour M rfl hsym.symm F (fun B => (hF B).trans (and_congr (hvalid B) Iff.rfl))
  have hid := count_identity' hd hnd hTour
  have hsum : ∀ i, cycles ((M false i).erase i) = cyc (M false) ((M false i).erase i) :=
    fun i => rfl
  have hmiss : ∀ rank, misses rank M = 0 ↔ Rot d (M false) rank := fun rank =>
    misses_iff (M false) rank
  have hMeq : M = fun _ => M false := by
    funext b; cases b
    · rfl
    · exact hsym.symm
  have hdef : ∀ P, defines P M ↔ DefT d P (M false) := by
    intro P
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun T' hT' hP => ?_⟩
      have := h2 (fun _ => T') ((hvalid _).2 (good_of_tour hT')) rfl hP
      exact congrFun this false
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun B hB hBs hP => ?_⟩
      have hT' := tour_of_good ((hvalid B).1 hB) hBs
      have e := h2 (B false) hT' hP
      funext b; cases b
      · exact e
      · rw [← hBs, e]; exact hsym
  have hlim : F.card = limit ↔ ∀ i, cyc (M false) ((M false i).erase i) = 0 := by
    have e : (∀ i, cyc (M false) ((M false i).erase i) = 0) ↔
        Finset.univ.sum (fun i => cyc (M false) ((M false i).erase i)) = 0 := by
      rw [Finset.sum_eq_zero_iff]; simp
    rw [e]
    show F.card = n*d*(d+1)*(d-1)/3 ↔ _
    generalize n*d*(d+1)*(d-1)/3 = L at hid ⊢
    omega
  refine ⟨?_, ?_, ?_⟩
  · show F.card + 2 * Finset.univ.sum (fun i => cyc (M false) ((M false i).erase i)) = limit
    rw [hFc]; exact hid
  · rw [hlim, cyc_zero_iff_rot' hd hnd hTour]
    exact exists_congr (fun rank => (hmiss rank).symm)
  · rw [hlim, cyc_zero_iff_rot' hd hnd hTour]
    constructor
    · rintro ⟨rank, hr⟩
      obtain ⟨P, hP, hc⟩ := rot_pins' hnd hTour rank hr
      exact ⟨P, (hdef P).2 hP, hc⟩
    · rintro ⟨P, hP, hc⟩
      exact pins_rot' hd hnd hTour P ((hdef P).1 hP) hc
