import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1824_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def W (gs : List Gate) (w : List Bool) : List Bool := gs.foldl step w

theorem wires_W (C : Circuit) (x : List Bool) : C.wires x = W C.gates x := rfl

theorem W_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    W (g :: gs) w = W gs (step w g) := rfl

theorem step_len (w : List Bool) (g : Gate) : (step w g).length = w.length + 1 := by
  simp [step]

theorem getD_app_lt (l l2 : List Bool) (i : ℕ) (h : i < l.length) :
    (l ++ l2).getD i false = l.getD i false := by
  simp [List.getD, List.getElem?_append_left h]

theorem getD_app_len (l : List Bool) (v : Bool) : (l ++ [v]).getD l.length false = v := by
  simp [List.getD]

theorem getD_ge (l : List Bool) (i : ℕ) (h : l.length ≤ i) : l.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem step_lt (w : List Bool) (g : Gate) (i : ℕ) (h : i < w.length) :
    (step w g).getD i false = w.getD i false := getD_app_lt w _ i h

theorem step_last (w : List Bool) (g : Gate) (k : ℕ) (hk : k = w.length) :
    (step w g).getD k false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  subst hk; exact getD_app_len w _

theorem W_prefix (gs : List Gate) :
    ∀ (w : List Bool) (i : ℕ), i < w.length → (W gs w).getD i false = w.getD i false := by
  induction gs with
  | nil => intro w i _; rfl
  | cons g gs ih =>
    intro w i hi
    rw [W_cons, ih (step w g) i (by rw [step_len]; omega)]
    exact getD_app_lt w _ i hi

theorem W_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (W gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (W gs w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [W_cons]
    cases j with
    | zero =>
      have h1 : w.length < (step w g).length := by simp [step]
      rw [Nat.add_zero, W_prefix gs (step w g) w.length h1]
      simp only [List.getElem_cons_zero]
      rw [step_last w g w.length rfl]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [if_pos hi, W_prefix gs (step w g) i (by simp [step]; omega)]
        exact (step_lt w g i hi).symm
      · rw [if_neg hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (step w g) j hj'
      have hl : (step w g).length = w.length + 1 := step_len w g
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

theorem ofFn_getD {n : ℕ} (x : Fin n → Bool) (u : ℕ) (hu : u < n) :
    (List.ofFn x).getD u false = x ⟨u, hu⟩ := by
  simp [List.getD_eq_getElem?_getD, hu]

theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  unfold gateAt
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem wire_input (C : Circuit) (x : List Bool) (w : ℕ) (hw : w < x.length) :
    (C.wires x).getD w false = x.getD w false := W_prefix C.gates x w hw

theorem wire_gate (N : ℕ) (C : Circuit) (hRB : ReadsBack N C)
    (hor : ∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2)
    (j : ℕ) (hj : j < C.size) :
    ∃ a b, a < N + j ∧ b < N + j ∧ (gateAt C j).inputs = [a, b] ∧
      ∀ x : List Bool, x.length = N →
      (C.wires x).getD (N + j) false =
        ((C.wires x).getD a false || (C.wires x).getD b false) := by
  have hj' : j < C.gates.length := hj
  have hg : gateAt C j = C.gates[j] := gateAt_eq hj'
  obtain ⟨hop, hlen⟩ := hor _ (List.getElem_mem hj')
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have ha : a < N + j := hRB j hj' a (by rw [hg, hab]; simp)
  have hb : b < N + j := hRB j hj' b (by rw [hg, hab]; simp)
  refine ⟨a, b, ha, hb, by rw [hg, hab], ?_⟩
  intro x hx
  subst hx
  have key := W_gate C.gates x j hj'
  rw [hop, hab] at key
  rw [wires_W, key]
  simp [GateOp.eval, ha, hb]

structure Sys (N m : ℕ) (S : ℕ → Finset (Fin N)) (lev : ℕ → ℕ) : Prop where
  inp : ∀ w (hw : w < N), S w = {⟨w, hw⟩}
  gate : ∀ j, j < m → ∃ a b, a < N + j ∧ b < N + j ∧ S (N + j) = S a ∪ S b ∧
    lev a < lev (N + j) ∧ lev b < lev (N + j)

theorem Sys.card_le {N m : ℕ} {S : ℕ → Finset (Fin N)} {lev : ℕ → ℕ} (hs : Sys N m S lev) :
    ∀ w, w < N + m → ∀ L, lev w ≤ L → (S w).card ≤ 2 ^ L := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw L hL
    by_cases hwN : w < N
    · rw [hs.inp w hwN, Finset.card_singleton]; exact Nat.one_le_two_pow
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      obtain ⟨a, b, ha, hb, hS, hla, hlb⟩ := hs.gate j (by omega)
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      have h1 := ih a ha (by omega) L' (by omega)
      have h2 := ih b hb (by omega) L' (by omega)
      rw [hS]
      have h3 := Finset.card_union_le (S a) (S b)
      rw [pow_succ]; omega

theorem Sys.path {N m : ℕ} {S : ℕ → Finset (Fin N)} {lev : ℕ → ℕ} (hs : Sys N m S lev) :
    ∀ w, w < N + m → ∀ p ∈ S w, ∃ P : Finset ℕ,
      (∀ g ∈ P, g < m ∧ N + g ≤ w ∧ p ∈ S (N + g) ∧ S (N + g) ⊆ S w) ∧
      P.card ≤ lev w ∧ ∀ L, lev w ≤ L → (S w).card + 2 ^ (L - P.card) ≤ 2 ^ L + 1 := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro hw p hp
    by_cases hwN : w < N
    · refine ⟨∅, by simp, by simp, ?_⟩
      intro L _
      rw [hs.inp w hwN, Finset.card_singleton, Finset.card_empty, Nat.sub_zero]; omega
    · obtain ⟨j, rfl⟩ : ∃ j, w = N + j := ⟨w - N, by omega⟩
      have hjm : j < m := by omega
      have key : ∀ c d, c < N + j → d < N + j → S (N + j) = S c ∪ S d →
          lev c < lev (N + j) → lev d < lev (N + j) → p ∈ S c →
          ∃ P : Finset ℕ,
            (∀ g ∈ P, g < m ∧ N + g ≤ N + j ∧ p ∈ S (N + g) ∧ S (N + g) ⊆ S (N + j)) ∧
            P.card ≤ lev (N + j) ∧
            ∀ L, lev (N + j) ≤ L → (S (N + j)).card + 2 ^ (L - P.card) ≤ 2 ^ L + 1 := by
        intro c d hc hd hS hlc hld hpc
        obtain ⟨P', hP1, hP2, hP3⟩ := ih c hc (by omega) p hpc
        have hjP : j ∉ P' := fun hj => by have := (hP1 j hj).2.1; omega
        refine ⟨insert j P', ?_, ?_, ?_⟩
        · intro g hg
          rcases Finset.mem_insert.mp hg with hgj | hg
          · rw [hgj]; exact ⟨hjm, le_refl _, hp, Finset.Subset.refl _⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hP1 g hg
            refine ⟨h1, by omega, h3, h4.trans ?_⟩
            rw [hS]; exact Finset.subset_union_left
        · rw [Finset.card_insert_of_notMem hjP]; omega
        · intro L hL
          obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
          have e1 := hP3 L' (by omega)
          have e2 := hs.card_le d (by omega) L' (by omega)
          have e3 := Finset.card_union_le (S c) (S d)
          rw [Finset.card_insert_of_notMem hjP, hS, Nat.add_sub_add_right, pow_succ]
          omega
      obtain ⟨a, b, ha, hb, hS, hla, hlb⟩ := hs.gate j hjm
      have hp' := hp
      rw [hS, Finset.mem_union] at hp'
      rcases hp' with hpa | hpb
      · exact key a b ha hb hS hla hlb hpa
      · exact key b a hb ha (by rw [hS, Finset.union_comm]) hlb hla hpb

def pos {n : ℕ} (i : Fin n) : Fin (2*n) := ⟨2*i.val+1, by have := i.isLt; omega⟩

theorem pos_val {n : ℕ} (i : Fin n) : (pos i).val = 2*i.val+1 := rfl

def enc {n : ℕ} (i j : Fin n) : Fin (2*n) :=
  ⟨2*j.val + (if j = i then 1 else 0), by have := j.isLt; split <;> omega⟩

theorem enc_val {n : ℕ} (i j : Fin n) :
    (enc i j).val = 2*j.val + (if j = i then 1 else 0) := rfl

theorem enc_inj {n : ℕ} (i : Fin n) : Function.Injective (enc i) := by
  intro j j' hjj
  have h := congrArg Fin.val hjj
  rw [enc_val, enc_val] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem amgm (n : ℕ) (x : Fin n → ℝ) (m : ℝ) (hm : 0 < m) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ n * m) : ∏ i, x i ≤ m^n := by
  have h1 : ∀ i, x i / m ≤ Real.exp (x i / m - 1) := fun i => by
    have := Real.add_one_le_exp (x i / m - 1); linarith
  have h2 : ∏ i, (x i / m) ≤ ∏ i, Real.exp (x i / m - 1) :=
    Finset.prod_le_prod₀ (fun i _ => div_nonneg (hx i) hm.le) (fun i _ => h1 i)
  rw [← Real.exp_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h2
  have h3 : ∑ i : Fin n, (x i / m - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (∑ i, x i) / m ≤ n := by rw [div_le_iff₀ hm]; exact hsum
    linarith
  have h4 : Real.exp (∑ i : Fin n, (x i / m - 1)) ≤ 1 :=
    calc Real.exp (∑ i : Fin n, (x i / m - 1)) ≤ Real.exp 0 := Real.exp_le_exp.mpr h3
      _ = 1 := Real.exp_zero
  have h5 := h2.trans h4
  rwa [div_le_one (pow_pos hm n)] at h5

theorem finish (n h c size : ℕ) (hc : 1 ≤ c) (a : Fin n → ℕ) (ha : ∀ i, a i ≤ h)
    (hsum : ∑ i, a i ≤ size) (hineq : 2 * ∑ i, 2^(h - a i) ≤ n*c) :
    2^(n*(h+1)) ≤ 2^size * c^n := by
  have hcR : (0:ℝ) < (c:ℝ)/2 := by
    have : (1:ℝ) ≤ (c:ℝ) := by exact_mod_cast hc
    linarith
  have hR : (2:ℝ) * ∑ i, (2:ℝ)^(h - a i) ≤ (n:ℝ) * (c:ℝ) := by exact_mod_cast hineq
  have h1 := amgm n (fun i => (2:ℝ)^(h - a i)) ((c:ℝ)/2) hcR (fun i => by positivity)
    (by linarith)
  have h2 : (∏ i, (2:ℝ)^(h - a i)) * (2:ℝ)^n ≤ (c:ℝ)^n := by
    rw [div_pow] at h1
    rwa [le_div_iff₀ (by positivity)] at h1
  have hreal : (∏ i, 2^(h - a i)) * 2^n ≤ c^n := by exact_mod_cast h2
  have e : ∏ i : Fin n, ((2:ℕ)^(a i) * 2^(h - a i)) = 2^(n*h) := by
    rw [Finset.prod_congr rfl (fun i _ => by rw [← pow_add, Nat.add_sub_cancel' (ha i)] :
      ∀ i ∈ (Finset.univ : Finset (Fin n)), (2:ℕ)^(a i) * 2^(h - a i) = 2^h)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at e
  calc 2^(n*(h+1)) = 2^(n*h) * 2^n := by rw [mul_add, mul_one, pow_add]
    _ = 2^(∑ i, a i) * ((∏ i, 2^(h - a i)) * 2^n) := by rw [← e, mul_assoc]
    _ ≤ 2^(∑ i, a i) * c^n := Nat.mul_le_mul_left _ hreal
    _ ≤ 2^size * c^n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hsum)

theorem main (n : ℕ) (hn : 3 ≤ n) (h : ℕ) (h1 : 2^h+1 < n) (h2 : n < 2^(h+1))
    (M : Bool → Fin n → Finset (Fin n)) (C : Circuit)
    (hfit : ∀ i z, i ≠ z → ∃ j ∈ M false i, j ∈ M true z ∧ (j = i ↔ j ≠ z))
    (hmk : ReadsBack (2*n) C ∧
      (∀ g ∈ C.gates, g.op = GateOp.or ∧ g.inputs.length = 2) ∧
      ∀ b i, ∃ w < 2*n+C.size, ∀ l : Fin (2*n),
        (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false =
          decide (∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0)))
    (hsh : ∃ level : Nat → Nat, (∀ w < 2*n, level w = 0) ∧
      ∀ j < C.size, level (2*n+j) ≤ h ∧
        ∀ w ∈ (gateAt C j).inputs, level w < level (2*n+j)) :
    (∃ a : Fin n → Nat, (∀ i, a i ≤ h) ∧ Finset.univ.sum a ≤ C.size ∧
      2*(Finset.univ.sum (fun i : Fin n => 2^(h-a i))) ≤ n*(2^(h+1)+1-n)) ∧
    2^(n*(h+1)) ≤ 2^C.size * (2^(h+1)+1-n)^n := by
  obtain ⟨hRB, hor, hout⟩ := hmk
  obtain ⟨lev, hlev0, hlevg⟩ := hsh
  obtain ⟨c, hc⟩ : ∃ c, 2^(h+1) + 1 = c + n := ⟨2^(h+1)+1-n, by omega⟩
  have hc' : 2^(h+1)+1-n = c := by omega
  have hc1 : 1 ≤ c := by omega
  rw [hc']
  let S : ℕ → Finset (Fin (2*n)) := fun w => Finset.univ.filter
    (fun l : Fin (2*n) =>
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false = true)
  have hmemS : ∀ w l, l ∈ S w ↔
      (C.wires (List.ofFn (fun h : Fin (2*n) => decide (h = l)))).getD w false = true := by
    intro w l; simp [S]
  have hs : Sys (2*n) C.size S lev := by
    constructor
    · intro w hw
      ext l
      rw [hmemS, wire_input C _ w (by rw [List.length_ofFn]; exact hw), ofFn_getD _ w hw,
        decide_eq_true_eq, Finset.mem_singleton]
      exact eq_comm
    · intro j hj
      obtain ⟨a, b, ha, hb, hin, hval⟩ := wire_gate (2*n) C hRB hor j hj
      refine ⟨a, b, ha, hb, ?_, ?_, ?_⟩
      · ext l
        simp only [Finset.mem_union, hmemS]
        rw [hval _ (by rw [List.length_ofFn])]
        simp
      · exact (hlevg j hj).2 a (by rw [hin]; simp)
      · exact (hlevg j hj).2 b (by rw [hin]; simp)
  have hword : ∀ b i, ∃ w, w < 2*n + C.size ∧ ∀ l : Fin (2*n), l ∈ S w ↔
      ∃ j ∈ M b i, l.val = 2*j.val + (if j = i then 1 else 0) := by
    intro b i
    obtain ⟨w, hw, hv⟩ := hout b i
    refine ⟨w, hw, fun l => ?_⟩
    rw [hmemS, hv l, decide_eq_true_eq]
  choose wr hwr hwS using hword
  have hpos_mem : ∀ b i, i ∈ M b i → pos i ∈ S (wr b i) := by
    intro b i hi
    rw [hwS]
    exact ⟨i, hi, by rw [pos_val, if_pos rfl]⟩
  have hpos_not : ∀ b i z, z ≠ i → pos z ∉ S (wr b i) := by
    intro b i z hzi hmem
    rw [hwS] at hmem
    obtain ⟨j, hj, he⟩ := hmem
    rw [pos_val] at he
    by_cases hji : j = i
    · rw [if_pos hji] at he
      apply hzi
      apply Fin.ext
      have := congrArg Fin.val hji
      omega
    · rw [if_neg hji] at he; omega
  have hcard : ∀ b i, (M b i).card ≤ (S (wr b i)).card := by
    intro b i
    calc (M b i).card = ((M b i).image (enc i)).card :=
          (Finset.card_image_of_injective _ (enc_inj i)).symm
      _ ≤ (S (wr b i)).card := Finset.card_le_card (by
          intro l hl
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
          rw [hwS]
          exact ⟨j, hj, rfl⟩)
  have hlevh : ∀ w, w < 2*n + C.size → lev w ≤ h := by
    intro w hw
    by_cases hwN : w < 2*n
    · rw [hlev0 w hwN]; exact Nat.zero_le _
    · obtain ⟨j, rfl⟩ : ∃ j, w = 2*n + j := ⟨w - 2*n, by omega⟩
      exact (hlevg j (by omega)).1
  have hown : ∀ b i, i ∈ M b i := by
    intro b i
    by_contra hni
    have hall : ∀ z, z ≠ i → z ∈ M b i := by
      intro z hz
      cases b with
      | false =>
        obtain ⟨j, hj1, hj2, hj3⟩ := hfit i z (Ne.symm hz)
        by_cases hji : j = i
        · rw [hji] at hj1; exact absurd hj1 hni
        · have hjz : j = z := by
            by_contra hjz; exact hji (hj3.mpr hjz)
          rw [hjz] at hj1; exact hj1
      | true =>
        obtain ⟨j, hj1, hj2, hj3⟩ := hfit z i hz
        by_cases hji : j = i
        · rw [hji] at hj2; exact absurd hj2 hni
        · have hjz : j = z := hj3.mpr hji
          rw [hjz] at hj2; exact hj2
    have hc1 : n - 1 ≤ (M b i).card := by
      have hsub : (Finset.univ.erase i) ⊆ M b i := by
        intro z hz; exact hall z (Finset.ne_of_mem_erase hz)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    have hc2 := hcard b i
    have hc3 := hs.card_le (wr b i) (hwr b i) h (hlevh _ (hwr b i))
    omega
  have hfit' : ∀ i z : Fin n, i ≠ z → z ∈ M false i ∨ i ∈ M true z := by
    intro i z hiz
    obtain ⟨j, hj1, hj2, hj3⟩ := hfit i z hiz
    by_cases hji : j = i
    · rw [hji] at hj2; exact Or.inr hj2
    · have hjz : j = z := by
        by_contra hjz; exact hji (hj3.mpr hjz)
      rw [hjz] at hj1; exact Or.inl hj1
  have hpath : ∀ b i, ∃ P : Finset ℕ,
      (∀ g ∈ P, g < C.size ∧ pos i ∈ S (2*n+g) ∧ S (2*n+g) ⊆ S (wr b i)) ∧
      P.card ≤ h ∧ (M b i).card + 2^(h - P.card) ≤ 2^h + 1 := by
    intro b i
    obtain ⟨P, hP1, hP2, hP3⟩ :=
      hs.path (wr b i) (hwr b i) (pos i) (hpos_mem b i (hown b i))
    have hl := hlevh _ (hwr b i)
    refine ⟨P, fun g hg => ⟨(hP1 g hg).1, (hP1 g hg).2.2.1, (hP1 g hg).2.2.2⟩, by omega, ?_⟩
    have e1 := hP3 h hl
    have e2 := hcard b i
    omega
  choose P hP1 hP2 hP3 using hpath
  obtain ⟨bb, hbb⟩ : ∃ bb : Fin n → Bool, ∀ b i, (P b i).card ≤ (P (bb i) i).card := by
    refine ⟨fun i => if (P true i).card ≤ (P false i).card then false else true, ?_⟩
    intro b i
    by_cases hcmp : (P true i).card ≤ (P false i).card
    · simp only [if_pos hcmp]; cases b
      · exact le_refl _
      · exact hcmp
    · simp only [if_neg hcmp]; cases b
      · omega
      · exact le_refl _
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℕ, ∀ i, a i = (P (bb i) i).card := ⟨_, fun _ => rfl⟩
  have ha_h : ∀ i, a i ≤ h := fun i => by rw [ha]; exact hP2 _ i
  have hsum : ∑ i, a i ≤ C.size := by
    simp only [ha]
    have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i => P (bb i) i) := by
      intro i _ z _ hiz
      exact Finset.disjoint_left.mpr (fun g hgi hgz =>
        hpos_not (bb z) z i hiz ((hP1 (bb z) z g hgz).2.2 (hP1 (bb i) i g hgi).2.1))
    rw [← Finset.card_biUnion hdisj]
    calc (Finset.univ.biUnion (fun i => P (bb i) i)).card ≤ (Finset.range C.size).card :=
          Finset.card_le_card (by
            intro g hg
            obtain ⟨i, _, hgi⟩ := Finset.mem_biUnion.mp hg
            exact Finset.mem_range.mpr (hP1 _ i g hgi).1)
      _ = C.size := Finset.card_range _
  have hcount : n*n + n ≤ ∑ i : Fin n, (M false i).card + ∑ i : Fin n, (M true i).card := by
    calc n*n + n = ∑ i : Fin n, ∑ z : Fin n, ((1:ℕ) + if z = i then 1 else 0) := by
          simp [Finset.sum_add_distrib] <;> ring
      _ ≤ ∑ i : Fin n, ∑ z : Fin n,
            ((if z ∈ M false i then (1:ℕ) else 0) + (if i ∈ M true z then (1:ℕ) else 0)) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro z _
          by_cases hzi : z = i
          · rw [hzi, if_pos rfl, if_pos (hown false i), if_pos (hown true i)]
          · rw [if_neg hzi]
            rcases hfit' i z (fun e => hzi e.symm) with hh | hh
            · rw [if_pos hh]; omega
            · rw [if_pos hh]; omega
      _ = ∑ i : Fin n, (M false i).card + ∑ i : Fin n, (M true i).card := by
          rw [Finset.sum_congr rfl (fun i _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
          congr 1
          · apply Finset.sum_congr rfl; intro i _; simp
          · rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro z _; simp
  have hstar : ∀ b i, (M b i).card + 2^(h - a i) ≤ 2^h + 1 := by
    intro b i
    have e1 := hP3 b i
    have e2 : 2^(h - a i) ≤ 2^(h - (P b i).card) := by
      rw [ha]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hbb b i) h)
    omega
  have hsum2 : ∑ i : Fin n, ((M false i).card + (M true i).card + 2 * 2^(h - a i))
      ≤ ∑ _i : Fin n, 2*(2^h+1) :=
    Finset.sum_le_sum (fun i _ => by
      have e1 := hstar false i; have e2 := hstar true i; omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum2
  have hexp : n * (2*(2^h+1)) = n*c + n*n + n := by
    have e : 2*(2^h+1) = c + n + 1 := by rw [pow_succ] at hc; omega
    rw [e]; ring
  have hineq : 2 * ∑ i, 2^(h - a i) ≤ n*c := by
    rw [hexp] at hsum2
    omega
  exact ⟨⟨a, ha_h, hsum, hineq⟩, finish n h c C.size hc1 a ha_h hsum hineq⟩

end PEqualNP.Outside.L_lib_1824_aux

theorem PEqualNP.Outside.L_lib_1824 : ∀ n : Nat, 3 ≤ n →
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
  ∀ h : Nat, 2^h+1 < n → n < 2^(h+1) →
  ∀ M C, fits M → makes M C → shallow C h →
    (∃ a : Fin n → Nat, (∀ i, a i ≤ h) ∧ Finset.univ.sum a ≤ C.size ∧
      2*(Finset.univ.sum (fun i : Fin n => 2^(h-a i))) ≤ n*(2^(h+1)+1-n)) ∧
    2^(n*(h+1)) ≤ 2^C.size * (2^(h+1)+1-n)^n := by
  intro n hn fits makes shallow h h1 h2 M C hfit hmk hsh
  exact PEqualNP.Outside.L_lib_1824_aux.main n hn h h1 h2 M C hfit hmk hsh
