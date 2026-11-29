import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1890_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Classical

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma list_any_congr {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma pow_succ_ge_add_mul (q n : Nat) :
    q ^ (n + 1) + (n + 1) * q ^ n ≤ (q + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hmul : (q ^ (m + 1) + (m + 1) * q ^ m) * (q + 1) ≤ (q + 1) ^ (m + 1) * (q + 1) :=
      Nat.mul_le_mul_right _ ih
    have hlhs : q ^ (m + 2) + (m + 2) * q ^ (m + 1) ≤ (q ^ (m + 1) + (m + 1) * q ^ m) * (q + 1) := by
      have h1 : (q ^ (m + 1) + (m + 1) * q ^ m) * (q + 1) =
          q ^ (m + 1) * q + q ^ (m + 1) + (m + 1) * (q ^ m * q) + (m + 1) * q ^ m := by ring
      rw [h1, ← pow_succ q (m + 1), ← pow_succ q m]
      have h2 : q ^ (m + 1 + 1) + q ^ (m + 1) + (m + 1) * q ^ (m + 1) + (m + 1) * q ^ m =
          (q ^ (m + 2) + (m + 2) * q ^ (m + 1)) + (m + 1) * q ^ m := by
        rw [show m + 1 + 1 = m + 2 from rfl]; ring
      rw [h2]
      exact Nat.le_add_right _ _
    have hrhs : (q + 1) ^ (m + 1) * (q + 1) = (q + 1) ^ (m + 2) := (pow_succ (q + 1) (m + 1)).symm
    exact le_trans hlhs (by rw [← hrhs]; exact hmul)

lemma pow_sub_one_lt (d e : Nat) (hd : 1 ≤ d) (he : 1 ≤ e) :
    2 ^ e * (2 ^ d - 1) ^ (e * 2 ^ d) < (2 ^ d) ^ (e * 2 ^ d) := by
  set q := 2 ^ d - 1
  have h2d : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
    simpa using this
  have hq1 : 1 ≤ q := by omega
  have hqadd : q + 1 = 2 ^ d := by omega
  have hbase : 2 * q ^ (q + 1) < (q + 1) ^ (q + 1) := by
    have h := pow_succ_ge_add_mul q q
    have hqp : 0 < q ^ q := Nat.pow_pos (by omega)
    have hqpow : q ^ (q + 1) = q * q ^ q := by rw [pow_succ, mul_comm]
    have hmul : (q + 1) * q ^ q = q ^ (q + 1) + q ^ q := by rw [hqpow]; ring
    omega
  have hpow : (2 * q ^ (q + 1)) ^ e < ((q + 1) ^ (q + 1)) ^ e :=
    Nat.pow_lt_pow_left hbase (by omega)
  rw [mul_pow, ← pow_mul, ← pow_mul] at hpow
  have heq : (q + 1) * e = e * 2 ^ d := by rw [hqadd, mul_comm]
  rw [heq, hqadd] at hpow
  exact hpow

lemma choose_mul_two_pow_le (s j : Nat) (hj : 1 ≤ j) :
    s.choose j * 2 ^ (j - 1) ≤ s ^ j := by
  induction j with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      have ihr : s.choose (r + 1) * 2 ^ r ≤ s ^ (r + 1) := by simpa using ih (by omega)
      have hch := Nat.choose_succ_right_eq s (r + 1)
      have hle : s.choose (r + 2) * 2 ≤ s.choose (r + 1) * s := by
        have h1 : s.choose (r + 2) * 2 ≤ s.choose (r + 2) * (r + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : s.choose (r + 1) * (s - (r + 1)) ≤ s.choose (r + 1) * s :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        exact le_trans h1 (by rw [show r + 2 = r + 1 + 1 from rfl, hch]; exact h2)
      have hmul := Nat.mul_le_mul_right (2 ^ r) hle
      have h1 : s.choose (r + 2) * 2 * 2 ^ r = s.choose (r + 2) * 2 ^ (r + 1) := by
        rw [pow_succ]; ring
      have h2 : s.choose (r + 1) * s * 2 ^ r = (s.choose (r + 1) * 2 ^ r) * s := by ring
      have h3 : (s.choose (r + 1) * 2 ^ r) * s ≤ s ^ (r + 1) * s :=
        Nat.mul_le_mul_right s ihr
      have h4 : s ^ (r + 1) * s = s ^ (r + 2) := (pow_succ s (r + 1)).symm
      have hfinal : s.choose (r + 2) * 2 ^ (r + 1) ≤ s ^ (r + 2) := by
        rw [← h1, ← h4]; exact le_trans hmul (by rw [h2]; exact h3)
      simpa using hfinal

lemma sum_two_pow_sub_le (s : Nat) :
    ∑ j ∈ Finset.range s, 2 ^ (s - j) ≤ 2 * 2 ^ s := by
  induction s with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ j ∈ Finset.range m, 2 ^ (m + 1 - (j + 1)) = 2 ^ (m - j) := by
      intro j _; congr 1; omega
    rw [Finset.sum_congr rfl hshift]
    simp only [Nat.sub_zero, pow_succ]
    omega

lemma succ_pow_le_three_mul_pow (s : Nat) (hs : 1 ≤ s) :
    (s + 1) ^ s ≤ 3 * s ^ s := by
  have h2pos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  suffices h : 2 ^ s * (s + 1) ^ s ≤ 2 ^ s * (3 * s ^ s) from Nat.le_of_mul_le_mul_left h h2pos
  have hexp : (s + 1) ^ s = ∑ j ∈ Finset.range (s + 1), s.choose j * s ^ (s - j) := by
    have h := add_pow 1 s s
    rw [Nat.add_comm 1 s] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    simp [mul_comm]
  rw [hexp, Finset.mul_sum, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
  have htail : ∑ j ∈ Finset.range s, 2 ^ s * (s.choose (j + 1) * s ^ (s - (j + 1))) ≤
      2 * 2 ^ s * s ^ s := by
    have hterm : ∀ j ∈ Finset.range s,
        2 ^ s * (s.choose (j + 1) * s ^ (s - (j + 1))) ≤ 2 ^ (s - j) * s ^ s := by
      intro j hj
      have hjs : j < s := Finset.mem_range.mp hj
      have hsplit : 2 ^ s = 2 ^ (s - j) * 2 ^ j := by
        rw [← pow_add]; congr 1; omega
      have hpow_s : s ^ (j + 1) * s ^ (s - (j + 1)) = s ^ s := by
        rw [← pow_add]; congr 1; omega
      have hch := choose_mul_two_pow_le s (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hch
      calc
        2 ^ s * (s.choose (j + 1) * s ^ (s - (j + 1)))
          = 2 ^ (s - j) * ((s.choose (j + 1) * 2 ^ j) * s ^ (s - (j + 1))) := by
              rw [hsplit]; ring
        _ ≤ 2 ^ (s - j) * (s ^ (j + 1) * s ^ (s - (j + 1))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch)
        _ = 2 ^ (s - j) * s ^ s := by rw [hpow_s]
    calc
      ∑ j ∈ Finset.range s, 2 ^ s * (s.choose (j + 1) * s ^ (s - (j + 1)))
        ≤ ∑ j ∈ Finset.range s, 2 ^ (s - j) * s ^ s := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range s, 2 ^ (s - j)) * s ^ s := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * 2 ^ s) * s ^ s := Nat.mul_le_mul_right _ (sum_two_pow_sub_le s)
  have h3eq : 2 ^ s * (3 * s ^ s) = 2 * 2 ^ s * s ^ s + 2 ^ s * s ^ s := by ring
  omega

lemma pow_self_le_three_pow_mul_fac (s : Nat) :
    s ^ s ≤ 3 ^ s * s.factorial := by
  induction s with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ r =>
      set n := r + 1
      have h1 : (n + 1) ^ (n + 1) = (n + 1) ^ n * (n + 1) := by rw [pow_succ]
      have h2 : (n + 1) ^ n ≤ 3 * n ^ n := succ_pow_le_three_mul_pow n (by omega)
      have h3 : (n + 1) ^ (n + 1) ≤ 3 * n ^ n * (n + 1) := by
        rw [h1]; exact Nat.mul_le_mul_right _ h2
      have h4 : 3 * n ^ n * (n + 1) ≤ 3 * (3 ^ n * n.factorial) * (n + 1) := by
        have := Nat.mul_le_mul_left 3 ih
        exact Nat.mul_le_mul_right _ this
      have h5 : 3 * (3 ^ n * n.factorial) * (n + 1) = 3 ^ (n + 1) * (n + 1).factorial := by
        rw [Nat.factorial_succ n, pow_succ 3 n]; ring
      exact le_trans h3 (by rw [← h5]; exact h4)

lemma sum_div_le_div_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Nat) (d : Nat) :
    (∑ x ∈ S, f x / d) ≤ (∑ x ∈ S, f x) / d := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : f a / d + (∑ x ∈ s, f x) / d ≤ (f a + ∑ x ∈ s, f x) / d :=
      Nat.div_add_div_le_add_div
    omega

lemma two_mul_sq_le_pow (m : Nat) (hm : 10 ≤ m) : 2 * m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h1 : 2 * (n + 1) ^ 2 ≤ 2 * (2 * n ^ 2) := by
      have : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      have : 2 * n + 1 ≤ n ^ 2 := by nlinarith only [hn]
      omega
    have h2 : 2 * (2 * n ^ 2) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
    have h3 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
    omega

lemma mul_log2_le (c t : Nat) (ht1 : 2 ^ 10 ≤ t) (ht2 : 2 * c * (c + 1) ≤ t) :
    c * (Nat.log2 t + 1) ≤ t := by
  set m := Nat.log2 t
  have hm10 : 10 ≤ m := by
    by_contra hlt
    have h1 : m + 1 ≤ 10 := by omega
    have h2 : t < 2 ^ (m + 1) := Nat.lt_log2_self
    have h3 : 2 ^ (m + 1) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) h1
    omega
  by_cases hmc : m ≤ c
  · have h1 : c * (m + 1) ≤ c * (c + 1) := Nat.mul_le_mul_left c (by omega)
    have h2 : c * (c + 1) ≤ 2 * c * (c + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have h1 : c * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : m * (m + 1) ≤ 2 * m ^ 2 := by nlinarith only [hm10]
    have h3 : 2 * m ^ 2 ≤ 2 ^ m := two_mul_sq_le_pow m hm10
    have h4 : 2 ^ m ≤ t := Nat.log2_self_le (by omega)
    omega

lemma pow_five_le_pow_two_sub (n : Nat) (hn : 30 ≤ n) : n ^ 5 ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (m + 1) ^ 5 ≤ 2 * m ^ 5 := by
      have hsq : (m + 1) ^ 5 = m ^ 5 + 5 * m ^ 4 + 10 * m ^ 3 + 10 * m ^ 2 + 5 * m + 1 := by ring
      have hm1 : 10 * m ^ 3 ≤ m ^ 4 := by
        rw [show m ^ 4 = m * m ^ 3 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      have hm2 : 10 * m ^ 2 ≤ m ^ 3 := by
        rw [show m ^ 3 = m * m ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      have hm3 : m ^ 3 ≤ m ^ 4 := by
        rw [show m ^ 4 = m * m ^ 3 by ring]; exact Nat.le_mul_of_pos_left _ (by omega)
      have hm4 : 5 * m + 1 ≤ m ^ 2 := by nlinarith only [hm]
      have hm5 : m ^ 2 ≤ m ^ 4 := by
        rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring]; exact Nat.le_mul_of_pos_left _ (by nlinarith only [hm])
      have hm6 : 8 * m ^ 4 ≤ m ^ 5 := by
        rw [show m ^ 5 = m * m ^ 4 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : 2 * m ^ 5 ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left 2 ih
    have h3 : 2 * 2 ^ (m - 1) = 2 ^ m := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm1, pow_succ, mul_comm]
    have h4 : m + 1 - 1 = m := by omega
    rw [h4]
    omega

def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

lemma evalGates_nil (w : List Bool) : evalGates [] w = w := rfl

lemma evalGates_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    evalGates (g :: gs) w =
      evalGates gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

lemma evalGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalGates (gs1 ++ gs2) w = evalGates gs2 (evalGates gs1 w) := by
  unfold evalGates
  exact List.foldl_append

lemma evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates]
  | cons g gs ih =>
    rw [evalGates_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

lemma evalGates_getD_prefix (gs : List Gate) (w : List Bool) (i : Nat) (hi : i < w.length) :
    (evalGates gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [evalGates_cons]
    have hi' : i < (w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)]).length := by
      simp only [List.length_append, List.length_singleton]; omega
    rw [ih _ hi']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma evalGates_singleton_last (g : Gate) (w : List Bool) :
    (evalGates [g] w).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [evalGates, List.getD_eq_getElem?_getD]

def FanInTwoList (gs : List Gate) : Prop :=
  ∀ g ∈ gs,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def ReadsBackFrom (B : Nat) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i ∈ (gs.getD j ⟨GateOp.or, []⟩).inputs, i < B + j

lemma FanInTwoList_nil : FanInTwoList [] := by
  intro g hg; cases hg

lemma FanInTwoList_append {gs1 gs2 : List Gate} (h1 : FanInTwoList gs1) (h2 : FanInTwoList gs2) :
    FanInTwoList (gs1 ++ gs2) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h1 g h
  · exact h2 g h

lemma ReadsBackFrom_nil (B : Nat) : ReadsBackFrom B [] := by
  intro j hj; simp at hj

lemma ReadsBackFrom_append {B : Nat} {gs1 gs2 : List Gate}
    (h1 : ReadsBackFrom B gs1) (h2 : ReadsBackFrom (B + gs1.length) gs2) :
    ReadsBackFrom B (gs1 ++ gs2) := by
  intro j hj i hi
  simp only [List.length_append] at hj
  by_cases hlt : j < gs1.length
  · have hget : (gs1 ++ gs2).getD j ⟨GateOp.or, []⟩ = gs1.getD j ⟨GateOp.or, []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    rw [hget] at hi
    exact h1 j hlt i hi
  · have hge : gs1.length ≤ j := by omega
    have hj2 : j - gs1.length < gs2.length := by omega
    have hget : (gs1 ++ gs2).getD j ⟨GateOp.or, []⟩ = gs2.getD (j - gs1.length) ⟨GateOp.or, []⟩ := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge]
    rw [hget] at hi
    have hbd := h2 (j - gs1.length) hj2 i hi
    omega

lemma ReadsBackFrom_singleton {B : Nat} {g : Gate} (h : ∀ i ∈ g.inputs, i < B) :
    ReadsBackFrom B [g] := by
  intro j hj i hi
  have hj0 : j = 0 := by simp at hj; omega
  subst hj0
  simpa using h i hi

lemma FanInTwoList_singleton {g : Gate}
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (hlen : g.inputs.length ≤ 2) :
    FanInTwoList [g] := by
  intro g' hg'
  simp only [List.mem_singleton] at hg'
  subst hg'
  exact ⟨hop, hlen⟩

def orChainAux (B : Nat) (acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: rest =>
      let g : Gate := ⟨GateOp.or, [acc, w]⟩
      let res := orChainAux (B + 1) B rest
      (g :: res.1, res.2)

lemma orChainAux_spec (B acc : Nat) (ws : List Nat) (hacc : acc < B) (hws : ∀ w ∈ ws, w < B) :
    let res := orChainAux B acc ws
    res.1.length = ws.length ∧
    res.2 < B + res.1.length ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B →
      (evalGates res.1 base).getD res.2 false =
        (base.getD acc false || ws.any (fun w => base.getD w false)) := by
  induction ws generalizing B acc with
  | nil =>
    refine ⟨rfl, by simpa [orChainAux] using hacc, FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro base _
    simp [orChainAux, evalGates]
  | cons w rest ih =>
    have hw : w < B := hws w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u < B + 1 := fun u hu =>
      Nat.lt_trans (hws u (List.mem_cons_of_mem w hu)) (Nat.lt_succ_self B)
    obtain ⟨hlen, hout, hfit, hrb, heval⟩ := ih (B + 1) B (Nat.lt_succ_self B) hrest
    let g : Gate := ⟨GateOp.or, [acc, w]⟩
    have hg_fit : FanInTwoList [g] :=
      FanInTwoList_singleton (by simp [g]) (by simp [g])
    have hg_rb : ReadsBackFrom B [g] :=
      ReadsBackFrom_singleton (by intro i hi; simp [g] at hi; rcases hi with rfl | rfl <;> assumption)
    have hcons_eq : g :: (orChainAux (B + 1) B rest).1 = [g] ++ (orChainAux (B + 1) B rest).1 := rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [orChainAux, List.length_cons, hlen]
    · simp only [orChainAux, List.length_cons]; omega
    · simp only [orChainAux]; rw [hcons_eq]; exact FanInTwoList_append hg_fit hfit
    · simp only [orChainAux]; rw [hcons_eq]
      exact ReadsBackFrom_append hg_rb (by simpa using hrb)
    · intro base hblen
      simp only [orChainAux]
      rw [evalGates_cons]
      have hlen1 : (base ++ [g.op.eval (g.inputs.map fun i => base.getD i false)]).length = B + 1 := by
        simp [hblen]
      rw [heval _ hlen1]
      have hlast : (base ++ [g.op.eval (g.inputs.map fun i => base.getD i false)]).getD B false =
          (base.getD acc false || base.getD w false) := by
        rw [← hblen]
        simp [g, GateOp.eval, List.getD_eq_getElem?_getD]
      have hany : rest.any (fun u => (base ++ [g.op.eval (g.inputs.map fun i => base.getD i false)]).getD u false) =
          rest.any (fun u => base.getD u false) := by
        apply list_any_congr
        intro u hu
        have huB : u < base.length := by rw [hblen]; exact hws u (List.mem_cons_of_mem w hu)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left huB]
      rw [hlast, hany]
      simp [List.any_cons, Bool.or_assoc]

def orChain (B falseWire : Nat) : List Nat → List Gate × Nat
  | [] => ([], falseWire)
  | w :: rest => orChainAux B w rest

lemma orChain_spec (B falseWire : Nat) (ws : List Nat) (hfalse : falseWire < B)
    (hws : ∀ w ∈ ws, w < B) :
    let res := orChain B falseWire ws
    res.1.length ≤ ws.length ∧
    res.2 < B + res.1.length ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD falseWire false = false →
      (evalGates res.1 base).getD res.2 false = ws.any (fun w => base.getD w false) := by
  cases ws with
  | nil =>
    refine ⟨Nat.le_refl 0, by simpa [orChain] using hfalse, FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro base _ hf
    simp only [orChain, evalGates, List.any_nil]
    exact hf
  | cons w rest =>
    have hw : w < B := hws w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u < B := fun u hu => hws u (List.mem_cons_of_mem w hu)
    obtain ⟨hlen, hout, hfit, hrb, heval⟩ := orChainAux_spec B w rest hw hrest
    refine ⟨by simp only [orChain, List.length_cons]; omega, hout, hfit, hrb, ?_⟩
    intro base hblen _
    simpa [orChain, List.any_cons] using heval base hblen

def notInputs (t : Nat) : List Gate :=
  List.ofFn (fun i : Fin t => Gate.mk GateOp.not [i.val])

lemma notInputs_spec (t : Nat) :
    (notInputs t).length = t ∧
    FanInTwoList (notInputs t) ∧
    ReadsBackFrom (t + 2) (notInputs t) ∧
    ∀ (x : List Bool), x.length = t + 2 → ∀ i : Fin t,
      (evalGates (notInputs t) x).getD (t + 2 + i.val) false = !(x.getD i.val false) := by
  refine ⟨by simp [notInputs], ?_, ?_, ?_⟩
  · intro g hg
    simp only [notInputs, List.mem_ofFn] at hg
    rcases hg with ⟨i, rfl⟩
    simp
  · intro j hj i hi
    simp only [notInputs, List.length_ofFn] at hj
    have hget : (notInputs t).getD j ⟨GateOp.or, []⟩ = Gate.mk GateOp.not [j] := by
      simp [notInputs, List.getD_eq_getElem?_getD, hj]
    rw [hget] at hi
    simp only [List.mem_singleton] at hi
    omega
  · intro x hx i
    have haux : ∀ m (hm : m ≤ t),
        ∀ r (hr : r < m),
          (evalGates (List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val])) x).getD (t + 2 + r) false =
            !(x.getD r false) := by
      intro m
      induction m with
      | zero => intro _ r hr; omega
      | succ m ih =>
        intro hm r hr
        have hsplit : List.ofFn (fun k : Fin (m + 1) => Gate.mk GateOp.not [k.val]) =
            List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val]) ++ [Gate.mk GateOp.not [m]] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            simp only [List.length_ofFn] at h1
            by_cases hlt : idx < m
            · have hlt' : idx < (List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val])).length := by simp [hlt]
              rw [List.getElem_append_left hlt', List.getElem_ofFn, List.getElem_ofFn]
            · have heq : idx = m := by omega
              have hge : (List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val])).length ≤ idx := by simp; omega
              rw [List.getElem_append_right hge, List.getElem_ofFn]
              simp [heq]
        rw [hsplit, evalGates_append]
        by_cases hrm : r < m
        · have hlt : t + 2 + r < (evalGates (List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val])) x).length := by
            rw [evalGates_length, hx, List.length_ofFn]; omega
          rw [evalGates_getD_prefix _ _ _ hlt]
          exact ih (by omega) r hrm
        · have heq : r = m := by omega
          rw [heq]
          have hlen : (evalGates (List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val])) x).length = t + 2 + m := by
            rw [evalGates_length, hx, List.length_ofFn]
          rw [← hlen, evalGates_singleton_last]
          have hmx : m < x.length := by omega
          have hpre := evalGates_getD_prefix (List.ofFn (fun k : Fin m => Gate.mk GateOp.not [k.val])) x m hmx
          dsimp only [GateOp.eval, List.map]
          rw [hpre]
          rfl
    exact haux t (le_refl t) i.val i.isLt

def mintermLayer (B : Nat) (bitWire : Nat) (prev : List Nat) : List Gate × List Nat :=
  let gs := prev.map (fun w => Gate.mk GateOp.and [w, bitWire])
  let ws := List.ofFn (fun i : Fin prev.length => B + i.val)
  (gs, ws)

lemma mintermLayer_spec (B bitWire : Nat) (prev : List Nat) (hbit : bitWire < B)
    (hprev : ∀ w ∈ prev, w < B) :
    let res := mintermLayer B bitWire prev
    res.1.length = prev.length ∧
    res.2.length = prev.length ∧
    (∀ w ∈ res.2, w < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → ∀ r (hr : r < prev.length),
      (evalGates res.1 base).getD (res.2.getD r 0) false =
        (base.getD (prev.getD r 0) false && base.getD bitWire false) := by
  refine ⟨by simp [mintermLayer], by simp [mintermLayer], ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mintermLayer, List.mem_ofFn] at hw
    rcases hw with ⟨i, rfl⟩
    simp only [mintermLayer, List.length_map]
    omega
  · intro g hg
    simp only [mintermLayer, List.mem_map] at hg
    rcases hg with ⟨w, _, rfl⟩
    simp
  · intro j hj i hi
    simp only [mintermLayer, List.length_map] at hj
    have hget : (prev.map (fun w => Gate.mk GateOp.and [w, bitWire])).getD j (Gate.mk GateOp.or []) =
        Gate.mk GateOp.and [prev.getD j 0, bitWire] := by
      simp [List.getD_eq_getElem?_getD, hj]
    change i ∈ ((prev.map (fun w => Gate.mk GateOp.and [w, bitWire])).getD j (Gate.mk GateOp.or [])).inputs at hi
    rw [hget] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · have hmem : prev.getD j 0 ∈ prev := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact List.getElem_mem hj
      exact Nat.lt_of_lt_of_le (hprev _ hmem) (Nat.le_add_right _ _)
    · omega
  · intro base hblen r hr
    have hws_get : (List.ofFn (fun i : Fin prev.length => B + i.val)).getD r 0 = B + r := by
      simp [List.getD_eq_getElem?_getD, hr]
    simp only [mintermLayer]
    rw [hws_get]
    have haux : ∀ (l : List Nat), (∀ w ∈ l, w < B) → ∀ r (hr : r < l.length),
        (evalGates (l.map (fun w => Gate.mk GateOp.and [w, bitWire])) base).getD (B + r) false =
          (base.getD (l.getD r 0) false && base.getD bitWire false) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ r hr; simp at hr
      | append_singleton xs x ih =>
        intro hxsx r hr
        have hxs : ∀ w ∈ xs, w < B := fun w hw => hxsx w (List.mem_append_left _ hw)
        have hx : x < B := hxsx x (List.mem_append_right _ (List.mem_singleton_self x))
        rw [List.map_append, List.map_singleton, evalGates_append]
        simp only [List.length_append, List.length_singleton] at hr
        by_cases hlt : r < xs.length
        · have hidx : B + r < (evalGates (xs.map (fun w => Gate.mk GateOp.and [w, bitWire])) base).length := by
            rw [evalGates_length, hblen, List.length_map]; omega
          rw [evalGates_getD_prefix _ _ _ hidx]
          have hget : (xs ++ [x]).getD r 0 = xs.getD r 0 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget]
          exact ih hxs r hlt
        · have heq : r = xs.length := by omega
          subst heq
          have hlen : (evalGates (xs.map (fun w => Gate.mk GateOp.and [w, bitWire])) base).length = B + xs.length := by
            rw [evalGates_length, hblen, List.length_map]
          rw [← hlen, evalGates_singleton_last]
          have hx' : x < base.length := by omega
          have hbit' : bitWire < base.length := by omega
          have hp1 := evalGates_getD_prefix (xs.map (fun w => Gate.mk GateOp.and [w, bitWire])) base x hx'
          have hp2 := evalGates_getD_prefix (xs.map (fun w => Gate.mk GateOp.and [w, bitWire])) base bitWire hbit'
          have hget : (xs ++ [x]).getD xs.length 0 = x := by
            simp [List.getD_eq_getElem?_getD]
          rw [hget]
          dsimp only [GateOp.eval, List.map]
          rw [hp1, hp2]
          simp
    exact haux prev hprev r hr

def mintermTree (B trueWire : Nat) : List (Nat × Nat) → List Gate × List Nat
  | [] => ([], [trueWire])
  | (posW, negW) :: rest =>
      let prev := mintermTree B trueWire rest
      let B1 := B + prev.1.length
      let l0 := mintermLayer B1 negW prev.2
      let B2 := B1 + l0.1.length
      let l1 := mintermLayer B2 posW prev.2
      (prev.1 ++ l0.1 ++ l1.1, l0.2 ++ l1.2)

lemma mintermTree_spec (B trueWire : Nat) (bits : List (Nat × Nat))
    (htrue : trueWire < B) (hbits : ∀ p ∈ bits, p.1 < B ∧ p.2 < B) :
    let res := mintermTree B trueWire bits
    res.1.length ≤ 2 * 2 ^ bits.length ∧
    res.2.length = 2 ^ bits.length ∧
    (∀ w ∈ res.2, w < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD trueWire false = true →
      (∀ p ∈ bits, base.getD p.2 false = !(base.getD p.1 false)) →
      ∀ v (hv : v < 2 ^ bits.length),
        (evalGates res.1 base).getD (res.2.getD v 0) false =
          decide (∀ r (hr : r < bits.length),
            base.getD (bits.getD (bits.length - 1 - r) (0, 0)).1 false = v.testBit r) := by
  induction bits with
  | nil =>
    refine ⟨by simp [mintermTree], by simp [mintermTree], ?_, FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    · intro w hw; simp [mintermTree] at hw; subst hw; simpa [mintermTree] using htrue
    · intro base _ htr _ v hv
      have hv0 : v = 0 := by simp at hv; omega
      subst hv0
      simp only [mintermTree, evalGates, List.foldl_nil, List.length_nil, List.getD_cons_zero,
        Nat.not_lt_zero, IsEmpty.forall_iff, forall_const, decide_true]
      exact htr
  | cons p rest ih =>
    rcases p with ⟨posW, negW⟩
    have hp : posW < B ∧ negW < B := hbits (posW, negW) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < B ∧ q.2 < B := fun q hq => hbits q (List.mem_cons_of_mem _ hq)
    obtain ⟨hlen, hwlen, hwlt, hfit, hrb, heval⟩ := ih hrest
    set prev := mintermTree B trueWire rest
    set B1 := B + prev.1.length
    have hneg1 : negW < B1 := by omega
    obtain ⟨hl0len, hl0wlen, hl0lt, hl0fit, hl0rb, hl0eval⟩ :=
      mintermLayer_spec B1 negW prev.2 hneg1 hwlt
    set l0 := mintermLayer B1 negW prev.2
    set B2 := B1 + l0.1.length
    have hpos2 : posW < B2 := by omega
    have hprev2 : ∀ w ∈ prev.2, w < B2 := fun w hw => Nat.lt_of_lt_of_le (hwlt w hw) (Nat.le_add_right _ _)
    obtain ⟨hl1len, hl1wlen, hl1lt, hl1fit, hl1rb, hl1eval⟩ :=
      mintermLayer_spec B2 posW prev.2 hpos2 hprev2
    set l1 := mintermLayer B2 posW prev.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (prev.1 ++ l0.1 ++ l1.1).length ≤ 2 * 2 ^ ((posW, negW) :: rest).length
      simp only [List.length_append, List.length_cons, pow_succ]
      rw [hl0len, hl1len, hwlen]
      omega
    · change (l0.2 ++ l1.2).length = 2 ^ ((posW, negW) :: rest).length
      simp only [List.length_append, List.length_cons, pow_succ]
      rw [hl0wlen, hl1wlen, hwlen]; ring
    · intro w hw
      change w ∈ l0.2 ++ l1.2 at hw
      change w < B + (prev.1 ++ l0.1 ++ l1.1).length
      simp only [List.mem_append] at hw
      simp only [List.length_append]
      rcases hw with hw0 | hw1
      · have := hl0lt w hw0; omega
      · have := hl1lt w hw1; omega
    · simp only [mintermTree]
      exact FanInTwoList_append (FanInTwoList_append hfit hl0fit) hl1fit
    · simp only [mintermTree]
      have hrb1 : ReadsBackFrom B (prev.1 ++ l0.1) := ReadsBackFrom_append hrb hl0rb
      have hrb2 : ReadsBackFrom (B + (prev.1 ++ l0.1).length) l1.1 := by
        simpa [List.length_append, Nat.add_assoc, B1, B2] using hl1rb
      exact ReadsBackFrom_append hrb1 hrb2
    · intro base hblen htr hneg v hv
      have hneg_p : base.getD negW false = !(base.getD posW false) :=
        hneg (posW, negW) (List.mem_cons_self ..)
      have hneg_rest : ∀ q ∈ rest, base.getD q.2 false = !(base.getD q.1 false) :=
        fun q hq => hneg q (List.mem_cons_of_mem _ hq)
      simp only [mintermTree]
      rw [evalGates_append, evalGates_append]
      set base1 := evalGates prev.1 base
      have hb1len : base1.length = B1 := by rw [evalGates_length, hblen]
      set base2 := evalGates l0.1 base1
      have hb2len : base2.length = B2 := by rw [evalGates_length, hb1len]
      simp only [List.length_cons, pow_succ] at hv
      by_cases hvlo : v < 2 ^ rest.length
      · have hget : (l0.2 ++ l1.2).getD v 0 = l0.2.getD v 0 := by
          have hv0 : v < l0.2.length := by rw [hl0wlen, hwlen]; exact hvlo
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hv0]
        rw [hget]
        have hlt2 : l0.2.getD v 0 < base2.length := by
          rw [hb2len]
          have hv0 : v < l0.2.length := by rw [hl0wlen, hwlen]; exact hvlo
          have hmem : l0.2.getD v 0 ∈ l0.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv0, Option.getD_some]
            exact List.getElem_mem hv0
          exact hl0lt _ hmem
        rw [evalGates_getD_prefix _ _ _ hlt2]
        have hvprev : v < prev.2.length := by rw [hwlen]; exact hvlo
        rw [hl0eval base1 hb1len v hvprev]
        have hneg_eq : base1.getD negW false = !(base.getD posW false) := by
          rw [evalGates_getD_prefix _ _ _ (by omega), hneg_p]
        rw [hneg_eq, heval base hblen htr hneg_rest v hvlo]
        have hbit_top : v.testBit rest.length = false := Nat.testBit_eq_false_of_lt hvlo
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        constructor
        · rintro ⟨h1, h2⟩ r hr
          simp only [List.length_cons] at hr
          by_cases hrl : r < rest.length
          · have hidx : rest.length + 1 - 1 - r = (rest.length - 1 - r) + 1 := by omega
            simp only [List.length_cons]
            rw [hidx]
            simpa [List.getD_eq_getElem?_getD] using h1 r hrl
          · have hreq : r = rest.length := by omega
            subst hreq
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self]
            simpa [List.getD_eq_getElem?_getD, hbit_top] using h2
        · intro hall
          constructor
          · intro r hrl
            have h := hall r (by simp only [List.length_cons]; omega)
            have hidx : rest.length + 1 - 1 - r = (rest.length - 1 - r) + 1 := by omega
            simp only [List.length_cons] at h
            rw [hidx] at h
            simpa [List.getD_eq_getElem?_getD] using h
          · have h := hall rest.length (by simp only [List.length_cons]; omega)
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self] at h
            simpa [List.getD_eq_getElem?_getD, hbit_top] using h
      · set v' := v - 2 ^ rest.length
        have hv' : v' < 2 ^ rest.length := by omega
        have hget : (l0.2 ++ l1.2).getD v 0 = l1.2.getD v' 0 := by
          have hge : l0.2.length ≤ v := by rw [hl0wlen, hwlen]; omega
          have hsub : v - l0.2.length = v' := by rw [hl0wlen, hwlen]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hsub]
        rw [hget]
        have hvprev : v' < prev.2.length := by rw [hwlen]; exact hv'
        rw [hl1eval base2 hb2len v' hvprev]
        have hpos_eq : base2.getD posW false = base.getD posW false := by
          rw [evalGates_getD_prefix _ _ _ (by omega), evalGates_getD_prefix _ _ _ (by omega)]
        have hprev_eq : base2.getD (prev.2.getD v' 0) false = base1.getD (prev.2.getD v' 0) false := by
          have hmem : prev.2.getD v' 0 ∈ prev.2 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvprev, Option.getD_some]
            exact List.getElem_mem hvprev
          rw [evalGates_getD_prefix _ _ _ (by rw [hb1len]; exact hwlt _ hmem)]
        rw [hpos_eq, hprev_eq, heval base hblen htr hneg_rest v' hv']
        have hv_eq : v = 2 ^ rest.length + v' := by omega
        have hbit_top : v.testBit rest.length = true := by
          rw [hv_eq, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (2 ^ rest.length + v') / 2 ^ rest.length = 1 := by
            rw [Nat.add_div_left _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hv']
          rw [hdiv]; rfl
        have hbit_lo : ∀ r < rest.length, v.testBit r = v'.testBit r := by
          intro r hrl
          rw [hv_eq, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ rest.length = 2 ^ r * 2 ^ (rest.length - r) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow, Nat.mul_add_div (Nat.pow_pos (by omega))]
          have heven : 2 ∣ 2 ^ (rest.length - r) := dvd_pow_self 2 (by omega)
          rcases heven with ⟨q, hq⟩
          rw [hq]
          simp [Nat.and_one_is_mod, Nat.mul_add_mod]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩ r hr
          simp only [List.length_cons] at hr
          by_cases hrl : r < rest.length
          · have hidx : rest.length + 1 - 1 - r = (rest.length - 1 - r) + 1 := by omega
            simp only [List.length_cons]
            rw [hidx, hbit_lo r hrl]
            simpa [List.getD_eq_getElem?_getD] using h1 r hrl
          · have hreq : r = rest.length := by omega
            subst hreq
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self]
            simpa [List.getD_eq_getElem?_getD, hbit_top] using h2
        · intro hall
          constructor
          · intro r hrl
            have h := hall r (by simp only [List.length_cons]; omega)
            have hidx : rest.length + 1 - 1 - r = (rest.length - 1 - r) + 1 := by omega
            simp only [List.length_cons] at h
            rw [hidx, hbit_lo r hrl] at h
            simpa [List.getD_eq_getElem?_getD] using h
          · have h := hall rest.length (by simp only [List.length_cons]; omega)
            simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self] at h
            simpa [List.getD_eq_getElem?_getD, hbit_top] using h

def mapOrChains {ι : Type*} (B falseWire : Nat) (wsOf : ι → List Nat) : List ι → List Gate × (List Nat)
  | [] => ([], [])
  | x :: rest =>
      let c := orChain B falseWire (wsOf x)
      let r := mapOrChains (B + c.1.length) falseWire wsOf rest
      (c.1 ++ r.1, c.2 :: r.2)

lemma mapOrChains_spec {ι : Type*} (B falseWire : Nat) (wsOf : ι → List Nat) (xs : List ι)
    (hfalse : falseWire < B) (hws : ∀ x ∈ xs, ∀ w ∈ wsOf x, w < B) :
    let res := mapOrChains B falseWire wsOf xs
    res.1.length ≤ (xs.map (fun x => (wsOf x).length)).sum ∧
    res.2.length = xs.length ∧
    (∀ w ∈ res.2, w < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD falseWire false = false →
      ∀ r (hr : r < xs.length),
        (evalGates res.1 base).getD (res.2.getD r 0) false =
          (wsOf (xs[r]'hr)).any (fun w => base.getD w false) := by
  induction xs generalizing B with
  | nil =>
    refine ⟨by simp [mapOrChains], by simp [mapOrChains], by simp [mapOrChains],
      FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro _ _ _ r hr; simp at hr
  | cons x rest ih =>
    have hx : ∀ w ∈ wsOf x, w < B := hws x (List.mem_cons_self ..)
    obtain ⟨hclen, hcout, hcfit, hcrb, hceval⟩ := orChain_spec B falseWire (wsOf x) hfalse hx
    set c := orChain B falseWire (wsOf x)
    have hf1 : falseWire < B + c.1.length := Nat.lt_of_lt_of_le hfalse (Nat.le_add_right _ _)
    have hrest : ∀ y ∈ rest, ∀ w ∈ wsOf y, w < B + c.1.length := fun y hy w hw =>
      Nat.lt_of_lt_of_le (hws y (List.mem_cons_of_mem x hy) w hw) (Nat.le_add_right _ _)
    obtain ⟨hrlen, hrwlen, hrwlt, hrfit, hrrb, hreval⟩ := ih (B + c.1.length) hf1 hrest
    set r := mapOrChains (B + c.1.length) falseWire wsOf rest
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (c.1 ++ r.1).length ≤ ((x :: rest).map (fun y => (wsOf y).length)).sum
      simp only [List.length_append, List.map_cons, List.sum_cons]; omega
    · change (c.2 :: r.2).length = (x :: rest).length
      simp only [List.length_cons, hrwlen]
    · intro w hw
      change w ∈ c.2 :: r.2 at hw
      change w < B + (c.1 ++ r.1).length
      simp only [List.mem_cons] at hw
      simp only [List.length_append]
      rcases hw with rfl | hw'
      · omega
      · have := hrwlt w hw'; omega
    · simp only [mapOrChains]; exact FanInTwoList_append hcfit hrfit
    · simp only [mapOrChains]; exact ReadsBackFrom_append hcrb hrrb
    · intro base hblen hfb idx hidx
      simp only [mapOrChains]
      rw [evalGates_append]
      set base1 := evalGates c.1 base
      have hb1len : base1.length = B + c.1.length := by rw [evalGates_length, hblen]
      have hfb1 : base1.getD falseWire false = false := by
        rw [evalGates_getD_prefix _ _ _ (by omega), hfb]
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [evalGates_getD_prefix _ _ _ (by rw [hb1len]; exact hcout)]
        exact hceval base hblen hfb
      | succ idx' =>
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        have hidx' : idx' < rest.length := by simp at hidx; omega
        rw [hreval base1 hb1len hfb1 idx' hidx']
        apply list_any_congr
        intro w hw
        have hwB : w < base.length := by
          rw [hblen]
          exact hws (rest[idx']'hidx') (List.mem_cons_of_mem x (List.getElem_mem hidx')) w hw
        exact evalGates_getD_prefix c.1 base w hwB

def zipAndGates (B : Nat) : List (Nat × Nat) → List Gate × List Nat
  | [] => ([], [])
  | (a, b) :: rest =>
      let r := zipAndGates (B + 1) rest
      (⟨GateOp.and, [a, b]⟩ :: r.1, B :: r.2)

lemma zipAndGates_spec (B : Nat) (ps : List (Nat × Nat))
    (hps : ∀ p ∈ ps, p.1 < B ∧ p.2 < B) :
    let res := zipAndGates B ps
    res.1.length = ps.length ∧
    res.2.length = ps.length ∧
    (∀ w ∈ res.2, w < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → ∀ r (hr : r < ps.length),
      (evalGates res.1 base).getD (res.2.getD r 0) false =
        (base.getD (ps[r]'hr).1 false && base.getD (ps[r]'hr).2 false) := by
  induction ps generalizing B with
  | nil =>
    refine ⟨rfl, rfl, by simp [zipAndGates], FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro _ _ r hr; simp at hr
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hab : a < B ∧ b < B := hps (a, b) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < B + 1 ∧ q.2 < B + 1 := fun q hq =>
      let h := hps q (List.mem_cons_of_mem _ hq)
      ⟨Nat.lt_trans h.1 (Nat.lt_succ_self B), Nat.lt_trans h.2 (Nat.lt_succ_self B)⟩
    obtain ⟨hrlen, hrwlen, hrwlt, hrfit, hrrb, hreval⟩ := ih (B + 1) hrest
    let g : Gate := ⟨GateOp.and, [a, b]⟩
    have hg_fit : FanInTwoList [g] := FanInTwoList_singleton (by simp [g]) (by simp [g])
    have hg_rb : ReadsBackFrom B [g] :=
      ReadsBackFrom_singleton (by intro i hi; simp [g] at hi; rcases hi with rfl | rfl; exact hab.1; exact hab.2)
    refine ⟨by simp [zipAndGates, hrlen], by simp [zipAndGates, hrwlen], ?_, ?_, ?_, ?_⟩
    · intro w hw
      simp only [zipAndGates, List.mem_cons] at hw
      simp only [zipAndGates, List.length_cons]
      rcases hw with rfl | hw'
      · omega
      · have := hrwlt w hw'; omega
    · simp only [zipAndGates]
      exact FanInTwoList_append hg_fit hrfit
    · simp only [zipAndGates]
      exact ReadsBackFrom_append hg_rb (by simpa using hrrb)
    · intro base hblen idx hidx
      simp only [zipAndGates]
      rw [evalGates_cons]
      set base1 := base ++ [g.op.eval (g.inputs.map fun i => base.getD i false)]
      have hb1len : base1.length = B + 1 := by simp [base1, hblen]
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [evalGates_getD_prefix _ _ _ (by omega)]
        rw [← hblen]
        simp [base1, g, GateOp.eval, List.getD_eq_getElem?_getD]
      | succ idx' =>
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        have hidx' : idx' < rest.length := by simp at hidx; omega
        rw [hreval base1 hb1len idx' hidx']
        have hq := hps (rest[idx']'hidx') (List.mem_cons_of_mem _ (List.getElem_mem hidx'))
        have h1 : base1.getD (rest[idx']'hidx').1 false = base.getD (rest[idx']'hidx').1 false := by
          simp [base1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : (rest[idx']'hidx').1 < base.length)]
        have h2 : base1.getD (rest[idx']'hidx').2 false = base.getD (rest[idx']'hidx').2 false := by
          simp [base1, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : (rest[idx']'hidx').2 < base.length)]
        rw [h1, h2]

lemma mod_eq_iff_testBit (x y u : Nat) (hy : y < 2 ^ u) :
    x % 2 ^ u = y ↔ ∀ r < u, x.testBit r = y.testBit r := by
  constructor
  · intro h r hr
    rw [← h, Nat.testBit_mod_two_pow]
    simp [hr]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hru : r < u
    · simp [Nat.testBit_mod_two_pow, hru, h r hru]
    · have h1 : (x % 2 ^ u).testBit r = false := by
        simp [Nat.testBit_mod_two_pow, hru]
      have h2 : y.testBit r = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]

lemma div_eq_iff_testBit (x y u m : Nat) (hx : x < 2 ^ (u + m)) (hy : y < 2 ^ m) :
    x / 2 ^ u = y ↔ ∀ r < m, x.testBit (u + r) = y.testBit r := by
  have hlt : x / 2 ^ u < 2 ^ m := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_add, Nat.add_comm]
    exact hx
  constructor
  · intro h r hr
    rw [← h, Nat.testBit_div_two_pow, Nat.add_comm]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hrm : r < m
    · rw [Nat.testBit_div_two_pow, Nat.add_comm, h r hrm]
    · have h1 : (x / 2 ^ u).testBit r = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : y.testBit r = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]

lemma build_parity_circuit {k t u Pcnt : Nat} (hut : u ≤ t) (hk : k ≤ 2 ^ t)
    (phi : Fin Pcnt → Fin 2 → Fin (2 ^ u) → Bool)
    (buckets : Fin Pcnt → List (Fin (2 ^ (t - u)))) :
    let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]
    ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (t + 2) C ∧
      C.size ≤ t + 2 * 2 ^ u + 2 * 2 ^ (t - u) +
        2 * Pcnt * (2 ^ u + 2) + ∑ p : Fin Pcnt, (buckets p).length ∧
      ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ (i : Fin 2) (j : Fin k),
        (C.wires (raw j)).getD (out i).val false =
          decide (∃ p : Fin Pcnt,
            (⟨j.val / 2 ^ u, by
              rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_add, Nat.sub_add_cancel hut]
              exact Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin (2 ^ (t - u))) ∈ buckets p ∧
            phi p i ⟨j.val % 2 ^ u, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ = true) := by
  intro raw
  let U := 2 ^ u
  let H := 2 ^ (t - u)
  have hraw_len : ∀ j : Fin k, (raw j).length = t + 2 := by
    intro j; simp [raw]
  have hraw_bit : ∀ (j : Fin k) (r : Nat) (hr : r < t), (raw j).getD r false = j.val.testBit r := by
    intro j r hr
    simp [raw, List.getD_eq_getElem?_getD, List.getElem?_append_left, hr]
  have hraw_false : ∀ j : Fin k, (raw j).getD t false = false := by
    intro j
    simp [raw, List.getD_eq_getElem?_getD]
  have hraw_true : ∀ j : Fin k, (raw j).getD (t + 1) false = true := by
    intro j
    simp [raw, List.getD_eq_getElem?_getD]
  obtain ⟨hg1_len, hg1_fit, hg1_rb, hg1_eval⟩ := notInputs_spec t
  set gs1 := notInputs t
  set B1 := t + 2 + gs1.length
  set loBits : List (Nat × Nat) :=
    List.ofFn (fun r : Fin u => (u - 1 - r.val, t + 2 + (u - 1 - r.val)))
  have hlo_len : loBits.length = u := by simp [loBits]
  have hlo_lt : ∀ p ∈ loBits, p.1 < B1 ∧ p.2 < B1 := by
    intro p hp
    simp only [loBits, List.mem_ofFn] at hp
    rcases hp with ⟨r, rfl⟩
    have : u - 1 - r.val < t := by omega
    omega
  obtain ⟨hg2_len, hw2_len, hw2_lt, hg2_fit, hg2_rb, hg2_eval⟩ :=
    mintermTree_spec B1 (t + 1) loBits (by omega) hlo_lt
  set res2 := mintermTree B1 (t + 1) loBits
  set B2 := B1 + res2.1.length
  set hiBits : List (Nat × Nat) :=
    List.ofFn (fun r : Fin (t - u) => (u + (t - u - 1 - r.val), t + 2 + (u + (t - u - 1 - r.val))))
  have hhi_len : hiBits.length = t - u := by simp [hiBits]
  have hhi_lt : ∀ p ∈ hiBits, p.1 < B2 ∧ p.2 < B2 := by
    intro p hp
    simp only [hiBits, List.mem_ofFn] at hp
    rcases hp with ⟨r, rfl⟩
    have : u + (t - u - 1 - r.val) < t := by omega
    omega
  obtain ⟨hg3_len, hw3_len, hw3_lt, hg3_fit, hg3_rb, hg3_eval⟩ :=
    mintermTree_spec B2 (t + 1) hiBits (by omega) hhi_lt
  set res3 := mintermTree B2 (t + 1) hiBits
  set B3 := B2 + res3.1.length
  have hw2_lt3 : ∀ w ∈ res2.2, w < B3 := fun w hw => Nat.lt_of_lt_of_le (hw2_lt w hw) (Nat.le_add_right _ _)
  set pList : List (Fin Pcnt) := List.finRange Pcnt
  set phiWs : Fin 2 → Fin Pcnt → List Nat := fun i p =>
    ((List.finRange U).filter (fun β => phi p i β)).map (fun β => res2.2.getD β.val 0)
  have hphiWs_lt : ∀ i p, ∀ w ∈ phiWs i p, w < B3 := by
    intro i p w hw
    simp only [phiWs, List.mem_map, List.mem_filter] at hw
    rcases hw with ⟨β, _, rfl⟩
    have hβ : β.val < res2.2.length := by rw [hw2_len, hlo_len]; exact β.isLt
    have hmem : res2.2.getD β.val 0 ∈ res2.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hβ, Option.getD_some]
      exact List.getElem_mem hβ
    exact hw2_lt3 _ hmem
  have hphiWs_len : ∀ i p, (phiWs i p).length ≤ U := by
    intro i p
    simp only [phiWs, List.length_map]
    calc
      ((List.finRange U).filter (fun β => phi p i β)).length ≤ (List.finRange U).length :=
        List.length_filter_le _ _
      _ = U := List.length_finRange
  obtain ⟨hg4_len, hw4_len, hw4_lt, hg4_fit, hg4_rb, hg4_eval⟩ :=
    mapOrChains_spec B3 t (phiWs 0) pList (by omega) (fun p _ => hphiWs_lt 0 p)
  set res4 := mapOrChains B3 t (phiWs 0) pList
  set B4 := B3 + res4.1.length
  obtain ⟨hg5_len, hw5_len, hw5_lt, hg5_fit, hg5_rb, hg5_eval⟩ :=
    mapOrChains_spec B4 t (phiWs 1) pList (by omega)
      (fun p _ w hw => Nat.lt_of_lt_of_le (hphiWs_lt 1 p w hw) (Nat.le_add_right _ _))
  set res5 := mapOrChains B4 t (phiWs 1) pList
  set B5 := B4 + res5.1.length
  set qWs : Fin Pcnt → List Nat := fun p => (buckets p).map (fun α => res3.2.getD α.val 0)
  have hqWs_lt : ∀ p, ∀ w ∈ qWs p, w < B5 := by
    intro p w hw
    simp only [qWs, List.mem_map] at hw
    rcases hw with ⟨α, _, rfl⟩
    have hα : α.val < res3.2.length := by rw [hw3_len, hhi_len]; exact α.isLt
    have hmem : res3.2.getD α.val 0 ∈ res3.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hα, Option.getD_some]
      exact List.getElem_mem hα
    have := hw3_lt _ hmem
    omega
  obtain ⟨hg6_len, hw6_len, hw6_lt, hg6_fit, hg6_rb, hg6_eval⟩ :=
    mapOrChains_spec B5 t qWs pList (by omega) (fun p _ => hqWs_lt p)
  set res6 := mapOrChains B5 t qWs pList
  set B6 := B5 + res6.1.length
  set pairs0 : List (Nat × Nat) :=
    List.ofFn (fun p : Fin Pcnt => (res6.2.getD p.val 0, res4.2.getD p.val 0))
  have hpairs0_lt : ∀ q ∈ pairs0, q.1 < B6 ∧ q.2 < B6 := by
    intro q hq
    simp only [pairs0, List.mem_ofFn] at hq
    rcases hq with ⟨p, rfl⟩
    have hp6 : p.val < res6.2.length := by rw [hw6_len]; simp [pList]
    have hp4 : p.val < res4.2.length := by rw [hw4_len]; simp [pList]
    have hm6 : res6.2.getD p.val 0 ∈ res6.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp6, Option.getD_some]
      exact List.getElem_mem hp6
    have hm4 : res4.2.getD p.val 0 ∈ res4.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp4, Option.getD_some]
      exact List.getElem_mem hp4
    have := hw6_lt _ hm6
    have := hw4_lt _ hm4
    omega
  obtain ⟨hg7_len, hw7_len, hw7_lt, hg7_fit, hg7_rb, hg7_eval⟩ :=
    zipAndGates_spec B6 pairs0 hpairs0_lt
  set res7 := zipAndGates B6 pairs0
  set B7 := B6 + res7.1.length
  obtain ⟨hg8_len, hw8_lt, hg8_fit, hg8_rb, hg8_eval⟩ :=
    orChain_spec B7 t res7.2 (by omega) hw7_lt
  set res8 := orChain B7 t res7.2
  set B8 := B7 + res8.1.length
  set pairs1 : List (Nat × Nat) :=
    List.ofFn (fun p : Fin Pcnt => (res6.2.getD p.val 0, res5.2.getD p.val 0))
  have hpairs1_lt : ∀ q ∈ pairs1, q.1 < B8 ∧ q.2 < B8 := by
    intro q hq
    simp only [pairs1, List.mem_ofFn] at hq
    rcases hq with ⟨p, rfl⟩
    have hp6 : p.val < res6.2.length := by rw [hw6_len]; simp [pList]
    have hp5 : p.val < res5.2.length := by rw [hw5_len]; simp [pList]
    have hm6 : res6.2.getD p.val 0 ∈ res6.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp6, Option.getD_some]
      exact List.getElem_mem hp6
    have hm5 : res5.2.getD p.val 0 ∈ res5.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp5, Option.getD_some]
      exact List.getElem_mem hp5
    have := hw6_lt _ hm6
    have := hw5_lt _ hm5
    omega
  obtain ⟨hg9_len, hw9_len, hw9_lt, hg9_fit, hg9_rb, hg9_eval⟩ :=
    zipAndGates_spec B8 pairs1 hpairs1_lt
  set res9 := zipAndGates B8 pairs1
  set B9 := B8 + res9.1.length
  obtain ⟨hg10_len, hw10_lt, hg10_fit, hg10_rb, hg10_eval⟩ :=
    orChain_spec B9 t res9.2 (by omega) hw9_lt
  set res10 := orChain B9 t res9.2
  set allGates := gs1 ++ res2.1 ++ res3.1 ++ res4.1 ++ res5.1 ++ res6.1 ++ res7.1 ++ res8.1 ++ res9.1 ++ res10.1
  let C : Circuit := ⟨allGates, 0⟩
  have hCsize : C.size = gs1.length + res2.1.length + res3.1.length + res4.1.length + res5.1.length +
      res6.1.length + res7.1.length + res8.1.length + res9.1.length + res10.1.length := by
    simp [C, Circuit.size, allGates, List.length_append, Nat.add_assoc]
  have hsum_phi : ∀ i, (pList.map (fun p => (phiWs i p).length)).sum ≤ Pcnt * U := by
    intro i
    have h1 : (pList.map (fun p => (phiWs i p).length)).sum ≤ (pList.map (fun _ => U)).sum := by
      have aux : ∀ (l : List (Fin Pcnt)) (f g : Fin Pcnt → Nat),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg a (List.mem_cons_self ..)) (ih (fun x hx => hfg x (List.mem_cons_of_mem a hx)))
      exact aux pList _ _ (fun p _ => hphiWs_len i p)
    have h2 : (pList.map (fun _ => U)).sum = Pcnt * U := by
      simp [pList, List.map_const', List.sum_replicate]
    omega
  have hsum_q : (pList.map (fun p => (qWs p).length)).sum = ∑ p : Fin Pcnt, (buckets p).length := by
    have h1 : (pList.map (fun p => (qWs p).length)) = (List.finRange Pcnt).map (fun p => (buckets p).length) := by
      apply List.map_congr_left
      intro p _; simp [qWs]
    rw [h1, ← Fin.sum_univ_def]
  have hCsize_le : C.size ≤ t + 2 * U + 2 * H + 2 * Pcnt * (U + 2) + ∑ p : Fin Pcnt, (buckets p).length := by
    have h4 : res4.1.length ≤ Pcnt * U := le_trans hg4_len (hsum_phi 0)
    have h5 : res5.1.length ≤ Pcnt * U := le_trans hg5_len (hsum_phi 1)
    have h6 : res6.1.length ≤ ∑ p : Fin Pcnt, (buckets p).length := by rw [← hsum_q]; exact hg6_len
    have h7 : res7.1.length = Pcnt := by rw [hg7_len]; simp [pairs0]
    have h8 : res8.1.length ≤ Pcnt := le_trans hg8_len (by rw [hw7_len]; simp [pairs0])
    have h9 : res9.1.length = Pcnt := by rw [hg9_len]; simp [pairs1]
    have h10 : res10.1.length ≤ Pcnt := le_trans hg10_len (by rw [hw9_len]; simp [pairs1])
    rw [hCsize, hg1_len]
    rw [hlo_len] at hg2_len
    rw [hhi_len] at hg3_len
    have hmul2 : 2 * Pcnt * (U + 2) = Pcnt * U + Pcnt * U + Pcnt + Pcnt + Pcnt + Pcnt := by ring
    omega
  have hCfit : FanInTwo C := by
    show FanInTwoList allGates
    exact FanInTwoList_append (FanInTwoList_append (FanInTwoList_append (FanInTwoList_append
      (FanInTwoList_append (FanInTwoList_append (FanInTwoList_append (FanInTwoList_append
      (FanInTwoList_append hg1_fit hg2_fit) hg3_fit) hg4_fit) hg5_fit) hg6_fit) hg7_fit) hg8_fit) hg9_fit) hg10_fit
  have hCrb : ReadsBack (t + 2) C := by
    show ReadsBackFrom (t + 2) allGates
    have r2 := ReadsBackFrom_append hg1_rb hg2_rb
    have r3 := ReadsBackFrom_append r2 (by simpa [List.length_append, Nat.add_assoc, B1, B2] using hg3_rb)
    have r4 := ReadsBackFrom_append r3 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3] using hg4_rb)
    have r5 := ReadsBackFrom_append r4 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3, B4] using hg5_rb)
    have r6 := ReadsBackFrom_append r5 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3, B4, B5] using hg6_rb)
    have r7 := ReadsBackFrom_append r6 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3, B4, B5, B6] using hg7_rb)
    have r8 := ReadsBackFrom_append r7 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3, B4, B5, B6, B7] using hg8_rb)
    have r9 := ReadsBackFrom_append r8 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3, B4, B5, B6, B7, B8] using hg9_rb)
    exact ReadsBackFrom_append r9 (by simpa [List.length_append, Nat.add_assoc, B1, B2, B3, B4, B5, B6, B7, B8, B9] using hg10_rb)
  have hout0_lt : res8.2 < t + 2 + C.size := by rw [hCsize]; omega
  have hout1_lt : res10.2 < t + 2 + C.size := by rw [hCsize]; omega
  let out : Fin 2 → Fin (t + 2 + C.size) := fun i =>
    if i.val = 0 then ⟨res8.2, hout0_lt⟩ else ⟨res10.2, hout1_lt⟩
  refine ⟨C, hCfit, hCrb, hCsize_le, out, ?_⟩
  intro i j
  set w0 := raw j
  set w1 := evalGates gs1 w0
  set w2 := evalGates res2.1 w1
  set w3 := evalGates res3.1 w2
  set w4 := evalGates res4.1 w3
  set w5 := evalGates res5.1 w4
  set w6 := evalGates res6.1 w5
  set w7 := evalGates res7.1 w6
  set w8 := evalGates res8.1 w7
  set w9 := evalGates res9.1 w8
  set w10 := evalGates res10.1 w9
  have hCw : C.wires (raw j) = w10 := by
    change evalGates allGates w0 = w10
    simp only [allGates, evalGates_append, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10]
  have hw0_len : w0.length = t + 2 := hraw_len j
  have hw1_len' : w1.length = B1 := by rw [evalGates_length, hw0_len]
  have hw2_len' : w2.length = B2 := by rw [evalGates_length, hw1_len']
  have hw3_len' : w3.length = B3 := by rw [evalGates_length, hw2_len']
  have hw4_len' : w4.length = B4 := by rw [evalGates_length, hw3_len']
  have hw5_len' : w5.length = B5 := by rw [evalGates_length, hw4_len']
  have hw6_len' : w6.length = B6 := by rw [evalGates_length, hw5_len']
  have hw7_len' : w7.length = B7 := by rw [evalGates_length, hw6_len']
  have hw8_len' : w8.length = B8 := by rw [evalGates_length, hw7_len']
  have hw9_len' : w9.length = B9 := by rw [evalGates_length, hw8_len']
  have hw1_true : w1.getD (t + 1) false = true := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hraw_true j]
  have hw2_true : w2.getD (t + 1) false = true := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw1_true]
  have hw1_false : w1.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hraw_false j]
  have hw2_false : w2.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw1_false]
  have hw3_false : w3.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw2_false]
  have hw4_false : w4.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw3_false]
  have hw5_false : w5.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw4_false]
  have hw6_false : w6.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw5_false]
  have hw7_false : w7.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw6_false]
  have hw8_false : w8.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw7_false]
  have hw9_false : w9.getD t false = false := by
    rw [evalGates_getD_prefix _ _ _ (by omega), hw8_false]
  have hlo_val : ∀ β : Fin U, w3.getD (res2.2.getD β.val 0) false = decide (j.val % U = β.val) := by
    intro β
    have hβ : β.val < res2.2.length := by rw [hw2_len, hlo_len]; exact β.isLt
    have hmem : res2.2.getD β.val 0 ∈ res2.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hβ, Option.getD_some]
      exact List.getElem_mem hβ
    rw [evalGates_getD_prefix res3.1 w2 _ (by rw [hw2_len']; exact hw2_lt _ hmem)]
    have hneg_lo : ∀ p ∈ loBits, w1.getD p.2 false = !(w1.getD p.1 false) := by
      intro p hp
      simp only [loBits, List.mem_ofFn] at hp
      rcases hp with ⟨r, rfl⟩
      have hrt : u - 1 - r.val < t := by omega
      rw [hg1_eval w0 hw0_len ⟨u - 1 - r.val, hrt⟩, evalGates_getD_prefix _ _ _ (by omega)]
    rw [hg2_eval w1 hw1_len' hw1_true hneg_lo β.val (by rw [hlo_len]; exact β.isLt)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [mod_eq_iff_testBit j.val β.val u β.isLt]
    constructor
    · intro h r hru
      have h1 := h r (by rw [hlo_len]; exact hru)
      have hidx : loBits.length - 1 - r < u := by rw [hlo_len]; omega
      have hget : loBits.getD (loBits.length - 1 - r) (0, 0) = (r, t + 2 + r) := by
        simp only [loBits, hlo_len, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_ofFn, Option.getD_some, Prod.mk.injEq]
        omega
      rw [hget] at h1
      rw [evalGates_getD_prefix _ _ _ (by omega), hraw_bit j r (by omega)] at h1
      exact h1
    · intro h r hr
      rw [hlo_len] at hr
      have hget : loBits.getD (loBits.length - 1 - r) (0, 0) = (r, t + 2 + r) := by
        simp only [loBits, hlo_len, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_ofFn, Option.getD_some, Prod.mk.injEq]
        omega
      rw [hget, evalGates_getD_prefix _ _ _ (by omega), hraw_bit j r (by omega)]
      exact h r hr
  have hhi_val : ∀ α : Fin H, w5.getD (res3.2.getD α.val 0) false = decide (j.val / U = α.val) := by
    intro α
    have hα : α.val < res3.2.length := by rw [hw3_len, hhi_len]; exact α.isLt
    have hmem : res3.2.getD α.val 0 ∈ res3.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hα, Option.getD_some]
      exact List.getElem_mem hα
    have hlt3 : res3.2.getD α.val 0 < B3 := hw3_lt _ hmem
    rw [evalGates_getD_prefix res5.1 w4 _ (by omega), evalGates_getD_prefix res4.1 w3 _ (by omega)]
    have hneg_hi : ∀ p ∈ hiBits, w2.getD p.2 false = !(w2.getD p.1 false) := by
      intro p hp
      simp only [hiBits, List.mem_ofFn] at hp
      rcases hp with ⟨r, rfl⟩
      have hrt : u + (t - u - 1 - r.val) < t := by omega
      rw [evalGates_getD_prefix res2.1 w1 _ (by omega), evalGates_getD_prefix res2.1 w1 _ (by omega)]
      rw [hg1_eval w0 hw0_len ⟨u + (t - u - 1 - r.val), hrt⟩, evalGates_getD_prefix _ _ _ (by omega)]
    rw [hg3_eval w2 hw2_len' hw2_true hneg_hi α.val (by rw [hhi_len]; exact α.isLt)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hj_lt : j.val < 2 ^ (u + (t - u)) := by
      rw [Nat.add_sub_cancel' hut]; exact Nat.lt_of_lt_of_le j.isLt hk
    rw [div_eq_iff_testBit j.val α.val u (t - u) hj_lt α.isLt]
    constructor
    · intro h r hrm
      have h1 := h r (by rw [hhi_len]; exact hrm)
      have hget : hiBits.getD (hiBits.length - 1 - r) (0, 0) = (u + r, t + 2 + (u + r)) := by
        simp only [hiBits, hhi_len, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_ofFn, Option.getD_some, Prod.mk.injEq]
        omega
      rw [hget] at h1
      rw [evalGates_getD_prefix res2.1 w1 _ (by omega), evalGates_getD_prefix gs1 w0 _ (by omega),
        hraw_bit j (u + r) (by omega)] at h1
      exact h1
    · intro h r hr
      rw [hhi_len] at hr
      have hget : hiBits.getD (hiBits.length - 1 - r) (0, 0) = (u + r, t + 2 + (u + r)) := by
        simp only [hiBits, hhi_len, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp only [List.getElem_ofFn, Option.getD_some, Prod.mk.injEq]
        omega
      rw [hget, evalGates_getD_prefix res2.1 w1 _ (by omega), evalGates_getD_prefix gs1 w0 _ (by omega),
        hraw_bit j (u + r) (by omega)]
      exact h r hr
  have hphi0_val : ∀ p : Fin Pcnt,
      w6.getD (res4.2.getD p.val 0) false = phi p 0 ⟨j.val % U, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := by
    intro p
    have hp4 : p.val < res4.2.length := by rw [hw4_len]; simp [pList]
    have hmem : res4.2.getD p.val 0 ∈ res4.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp4, Option.getD_some]
      exact List.getElem_mem hp4
    have hlt4 : res4.2.getD p.val 0 < B4 := hw4_lt _ hmem
    rw [evalGates_getD_prefix res6.1 w5 _ (by omega), evalGates_getD_prefix res5.1 w4 _ (by omega)]
    have hpl : p.val < pList.length := by simp [pList]
    rw [hg4_eval w3 hw3_len' hw3_false p.val hpl]
    have hpeq : pList[p.val]'hpl = p := by simp [pList]
    rw [hpeq]
    apply Bool.eq_iff_iff.mpr
    simp only [phiWs, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, hlo_val, decide_eq_true_eq]
    constructor
    · rintro ⟨β, hφ, hβeq⟩
      have : β = ⟨j.val % U, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := Fin.ext hβeq.symm
      simpa [this] using hφ
    · intro hφ
      exact ⟨⟨j.val % U, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩, hφ, rfl⟩
  have hphi1_val : ∀ p : Fin Pcnt,
      w8.getD (res5.2.getD p.val 0) false = phi p 1 ⟨j.val % U, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := by
    intro p
    have hp5 : p.val < res5.2.length := by rw [hw5_len]; simp [pList]
    have hmem : res5.2.getD p.val 0 ∈ res5.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp5, Option.getD_some]
      exact List.getElem_mem hp5
    have hlt5 : res5.2.getD p.val 0 < B5 := hw5_lt _ hmem
    rw [evalGates_getD_prefix res8.1 w7 _ (by omega), evalGates_getD_prefix res7.1 w6 _ (by omega),
      evalGates_getD_prefix res6.1 w5 _ (by omega)]
    have hpl : p.val < pList.length := by simp [pList]
    rw [hg5_eval w4 hw4_len' hw4_false p.val hpl]
    have hpeq : pList[p.val]'hpl = p := by simp [pList]
    rw [hpeq]
    apply Bool.eq_iff_iff.mpr
    simp only [phiWs, List.any_map, List.any_eq_true, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply]
    have hlo4 : ∀ β : Fin U, w4.getD (res2.2.getD β.val 0) false = decide (j.val % U = β.val) := by
      intro β
      have hβ : β.val < res2.2.length := by rw [hw2_len, hlo_len]; exact β.isLt
      have hmb : res2.2.getD β.val 0 ∈ res2.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hβ, Option.getD_some]
        exact List.getElem_mem hβ
      rw [evalGates_getD_prefix res4.1 w3 _ (by rw [hw3_len']; exact hw2_lt3 _ hmb), hlo_val β]
    simp only [hlo4, decide_eq_true_eq]
    constructor
    · rintro ⟨β, hφ, hβeq⟩
      have : β = ⟨j.val % U, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩ := Fin.ext hβeq.symm
      simpa [this] using hφ
    · intro hφ
      exact ⟨⟨j.val % U, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩, hφ, rfl⟩
  set αj : Fin H := ⟨j.val / U, by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega)), ← pow_add, Nat.sub_add_cancel hut]
    exact Nat.lt_of_lt_of_le j.isLt hk⟩
  have hq_val : ∀ p : Fin Pcnt, w6.getD (res6.2.getD p.val 0) false = decide (αj ∈ buckets p) := by
    intro p
    have hpl : p.val < pList.length := by simp [pList]
    rw [hg6_eval w5 hw5_len' hw5_false p.val hpl]
    have hpeq : pList[p.val]'hpl = p := by simp [pList]
    rw [hpeq]
    apply Bool.eq_iff_iff.mpr
    simp only [qWs, List.any_map, List.any_eq_true, Function.comp_apply, hhi_val, decide_eq_true_eq]
    constructor
    · rintro ⟨α, hαmem, hαeq⟩
      have : α = αj := Fin.ext hαeq.symm
      simpa [this] using hαmem
    · intro hmem
      exact ⟨αj, hmem, rfl⟩
  rw [hCw]
  fin_cases i
  · change w10.getD res8.2 false = _
    rw [evalGates_getD_prefix res10.1 w9 _ (by omega), evalGates_getD_prefix res9.1 w8 _ (by omega)]
    rw [hg8_eval w7 hw7_len' hw7_false]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hwt⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hw
      have hrp : r < pairs0.length := by rw [← hw7_len]; exact hr
      have hget : res7.2.getD r 0 = res7.2[r]'hr := by simp [List.getD_eq_getElem?_getD, hr]
      rw [← hget, hg7_eval w6 hw6_len' r hrp] at hwt
      have hrP : r < Pcnt := by simp [pairs0] at hrp; exact hrp
      have hpeq : (pairs0[r]'hrp) = (res6.2.getD r 0, res4.2.getD r 0) := by simp [pairs0]
      rw [hpeq] at hwt
      simp only [Bool.and_eq_true] at hwt
      rw [hq_val ⟨r, hrP⟩, hphi0_val ⟨r, hrP⟩, decide_eq_true_eq] at hwt
      exact ⟨⟨r, hrP⟩, hwt.1, hwt.2⟩
    · rintro ⟨p, hmem, hφ⟩
      have hr7 : p.val < res7.2.length := by rw [hw7_len]; simp [pairs0]
      have hrp : p.val < pairs0.length := by simp [pairs0]
      refine ⟨res7.2.getD p.val 0, ?_, ?_⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr7, Option.getD_some]
        exact List.getElem_mem hr7
      · rw [hg7_eval w6 hw6_len' p.val hrp]
        have hpeq : (pairs0[p.val]'hrp) = (res6.2.getD p.val 0, res4.2.getD p.val 0) := by simp [pairs0]
        rw [hpeq, hq_val p, hphi0_val p]
        simp only [hmem, decide_true, Bool.true_and]
        exact hφ
  · change w10.getD res10.2 false = _
    rw [hg10_eval w9 hw9_len' hw9_false]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hwt⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hw
      have hrp : r < pairs1.length := by rw [← hw9_len]; exact hr
      have hget : res9.2.getD r 0 = res9.2[r]'hr := by simp [List.getD_eq_getElem?_getD, hr]
      rw [← hget, hg9_eval w8 hw8_len' r hrp] at hwt
      have hrP : r < Pcnt := by simp [pairs1] at hrp; exact hrp
      have hpeq : (pairs1[r]'hrp) = (res6.2.getD r 0, res5.2.getD r 0) := by simp [pairs1]
      rw [hpeq] at hwt
      simp only [Bool.and_eq_true] at hwt
      have hq8 : w8.getD (res6.2.getD r 0) false = decide (αj ∈ buckets ⟨r, hrP⟩) := by
        have hp6 : r < res6.2.length := by rw [hw6_len]; simp [pList]; exact hrP
        have hm6 : res6.2.getD r 0 ∈ res6.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp6, Option.getD_some]
          exact List.getElem_mem hp6
        have hlt6 := hw6_lt _ hm6
        rw [evalGates_getD_prefix res8.1 w7 _ (by omega), evalGates_getD_prefix res7.1 w6 _ (by omega)]
        exact hq_val ⟨r, hrP⟩
      rw [hq8, hphi1_val ⟨r, hrP⟩, decide_eq_true_eq] at hwt
      exact ⟨⟨r, hrP⟩, hwt.1, hwt.2⟩
    · rintro ⟨p, hmem, hφ⟩
      have hr9 : p.val < res9.2.length := by rw [hw9_len]; simp [pairs1]
      have hrp : p.val < pairs1.length := by simp [pairs1]
      refine ⟨res9.2.getD p.val 0, ?_, ?_⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr9, Option.getD_some]
        exact List.getElem_mem hr9
      · rw [hg9_eval w8 hw8_len' p.val hrp]
        have hpeq : (pairs1[p.val]'hrp) = (res6.2.getD p.val 0, res5.2.getD p.val 0) := by simp [pairs1]
        have hp6 : p.val < res6.2.length := by rw [hw6_len]; simp [pList]
        have hm6 : res6.2.getD p.val 0 ∈ res6.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp6, Option.getD_some]
          exact List.getElem_mem hp6
        have hlt6 := hw6_lt _ hm6
        have hq8 : w8.getD (res6.2.getD p.val 0) false = decide (αj ∈ buckets p) := by
          rw [evalGates_getD_prefix res8.1 w7 _ (by omega), evalGates_getD_prefix res7.1 w6 _ (by omega)]
          exact hq_val p
        rw [hpeq, hq8, hphi1_val p]
        simp only [hmem, decide_true, Bool.true_and]
        exact hφ

def matToLin {m d : Nat} (M : Fin m → Fin d → ZMod 2) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) where
  toFun x r := ∑ j : Fin m, x j * M j r
  map_add' x y := by
    ext r; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    ext r; simp [mul_assoc, Finset.mul_sum]

lemma lin_eq_matToLin {m d : Nat} (L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) :
    L = matToLin (fun j r => L (Pi.single j 1) r) := by
  apply LinearMap.ext
  intro x
  ext r
  have hx : x = ∑ j : Fin m, x j • Pi.single j (1 : ZMod 2) := by
    ext j'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, matToLin]

lemma card_fiber_ge_of_range {m d : Nat}
    (L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2)
    (hw : w ∈ LinearMap.range L) :
    2 ^ m ≤ 2 ^ d * (Finset.univ.filter (fun φ : Fin m → ZMod 2 => L φ = w)).card := by
  classical
  rcases hw with ⟨φ0, hφ0⟩
  have hbij : (Finset.univ.filter (fun φ : Fin m → ZMod 2 => L φ = w)).card =
      Fintype.card (LinearMap.ker L) := by
    let e : LinearMap.ker L ≃ { φ : Fin m → ZMod 2 // L φ = w } :=
      { toFun := fun x => ⟨x.1 + φ0, by simp [map_add, x.2, hφ0]⟩
        invFun := fun y => ⟨y.1 - φ0, by simp [map_sub, y.2, hφ0]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [hbij]
  have hcard_ker : Fintype.card (LinearMap.ker L) = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker L) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
  rw [hcard_ker, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hdom : Module.finrank (ZMod 2) (Fin m → ZMod 2) = m := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcod : Module.finrank (ZMod 2) (LinearMap.range L) ≤ d := by
    have h1 := Submodule.finrank_le (LinearMap.range L)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact h1
  omega

lemma exists_universal_pool (m M d : Nat) (hd : 1 ≤ d) (hmM : m ≤ M) :
    let N := d * (M + 1) * 2 ^ d
    ∃ T : Fin N → (Fin m → ZMod 2),
      ∀ (L : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2),
        w ∈ LinearMap.range L → ∃ ν : Fin N, L (T ν) = w := by
  classical
  intro N
  set Ω := Fin N → (Fin m → ZMod 2)
  set Pairs := (Fin m → Fin d → ZMod 2) × (Fin d → ZMod 2)
  let badPair : Pairs → Finset Ω := fun p =>
    Finset.univ.filter (fun T : Ω =>
      p.2 ∈ LinearMap.range (matToLin p.1) ∧ ∀ ν : Fin N, matToLin p.1 (T ν) ≠ p.2)
  have hbad_card : ∀ p : Pairs,
      (2 ^ d) ^ N * (badPair p).card ≤ (2 ^ d - 1) ^ N * (2 ^ m) ^ N := by
    intro p
    by_cases hmem : p.2 ∈ LinearMap.range (matToLin p.1)
    · set good := Finset.univ.filter (fun φ : Fin m → ZMod 2 => matToLin p.1 φ = p.2)
      set miss := Finset.univ.filter (fun φ : Fin m → ZMod 2 => matToLin p.1 φ ≠ p.2)
      have htot : good.card + miss.card = 2 ^ m := by
        have hdisj : Disjoint good miss := by
          rw [Finset.disjoint_left]; intro φ h1 h2
          simp only [good, miss, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2 h1
        have hunion : good ∪ miss = Finset.univ := by
          ext φ; simp only [good, miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact eq_or_ne _ _
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, ZMod.card 2]
      have hgood : 2 ^ m ≤ 2 ^ d * good.card := card_fiber_ge_of_range (matToLin p.1) p.2 hmem
      have hmiss_le : 2 ^ d * miss.card ≤ (2 ^ d - 1) * 2 ^ m := by
        have h2d : 1 ≤ 2 ^ d := Nat.pow_pos (by omega)
        have hsub : (2 ^ d - 1) * 2 ^ m + 2 ^ m = 2 ^ d * 2 ^ m := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ h2d)]
        have hmul : 2 ^ d * good.card + 2 ^ d * miss.card = 2 ^ d * 2 ^ m := by
          rw [← mul_add, htot]
        omega
      have hbad_eq : (badPair p).card = miss.card ^ N := by
        have heq : badPair p = Fintype.piFinset (fun _ : Fin N => miss) := by
          ext T
          rw [Fintype.mem_piFinset]
          simp only [badPair, miss, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
        rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hbad_eq, ← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left hmiss_le N
    · have hemp : badPair p = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T _; rintro ⟨h, _⟩; exact hmem h
      rw [hemp, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  set Ubad : Finset Ω := Finset.univ.biUnion badPair
  have hU_le : (2 ^ d) ^ N * Ubad.card ≤ Fintype.card Pairs * ((2 ^ d - 1) ^ N * (2 ^ m) ^ N) := by
    calc
      (2 ^ d) ^ N * Ubad.card
        ≤ (2 ^ d) ^ N * ∑ p : Pairs, (badPair p).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ p : Pairs, (2 ^ d) ^ N * (badPair p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Pairs, (2 ^ d - 1) ^ N * (2 ^ m) ^ N :=
          Finset.sum_le_sum (fun p _ => hbad_card p)
      _ = Fintype.card Pairs * ((2 ^ d - 1) ^ N * (2 ^ m) ^ N) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hPairs_card : Fintype.card Pairs = 2 ^ (d * (m + 1)) := by
    simp only [Pairs, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card 2,
      ← pow_mul, ← pow_add]
    have hexp : d * m + d = d * (m + 1) := by ring
    rw [hexp]
  have hPairs_le : Fintype.card Pairs ≤ 2 ^ (d * (M + 1)) := by
    rw [hPairs_card]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left d (by omega))
  have hstrict : 2 ^ (d * (M + 1)) * (2 ^ d - 1) ^ N < (2 ^ d) ^ N :=
    pow_sub_one_lt d (d * (M + 1)) hd (Nat.mul_pos hd (Nat.succ_pos M))
  have hU_lt : Ubad.card < Fintype.card Ω := by
    have hΩ : Fintype.card Ω = (2 ^ m) ^ N := by
      simp [Ω, Fintype.card_fun, Fintype.card_fin, ZMod.card 2]
    rw [hΩ]
    have hmul_lt : (2 ^ d) ^ N * Ubad.card < (2 ^ d) ^ N * (2 ^ m) ^ N := by
      calc
        (2 ^ d) ^ N * Ubad.card
          ≤ Fintype.card Pairs * ((2 ^ d - 1) ^ N * (2 ^ m) ^ N) := hU_le
        _ ≤ 2 ^ (d * (M + 1)) * ((2 ^ d - 1) ^ N * (2 ^ m) ^ N) :=
            Nat.mul_le_mul_right _ hPairs_le
        _ = (2 ^ (d * (M + 1)) * (2 ^ d - 1) ^ N) * (2 ^ m) ^ N := by ring
        _ < (2 ^ d) ^ N * (2 ^ m) ^ N :=
            Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (Nat.pow_pos (by omega)))
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hne : (Finset.univ \ Ubad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Ω) ⊆ Ubad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨T, hT⟩ := hne
  have hTnot : T ∉ Ubad := (Finset.mem_sdiff.mp hT).2
  refine ⟨T, ?_⟩
  intro L w hw
  have hL : L = matToLin (fun j r => L (Pi.single j 1) r) := lin_eq_matToLin L
  rw [hL] at hw ⊢
  by_contra hnone
  push_neg at hnone
  apply hTnot
  refine Finset.mem_biUnion.mpr ⟨((fun j r => L (Pi.single j 1) r), w), Finset.mem_univ _, ?_⟩
  simp only [badPair, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hw, hnone⟩

lemma exists_quot_proj {h d : Nat} (W1 W2 : Submodule (ZMod 2) (Fin h → ZMod 2))
    (hle : W1 ≤ W2) (hdim : Module.finrank (ZMod 2) W2 ≤ Module.finrank (ZMod 2) W1 + d) :
    ∃ π : (Fin h → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2), ∀ x ∈ W2, π x = 0 ↔ x ∈ W1 := by
  let E := Fin h → ZMod 2
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (W1.comap W2.subtype)
  let C : Submodule (ZMod 2) E := C'.map W2.subtype
  have hCle : C ≤ W2 := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨y, _, rfl⟩
    exact y.2
  have hsup : W1 ⊔ C = W2 := by
    apply le_antisymm (sup_le hle hCle)
    intro x hx
    have htop : (⟨x, hx⟩ : W2) ∈ (W1.comap W2.subtype) ⊔ C' := by
      rw [hC'.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨a, ha, b, hb, hab⟩
    have hx_eq : x = a.1 + b.1 := by
      have := congrArg Subtype.val hab
      simpa using this.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup ha (Submodule.mem_map.mpr ⟨b, hb, rfl⟩)
  have hinf : W1 ⊓ C = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hx1, hxC⟩
    rcases Submodule.mem_map.mp hxC with ⟨b, hbC', rfl⟩
    have hb1 : b ∈ W1.comap W2.subtype := hx1
    have hb0 : b ∈ (W1.comap W2.subtype) ⊓ C' := ⟨hb1, hbC'⟩
    rw [hC'.inf_eq_bot] at hb0
    have : b = 0 := hb0
    simp [this]
  have hCdim : Module.finrank (ZMod 2) C ≤ d := by
    have hadd : Module.finrank (ZMod 2) ↥(W1 ⊔ C) + Module.finrank (ZMod 2) ↥(W1 ⊓ C) =
        Module.finrank (ZMod 2) ↥W1 + Module.finrank (ZMod 2) ↥C :=
      Submodule.finrank_sup_add_finrank_inf_eq W1 C
    rw [hsup, hinf, finrank_bot, add_zero] at hadd
    omega
  obtain ⟨R, hR⟩ := Submodule.exists_isCompl W2
  have hCR_compl : IsCompl C (W1 ⊔ R) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      intro x ⟨hxC, hxWR⟩
      rcases Submodule.mem_sup.mp hxWR with ⟨w1, hw1, r, hr, rfl⟩
      have hr2 : r ∈ W2 := by
        have h1 : w1 + r ∈ W2 := hCle hxC
        have h2 : w1 ∈ W2 := hle hw1
        have h3 : (w1 + r) - w1 ∈ W2 := W2.sub_mem h1 h2
        simpa using h3
      have hr0 : r = 0 := by
        have : r ∈ W2 ⊓ R := ⟨hr2, hr⟩
        rw [hR.inf_eq_bot] at this
        exact this
      subst hr0
      simp only [add_zero] at hxC ⊢
      have : w1 ∈ W1 ⊓ C := ⟨hw1, hxC⟩
      rw [hinf] at this
      exact this
    · rw [codisjoint_iff]
      have : C ⊔ (W1 ⊔ R) = (W1 ⊔ C) ⊔ R := by
        rw [← sup_assoc, sup_comm C W1]
      rw [this, hsup, hR.sup_eq_top]
  set r := Module.finrank (ZMod 2) C
  let eCompl : (↥C × ↥(W1 ⊔ R)) ≃ₗ[ZMod 2] E := Submodule.prodEquivOfIsCompl C (W1 ⊔ R) hCR_compl
  let proj : E →ₗ[ZMod 2] C := (LinearMap.fst (ZMod 2) C ↥(W1 ⊔ R)).comp eCompl.symm.toLinearMap
  let iso : C ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearEquiv.ofFinrankEq C (Fin r → ZMod 2) (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let pad : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun v i => if h : i.val < r then v ⟨i.val, h⟩ else 0
      map_add' := fun u v => by ext i; dsimp; split_ifs <;> simp
      map_smul' := fun c u => by ext i; dsimp; split_ifs <;> simp }
  let π : E →ₗ[ZMod 2] (Fin d → ZMod 2) := pad.comp (iso.toLinearMap.comp proj)
  refine ⟨π, ?_⟩
  intro x hxW2
  have hpad_inj : ∀ v : Fin r → ZMod 2, pad v = 0 → v = 0 := by
    intro v hv
    ext i
    have h1 := congrFun hv ⟨i.val, Nat.lt_of_lt_of_le i.isLt hCdim⟩
    simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, i.isLt, dite_true, Pi.zero_apply] at h1
    exact h1
  have hker_proj : proj x = 0 ↔ x ∈ W1 ⊔ R := by
    constructor
    · intro h0
      have hsum : ((eCompl.symm x).1 : E) + ((eCompl.symm x).2 : E) = x := by
        conv_rhs => rw [← eCompl.apply_symm_apply x]
        rfl
      have hfst0 : (eCompl.symm x).1 = 0 := h0
      rw [hfst0, ZeroMemClass.coe_zero, zero_add] at hsum
      rw [← hsum]
      exact (eCompl.symm x).2.2
    · intro hxWR
      have heq : eCompl (0, ⟨x, hxWR⟩) = x := by
        change ((0 : C) : E) + x = x
        simp
      have hsym := congrArg eCompl.symm heq
      rw [eCompl.symm_apply_apply] at hsym
      change (eCompl.symm x).1 = 0
      rw [← hsym]
  constructor
  · intro hπ0
    have hiso0 : iso (proj x) = 0 := hpad_inj _ hπ0
    have hp0 : proj x = 0 := iso.injective (by simpa using hiso0)
    have hxWR : x ∈ W1 ⊔ R := hker_proj.mp hp0
    rcases Submodule.mem_sup.mp hxWR with ⟨w1, hw1, rv, hrv, rfl⟩
    have hrv2 : rv ∈ W2 := by
      have h1 : (w1 + rv) - w1 ∈ W2 := W2.sub_mem hxW2 (hle hw1)
      simpa using h1
    have hrv0 : rv = 0 := by
      have : rv ∈ W2 ⊓ R := ⟨hrv2, hrv⟩
      rw [hR.inf_eq_bot] at this
      exact this
    simpa [hrv0] using hw1
  · intro hxW1
    have hp0 : proj x = 0 := hker_proj.mpr (Submodule.mem_sup_left hxW1)
    simp [π, hp0]

lemma finrank_span_singleton_le_one {h : Nat} (v : Fin h → ZMod 2) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({v} : Set (Fin h → ZMod 2))) ≤ 1 := by
  let f : ZMod 2 →ₗ[ZMod 2] Submodule.span (ZMod 2) ({v} : Set (Fin h → ZMod 2)) :=
    { toFun := fun c => ⟨c • v, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩
      map_add' := fun a b => by apply Subtype.ext; ext i; simp [add_mul]
      map_smul' := fun a b => by apply Subtype.ext; ext i; simp [mul_assoc] }
  have hsurj : Function.Surjective f := by
    intro ⟨x, hx⟩
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top] at h1
  have h2 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  omega

lemma prefix_span_finrank {h Ntot : Nat} (v : Fin Ntot → (Fin h → ZMod 2)) :
    let W : Nat → Submodule (ZMod 2) (Fin h → ZMod 2) := fun m =>
      Submodule.span (ZMod 2) { y | ∃ i : Fin Ntot, i.val < m ∧ v i = y }
    let isPiv : Fin Ntot → Prop := fun i => v i ∉ W i.val
    (∀ m, m ≤ Ntot →
      Module.finrank (ZMod 2) (W m) =
        (Finset.univ.filter (fun i : Fin Ntot => i.val < m ∧ isPiv i)).card) ∧
    (∀ m1 m2, m1 ≤ m2 → W m1 ≤ W m2) ∧
    (∀ m (hm : m < Ntot), W (m + 1) = W m ⊔ Submodule.span (ZMod 2) {v ⟨m, hm⟩}) := by
  classical
  intro W isPiv
  have hmono : ∀ m1 m2, m1 ≤ m2 → W m1 ≤ W m2 := by
    intro m1 m2 hle
    apply Submodule.span_mono
    rintro y ⟨i, hi, rfl⟩
    exact ⟨i, Nat.lt_of_lt_of_le hi hle, rfl⟩
  have hsucc : ∀ m (hm : m < Ntot), W (m + 1) = W m ⊔ Submodule.span (ZMod 2) {v ⟨m, hm⟩} := by
    intro m hm
    dsimp only [W]
    rw [← Submodule.span_union]
    congr 1
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i.val < m
      · exact Or.inl ⟨i, hlt, rfl⟩
      · have heq : i = ⟨m, hm⟩ := Fin.ext (by dsimp only; omega)
        exact Or.inr (by rw [heq]; rfl)
    · rintro (⟨i, hi, rfl⟩ | hy)
      · exact ⟨i, by omega, rfl⟩
      · simp only [Set.mem_singleton_iff] at hy
        exact ⟨⟨m, hm⟩, by dsimp only; omega, hy.symm⟩
  have hrank : ∀ m, m ≤ Ntot →
      Module.finrank (ZMod 2) (W m) =
        (Finset.univ.filter (fun i : Fin Ntot => i.val < m ∧ isPiv i)).card := by
    intro m
    induction m with
    | zero =>
      intro _
      have hW0 : W 0 = ⊥ := by
        simp [W]
      rw [hW0, finrank_bot]
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < Ntot := by omega
      have ih' := ih (by omega)
      have hset : Finset.univ.filter (fun i : Fin Ntot => i.val < m + 1 ∧ isPiv i) =
          if isPiv ⟨m, hm_lt⟩ then
            insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun i : Fin Ntot => i.val < m ∧ isPiv i))
          else
            Finset.univ.filter (fun i : Fin Ntot => i.val < m ∧ isPiv i) := by
        split_ifs with hp
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hi⟩
            by_cases heq : i.val = m
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr ⟨by omega, hi⟩
          · rintro (rfl | ⟨hlt, hi⟩)
            · exact ⟨Nat.lt_succ_self m, hp⟩
            · exact ⟨by omega, hi⟩
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hi⟩
            refine ⟨?_, hi⟩
            by_contra hge
            have heq : i = ⟨m, hm_lt⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hi
            exact hp hi
          · rintro ⟨hlt, hi⟩
            exact ⟨by omega, hi⟩
      rw [hset, hsucc m hm_lt]
      by_cases hp : isPiv ⟨m, hm_lt⟩
      · rw [if_pos hp]
        have hnotmem : (⟨m, hm_lt⟩ : Fin Ntot) ∉
            Finset.univ.filter (fun i : Fin Ntot => i.val < m ∧ isPiv i) := by
          simp
        rw [Finset.card_insert_of_notMem hnotmem, ← ih']
        have hlt_sub : W m < W m ⊔ Submodule.span (ZMod 2) {v ⟨m, hm_lt⟩} := by
          refine lt_of_le_of_ne le_sup_left ?_
          intro heq
          apply hp
          have : v ⟨m, hm_lt⟩ ∈ W m ⊔ Submodule.span (ZMod 2) {v ⟨m, hm_lt⟩} :=
            Submodule.mem_sup_right (Submodule.subset_span rfl)
          rw [← heq] at this
          exact this
        have hgt := Submodule.finrank_lt_finrank_of_lt hlt_sub
        have hle_add := Submodule.finrank_sup_add_finrank_inf_eq (W m) (Submodule.span (ZMod 2) {v ⟨m, hm_lt⟩})
        have h1 := finrank_span_singleton_le_one (v ⟨m, hm_lt⟩)
        omega
      · rw [if_neg hp]
        have hmem : v ⟨m, hm_lt⟩ ∈ W m := by
          dsimp only [isPiv] at hp
          push_neg at hp
          exact hp
        have hsup_eq : W m ⊔ Submodule.span (ZMod 2) {v ⟨m, hm_lt⟩} = W m := by
          apply sup_eq_left.mpr
          rw [Submodule.span_singleton_le_iff_mem]
          exact hmem
        rw [hsup_eq, ih']
  exact ⟨hrank, hmono, hsucc⟩

lemma chop_intervals (M d : Nat) (hd : 1 ≤ d) (S : Finset (Fin M)) :
    ∃ cs : List (Fin M × Fin M),
      cs.length ≤ (S.card + d - 1) / d ∧
      (∀ p ∈ cs, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.val ≤ p.2.val) ∧
      cs.Pairwise (fun p q => p.2.val < q.1.val) ∧
      (∀ p ∈ cs, (S.filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val)).card ≤ d) ∧
      (∀ x ∈ S, ∃ p ∈ cs, p.1.val ≤ x.val ∧ x.val ≤ p.2.val) := by
  classical
  have hstrong : ∀ n : Nat, ∀ S : Finset (Fin M), S.card = n →
      ∃ cs : List (Fin M × Fin M),
        cs.length ≤ (S.card + d - 1) / d ∧
        (∀ p ∈ cs, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1.val ≤ p.2.val) ∧
        cs.Pairwise (fun p q => p.2.val < q.1.val) ∧
        (∀ p ∈ cs, (S.filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val)).card ≤ d) ∧
        (∀ x ∈ S, ∃ p ∈ cs, p.1.val ≤ x.val ∧ x.val ≤ p.2.val) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hcard
      by_cases hemp : S = ∅
      · subst hemp
        exact ⟨[], by simp, by simp, List.Pairwise.nil, by simp, by simp⟩
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hpos : 0 < S.card := Finset.card_pos.mpr hne
        set xs : List (Fin M) := S.sort (· ≤ ·)
        have hxs_len : xs.length = S.card := S.length_sort (· ≤ ·)
        have hxs_mem : ∀ x, x ∈ xs ↔ x ∈ S := fun x => S.mem_sort (· ≤ ·)
        have hxs_sort : xs.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
        have hxs_nodup : xs.Nodup := S.sort_nodup (· ≤ ·)
        have hxs_lt : xs.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem] at hxs_sort ⊢
          intro i j hi hj hij
          have hle := hxs_sort i j hi hj hij
          have hne_el : xs[i]'hi ≠ xs[j]'hj := by
            intro heq
            have hfin : (⟨i, hi⟩ : Fin xs.length) = ⟨j, hj⟩ :=
              (List.nodup_iff_injective_getElem.mp hxs_nodup) heq
            have : i = j := congrArg Fin.val hfin
            omega
          exact lt_of_le_of_ne hle hne_el
        set k := min d xs.length
        have hk_pos : 1 ≤ k := by omega
        have hk_le_xs : k ≤ xs.length := Nat.min_le_right _ _
        have hk_le_d : k ≤ d := Nat.min_le_left _ _
        let a : Fin M := xs[0]'(by omega)
        let b : Fin M := xs[k - 1]'(by omega)
        have haS : a ∈ S := (hxs_mem a).mp (List.getElem_mem _)
        have hbS : b ∈ S := (hxs_mem b).mp (List.getElem_mem _)
        have hab : a.val ≤ b.val := by
          by_cases hk1 : k - 1 = 0
          · simp [a, b, hk1]
          · have hlt := (List.pairwise_iff_getElem.mp hxs_lt) 0 (k - 1) (by omega) (by omega) (by omega)
            exact le_of_lt hlt
        set S1 := S.filter (fun x => x.val ≤ b.val)
        set S2 := S.filter (fun x => b.val < x.val)
        have hS1_eq : S1 = (xs.take k).toFinset := by
          ext x
          simp only [S1, Finset.mem_filter, List.mem_toFinset]
          constructor
          · rintro ⟨hxS, hxb⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem x).mpr hxS)
            have hidx_lt : idx < k := by
              by_contra hge
              have hlt : k - 1 < idx := by omega
              have hblt := (List.pairwise_iff_getElem.mp hxs_lt) (k - 1) idx (by omega) hidx hlt
              exact Nat.not_lt.mpr hxb hblt
            rw [List.mem_iff_getElem]
            exact ⟨idx, by simp; omega, by simp⟩
          · intro hmem
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
            have hidx_len : idx < min k xs.length := by simpa [List.length_take] using hidx
            have hidx_xs : idx < xs.length := by omega
            have hget : (xs.take k)[idx]'hidx = xs[idx]'hidx_xs := List.getElem_take
            rw [hget]
            refine ⟨(hxs_mem _).mp (List.getElem_mem hidx_xs), ?_⟩
            by_cases heq : idx = k - 1
            · simp [b, heq]
            · have hlt := (List.pairwise_iff_getElem.mp hxs_lt) idx (k - 1) hidx_xs (by omega) (by omega)
              exact le_of_lt hlt
        have hS1_card : S1.card = k := by
          rw [hS1_eq, List.toFinset_card_of_nodup (hxs_nodup.take), List.length_take]
          omega
        have hS_part : S1.card + S2.card = S.card := by
          have hdisj : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
          have hunion : S1 ∪ S2 = S := by
            ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hx
              by_cases hle : x.val ≤ b.val
              · exact Or.inl ⟨hx, hle⟩
              · exact Or.inr ⟨hx, by omega⟩
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hS2_lt : S2.card < n := by omega
        obtain ⟨cs', hlen', hmem', hpw', hcap', hcov'⟩ := ih S2.card hS2_lt S2 rfl
        refine ⟨(a, b) :: cs', ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          by_cases hsd : S.card ≤ d
          · have hS2z : S2.card = 0 := by omega
            rw [hS2z] at hlen'
            have hdiv0 : (0 + d - 1) / d = 0 := by
              rw [Nat.zero_add]; exact Nat.div_eq_of_lt (by omega)
            rw [hdiv0] at hlen'
            have hdiv1 : 1 ≤ (S.card + d - 1) / d := by
              rw [Nat.le_div_iff_mul_le (by omega)]; omega
            omega
          · have hk_eq : k = d := by omega
            have hS2_eq : S2.card = S.card - d := by omega
            have hdiv_step : (S2.card + d - 1) / d + 1 = (S.card + d - 1) / d := by
              rw [hS2_eq]
              have h1 : S.card - d + d - 1 + d = S.card + d - 1 := by omega
              rw [← Nat.add_div_right _ (by omega : 0 < d), h1]
            omega
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · exact ⟨haS, hbS, hab⟩
          · obtain ⟨h1, h2, h3⟩ := hmem' p hp'
            exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1, h3⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hpw'⟩
          intro q hq
          have hq1 := (hmem' q hq).1
          exact (Finset.mem_filter.mp hq1).2
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp'
          · have hsub : S.filter (fun x => a.val ≤ x.val ∧ x.val ≤ b.val) ⊆ S1 := by
              intro x hx
              simp only [S1, Finset.mem_filter] at hx ⊢
              exact ⟨hx.1, hx.2.2⟩
            exact le_trans (Finset.card_le_card hsub) (by omega)
          · have hp1 := (Finset.mem_filter.mp (hmem' p hp').1).2
            have heq : S.filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val) =
                S2.filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val) := by
              ext x
              simp only [S2, Finset.mem_filter]
              constructor
              · rintro ⟨hxS, h1, h2⟩; exact ⟨⟨hxS, by omega⟩, h1, h2⟩
              · rintro ⟨⟨hxS, _⟩, h1, h2⟩; exact ⟨hxS, h1, h2⟩
            rw [heq]
            exact hcap' p hp'
        · intro x hxS
          by_cases hxb : x.val ≤ b.val
          · refine ⟨(a, b), List.mem_cons_self .., ?_, hxb⟩
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hxs_mem x).mpr hxS)
            by_cases h0 : idx = 0
            · simp [a, h0]
            · have hlt := (List.pairwise_iff_getElem.mp hxs_lt) 0 idx (by omega) hidx (by omega)
              exact le_of_lt hlt
          · have hx2 : x ∈ S2 := Finset.mem_filter.mpr ⟨hxS, by omega⟩
            obtain ⟨p, hp, h1, h2⟩ := hcov' x hx2
            exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
  exact hstrong S.card S rfl

def segContrib {h H U N : Nat}
    (v : Fin (H * (2 * U)) → (Fin h → ZMod 2))
    (pool : ∀ a b : Fin (2 * U), a.val ≤ b.val → Fin N → (Fin (b.val + 1 - a.val) → ZMod 2))
    (s : Fin H × Fin (2 * U) × Fin (2 * U)) (ν : Fin N) : Fin h → ZMod 2 :=
  if hab : s.2.1.val ≤ s.2.2.val then
    ∑ q : Fin (s.2.2.val + 1 - s.2.1.val),
      (pool s.2.1 s.2.2 hab ν q) •
        v ⟨s.1.val * (2 * U) + s.2.1.val + q.val, by
          have h1 : s.1.val < H := s.1.isLt
          have h2 : s.2.1.val + q.val < 2 * U := by omega
          have h3 : (s.1.val + 1) * (2 * U) ≤ H * (2 * U) := Nat.mul_le_mul_right _ (by omega)
          have h4 : (s.1.val + 1) * (2 * U) = s.1.val * (2 * U) + 2 * U := by ring
          omega⟩
  else 0

lemma solve_segments {h H U d N : Nat}
    (v : Fin (H * (2 * U)) → (Fin h → ZMod 2))
    (pool : ∀ a b : Fin (2 * U), a.val ≤ b.val → Fin N → (Fin (b.val + 1 - a.val) → ZMod 2))
    (hpool : ∀ (a b : Fin (2 * U)) (hab : a.val ≤ b.val)
      (L : (Fin (b.val + 1 - a.val) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2),
      w ∈ LinearMap.range L → ∃ ν : Fin N, L (pool a b hab ν) = w) :
    let W : Nat → Submodule (ZMod 2) (Fin h → ZMod 2) := fun m =>
      Submodule.span (ZMod 2) { y | ∃ i : Fin (H * (2 * U)), i.val < m ∧ v i = y }
    let isPiv : Fin (H * (2 * U)) → Prop := fun i => v i ∉ W i.val
    ∀ (segs : List (Fin H × Fin (2 * U) × Fin (2 * U))) (Epos : Nat) (b : Fin h → ZMod 2),
      Epos ≤ H * (2 * U) →
      b ∈ W Epos →
      (∀ s ∈ segs, s.2.1.val ≤ s.2.2.val ∧
        s.1.val * (2 * U) + s.2.2.val + 1 ≤ Epos ∧
        (Finset.univ.filter (fun i : Fin (H * (2 * U)) =>
          s.1.val * (2 * U) + s.2.1.val ≤ i.val ∧
          i.val < s.1.val * (2 * U) + s.2.2.val + 1 ∧ isPiv i)).card ≤ d) →
      segs.Pairwise (fun s1 s2 =>
        s1.1.val * (2 * U) + s1.2.2.val + 1 ≤ s2.1.val * (2 * U) + s2.2.1.val) →
      (∀ i : Fin (H * (2 * U)), i.val < Epos → isPiv i →
        ∃ s ∈ segs, s.1.val * (2 * U) + s.2.1.val ≤ i.val ∧
          i.val < s.1.val * (2 * U) + s.2.2.val + 1) →
      ∃ choice : Fin segs.length → Fin N,
        b = ∑ idx : Fin segs.length, segContrib v pool (segs[idx.val]'idx.isLt) (choice idx) := by
  intro W isPiv
  obtain ⟨hrank, hmono, hsucc⟩ := prefix_span_finrank v
  have hW_eq_of_no_piv : ∀ L R : Nat, L ≤ R → R ≤ H * (2 * U) →
      (∀ i : Fin (H * (2 * U)), L ≤ i.val → i.val < R → ¬ isPiv i) → W R = W L := by
    intro L R hLR hRN hno
    symm
    apply Submodule.eq_of_le_of_finrank_eq (hmono L R hLR)
    rw [hrank L (by omega), hrank R hRN]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hi, hp⟩; exact ⟨Nat.lt_of_lt_of_le hi hLR, hp⟩
    · rintro ⟨hi, hp⟩
      by_cases hlt : i.val < L
      · exact ⟨hlt, hp⟩
      · exact False.elim (hno i (by omega) hi hp)
  have hW_span_seg : ∀ (L R : Nat) (hLR : L ≤ R) (hRN : R ≤ H * (2 * U)),
      W R = W L ⊔ Submodule.span (ZMod 2)
        { y | ∃ q : Fin (R - L), v ⟨L + q.val, by have := q.isLt; omega⟩ = y } := by
    intro L R hLR hRN
    dsimp only [W]
    rw [← Submodule.span_union]
    congr 1
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases hlt : i.val < L
      · exact Or.inl ⟨i, hlt, rfl⟩
      · right
        refine ⟨⟨i.val - L, by omega⟩, ?_⟩
        congr 1; apply Fin.ext; dsimp; omega
    · rintro (⟨i, hi, rfl⟩ | ⟨q, rfl⟩)
      · exact ⟨i, Nat.lt_of_lt_of_le hi hLR, rfl⟩
      · exact ⟨⟨L + q.val, by have := q.isLt; omega⟩, by dsimp; have := q.isLt; omega, rfl⟩
  intro segs
  induction segs using List.reverseRecOn with
  | nil =>
    intro Epos b hEN hb _ _ hcov
    have hW0 : W Epos = W 0 := by
      apply hW_eq_of_no_piv 0 Epos (Nat.zero_le _) hEN
      intro i _ hi hp
      rcases hcov i hi hp with ⟨s, hs, _⟩
      cases hs
    have hbot : W 0 = ⊥ := by simp [W]
    rw [hW0, hbot, Submodule.mem_bot] at hb
    refine ⟨Fin.elim0, by simp [hb]⟩
  | append_singleton gs s ih =>
    intro Epos b hEN hb hsegs hpw hcov
    have hs_mem : s ∈ gs ++ [s] := List.mem_append_right _ (List.mem_singleton_self s)
    obtain ⟨hab, hsE, hscard⟩ := hsegs s hs_mem
    set L := s.1.val * (2 * U) + s.2.1.val
    set R := s.1.val * (2 * U) + s.2.2.val + 1
    have hLR : L ≤ R := by omega
    have hRN : R ≤ H * (2 * U) := by omega
    have hpw_gs : gs.Pairwise (fun s1 s2 =>
        s1.1.val * (2 * U) + s1.2.2.val + 1 ≤ s2.1.val * (2 * U) + s2.2.1.val) :=
      (List.pairwise_append.mp hpw).1
    have hgs_le_L : ∀ g ∈ gs, g.1.val * (2 * U) + g.2.2.val + 1 ≤ L := by
      intro g hg
      have hrel := (List.pairwise_append.mp hpw).2.2 g hg s (List.mem_singleton_self s)
      exact hrel
    have hW_ER : W Epos = W R := by
      apply hW_eq_of_no_piv R Epos hsE hEN
      intro i hiR hiE hp
      obtain ⟨t, ht, ht1, ht2⟩ := hcov i hiE hp
      rcases List.mem_append.mp ht with htg | hts
      · have := hgs_le_L t htg; omega
      · simp only [List.mem_singleton] at hts; subst hts; omega
    rw [hW_ER] at hb
    have hdim_le : Module.finrank (ZMod 2) (W R) ≤ Module.finrank (ZMod 2) (W L) + d := by
      have hrankR : Module.finrank (ZMod 2) (W R) =
          (Finset.univ.filter (fun i : Fin (H * (2 * U)) => i.val < R ∧ isPiv i)).card := hrank R hRN
      have hrankL : Module.finrank (ZMod 2) (W L) =
          (Finset.univ.filter (fun i : Fin (H * (2 * U)) => i.val < L ∧ isPiv i)).card := hrank L (by omega)
      rw [hrankR, hrankL]
      have hsub : Finset.univ.filter (fun i : Fin (H * (2 * U)) => i.val < R ∧ isPiv i) ⊆
          Finset.univ.filter (fun i : Fin (H * (2 * U)) => i.val < L ∧ isPiv i) ∪
          Finset.univ.filter (fun i : Fin (H * (2 * U)) => L ≤ i.val ∧ i.val < R ∧ isPiv i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        by_cases hlt : i.val < L
        · exact Or.inl ⟨hlt, hi.2⟩
        · exact Or.inr ⟨by omega, hi.1, hi.2⟩
      have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hscard' : (Finset.univ.filter (fun i : Fin (H * (2 * U)) => L ≤ i.val ∧ i.val < R ∧ isPiv i)).card ≤ d :=
        hscard
      omega
    obtain ⟨π, hπ⟩ := exists_quot_proj (W L) (W R) (hmono L R hLR) hdim_le
    set len := s.2.2.val + 1 - s.2.1.val
    have hlen_eq : len = R - L := by omega
    let segLin : (Fin len → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2) :=
      { toFun := fun φ => ∑ q : Fin len, φ q • v ⟨L + q.val, by have := q.isLt; omega⟩
        map_add' := fun φ1 φ2 => by
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c φ => by
          simp [mul_smul, Finset.smul_sum] }
    have hmem_range : π b ∈ LinearMap.range (π.comp segLin) := by
      rw [hW_span_seg L R hLR hRN] at hb
      rcases Submodule.mem_sup.mp hb with ⟨w0, hw0, u0, hu0, rfl⟩
      have hw0_zero : π w0 = 0 := (hπ w0 (hmono L R hLR hw0)).mpr hw0
      have hu0_span : u0 ∈ LinearMap.range segLin := by
        have hsub : Submodule.span (ZMod 2) { y | ∃ q : Fin (R - L), v ⟨L + q.val, by have := q.isLt; omega⟩ = y } ≤
            LinearMap.range segLin := by
          rw [Submodule.span_le]
          rintro y ⟨q, rfl⟩
          refine ⟨Pi.single ⟨q.val, by have := q.isLt; omega⟩ 1, ?_⟩
          simp [segLin, Pi.single_apply]
        exact hsub hu0
      rcases hu0_span with ⟨φ0, hφ0⟩
      refine ⟨φ0, ?_⟩
      simp [LinearMap.comp_apply, map_add, hw0_zero, hφ0]
    obtain ⟨ν, hν⟩ := hpool s.2.1 s.2.2 hab (π.comp segLin) (π b) hmem_range
    set contrib := segLin (pool s.2.1 s.2.2 hab ν)
    have hcontrib_eq : contrib = segContrib v pool s ν := by
      simp only [segContrib, hab, dite_true, contrib, segLin, LinearMap.coe_mk, AddHom.coe_mk, L, len]
    have hcontrib_WR : contrib ∈ W R := by
      change ∑ q : Fin len, pool s.2.1 s.2.2 hab ν q • v ⟨L + q.val, by have := q.isLt; omega⟩ ∈ W R
      apply Submodule.sum_mem
      intro q _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨L + q.val, by have := q.isLt; omega⟩, by dsimp; have := q.isLt; omega, rfl⟩
    set b' := b - contrib
    have hb'_WR : b' ∈ W R := (W R).sub_mem hb hcontrib_WR
    have hb'_WL : b' ∈ W L := by
      apply (hπ b' hb'_WR).mp
      simp only [b', map_sub, contrib]
      have : π (segLin (pool s.2.1 s.2.2 hab ν)) = π b := hν
      rw [this, sub_self]
    have hgs_segs : ∀ g ∈ gs, g.2.1.val ≤ g.2.2.val ∧
        g.1.val * (2 * U) + g.2.2.val + 1 ≤ L ∧
        (Finset.univ.filter (fun i : Fin (H * (2 * U)) =>
          g.1.val * (2 * U) + g.2.1.val ≤ i.val ∧
          i.val < g.1.val * (2 * U) + g.2.2.val + 1 ∧ isPiv i)).card ≤ d := by
      intro g hg
      obtain ⟨h1, _, h3⟩ := hsegs g (List.mem_append_left _ hg)
      exact ⟨h1, hgs_le_L g hg, h3⟩
    have hgs_cov : ∀ i : Fin (H * (2 * U)), i.val < L → isPiv i →
        ∃ g ∈ gs, g.1.val * (2 * U) + g.2.1.val ≤ i.val ∧
          i.val < g.1.val * (2 * U) + g.2.2.val + 1 := by
      intro i hiL hp
      obtain ⟨t, ht, ht1, ht2⟩ := hcov i (by omega) hp
      rcases List.mem_append.mp ht with htg | hts
      · exact ⟨t, htg, ht1, ht2⟩
      · simp only [List.mem_singleton] at hts; subst hts; omega
    obtain ⟨ch', hch'⟩ := ih L b' (by omega) hb'_WL hgs_segs hpw_gs hgs_cov
    let ch : Fin (gs ++ [s]).length → Fin N := fun idx =>
      if h : idx.val < gs.length then ch' ⟨idx.val, h⟩ else ν
    refine ⟨ch, ?_⟩
    have hlen_app : (gs ++ [s]).length = gs.length + 1 := by simp
    let f : Fin (gs.length + 1) → (Fin h → ZMod 2) := fun idx =>
      let idx' : Fin (gs ++ [s]).length := ⟨idx.val, by rw [hlen_app]; exact idx.isLt⟩
      segContrib v pool ((gs ++ [s])[idx'.val]'idx'.isLt) (ch idx')
    have heq_f : (∑ idx : Fin (gs ++ [s]).length,
        segContrib v pool ((gs ++ [s])[idx.val]'idx.isLt) (ch idx)) =
        ∑ idx : Fin (gs.length + 1), f idx := by
      refine Fintype.sum_equiv (finCongr hlen_app) _ _ (fun idx => ?_)
      rfl
    rw [heq_f, Fin.sum_univ_castSucc]
    have hfirst : (∑ idx : Fin gs.length, f idx.castSucc) =
        ∑ idx : Fin gs.length, segContrib v pool (gs[idx.val]'idx.isLt) (ch' idx) := by
      apply Finset.sum_congr rfl; intro idx _
      simp only [f, Fin.val_castSucc, ch, idx.isLt, dite_true]
      have hget : (gs ++ [s])[idx.val]'(by rw [hlen_app]; exact Nat.lt_succ_of_lt idx.isLt) = gs[idx.val]'idx.isLt :=
        List.getElem_append_left idx.isLt
      rw [hget]
    have hlast : f (Fin.last gs.length) = contrib := by
      simp only [f, Fin.val_last, ch, lt_irrefl, dite_false]
      have hget : (gs ++ [s])[gs.length]'(by rw [hlen_app]; exact Nat.lt_succ_self _) = s := by simp
      rw [hget, hcontrib_eq]
    rw [hfirst, hlast, ← hch']
    simp [b']

lemma part1_budget_bound {a k t h : Nat} (ha : 3 ≤ a) (ht : 1000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) (hh : 2 * h + k / a ≤ 3 * k) :
    let lg := Nat.log2 t + 1
    let u := 2 * lg
    let U := 2 ^ u
    let H := 2 ^ (t - u)
    let d := t - 12 * lg
    let N := d * (2 * U + 1) * 2 ^ d
    let Pcnt := (2 * U) * (2 * U) * N
    h / d + (t + 2 * U + 3 * H + 2 * Pcnt * (U + 2)) ≤ 3 * k / (2 * t) := by
  intro lg u U H d N Pcnt
  have ht_pos : 1 ≤ t := by nlinarith only [ha, ht]
  have h100alg : 100 * a * lg ≤ t := by
    apply mul_log2_le (100 * a) t
    · have : 1024 ≤ 1000000 * a * a := by nlinarith only [ha]
      omega
    · nlinarith only [ha, ht]
  have h300lg : 300 * lg ≤ t := by
    have : 300 * lg ≤ 100 * a * lg := Nat.mul_le_mul_right lg (by omega)
    omega
  have h12lg : 12 * lg ≤ t / 2 := by omega
  have hut : u ≤ t := by omega
  have hd_pos : 1 ≤ d := by omega
  have hd_le_t : d ≤ t := Nat.sub_le _ _
  have ht_lt_pow : t < 2 ^ lg := Nat.lt_log2_self
  have hpow_le_2t : 2 ^ lg ≤ 2 * t := by
    have h1 := Nat.log2_self_le (by omega : t ≠ 0)
    have h2 : 2 ^ lg = 2 ^ Nat.log2 t * 2 := by rw [pow_succ]
    omega
  have hU_eq : U = (2 ^ lg) ^ 2 := by
    simp only [U, u, ← pow_mul, mul_comm]
  have hU_ge : t ^ 2 ≤ U := by
    rw [hU_eq]; exact Nat.pow_le_pow_left (le_of_lt ht_lt_pow) 2
  have hU_le : U ≤ 4 * t ^ 2 := by
    rw [hU_eq]
    calc
      (2 ^ lg) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left hpow_le_2t 2
      _ = 4 * t ^ 2 := by ring
  have hHU : H * U = 2 ^ t := by
    simp only [H, U, ← pow_add, Nat.sub_add_cancel hut]
  have h2t_lt_2k : 2 ^ t < 2 * k := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      have ht1 : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht1, pow_succ, mul_comm]
    omega
  have hHt2 : H * t ^ 2 ≤ 2 * k := by
    calc
      H * t ^ 2 ≤ H * U := Nat.mul_le_mul_left H hU_ge
      _ = 2 ^ t := hHU
      _ ≤ 2 * k := le_of_lt h2t_lt_2k
  have h2d_t12 : 2 ^ d * t ^ 12 ≤ 2 * k := by
    have h1 : 2 ^ d * (2 ^ lg) ^ 12 = 2 ^ t := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    have h2 : t ^ 12 ≤ (2 ^ lg) ^ 12 := Nat.pow_le_pow_left (le_of_lt ht_lt_pow) 12
    calc
      2 ^ d * t ^ 12 ≤ 2 ^ d * (2 ^ lg) ^ 12 := Nat.mul_le_mul_left _ h2
      _ = 2 ^ t := h1
      _ ≤ 2 * k := le_of_lt h2t_lt_2k
  set overhead := t + 2 * U + 3 * H + 2 * Pcnt * (U + 2)
  have hPcnt_le : 2 * Pcnt * (U + 2) * t ^ 2 ≤ 2 * k := by
    have ht10 : 10 ≤ t := by nlinarith only [ha, ht]
    have hU2 : U + 2 ≤ 5 * t ^ 2 := by nlinarith only [hU_le, ht10]
    have h2U1 : 2 * U + 1 ≤ 9 * t ^ 2 := by nlinarith only [hU_le, ht10]
    have h576 : Pcnt ≤ 576 * t ^ 7 * 2 ^ d := by
      have h1 : (2 * U) * (2 * U) ≤ 64 * t ^ 4 := by nlinarith only [hU_le]
      have h3 : d * (2 * U + 1) ≤ 9 * t ^ 3 := by
        calc
          d * (2 * U + 1) ≤ t * (9 * t ^ 2) := Nat.mul_le_mul hd_le_t h2U1
          _ = 9 * t ^ 3 := by ring
      calc
        Pcnt = ((2 * U) * (2 * U) * (d * (2 * U + 1))) * 2 ^ d := by simp only [Pcnt, N]; ring
        _ ≤ (64 * t ^ 4 * (9 * t ^ 3)) * 2 ^ d :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h3)
        _ = 576 * t ^ 7 * 2 ^ d := by ring
    have hmul : 2 * Pcnt * (U + 2) * t ^ 2 ≤ 5760 * t ^ 11 * 2 ^ d := by
      calc
        2 * Pcnt * (U + 2) * t ^ 2
          ≤ 2 * (576 * t ^ 7 * 2 ^ d) * (5 * t ^ 2) * t ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h576) hU2)
        _ = 5760 * t ^ 11 * 2 ^ d := by ring
    have h5760 : 5760 * t ^ 11 * 2 ^ d ≤ 2 ^ d * t ^ 12 := by
      have ht5760 : 5760 ≤ t := by nlinarith only [ha, ht]
      have hstep : 5760 * t ^ 11 ≤ t * t ^ 11 := Nat.mul_le_mul_right _ ht5760
      have hpow : t * t ^ 11 = t ^ 12 := by ring
      calc
        5760 * t ^ 11 * 2 ^ d = 2 ^ d * (5760 * t ^ 11) := by ring
        _ ≤ 2 ^ d * t ^ 12 := Nat.mul_le_mul_left _ (by rw [← hpow]; exact hstep)
    exact le_trans hmul (le_trans h5760 h2d_t12)
  have ht5_lt_k : t ^ 5 < k := lt_of_le_of_lt (pow_five_le_pow_two_sub t (by nlinarith only [ha, ht])) hk1
  have hov_t2 : overhead * t ^ 2 ≤ 9 * k := by
    have ht10 : 10 ≤ t := by nlinarith only [ha, ht]
    have h1 : (t + 2 * U) * t ^ 2 ≤ k := by
      have ha1 : t + 2 * U ≤ 9 * t ^ 2 := by nlinarith only [hU_le, ht10]
      have ha2 : (t + 2 * U) * t ^ 2 ≤ 9 * t ^ 4 := by
        calc
          (t + 2 * U) * t ^ 2 ≤ (9 * t ^ 2) * t ^ 2 := Nat.mul_le_mul_right _ ha1
          _ = 9 * t ^ 4 := by ring
      have ha3 : 9 * t ^ 4 ≤ t ^ 5 := by
        rw [show t ^ 5 = t * t ^ 4 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h2 : 3 * H * t ^ 2 ≤ 6 * k := by nlinarith only [hHt2]
    calc
      overhead * t ^ 2 = (t + 2 * U) * t ^ 2 + 3 * H * t ^ 2 + 2 * Pcnt * (U + 2) * t ^ 2 := by
        simp only [overhead]; ring
      _ ≤ k + 6 * k + 2 * k := Nat.add_le_add (Nat.add_le_add h1 h2) hPcnt_le
      _ = 9 * k := by ring
  have hmul_budget : (h / d + overhead) * (2 * d * t * a) ≤ (3 * k / (2 * t)) * (2 * d * t * a) := by
    have hhd : h / d * d ≤ h := Nat.div_mul_le_self h d
    have hterm1 : (h / d) * (2 * d * t * a) ≤ 2 * h * a * t := by
      have : (h / d) * (2 * d * t * a) = (h / d * d) * (2 * t * a) := by ring
      rw [this]
      calc
        (h / d * d) * (2 * t * a) ≤ h * (2 * t * a) := Nat.mul_le_mul_right _ hhd
        _ = 2 * h * a * t := by ring
    have h2ha : 2 * h * a + k ≤ 3 * k * a + a := by
      have hka : k < a * (k / a) + a := by
        have := Nat.div_add_mod k a
        have := Nat.mod_lt k (by omega : 0 < a)
        omega
      have hmul := Nat.mul_le_mul_left a hh
      nlinarith only [hka, hmul]
    have h2hat : 2 * h * a * t + k * t ≤ 3 * k * a * t + a * t := by
      have := Nat.mul_le_mul_right t h2ha
      nlinarith only [this]
    have hterm2 : overhead * (2 * d * t * a) ≤ 18 * a * k := by
      have hdt : d * t ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right t hd_le_t
      calc
        overhead * (2 * d * t * a) = (overhead * (d * t)) * (2 * a) := by ring
        _ ≤ (overhead * t ^ 2) * (2 * a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdt)
        _ ≤ (9 * k) * (2 * a) := Nat.mul_le_mul_right _ hov_t2
        _ = 18 * a * k := by ring
    have hdiv3k : 3 * k ≤ (3 * k / (2 * t)) * (2 * t) + 2 * t := by
      have h1 := Nat.div_add_mod (3 * k) (2 * t)
      have h2 := Nat.mod_lt (3 * k) (by omega : 0 < 2 * t)
      rw [Nat.mul_comm] at h1
      omega
    have hrhs_ge : 3 * k * d * a ≤ (3 * k / (2 * t)) * (2 * d * t * a) + 2 * t * d * a := by
      have h1 := Nat.mul_le_mul_right (d * a) hdiv3k
      have h2 : (3 * k / (2 * t) * (2 * t) + 2 * t) * (d * a) =
          (3 * k / (2 * t)) * (2 * d * t * a) + 2 * t * d * a := by ring
      have h3 : 3 * k * (d * a) = 3 * k * d * a := by ring
      omega
    have hd_eq : d + 12 * lg = t := by omega
    have h3kda : 3 * k * d * a + 36 * k * a * lg = 3 * k * a * t := by
      calc
        3 * k * d * a + 36 * k * a * lg = 3 * k * a * (d + 12 * lg) := by ring
        _ = 3 * k * a * t := by rw [hd_eq]
    have hslack1 : 36 * k * a * lg * 2 ≤ k * t := by
      have h72 : 72 * a * lg ≤ t := le_trans (Nat.mul_le_mul_right lg (by omega : 72 * a ≤ 100 * a)) h100alg
      calc
        36 * k * a * lg * 2 = k * (72 * a * lg) := by ring
        _ ≤ k * t := Nat.mul_le_mul_left k h72
    have hslack2 : 18 * a * k * 8 ≤ k * t := by
      have : 144 * a ≤ t := by nlinarith only [ha, ht]
      calc
        18 * a * k * 8 = k * (144 * a) := by ring
        _ ≤ k * t := Nat.mul_le_mul_left k this
    have hslack3 : (2 * t * d * a + a * t) * 8 ≤ k * t := by
      have h1 : 2 * t * d * a + a * t ≤ 3 * a * t ^ 2 := by
        have htd : t * d ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left t hd_le_t
        have h1a : 2 * t * d * a ≤ 2 * a * t ^ 2 := by
          calc
            2 * t * d * a = 2 * a * (t * d) := by ring
            _ ≤ 2 * a * t ^ 2 := Nat.mul_le_mul_left _ htd
        have h1b : a * t ≤ a * t ^ 2 := Nat.mul_le_mul_left a (by rw [sq]; exact Nat.le_mul_of_pos_left t ht_pos)
        have hsum3 : 2 * a * t ^ 2 + a * t ^ 2 = 3 * a * t ^ 2 := by ring
        omega
      have h2 : 24 * a * t ^ 2 ≤ t ^ 5 * t := by
        have h24 : 24 * a ≤ t := by nlinarith only [ha, ht]
        have hstep1 : 24 * a * t ^ 2 ≤ t ^ 3 := by
          rw [show t ^ 3 = t * t ^ 2 by ring]; exact Nat.mul_le_mul_right _ h24
        have hstep2 : t ^ 3 ≤ t ^ 5 * t := by
          rw [show t ^ 5 * t = t ^ 3 * t ^ 3 by ring]
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos ht_pos)
        omega
      have h3 : t ^ 5 * t ≤ k * t := Nat.mul_le_mul_right t (le_of_lt ht5_lt_k)
      have h1' := Nat.mul_le_mul_right 8 h1
      have h24eq : 3 * a * t ^ 2 * 8 = 24 * a * t ^ 2 := by ring
      omega
    have hlhs_add : (h / d + overhead) * (2 * d * t * a) =
        (h / d) * (2 * d * t * a) + overhead * (2 * d * t * a) := by ring
    omega
  have hpos : 0 < 2 * d * t * a := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hd_pos) ht_pos) (by omega)
  exact Nat.le_of_mul_le_mul_right hmul_budget hpos

lemma part1_parity_compiler {a k t h : Nat} (ha : 3 ≤ a) (ht : 1000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) (hh : 2 * h + k / a ≤ 3 * k)
    (A : (Fin 2 → Fin k → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2))
    (z : Fin 2 → Fin k → ZMod 2) :
    let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]
    ∃ y : Fin 2 → Fin k → ZMod 2,
      (∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
        ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
          (C.wires (raw j)).getD (out i).val false = decide (y i j = 1)) ∧
      A y = A z := by
  intro raw
  set lg := Nat.log2 t + 1
  have ht_pos : 1 ≤ t := by nlinarith only [ha, ht]
  have hlg_pos : 1 ≤ lg := by omega
  have h100alg : 100 * a * lg ≤ t := by
    apply mul_log2_le (100 * a) t
    · have : 1024 ≤ 1000000 * a * a := by nlinarith only [ha]
      omega
    · nlinarith only [ha, ht]
  have h300lg : 300 * lg ≤ t := by
    have : 300 * lg ≤ 100 * a * lg := Nat.mul_le_mul_right lg (by omega)
    omega
  have h12lg : 12 * lg ≤ t / 2 := by omega
  set u := 2 * lg
  have hut : u ≤ t := by omega
  set U := 2 ^ u
  set H := 2 ^ (t - u)
  set d := t - 12 * lg
  have hd_pos : 1 ≤ d := by omega
  have hU_pos : 1 ≤ U := Nat.pow_pos (by omega)
  have hHU : H * U = 2 ^ t := by
    simp only [H, U, ← pow_add, Nat.sub_add_cancel hut]
  have hmul_idx : ∀ (α : Fin H) (q : Nat), q < 2 * U → α.val * (2 * U) + q < H * (2 * U) := by
    intro α q hq
    have h1 : (α.val + 1) * (2 * U) ≤ H * (2 * U) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (α.val + 1) * (2 * U) = α.val * (2 * U) + 2 * U := by ring
    omega
  let resMap : (Fin (H * (2 * U)) → ZMod 2) →ₗ[ZMod 2] (Fin 2 → Fin k → ZMod 2) :=
    { toFun := fun Y i j =>
        let α := j.val / U
        let β := j.val % U
        Y ⟨α * (2 * U) + i.val * U + β, by
          have hα : α < H := by
            rw [Nat.div_lt_iff_lt_mul (by omega), hHU]
            exact Nat.lt_of_lt_of_le j.isLt hk2
          have hβ : β < U := Nat.mod_lt _ (by omega)
          have hrem : i.val * U + β < 2 * U := by
            have hi : i.val ≤ 1 := by omega
            have : i.val * U ≤ U := by simpa using Nat.mul_le_mul_right U hi
            omega
          have hlt := hmul_idx ⟨α, hα⟩ (i.val * U + β) hrem
          dsimp only at hlt
          omega⟩
      map_add' := fun Y1 Y2 => by ext i j; simp
      map_smul' := fun c Y => by ext i j; simp }
  let Aext : (Fin (H * (2 * U)) → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2) := A.comp resMap
  let Z0 : Fin (H * (2 * U)) → ZMod 2 := fun m =>
    let α := m.val / (2 * U)
    let rem := m.val % (2 * U)
    let i := rem / U
    let β := rem % U
    if hj : α * U + β < k then
      z ⟨i, by
        have hrem : rem < 2 * U := Nat.mod_lt _ (by omega)
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        omega⟩ ⟨α * U + β, hj⟩
    else 0
  have hresZ0 : resMap Z0 = z := by
    ext i j
    simp only [resMap, LinearMap.coe_mk, AddHom.coe_mk, Z0]
    set α := j.val / U
    set β := j.val % U
    have hβ : β < U := Nat.mod_lt _ (by omega)
    have hrem_lt : i.val * U + β < 2 * U := by
      have hi : i.val ≤ 1 := by omega
      have : i.val * U ≤ U := by simpa using Nat.mul_le_mul_right U hi
      omega
    have hdiv : (α * (2 * U) + i.val * U + β) / (2 * U) = α := by
      rw [Nat.add_assoc, Nat.mul_comm α (2 * U), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hrem_lt, add_zero]
    have hmod : (α * (2 * U) + i.val * U + β) % (2 * U) = i.val * U + β := by
      rw [Nat.add_assoc, Nat.mul_comm α (2 * U), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    have hdivi : (i.val * U + β) / U = i.val := by
      rw [Nat.mul_comm i.val U, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hβ, add_zero]
    have hmodβ : (i.val * U + β) % U = β := by
      rw [Nat.mul_comm i.val U, Nat.mul_add_mod, Nat.mod_eq_of_lt hβ]
    have hαβ : α * U + β = j.val := by
      have := Nat.div_add_mod j.val U
      rw [Nat.mul_comm] at this
      exact this
    have hj_lt : (α * (2 * U) + i.val * U + β) / (2 * U) * U +
        (α * (2 * U) + i.val * U + β) % (2 * U) % U < k := by
      rw [hdiv, hmod, hmodβ, hαβ]
      exact j.isLt
    rw [dif_pos hj_lt]
    congr 1
    · apply Fin.ext; dsimp only; rw [hmod, hdivi]
    · apply Fin.ext; dsimp only; rw [hdiv, hmod, hmodβ, hαβ]
  let v : Fin (H * (2 * U)) → (Fin h → ZMod 2) := fun m => Aext (Pi.single m 1)
  have hAext_sum : ∀ Y : Fin (H * (2 * U)) → ZMod 2, Aext Y = ∑ m, Y m • v m := by
    intro Y
    have hY : Y = ∑ m, Y m • Pi.single m (1 : ZMod 2) := by
      ext m'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hY]
    simp [map_sum, map_smul, v]
  let W : Nat → Submodule (ZMod 2) (Fin h → ZMod 2) := fun m =>
    Submodule.span (ZMod 2) { y | ∃ i : Fin (H * (2 * U)), i.val < m ∧ v i = y }
  let isPiv : Fin (H * (2 * U)) → Prop := fun i => v i ∉ W i.val
  obtain ⟨hrank, _, _⟩ := prefix_span_finrank v
  have hAz_mem : A z ∈ W (H * (2 * U)) := by
    rw [← hresZ0]
    change Aext Z0 ∈ W (H * (2 * U))
    rw [hAext_sum Z0]
    apply Submodule.sum_mem
    intro m _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨m, m.isLt, rfl⟩
  have hPiv_tot : (Finset.univ.filter isPiv).card ≤ h := by
    have h1 := hrank (H * (2 * U)) (le_refl _)
    have hfilt : Finset.univ.filter (fun i : Fin (H * (2 * U)) => i.val < H * (2 * U) ∧ isPiv i) =
        Finset.univ.filter isPiv := by
      ext i; simp [i.isLt]
    rw [hfilt] at h1
    have h2 := Submodule.finrank_le (W (H * (2 * U)))
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h2
    exact le_trans (le_of_eq h1.symm) h2
  set N := d * (2 * U + 1) * 2 ^ d
  have hex_pool : ∀ (a b : Fin (2 * U)) (hab : a.val ≤ b.val),
      ∃ T : Fin N → (Fin (b.val + 1 - a.val) → ZMod 2),
        ∀ (L : (Fin (b.val + 1 - a.val) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2),
          w ∈ LinearMap.range L → ∃ ν : Fin N, L (T ν) = w := by
    intro a b hab
    exact exists_universal_pool (b.val + 1 - a.val) (2 * U) d hd_pos (by omega)
  let pool : ∀ (a b : Fin (2 * U)), a.val ≤ b.val → Fin N → (Fin (b.val + 1 - a.val) → ZMod 2) :=
    fun a b hab => Classical.choose (hex_pool a b hab)
  have hpool : ∀ (a b : Fin (2 * U)) (hab : a.val ≤ b.val)
      (L : (Fin (b.val + 1 - a.val) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2),
      w ∈ LinearMap.range L → ∃ ν : Fin N, L (pool a b hab ν) = w :=
    fun a b hab => Classical.choose_spec (hex_pool a b hab)
  let slicePiv : Fin H → Finset (Fin (2 * U)) := fun α =>
    Finset.univ.filter (fun q : Fin (2 * U) => isPiv ⟨α.val * (2 * U) + q.val, hmul_idx α q.val q.isLt⟩)
  have hsum_slicePiv : ∑ α : Fin H, (slicePiv α).card = (Finset.univ.filter isPiv).card := by
    let e : Fin H × Fin (2 * U) ≃ Fin (H * (2 * U)) :=
      { toFun := fun p => ⟨p.1.val * (2 * U) + p.2.val, hmul_idx p.1 p.2.val p.2.isLt⟩
        invFun := fun m => (⟨m.val / (2 * U), by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; exact m.isLt⟩,
          ⟨m.val % (2 * U), Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨α, q⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp
            rw [Nat.mul_comm α.val (2 * U), Nat.mul_add_div (by omega), Nat.div_eq_of_lt q.isLt, add_zero]
          · apply Fin.ext; dsimp
            rw [Nat.mul_comm α.val (2 * U), Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
        right_inv := fun m => by
          apply Fin.ext; dsimp
          rw [Nat.mul_comm (m.val / (2 * U)), Nat.div_add_mod] }
    have h1 : (Finset.univ.filter isPiv).card =
        (Finset.univ.filter (fun p : Fin H × Fin (2 * U) => isPiv (e p))).card := by
      refine Finset.card_bij (fun m _ => e.symm m) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simpa using hm
      · intro m1 _ m2 _ h; exact e.symm.injective h
      · intro p hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    rw [h1]
    have h2 : ∑ α : Fin H, (slicePiv α).card =
        ∑ α : Fin H, ∑ q : Fin (2 * U), if isPiv (e (α, q)) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro α _
      rw [Finset.card_filter]
      rfl
    rw [h2, ← Fintype.sum_prod_type', Finset.card_filter]
  let chopOf : Fin H → List (Fin (2 * U) × Fin (2 * U)) := fun α =>
    Classical.choose (chop_intervals (2 * U) d hd_pos (slicePiv α))
  have hchopOf : ∀ α : Fin H,
      (chopOf α).length ≤ ((slicePiv α).card + d - 1) / d ∧
      (∀ p ∈ chopOf α, p.1 ∈ slicePiv α ∧ p.2 ∈ slicePiv α ∧ p.1.val ≤ p.2.val) ∧
      (chopOf α).Pairwise (fun p q => p.2.val < q.1.val) ∧
      (∀ p ∈ chopOf α, ((slicePiv α).filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val)).card ≤ d) ∧
      (∀ x ∈ slicePiv α, ∃ p ∈ chopOf α, p.1.val ≤ x.val ∧ x.val ≤ p.2.val) :=
    fun α => Classical.choose_spec (chop_intervals (2 * U) d hd_pos (slicePiv α))
  set segs : List (Fin H × Fin (2 * U) × Fin (2 * U)) :=
    (List.finRange H).flatMap (fun α => (chopOf α).map (fun p => (α, p)))
  have hsegs_len : segs.length ≤ h / d + H := by
    have h1 : segs.length = ∑ α : Fin H, (chopOf α).length := by
      simp only [segs, List.length_flatMap, List.map_map, Function.comp_def, List.length_map]
      rw [← Fin.sum_univ_def]
    rw [h1]
    have h2 : ∑ α : Fin H, (chopOf α).length ≤ ∑ α : Fin H, ((slicePiv α).card / d + 1) := by
      apply Finset.sum_le_sum; intro α _
      have hle := (hchopOf α).1
      have hdiv : ((slicePiv α).card + d - 1) / d ≤ (slicePiv α).card / d + 1 := by
        have hstep : (slicePiv α).card + d - 1 ≤ (slicePiv α).card + d := Nat.sub_le _ _
        have hstep2 := Nat.div_le_div_right (c := d) hstep
        rw [Nat.add_div_right _ (by omega)] at hstep2
        exact hstep2
      omega
    have h3 : ∑ α : Fin H, ((slicePiv α).card / d + 1) =
        (∑ α : Fin H, (slicePiv α).card / d) + H := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have h4 := sum_div_le_div_sum Finset.univ (fun α => (slicePiv α).card) d
    rw [hsum_slicePiv] at h4
    have h5 : (Finset.univ.filter isPiv).card / d ≤ h / d := Nat.div_le_div_right hPiv_tot
    omega
  have hsegs_ok : ∀ s ∈ segs, s.2.1.val ≤ s.2.2.val ∧
      s.1.val * (2 * U) + s.2.2.val + 1 ≤ H * (2 * U) ∧
      (Finset.univ.filter (fun i : Fin (H * (2 * U)) =>
        s.1.val * (2 * U) + s.2.1.val ≤ i.val ∧
        i.val < s.1.val * (2 * U) + s.2.2.val + 1 ∧ isPiv i)).card ≤ d := by
    intro s hs
    simp only [segs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hs
    rcases hs with ⟨α, p, hp, rfl⟩
    have hle := (hchopOf α).2.1 p hp
    have hcap := (hchopOf α).2.2.2.1 p hp
    refine ⟨hle.2.2, ?_, ?_⟩
    · dsimp only; have hlt := hmul_idx α p.2.val p.2.isLt; omega
    · have hcard_eq : (Finset.univ.filter (fun i : Fin (H * (2 * U)) =>
          α.val * (2 * U) + p.1.val ≤ i.val ∧ i.val < α.val * (2 * U) + p.2.val + 1 ∧ isPiv i)).card =
          ((slicePiv α).filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - α.val * (2 * U), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, slicePiv] at hi ⊢
          refine ⟨?_, by omega, by omega⟩
          have heq : (⟨α.val * (2 * U) + (i.val - α.val * (2 * U)),
              hmul_idx α (i.val - α.val * (2 * U)) (by omega)⟩ : Fin (H * (2 * U))) = i := by
            apply Fin.ext; dsimp; omega
          rw [heq]; exact hi.2.2
        · intro i1 hi1 i2 hi2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          have hv : i1.val - α.val * (2 * U) = i2.val - α.val * (2 * U) := congrArg Fin.val heq
          apply Fin.ext; omega
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, slicePiv] at hq
          refine ⟨⟨α.val * (2 * U) + q.val, hmul_idx α q.val q.isLt⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by omega, by omega, hq.1⟩
          · apply Fin.ext; simp
      rw [hcard_eq]
      exact hcap
  have hsegs_pw : segs.Pairwise (fun s1 s2 =>
      s1.1.val * (2 * U) + s1.2.2.val + 1 ≤ s2.1.val * (2 * U) + s2.2.1.val) := by
    have hfr_pw : (List.finRange H).Pairwise (fun α1 α2 => α1.val < α2.val) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    have haux : ∀ l : List (Fin H), l.Pairwise (fun α1 α2 => α1.val < α2.val) →
        (l.flatMap (fun α => (chopOf α).map (fun p => (α, p)))).Pairwise
          (fun s1 s2 => s1.1.val * (2 * U) + s1.2.2.val + 1 ≤ s2.1.val * (2 * U) + s2.2.1.val) := by
      intro l hl
      induction l with
      | nil => simp
      | cons α rest ih =>
        rw [List.pairwise_cons] at hl
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨?_, ih hl.2, ?_⟩
        · rw [List.pairwise_map]
          exact (hchopOf α).2.2.1.imp (fun {p q} hpq => by dsimp only; omega)
        · intro s1 hs1 s2 hs2
          simp only [List.mem_map] at hs1
          rcases hs1 with ⟨p1, _, rfl⟩
          simp only [List.mem_flatMap, List.mem_map] at hs2
          rcases hs2 with ⟨α2, hα2, p2, _, rfl⟩
          have hlt : α.val < α2.val := hl.1 α2 hα2
          have hmul : (α.val + 1) * (2 * U) ≤ α2.val * (2 * U) := Nat.mul_le_mul_right _ (by omega)
          have hadd : (α.val + 1) * (2 * U) = α.val * (2 * U) + 2 * U := by ring
          have hp1 := p1.2.isLt
          dsimp only
          omega
    exact haux (List.finRange H) hfr_pw
  have hsegs_cov : ∀ i : Fin (H * (2 * U)), i.val < H * (2 * U) → isPiv i →
      ∃ s ∈ segs, s.1.val * (2 * U) + s.2.1.val ≤ i.val ∧
        i.val < s.1.val * (2 * U) + s.2.2.val + 1 := by
    intro i _ hp
    let α : Fin H := ⟨i.val / (2 * U), by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact i.isLt⟩
    let q : Fin (2 * U) := ⟨i.val % (2 * U), Nat.mod_lt _ (by omega)⟩
    have hq_mem : q ∈ slicePiv α := by
      simp only [slicePiv, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : (⟨α.val * (2 * U) + q.val, hmul_idx α q.val q.isLt⟩ : Fin (H * (2 * U))) = i := by
        apply Fin.ext; simp [α, q, Nat.mul_comm (i.val / (2 * U)), Nat.div_add_mod]
      rw [heq]; exact hp
    obtain ⟨p, hp_in, hp1, hp2⟩ := (hchopOf α).2.2.2.2 q hq_mem
    refine ⟨(α, p), ?_, ?_, ?_⟩
    · simp only [segs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨α, p, hp_in, rfl⟩
    · have hmul : α.val * (2 * U) + q.val = i.val := by
        simp [α, q, Nat.mul_comm (i.val / (2 * U)), Nat.div_add_mod]
      dsimp only
      omega
    · have hmul : α.val * (2 * U) + q.val = i.val := by
        simp [α, q, Nat.mul_comm (i.val / (2 * U)), Nat.div_add_mod]
      dsimp only
      omega
  obtain ⟨choice, hchoice⟩ := solve_segments v pool hpool segs (H * (2 * U)) (A z)
    (le_refl _) hAz_mem hsegs_ok hsegs_pw hsegs_cov
  let Y : Fin (H * (2 * U)) → ZMod 2 := fun m =>
    ∑ idx : Fin segs.length,
      let s := segs[idx.val]'idx.isLt
      if hrange : s.1.val * (2 * U) + s.2.1.val ≤ m.val ∧ m.val < s.1.val * (2 * U) + s.2.2.val + 1 then
        pool s.2.1 s.2.2 (hsegs_ok s (List.getElem_mem idx.isLt)).1 (choice idx)
          ⟨m.val - (s.1.val * (2 * U) + s.2.1.val), by omega⟩
      else 0
  have hAextY : Aext Y = A z := by
    rw [hAext_sum Y, hchoice]
    simp only [Y, Finset.sum_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro idx _
    dsimp only [segContrib]
    set s := segs[idx.val]'idx.isLt
    have hab : s.2.1.val ≤ s.2.2.val := (hsegs_ok s (List.getElem_mem idx.isLt)).1
    rw [dif_pos hab]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun m : Fin (H * (2 * U)) =>
      s.1.val * (2 * U) + s.2.1.val ≤ m.val ∧ m.val < s.1.val * (2 * U) + s.2.2.val + 1)))]
    · refine Finset.sum_bij (fun m hm =>
        (⟨m.val - (s.1.val * (2 * U) + s.2.1.val), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega⟩ :
          Fin (s.2.2.val + 1 - s.2.1.val))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m1 hm1 m2 hm2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
        have hv : m1.val - (s.1.val * (2 * U) + s.2.1.val) = m2.val - (s.1.val * (2 * U) + s.2.1.val) :=
          congrArg Fin.val heq
        apply Fin.ext; omega
      · intro q _
        have hq_lt : q.val < s.2.2.val + 1 - s.2.1.val := q.isLt
        refine ⟨⟨s.1.val * (2 * U) + s.2.1.val + q.val, by
          have hlt := hmul_idx s.1 (s.2.1.val + q.val) (by have := s.2.2.isLt; omega)
          omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext; simp
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        rw [dif_pos hm]
        congr 2
        apply Fin.ext
        change m.val = s.1.val * (2 * U) + s.2.1.val + (m.val - (s.1.val * (2 * U) + s.2.1.val))
        omega
    · intro m _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [dif_neg hnot, zero_smul]
  have hsegs_disj : ∀ idx1 idx2 : Fin segs.length, idx1 ≠ idx2 →
      ∀ m : Fin (H * (2 * U)),
        ¬ ((segs[idx1.val]'idx1.isLt).1.val * (2 * U) + (segs[idx1.val]'idx1.isLt).2.1.val ≤ m.val ∧
           m.val < (segs[idx1.val]'idx1.isLt).1.val * (2 * U) + (segs[idx1.val]'idx1.isLt).2.2.val + 1 ∧
           (segs[idx2.val]'idx2.isLt).1.val * (2 * U) + (segs[idx2.val]'idx2.isLt).2.1.val ≤ m.val ∧
           m.val < (segs[idx2.val]'idx2.isLt).1.val * (2 * U) + (segs[idx2.val]'idx2.isLt).2.2.val + 1) := by
    intro idx1 idx2 hne m ⟨h1a, h1b, h2a, h2b⟩
    have hpw_el := List.pairwise_iff_getElem.mp hsegs_pw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hpw_el idx1.val idx2.val idx1.isLt idx2.isLt hlt; omega
    · have := hpw_el idx2.val idx1.val idx2.isLt idx1.isLt hgt; omega
  set Pcnt := (2 * U) * (2 * U) * N
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos hd_pos (by omega)) (Nat.pow_pos (by omega))
  let encP : Fin (2 * U) → Fin (2 * U) → Fin N → Fin Pcnt := fun a b ν =>
    ⟨(a.val * (2 * U) + b.val) * N + ν.val, by
      have h1a : (a.val + 1) * (2 * U) ≤ (2 * U) * (2 * U) := Nat.mul_le_mul_right _ (by omega)
      have h1b : (a.val + 1) * (2 * U) = a.val * (2 * U) + 2 * U := by ring
      have h1 : a.val * (2 * U) + b.val < (2 * U) * (2 * U) := by have := b.isLt; omega
      have h2a : (a.val * (2 * U) + b.val + 1) * N ≤ ((2 * U) * (2 * U)) * N :=
        Nat.mul_le_mul_right N (by omega)
      have h2b : (a.val * (2 * U) + b.val + 1) * N = (a.val * (2 * U) + b.val) * N + N := by ring
      have := ν.isLt; omega⟩
  let decA : Fin Pcnt → Fin (2 * U) := fun p =>
    ⟨(p.val / N) / (2 * U), by
      have h1 : p.val / N < (2 * U) * (2 * U) := by
        rw [Nat.div_lt_iff_lt_mul hNpos]; exact p.isLt
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h1⟩
  let decB : Fin Pcnt → Fin (2 * U) := fun p => ⟨(p.val / N) % (2 * U), Nat.mod_lt _ (by omega)⟩
  let decN : Fin Pcnt → Fin N := fun p => ⟨p.val % N, Nat.mod_lt _ hNpos⟩
  have hdec_enc : ∀ a b ν, decA (encP a b ν) = a ∧ decB (encP a b ν) = b ∧ decN (encP a b ν) = ν := by
    intro a b ν
    have hdiv : ((a.val * (2 * U) + b.val) * N + ν.val) / N = a.val * (2 * U) + b.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt ν.isLt, add_zero]
    have hmod : ((a.val * (2 * U) + b.val) * N + ν.val) % N = ν.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ν.isLt]
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · dsimp only [decA, encP]
      rw [hdiv, Nat.mul_comm a.val (2 * U), Nat.mul_add_div (by omega : 0 < 2 * U),
        Nat.div_eq_of_lt b.isLt, add_zero]
    · dsimp only [decB, encP]
      rw [hdiv, Nat.mul_comm a.val (2 * U), Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    · dsimp only [decN, encP]
      exact hmod
  let phiCore : Fin (2 * U) → Fin (2 * U) → Fin N → Fin 2 → Fin U → Bool := fun a b ν i β =>
    let q := i.val * U + β.val
    if hab : a.val ≤ b.val then
      if hq : a.val ≤ q ∧ q < b.val + 1 then
        decide (pool a b hab ν ⟨q - a.val, by omega⟩ = 1)
      else false
    else false
  let phi : Fin Pcnt → Fin 2 → Fin U → Bool := fun p i β =>
    phiCore (decA p) (decB p) (decN p) i β
  let segBucket : Fin segs.length → Fin Pcnt := fun idx =>
    let s := segs[idx.val]'idx.isLt
    encP s.2.1 s.2.2 (choice idx)
  let buckets : Fin Pcnt → List (Fin H) := fun p =>
    ((List.finRange segs.length).filter (fun idx => decide (segBucket idx = p))).map
      (fun idx => (segs[idx.val]'idx.isLt).1)
  have hsum_buckets : ∑ p : Fin Pcnt, (buckets p).length = segs.length := by
    have h1 : ∀ p : Fin Pcnt, (buckets p).length =
        (Finset.univ.filter (fun idx : Fin segs.length => segBucket idx = p)).card := by
      intro p
      simp only [buckets, List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange segs.length).filter _)]
      congr 1
      ext idx
      simp [List.mem_toFinset]
    simp_rw [h1]
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun p : Fin Pcnt =>
          Finset.univ.filter (fun idx : Fin segs.length => segBucket idx = p)) = Finset.univ := by
        ext idx; simp
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro p1 _ p2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro idx h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  obtain ⟨C, hCfit, hCrb, hCsize, out, hCeval⟩ := build_parity_circuit hut hk2 phi buckets
  have hCsize_budget : C.size ≤ 3 * k / (2 * t) := by
    rw [hsum_buckets] at hCsize
    change C.size ≤ t + 2 * U + 2 * H + 2 * Pcnt * (U + 2) + segs.length at hCsize
    have hbud := part1_budget_bound ha ht hk1 hk2 hh
    change h / d + (t + 2 * U + 3 * H + 2 * Pcnt * (U + 2)) ≤ 3 * k / (2 * t) at hbud
    omega
  have hphi_encP : ∀ (a b : Fin (2 * U)) (hab : a.val ≤ b.val) (ν : Fin N) (i : Fin 2) (β : Fin U),
      phi (encP a b ν) i β =
        if hq : a.val ≤ i.val * U + β.val ∧ i.val * U + β.val < b.val + 1 then
          decide (pool a b hab ν ⟨i.val * U + β.val - a.val, by omega⟩ = 1)
        else false := by
    intro a b hab ν i β
    obtain ⟨hA, hB, hN⟩ := hdec_enc a b ν
    change phiCore (decA (encP a b ν)) (decB (encP a b ν)) (decN (encP a b ν)) i β = _
    rw [hA, hB, hN]
    dsimp only [phiCore]
    rw [dif_pos hab]
  refine ⟨resMap Y, ⟨C, hCfit, hCrb, hCsize_budget, out, ?_⟩, hAextY⟩
  intro i j
  rw [hCeval i j]
  set αj : Fin H := ⟨j.val / U, by
    rw [Nat.div_lt_iff_lt_mul (by omega), hHU]; exact Nat.lt_of_lt_of_le j.isLt hk2⟩
  set βj : Fin U := ⟨j.val % U, Nat.mod_lt _ (by omega)⟩
  have hrem_ij : i.val * U + βj.val < 2 * U := by
    have hi : i.val ≤ 1 := by omega
    have : i.val * U ≤ U := by simpa using Nat.mul_le_mul_right U hi
    have := βj.isLt; omega
  set m : Fin (H * (2 * U)) := ⟨αj.val * (2 * U) + i.val * U + βj.val, by
    have := hmul_idx αj (i.val * U + βj.val) hrem_ij; omega⟩
  change decide _ = decide (Y m = 1)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨p, hαmem, hφ⟩
    simp only [buckets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hαmem
    rcases hαmem with ⟨idx, hsb, hαeq⟩
    set s := segs[idx.val]'idx.isLt
    have hp_eq : p = encP s.2.1 s.2.2 (choice idx) := hsb.symm
    have hsab := (hsegs_ok s (List.getElem_mem idx.isLt)).1
    rw [hp_eq, hphi_encP s.2.1 s.2.2 hsab (choice idx) i βj] at hφ
    split_ifs at hφ with hq
    simp only [decide_eq_true_eq] at hφ
    have hm_in : s.1.val * (2 * U) + s.2.1.val ≤ m.val ∧ m.val < s.1.val * (2 * U) + s.2.2.val + 1 := by
      simp only [m, hαeq]; omega
    have hY_eq : Y m = pool s.2.1 s.2.2 hsab (choice idx) ⟨m.val - (s.1.val * (2 * U) + s.2.1.val), by omega⟩ := by
      simp only [Y]
      rw [Finset.sum_eq_single idx]
      · rw [dif_pos hm_in]
      · intro idx2 _ hne
        rw [dif_neg]
        intro h2
        exact hsegs_disj idx idx2 hne.symm m ⟨hm_in.1, hm_in.2, h2.1, h2.2⟩
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hY_eq]
    have hidx_eq : (⟨m.val - (s.1.val * (2 * U) + s.2.1.val), by omega⟩ : Fin (s.2.2.val + 1 - s.2.1.val)) =
        ⟨i.val * U + βj.val - s.2.1.val, by omega⟩ := by
      apply Fin.ext; simp [m, hαeq]; omega
    rw [hidx_eq]
    exact hφ
  · intro hYm
    have hex_idx : ∃ idx : Fin segs.length,
        let s := segs[idx.val]'idx.isLt
        ∃ hrange : s.1.val * (2 * U) + s.2.1.val ≤ m.val ∧ m.val < s.1.val * (2 * U) + s.2.2.val + 1,
          pool s.2.1 s.2.2 (hsegs_ok s (List.getElem_mem idx.isLt)).1 (choice idx)
            ⟨m.val - (s.1.val * (2 * U) + s.2.1.val), by omega⟩ = 1 := by
      by_contra hnone
      push_neg at hnone
      have hY0 : Y m = 0 := by
        dsimp only [Y]
        apply Finset.sum_eq_zero
        intro idx _
        split_ifs with hrange
        · rcases zmod2_eq_zero_or_one (pool (segs[idx.val]'idx.isLt).2.1 (segs[idx.val]'idx.isLt).2.2
              (hsegs_ok _ (List.getElem_mem idx.isLt)).1 (choice idx)
              ⟨m.val - ((segs[idx.val]'idx.isLt).1.val * (2 * U) + (segs[idx.val]'idx.isLt).2.1.val), by omega⟩) with h0 | h1
          · exact h0
          · exact False.elim (hnone idx ⟨hrange, h1⟩)
        · rfl
      rw [hY0] at hYm
      exact zero_ne_one hYm
    rcases hex_idx with ⟨idx, ⟨hm1, hm2⟩, hval1⟩
    set s := segs[idx.val]'idx.isLt
    have hsab := (hsegs_ok s (List.getElem_mem idx.isLt)).1
    have hα_eq : s.1 = αj := by
      apply Fin.ext
      have hdiv_m : m.val / (2 * U) = αj.val := by
        dsimp only [m]
        rw [Nat.add_assoc, Nat.mul_comm αj.val (2 * U), Nat.mul_add_div (by omega : 0 < 2 * U),
          Nat.div_eq_of_lt hrem_ij, add_zero]
      have hdiv_s : m.val / (2 * U) = s.1.val := by
        have h1 : s.1.val * (2 * U) ≤ m.val := by omega
        have hadd : (s.1.val + 1) * (2 * U) = s.1.val * (2 * U) + 2 * U := by ring
        have h2 : m.val < (s.1.val + 1) * (2 * U) := by have := s.2.2.isLt; omega
        have h3 : s.1.val ≤ m.val / (2 * U) := (Nat.le_div_iff_mul_le (by omega)).mpr h1
        have h4 : m.val / (2 * U) < s.1.val + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr h2
        omega
      omega
    refine ⟨segBucket idx, ?_, ?_⟩
    · simp only [buckets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨idx, rfl, hα_eq⟩
    · change phi (encP s.2.1 s.2.2 (choice idx)) i βj = true
      rw [hphi_encP s.2.1 s.2.2 hsab (choice idx) i βj]
      have hq : s.2.1.val ≤ i.val * U + βj.val ∧ i.val * U + βj.val < s.2.2.val + 1 := by
        simp only [m, hα_eq] at hm1 hm2; omega
      rw [dif_pos hq]
      simp only [decide_eq_true_eq]
      have hidx_eq : (⟨i.val * U + βj.val - s.2.1.val, by omega⟩ : Fin (s.2.2.val + 1 - s.2.1.val)) =
          ⟨m.val - (s.1.val * (2 * U) + s.2.1.val), by omega⟩ := by
        apply Fin.ext; simp [m, hα_eq]; omega
      rw [hidx_eq]
      exact hval1

def remapWire (t a b w : Nat) : Nat :=
  if w < t + 2 + b then w else if w = t + 2 + b then t + 2 + a else w - 1

lemma eval_gate_at_rb {C : Circuit} {x : List Bool} (hrb : ReadsBack x.length C)
    {r : Nat} (hr : r < C.gates.length) :
    (C.wires x).getD (x.length + r) false =
      (gateAt C r).op.eval ((gateAt C r).inputs.map fun i => (C.wires x).getD i false) := by
  have hsplit : C.gates = C.gates.take r ++ [C.gates[r]'hr] ++ C.gates.drop (r + 1) := by
    have h1 := List.take_append_drop r C.gates
    have h2 : C.gates.drop r = (C.gates[r]'hr) :: C.gates.drop (r + 1) := List.drop_eq_getElem_cons hr
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  have hlen_take : (C.gates.take r).length = r := by simp [Nat.min_eq_left (le_of_lt hr)]
  have hw : C.wires x = evalGates (C.gates.drop (r + 1))
      (evalGates [C.gates[r]'hr] (evalGates (C.gates.take r) x)) := by
    change evalGates C.gates x = _
    conv_lhs => rw [hsplit]
    rw [evalGates_append, evalGates_append]
  set w_pre := evalGates (C.gates.take r) x
  have hpre_len : w_pre.length = x.length + r := by rw [evalGates_length, hlen_take]
  set w_mid := evalGates [C.gates[r]'hr] w_pre
  have hmid_len : w_mid.length = x.length + r + 1 := by rw [evalGates_length, hpre_len]; simp
  rw [hw, evalGates_getD_prefix _ _ _ (by omega), ← hpre_len, evalGates_singleton_last]
  have hgate : gateAt C r = C.gates[r]'hr := by
    simp [gateAt, List.getD_eq_getElem?_getD, hr]
  rw [hgate]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < w_pre.length := by
    rw [hpre_len]
    have h := hrb r hr i
    rw [hgate] at h
    exact h hi
  have hi_mid : i < w_mid.length := by omega
  rw [evalGates_getD_prefix (C.gates.drop (r + 1)) w_mid i hi_mid,
    evalGates_getD_prefix [C.gates[r]'hr] w_pre i hi_lt]

lemma erase_dup_gate {k t : Nat} (y : Fin 2 → Fin k → ZMod 2) (C : Circuit)
    (hfit : FanInTwo C) (hrb : ReadsBack (t + 2) C)
    (out : Fin 2 → Fin (t + 2 + C.size))
    (heval : ∀ (i : Fin 2) (j : Fin k),
      (C.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (out i).val false =
        decide (y i j = 1))
    {a b : Nat} (hab : a < b) (hb : b < C.size)
    (hdup : ∀ j : Fin k,
      (C.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (t + 2 + a) false =
      (C.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (t + 2 + b) false) :
    ∃ C' : Circuit, FanInTwo C' ∧ ReadsBack (t + 2) C' ∧ C'.size = C.size - 1 ∧
      ∃ out' : Fin 2 → Fin (t + 2 + C'.size), ∀ (i : Fin 2) (j : Fin k),
        (C'.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (out' i).val false =
          decide (y i j = 1) := by
  let raw := fun j : Fin k => List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true]
  have hraw_len : ∀ j : Fin k, (raw j).length = t + 2 := fun j => by simp [raw]
  let rm := remapWire t a b
  let gs' : List Gate := List.ofFn (fun r : Fin (C.size - 1) =>
    let orig := if r.val < b then r.val else r.val + 1
    let g := gateAt C orig
    ⟨g.op, g.inputs.map rm⟩)
  let C' : Circuit := ⟨gs', 0⟩
  have hC'size : C'.size = C.size - 1 := by simp [C', Circuit.size, gs']
  have hC'fit : FanInTwo C' := by
    intro g hg
    simp only [C', gs', List.mem_ofFn] at hg
    rcases hg with ⟨r, rfl⟩
    set orig := if r.val < b then r.val else r.val + 1
    have horig : orig < C.gates.length := by
      change (if r.val < b then r.val else r.val + 1) < C.size
      split_ifs <;> omega
    have hmem : gateAt C orig ∈ C.gates := by
      simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem horig, Option.getD_some]
      exact List.getElem_mem horig
    obtain ⟨hop, hlen⟩ := hfit _ hmem
    exact ⟨hop, by simp [hlen]⟩
  have hC'rb : ReadsBack (t + 2) C' := by
    intro r hr i hi
    simp only [C', gs', List.length_ofFn] at hr
    have hget : gateAt C' r =
        ⟨(gateAt C (if r < b then r else r + 1)).op,
          (gateAt C (if r < b then r else r + 1)).inputs.map rm⟩ := by
      simp [C', gs', gateAt, List.getD_eq_getElem?_getD, hr]
    rw [hget] at hi
    simp only [List.mem_map] at hi
    rcases hi with ⟨i0, hi0, rfl⟩
    by_cases hrb' : r < b
    · rw [if_pos hrb'] at hi0
      have hlt := hrb r (by change r < C.size; omega) i0 hi0
      simp only [rm, remapWire, if_pos (by omega : i0 < t + 2 + b)]
      exact hlt
    · rw [if_neg hrb'] at hi0
      have hlt := hrb (r + 1) (by change r + 1 < C.size; omega) i0 hi0
      simp only [rm, remapWire]
      split_ifs <;> omega
  have hwire_eq : ∀ (j : Fin k) (w : Nat), w < t + 2 + C.size →
      (C'.wires (raw j)).getD (rm w) false = (C.wires (raw j)).getD w false := by
    intro j w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hwt : w < t + 2
      · have hrm : rm w = w := by simp [rm, remapWire, if_pos (by omega : w < t + 2 + b)]
        rw [hrm]
        change (evalGates C'.gates (raw j)).getD w false = (evalGates C.gates (raw j)).getD w false
        rw [evalGates_getD_prefix _ _ _ (by rw [hraw_len j]; exact hwt),
          evalGates_getD_prefix _ _ _ (by rw [hraw_len j]; exact hwt)]
      · set r := w - (t + 2)
        have hwr : w = t + 2 + r := by omega
        have hr_lt : r < C.gates.length := by change r < C.size; omega
        by_cases hrb_eq : r = b
        · rw [hrb_eq] at hwr
          have hrm : rm (t + 2 + b) = t + 2 + a := by simp [rm, remapWire]
          rw [hwr, hrm]
          have hrm_a : rm (t + 2 + a) = t + 2 + a := by simp [rm, remapWire, hab]
          rw [← hrm_a, ih (t + 2 + a) (by omega) (by omega), hdup j]
        · have hrm_r : rm (t + 2 + r) = t + 2 + (if r < b then r else r - 1) := by
            simp only [rm, remapWire]
            by_cases hlt : r < b
            · rw [if_pos (by omega), if_pos hlt]
            · rw [if_neg (by omega), if_neg (by omega), if_neg hlt]; omega
          set r' := if r < b then r else r - 1
          have hr'_lt : r' < C'.gates.length := by
            simp only [C', gs', List.length_ofFn, r']; split_ifs <;> omega
          have horig_eq : (if r' < b then r' else r' + 1) = r := by
            simp only [r']; split_ifs <;> omega
          rw [hwr, hrm_r]
          have h1 := eval_gate_at_rb (x := raw j) (by rw [hraw_len j]; exact hC'rb) hr'_lt
          have h2 := eval_gate_at_rb (x := raw j) (by rw [hraw_len j]; exact hrb) hr_lt
          rw [hraw_len j] at h1 h2
          rw [h1, h2]
          have hgate' : gateAt C' r' = ⟨(gateAt C r).op, (gateAt C r).inputs.map rm⟩ := by
            have hr'_sz : r' < C.size - 1 := by simp only [C', gs', List.length_ofFn] at hr'_lt; exact hr'_lt
            simp [C', gs', gateAt, List.getD_eq_getElem?_getD, hr'_sz, horig_eq]
          rw [hgate']
          simp only [List.map_map]
          congr 1
          apply List.map_congr_left
          intro i0 hi0
          have hi0_lt : i0 < t + 2 + r := hrb r hr_lt i0 hi0
          exact ih i0 (by omega) (by omega)
  let out' : Fin 2 → Fin (t + 2 + C'.size) := fun i =>
    ⟨rm (out i).val, by
      rw [hC'size]
      simp only [rm, remapWire]
      split_ifs <;> omega⟩
  refine ⟨C', hC'fit, hC'rb, hC'size, out', ?_⟩
  intro i j
  change (C'.wires (raw j)).getD (rm (out i).val) false = decide (y i j = 1)
  rw [hwire_eq j (out i).val (out i).isLt]
  exact heval i j

def GateDesc (W : Nat) := Fin 3 × Option (Fin W) × Option (Fin W)

instance (W : Nat) : Fintype (GateDesc W) := by
  unfold GateDesc; infer_instance

lemma card_GateDesc (W : Nat) : Fintype.card (GateDesc W) = 3 * (W + 1) ^ 2 := by
  simp only [GateDesc, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  ring

def encodeOp (op : GateOp) : Fin 3 :=
  match op with
  | GateOp.and => 0
  | GateOp.or => 1
  | _ => 2

lemma encodeOp_inj {op1 op2 : GateOp}
    (h1 : op1 ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h2 : op2 ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (heq : encodeOp op1 = encodeOp op2) : op1 = op2 := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp [encodeOp] at heq ⊢

def encodeInputs (W : Nat) (ins : List Nat) : Option (Fin W) × Option (Fin W) :=
  match ins with
  | [] => (none, none)
  | [a] => (if h : a < W then some ⟨a, h⟩ else none, none)
  | a :: b :: _ => (if ha : a < W then some ⟨a, ha⟩ else none, if hb : b < W then some ⟨b, hb⟩ else none)

lemma encodeInputs_inj {W : Nat} {l1 l2 : List Nat}
    (hlen1 : l1.length ≤ 2) (hlen2 : l2.length ≤ 2)
    (hb1 : ∀ x ∈ l1, x < W) (hb2 : ∀ x ∈ l2, x < W)
    (heq : encodeInputs W l1 = encodeInputs W l2) : l1 = l2 := by
  match l1, l2 with
  | [], [] => rfl
  | [], [a] =>
    have ha : a < W := hb2 a (List.mem_cons_self ..)
    simp [encodeInputs, ha] at heq
  | [], a :: b :: _ =>
    have ha : a < W := hb2 a (List.mem_cons_self ..)
    simp [encodeInputs, ha] at heq
  | [a], [] =>
    have ha : a < W := hb1 a (List.mem_cons_self ..)
    simp [encodeInputs, ha] at heq
  | [a], [c] =>
    have ha : a < W := hb1 a (List.mem_cons_self ..)
    have hc : c < W := hb2 c (List.mem_cons_self ..)
    simp [encodeInputs, ha, hc] at heq
    rw [heq]
  | [a], c :: d :: _ =>
    have hd : d < W := hb2 d (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp [encodeInputs, hd] at heq
  | a :: b :: _, [] =>
    have ha : a < W := hb1 a (List.mem_cons_self ..)
    simp [encodeInputs, ha] at heq
  | a :: b :: _, [c] =>
    have hb : b < W := hb1 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp [encodeInputs, hb] at heq
  | [a, b], [c, d] =>
    have ha : a < W := hb1 a (List.mem_cons_self ..)
    have hb : b < W := hb1 b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hc : c < W := hb2 c (List.mem_cons_self ..)
    have hd : d < W := hb2 d (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp [encodeInputs, ha, hb, hc, hd] at heq
    rw [heq.1, heq.2]
  | _ :: _ :: _ :: _, _ => simp at hlen1
  | _, _ :: _ :: _ :: _ => simp at hlen2

def relabWire (t s : Nat) (π : Equiv.Perm (Fin s)) (w : Nat) : Nat :=
  if h : t + 2 ≤ w ∧ w < t + 2 + s then
    t + 2 + (π ⟨w - (t + 2), by omega⟩).val
  else w

lemma relabWire_lt {t s : Nat} (π : Equiv.Perm (Fin s)) {w : Nat} (hw : w < t + 2 + s) :
    relabWire t s π w < t + 2 + s := by
  simp only [relabWire]
  split_ifs with h
  · have := (π ⟨w - (t + 2), by omega⟩).isLt; omega
  · exact hw

lemma relabWire_inv {t s : Nat} (π : Equiv.Perm (Fin s)) {w : Nat} (hw : w < t + 2 + s) :
    relabWire t s π.symm (relabWire t s π w) = w := by
  simp only [relabWire]
  split_ifs with h1 h2
  · have hsub : t + 2 + (π ⟨w - (t + 2), by omega⟩).val - (t + 2) = (π ⟨w - (t + 2), by omega⟩).val := by omega
    have hfin : (⟨t + 2 + (π ⟨w - (t + 2), by omega⟩).val - (t + 2), by omega⟩ : Fin s) =
        π ⟨w - (t + 2), by omega⟩ := Fin.ext hsub
    rw [hfin, Equiv.symm_apply_apply]
    simp; omega
  · have := (π ⟨w - (t + 2), by omega⟩).isLt; omega
  · rfl

lemma card_min_size_le (k t s : Nat) :
    let V := Fin 2 → Fin k → ZMod 2
    let raw := fun j : Fin k => List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true]
    let hasSize := fun (y : V) (m : Nat) =>
      ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size = m ∧
        ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
          (C.wires (raw j)).getD (out i).val false = decide (y i j = 1)
    let isMin := fun y : V => hasSize y s ∧ ∀ m < s, ¬ hasSize y m
    s.factorial * (Finset.univ.filter isMin).card ≤
      (3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2 := by
  classical
  intro V raw hasSize isMin
  have hraw_len : ∀ j : Fin k, (raw j).length = t + 2 := fun j => by simp [raw]
  set S := Finset.univ.filter isMin
  let circOf : { y : V // y ∈ S } → Circuit := fun y =>
    Classical.choose (Finset.mem_filter.mp y.2).2.1
  have hcirc_spec : ∀ y : { y : V // y ∈ S },
      FanInTwo (circOf y) ∧ ReadsBack (t + 2) (circOf y) ∧ (circOf y).size = s ∧
        ∃ out : Fin 2 → Fin (t + 2 + (circOf y).size), ∀ i j,
          ((circOf y).wires (raw j)).getD (out i).val false = decide (y.1 i j = 1) :=
    fun y => Classical.choose_spec (Finset.mem_filter.mp y.2).2.1
  let outOf : ∀ y : { y : V // y ∈ S }, Fin 2 → Fin (t + 2 + s) := fun y i =>
    let out := Classical.choose (hcirc_spec y).2.2.2
    ⟨(out i).val, by rw [← (hcirc_spec y).2.2.1]; exact (out i).isLt⟩
  have hout_spec : ∀ (y : { y : V // y ∈ S }) (i : Fin 2) (j : Fin k),
      ((circOf y).wires (raw j)).getD (outOf y i).val false = decide (y.1 i j = 1) :=
    fun y => Classical.choose_spec (hcirc_spec y).2.2.2
  have hdistinct : ∀ (y : { y : V // y ∈ S }) (a b : Fin s), a ≠ b →
      ∃ j : Fin k,
        ((circOf y).wires (raw j)).getD (t + 2 + a.val) false ≠
        ((circOf y).wires (raw j)).getD (t + 2 + b.val) false := by
    intro y a b hne
    by_contra hall
    push_neg at hall
    have hmin := (Finset.mem_filter.mp y.2).2.2
    have hsz : (circOf y).size = s := (hcirc_spec y).2.2.1
    let out0 : Fin 2 → Fin (t + 2 + (circOf y).size) := Classical.choose (hcirc_spec y).2.2.2
    have hout0 := Classical.choose_spec (hcirc_spec y).2.2.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · obtain ⟨C', h1, h2, h3, out', h4⟩ := erase_dup_gate y.1 (circOf y)
        (hcirc_spec y).1 (hcirc_spec y).2.1 out0 hout0 hlt (by omega) hall
      exact hmin (s - 1) (by omega) ⟨C', h1, h2, by omega, out', h4⟩
    · obtain ⟨C', h1, h2, h3, out', h4⟩ := erase_dup_gate y.1 (circOf y)
        (hcirc_spec y).1 (hcirc_spec y).2.1 out0 hout0 hgt (by omega) (fun j => (hall j).symm)
      exact hmin (s - 1) (by omega) ⟨C', h1, h2, by omega, out', h4⟩
  set Desc := (Fin s → GateDesc (t + 2 + s)) × (Fin 2 → Fin (t + 2 + s))
  let enc : { y : V // y ∈ S } × Equiv.Perm (Fin s) → Desc := fun ⟨y, π⟩ =>
    (fun r =>
      let g := gateAt (circOf y) (π.symm r).val
      (encodeOp g.op, encodeInputs (t + 2 + s) (g.inputs.map (relabWire t s π))),
     fun i => ⟨relabWire t s π (outOf y i).val, relabWire_lt π (outOf y i).isLt⟩)
  have henc_inj : Function.Injective enc := by
    rintro ⟨y1, π1⟩ ⟨y2, π2⟩ heq
    have hgates : ∀ r : Fin s,
        let g1 := gateAt (circOf y1) (π1.symm r).val
        let g2 := gateAt (circOf y2) (π2.symm r).val
        g1.op = g2.op ∧ g1.inputs.map (relabWire t s π1) = g2.inputs.map (relabWire t s π2) := by
      intro r
      have hr := congrFun (congrArg Prod.fst heq) r
      dsimp only [enc] at hr
      have hr_pair := Prod.mk.inj hr
      set r1 := (π1.symm r).val
      set r2 := (π2.symm r).val
      have hr1 : r1 < (circOf y1).gates.length := by
        change r1 < (circOf y1).size; rw [(hcirc_spec y1).2.2.1]; exact (π1.symm r).isLt
      have hr2 : r2 < (circOf y2).gates.length := by
        change r2 < (circOf y2).size; rw [(hcirc_spec y2).2.2.1]; exact (π2.symm r).isLt
      have hm1 : gateAt (circOf y1) r1 ∈ (circOf y1).gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1, Option.getD_some]
        exact List.getElem_mem hr1
      have hm2 : gateAt (circOf y2) r2 ∈ (circOf y2).gates := by
        simp only [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr2, Option.getD_some]
        exact List.getElem_mem hr2
      obtain ⟨hop1, hlen1⟩ := (hcirc_spec y1).1 _ hm1
      obtain ⟨hop2, hlen2⟩ := (hcirc_spec y2).1 _ hm2
      refine ⟨encodeOp_inj hop1 hop2 hr_pair.1, encodeInputs_inj (by simp [hlen1]) (by simp [hlen2]) ?_ ?_ hr_pair.2⟩
      · intro w hw
        simp only [List.mem_map] at hw
        rcases hw with ⟨i0, hi0, rfl⟩
        have := (hcirc_spec y1).2.1 r1 hr1 i0 hi0
        exact relabWire_lt π1 (by omega)
      · intro w hw
        simp only [List.mem_map] at hw
        rcases hw with ⟨i0, hi0, rfl⟩
        have := (hcirc_spec y2).2.1 r2 hr2 i0 hi0
        exact relabWire_lt π2 (by omega)
    have houts : ∀ i : Fin 2,
        relabWire t s π1 (outOf y1 i).val = relabWire t s π2 (outOf y2 i).val := by
      intro i
      have hi := congrArg Fin.val (congrFun (congrArg Prod.snd heq) i)
      exact hi
    have hwire_match : ∀ (j : Fin k) (w1 : Nat), w1 < t + 2 + s →
        ((circOf y1).wires (raw j)).getD w1 false =
          ((circOf y2).wires (raw j)).getD (relabWire t s π2.symm (relabWire t s π1 w1)) false := by
      intro j w1
      induction w1 using Nat.strong_induction_on with
      | ind w1 ih =>
        intro hw1
        by_cases hlt : w1 < t + 2
        · have h1 : relabWire t s π1 w1 = w1 := by
            simp only [relabWire, dif_neg (by omega : ¬ (t + 2 ≤ w1 ∧ w1 < t + 2 + s))]
          have h2 : relabWire t s π2.symm w1 = w1 := by
            simp only [relabWire, dif_neg (by omega : ¬ (t + 2 ≤ w1 ∧ w1 < t + 2 + s))]
          rw [h1, h2]
          change (evalGates (circOf y1).gates (raw j)).getD w1 false =
            (evalGates (circOf y2).gates (raw j)).getD w1 false
          rw [evalGates_getD_prefix _ _ _ (by rw [hraw_len j]; exact hlt),
            evalGates_getD_prefix _ _ _ (by rw [hraw_len j]; exact hlt)]
        · set a1 : Fin s := ⟨w1 - (t + 2), by omega⟩
          set r : Fin s := π1 a1
          set a2 : Fin s := π2.symm r
          have hw1_eq : w1 = t + 2 + a1.val := by simp [a1]; omega
          have hr1_eq : π1.symm r = a1 := Equiv.symm_apply_apply π1 a1
          have hrel_eq : relabWire t s π2.symm (relabWire t s π1 w1) = t + 2 + a2.val := by
            have h1 : relabWire t s π1 w1 = t + 2 + r.val := by
              simp only [relabWire, r, a1]
              rw [dif_pos (by omega)]
            rw [h1]
            simp only [relabWire, a2]
            rw [dif_pos (by omega)]
            congr 2
            apply Fin.ext; simp
          rw [hrel_eq]
          have ha1_lt : a1.val < (circOf y1).gates.length := by
            change a1.val < (circOf y1).size; rw [(hcirc_spec y1).2.2.1]; exact a1.isLt
          have ha2_lt : a2.val < (circOf y2).gates.length := by
            change a2.val < (circOf y2).size; rw [(hcirc_spec y2).2.2.1]; exact a2.isLt
          have he1 := eval_gate_at_rb (x := raw j) (by rw [hraw_len j]; exact (hcirc_spec y1).2.1) ha1_lt
          have he2 := eval_gate_at_rb (x := raw j) (by rw [hraw_len j]; exact (hcirc_spec y2).2.1) ha2_lt
          rw [hraw_len j] at he1 he2
          rw [hw1_eq, he1, he2]
          obtain ⟨hop, hins⟩ := hgates r
          rw [hr1_eq] at hop hins
          change (gateAt (circOf y1) a1.val).op = (gateAt (circOf y2) a2.val).op at hop
          change (gateAt (circOf y1) a1.val).inputs.map (relabWire t s π1) =
            (gateAt (circOf y2) a2.val).inputs.map (relabWire t s π2) at hins
          rw [hop]
          congr 1
          have hinv_map : (gateAt (circOf y2) a2.val).inputs =
              (gateAt (circOf y1) a1.val).inputs.map (fun i0 => relabWire t s π2.symm (relabWire t s π1 i0)) := by
            have h1 := congrArg (List.map (relabWire t s π2.symm)) hins
            simp only [List.map_map] at h1
            have h2 : (gateAt (circOf y2) a2.val).inputs.map (relabWire t s π2.symm ∘ relabWire t s π2) =
                (gateAt (circOf y2) a2.val).inputs := by
              conv_rhs => rw [← List.map_id (gateAt (circOf y2) a2.val).inputs]
              apply List.map_congr_left
              intro i0 hi0
              have := (hcirc_spec y2).2.1 a2.val ha2_lt i0 hi0
              exact relabWire_inv π2 (by omega)
            rw [h2] at h1
            exact h1.symm
          rw [hinv_map, List.map_map]
          apply List.map_congr_left
          intro i0 hi0
          have hi0_lt : i0 < t + 2 + a1.val := (hcirc_spec y1).2.1 a1.val ha1_lt i0 hi0
          exact ih i0 (by omega) (by omega)
    have hy_eq : y1 = y2 := by
      apply Subtype.ext
      ext i j
      have h1 := hout_spec y1 i j
      have h2 := hout_spec y2 i j
      have hm := hwire_match j (outOf y1 i).val (outOf y1 i).isLt
      rw [houts i, relabWire_inv π2 (outOf y2 i).isLt] at hm
      rw [hm, h2] at h1
      have hiff : y1.1 i j = 1 ↔ y2.1 i j = 1 := by
        simpa [decide_eq_decide] using h1.symm
      rcases zmod2_eq_zero_or_one (y1.1 i j) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (y2.1 i j) with hb | hb <;>
        simp_all
    subst hy_eq
    have hπ_eq : π1 = π2 := by
      ext a
      by_contra hne
      have hsym_ne : a ≠ π2.symm (π1 a) := by
        intro h
        apply hne
        have := congrArg π2 h
        exact congrArg Fin.val (by simpa using this.symm)
      obtain ⟨j, hj⟩ := hdistinct y1 a (π2.symm (π1 a)) hsym_ne
      have hm := hwire_match j (t + 2 + a.val) (by omega)
      have hrel : relabWire t s π2.symm (relabWire t s π1 (t + 2 + a.val)) = t + 2 + (π2.symm (π1 a)).val := by
        have h1 : relabWire t s π1 (t + 2 + a.val) = t + 2 + (π1 a).val := by
          simp only [relabWire]
          rw [dif_pos (by omega)]
          congr 2; apply Fin.ext; simp
        rw [h1]
        simp only [relabWire]
        rw [dif_pos (by omega)]
        congr 2; apply Fin.ext; simp
      rw [hrel] at hm
      exact hj hm
    rw [hπ_eq]
  have hcard_le := Fintype.card_le_of_injective enc henc_inj
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_perm, Fintype.card_fin,
    Desc, Fintype.card_fun, card_GateDesc] at hcard_le
  have h1 : t + 2 + s + 1 = t + 3 + s := by omega
  rw [h1, mul_comm] at hcard_le
  exact hcard_le

lemma card_accepts_le {k t : Nat} (ht : 500 ≤ t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) :
    let V := Fin 2 → Fin k → ZMod 2
    let raw := fun j : Fin k => List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true]
    let accepts := fun y : V => ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
        ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
          (C.wires (raw j)).getD (out i).val false = decide (y i j = 1)
    (Finset.univ.filter accepts).card ≤ 2 ^ (3 * k / 2) := by
  classical
  intro V raw accepts
  set M := 3 * k / (2 * t)
  let hasSize := fun (y : V) (m : Nat) =>
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size = m ∧
      ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
        (C.wires (raw j)).getD (out i).val false = decide (y i j = 1)
  let layer : Nat → Finset V := fun s =>
    Finset.univ.filter (fun y : V => hasSize y s ∧ ∀ m < s, ¬ hasSize y m)
  have hcov : Finset.univ.filter accepts ⊆ (Finset.range (M + 1)).biUnion layer := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hex : ∃ m : Nat, hasSize y m := by
      rcases hy with ⟨C, h1, h2, _, out, h4⟩
      exact ⟨C.size, C, h1, h2, rfl, out, h4⟩
    set s := Nat.find hex
    have hs_spec : hasSize y s := Nat.find_spec hex
    have hs_min : ∀ m < s, ¬ hasSize y m := fun m hm => Nat.find_min hex hm
    have hs_le : s ≤ M := by
      rcases hy with ⟨C, h1, h2, h3, out, h4⟩
      exact le_trans (Nat.find_min' hex ⟨C, h1, h2, rfl, out, h4⟩) h3
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_spec, hs_min⟩⟩
  have hcard_sum : (Finset.univ.filter accepts).card ≤ ∑ s ∈ Finset.range (M + 1), (layer s).card :=
    le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have ht5_lt_k : t ^ 5 < k := lt_of_le_of_lt (pow_five_le_pow_two_sub t (by omega)) hk1
  have ht_pows : 500 * t ^ 4 ≤ t ^ 5 ∧ 500 * t ^ 3 ≤ t ^ 4 ∧ 500 * t ^ 2 ≤ t ^ 3 ∧ 500 * t ≤ t ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show t ^ 5 = t * t ^ 4 by ring]; exact Nat.mul_le_mul_right _ ht
    · rw [show t ^ 4 = t * t ^ 3 by ring]; exact Nat.mul_le_mul_right _ ht
    · rw [show t ^ 3 = t * t ^ 2 by ring]; exact Nat.mul_le_mul_right _ ht
    · rw [show t ^ 2 = t * t by ring]; exact Nat.mul_le_mul_right _ ht
  have hM_le_k : M ≤ k :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right k (by omega))
  have hM_lt_k : M < k := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * t)]
    have hpos : 0 < k := by
      have : 0 < 2 ^ (t - 1) := Nat.pow_pos (by omega)
      omega
    have hlt : 3 * k < (2 * t) * k := Nat.mul_lt_mul_of_pos_right (by omega) hpos
    rw [Nat.mul_comm (2 * t) k] at hlt
    exact hlt
  have hM_ge : 10 * t ≤ M := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : 10 * t * (2 * t) = 20 * t ^ 2 := by ring
    have h2 : 20 * t ^ 2 ≤ t ^ 5 := by omega
    omega
  have hlayer_bound : ∀ s ∈ Finset.range (M + 1), (M + 1) * (layer s).card ≤ 2 ^ (3 * k / 2) := by
    intro s hs
    have hsM : s ≤ M := by simp only [Finset.mem_range] at hs; omega
    have hcard_s := card_min_size_le k t s
    change s.factorial * (layer s).card ≤ (3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2 at hcard_s
    have hfac_ge : 1 ≤ s.factorial := Nat.factorial_pos s
    by_cases hsmall : s ≤ t + 3
    · have hls_le : (layer s).card ≤ (3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2 := by
        have h1 : 1 * (layer s).card ≤ s.factorial * (layer s).card := Nat.mul_le_mul_right _ hfac_ge
        omega
      have hbase_le : 3 * (t + 3 + s) ^ 2 ≤ 2 ^ t := by
        have h1a : t + 3 + s ≤ 3 * t := by omega
        have h1b : (t + 3 + s) ^ 2 ≤ 9 * t ^ 2 := by
          calc
            (t + 3 + s) ^ 2 ≤ (3 * t) ^ 2 := Nat.pow_le_pow_left h1a 2
            _ = 9 * t ^ 2 := by ring
        have h1 : 3 * (t + 3 + s) ^ 2 ≤ t ^ 5 := by omega
        have h3 : t ^ 5 ≤ 2 ^ (t - 1) := pow_five_le_pow_two_sub t (by omega)
        have h4 : 2 ^ (t - 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hout_le : (t + 2 + s) ^ 2 ≤ 2 ^ t := by
        have : (t + 2 + s) ^ 2 ≤ (t + 3 + s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hM1_le : M + 1 ≤ 2 ^ t := by omega
      have hpow_le : (M + 1) * ((3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2) ≤ 2 ^ (t * (t + 5)) := by
        have h1 : (3 * (t + 3 + s) ^ 2) ^ s ≤ (2 ^ t) ^ (t + 3) :=
          le_trans (Nat.pow_le_pow_left hbase_le s) (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hsmall)
        calc
          (M + 1) * ((3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2)
            ≤ 2 ^ t * ((2 ^ t) ^ (t + 3) * 2 ^ t) :=
              Nat.mul_le_mul hM1_le (Nat.mul_le_mul h1 hout_le)
          _ = (2 ^ t) ^ (t + 5) := by ring
          _ = 2 ^ (t * (t + 5)) := by rw [← pow_mul]
      have hexp_le : t * (t + 5) ≤ 3 * k / 2 := by
        have h1 : t * (t + 5) = t ^ 2 + 5 * t := by ring
        omega
      exact le_trans (Nat.mul_le_mul_left _ hls_le) (le_trans hpow_le (Nat.pow_le_pow_right (by omega) hexp_le))
    · have hs_gt : t + 3 < s := by omega
      have h2s : t + 3 + s ≤ 2 * s := by omega
      have hmul3 : s ^ s * (layer s).card ≤ (36 * s ^ 2) ^ s * (2 * s) ^ 2 := by
        have h1 : s ^ s * (layer s).card ≤ 3 ^ s * (s.factorial * (layer s).card) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (pow_self_le_three_pow_mul_fac s)
        have h2 : 3 ^ s * ((3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2) ≤
            (36 * s ^ 2) ^ s * (2 * s) ^ 2 := by
          have hsq : (t + 3 + s) ^ 2 ≤ 4 * s ^ 2 := by
            calc
              (t + 3 + s) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left h2s 2
              _ = 4 * s ^ 2 := by ring
          have hbase : 3 * (3 * (t + 3 + s) ^ 2) ≤ 36 * s ^ 2 := by omega
          have hout : (t + 2 + s) ^ 2 ≤ (2 * s) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hmp : 3 ^ s * (3 * (t + 3 + s) ^ 2) ^ s = (3 * (3 * (t + 3 + s) ^ 2)) ^ s :=
            (mul_pow 3 (3 * (t + 3 + s) ^ 2) s).symm
          calc
            3 ^ s * ((3 * (t + 3 + s) ^ 2) ^ s * (t + 2 + s) ^ 2)
              = (3 * (3 * (t + 3 + s) ^ 2)) ^ s * (t + 2 + s) ^ 2 := by rw [← mul_assoc, hmp]
            _ ≤ (36 * s ^ 2) ^ s * (2 * s) ^ 2 := Nat.mul_le_mul (Nat.pow_le_pow_left hbase s) hout
        exact le_trans h1 (le_trans (Nat.mul_le_mul_left _ hcard_s) h2)
      have hss_eq : (36 * s ^ 2) ^ s = s ^ s * (36 * s) ^ s := by
        have : 36 * s ^ 2 = s * (36 * s) := by ring
        rw [this, mul_pow]
      rw [hss_eq, mul_assoc] at hmul3
      have hls_le : (layer s).card ≤ (36 * s) ^ s * (2 * s) ^ 2 :=
        Nat.le_of_mul_le_mul_left hmul3 (Nat.pow_pos (by omega))
      have h36s : 36 * s ≤ 2 ^ (t - 1) := by
        have h1 : 36 * s * (2 * t) ≤ 108 * k := by
          have hsm : s * (2 * t) ≤ 3 * k :=
            le_trans (Nat.mul_le_mul_right (2 * t) hsM) (Nat.div_mul_le_self (3 * k) (2 * t))
          have : 36 * s * (2 * t) = 36 * (s * (2 * t)) := by ring
          omega
        have h2 : 108 * k ≤ 2 ^ (t - 1) * (2 * t) := by
          have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by
            have ht1 : t = (t - 1) + 1 := by omega
            conv_lhs => rw [ht1, pow_succ, mul_comm]
          have h108 : 108 * 2 ≤ 2 * t := by omega
          calc
            108 * k ≤ 108 * 2 ^ t := Nat.mul_le_mul_left 108 hk2
            _ = (108 * 2) * 2 ^ (t - 1) := by rw [h2t]; ring
            _ ≤ (2 * t) * 2 ^ (t - 1) := Nat.mul_le_mul_right _ h108
            _ = 2 ^ (t - 1) * (2 * t) := by ring
        exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (by omega)
      have hpoly : (M + 1) * (2 * s) ^ 2 ≤ 2 ^ (3 * t + 3) := by
        have h1 : (M + 1) * (2 * s) ^ 2 ≤ 8 * k ^ 3 := by
          have hs_k : s ≤ k := le_trans hsM hM_le_k
          have hM1 : M + 1 ≤ 2 * k := by omega
          have hsq : (2 * s) ^ 2 ≤ 4 * k ^ 2 := by
            calc
              (2 * s) ^ 2 ≤ (2 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              _ = 4 * k ^ 2 := by ring
          calc
            (M + 1) * (2 * s) ^ 2 ≤ (2 * k) * (4 * k ^ 2) := Nat.mul_le_mul hM1 hsq
            _ = 8 * k ^ 3 := by ring
        have h2 : 8 * k ^ 3 ≤ 2 ^ (3 * t + 3) := by
          calc
            8 * k ^ 3 ≤ 8 * (2 ^ t) ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hk2 3)
            _ = 2 ^ 3 * 2 ^ (3 * t) := by rw [← pow_mul]; ring
            _ = 2 ^ (3 * t + 3) := by rw [← pow_add, Nat.add_comm]
        exact le_trans h1 h2
      have hmul_pow : (M + 1) * (layer s).card ≤ 2 ^ ((t - 1) * s + (3 * t + 3)) := by
        calc
          (M + 1) * (layer s).card
            ≤ (M + 1) * ((36 * s) ^ s * (2 * s) ^ 2) := Nat.mul_le_mul_left _ hls_le
          _ = (36 * s) ^ s * ((M + 1) * (2 * s) ^ 2) := by ring
          _ ≤ (2 ^ (t - 1)) ^ s * 2 ^ (3 * t + 3) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h36s s) hpoly
          _ = 2 ^ ((t - 1) * s + (3 * t + 3)) := by rw [← pow_mul, ← pow_add]
      have hexp_le : (t - 1) * s + (3 * t + 3) ≤ 3 * k / 2 := by
        have hts : t * s ≤ 3 * k / 2 := by
          have h1 : s * (2 * t) ≤ 3 * k :=
            le_trans (Nat.mul_le_mul_right (2 * t) hsM) (Nat.div_mul_le_self (3 * k) (2 * t))
          have h2 : s * (2 * t) = 2 * (t * s) := by ring
          omega
        by_cases hhalf : s ≤ M / 2
        · have h1 : (t - 1) * s ≤ t * (M / 2) :=
            le_trans (Nat.mul_le_mul_right s (Nat.sub_le _ _)) (Nat.mul_le_mul_left t hhalf)
          have h2 : 4 * (t * (M / 2)) ≤ 3 * k := by
            have ha1 : 2 * (M / 2) ≤ M := Nat.mul_div_le M 2
            have ha2 : M * (2 * t) ≤ 3 * k := Nat.div_mul_le_self (3 * k) (2 * t)
            calc
              4 * (t * (M / 2)) = (2 * (M / 2)) * (2 * t) := by ring
              _ ≤ M * (2 * t) := Nat.mul_le_mul_right _ ha1
              _ ≤ 3 * k := ha2
          have h3 : 4 * (3 * t + 3) ≤ k := by omega
          omega
        · have h1 : 3 * t + 3 ≤ s := by omega
          have h2 : (t - 1) * s + s = t * s := by
            have : (t - 1 + 1) * s = t * s := by rw [Nat.sub_add_cancel (by omega)]
            linarith only [this]
          omega
      exact le_trans hmul_pow (Nat.pow_le_pow_right (by omega) hexp_le)
  have htot : (M + 1) * (Finset.univ.filter accepts).card ≤ (M + 1) * 2 ^ (3 * k / 2) := by
    calc
      (M + 1) * (Finset.univ.filter accepts).card
        ≤ (M + 1) * ∑ s ∈ Finset.range (M + 1), (layer s).card := Nat.mul_le_mul_left _ hcard_sum
      _ = ∑ s ∈ Finset.range (M + 1), (M + 1) * (layer s).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _ ∈ Finset.range (M + 1), 2 ^ (3 * k / 2) := Finset.sum_le_sum hlayer_bound
      _ = (M + 1) * 2 ^ (3 * k / 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_left htot (by omega)

def matToLin2 {k D : Nat} (M : Fin 2 × Fin k → Fin D → ZMod 2) :
    (Fin 2 → Fin k → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) where
  toFun v r := ∑ p : Fin 2 × Fin k, v p.1 p.2 * M p r
  map_add' u v := by
    ext r; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext r; simp [mul_assoc, Finset.mul_sum]

lemma card_matToLin2_ker {k D : Nat} (hk : 1 ≤ k) (v : Fin 2 → Fin k → ZMod 2) (hv : v ≠ 0) :
    (Finset.univ.filter (fun M : Fin 2 × Fin k → Fin D → ZMod 2 => matToLin2 M v = 0)).card =
      2 ^ ((2 * k - 1) * D) := by
  classical
  have hex : ∃ p0 : Fin 2 × Fin k, v p0.1 p0.2 ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hv
    ext i j
    exact hall (i, j)
  obtain ⟨p0, hp0_ne⟩ := hex
  have hp0_one : v p0.1 p0.2 = 1 := by
    rcases zmod2_eq_zero_or_one (v p0.1 p0.2) with h0 | h1
    · exact False.elim (hp0_ne h0)
    · exact h1
  let rest := Finset.univ.erase p0
  have hrest_card : rest.card = 2 * k - 1 := by
    simp [rest, Finset.card_erase_of_mem (Finset.mem_univ p0), Fintype.card_prod, Fintype.card_fin]
  let e : { M : Fin 2 × Fin k → Fin D → ZMod 2 // matToLin2 M v = 0 } ≃
      ({ p : Fin 2 × Fin k // p ∈ rest } → Fin D → ZMod 2) :=
    { toFun := fun M p => M.1 p.1
      invFun := fun f =>
        ⟨fun p r => if h : p = p0 then
            ∑ q ∈ rest.attach, v q.1.1 q.1.2 * f q r
          else
            f ⟨p, Finset.mem_erase.mpr ⟨h, Finset.mem_univ p⟩⟩ r, by
          ext r
          simp only [matToLin2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
          have h1 : v p0.1 p0.2 * (if h : p0 = p0 then ∑ q ∈ rest.attach, v q.1.1 q.1.2 * f q r
              else f ⟨p0, Finset.mem_erase.mpr ⟨h, Finset.mem_univ p0⟩⟩ r) =
              ∑ q ∈ rest.attach, v q.1.1 q.1.2 * f q r := by
            simp [hp0_one]
          have h2 : ∑ x ∈ Finset.univ.erase p0,
              v x.1 x.2 * (if h : x = p0 then ∑ q ∈ rest.attach, v q.1.1 q.1.2 * f q r
                else f ⟨x, Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩⟩ r) =
              ∑ q ∈ rest.attach, v q.1.1 q.1.2 * f q r := by
            rw [← Finset.sum_attach (s := rest)]
            apply Finset.sum_congr rfl
            intro q _
            have hne : q.1 ≠ p0 := (Finset.mem_erase.mp q.2).1
            simp [hne]
          rw [h1, h2]
          exact CharTwo.add_self_eq_zero _⟩
      left_inv := fun ⟨M, hM⟩ => by
        apply Subtype.ext
        ext p r
        by_cases hp : p = p0
        · rw [hp]
          simp only [dite_true]
          have h0 := congrFun hM r
          simp only [matToLin2, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0), hp0_one, one_mul] at h0
          have hsub : M p0 r = - ∑ x ∈ rest, v x.1 x.2 * M x r := eq_neg_of_add_eq_zero_left h0
          rw [hsub, CharTwo.neg_eq, ← Finset.sum_attach (s := rest)]
        · simp [hp]
      right_inv := fun f => by
        ext ⟨p, hp⟩ r
        have hne : p ≠ p0 := (Finset.mem_erase.mp hp).1
        simp [hne] }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ZMod.card 2, ← pow_mul, hrest_card]
  congr 1; ring

def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

lemma boolToZ2_decide (x : ZMod 2) : boolToZ2 (decide (x = 1)) = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

lemma decide_boolToZ2 (b : Bool) : decide (boolToZ2 b = 1) = b := by
  cases b <;> rfl

lemma gateOp_mod2_nil : GateOp.eval (GateOp.mod 2) [] = true := rfl

lemma gateOp_mod2_one (x : ZMod 2) :
    GateOp.eval (GateOp.mod 2) [decide (x = 1)] = decide (x + 1 = 1) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

lemma gateOp_mod2_two (x y : ZMod 2) :
    GateOp.eval (GateOp.mod 2) [decide (x = 1), decide (y = 1)] = decide (x + y + 1 = 1) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> rfl

lemma gateOp_not_one (x : ZMod 2) :
    GateOp.eval GateOp.not [decide (x = 1)] = decide (x + 1 = 1) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

lemma gateOp_and_two (x y : ZMod 2) :
    GateOp.eval GateOp.and [decide (x = 1), decide (y = 1)] = (decide (x = 1) && decide (y = 1)) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> rfl

lemma gateOp_or_two (x y : ZMod 2) :
    GateOp.eval GateOp.or [decide (x = 1), decide (y = 1)] = (decide (x = 1) || decide (y = 1)) := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> rfl

lemma gateOp_not_mod2_two (b1 b2 : Bool) :
    GateOp.eval GateOp.not [GateOp.eval (GateOp.mod 2) [b1, b2]] =
      decide (boolToZ2 b1 + boolToZ2 b2 = 1) := by
  cases b1 <;> cases b2 <;> rfl

lemma zmod2_add_eq_one_iff_ne (x y : ZMod 2) : x + y = 1 ↔ x ≠ y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl <;> decide

def isLegalGate (g : Gate) : Prop :=
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length = 2) ∨
    (g.op = GateOp.mod 2 ∧ g.inputs.length ≤ 2) ∨
    (g.op = GateOp.not ∧ g.inputs.length = 1)

def isAO (g : Gate) : Bool :=
  match g.op with
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

lemma countP_and_or_eq (gs : List Gate) (inst : ∀ p : Prop, Decidable p) :
    gs.countP (fun g => @decide (g.op = GateOp.and ∨ g.op = GateOp.or) (inst _)) =
      gs.countP isAO := by
  apply List.countP_congr
  intro g _
  simp only [decide_eq_true_eq]
  cases h : g.op <;> simp [isAO, h]

lemma orChainAux_gates (B acc : Nat) (ws : List Nat) :
    ∀ g ∈ (orChainAux B acc ws).1, g.op = GateOp.or ∧ g.inputs.length = 2 := by
  induction ws generalizing B acc with
  | nil => simp [orChainAux]
  | cons w rest ih =>
    intro g hg
    simp only [orChainAux, List.mem_cons] at hg
    rcases hg with rfl | hrest
    · simp
    · exact ih (B + 1) B g hrest

lemma legal_circuit_affine_flat {k : Nat} (z : Fin 2 → Fin k → ZMod 2)
    (gs : List Gate) (hrb : ReadsBackFrom (2 * k) gs)
    (hleg : ∀ g ∈ gs, isLegalGate g) :
    let V := Fin 2 → Fin k → ZMod 2
    let input := fun y : V =>
      List.ofFn (fun j : Fin k => decide (y 0 j = 1)) ++
      List.ofFn (fun j : Fin k => decide (y 1 j = 1))
    ∃ (eqs : List (V →ₗ[ZMod 2] ZMod 2))
      (aff : Fin (2 * k + gs.length) → (V →ₗ[ZMod 2] ZMod 2) × ZMod 2),
      eqs.length ≤ gs.countP isAO ∧
      ∀ y : V, (∀ f ∈ eqs, f y = f z) →
        ∀ w : Fin (2 * k + gs.length),
          (evalGates gs (input y)).getD w.val false = decide ((aff w).1 y + (aff w).2 = 1) := by
  intro V input
  have hinput_len : ∀ y : V, (input y).length = 2 * k := fun y => by
    simp only [input, List.length_append, List.length_ofFn]; omega
  induction gs using List.reverseRecOn with
  | nil =>
    let coordLin : Fin 2 → Fin k → (V →ₗ[ZMod 2] ZMod 2) := fun i j =>
      { toFun := fun y => y i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let aff0 : Fin (2 * k + ([] : List Gate).length) → (V →ₗ[ZMod 2] ZMod 2) × ZMod 2 := fun w =>
      if hw : w.val < k then (coordLin 0 ⟨w.val, hw⟩, 0)
      else (coordLin 1 ⟨w.val - k, by have := w.isLt; simp only [List.length_nil, add_zero] at this; omega⟩, 0)
    refine ⟨[], aff0, by simp, ?_⟩
    intro y _ w
    have hw_lt : w.val < 2 * k := by have := w.isLt; simpa using this
    simp only [evalGates, List.foldl_nil, aff0]
    by_cases hwk : w.val < k
    · simp only [hwk, dite_true, coordLin, LinearMap.coe_mk, AddHom.coe_mk, add_zero, input,
        List.getD_eq_getElem?_getD]
      have hlen0 : w.val < (List.ofFn (fun j : Fin k => decide (y 0 j = 1))).length := by simp [hwk]
      rw [List.getElem?_append_left hlen0, List.getElem?_eq_getElem hlen0, Option.getD_some,
        List.getElem_ofFn]
    · simp only [hwk, dite_false, coordLin, LinearMap.coe_mk, AddHom.coe_mk, add_zero, input,
        List.getD_eq_getElem?_getD]
      have hge0 : (List.ofFn (fun j : Fin k => decide (y 0 j = 1))).length ≤ w.val := by
        simp; omega
      have hlen1 : w.val - k < (List.ofFn (fun j : Fin k => decide (y 1 j = 1))).length := by
        simp; omega
      rw [List.getElem?_append_right hge0]
      simp only [List.length_ofFn]
      rw [List.getElem?_eq_getElem hlen1, Option.getD_some, List.getElem_ofFn]
  | append_singleton xs g ih =>
    have hrb_xs : ReadsBackFrom (2 * k) xs := by
      intro j hj i hi
      have hj' : j < (xs ++ [g]).length := by simp; omega
      have hget : (xs ++ [g]).getD j (Gate.mk GateOp.or []) = xs.getD j (Gate.mk GateOp.or []) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      have := hrb j hj' i
      rw [hget] at this
      exact this hi
    have hg_rb : ∀ i ∈ g.inputs, i < 2 * k + xs.length := by
      intro i hi
      have hj' : xs.length < (xs ++ [g]).length := by simp
      have hget : (xs ++ [g]).getD xs.length (Gate.mk GateOp.or []) = g := by
        simp [List.getD_eq_getElem?_getD]
      have := hrb xs.length hj' i
      rw [hget] at this
      exact this hi
    have hleg_xs : ∀ g0 ∈ xs, isLegalGate g0 := fun g0 hg0 => hleg g0 (List.mem_append_left _ hg0)
    have hg_leg : isLegalGate g := hleg g (List.mem_append_right _ (List.mem_singleton_self g))
    obtain ⟨eqs, aff, heqs_len, haff⟩ := ih hrb_xs hleg_xs
    have hstep : ∀ (eqs_add : List (V →ₗ[ZMod 2] ZMod 2))
        (ℓg : V →ₗ[ZMod 2] ZMod 2) (cg : ZMod 2),
        eqs_add.length ≤ (if isAO g then 1 else 0) →
        (∀ y : V, (∀ f ∈ eqs, f y = f z) → (∀ f ∈ eqs_add, f y = f z) →
          g.op.eval (g.inputs.map fun i => (evalGates xs (input y)).getD i false) =
            decide (ℓg y + cg = 1)) →
        ∃ (eqs' : List (V →ₗ[ZMod 2] ZMod 2))
          (aff' : Fin (2 * k + (xs ++ [g]).length) → (V →ₗ[ZMod 2] ZMod 2) × ZMod 2),
          eqs'.length ≤ (xs ++ [g]).countP isAO ∧
          ∀ y : V, (∀ f ∈ eqs', f y = f z) →
            ∀ w : Fin (2 * k + (xs ++ [g]).length),
              (evalGates (xs ++ [g]) (input y)).getD w.val false =
                decide ((aff' w).1 y + (aff' w).2 = 1) := by
      intro eqs_add ℓg cg hlen_add hgeval
      let aff' : Fin (2 * k + (xs ++ [g]).length) → (V →ₗ[ZMod 2] ZMod 2) × ZMod 2 := fun w =>
        if hw : w.val < 2 * k + xs.length then aff ⟨w.val, hw⟩ else (ℓg, cg)
      refine ⟨eqs ++ eqs_add, aff', ?_, ?_⟩
      · rw [List.length_append, List.countP_append, List.countP_cons, List.countP_nil]
        split_ifs at hlen_add ⊢ <;> omega
      · intro y hy_all w
        have hy_xs : ∀ f ∈ eqs, f y = f z := fun f hf => hy_all f (List.mem_append_left _ hf)
        have hy_add : ∀ f ∈ eqs_add, f y = f z := fun f hf => hy_all f (List.mem_append_right _ hf)
        rw [evalGates_append]
        have hlen_xs : (evalGates xs (input y)).length = 2 * k + xs.length := by
          rw [evalGates_length, hinput_len y]
        by_cases hw : w.val < 2 * k + xs.length
        · rw [evalGates_getD_prefix _ _ _ (by rw [hlen_xs]; exact hw)]
          simp only [aff', dif_pos hw]
          exact haff y hy_xs ⟨w.val, hw⟩
        · have hw_eq : w.val = 2 * k + xs.length := by
            have := w.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          simp only [aff', dif_neg hw]
          rw [hw_eq, ← hlen_xs, evalGates_singleton_last]
          exact hgeval y hy_xs hy_add
    rcases hg_leg with (⟨hop_ao, hlen2⟩ | ⟨hop_mod, hlen_le2⟩ | ⟨hop_not, hlen1⟩)
    · rcases List.length_eq_two.mp hlen2 with ⟨i1, i2, hins⟩
      have hi1 : i1 < 2 * k + xs.length := hg_rb i1 (by rw [hins]; exact List.mem_cons_self ..)
      have hi2 : i2 < 2 * k + xs.length :=
        hg_rb i2 (by rw [hins]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      set p1 := aff ⟨i1, hi1⟩
      set p2 := aff ⟨i2, hi2⟩
      have hEval1 : ∀ y : V, (∀ f ∈ eqs, f y = f z) →
          (evalGates xs (input y)).getD i1 false = decide (p1.1 y + p1.2 = 1) :=
        fun y hy => haff y hy ⟨i1, hi1⟩
      have hEval2 : ∀ y : V, (∀ f ∈ eqs, f y = f z) →
          (evalGates xs (input y)).getD i2 false = decide (p2.1 y + p2.2 = 1) :=
        fun y hy => haff y hy ⟨i2, hi2⟩
      rcases hop_ao with hop_and | hop_or
      · have hisAO : isAO g = true := by simp [isAO, hop_and]
        by_cases hv1 : p1.1 z + p1.2 = 0
        · apply hstep [p1.1] 0 0 (by simp [hisAO])
          intro y hy hadd
          have hp1y : p1.1 y = p1.1 z := hadd p1.1 (List.mem_singleton_self _)
          rw [hop_and, hins]
          simp only [List.map_cons, List.map_nil, hEval1 y hy, hEval2 y hy, gateOp_and_two]
          rw [hp1y, hv1]
          rfl
        · by_cases hv2 : p2.1 z + p2.2 = 0
          · apply hstep [p2.1] 0 0 (by simp [hisAO])
            intro y hy hadd
            have hp2y : p2.1 y = p2.1 z := hadd p2.1 (List.mem_singleton_self _)
            rw [hop_and, hins]
            simp only [List.map_cons, List.map_nil, hEval1 y hy, hEval2 y hy, gateOp_and_two]
            rw [hp2y, hv2]
            simp
          · have hv1_one : p1.1 z + p1.2 = 1 := by
              rcases zmod2_eq_zero_or_one (p1.1 z + p1.2) with h0 | h1
              · exact False.elim (hv1 h0)
              · exact h1
            apply hstep [p1.1] p2.1 p2.2 (by simp [hisAO])
            intro y hy hadd
            have hp1y : p1.1 y = p1.1 z := hadd p1.1 (List.mem_singleton_self _)
            rw [hop_and, hins]
            simp only [List.map_cons, List.map_nil, hEval1 y hy, hEval2 y hy, gateOp_and_two]
            rw [hp1y, hv1_one]
            simp
      · have hisAO : isAO g = true := by simp [isAO, hop_or]
        by_cases hv1 : p1.1 z + p1.2 = 1
        · apply hstep [p1.1] 0 1 (by simp [hisAO])
          intro y hy hadd
          have hp1y : p1.1 y = p1.1 z := hadd p1.1 (List.mem_singleton_self _)
          rw [hop_or, hins]
          simp only [List.map_cons, List.map_nil, hEval1 y hy, hEval2 y hy, gateOp_or_two]
          rw [hp1y, hv1]
          rfl
        · by_cases hv2 : p2.1 z + p2.2 = 1
          · apply hstep [p2.1] 0 1 (by simp [hisAO])
            intro y hy hadd
            have hp2y : p2.1 y = p2.1 z := hadd p2.1 (List.mem_singleton_self _)
            rw [hop_or, hins]
            simp only [List.map_cons, List.map_nil, hEval1 y hy, hEval2 y hy, gateOp_or_two]
            rw [hp2y, hv2]
            simp
          · have hv1_zero : p1.1 z + p1.2 = 0 := by
              rcases zmod2_eq_zero_or_one (p1.1 z + p1.2) with h0 | h1
              · exact h0
              · exact False.elim (hv1 h1)
            apply hstep [p1.1] p2.1 p2.2 (by simp [hisAO])
            intro y hy hadd
            have hp1y : p1.1 y = p1.1 z := hadd p1.1 (List.mem_singleton_self _)
            rw [hop_or, hins]
            simp only [List.map_cons, List.map_nil, hEval1 y hy, hEval2 y hy, gateOp_or_two]
            rw [hp1y, hv1_zero]
            simp
    · match hins : g.inputs with
      | [] =>
        apply hstep [] 0 1 (by simp)
        intro y _ _
        rw [hop_mod, hins]
        rfl
      | [i1] =>
        have hi1 : i1 < 2 * k + xs.length := hg_rb i1 (by rw [hins]; exact List.mem_cons_self ..)
        let p1 := aff ⟨i1, hi1⟩
        apply hstep [] p1.1 (p1.2 + 1) (by simp)
        intro y hy _
        rw [hop_mod, hins]
        simp only [List.map_cons, List.map_nil, haff y hy ⟨i1, hi1⟩, gateOp_mod2_one, add_assoc]
        rfl
      | [i1, i2] =>
        have hi1 : i1 < 2 * k + xs.length := hg_rb i1 (by rw [hins]; exact List.mem_cons_self ..)
        have hi2 : i2 < 2 * k + xs.length :=
          hg_rb i2 (by rw [hins]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        let p1 := aff ⟨i1, hi1⟩
        let p2 := aff ⟨i2, hi2⟩
        apply hstep [] (p1.1 + p2.1) (p1.2 + p2.2 + 1) (by simp)
        intro y hy _
        rw [hop_mod, hins]
        simp only [List.map_cons, List.map_nil, haff y hy ⟨i1, hi1⟩, haff y hy ⟨i2, hi2⟩,
          gateOp_mod2_two, LinearMap.add_apply]
        congr 1
        dsimp only [p1, p2]
        ring
      | _ :: _ :: _ :: _ =>
        rw [hins] at hlen_le2
        simp at hlen_le2
    · rcases List.length_eq_one_iff.mp hlen1 with ⟨i1, hins⟩
      have hi1 : i1 < 2 * k + xs.length := hg_rb i1 (by rw [hins]; exact List.mem_cons_self ..)
      let p1 := aff ⟨i1, hi1⟩
      apply hstep [] p1.1 (p1.2 + 1) (by simp)
      intro y hy _
      rw [hop_not, hins]
      simp only [List.map_cons, List.map_nil, haff y hy ⟨i1, hi1⟩, gateOp_not_one, add_assoc]
      rfl

lemma part1_and_or_lower {a k t h : Nat} (ha : 3 ≤ a) (ht : 1000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (A : (Fin 2 → Fin k → ZMod 2) →ₗ[ZMod 2] (Fin h → ZMod 2))
    (z : Fin 2 → Fin k → ZMod 2) (T : Circuit)
    (hTrb : ReadsBack (2 * k) T) (hTout : T.output < 2 * k + T.size)
    (hTleg : ∀ g ∈ T.gates, isLegalGate g)
    (hTz : T.eval (List.ofFn (fun j : Fin k => decide (z 0 j = 1)) ++
      List.ofFn (fun j : Fin k => decide (z 1 j = 1))) = false)
    (hTsound : ∀ y : Fin 2 → Fin k → ZMod 2, A y = A z →
      (∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
        ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
          (C.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (out i).val false =
            decide (y i j = 1)) →
      T.eval (List.ofFn (fun j : Fin k => decide (y 0 j = 1)) ++
        List.ofFn (fun j : Fin k => decide (y 1 j = 1))) = true) :
    3 * k < 2 * (h + T.gates.countP isAO + 1) + k / a := by
  by_contra hnot
  have hle : 2 * (h + T.gates.countP isAO + 1) + k / a ≤ 3 * k := by omega
  obtain ⟨eqs, aff, heqs_len, haff⟩ := legal_circuit_affine_flat z T.gates hTrb hTleg
  let outIdx : Fin (2 * k + T.gates.length) := ⟨T.output, hTout⟩
  let eqs' := eqs ++ [(aff outIdx).1]
  have heqs'_len : eqs'.length = eqs.length + 1 := by simp [eqs']
  have hh' : 2 * (h + eqs'.length) + k / a ≤ 3 * k := by omega
  let A' : (Fin 2 → Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (h + eqs'.length) → ZMod 2) :=
    { toFun := fun y r =>
        if hr : r.val < h then A y ⟨r.val, hr⟩
        else (eqs'[r.val - h]'(by have := r.isLt; omega)) y
      map_add' := fun u v => by ext r; dsimp; split_ifs <;> simp
      map_smul' := fun c u => by ext r; dsimp; split_ifs <;> simp }
  obtain ⟨y, hacc, hA'y⟩ := part1_parity_compiler ha ht hk1 hk2 hh' A' z
  have hAy : A y = A z := by
    ext r
    have hr := congrFun hA'y ⟨r.val, by have := r.isLt; omega⟩
    simp only [A', LinearMap.coe_mk, AddHom.coe_mk, dif_pos r.isLt] at hr
    exact hr
  have hy_eqs : ∀ f ∈ eqs, f y = f z := by
    intro f hf
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf
    have hr := congrFun hA'y ⟨h + idx, by rw [heqs'_len]; omega⟩
    have hnot_lt : ¬ (h + idx < h) := by omega
    simp only [A', LinearMap.coe_mk, AddHom.coe_mk, dif_neg hnot_lt] at hr
    have hsub : h + idx - h = idx := by omega
    have hget' : eqs'[h + idx - h]'(by rw [heqs'_len]; omega) = eqs[idx]'hidx := by
      simp only [eqs', hsub, List.getElem_append_left hidx]
    rw [hget'] at hr
    exact hr
  have hy_out : (aff outIdx).1 y = (aff outIdx).1 z := by
    have hr := congrFun hA'y ⟨h + eqs.length, by rw [heqs'_len]; omega⟩
    have hnot_lt : ¬ (h + eqs.length < h) := by omega
    simp only [A', LinearMap.coe_mk, AddHom.coe_mk, dif_neg hnot_lt] at hr
    have hget' : eqs'[h + eqs.length - h]'(by rw [heqs'_len]; omega) = (aff outIdx).1 := by
      have hsub : h + eqs.length - h = eqs.length := by omega
      simp only [eqs', hsub, List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
    rw [hget'] at hr
    exact hr
  have hTy_eq : T.eval (List.ofFn (fun j : Fin k => decide (y 0 j = 1)) ++
      List.ofFn (fun j : Fin k => decide (y 1 j = 1))) = false := by
    change (evalGates T.gates _).getD T.output false = false
    rw [haff y hy_eqs outIdx, hy_out, ← haff z (fun _ _ => rfl) outIdx]
    exact hTz
  have hTy_true := hTsound y hAy hacc
  rw [hTy_eq] at hTy_true
  cases hTy_true

def constFalse (B : Nat) : List Gate × Nat :=
  ([Gate.mk (GateOp.mod 2) [], Gate.mk GateOp.not [B]], B + 1)

lemma constFalse_spec (B : Nat) :
    let res := constFalse B
    res.1.length = 2 ∧
    res.2 < B + res.1.length ∧
    (∀ g ∈ res.1, isLegalGate g ∧ isAO g = false) ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B →
      (evalGates res.1 base).getD res.2 false = false := by
  refine ⟨rfl, by simp [constFalse], ?_, ?_, ?_⟩
  · intro g hg
    simp only [constFalse, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> simp [isLegalGate, isAO]
  · intro j hj i hi
    simp only [constFalse, List.length_cons, List.length_nil] at hj
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · simp [constFalse] at hi
    · simp only [constFalse, List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hi
      omega
  · intro base hblen
    have hsplit : (constFalse B).1 = [Gate.mk (GateOp.mod 2) []] ++ [Gate.mk GateOp.not [B]] := rfl
    rw [hsplit, evalGates_append]
    have hlen1 : (evalGates [Gate.mk (GateOp.mod 2) []] base).length = B + 1 := by
      rw [evalGates_length, hblen]; rfl
    change (evalGates [Gate.mk GateOp.not [B]] (evalGates [Gate.mk (GateOp.mod 2) []] base)).getD (B + 1) false = false
    rw [← hlen1, evalGates_singleton_last]
    have hvalB : (evalGates [Gate.mk (GateOp.mod 2) []] base).getD B false = true := by
      rw [← hblen, evalGates_singleton_last]; rfl
    dsimp only [GateOp.eval, List.map]
    rw [hvalB]
    rfl

def xorChainAux (B acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: rest =>
      let gs1 := [Gate.mk (GateOp.mod 2) [acc, w], Gate.mk GateOp.not [B]]
      let res := xorChainAux (B + 2) (B + 1) rest
      (gs1 ++ res.1, res.2)

lemma xorChainAux_spec (B acc : Nat) (ws : List Nat) (hacc : acc < B) (hws : ∀ w ∈ ws, w < B) :
    let res := xorChainAux B acc ws
    res.2 < B + res.1.length ∧
    (∀ g ∈ res.1, isLegalGate g ∧ isAO g = false) ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B →
      (evalGates res.1 base).getD res.2 false =
        decide (boolToZ2 (base.getD acc false) + (ws.map (fun w => boolToZ2 (base.getD w false))).sum = 1) := by
  induction ws generalizing B acc with
  | nil =>
    refine ⟨by simpa [xorChainAux] using hacc, by simp [xorChainAux], ReadsBackFrom_nil B, ?_⟩
    intro base _
    simp only [xorChainAux, evalGates, List.foldl_nil, List.map_nil, List.sum_nil, add_zero,
      decide_boolToZ2]
  | cons w rest ih =>
    have hw : w < B := hws w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u < B + 2 := fun u hu => by
      have := hws u (List.mem_cons_of_mem w hu); omega
    obtain ⟨hout, hleg, hrb, heval⟩ := ih (B + 2) (B + 1) (by omega) hrest
    let gs1 := [Gate.mk (GateOp.mod 2) [acc, w], Gate.mk GateOp.not [B]]
    have hgs1_leg : ∀ g ∈ gs1, isLegalGate g ∧ isAO g = false := by
      intro g hg
      simp only [gs1, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp [isLegalGate, isAO]
    have hgs1_rb : ReadsBackFrom B gs1 := by
      intro j hj i hi
      simp only [gs1, List.length_cons, List.length_nil] at hj
      have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp only [gs1, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> omega
      · simp only [gs1, List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hi
        omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [xorChainAux, List.length_append, List.length_cons, List.length_nil]; omega
    · intro g hg
      simp only [xorChainAux, List.mem_append] at hg
      rcases hg with h1 | h2
      · exact hgs1_leg g h1
      · exact hleg g h2
    · simp only [xorChainAux]
      exact ReadsBackFrom_append hgs1_rb (by simpa [gs1] using hrb)
    · intro base hblen
      simp only [xorChainAux]
      rw [evalGates_append]
      have hlen2 : (evalGates gs1 base).length = B + 2 := by
        rw [evalGates_length, hblen]; rfl
      rw [heval _ hlen2]
      have hgs1_split : gs1 = [Gate.mk (GateOp.mod 2) [acc, w]] ++ [Gate.mk GateOp.not [B]] := rfl
      have hB1_val : (evalGates gs1 base).getD (B + 1) false =
          decide (boolToZ2 (base.getD acc false) + boolToZ2 (base.getD w false) = 1) := by
        rw [hgs1_split, evalGates_append]
        have hlen1 : (evalGates [Gate.mk (GateOp.mod 2) [acc, w]] base).length = B + 1 := by
          rw [evalGates_length, hblen]; rfl
        rw [← hlen1, evalGates_singleton_last]
        have hB_val : (evalGates [Gate.mk (GateOp.mod 2) [acc, w]] base).getD B false =
            GateOp.eval (GateOp.mod 2) [base.getD acc false, base.getD w false] := by
          rw [← hblen, evalGates_singleton_last]
          rfl
        dsimp only [GateOp.eval, List.map]
        rw [hB_val]
        exact gateOp_not_mod2_two (base.getD acc false) (base.getD w false)
      have hmap_eq : rest.map (fun u => boolToZ2 ((evalGates gs1 base).getD u false)) =
          rest.map (fun u => boolToZ2 (base.getD u false)) := by
        apply List.map_congr_left
        intro u hu
        have huB : u < base.length := by rw [hblen]; exact hws u (List.mem_cons_of_mem w hu)
        rw [evalGates_getD_prefix gs1 base u huB]
      rw [hB1_val, boolToZ2_decide, hmap_eq]
      simp only [List.map_cons, List.sum_cons, add_assoc]

def parityWire (B : Nat) (ws : List Nat) (flip : Bool) : List Gate × Nat :=
  let c0 := constFalse B
  let B1 := B + c0.1.length
  let c1 := xorChainAux B1 c0.2 ws
  let B2 := B1 + c1.1.length
  if flip then (c0.1 ++ c1.1 ++ [Gate.mk GateOp.not [c1.2]], B2)
  else (c0.1 ++ c1.1, c1.2)

lemma parityWire_spec (B : Nat) (ws : List Nat) (flip : Bool) (hws : ∀ w ∈ ws, w < B) :
    let res := parityWire B ws flip
    res.2 < B + res.1.length ∧
    (∀ g ∈ res.1, isLegalGate g ∧ isAO g = false) ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B →
      (evalGates res.1 base).getD res.2 false =
        decide ((ws.map (fun w => boolToZ2 (base.getD w false))).sum + boolToZ2 flip = 1) := by
  obtain ⟨h0len, h0out, h0leg, h0rb, h0eval⟩ := constFalse_spec B
  let c0 := constFalse B
  let B1 := B + c0.1.length
  have hws1 : ∀ w ∈ ws, w < B1 := fun w hw => Nat.lt_of_lt_of_le (hws w hw) (Nat.le_add_right _ _)
  obtain ⟨h1out, h1leg, h1rb, h1eval⟩ := xorChainAux_spec B1 c0.2 ws h0out hws1
  let c1 := xorChainAux B1 c0.2 ws
  let B2 := B1 + c1.1.length
  have h01_leg : ∀ g ∈ c0.1 ++ c1.1, isLegalGate g ∧ isAO g = false := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact h0leg g h
    · exact h1leg g h
  have h01_rb : ReadsBackFrom B (c0.1 ++ c1.1) := ReadsBackFrom_append h0rb h1rb
  have h01_eval : ∀ base : List Bool, base.length = B →
      (evalGates (c0.1 ++ c1.1) base).getD c1.2 false =
        decide ((ws.map (fun w => boolToZ2 (base.getD w false))).sum = 1) := by
    intro base hblen
    rw [evalGates_append]
    have hlen1 : (evalGates c0.1 base).length = B1 := by rw [evalGates_length, hblen]
    rw [h1eval _ hlen1, h0eval base hblen]
    have hmap : ws.map (fun w => boolToZ2 ((evalGates c0.1 base).getD w false)) =
        ws.map (fun w => boolToZ2 (base.getD w false)) := by
      apply List.map_congr_left
      intro w hw
      rw [evalGates_getD_prefix c0.1 base w (by rw [hblen]; exact hws w hw)]
    rw [hmap]
    simp [boolToZ2]
  cases flip with
  | false =>
    refine ⟨?_, by simpa [parityWire] using h01_leg, by simpa [parityWire] using h01_rb, ?_⟩
    · change c1.2 < B + (c0.1 ++ c1.1).length
      rw [List.length_append]
      dsimp only [B1, c0, c1] at h1out ⊢
      omega
    · intro base hblen
      simp only [parityWire, Bool.false_eq_true, ↓reduceIte, boolToZ2, add_zero]
      exact h01_eval base hblen
  | true =>
    have hnot_rb : ReadsBackFrom B2 [Gate.mk GateOp.not [c1.2]] :=
      ReadsBackFrom_singleton (by intro i hi; simp at hi; subst hi; exact h1out)
    refine ⟨by simp only [parityWire, ↓reduceIte, List.length_append, List.length_singleton]; omega,
      ?_, ?_, ?_⟩
    · intro g hg
      simp only [parityWire, ↓reduceIte, List.mem_append, List.mem_singleton] at hg
      rcases hg with (h1 | h2) | rfl
      · exact h0leg g h1
      · exact h1leg g h2
      · simp [isLegalGate, isAO]
    · simp only [parityWire, ↓reduceIte]
      exact ReadsBackFrom_append h01_rb (by simpa [B2, B1, List.length_append, Nat.add_assoc] using hnot_rb)
    · intro base hblen
      change (evalGates (c0.1 ++ c1.1 ++ [Gate.mk GateOp.not [c1.2]]) base).getD B2 false = _
      rw [evalGates_append]
      have hlen2 : (evalGates (c0.1 ++ c1.1) base).length = B2 := by
        rw [evalGates_length, hblen, List.length_append, ← Nat.add_assoc]
      rw [← hlen2, evalGates_singleton_last]
      dsimp only [GateOp.eval, List.map]
      rw [h01_eval base hblen]
      exact gateOp_not_one _

def mapParityWires {α : Type*} (B : Nat) (f : α → List Nat × Bool) : List α → List Gate × List Nat
  | [] => ([], [])
  | x :: xs =>
      let c := parityWire B (f x).1 (f x).2
      let rest := mapParityWires (B + c.1.length) f xs
      (c.1 ++ rest.1, c.2 :: rest.2)

lemma mapParityWires_spec {α : Type*} (B : Nat) (f : α → List Nat × Bool) (xs : List α)
    (hws : ∀ x ∈ xs, ∀ w ∈ (f x).1, w < B) :
    let res := mapParityWires B f xs
    res.2.length = xs.length ∧
    (∀ w ∈ res.2, w < B + res.1.length) ∧
    (∀ g ∈ res.1, isLegalGate g ∧ isAO g = false) ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → ∀ r (hr : r < xs.length),
      (evalGates res.1 base).getD (res.2.getD r 0) false =
        decide (((f (xs[r]'hr)).1.map (fun w => boolToZ2 (base.getD w false))).sum +
          boolToZ2 (f (xs[r]'hr)).2 = 1) := by
  induction xs generalizing B with
  | nil =>
    refine ⟨rfl, by simp [mapParityWires], by simp [mapParityWires], ReadsBackFrom_nil B, ?_⟩
    intro _ _ r hr; simp at hr
  | cons x rest ih =>
    have hx : ∀ w ∈ (f x).1, w < B := hws x (List.mem_cons_self ..)
    obtain ⟨hcout, hcleg, hcrb, hceval⟩ := parityWire_spec B (f x).1 (f x).2 hx
    let c := parityWire B (f x).1 (f x).2
    have hrest : ∀ y ∈ rest, ∀ w ∈ (f y).1, w < B + c.1.length := fun y hy w hw =>
      Nat.lt_of_lt_of_le (hws y (List.mem_cons_of_mem x hy) w hw) (Nat.le_add_right _ _)
    obtain ⟨hrwlen, hrwlt, hrleg, hrrb, hreval⟩ := ih (B + c.1.length) hrest
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (c.2 :: (mapParityWires (B + c.1.length) f rest).2).length = (x :: rest).length
      simp only [List.length_cons, hrwlen]
    · intro w hw
      change w ∈ c.2 :: (mapParityWires (B + c.1.length) f rest).2 at hw
      change w < B + (c.1 ++ (mapParityWires (B + c.1.length) f rest).1).length
      simp only [List.mem_cons, List.length_append] at hw ⊢
      rcases hw with rfl | hwr
      · dsimp only [c] at hcout ⊢; omega
      · have := hrwlt w hwr; dsimp only [c] at this ⊢; omega
    · intro g hg
      simp only [mapParityWires, List.mem_append] at hg
      rcases hg with h1 | h2
      · exact hcleg g h1
      · exact hrleg g h2
    · simp only [mapParityWires]
      exact ReadsBackFrom_append hcrb hrrb
    · intro base hblen r hr
      simp only [mapParityWires]
      rw [evalGates_append]
      have hlen1 : (evalGates c.1 base).length = B + c.1.length := by rw [evalGates_length, hblen]
      cases r with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [evalGates_getD_prefix _ _ _ (by rw [hlen1]; exact hcout)]
        exact hceval base hblen
      | succ r' =>
        simp only [List.length_cons] at hr
        have hr' : r' < rest.length := by omega
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        rw [hreval _ hlen1 r' hr']
        have hmap : (f (rest[r']'hr')).1.map (fun w => boolToZ2 ((evalGates c.1 base).getD w false)) =
            (f (rest[r']'hr')).1.map (fun w => boolToZ2 (base.getD w false)) := by
          apply List.map_congr_left
          intro w hw
          have hwB : w < base.length := by
            rw [hblen]
            exact hws _ (List.mem_cons_of_mem x (List.getElem_mem hr')) w hw
          rw [evalGates_getD_prefix c.1 base w hwB]
        rw [hmap]

lemma sum_filter_finRange {k : Nat} (g c : Fin k → ZMod 2) :
    (((List.finRange k).filter (fun j => decide (c j = 1))).map g).sum =
      ∑ j : Fin k, g j * c j := by
  have hnd : ((List.finRange k).filter (fun j => decide (c j = 1))).Nodup :=
    (List.nodup_finRange k).filter _
  rw [← List.sum_toFinset _ hnd]
  have hfs : ((List.finRange k).filter (fun j => decide (c j = 1))).toFinset =
      Finset.univ.filter (fun j : Fin k => c j = 1) := by
    ext j; simp [List.mem_toFinset]
  rw [hfs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rcases zmod2_eq_zero_or_one (c j) with h0 | h1
  · simp [h0]
  · simp [h1]

lemma part2_reject_circuit {a k t : Nat} (ha : 3 ≤ a) (ht : 500 ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (z : Fin 2 → Fin k → ZMod 2)
    (hz : ¬ (∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
      ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
        (C.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (out i).val false =
          decide (z i j = 1))) :
    let V := Fin 2 → Fin k → ZMod 2
    let accepts := fun y : V => ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
        ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
          (C.wires (List.ofFn (fun r : Fin t => j.val.testBit r.val) ++ [false, true])).getD (out i).val false =
            decide (y i j = 1)
    let input := fun y : V =>
      List.ofFn (fun j : Fin k => decide (y 0 j = 1)) ++
      List.ofFn (fun j : Fin k => decide (y 1 j = 1))
    ∃ T : Circuit,
      ReadsBack (2 * k) T ∧ T.output < 2 * k + T.size ∧ (∀ g ∈ T.gates, isLegalGate g) ∧
      T.eval (input z) = false ∧ (∀ y : V, accepts y → T.eval (input y) = true) ∧
      T.gates.countP isAO ≤ (3 * k + 1) / 2 + k / a := by
  intro V accepts input
  have hk_pos : 1 ≤ k := by
    have : 1 ≤ 2 ^ (t - 1) := Nat.pow_pos (by omega)
    omega
  set D := (3 * k + 1) / 2 + k / a + 1
  have hD_pos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  set Acc := Finset.univ.filter accepts
  have hE_le : Acc.card ≤ 2 ^ (3 * k / 2) := card_accepts_le ht hk1 hk2
  set Mat := Fin 2 × Fin k → Fin D → ZMod 2
  let coll : Finset Mat :=
    Finset.univ.filter (fun M : Mat => ∃ y ∈ Acc, matToLin2 M y = matToLin2 M z)
  have hcoll_le : coll.card ≤ Acc.card * 2 ^ ((2 * k - 1) * D) := by
    have hsub : coll ⊆ Acc.biUnion (fun y =>
        Finset.univ.filter (fun M : Mat => matToLin2 M (y - z) = 0)) := by
      intro M hM
      simp only [coll, Finset.mem_filter, Finset.mem_univ, true_and] at hM
      rcases hM with ⟨y, hy, heq⟩
      refine Finset.mem_biUnion.mpr ⟨y, hy, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_sub, heq, sub_self]
    calc
      coll.card
        ≤ (Acc.biUnion (fun y => Finset.univ.filter (fun M : Mat => matToLin2 M (y - z) = 0))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Acc, (Finset.univ.filter (fun M : Mat => matToLin2 M (y - z) = 0)).card :=
          Finset.card_biUnion_le
      _ = ∑ _ ∈ Acc, 2 ^ ((2 * k - 1) * D) := by
          apply Finset.sum_congr rfl
          intro y hy
          have hne : y - z ≠ 0 := by
            intro h0
            have hyz : y = z := sub_eq_zero.mp h0
            rw [hyz] at hy
            exact hz (Finset.mem_filter.mp hy).2
          exact card_matToLin2_ker hk_pos (y - z) hne
      _ = Acc.card * 2 ^ ((2 * k - 1) * D) := by rw [Finset.sum_const, smul_eq_mul]
  have hMat_card : Fintype.card Mat = 2 ^ (2 * k * D) := by
    simp only [Mat, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card 2, ← pow_mul]
    congr 1; ring
  have hcoll_lt : coll.card < Fintype.card Mat := by
    rw [hMat_card]
    have hexp_lt : 3 * k / 2 + (2 * k - 1) * D < 2 * k * D := by
      have hsub : (2 * k - 1) * D + D = 2 * k * D := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left D (by omega))]
      have hltD : 3 * k / 2 < D := by
        have h1 : 3 * k / 2 ≤ (3 * k + 1) / 2 := Nat.div_le_div_right (Nat.le_succ (3 * k))
        exact Nat.lt_succ_of_le (le_trans h1 (Nat.le_add_right _ (k / a)))
      rw [← hsub, Nat.add_comm ((2 * k - 1) * D) D]
      exact Nat.add_lt_add_right hltD ((2 * k - 1) * D)
    calc
      coll.card ≤ Acc.card * 2 ^ ((2 * k - 1) * D) := hcoll_le
      _ ≤ 2 ^ (3 * k / 2) * 2 ^ ((2 * k - 1) * D) := Nat.mul_le_mul_right _ hE_le
      _ = 2 ^ (3 * k / 2 + (2 * k - 1) * D) := (pow_add 2 _ _).symm
      _ < 2 ^ (2 * k * D) := Nat.pow_lt_pow_right (by omega) hexp_lt
  have hne : (Finset.univ \ coll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset Mat) ⊆ coll := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨M, hM_mem⟩ := hne
  have hM_sep : ∀ y : V, accepts y → matToLin2 M y ≠ matToLin2 M z := by
    intro y hy heq
    have hnot : M ∉ coll := (Finset.mem_sdiff.mp hM_mem).2
    apply hnot
    simp only [coll, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, heq⟩
  let ws0 : Fin D → List Nat := fun r =>
    ((List.finRange k).filter (fun j => decide (M (0, j) r = 1))).map (fun j => j.val)
  let ws1 : Fin D → List Nat := fun r =>
    ((List.finRange k).filter (fun j => decide (M (1, j) r = 1))).map (fun j => k + j.val)
  let f : Fin D → List Nat × Bool := fun r =>
    (ws0 r ++ ws1 r, decide (matToLin2 M z r = 1))
  have hf_lt : ∀ r ∈ List.finRange D, ∀ w ∈ (f r).1, w < 2 * k := by
    intro r _ w hw
    simp only [f, ws0, ws1, List.mem_append, List.mem_map, List.mem_filter] at hw
    rcases hw with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩ <;> omega
  obtain ⟨h1wlen, h1wlt, h1leg, h1rb, h1eval⟩ := mapParityWires_spec (2 * k) f (List.finRange D) hf_lt
  set res1 := mapParityWires (2 * k) f (List.finRange D)
  have h1wlen_D : res1.2.length = D := by simpa using h1wlen
  cases hws_eq : res1.2 with
  | nil =>
    rw [hws_eq] at h1wlen_D; simp at h1wlen_D
  | cons u0 urest =>
    have hurest_len : urest.length = D - 1 := by
      rw [hws_eq] at h1wlen_D; simp only [List.length_cons] at h1wlen_D; omega
    have hu0_lt : u0 < 2 * k + res1.1.length := h1wlt u0 (by rw [hws_eq]; exact List.mem_cons_self ..)
    have hurest_lt : ∀ u ∈ urest, u < 2 * k + res1.1.length := fun u hu =>
      h1wlt u (by rw [hws_eq]; exact List.mem_cons_of_mem _ hu)
    obtain ⟨h2len, h2out, _, h2rb, h2eval⟩ :=
      orChainAux_spec (2 * k + res1.1.length) u0 urest hu0_lt hurest_lt
    set res2 := orChainAux (2 * k + res1.1.length) u0 urest
    let T : Circuit := ⟨res1.1 ++ res2.1, res2.2⟩
    have hT_rb : ReadsBack (2 * k) T := ReadsBackFrom_append h1rb h2rb
    have hT_out : T.output < 2 * k + T.size := by
      change res2.2 < 2 * k + (res1.1 ++ res2.1).length
      rw [List.length_append]; omega
    have hT_leg : ∀ g ∈ T.gates, isLegalGate g := by
      intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact (h1leg g h1).1
      · obtain ⟨hop, hlen⟩ := orChainAux_gates _ _ _ g h2
        exact Or.inl ⟨Or.inr hop, hlen⟩
    have hT_cost : T.gates.countP isAO ≤ (3 * k + 1) / 2 + k / a := by
      change (res1.1 ++ res2.1).countP isAO ≤ (3 * k + 1) / 2 + k / a
      rw [List.countP_append]
      have hc1 : res1.1.countP isAO = 0 := by
        rw [List.countP_eq_zero]
        intro g hg
        simp [(h1leg g hg).2]
      have hc2 : res2.1.countP isAO ≤ res2.1.length := List.countP_le_length
      rw [hc1, zero_add]
      omega
    have hinput_len : ∀ y : V, (input y).length = 2 * k := fun y => by
      simp only [input, List.length_append, List.length_ofFn]; omega
    have hinput_get0 : ∀ (y : V) (j : Fin k), (input y).getD j.val false = decide (y 0 j = 1) := by
      intro y j
      simp only [input, List.getD_eq_getElem?_getD]
      have hj : j.val < (List.ofFn (fun j : Fin k => decide (y 0 j = 1))).length := by simp
      rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_ofFn]
    have hinput_get1 : ∀ (y : V) (j : Fin k), (input y).getD (k + j.val) false = decide (y 1 j = 1) := by
      intro y j
      simp only [input, List.getD_eq_getElem?_getD]
      have hge : (List.ofFn (fun j : Fin k => decide (y 0 j = 1))).length ≤ k + j.val := by simp
      have hj : k + j.val - k < (List.ofFn (fun j : Fin k => decide (y 1 j = 1))).length := by
        simp [Nat.add_sub_cancel_left]
      rw [List.getElem?_append_right hge]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left]
      rw [List.getElem?_eq_getElem (by simp), Option.getD_some, List.getElem_ofFn]
    have hf_eval : ∀ (y : V) (r : Fin D),
        ((f r).1.map (fun w => boolToZ2 ((input y).getD w false))).sum = matToLin2 M y r := by
      intro y r
      simp only [f, ws0, ws1, List.map_append, List.sum_append, List.map_map]
      have hsum0 : (((List.finRange k).filter (fun j => decide (M (0, j) r = 1))).map
          ((fun w => boolToZ2 ((input y).getD w false)) ∘ fun j : Fin k => j.val)).sum =
          ∑ j : Fin k, y 0 j * M (0, j) r := by
        have hcongr : ((List.finRange k).filter (fun j => decide (M (0, j) r = 1))).map
            ((fun w => boolToZ2 ((input y).getD w false)) ∘ fun j : Fin k => j.val) =
            ((List.finRange k).filter (fun j => decide (M (0, j) r = 1))).map (fun j : Fin k => y 0 j) := by
          apply List.map_congr_left
          intro j _
          simp only [Function.comp_apply, hinput_get0 y j, boolToZ2_decide]
        rw [hcongr]
        exact sum_filter_finRange (fun j => y 0 j) (fun j => M (0, j) r)
      have hsum1 : (((List.finRange k).filter (fun j => decide (M (1, j) r = 1))).map
          ((fun w => boolToZ2 ((input y).getD w false)) ∘ fun j : Fin k => k + j.val)).sum =
          ∑ j : Fin k, y 1 j * M (1, j) r := by
        have hcongr : ((List.finRange k).filter (fun j => decide (M (1, j) r = 1))).map
            ((fun w => boolToZ2 ((input y).getD w false)) ∘ fun j : Fin k => k + j.val) =
            ((List.finRange k).filter (fun j => decide (M (1, j) r = 1))).map (fun j : Fin k => y 1 j) := by
          apply List.map_congr_left
          intro j _
          simp only [Function.comp_apply, hinput_get1 y j, boolToZ2_decide]
        rw [hcongr]
        exact sum_filter_finRange (fun j => y 1 j) (fun j => M (1, j) r)
      rw [hsum0, hsum1]
      simp only [matToLin2, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Fin.sum_univ_two]
    have hT_eval : ∀ y : V, T.eval (input y) = decide (matToLin2 M y ≠ matToLin2 M z) := by
      intro y
      change (evalGates (res1.1 ++ res2.1) (input y)).getD res2.2 false = _
      rw [evalGates_append]
      have hlen1 : (evalGates res1.1 (input y)).length = 2 * k + res1.1.length := by
        rw [evalGates_length, hinput_len y]
      rw [h2eval _ hlen1]
      have hbit : ∀ r : Fin D,
          (evalGates res1.1 (input y)).getD (res1.2.getD r.val 0) false =
            decide (matToLin2 M y r ≠ matToLin2 M z r) := by
        intro r
        have hfr : r.val < (List.finRange D).length := by simp
        rw [h1eval (input y) (hinput_len y) r.val hfr]
        have hgetr : (List.finRange D)[r.val]'hfr = r := by simp
        rw [hgetr, hf_eval y r]
        dsimp only [f]
        rw [boolToZ2_decide]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, zmod2_add_eq_one_iff_ne]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
      constructor
      · intro h
        have hex_w : ∃ w ∈ res1.2, (evalGates res1.1 (input y)).getD w false = true := by
          rw [hws_eq]
          rcases h with h0 | ⟨w, hw, hwt⟩
          · exact ⟨u0, List.mem_cons_self .., h0⟩
          · exact ⟨w, List.mem_cons_of_mem _ hw, hwt⟩
        rcases hex_w with ⟨w, hw, hwt⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
        have hidxD : idx < D := by rw [← h1wlen_D]; exact hidx
        have hget : res1.2.getD idx 0 = res1.2[idx]'hidx := by
          simp [List.getD_eq_getElem?_getD, hidx]
        rw [← hget, hbit ⟨idx, hidxD⟩, decide_eq_true_eq] at hwt
        intro heq
        exact hwt (congrFun heq ⟨idx, hidxD⟩)
      · intro hne_vec
        have hex_r : ∃ r : Fin D, matToLin2 M y r ≠ matToLin2 M z r := by
          by_contra hall
          push_neg at hall
          exact hne_vec (funext hall)
        rcases hex_r with ⟨r, hr_ne⟩
        have hr_true : (evalGates res1.1 (input y)).getD (res1.2.getD r.val 0) false = true := by
          rw [hbit r, decide_eq_true_eq]; exact hr_ne
        have hr_lt : r.val < res1.2.length := by rw [h1wlen_D]; exact r.isLt
        have hmem : res1.2.getD r.val 0 ∈ u0 :: urest := by
          rw [← hws_eq]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some]
          exact List.getElem_mem hr_lt
        rcases List.mem_cons.mp hmem with h0 | hr'
        · left; rw [← h0]; exact hr_true
        · right; exact ⟨res1.2.getD r.val 0, hr', hr_true⟩
    refine ⟨T, hT_rb, hT_out, hT_leg, ?_, ?_, hT_cost⟩
    · rw [hT_eval z]; simp
    · intro y hy; rw [hT_eval y, decide_eq_true_eq]; exact hM_sep y hy

end PEqualNP.Outside.L_lib_1890_aux

theorem PEqualNP.Outside.L_lib_1890 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ a : Nat, 3 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let V := Fin 2 → Fin k → ZMod 2
  let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false,true]
  let accepts := fun y : V => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C ∧
    C.size ≤ 3*k/(2*t) ∧ ∃ out : Fin 2 → Fin (t+2+C.size), ∀ i j,
      (C.wires (raw j)).getD (out i).val false = decide (y i j = 1)
  let input := fun y : V => List.ofFn (fun j => decide (y 0 j = 1)) ++
    List.ofFn (fun j => decide (y 1 j = 1))
  let legal := fun T : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (2*k) T ∧ T.output < 2*k+T.size ∧
    ∀ g ∈ T.gates, ((g.op = .and ∨ g.op = .or) ∧ g.inputs.length = 2) ∨
      (g.op = .mod 2 ∧ g.inputs.length ≤ 2) ∨ (g.op = .not ∧ g.inputs.length = 1)
  let cost := fun T : PEqualNP.CircuitLowerBounds.Circuit =>
    T.gates.countP (fun g => decide (g.op = .and ∨ g.op = .or))
  (∀ (h : Nat) (A : V →ₗ[ZMod 2] (Fin h → ZMod 2)) (z : V)
      (T : PEqualNP.CircuitLowerBounds.Circuit), legal T → T.eval (input z) = false →
    (∀ y, A y = A z → accepts y → T.eval (input y) = true) →
    3*k < 2*(h+cost T+1)+k/a) ∧
  ∀ z : V, ¬ accepts z → ∃ T : PEqualNP.CircuitLowerBounds.Circuit, legal T ∧
    T.eval (input z) = false ∧ (∀ y, accepts y → T.eval (input y) = true) ∧
    cost T ≤ (3*k+1)/2+k/a := by
  intro a ha
  refine ⟨2 ^ (1000000 * a * a), ?_⟩
  intro k t hk hk1 hk2 V raw accepts input legal cost
  have ht_ge : 1000000 * a * a ≤ t := by
    by_contra hlt
    have h1 : t < 1000000 * a * a := by omega
    have h2 : 2 ^ t < 2 ^ (1000000 * a * a) := Nat.pow_lt_pow_right (by omega) h1
    omega
  have ht500 : 500 ≤ t := by nlinarith only [ha, ht_ge]
  constructor
  · intro h A z T hTleg hTz hTsound
    have hcost : cost T = T.gates.countP PEqualNP.Outside.L_lib_1890_aux.isAO :=
      PEqualNP.Outside.L_lib_1890_aux.countP_and_or_eq T.gates Classical.propDecidable
    rw [hcost]
    refine PEqualNP.Outside.L_lib_1890_aux.part1_and_or_lower ha ht_ge hk1 hk2 A z T
      hTleg.1 hTleg.2.1 hTleg.2.2 ?_ ?_
    · dsimp only [input] at hTz
      convert hTz
    · intro y hAy hacc
      have h1 := hTsound y hAy (by dsimp only [accepts, raw]; convert hacc)
      dsimp only [input] at h1
      convert h1
  · intro z hz
    obtain ⟨T, h1, h2, h3, h4, h5, h6⟩ :=
      PEqualNP.Outside.L_lib_1890_aux.part2_reject_circuit ha ht500 hk1 hk2 z
        (by intro h; apply hz; dsimp only [accepts, raw]; convert h)
    have hcost : cost T = T.gates.countP PEqualNP.Outside.L_lib_1890_aux.isAO :=
      PEqualNP.Outside.L_lib_1890_aux.countP_and_or_eq T.gates Classical.propDecidable
    refine ⟨T, ⟨h1, h2, h3⟩, ?_, ?_, by rw [hcost]; exact h6⟩
    · dsimp only [input]
      convert h4
    · intro y hy
      have h1 := h5 y (by dsimp only [accepts, raw] at hy; convert hy)
      dsimp only [input]
      convert h1
