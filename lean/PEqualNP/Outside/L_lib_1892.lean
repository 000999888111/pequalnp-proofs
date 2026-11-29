import PEqualNP.Defs
import Mathlib.Data.Nat.Dist

namespace PEqualNP.Outside.L_lib_1892_aux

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


def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

def z2ToBool (x : ZMod 2) : Bool := decide (x = 1)

lemma boolToZ2_z2ToBool (x : ZMod 2) : boolToZ2 (z2ToBool x) = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> rfl

lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> rfl

def toName {k : Nat} (x : Fin k → ZMod 2) : Fin k → Bool := fun j => z2ToBool (x j)

def fromName {k : Nat} (y : Fin k → Bool) : Fin k → ZMod 2 := fun j => boolToZ2 (y j)

lemma toName_fromName {k : Nat} (y : Fin k → Bool) : toName (fromName y) = y := by
  funext j; exact z2ToBool_boolToZ2 (y j)

lemma fromName_toName {k : Nat} (x : Fin k → ZMod 2) : fromName (toName x) = x := by
  funext j; exact boolToZ2_z2ToBool (x j)

lemma toName_inj {k : Nat} : Function.Injective (@toName k) := by
  intro x1 x2 h
  rw [← fromName_toName x1, ← fromName_toName x2, h]

lemma z2vec_add_self {k : Nat} (x : Fin k → ZMod 2) : x + x = 0 := by
  ext j; exact CharTwo.add_self_eq_zero (x j)

lemma submod_add_self {k : Nat} {H : Submodule (ZMod 2) (Fin k → ZMod 2)} (x : ↥H) : x + x = 0 := by
  apply Subtype.ext; exact z2vec_add_self x.1

lemma lin_add_self {k : Nat} {H : Submodule (ZMod 2) (Fin k → ZMod 2)} (β : ↥H →ₗ[ZMod 2] ZMod 2) :
    β + β = 0 := by
  ext x; exact CharTwo.add_self_eq_zero (β x)

lemma bool_lit_sign (b : Bool) (vi xi : ZMod 2) :
    ((if b then z2ToBool (vi + xi) else !(z2ToBool (vi + xi))) = true →
      (if xi = 0 then (1 : ℚ) else -1) = (if b = z2ToBool vi then 1 else -1)) ∧
    ((if b then z2ToBool (vi + xi) else !(z2ToBool (vi + xi))) = false →
      (if xi = 0 then (1 : ℚ) else -1) = -(if b = z2ToBool vi then 1 else -1)) := by
  rcases zmod2_eq_zero_or_one vi with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one xi with rfl | rfl <;>
    cases b <;> decide

lemma formula_bilin_ind {k : Nat} (H' : Submodule (ZMod 2) (Fin k → ZMod 2))
    [Fintype ↥H'] (v : Fin k → ZMod 2) (Γ : ↥H' → ↥H' → ℚ)
    (hΓ_symm : ∀ x y, Γ x y = Γ y x)
    (hOpSq_lit : ∀ (i : Fin k) (b : Bool) (f : ↥H' → ℚ),
      4 * ∑ x ∈ Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = true),
        (∑ y ∈ Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = false),
          Γ x y * f y) ^ 2 ≤
        1 * ∑ y ∈ Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = false),
          f y ^ 2) :
    ∀ F : DMFormula k, ∀ u f : ↥H' → ℚ,
      4 * (∑ x ∈ Finset.univ.filter (fun x : ↥H' => F.eval (toName (v + x.1)) = true),
        ∑ y ∈ Finset.univ.filter (fun x : ↥H' => F.eval (toName (v + x.1)) = false),
          u x * Γ x y * f y) ^ 2 ≤
      (F.leaves : ℚ) *
        (∑ x ∈ Finset.univ.filter (fun x : ↥H' => F.eval (toName (v + x.1)) = true), u x ^ 2) *
        (∑ y ∈ Finset.univ.filter (fun x : ↥H' => F.eval (toName (v + x.1)) = false), f y ^ 2) := by
  let Bilin : Finset ↥H' → Finset ↥H' → ℚ → Prop := fun A B L =>
    ∀ u f : ↥H' → ℚ, 4 * (∑ x ∈ A, ∑ y ∈ B, u x * Γ x y * f y) ^ 2 ≤
      L * (∑ x ∈ A, u x ^ 2) * (∑ y ∈ B, f y ^ 2)
  let OpSq : Finset ↥H' → Finset ↥H' → ℚ → Prop := fun A B L =>
    ∀ f : ↥H' → ℚ, 4 * ∑ x ∈ A, (∑ y ∈ B, Γ x y * f y) ^ 2 ≤ L * ∑ y ∈ B, f y ^ 2
  have hOpSq_to_Bilin : ∀ A B L, OpSq A B L → Bilin A B L := by
    intro A B L hop u f
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq A u (fun x => ∑ y ∈ B, Γ x y * f y)
    have hrew : ∑ x ∈ A, u x * ∑ y ∈ B, Γ x y * f y = ∑ x ∈ A, ∑ y ∈ B, u x * Γ x y * f y := by
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [hrew] at hcs
    have hnonneg : 0 ≤ ∑ x ∈ A, u x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 := hop f
    calc
      4 * (∑ x ∈ A, ∑ y ∈ B, u x * Γ x y * f y) ^ 2
        ≤ 4 * ((∑ x ∈ A, u x ^ 2) * ∑ x ∈ A, (∑ y ∈ B, Γ x y * f y) ^ 2) := by linarith
      _ = (∑ x ∈ A, u x ^ 2) * (4 * ∑ x ∈ A, (∑ y ∈ B, Γ x y * f y) ^ 2) := by ring
      _ ≤ (∑ x ∈ A, u x ^ 2) * (L * ∑ y ∈ B, f y ^ 2) := mul_le_mul_of_nonneg_left h1 hnonneg
      _ = L * (∑ x ∈ A, u x ^ 2) * (∑ y ∈ B, f y ^ 2) := by ring
  have hBilin_to_OpSq : ∀ A B L, 0 ≤ L → Bilin A B L → OpSq A B L := by
    intro A B L hL hbil f
    let u : ↥H' → ℚ := fun x => ∑ y ∈ B, Γ x y * f y
    have h1 := hbil u f
    have hrew : ∑ x ∈ A, ∑ y ∈ B, u x * Γ x y * f y = ∑ x ∈ A, u x ^ 2 := by
      apply Finset.sum_congr rfl; intro x _
      have : ∑ y ∈ B, u x * Γ x y * f y = u x * ∑ y ∈ B, Γ x y * f y := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      rw [this, sq]
    rw [hrew] at h1
    set S := ∑ x ∈ A, u x ^ 2
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    by_cases hS0 : S = 0
    · have hf_nonneg : 0 ≤ ∑ y ∈ B, f y ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      rw [hS0, mul_zero]
      exact mul_nonneg hL hf_nonneg
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
      have h2 : (4 * S) * S ≤ (L * ∑ y ∈ B, f y ^ 2) * S := by linarith
      exact le_of_mul_le_mul_right h2 hS_pos
  have hBilin_symm : ∀ A B L, Bilin A B L → Bilin B A L := by
    intro A B L hbil u f
    have h1 := hbil f u
    have hrew : ∑ x ∈ B, ∑ y ∈ A, u x * Γ x y * f y = ∑ x ∈ A, ∑ y ∈ B, f x * Γ x y * u y := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [hΓ_symm y x]; ring
    rw [hrew]
    linarith
  intro F
  show Bilin _ _ (F.leaves : ℚ)
  induction F with
  | lit i b =>
    apply hOpSq_to_Bilin
    intro f
    have h1 : Finset.univ.filter (fun x : ↥H' => (DMFormula.lit i b).eval (toName (v + x.1)) = true) =
        Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = true) := by
      ext x; simp [DMFormula.eval]
    have h2 : Finset.univ.filter (fun x : ↥H' => (DMFormula.lit i b).eval (toName (v + x.1)) = false) =
        Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = false) := by
      ext x; simp [DMFormula.eval]
    change 4 * ∑ x ∈ _, (∑ y ∈ _, Γ x y * f y) ^ 2 ≤ 1 * ∑ y ∈ _, f y ^ 2
    rw [h1, h2]
    exact hOpSq_lit i b f
  | and φ ψ ihφ ihψ =>
    set A1 := Finset.univ.filter (fun x : ↥H' => φ.eval (toName (v + x.1)) = true)
    set B1 := Finset.univ.filter (fun x : ↥H' => φ.eval (toName (v + x.1)) = false)
    set A2 := Finset.univ.filter (fun x : ↥H' => ψ.eval (toName (v + x.1)) = true)
    set B2 := Finset.univ.filter (fun x : ↥H' => ψ.eval (toName (v + x.1)) = false)
    set A := Finset.univ.filter (fun x : ↥H' => (φ.and ψ).eval (toName (v + x.1)) = true)
    set B := Finset.univ.filter (fun x : ↥H' => (φ.and ψ).eval (toName (v + x.1)) = false)
    have hA1 : A ⊆ A1 := by
      intro x hx; simp only [A, A1, DMFormula.eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true] at hx ⊢; exact hx.1
    have hA2 : A ⊆ A2 := by
      intro x hx; simp only [A, A2, DMFormula.eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true] at hx ⊢; exact hx.2
    have hB_sub : B ⊆ B1 ∪ (B2 \ B1) := by
      intro x hx; simp only [B, B1, B2, DMFormula.eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_false_iff, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
      by_cases h1 : φ.eval (toName (v + x.1)) = false
      · exact Or.inl h1
      · exact Or.inr ⟨hx.resolve_left h1, h1⟩
    have hop1 := hBilin_to_OpSq B1 A1 (φ.leaves : ℚ) (Nat.cast_nonneg _) (hBilin_symm A1 B1 _ ihφ)
    have hop2 := hBilin_to_OpSq B2 A2 (ψ.leaves : ℚ) (Nat.cast_nonneg _) (hBilin_symm A2 B2 _ ihψ)
    apply hBilin_symm B A
    apply hOpSq_to_Bilin
    intro u
    let uA : ↥H' → ℚ := fun x => if x ∈ A then u x else 0
    have hsum_A : ∀ (S : Finset ↥H'), A ⊆ S →
        (∀ y, ∑ x ∈ A, Γ y x * u x = ∑ x ∈ S, Γ y x * uA x) ∧
        (∑ x ∈ S, uA x ^ 2 = ∑ x ∈ A, u x ^ 2) := by
      intro S hAS
      constructor
      · intro y
        rw [← Finset.sum_subset hAS]
        · apply Finset.sum_congr rfl; intro x hx; simp [uA, hx]
        · intro x _ hx; simp [uA, hx]
      · rw [← Finset.sum_subset hAS]
        · apply Finset.sum_congr rfl; intro x hx; simp [uA, hx]
        · intro x _ hx; simp [uA, hx]
    have h1 := hop1 uA
    have h2 := hop2 uA
    rw [(hsum_A A1 hA1).2] at h1
    rw [(hsum_A A2 hA2).2] at h2
    have hle_B : ∑ y ∈ B, (∑ x ∈ A, Γ y x * u x) ^ 2 ≤
        ∑ y ∈ B1, (∑ x ∈ A1, Γ y x * uA x) ^ 2 + ∑ y ∈ B2, (∑ x ∈ A2, Γ y x * uA x) ^ 2 := by
      have hdisj : Disjoint B1 (B2 \ B1) := Finset.disjoint_sdiff
      calc
        ∑ y ∈ B, (∑ x ∈ A, Γ y x * u x) ^ 2
          ≤ ∑ y ∈ B1 ∪ (B2 \ B1), (∑ x ∈ A, Γ y x * u x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub (fun _ _ _ => sq_nonneg _)
        _ = ∑ y ∈ B1, (∑ x ∈ A, Γ y x * u x) ^ 2 + ∑ y ∈ B2 \ B1, (∑ x ∈ A, Γ y x * u x) ^ 2 :=
            Finset.sum_union hdisj
        _ = ∑ y ∈ B1, (∑ x ∈ A1, Γ y x * uA x) ^ 2 + ∑ y ∈ B2 \ B1, (∑ x ∈ A2, Γ y x * uA x) ^ 2 := by
            congr 1
            · apply Finset.sum_congr rfl; intro y _; rw [(hsum_A A1 hA1).1 y]
            · apply Finset.sum_congr rfl; intro y _; rw [(hsum_A A2 hA2).1 y]
        _ ≤ ∑ y ∈ B1, (∑ x ∈ A1, Γ y x * uA x) ^ 2 + ∑ y ∈ B2, (∑ x ∈ A2, Γ y x * uA x) ^ 2 := by
            have hle2 : ∑ y ∈ B2 \ B1, (∑ x ∈ A2, Γ y x * uA x) ^ 2 ≤ ∑ y ∈ B2, (∑ x ∈ A2, Γ y x * uA x) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
            linarith
    simp only [DMFormula.leaves, Nat.cast_add]
    linarith
  | or φ ψ ihφ ihψ =>
    set A1 := Finset.univ.filter (fun x : ↥H' => φ.eval (toName (v + x.1)) = true)
    set B1 := Finset.univ.filter (fun x : ↥H' => φ.eval (toName (v + x.1)) = false)
    set A2 := Finset.univ.filter (fun x : ↥H' => ψ.eval (toName (v + x.1)) = true)
    set B2 := Finset.univ.filter (fun x : ↥H' => ψ.eval (toName (v + x.1)) = false)
    set A := Finset.univ.filter (fun x : ↥H' => (φ.or ψ).eval (toName (v + x.1)) = true)
    set B := Finset.univ.filter (fun x : ↥H' => (φ.or ψ).eval (toName (v + x.1)) = false)
    have hB1 : B ⊆ B1 := by
      intro x hx; simp only [B, B1, DMFormula.eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.or_eq_false_iff] at hx ⊢; exact hx.1
    have hB2 : B ⊆ B2 := by
      intro x hx; simp only [B, B2, DMFormula.eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.or_eq_false_iff] at hx ⊢; exact hx.2
    have hA_sub : A ⊆ A1 ∪ (A2 \ A1) := by
      intro x hx; simp only [A, A1, A2, DMFormula.eval, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.or_eq_true, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
      by_cases h1 : φ.eval (toName (v + x.1)) = true
      · exact Or.inl h1
      · exact Or.inr ⟨hx.resolve_left h1, h1⟩
    have hop1 := hBilin_to_OpSq A1 B1 (φ.leaves : ℚ) (Nat.cast_nonneg _) ihφ
    have hop2 := hBilin_to_OpSq A2 B2 (ψ.leaves : ℚ) (Nat.cast_nonneg _) ihψ
    apply hOpSq_to_Bilin
    intro f
    let fB : ↥H' → ℚ := fun y => if y ∈ B then f y else 0
    have hsum_B : ∀ (S : Finset ↥H'), B ⊆ S →
        (∀ x, ∑ y ∈ B, Γ x y * f y = ∑ y ∈ S, Γ x y * fB y) ∧
        (∑ y ∈ S, fB y ^ 2 = ∑ y ∈ B, f y ^ 2) := by
      intro S hBS
      constructor
      · intro x
        rw [← Finset.sum_subset hBS]
        · apply Finset.sum_congr rfl; intro y hy; simp [fB, hy]
        · intro y _ hy; simp [fB, hy]
      · rw [← Finset.sum_subset hBS]
        · apply Finset.sum_congr rfl; intro y hy; simp [fB, hy]
        · intro y _ hy; simp [fB, hy]
    have h1 := hop1 fB
    have h2 := hop2 fB
    rw [(hsum_B B1 hB1).2] at h1
    rw [(hsum_B B2 hB2).2] at h2
    have hle_A : ∑ x ∈ A, (∑ y ∈ B, Γ x y * f y) ^ 2 ≤
        ∑ x ∈ A1, (∑ y ∈ B1, Γ x y * fB y) ^ 2 + ∑ x ∈ A2, (∑ y ∈ B2, Γ x y * fB y) ^ 2 := by
      have hdisj : Disjoint A1 (A2 \ A1) := Finset.disjoint_sdiff
      calc
        ∑ x ∈ A, (∑ y ∈ B, Γ x y * f y) ^ 2
          ≤ ∑ x ∈ A1 ∪ (A2 \ A1), (∑ y ∈ B, Γ x y * f y) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => sq_nonneg _)
        _ = ∑ x ∈ A1, (∑ y ∈ B, Γ x y * f y) ^ 2 + ∑ x ∈ A2 \ A1, (∑ y ∈ B, Γ x y * f y) ^ 2 :=
            Finset.sum_union hdisj
        _ = ∑ x ∈ A1, (∑ y ∈ B1, Γ x y * fB y) ^ 2 + ∑ x ∈ A2 \ A1, (∑ y ∈ B2, Γ x y * fB y) ^ 2 := by
            congr 1
            · apply Finset.sum_congr rfl; intro x _; rw [(hsum_B B1 hB1).1 x]
            · apply Finset.sum_congr rfl; intro x _; rw [(hsum_B B2 hB2).1 x]
        _ ≤ ∑ x ∈ A1, (∑ y ∈ B1, Γ x y * fB y) ^ 2 + ∑ x ∈ A2, (∑ y ∈ B2, Γ x y * fB y) ^ 2 := by
            have hle2 : ∑ x ∈ A2 \ A1, (∑ y ∈ B2, Γ x y * fB y) ^ 2 ≤ ∑ x ∈ A2, (∑ y ∈ B2, Γ x y * fB y) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
            linarith
    simp only [DMFormula.leaves, Nat.cast_add]
    linarith

lemma coset_formula_bound {k r : Nat}
    (H : Submodule (ZMod 2) (Fin k → ZMod 2))
    (v s : Fin k → ZMod 2) (hs_not : s ∉ H)
    (hdual : ∀ α : Fin k → ZMod 2,
      (∀ h ∈ H, ∑ j : Fin k, α j * h j = 0) →
      (∑ j : Fin k, α j * s j = 1) →
      r + 1 ≤ (Finset.univ.filter (fun j : Fin k => α j ≠ 0)).card) :
    let P : Finset (Fin k → Bool) := Finset.univ.filter (fun y => ∃ h ∈ H, y = toName (v + h))
    let N : Finset (Fin k → Bool) := Finset.univ.filter (fun y => ∃ h ∈ H, y = toName (v + s + h))
    P.Nonempty ∧ P.card = N.card ∧
    ∀ F : DMFormula k,
      let yes := fun (T : Finset (Fin k → Bool)) => (T.filter (fun y => F.eval y = true)).card
      ((r + 1) * Nat.dist (yes P) (yes N)) ^ 2 ≤ F.leaves * P.card ^ 2 := by
  intro P N
  let H' : Submodule (ZMod 2) (Fin k → ZMod 2) := H ⊔ Submodule.span (ZMod 2) {s}
  let : Fintype ↥H' := Fintype.ofFinite ↥H'
  have : Finite (↥H' →ₗ[ZMod 2] ZMod 2) :=
    Finite.of_injective (fun f => (f : ↥H' → ZMod 2)) DFunLike.coe_injective
  let : Fintype (↥H' →ₗ[ZMod 2] ZMod 2) := Fintype.ofFinite (↥H' →ₗ[ZMod 2] ZMod 2)
  have hH'_cases : ∀ x : ↥H', x.1 ∈ H ∨ x.1 + s ∈ H := by
    intro ⟨x, hx⟩
    rcases Submodule.mem_sup.mp hx with ⟨h, hh, u, hu, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left; simpa using hh
    · right
      have hss : s + s = 0 := z2vec_add_self s
      have heq : h + (1 : ZMod 2) • s + s = h := by rw [one_smul, add_assoc, hss, add_zero]
      rw [heq]; exact hh
  have hH_le_H' : H ≤ H' := le_sup_left
  have hs_in_H' : s ∈ H' := Submodule.mem_sup_right (Submodule.subset_span rfl)
  let eP : ↥H ≃ { y : Fin k → Bool // y ∈ P } :=
    { toFun := fun h => ⟨toName (v + h.1), by simp [P]; exact ⟨h.1, h.2, rfl⟩⟩
      invFun := fun y =>
        ⟨fromName y.1 + v, by
          have hy := (Finset.mem_filter.mp y.2).2
          rcases hy with ⟨h, hh, hy_eq⟩
          rw [hy_eq, fromName_toName]
          have hvv : v + v = 0 := z2vec_add_self v
          have heq : v + h + v = h := by rw [add_comm v h, add_assoc, hvv, add_zero]
          rw [heq]; exact hh⟩
      left_inv := fun ⟨h, hh⟩ => by
        apply Subtype.ext; dsimp only; rw [fromName_toName]
        have hvv : v + v = 0 := z2vec_add_self v
        rw [add_comm v h, add_assoc, hvv, add_zero]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; dsimp only
        have hvv : v + v = 0 := z2vec_add_self v
        have heq : v + (fromName y + v) = fromName y := by
          rw [add_comm (fromName y) v, ← add_assoc, hvv, zero_add]
        rw [heq, toName_fromName] }
  let eN : ↥H ≃ { y : Fin k → Bool // y ∈ N } :=
    { toFun := fun h => ⟨toName (v + s + h.1), by simp [N]; exact ⟨h.1, h.2, rfl⟩⟩
      invFun := fun y =>
        ⟨fromName y.1 + (v + s), by
          have hy := (Finset.mem_filter.mp y.2).2
          rcases hy with ⟨h, hh, hy_eq⟩
          rw [hy_eq, fromName_toName]
          have hvs : (v + s) + (v + s) = 0 := z2vec_add_self (v + s)
          have heq : v + s + h + (v + s) = h := by rw [add_comm (v + s) h, add_assoc, hvs, add_zero]
          rw [heq]; exact hh⟩
      left_inv := fun ⟨h, hh⟩ => by
        apply Subtype.ext; dsimp only; rw [fromName_toName]
        have hvs : (v + s) + (v + s) = 0 := z2vec_add_self (v + s)
        rw [add_comm (v + s) h, add_assoc, hvs, add_zero]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext; dsimp only
        have hvs : (v + s) + (v + s) = 0 := z2vec_add_self (v + s)
        have heq : v + s + (fromName y + (v + s)) = fromName y := by
          rw [add_comm (fromName y) (v + s), ← add_assoc, hvs, zero_add]
        rw [heq, toName_fromName] }
  have hP_ne : P.Nonempty := ⟨toName v, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, H.zero_mem, by simp⟩⟩
  have hP_card : P.card = Fintype.card ↥H := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr eP).symm
  have hN_card : N.card = Fintype.card ↥H := by
    rw [← Fintype.card_coe]; exact (Fintype.card_congr eN).symm
  have hPN_card : P.card = N.card := by rw [hP_card, hN_card]
  have hH'_card : Fintype.card ↥H' = 2 * P.card := by
    rw [hP_card]
    let eH' : ↥H × ZMod 2 ≃ ↥H' :=
      { toFun := fun p => ⟨p.1.1 + p.2 • s, H'.add_mem (hH_le_H' p.1.2) (H'.smul_mem p.2 hs_in_H')⟩
        invFun := fun x =>
          if hx : x.1 ∈ H then (⟨x.1, hx⟩, 0)
          else (⟨x.1 + s, (hH'_cases x).resolve_left hx⟩, 1)
        left_inv := fun ⟨⟨h, hh⟩, c⟩ => by
          rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simp [hh]
          · have hnot : h + s ∉ H := by
              intro hmem
              have : (h + s) - h ∈ H := H.sub_mem hmem hh
              simpa using hs_not (by simpa using this)
            have hss : s + s = 0 := z2vec_add_self s
            simp only [one_smul, dif_neg hnot]
            apply Prod.ext
            · apply Subtype.ext; dsimp only; rw [add_assoc, hss, add_zero]
            · rfl
        right_inv := fun x => by
          by_cases hx : x.1 ∈ H
          · simp [hx]
          · have hss : s + s = 0 := z2vec_add_self s
            apply Subtype.ext; simp only [dif_neg hx, one_smul, add_assoc, hss, add_zero] }
    rw [← Fintype.card_congr eH', Fintype.card_prod, ZMod.card 2, mul_comm]
  have hDual_card : Fintype.card (↥H' →ₗ[ZMod 2] ZMod 2) = Fintype.card ↥H' := by
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥H' →ₗ[ZMod 2] ZMod 2)
    have h2 := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥H')
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at h1
    rw [h1, h2]
  have hH'_pos : (0 : ℚ) < (Fintype.card ↥H' : ℚ) := by
    have : 0 < P.card := Finset.card_pos.mpr hP_ne
    have : 0 < Fintype.card ↥H' := by omega
    exact_mod_cast this
  let χ : (↥H' →ₗ[ZMod 2] ZMod 2) → ↥H' → ℚ := fun β x => if β x = 0 then 1 else -1
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have hχ_add_r : ∀ β x y, χ β (x + y) = χ β x * χ β y := by
    intro β x y
    simp only [χ, map_add]
    rcases zmod2_eq_zero_or_one (β x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (β y) with h2 | h2 <;> simp [h1, h2, h11]
  have hχ_add_l : ∀ β1 β2 x, χ (β1 + β2) x = χ β1 x * χ β2 x := by
    intro β1 β2 x
    simp only [χ, LinearMap.add_apply]
    rcases zmod2_eq_zero_or_one (β1 x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (β2 x) with h2 | h2 <;> simp [h1, h2, h11]
  have hχ_sq : ∀ β x, χ β x * χ β x = 1 := by
    intro β x; simp only [χ]; split_ifs <;> norm_num
  have hsum_dual : ∀ x : ↥H', ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ β x =
      if x = 0 then (Fintype.card ↥H' : ℚ) else 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx
      simp only [χ, map_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        hDual_card]
    · rw [if_neg hx]
      have hne : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
      have hex_j : ∃ j : Fin k, x.1 j = 1 := by
        by_contra hall
        push_neg at hall
        apply hne; ext j
        rcases zmod2_eq_zero_or_one (x.1 j) with h0 | h1
        · exact h0
        · exact False.elim (hall j h1)
      obtain ⟨j0, hj0⟩ := hex_j
      let β0 : ↥H' →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun y => y.1 j0
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hβ0x : χ β0 x = -1 := by simp [χ, β0, hj0]
      set Ssum := ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ β x
      have hshift : Ssum = -Ssum := by
        calc
          Ssum = ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ (β + β0) x := by
            exact (Equiv.sum_comp (Equiv.addRight β0) (fun β => χ β x)).symm
          _ = ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ β x * (-1) := by
            apply Finset.sum_congr rfl; intro β _; rw [hχ_add_l, hβ0x]
          _ = -Ssum := by rw [← Finset.sum_mul]; ring
      linarith
  have hsum_primal : ∀ β : ↥H' →ₗ[ZMod 2] ZMod 2, ∑ x : ↥H', χ β x =
      if β = 0 then (Fintype.card ↥H' : ℚ) else 0 := by
    intro β
    by_cases hβ : β = 0
    · subst hβ
      simp only [χ, LinearMap.zero_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    · rw [if_neg hβ]
      have hex_x : ∃ x0 : ↥H', β x0 = 1 := by
        by_contra hall
        push_neg at hall
        apply hβ; ext x
        rcases zmod2_eq_zero_or_one (β x) with h0 | h1
        · exact h0
        · exact False.elim (hall x h1)
      obtain ⟨x0, hx0⟩ := hex_x
      have hβx0 : χ β x0 = -1 := by simp [χ, hx0]
      set Ssum := ∑ x : ↥H', χ β x
      have hshift : Ssum = -Ssum := by
        calc
          Ssum = ∑ x : ↥H', χ β (x + x0) := by
            exact (Equiv.sum_comp (Equiv.addRight x0) (fun x => χ β x)).symm
          _ = ∑ x : ↥H', χ β x * (-1) := by
            apply Finset.sum_congr rfl; intro x _; rw [hχ_add_r, hβx0]
          _ = -Ssum := by rw [← Finset.sum_mul]; ring
      linarith
  obtain ⟨Rcomp, hRcomp⟩ := Submodule.exists_isCompl H'
  let eComp : (↥H' × ↥Rcomp) ≃ₗ[ZMod 2] (Fin k → ZMod 2) := Submodule.prodEquivOfIsCompl H' Rcomp hRcomp
  have hex_rep : ∀ β : ↥H' →ₗ[ZMod 2] ZMod 2,
      ∃ m : Nat, ∃ α : Fin k → ZMod 2,
        (∀ x : ↥H', β x = ∑ j : Fin k, α j * x.1 j) ∧
        (Finset.univ.filter (fun j : Fin k => α j ≠ 0)).card = m := by
    intro β
    let extβ : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      β.comp ((LinearMap.fst (ZMod 2) ↥H' ↥Rcomp).comp eComp.symm.toLinearMap)
    let α : Fin k → ZMod 2 := fun j => extβ (Pi.single j 1)
    refine ⟨(Finset.univ.filter (fun j : Fin k => α j ≠ 0)).card, α, ?_, rfl⟩
    intro x
    have hx_eq : eComp (x, 0) = x.1 := by change x.1 + 0 = x.1; simp
    have hsym := congrArg eComp.symm hx_eq
    rw [eComp.symm_apply_apply] at hsym
    have hext_x : extβ x.1 = β x := by
      change β (eComp.symm x.1).1 = β x
      rw [← hsym]
    rw [← hext_x]
    have hdecomp : x.1 = ∑ j : Fin k, x.1 j • Pi.single j (1 : ZMod 2) := by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, α, mul_comm]
  let w : (↥H' →ₗ[ZMod 2] ZMod 2) → Nat := fun β => Nat.find (hex_rep β)
  have hw_spec : ∀ β, ∃ α : Fin k → ZMod 2,
      (∀ x : ↥H', β x = ∑ j : Fin k, α j * x.1 j) ∧
      (Finset.univ.filter (fun j : Fin k => α j ≠ 0)).card = w β :=
    fun β => Nat.find_spec (hex_rep β)
  have hw_min : ∀ β (α : Fin k → ZMod 2),
      (∀ x : ↥H', β x = ∑ j : Fin k, α j * x.1 j) →
      w β ≤ (Finset.univ.filter (fun j : Fin k => α j ≠ 0)).card :=
    fun β α hα => Nat.find_min' (hex_rep β) ⟨α, hα, rfl⟩
  have hw_zero : w 0 = 0 := by
    have hle := hw_min 0 0 (by intro x; simp)
    simp at hle; exact hle
  let coordF : Fin k → (↥H' →ₗ[ZMod 2] ZMod 2) := fun i =>
    { toFun := fun x => x.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hw_step : ∀ (β : ↥H' →ₗ[ZMod 2] ZMod 2) (i : Fin k),
      ((w (β + coordF i) : ℚ) - (w β : ℚ)) ^ 2 ≤ 1 := by
    intro β i
    have hle1 : w (β + coordF i) ≤ w β + 1 := by
      obtain ⟨α, hα, hcard⟩ := hw_spec β
      let α' : Fin k → ZMod 2 := α + Pi.single i (1 : ZMod 2)
      have hrep : ∀ x : ↥H', (β + coordF i) x = ∑ j : Fin k, α' j * x.1 j := by
        intro x
        simp only [LinearMap.add_apply, coordF, LinearMap.coe_mk, AddHom.coe_mk, hα, α',
          Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply]
        simp
      have hsub : Finset.univ.filter (fun j : Fin k => α' j ≠ 0) ⊆
          insert i (Finset.univ.filter (fun j : Fin k => α j ≠ 0)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, α', Pi.add_apply] at hj ⊢
        by_cases hji : j = i
        · exact Or.inl hji
        · right; simpa [Pi.single_eq_of_ne hji] using hj
      have h1 := hw_min (β + coordF i) α' hrep
      have h2 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      omega
    have hle2 : w β ≤ w (β + coordF i) + 1 := by
      obtain ⟨α, hα, hcard⟩ := hw_spec (β + coordF i)
      let α' : Fin k → ZMod 2 := α + Pi.single i (1 : ZMod 2)
      have hrep : ∀ x : ↥H', β x = ∑ j : Fin k, α' j * x.1 j := by
        intro x
        have hcc : coordF i x + coordF i x = 0 := CharTwo.add_self_eq_zero _
        have h1 : β x = (β + coordF i) x + coordF i x := by
          simp only [LinearMap.add_apply, add_assoc, hcc, add_zero]
        rw [h1, hα]
        simp only [α', Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, coordF,
          LinearMap.coe_mk, AddHom.coe_mk]
        simp
      have hsub : Finset.univ.filter (fun j : Fin k => α' j ≠ 0) ⊆
          insert i (Finset.univ.filter (fun j : Fin k => α j ≠ 0)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, α', Pi.add_apply] at hj ⊢
        by_cases hji : j = i
        · exact Or.inl hji
        · right; simpa [Pi.single_eq_of_ne hji] using hj
      have h1 := hw_min β α' hrep
      have h2 := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
      omega
    have hq1 : (w (β + coordF i) : ℚ) ≤ (w β : ℚ) + 1 := by exact_mod_cast hle1
    have hq2 : (w β : ℚ) ≤ (w (β + coordF i) : ℚ) + 1 := by exact_mod_cast hle2
    nlinarith
  let βStar : ↥H' →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => if x.1 ∈ H then 0 else 1
      map_add' := fun x y => by
        by_cases hx : x.1 ∈ H <;> by_cases hy : y.1 ∈ H
        · simp [hx, hy, H.add_mem hx hy]
        · have hnot : x.1 + y.1 ∉ H := by
            intro hmem; apply hy
            have : (x.1 + y.1) - x.1 ∈ H := H.sub_mem hmem hx
            simpa using this
          simp [hx, hy, hnot]
        · have hnot : x.1 + y.1 ∉ H := by
            intro hmem; apply hx
            have : (x.1 + y.1) - y.1 ∈ H := H.sub_mem hmem hy
            simpa using this
          simp [hx, hy, hnot]
        · have hxs : x.1 + s ∈ H := (hH'_cases x).resolve_left hx
          have hys : y.1 + s ∈ H := (hH'_cases y).resolve_left hy
          have hsum : x.1 + y.1 ∈ H := by
            have h1 := H.add_mem hxs hys
            have hss : s + s = 0 := z2vec_add_self s
            have heq : (x.1 + s) + (y.1 + s) = x.1 + y.1 := by
              calc
                (x.1 + s) + (y.1 + s) = (x.1 + y.1) + (s + s) := by abel
                _ = x.1 + y.1 := by rw [hss, add_zero]
            rw [heq] at h1; exact h1
          simp [hx, hy, hsum]
          decide
      map_smul' := fun c x => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp [H.zero_mem]
        · simp }
  have hw_βStar : r + 1 ≤ w βStar := by
    obtain ⟨α, hα, hcard⟩ := hw_spec βStar
    rw [← hcard]
    apply hdual α
    · intro h hh
      have h1 := hα ⟨h, hH_le_H' hh⟩
      simp only [βStar, LinearMap.coe_mk, AddHom.coe_mk, if_pos hh] at h1
      exact h1.symm
    · have h1 := hα ⟨s, hs_in_H'⟩
      simp only [βStar, LinearMap.coe_mk, AddHom.coe_mk, if_neg hs_not] at h1
      exact h1.symm
  let Γ : ↥H' → ↥H' → ℚ := fun x y =>
    (1 / (Fintype.card ↥H' : ℚ)) * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, (w β : ℚ) * χ β x * χ β y
  have hΓ_symm : ∀ x y, Γ x y = Γ y x := by
    intro x y; simp only [Γ]; congr 1; apply Finset.sum_congr rfl; intro β _; ring
  let hat : (↥H' → ℚ) → (↥H' →ₗ[ZMod 2] ZMod 2) → ℚ := fun f β =>
    (1 / (Fintype.card ↥H' : ℚ)) * ∑ y : ↥H', f y * χ β y
  have hparseval : ∀ f : ↥H' → ℚ,
      ∑ x : ↥H', f x ^ 2 = (Fintype.card ↥H' : ℚ) * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, hat f β ^ 2 := by
    intro f
    have h1 : ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, hat f β ^ 2 =
        (1 / (Fintype.card ↥H' : ℚ) ^ 2) *
          ∑ x : ↥H', ∑ y : ↥H', f x * f y * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ β (x + y) := by
      have hexp : ∀ β : ↥H' →ₗ[ZMod 2] ZMod 2,
          hat f β ^ 2 = (1 / (Fintype.card ↥H' : ℚ) ^ 2) *
            ∑ x : ↥H', ∑ y : ↥H', f x * f y * χ β (x + y) := by
        intro β
        simp only [hat, sq, one_div]
        have hmul_eq : ((Fintype.card ↥H' : ℚ)⁻¹ * ∑ y : ↥H', f y * χ β y) *
            ((Fintype.card ↥H' : ℚ)⁻¹ * ∑ y : ↥H', f y * χ β y) =
            ((Fintype.card ↥H' : ℚ) * (Fintype.card ↥H' : ℚ))⁻¹ *
              ((∑ x : ↥H', f x * χ β x) * (∑ y : ↥H', f y * χ β y)) := by ring
        rw [hmul_eq, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        rw [hχ_add_r]; ring
      simp_rw [hexp, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [← Finset.mul_sum]
    rw [h1]
    have hinner : ∀ x : ↥H',
        ∑ y : ↥H', f x * f y * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ β (x + y) =
          (Fintype.card ↥H' : ℚ) * f x ^ 2 := by
      intro x
      have hterm : ∀ y : ↥H',
          f x * f y * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, χ β (x + y) =
            if y = x then (Fintype.card ↥H' : ℚ) * f x ^ 2 else 0 := by
        intro y
        rw [hsum_dual]
        have hiff : x + y = 0 ↔ y = x := by
          constructor
          · intro h0
            have hx2 : x + x = 0 := submod_add_self x
            have : x + (x + y) = x + 0 := congrArg (x + ·) h0
            rw [← add_assoc, hx2, zero_add, add_zero] at this
            exact this
          · intro hyx; subst hyx; exact submod_add_self y
        by_cases hyx : y = x
        · rw [if_pos (hiff.mpr hyx), if_pos hyx, hyx]; ring
        · rw [if_neg (fun h => hyx (hiff.mp h)), if_neg hyx, mul_zero]
      simp_rw [hterm]
      simp
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [ne_of_gt hH'_pos]
  have hΓ_apply : ∀ (f : ↥H' → ℚ) (x : ↥H'),
      ∑ y : ↥H', Γ x y * f y = ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, (w β : ℚ) * hat f β * χ β x := by
    intro f x
    simp only [Γ, hat]
    have hL : ∑ y : ↥H', (1 / (Fintype.card ↥H' : ℚ) * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, (w β : ℚ) * χ β x * χ β y) * f y =
        ∑ y : ↥H', ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, (1 / (Fintype.card ↥H' : ℚ)) * ((w β : ℚ) * χ β x * χ β y * f y) := by
      apply Finset.sum_congr rfl; intro y _
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hL, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro β _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro y _; ring
  have hhat_of_exp : ∀ (c : (↥H' →ₗ[ZMod 2] ZMod 2) → ℚ) (β : ↥H' →ₗ[ZMod 2] ZMod 2),
      hat (fun x => ∑ γ : ↥H' →ₗ[ZMod 2] ZMod 2, c γ * χ γ x) β = c β := by
    intro c β
    simp only [hat]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hterm : ∀ γ : ↥H' →ₗ[ZMod 2] ZMod 2,
        ∑ y : ↥H', c γ * χ γ y * χ β y = if γ = β then (Fintype.card ↥H' : ℚ) * c β else 0 := by
      intro γ
      have h1 : ∑ y : ↥H', c γ * χ γ y * χ β y = c γ * ∑ y : ↥H', χ (γ + β) y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _; rw [hχ_add_l]; ring
      rw [h1, hsum_primal]
      have hiff : γ + β = 0 ↔ γ = β := by
        constructor
        · intro h0
          have hβ2 : β + β = 0 := lin_add_self β
          have : (γ + β) + β = 0 + β := congrArg (· + β) h0
          rw [add_assoc, hβ2, add_zero, zero_add] at this
          exact this
        · intro hγβ; subst hγβ; exact lin_add_self γ
      by_cases hγβ : γ = β
      · rw [if_pos (hiff.mpr hγβ), if_pos hγβ, hγβ]; ring
      · rw [if_neg (fun h => hγβ (hiff.mp h)), if_neg hγβ, mul_zero]
    simp_rw [hterm]
    simp [ne_of_gt hH'_pos]
  have hOpSq_lit : ∀ (i : Fin k) (b : Bool) (f : ↥H' → ℚ),
      4 * ∑ x ∈ Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = true),
        (∑ y ∈ Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = false),
          Γ x y * f y) ^ 2 ≤
        1 * ∑ y ∈ Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = false),
          f y ^ 2 := by
    intro i b f
    set A := Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = true)
    set B := Finset.univ.filter (fun x : ↥H' => (if b then toName (v + x.1) i else !(toName (v + x.1) i)) = false)
    let ε : ℚ := if b = z2ToBool (v i) then 1 else -1
    have hε_sq : ε ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
    have hsign_A : ∀ x ∈ A, χ (coordF i) x = ε := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      simp only [toName, Pi.add_apply] at hx'
      exact (bool_lit_sign b (v i) (x.1 i)).1 hx'
    have hsign_B : ∀ y ∈ B, χ (coordF i) y = -ε := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      simp only [toName, Pi.add_apply] at hy'
      exact (bool_lit_sign b (v i) (y.1 i)).2 hy'
    let fB : ↥H' → ℚ := fun y => if y ∈ B then f y else 0
    let comm : ↥H' → ℚ := fun x =>
      χ (coordF i) x * (∑ y : ↥H', Γ x y * fB y) - ∑ y : ↥H', Γ x y * (χ (coordF i) y * fB y)
    have hcomm_A : ∀ x ∈ A, comm x ^ 2 = 4 * (∑ y ∈ B, Γ x y * f y) ^ 2 := by
      intro x hx
      have h1 : ∑ y : ↥H', Γ x y * fB y = ∑ y ∈ B, Γ x y * f y := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · apply Finset.sum_congr rfl; intro y hy; simp [fB, hy]
        · intro y _ hy; simp [fB, hy]
      have h2 : ∑ y : ↥H', Γ x y * (χ (coordF i) y * fB y) = -ε * ∑ y ∈ B, Γ x y * f y := by
        rw [← Finset.sum_subset (Finset.subset_univ B), Finset.mul_sum]
        · apply Finset.sum_congr rfl; intro y hy; simp [fB, hy, hsign_B y hy]; ring
        · intro y _ hy; simp [fB, hy]
      have h3 : comm x = 2 * ε * ∑ y ∈ B, Γ x y * f y := by
        dsimp only [comm]; rw [h1, h2, hsign_A x hx]; ring
      rw [h3]
      calc
        (2 * ε * ∑ y ∈ B, Γ x y * f y) ^ 2 = 4 * ε ^ 2 * (∑ y ∈ B, Γ x y * f y) ^ 2 := by ring
        _ = 4 * (∑ y ∈ B, Γ x y * f y) ^ 2 := by rw [hε_sq, mul_one]
    have hhat_mul : ∀ (g : ↥H' → ℚ) (β : ↥H' →ₗ[ZMod 2] ZMod 2),
        hat (fun y => χ (coordF i) y * g y) β = hat g (β + coordF i) := by
      intro g β
      simp only [hat]; congr 1
      apply Finset.sum_congr rfl; intro y _; rw [hχ_add_l]; ring
    have hcomm_exp : ∀ x : ↥H', comm x =
        ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2,
          ((w (β + coordF i) : ℚ) - (w β : ℚ)) * hat fB (β + coordF i) * χ β x := by
      intro x
      dsimp only [comm]
      rw [hΓ_apply fB x, hΓ_apply (fun y => χ (coordF i) y * fB y) x]
      have h1 : χ (coordF i) x * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, (w β : ℚ) * hat fB β * χ β x =
          ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, (w (β + coordF i) : ℚ) * hat fB (β + coordF i) * χ β x := by
        rw [Finset.mul_sum]
        have hre := (Equiv.sum_comp (Equiv.addRight (coordF i))
          (fun β => χ (coordF i) x * ((w β : ℚ) * hat fB β * χ β x))).symm
        rw [hre]
        apply Finset.sum_congr rfl; intro β _
        simp only [Equiv.coe_addRight]
        rw [hχ_add_l β (coordF i) x]
        have hsq := hχ_sq (coordF i) x
        calc
          χ (coordF i) x * ((w (β + coordF i) : ℚ) * hat fB (β + coordF i) * (χ β x * χ (coordF i) x))
            = (w (β + coordF i) : ℚ) * hat fB (β + coordF i) * χ β x * (χ (coordF i) x * χ (coordF i) x) := by ring
          _ = (w (β + coordF i) : ℚ) * hat fB (β + coordF i) * χ β x := by rw [hsq, mul_one]
      rw [h1, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro β _
      rw [hhat_mul fB β]; ring
    have hhat_comm : ∀ β : ↥H' →ₗ[ZMod 2] ZMod 2,
        hat comm β = ((w (β + coordF i) : ℚ) - (w β : ℚ)) * hat fB (β + coordF i) := by
      intro β
      have hfn : comm = fun x => ∑ γ : ↥H' →ₗ[ZMod 2] ZMod 2,
          (((w (γ + coordF i) : ℚ) - (w γ : ℚ)) * hat fB (γ + coordF i)) * χ γ x := funext hcomm_exp
      rw [hfn, hhat_of_exp]
    have hfB_sq : ∑ y : ↥H', fB y ^ 2 = ∑ y ∈ B, f y ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ B)]
      · apply Finset.sum_congr rfl; intro y hy; simp [fB, hy]
      · intro y _ hy; simp [fB, hy]
    calc
      4 * ∑ x ∈ A, (∑ y ∈ B, Γ x y * f y) ^ 2
        = ∑ x ∈ A, comm x ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x hx; exact (hcomm_A x hx).symm
      _ ≤ ∑ x : ↥H', comm x ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      _ = (Fintype.card ↥H' : ℚ) * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, hat comm β ^ 2 := hparseval comm
      _ ≤ (Fintype.card ↥H' : ℚ) * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, hat fB (β + coordF i) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hH'_pos)
            apply Finset.sum_le_sum; intro β _
            rw [hhat_comm β, mul_pow]
            have hstep := hw_step β i
            nlinarith [sq_nonneg (hat fB (β + coordF i))]
      _ = (Fintype.card ↥H' : ℚ) * ∑ β : ↥H' →ₗ[ZMod 2] ZMod 2, hat fB β ^ 2 := by
            congr 1; exact Equiv.sum_comp (Equiv.addRight (coordF i)) (fun β => hat fB β ^ 2)
      _ = ∑ y : ↥H', fB y ^ 2 := (hparseval fB).symm
      _ = 1 * ∑ y ∈ B, f y ^ 2 := by rw [hfB_sq, one_mul]
  have hformula := formula_bilin_ind H' v Γ hΓ_symm hOpSq_lit
  refine ⟨hP_ne, hPN_card, ?_⟩
  intro F yes
  set A := Finset.univ.filter (fun x : ↥H' => F.eval (toName (v + x.1)) = true)
  set B := Finset.univ.filter (fun x : ↥H' => F.eval (toName (v + x.1)) = false)
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; rw [h1] at h2; cases h2
  have hAB_union : A ∪ B = Finset.univ := by
    ext x; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases F.eval (toName (v + x.1)) <;> simp
  have hAB_sum : A.card + B.card = 2 * P.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, Finset.card_univ, hH'_card]
  have hAB_prod : (A.card : ℚ) * (B.card : ℚ) ≤ (P.card : ℚ) ^ 2 := by
    have hq : (A.card : ℚ) + (B.card : ℚ) = 2 * (P.card : ℚ) := by exact_mod_cast hAB_sum
    nlinarith [sq_nonneg ((A.card : ℚ) - (B.card : ℚ))]
  let δ : ↥H' → ℚ := fun x => χ βStar x
  have hΓ_one : ∀ x : ↥H', ∑ y : ↥H', Γ x y = 0 := by
    intro x
    have h1 := hΓ_apply (fun _ => (1 : ℚ)) x
    simp only [mul_one] at h1
    rw [h1]
    apply Finset.sum_eq_zero; intro β _
    by_cases hβ : β = 0
    · rw [hβ, hw_zero]; simp
    · have hhat0 : hat (fun _ => (1 : ℚ)) β = 0 := by
        simp only [hat, one_mul, hsum_primal, if_neg hβ, mul_zero]
      rw [hhat0]; simp
  have hΓ_δ : ∀ x : ↥H', ∑ y : ↥H', Γ x y * δ y = (w βStar : ℚ) * δ x := by
    intro x
    rw [hΓ_apply δ x]
    have hhat_δ : ∀ β : ↥H' →ₗ[ZMod 2] ZMod 2, hat δ β = if β = βStar then 1 else 0 := by
      intro β
      have hfn : δ = fun y => ∑ γ : ↥H' →ₗ[ZMod 2] ZMod 2, (if γ = βStar then (1 : ℚ) else 0) * χ γ y := by
        funext y; simp [δ]
      rw [hfn, hhat_of_exp]
    simp_rw [hhat_δ]
    simp [δ]
  set Xsum : ℚ := ∑ a ∈ A, ∑ b ∈ B, Γ a b * δ b
  set Ysum : ℚ := ∑ a ∈ A, ∑ b ∈ B, δ a * Γ a b
  have hXY_diff : Xsum - Ysum = (w βStar : ℚ) * ∑ a ∈ A, δ a := by
    have hX : Xsum = (w βStar : ℚ) * ∑ a ∈ A, δ a - ∑ a ∈ A, ∑ a' ∈ A, Γ a a' * δ a' := by
      have h1 : ∀ a ∈ A, ∑ b ∈ B, Γ a b * δ b = (w βStar : ℚ) * δ a - ∑ a' ∈ A, Γ a a' * δ a' := by
        intro a _
        have htot : ∑ a' ∈ A, Γ a a' * δ a' + ∑ b ∈ B, Γ a b * δ b = (w βStar : ℚ) * δ a := by
          rw [← Finset.sum_union hAB_disj, hAB_union, hΓ_δ a]
        linarith
      dsimp only [Xsum]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.mul_sum]
    have hY : Ysum = - ∑ a ∈ A, ∑ a' ∈ A, δ a * Γ a a' := by
      have h1 : ∀ a ∈ A, ∑ b ∈ B, δ a * Γ a b = - ∑ a' ∈ A, δ a * Γ a a' := by
        intro a _
        have htot : ∑ a' ∈ A, δ a * Γ a a' + ∑ b ∈ B, δ a * Γ a b = 0 := by
          rw [← Finset.sum_union hAB_disj, hAB_union, ← Finset.mul_sum, hΓ_one a, mul_zero]
        linarith
      dsimp only [Ysum]
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
    have hAA : ∑ a ∈ A, ∑ a' ∈ A, Γ a a' * δ a' = ∑ a ∈ A, ∑ a' ∈ A, δ a * Γ a a' := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro a' _
      rw [hΓ_symm a' a]; ring
    rw [hX, hY, hAA]; ring
  have hsum_δ : ∑ a ∈ A, δ a = (yes P : ℚ) - (yes N : ℚ) := by
    set AP := A.filter (fun x : ↥H' => x.1 ∈ H)
    set AN := A.filter (fun x : ↥H' => x.1 ∉ H)
    have hdisj_PN : Disjoint AP AN := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [AP, AN, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hunion_PN : AP ∪ AN = A := by
      ext x; simp only [AP, AN, Finset.mem_union, Finset.mem_filter]
      by_cases hx : x.1 ∈ H <;> simp [hx]
    have h1 : ∑ a ∈ A, δ a = (AP.card : ℚ) - (AN.card : ℚ) := by
      rw [← hunion_PN, Finset.sum_union hdisj_PN]
      have hAP : ∑ a ∈ AP, δ a = (AP.card : ℚ) := by
        have : ∀ a ∈ AP, δ a = 1 := fun a ha => by
          simp only [AP, Finset.mem_filter] at ha
          simp [δ, χ, βStar, ha.2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hAN : ∑ a ∈ AN, δ a = -(AN.card : ℚ) := by
        have : ∀ a ∈ AN, δ a = -1 := fun a ha => by
          simp only [AN, Finset.mem_filter] at ha
          simp [δ, χ, βStar, ha.2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hAP, hAN]; ring
    have hAP_card : AP.card = yes P := by
      refine Finset.card_bij (fun x _ => toName (v + x.1)) ?_ ?_ ?_
      · intro x hx
        simp only [AP, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [yes, P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨x.1, hx.2, rfl⟩, hx.1⟩
      · intro x1 _ x2 _ heq
        apply Subtype.ext
        have h2 := toName_inj heq
        exact add_left_cancel h2
      · intro y hy
        simp only [yes, P, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy.1 with ⟨h, hh, rfl⟩
        refine ⟨⟨h, hH_le_H' hh⟩, ?_, rfl⟩
        simp only [AP, A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hy.2, hh⟩
    have hAN_card : AN.card = yes N := by
      refine Finset.card_bij (fun x _ => toName (v + x.1)) ?_ ?_ ?_
      · intro x hx
        simp only [AN, A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [yes, N, Finset.mem_filter, Finset.mem_univ, true_and]
        have hxs : x.1 + s ∈ H := (hH'_cases x).resolve_left hx.2
        have hss : s + s = 0 := z2vec_add_self s
        refine ⟨⟨x.1 + s, hxs, ?_⟩, hx.1⟩
        congr 1
        calc
          v + x.1 = v + x.1 + (s + s) := by rw [hss, add_zero]
          _ = v + s + (x.1 + s) := by abel
      · intro x1 _ x2 _ heq
        apply Subtype.ext
        exact add_left_cancel (toName_inj heq)
      · intro y hy
        simp only [yes, N, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases hy.1 with ⟨h, hh, rfl⟩
        have hsh_in : s + h ∈ H' := H'.add_mem hs_in_H' (hH_le_H' hh)
        have hsh_not : s + h ∉ H := by
          intro hmem; apply hs_not
          have : (s + h) - h ∈ H := H.sub_mem hmem hh
          simpa using this
        refine ⟨⟨s + h, hsh_in⟩, ?_, ?_⟩
        · simp only [AN, A, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, hsh_not⟩
          simpa [add_assoc] using hy.2
        · dsimp only; rw [add_assoc]
    rw [h1, hAP_card, hAN_card]
  have hbil := hformula F
  have hX_bd : 4 * Xsum ^ 2 ≤ (F.leaves : ℚ) * (A.card : ℚ) * (B.card : ℚ) := by
    have h1 := hbil (fun _ => 1) δ
    have hA_sq : ∑ _ ∈ A, (1 : ℚ) ^ 2 = (A.card : ℚ) := by simp
    have hB_sq : ∑ b ∈ B, δ b ^ 2 = (B.card : ℚ) := by
      have : ∀ b ∈ B, δ b ^ 2 = 1 := fun b _ => by rw [sq]; exact hχ_sq βStar b
      rw [Finset.sum_congr rfl this]; simp
    have hXeq : ∑ a ∈ A, ∑ b ∈ B, (1 : ℚ) * Γ a b * δ b = Xsum := by
      simp [Xsum]
    rw [hXeq, hA_sq, hB_sq] at h1
    exact h1
  have hY_bd : 4 * Ysum ^ 2 ≤ (F.leaves : ℚ) * (A.card : ℚ) * (B.card : ℚ) := by
    have h1 := hbil δ (fun _ => 1)
    have hA_sq : ∑ a ∈ A, δ a ^ 2 = (A.card : ℚ) := by
      have : ∀ a ∈ A, δ a ^ 2 = 1 := fun a _ => by rw [sq]; exact hχ_sq βStar a
      rw [Finset.sum_congr rfl this]; simp
    have hB_sq : ∑ _ ∈ B, (1 : ℚ) ^ 2 = (B.card : ℚ) := by simp
    have hYeq : ∑ a ∈ A, ∑ b ∈ B, δ a * Γ a b * (1 : ℚ) = Ysum := by
      simp [Ysum]
    rw [hYeq, hA_sq, hB_sq] at h1
    exact h1
  have hdiff_sq : (Xsum - Ysum) ^ 2 ≤ (F.leaves : ℚ) * (P.card : ℚ) ^ 2 := by
    have h1 : (Xsum - Ysum) ^ 2 ≤ 2 * Xsum ^ 2 + 2 * Ysum ^ 2 := by
      nlinarith [sq_nonneg (Xsum + Ysum)]
    have h2 : (F.leaves : ℚ) * ((A.card : ℚ) * (B.card : ℚ)) ≤ (F.leaves : ℚ) * (P.card : ℚ) ^ 2 :=
      mul_le_mul_of_nonneg_left hAB_prod (Nat.cast_nonneg _)
    linarith
  have hdist_sq : ((Nat.dist (yes P) (yes N) : ℚ)) ^ 2 = ((yes P : ℚ) - (yes N : ℚ)) ^ 2 := by
    unfold Nat.dist
    by_cases hle : yes P ≤ yes N
    · have hsub : yes P - yes N = 0 := Nat.sub_eq_zero_of_le hle
      rw [hsub, zero_add, Nat.cast_sub hle]; ring
    · have hlt : yes N ≤ yes P := by omega
      have hsub : yes N - yes P = 0 := Nat.sub_eq_zero_of_le hlt
      rw [hsub, add_zero, Nat.cast_sub hlt]
  have hmain_q : (((r + 1 : Nat) : ℚ) * (Nat.dist (yes P) (yes N) : ℚ)) ^ 2 ≤
      (F.leaves : ℚ) * (P.card : ℚ) ^ 2 := by
    rw [hXY_diff, hsum_δ, mul_pow, ← hdist_sq] at hdiff_sq
    have hr_le : ((r + 1 : Nat) : ℚ) ≤ (w βStar : ℚ) := by exact_mod_cast hw_βStar
    have hr_sq : ((r + 1 : Nat) : ℚ) ^ 2 ≤ (w βStar : ℚ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℚ) (r + 1)]
    rw [mul_pow]
    calc
      ((r + 1 : Nat) : ℚ) ^ 2 * (Nat.dist (yes P) (yes N) : ℚ) ^ 2
        ≤ (w βStar : ℚ) ^ 2 * (Nat.dist (yes P) (yes N) : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right hr_sq (sq_nonneg _)
      _ ≤ (F.leaves : ℚ) * (P.card : ℚ) ^ 2 := hdiff_sq
  exact_mod_cast hmain_q

def shiftWire (t B w : Nat) : Nat :=
  if w < t + 2 then w else w - (t + 2) + B

def shiftCircuit (t B : Nat) (C : Circuit) : List Gate :=
  C.gates.map (fun g => Gate.mk g.op (g.inputs.map (shiftWire t B)))

lemma shiftCircuit_spec (t B : Nat) (C : Circuit) (hB : t + 2 ≤ B)
    (hfit : FanInTwo C) (hrb : ReadsBack (t + 2) C) :
    (shiftCircuit t B C).length = C.size ∧
    FanInTwoList (shiftCircuit t B C) ∧
    ReadsBackFrom B (shiftCircuit t B C) ∧
    ∀ (x base : List Bool), x.length = t + 2 → base.length = B →
      (∀ i < t + 2, base.getD i false = x.getD i false) →
      ∀ w < t + 2 + C.size,
        (evalGates (shiftCircuit t B C) base).getD (shiftWire t B w) false =
          (C.wires x).getD w false := by
  refine ⟨by simp [shiftCircuit, Circuit.size], ?_, ?_, ?_⟩
  · intro g hg
    simp only [shiftCircuit, List.mem_map] at hg
    rcases hg with ⟨g0, hg0, rfl⟩
    obtain ⟨h1, h2⟩ := hfit g0 hg0
    exact ⟨h1, by simpa using h2⟩
  · intro j hj i hi
    simp only [shiftCircuit, List.length_map] at hj
    have hget : (shiftCircuit t B C).getD j (Gate.mk GateOp.or []) =
        Gate.mk (gateAt C j).op ((gateAt C j).inputs.map (shiftWire t B)) := by
      simp [shiftCircuit, gateAt, List.getD_eq_getElem?_getD, hj]
    rw [hget] at hi
    simp only [List.mem_map] at hi
    rcases hi with ⟨i0, hi0, rfl⟩
    have hi0_lt : i0 < t + 2 + j := hrb j hj i0 hi0
    simp only [shiftWire]
    split_ifs <;> omega
  · intro x base hx hblen hagree w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro hw
      by_cases hwt : w < t + 2
      · simp only [shiftWire, if_pos hwt]
        rw [evalGates_getD_prefix _ _ _ (by omega)]
        change base.getD w false = (evalGates C.gates x).getD w false
        rw [evalGates_getD_prefix _ _ _ (by omega), hagree w hwt]
      · set r := w - (t + 2)
        have hr_lt : r < C.gates.length := by change r < C.size; omega
        have hwr : w = t + 2 + r := by omega
        have hsw : shiftWire t B w = B + r := by simp only [shiftWire, if_neg hwt]; omega
        rw [hsw]
        let C' : Circuit := ⟨shiftCircuit t B C, 0⟩
        have hrb' : ReadsBack base.length C' := by
          rw [hblen]
          intro j hj i hi
          simp only [C', shiftCircuit, List.length_map] at hj
          have hget : (shiftCircuit t B C).getD j (Gate.mk GateOp.or []) =
              Gate.mk (gateAt C j).op ((gateAt C j).inputs.map (shiftWire t B)) := by
            simp [shiftCircuit, gateAt, List.getD_eq_getElem?_getD, hj]
          change i ∈ ((shiftCircuit t B C).getD j (Gate.mk GateOp.or [])).inputs at hi
          rw [hget] at hi
          simp only [List.mem_map] at hi
          rcases hi with ⟨i0, hi0, rfl⟩
          have hi0_lt : i0 < t + 2 + j := hrb j hj i0 hi0
          simp only [shiftWire]
          split_ifs <;> omega
        have hr_lt' : r < C'.gates.length := by simp [C', shiftCircuit, hr_lt]
        have he1 := eval_gate_at_rb (C := C') (x := base) hrb' hr_lt'
        have he2 := eval_gate_at_rb (C := C) (x := x) (by rw [hx]; exact hrb) hr_lt
        rw [hblen] at he1
        rw [hx] at he2
        change (C'.wires base).getD (B + r) false = (C.wires x).getD w false
        rw [hwr, he1, he2]
        have hgate' : gateAt C' r = Gate.mk (gateAt C r).op ((gateAt C r).inputs.map (shiftWire t B)) := by
          simp [C', shiftCircuit, gateAt, List.getD_eq_getElem?_getD, hr_lt]
        rw [hgate']
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i0 hi0
        have hi0_lt : i0 < t + 2 + r := hrb r hr_lt i0 hi0
        exact ih i0 (by omega) (by omega)

def ltConstAux (t B L0 : Nat) : Nat → List Gate × Nat
  | 0 => ([], t)
  | m + 1 =>
      let prev := ltConstAux t B L0 m
      let B1 := B + prev.1.length
      let g0 : Gate := ⟨GateOp.not, [m]⟩
      let g1 : Gate := if L0.testBit m then ⟨GateOp.or, [B1, prev.2]⟩ else ⟨GateOp.and, [B1, prev.2]⟩
      (prev.1 ++ [g0, g1], B1 + 1)

lemma ltConstAux_spec (t B L0 m : Nat) (hm : m ≤ t) (hB : t + 2 ≤ B) :
    let res := ltConstAux t B L0 m
    res.1.length = 2 * m ∧
    res.2 < B + res.1.length ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ (j : Nat) (base : List Bool), base.length = B →
      (∀ i < t, base.getD i false = j.testBit i) →
      base.getD t false = false →
      (evalGates res.1 base).getD res.2 false = decide (j % 2 ^ m < L0 % 2 ^ m) := by
  induction m with
  | zero =>
    refine ⟨rfl, by simp [ltConstAux]; omega, FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro j base _ _ hfalse
    simp only [ltConstAux, evalGates, List.foldl_nil, pow_zero, Nat.mod_one, lt_self_iff_false,
      decide_false]
    exact hfalse
  | succ m ih =>
    obtain ⟨hlen, hout, hfit, hrb, heval⟩ := ih (by omega)
    let prev := ltConstAux t B L0 m
    let B1 := B + prev.1.length
    let g0 : Gate := ⟨GateOp.not, [m]⟩
    let g1 : Gate := if L0.testBit m then ⟨GateOp.or, [B1, prev.2]⟩ else ⟨GateOp.and, [B1, prev.2]⟩
    have hg01_fit : FanInTwoList [g0, g1] := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp [g0]
      · dsimp only [g1]; split_ifs <;> simp
    have hg01_rb : ReadsBackFrom B1 [g0, g1] := by
      intro idx hidx i hi
      simp only [List.length_cons, List.length_nil] at hidx
      have h01 : idx = 0 ∨ idx = 1 := by omega
      rcases h01 with rfl | rfl
      · simp only [List.getD_cons_zero, g0, List.mem_singleton] at hi; omega
      · simp only [List.getD_cons_succ, List.getD_cons_zero] at hi
        dsimp only [g1] at hi
        split_ifs at hi <;> (simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> (dsimp only [B1, prev] at hlen hout ⊢; omega))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (prev.1 ++ [g0, g1]).length = 2 * (m + 1)
      rw [List.length_append]; simp only [List.length_cons, List.length_nil]; dsimp only [prev] at hlen ⊢; omega
    · change B1 + 1 < B + (prev.1 ++ [g0, g1]).length
      rw [List.length_append]; simp only [List.length_cons, List.length_nil, B1]; omega
    · change FanInTwoList (prev.1 ++ [g0, g1])
      exact FanInTwoList_append hfit hg01_fit
    · change ReadsBackFrom B (prev.1 ++ [g0, g1])
      exact ReadsBackFrom_append hrb hg01_rb
    · intro j base hblen hbits hfalse
      change (evalGates (prev.1 ++ [g0, g1]) base).getD (B1 + 1) false = _
      have hsplit : prev.1 ++ [g0, g1] = (prev.1 ++ [g0]) ++ [g1] := by simp [List.append_assoc]
      rw [hsplit, evalGates_append]
      have hlen_p : (evalGates prev.1 base).length = B1 := by rw [evalGates_length, hblen]
      have hlen_p0 : (evalGates (prev.1 ++ [g0]) base).length = B1 + 1 := by
        rw [evalGates_length, hblen, List.length_append, List.length_singleton]; dsimp only [B1]; omega
      rw [← hlen_p0, evalGates_singleton_last]
      have hval_B1 : (evalGates (prev.1 ++ [g0]) base).getD B1 false = !(j.testBit m) := by
        rw [evalGates_append, ← hlen_p, evalGates_singleton_last]
        dsimp only [g0, GateOp.eval, List.map]
        rw [evalGates_getD_prefix prev.1 base m (by omega), hbits m (by omega)]
        rfl
      have hval_prev : (evalGates (prev.1 ++ [g0]) base).getD prev.2 false =
          decide (j % 2 ^ m < L0 % 2 ^ m) := by
        rw [evalGates_append, evalGates_getD_prefix _ _ _ (by rw [hlen_p]; exact hout)]
        exact heval j base hblen hbits hfalse
      have hmod_step : ∀ x : Nat, x % 2 ^ (m + 1) = (if x.testBit m then 2 ^ m else 0) + x % 2 ^ m := by
        intro x
        have h1 : x % 2 ^ (m + 1) = x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2) := by
          have hdiv := Nat.div_add_mod x (2 ^ m)
          have h2p : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [pow_succ]
          have hq := Nat.div_add_mod (x / 2 ^ m) 2
          have hrem : x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2) < 2 ^ (m + 1) := by
            have ha := Nat.mod_lt x (Nat.pow_pos (by omega : 0 < 2) (n := m))
            have hb := Nat.mod_lt (x / 2 ^ m) (by omega : 0 < 2)
            rw [h2p]
            have : (x / 2 ^ m) % 2 ≤ 1 := by omega
            have hmul : 2 ^ m * ((x / 2 ^ m) % 2) ≤ 2 ^ m := by simpa using Nat.mul_le_mul_left (2 ^ m) this
            omega
          have hdecomp : x = 2 ^ (m + 1) * (x / 2 ^ m / 2) + (x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2)) := by
            rw [h2p]
            calc
              x = 2 ^ m * (x / 2 ^ m) + x % 2 ^ m := hdiv.symm
              _ = 2 ^ m * (2 * (x / 2 ^ m / 2) + (x / 2 ^ m) % 2) + x % 2 ^ m := by rw [hq]
              _ = 2 ^ m * 2 * (x / 2 ^ m / 2) + (x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2)) := by ring
          conv_lhs => rw [hdecomp]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
        have hbit : x.testBit m = decide ((x / 2 ^ m) % 2 = 1) := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [h1, hbit]
        have hlt2 := Nat.mod_lt (x / 2 ^ m) (by omega : 0 < 2)
        by_cases h0 : (x / 2 ^ m) % 2 = 1
        · simp [h0]; ring
        · have hz : (x / 2 ^ m) % 2 = 0 := by omega
          simp [hz]
      have hjm := Nat.mod_lt j (Nat.pow_pos (by omega : 0 < 2) (n := m))
      have hLm := Nat.mod_lt L0 (Nat.pow_pos (by omega : 0 < 2) (n := m))
      rw [hmod_step j, hmod_step L0]
      dsimp only [g1]
      cases hLbit : L0.testBit m <;> cases hjbit : j.testBit m
      · simp only [Bool.false_eq_true, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil,
          hval_B1, hval_prev, hjbit, Bool.not_false, zero_add]
        simp
      · simp only [Bool.false_eq_true, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil,
          hval_B1, hval_prev, hjbit, Bool.not_true, zero_add]
        simp only [List.all_cons, List.all_nil, id_eq, Bool.false_and]
        symm; rw [decide_eq_false_iff_not]; omega
      · simp only [Bool.false_eq_true, ↓reduceIte, GateOp.eval, List.map_cons, List.map_nil,
          hval_B1, hval_prev, hjbit, Bool.not_false, zero_add]
        simp only [List.any_cons, List.any_nil, id_eq, Bool.true_or]
        symm; rw [decide_eq_true_eq]; omega
      · simp only [↓reduceIte, GateOp.eval, List.map_cons, List.map_nil,
          hval_B1, hval_prev, hjbit, Bool.not_true]
        simp only [List.any_cons, List.any_nil, id_eq, Bool.false_or, Bool.or_false]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]; omega

def ltConstGates (t B L0 : Nat) : List Gate × Nat :=
  if 2 ^ t ≤ L0 then ([], t + 1) else ltConstAux t B L0 t

lemma ltConstGates_spec (t B L0 : Nat) (hB : t + 2 ≤ B) :
    let res := ltConstGates t B L0
    res.1.length ≤ 2 * t ∧
    res.2 < B + res.1.length ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ (j : Nat) (base : List Bool), j < 2 ^ t → base.length = B →
      (∀ i < t, base.getD i false = j.testBit i) →
      base.getD t false = false → base.getD (t + 1) false = true →
      (evalGates res.1 base).getD res.2 false = decide (j < L0) := by
  by_cases hge : 2 ^ t ≤ L0
  · refine ⟨by simp [ltConstGates, hge], by simp [ltConstGates, hge]; omega,
      by simp [ltConstGates, hge, FanInTwoList_nil],
      by simp [ltConstGates, hge, ReadsBackFrom_nil], ?_⟩
    intro j base hj _ _ _ htrue
    simp only [ltConstGates, if_pos hge, evalGates, List.foldl_nil]
    rw [htrue]; symm; rw [decide_eq_true_eq]; omega
  · obtain ⟨hlen, hout, hfit, hrb, heval⟩ := ltConstAux_spec t B L0 t (le_refl t) hB
    refine ⟨by simp [ltConstGates, hge, hlen], by simp [ltConstGates, hge, hout],
      by simp [ltConstGates, hge, hfit], by simp [ltConstGates, hge, hrb], ?_⟩
    intro j base hj hblen hbits hfalse _
    simp only [ltConstGates, if_neg hge]
    rw [heval j base hblen hbits hfalse, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega : L0 < 2 ^ t)]

def xor2Gates (B w1 w2 : Nat) : List Gate × Nat :=
  ([Gate.mk GateOp.or [w1, w2], Gate.mk GateOp.and [w1, w2],
    Gate.mk GateOp.not [B + 1], Gate.mk GateOp.and [B, B + 2]], B + 3)

lemma xor2Gates_spec (B w1 w2 : Nat) (hw1 : w1 < B) (hw2 : w2 < B) :
    let res := xor2Gates B w1 w2
    res.1.length = 4 ∧
    res.2 < B + res.1.length ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B →
      (evalGates res.1 base).getD res.2 false =
        decide (boolToZ2 (base.getD w1 false) + boolToZ2 (base.getD w2 false) = 1) := by
  refine ⟨rfl, by simp [xor2Gates], ?_, ?_, ?_⟩
  · intro g hg
    simp only [xor2Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    simp only [xor2Gates, List.length_cons, List.length_nil] at hj
    have h03 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases h03 with rfl | rfl | rfl | rfl
    · simp only [xor2Gates, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · simp only [xor2Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · simp only [xor2Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hi
      omega
    · simp only [xor2Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons,
        List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro base hblen
    let g0 : Gate := ⟨GateOp.or, [w1, w2]⟩
    let g1 : Gate := ⟨GateOp.and, [w1, w2]⟩
    let g2 : Gate := ⟨GateOp.not, [B + 1]⟩
    let g3 : Gate := ⟨GateOp.and, [B, B + 2]⟩
    set b1 := evalGates [g0] base
    set b2 := evalGates [g1] b1
    set b3 := evalGates [g2] b2
    have hlen1 : b1.length = B + 1 := by rw [evalGates_length, hblen]; rfl
    have hlen2 : b2.length = B + 2 := by rw [evalGates_length, hlen1]; rfl
    have hlen3 : b3.length = B + 3 := by rw [evalGates_length, hlen2]; rfl
    have hsplit : (xor2Gates B w1 w2).1 = ((([g0] ++ [g1]) ++ [g2]) ++ [g3]) := rfl
    change (evalGates (xor2Gates B w1 w2).1 base).getD (B + 3) false = _
    rw [hsplit, evalGates_append, evalGates_append, evalGates_append]
    change (evalGates [g3] b3).getD (B + 3) false = _
    rw [← hlen3, evalGates_singleton_last]
    have hv0 : b1.getD B false = (base.getD w1 false || base.getD w2 false) := by
      dsimp only [b1]; rw [← hblen, evalGates_singleton_last]; simp [g0, GateOp.eval]
    have hv1 : b2.getD (B + 1) false = (base.getD w1 false && base.getD w2 false) := by
      dsimp only [b2]; rw [← hlen1, evalGates_singleton_last]
      dsimp only [g1, GateOp.eval, List.map]
      rw [evalGates_getD_prefix [g0] base w1 (by omega), evalGates_getD_prefix [g0] base w2 (by omega)]
      simp
    have hv2 : b3.getD (B + 2) false = !(base.getD w1 false && base.getD w2 false) := by
      dsimp only [b3]; rw [← hlen2, evalGates_singleton_last]
      dsimp only [g2, GateOp.eval, List.map]; rw [hv1]; rfl
    have hv0_3 : b3.getD B false = (base.getD w1 false || base.getD w2 false) := by
      rw [evalGates_getD_prefix [g2] b2 B (by omega), evalGates_getD_prefix [g1] b1 B (by omega), hv0]
    dsimp only [g3, GateOp.eval, List.map]
    rw [hv0_3, hv2]
    cases base.getD w1 false <;> cases base.getD w2 false <;> rfl

def xorChainAux (B acc : Nat) : List Nat → List Gate × Nat
  | [] => ([], acc)
  | w :: rest =>
      let c := xor2Gates B acc w
      let res := xorChainAux (B + 4) c.2 rest
      (c.1 ++ res.1, res.2)

lemma xorChainAux_spec (B acc : Nat) (ws : List Nat) (hacc : acc < B) (hws : ∀ w ∈ ws, w < B) :
    let res := xorChainAux B acc ws
    res.1.length = 4 * ws.length ∧
    res.2 < B + res.1.length ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B →
      (evalGates res.1 base).getD res.2 false =
        decide (boolToZ2 (base.getD acc false) + (ws.map (fun w => boolToZ2 (base.getD w false))).sum = 1) := by
  induction ws generalizing B acc with
  | nil =>
    refine ⟨rfl, by simpa [xorChainAux] using hacc, FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro base _
    simp only [xorChainAux, evalGates, List.foldl_nil, List.map_nil, List.sum_nil, add_zero]
    exact (z2ToBool_boolToZ2 _).symm
  | cons w rest ih =>
    have hw : w < B := hws w (List.mem_cons_self ..)
    obtain ⟨hclen, hcout, hcfit, hcrb, hceval⟩ := xor2Gates_spec B acc w hacc hw
    have hrest : ∀ u ∈ rest, u < B + 4 := fun u hu => by
      have := hws u (List.mem_cons_of_mem w hu); omega
    obtain ⟨hrlen, hrout, hrfit, hrrb, hreval⟩ := ih (B + 4) (xor2Gates B acc w).2 (by omega) hrest
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [xorChainAux, List.length_append, hclen, hrlen, List.length_cons]; omega
    · simp only [xorChainAux, List.length_append, hclen]; omega
    · exact FanInTwoList_append hcfit hrfit
    · exact ReadsBackFrom_append hcrb (by simpa [hclen] using hrrb)
    · intro base hblen
      simp only [xorChainAux]
      rw [evalGates_append]
      have hlen1 : (evalGates (xor2Gates B acc w).1 base).length = B + 4 := by
        rw [evalGates_length, hblen, hclen]
      rw [hreval _ hlen1, hceval base hblen]
      have hmap : rest.map (fun u => boolToZ2 ((evalGates (xor2Gates B acc w).1 base).getD u false)) =
          rest.map (fun u => boolToZ2 (base.getD u false)) := by
        apply List.map_congr_left
        intro u hu
        rw [evalGates_getD_prefix _ _ _ (by rw [hblen]; exact hws u (List.mem_cons_of_mem w hu))]
      rw [hmap, show boolToZ2 (decide _) = _ from boolToZ2_z2ToBool _]
      simp only [List.map_cons, List.sum_cons, add_assoc]

def mapXor2 (B w : Nat) : List Nat → List Gate × List Nat
  | [] => ([], [])
  | p :: rest =>
      let c := xor2Gates B p w
      let res := mapXor2 (B + 4) w rest
      (c.1 ++ res.1, c.2 :: res.2)

lemma mapXor2_spec (B w : Nat) (prev : List Nat) (hw : w < B) (hprev : ∀ p ∈ prev, p < B) :
    let res := mapXor2 B w prev
    res.1.length = 4 * prev.length ∧
    res.2.length = prev.length ∧
    (∀ u ∈ res.2, u < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → ∀ r (hr : r < prev.length),
      (evalGates res.1 base).getD (res.2.getD r 0) false =
        decide (boolToZ2 (base.getD (prev.getD r 0) false) + boolToZ2 (base.getD w false) = 1) := by
  induction prev generalizing B with
  | nil =>
    refine ⟨rfl, rfl, by simp [mapXor2], FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro _ _ r hr; simp at hr
  | cons p rest ih =>
    have hp : p < B := hprev p (List.mem_cons_self ..)
    obtain ⟨hclen, hcout, hcfit, hcrb, hceval⟩ := xor2Gates_spec B p w hp hw
    have hrest : ∀ u ∈ rest, u < B + 4 := fun u hu => by
      have := hprev u (List.mem_cons_of_mem p hu); omega
    obtain ⟨hrlen, hrwlen, hrlt, hrfit, hrrb, hreval⟩ := ih (B + 4) (by omega) hrest
    refine ⟨?_, by simp [mapXor2, hrwlen], ?_, FanInTwoList_append hcfit hrfit,
      ReadsBackFrom_append hcrb (by simpa [hclen] using hrrb), ?_⟩
    · simp only [mapXor2, List.length_append, hclen, hrlen, List.length_cons]; omega
    · intro u hu
      simp only [mapXor2, List.mem_cons, List.length_append, hclen] at hu ⊢
      rcases hu with rfl | hur
      · omega
      · have := hrlt u hur; omega
    · intro base hblen r hr
      simp only [mapXor2]
      rw [evalGates_append]
      have hlen1 : (evalGates (xor2Gates B p w).1 base).length = B + 4 := by
        rw [evalGates_length, hblen, hclen]
      cases r with
      | zero =>
        simp only [List.getD_cons_zero]
        rw [evalGates_getD_prefix _ _ _ (by rw [hlen1]; omega)]
        exact hceval base hblen
      | succ r' =>
        simp only [List.length_cons] at hr
        have hr' : r' < rest.length := by omega
        simp only [List.getD_cons_succ]
        rw [hreval _ hlen1 r' hr']
        have hget_mem : rest.getD r' 0 ∈ rest := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]
          exact List.getElem_mem hr'
        rw [evalGates_getD_prefix _ _ _ (by rw [hblen]; exact hprev _ (List.mem_cons_of_mem p hget_mem)),
          evalGates_getD_prefix _ _ _ (by rw [hblen]; exact hw)]

def xorSubsets (B falseWire : Nat) : List Nat → List Gate × List Nat
  | [] => ([], [falseWire])
  | w :: rest =>
      let prev := xorSubsets B falseWire rest
      let B1 := B + prev.1.length
      let hi := mapXor2 B1 w prev.2
      (prev.1 ++ hi.1, prev.2 ++ hi.2)

lemma xorSubsets_spec (B falseWire : Nat) (ws : List Nat)
    (hfalse : falseWire < B) (hws : ∀ w ∈ ws, w < B) :
    let res := xorSubsets B falseWire ws
    res.1.length ≤ 4 * 2 ^ ws.length ∧
    res.2.length = 2 ^ ws.length ∧
    (∀ u ∈ res.2, u < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD falseWire false = false →
      ∀ mask (hmask : mask < 2 ^ ws.length),
        (evalGates res.1 base).getD (res.2.getD mask 0) false =
          decide ((∑ i : Fin ws.length,
            if mask.testBit (ws.length - 1 - i.val) then boolToZ2 (base.getD (ws[i.val]'i.isLt) false) else 0) = 1) := by
  induction ws with
  | nil =>
    refine ⟨by simp [xorSubsets], by simp [xorSubsets], ?_, FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    · intro u hu; simp [xorSubsets] at hu; subst hu; simpa [xorSubsets] using hfalse
    · intro base _ hfl mask hmask
      have hm0 : mask = 0 := by simp at hmask; omega
      subst hm0
      simp only [xorSubsets, evalGates, List.foldl_nil, List.getD_cons_zero, List.length_nil,
        Finset.univ_eq_empty, Finset.sum_empty]
      exact hfl
  | cons w rest ih =>
    have hw : w < B := hws w (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u < B := fun u hu => hws u (List.mem_cons_of_mem w hu)
    obtain ⟨hlen, hwlen, hwlt, hfit, hrb, heval⟩ := ih hrest
    let prev := xorSubsets B falseWire rest
    let B1 := B + prev.1.length
    obtain ⟨hmlen, hmwlen, hmlt, hmfit, hmrb, hmeval⟩ :=
      mapXor2_spec B1 w prev.2 (by dsimp only [B1]; omega) hwlt
    let hi := mapXor2 B1 w prev.2
    refine ⟨?_, ?_, ?_, FanInTwoList_append hfit hmfit, ReadsBackFrom_append hrb hmrb, ?_⟩
    · change (prev.1 ++ hi.1).length ≤ 4 * 2 ^ (w :: rest).length
      rw [List.length_append, List.length_cons, pow_succ]
      dsimp only [prev, hi] at hlen hmlen hwlen ⊢; omega
    · change (prev.2 ++ hi.2).length = 2 ^ (w :: rest).length
      rw [List.length_append, List.length_cons, pow_succ]
      dsimp only [prev, hi] at hwlen hmwlen ⊢; omega
    · intro u hu
      change u ∈ prev.2 ++ hi.2 at hu
      change u < B + (prev.1 ++ hi.1).length
      rw [List.length_append]
      rcases List.mem_append.mp hu with h1 | h2
      · have := hwlt u h1; dsimp only [prev] at this ⊢; omega
      · have := hmlt u h2; dsimp only [B1, prev, hi] at this ⊢; omega
    · intro base hblen hfl mask hmask
      change (evalGates (prev.1 ++ hi.1) base).getD ((prev.2 ++ hi.2).getD mask 0) false = _
      rw [evalGates_append]
      have hlen1 : (evalGates prev.1 base).length = B1 := by rw [evalGates_length, hblen]
      simp only [List.length_cons, pow_succ] at hmask
      have hsum_split :
          (∑ i : Fin (rest.length + 1),
            if mask.testBit (rest.length + 1 - 1 - i.val) then
              boolToZ2 (base.getD ((w :: rest)[i.val]'i.isLt) false) else 0) =
          (if mask.testBit rest.length then boolToZ2 (base.getD w false) else 0) +
          (∑ i : Fin rest.length,
            if mask.testBit (rest.length - 1 - i.val) then
              boolToZ2 (base.getD (rest[i.val]'i.isLt) false) else 0) := by
        rw [Fin.sum_univ_succ]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        simp only [Fin.val_succ, List.getElem_cons_succ]
        rw [show rest.length + 1 - 1 - (i.val + 1) = rest.length - 1 - i.val by omega]
      simp only [List.length_cons]
      rw [hsum_split]
      by_cases hlow : mask < 2 ^ rest.length
      · have hget : (prev.2 ++ hi.2).getD mask 0 = prev.2.getD mask 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by change mask < (xorSubsets B falseWire rest).2.length; rw [hwlen]; exact hlow)]
        have hmem : prev.2.getD mask 0 ∈ prev.2 := by
          have hlt : mask < prev.2.length := by change mask < (xorSubsets B falseWire rest).2.length; rw [hwlen]; exact hlow
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        rw [hget, evalGates_getD_prefix _ _ _ (by rw [hlen1]; exact hwlt _ hmem),
          heval base hblen hfl mask hlow]
        have hbit : mask.testBit rest.length = false := Nat.testBit_eq_false_of_lt hlow
        simp [hbit]
      · set r := mask - 2 ^ rest.length
        have hr_lt : r < 2 ^ rest.length := by omega
        have hmask_eq : mask = 2 ^ rest.length + r := by omega
        have hge : prev.2.length ≤ mask := by change (xorSubsets B falseWire rest).2.length ≤ mask; rw [hwlen]; omega
        have hget : (prev.2 ++ hi.2).getD mask 0 = hi.2.getD r 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, show mask - prev.2.length = r by dsimp only [r, prev]; rw [hwlen]]
        rw [hget, hmeval _ hlen1 r (by rw [hwlen]; exact hr_lt), heval base hblen hfl r hr_lt,
          evalGates_getD_prefix _ _ _ (by rw [hblen]; exact hw),
          show boolToZ2 (decide _) = _ from boolToZ2_z2ToBool _]
        have hbit_top : mask.testBit rest.length = true := by
          rw [hmask_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 ^ rest.length + r) / 2 ^ rest.length = 1 := by
            have h1 : 2 ^ rest.length + r = 2 ^ rest.length * 1 + r := by ring
            rw [h1, Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt hr_lt, add_zero]
          rw [hdiv]; rfl
        have hbit_lo : ∀ i : Fin rest.length,
            mask.testBit (rest.length - 1 - i.val) = r.testBit (rest.length - 1 - i.val) := by
          intro i
          have hidx : rest.length - 1 - i.val < rest.length := by omega
          have hmod : mask % 2 ^ rest.length = r := by
            rw [hmask_eq, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt]
          have h1 := Nat.testBit_mod_two_pow mask rest.length (rest.length - 1 - i.val)
          rw [hmod, decide_eq_true hidx, Bool.true_and] at h1
          exact h1.symm
        simp only [hbit_top, ↓reduceIte, hbit_lo, add_comm]

def mapXorChains {α : Type*} (B falseWire : Nat) (f : α → List Nat) : List α → List Gate × List Nat
  | [] => ([], [])
  | x :: xs =>
      let c := xorChainAux B falseWire (f x)
      let rest := mapXorChains (B + c.1.length) falseWire f xs
      (c.1 ++ rest.1, c.2 :: rest.2)

lemma mapXorChains_spec {α : Type*} (B falseWire : Nat) (f : α → List Nat) (xs : List α)
    (hfalse : falseWire < B) (hws : ∀ x ∈ xs, ∀ w ∈ f x, w < B) :
    let res := mapXorChains B falseWire f xs
    res.1.length = 4 * (xs.map (fun x => (f x).length)).sum ∧
    res.2.length = xs.length ∧
    (∀ u ∈ res.2, u < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD falseWire false = false →
      ∀ r (hr : r < xs.length),
        (evalGates res.1 base).getD (res.2.getD r 0) false =
          decide (((f (xs[r]'hr)).map (fun w => boolToZ2 (base.getD w false))).sum = 1) := by
  induction xs generalizing B with
  | nil =>
    refine ⟨rfl, rfl, by simp [mapXorChains], FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro _ _ _ r hr; simp at hr
  | cons x rest ih =>
    have hx : ∀ w ∈ f x, w < B := hws x (List.mem_cons_self ..)
    obtain ⟨hclen, hcout, hcfit, hcrb, hceval⟩ := xorChainAux_spec B falseWire (f x) hfalse hx
    let c := xorChainAux B falseWire (f x)
    have hrest : ∀ y ∈ rest, ∀ w ∈ f y, w < B + c.1.length := fun y hy w hw =>
      Nat.lt_of_lt_of_le (hws y (List.mem_cons_of_mem x hy) w hw) (Nat.le_add_right _ _)
    obtain ⟨hrlen, hrwlen, hrlt, hrfit, hrrb, hreval⟩ :=
      ih (B + c.1.length) (by omega) hrest
    refine ⟨?_, ?_, ?_, FanInTwoList_append hcfit hrfit, ReadsBackFrom_append hcrb hrrb, ?_⟩
    · change (c.1 ++ (mapXorChains (B + c.1.length) falseWire f rest).1).length = _
      rw [List.length_append, List.map_cons, List.sum_cons]
      dsimp only [c] at hclen hrlen ⊢; omega
    · change (c.2 :: (mapXorChains (B + c.1.length) falseWire f rest).2).length = (x :: rest).length
      simp only [List.length_cons, hrwlen]
    · intro u hu
      change u ∈ c.2 :: (mapXorChains (B + c.1.length) falseWire f rest).2 at hu
      change u < B + (c.1 ++ (mapXorChains (B + c.1.length) falseWire f rest).1).length
      rw [List.length_append]
      rcases List.mem_cons.mp hu with rfl | hur
      · dsimp only [c] at hcout ⊢; omega
      · have := hrlt u hur; dsimp only [c] at this ⊢; omega
    · intro base hblen hfl r hr
      simp only [mapXorChains]
      rw [evalGates_append]
      have hlen1 : (evalGates c.1 base).length = B + c.1.length := by rw [evalGates_length, hblen]
      cases r with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [evalGates_getD_prefix _ _ _ (by rw [hlen1]; exact hcout), hceval base hblen, hfl]
        simp [boolToZ2]
      | succ r' =>
        simp only [List.length_cons] at hr
        have hr' : r' < rest.length := by omega
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        have hfl1 : (evalGates c.1 base).getD falseWire false = false := by
          rw [evalGates_getD_prefix _ _ _ (by omega), hfl]
        rw [hreval _ hlen1 hfl1 r' hr']
        have hmap : (f (rest[r']'hr')).map (fun w => boolToZ2 ((evalGates c.1 base).getD w false)) =
            (f (rest[r']'hr')).map (fun w => boolToZ2 (base.getD w false)) := by
          apply List.map_congr_left
          intro w hw
          have hwB : w < base.length := by
            rw [hblen]; exact hws _ (List.mem_cons_of_mem x (List.getElem_mem hr')) w hw
          rw [evalGates_getD_prefix c.1 base w hwB]
        rw [hmap]

lemma sum_filter_finRange_prod {t : Nat} (g c : Fin t × Fin t → ZMod 2) :
    let allPairs := (List.finRange t).flatMap (fun i => (List.finRange t).map (fun j => (i, j)))
    ((allPairs.filter (fun p => decide (c p = 1))).map g).sum =
      ∑ i : Fin t, ∑ j : Fin t, c (i, j) * g (i, j) := by
  intro allPairs
  have hnd_all : allPairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _; exact (List.nodup_finRange t).map (fun j1 j2 h => (Prod.mk.inj h).2)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_finRange] at ha hb
      show List.Disjoint _ _
      rw [List.disjoint_left]
      intro p hp1 hp2
      simp only [List.mem_map, List.mem_finRange, true_and] at hp1 hp2
      rcases hp1 with ⟨j1, rfl⟩
      rcases hp2 with ⟨j2, heq⟩
      have h1 := congrArg Fin.val (Prod.mk.inj heq).1
      simp at h1; omega
  have hnd : (allPairs.filter (fun p => decide (c p = 1))).Nodup := hnd_all.filter _
  rw [← List.sum_toFinset _ hnd]
  have hfs : (allPairs.filter (fun p => decide (c p = 1))).toFinset =
      Finset.univ.filter (fun p : Fin t × Fin t => c p = 1) := by
    ext ⟨i, j⟩
    simp [allPairs, List.mem_toFinset]
  rw [hfs, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rcases zmod2_eq_zero_or_one (c (i, j)) with h0 | h1
  · simp [h0]
  · simp [h1]

def mulVecGates {t : Nat} (B falseWire : Nat)
    (structC : Fin t → Fin t → Fin t → ZMod 2)
    (xWs yWs : Fin t → Nat) : List Gate × (Fin t → Nat) :=
  let allPairs := (List.finRange t).flatMap (fun i => (List.finRange t).map (fun j => (i, j)))
  let prodPairs := allPairs.map (fun p => (xWs p.1, yWs p.2))
  let res1 := zipAndGates B prodPairs
  let B1 := B + res1.1.length
  let idxOf : Fin t × Fin t → Nat := fun p => p.1.val * t + p.2.val
  let terms : Fin t → List Nat := fun l =>
    (allPairs.filter (fun p => decide (structC p.1 p.2 l = 1))).map (fun p => res1.2.getD (idxOf p) 0)
  let res2 := mapXorChains B1 falseWire terms (List.finRange t)
  (res1.1 ++ res2.1, fun l => res2.2.getD l.val 0)

lemma mulVecGates_spec {t : Nat} (ht : 1 ≤ t) (B falseWire : Nat)
    (structC : Fin t → Fin t → Fin t → ZMod 2)
    (xWs yWs : Fin t → Nat)
    (hfalse : falseWire < B) (hx : ∀ i, xWs i < B) (hy : ∀ j, yWs j < B) :
    let res := mulVecGates B falseWire structC xWs yWs
    res.1.length ≤ 5 * t ^ 3 ∧
    (∀ l : Fin t, res.2 l < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD falseWire false = false →
      ∀ l : Fin t,
        (evalGates res.1 base).getD (res.2 l) false =
          decide ((∑ i : Fin t, ∑ j : Fin t,
            structC i j l * boolToZ2 (base.getD (xWs i) false) * boolToZ2 (base.getD (yWs j) false)) = 1) := by
  let allPairs := (List.finRange t).flatMap (fun i => (List.finRange t).map (fun j => (i, j)))
  have hall_len : allPairs.length = t * t := by
    simp only [allPairs, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  have hall_get : ∀ (i j : Fin t),
      allPairs[i.val * t + j.val]'(by
        rw [hall_len]
        have h1 : (i.val + 1) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
        have h2 : (i.val + 1) * t = i.val * t + t := by ring
        have := j.isLt; omega) = (i, j) := by
    intro i j
    have haux : ∀ (xs : List (Fin t)) (r : Nat) (hr : r < xs.length),
        (xs.flatMap (fun a => (List.finRange t).map (fun b => (a, b))))[r * t + j.val]'(by
          have hlen : (xs.flatMap (fun a => (List.finRange t).map (fun b => (a, b)))).length = xs.length * t := by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
          rw [hlen]
          have h1 : (r + 1) * t ≤ xs.length * t := Nat.mul_le_mul_right t (by omega)
          have h2 : (r + 1) * t = r * t + t := by ring
          have := j.isLt; omega) = (xs[r]'hr, j) := by
      intro xs
      induction xs with
      | nil => intro r hr; simp at hr
      | cons a rest ih =>
        intro r hr
        cases r with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
          have hlt : j.val < ((List.finRange t).map (fun b => (a, b))).length := by simp
          rw [List.getElem_append_left hlt]
          simp
        | succ r' =>
          simp only [List.length_cons] at hr
          have hr' : r' < rest.length := by omega
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hge : ((List.finRange t).map (fun b => (a, b))).length ≤ (r' + 1) * t + j.val := by
            simp only [List.length_map, List.length_finRange]
            have : (r' + 1) * t = r' * t + t := by ring
            omega
          rw [List.getElem_append_right hge]
          have hsub : (r' + 1) * t + j.val - ((List.finRange t).map (fun b => (a, b))).length = r' * t + j.val := by
            simp only [List.length_map, List.length_finRange]
            have : (r' + 1) * t = r' * t + t := by ring
            omega
          simp_rw [hsub]
          exact ih r' hr'
    have h1 := haux (List.finRange t) i.val (by simp)
    simpa using h1
  let prodPairs := allPairs.map (fun p => (xWs p.1, yWs p.2))
  have hprod_lt : ∀ q ∈ prodPairs, q.1 < B ∧ q.2 < B := by
    intro q hq
    simp only [prodPairs, List.mem_map] at hq
    rcases hq with ⟨p, _, rfl⟩
    exact ⟨hx p.1, hy p.2⟩
  obtain ⟨h1len, h1wlen, h1wlt, h1fit, h1rb, h1eval⟩ := zipAndGates_spec B prodPairs hprod_lt
  let res1 := zipAndGates B prodPairs
  let B1 := B + res1.1.length
  let idxOf : Fin t × Fin t → Nat := fun p => p.1.val * t + p.2.val
  let terms : Fin t → List Nat := fun l =>
    (allPairs.filter (fun p => decide (structC p.1 p.2 l = 1))).map (fun p => res1.2.getD (idxOf p) 0)
  have hidx_lt : ∀ p : Fin t × Fin t, idxOf p < res1.2.length := by
    intro p
    rw [h1wlen]; simp only [prodPairs, List.length_map, hall_len, idxOf]
    have h1 : (p.1.val + 1) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    have h2 : (p.1.val + 1) * t = p.1.val * t + t := by ring
    have := p.2.isLt; omega
  have hterms_lt : ∀ l ∈ List.finRange t, ∀ w ∈ terms l, w < B1 := by
    intro l _ w hw
    simp only [terms, List.mem_map, List.mem_filter] at hw
    rcases hw with ⟨p, _, rfl⟩
    have hlt := hidx_lt p
    have hmem : res1.2.getD (idxOf p) 0 ∈ res1.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    exact h1wlt _ hmem
  have hterms_len : ∀ l : Fin t, (terms l).length ≤ t * t := by
    intro l
    simp only [terms, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by rw [hall_len])
  obtain ⟨h2len, h2wlen, h2wlt, h2fit, h2rb, h2eval⟩ :=
    mapXorChains_spec B1 falseWire terms (List.finRange t) (by dsimp only [B1]; omega) hterms_lt
  let res2 := mapXorChains B1 falseWire terms (List.finRange t)
  refine ⟨?_, ?_, FanInTwoList_append h1fit h2fit, ReadsBackFrom_append h1rb h2rb, ?_⟩
  · change (res1.1 ++ res2.1).length ≤ 5 * t ^ 3
    rw [List.length_append]
    have h1_le : res1.1.length ≤ t * t := by
      rw [h1len]; simp only [prodPairs, List.length_map, hall_len]; exact le_refl _
    have hsum_le : ((List.finRange t).map (fun l => (terms l).length)).sum ≤ t * (t * t) := by
      have haux : ∀ (xs : List (Fin t)), (xs.map (fun l => (terms l).length)).sum ≤ xs.length * (t * t) := by
        intro xs
        induction xs with
        | nil => simp
        | cons a tl iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha := hterms_len a
          have : (tl.length + 1) * (t * t) = tl.length * (t * t) + t * t := by ring
          omega
      simpa using haux (List.finRange t)
    have h2_le : res2.1.length ≤ 4 * (t * (t * t)) := by
      dsimp only [res2] at h2len ⊢; omega
    have hsq_le : t * t ≤ t ^ 3 := by
      rw [show t ^ 3 = t * (t * t) by ring]; exact Nat.le_mul_of_pos_left _ ht
    have hcube : t * (t * t) = t ^ 3 := by ring
    omega
  · intro l
    change res2.2.getD l.val 0 < B + (res1.1 ++ res2.1).length
    have hlt : l.val < res2.2.length := by rw [h2wlen]; simp
    have hmem : res2.2.getD l.val 0 ∈ res2.2 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    have := h2wlt _ hmem
    rw [List.length_append]; dsimp only [B1, res1, res2] at this ⊢; omega
  · intro base hblen hfl l
    change (evalGates (res1.1 ++ res2.1) base).getD (res2.2.getD l.val 0) false = _
    rw [evalGates_append]
    have hlen1 : (evalGates res1.1 base).length = B1 := by rw [evalGates_length, hblen]
    have hfl1 : (evalGates res1.1 base).getD falseWire false = false := by
      rw [evalGates_getD_prefix _ _ _ (by omega), hfl]
    have hl_fr : l.val < (List.finRange t).length := by simp
    rw [h2eval _ hlen1 hfl1 l.val hl_fr]
    have hget_l : (List.finRange t)[l.val]'hl_fr = l := by simp
    rw [hget_l]
    have hprod_val : ∀ p : Fin t × Fin t,
        boolToZ2 ((evalGates res1.1 base).getD (res1.2.getD (idxOf p) 0) false) =
          boolToZ2 (base.getD (xWs p.1) false) * boolToZ2 (base.getD (yWs p.2) false) := by
      intro p
      have hltp : idxOf p < prodPairs.length := by
        have := hidx_lt p; rw [h1wlen] at this; exact this
      rw [h1eval base hblen (idxOf p) hltp]
      have hgetp : prodPairs[idxOf p]'hltp = (xWs p.1, yWs p.2) := by
        simp only [prodPairs, List.getElem_map]
        have hall_p : allPairs[idxOf p]'(by
            rw [hall_len]; dsimp only [idxOf]
            have h1 : (p.1.val + 1) * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
            have h2 : (p.1.val + 1) * t = p.1.val * t + t := by ring
            have := p.2.isLt; omega) = (p.1, p.2) := hall_get p.1 p.2
        rw [hall_p]
      rw [hgetp]
      cases base.getD (xWs p.1) false <;> cases base.getD (yWs p.2) false <;> rfl
    have hmap_eq : (terms l).map (fun w => boolToZ2 ((evalGates res1.1 base).getD w false)) =
        (allPairs.filter (fun p => decide (structC p.1 p.2 l = 1))).map
          (fun p => boolToZ2 (base.getD (xWs p.1) false) * boolToZ2 (base.getD (yWs p.2) false)) := by
      simp only [terms, List.map_map]
      apply List.map_congr_left
      intro p _
      exact hprod_val p
    rw [hmap_eq]
    have hsum := sum_filter_finRange_prod
      (fun p : Fin t × Fin t => boolToZ2 (base.getD (xWs p.1) false) * boolToZ2 (base.getD (yWs p.2) false))
      (fun p : Fin t × Fin t => structC p.1 p.2 l)
    change decide (_ = 1) = _
    rw [hsum]
    congr 2
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

def addVecAux {t : Nat} (B : Nat) (xWs yWs : Fin t → Nat) : List (Fin t) → List Gate × List Nat
  | [] => ([], [])
  | l :: rest =>
      let c := xor2Gates B (xWs l) (yWs l)
      let res := addVecAux (B + 4) xWs yWs rest
      (c.1 ++ res.1, c.2 :: res.2)

lemma addVecAux_spec {t : Nat} (B : Nat) (xWs yWs : Fin t → Nat) (ls : List (Fin t))
    (hx : ∀ i, xWs i < B) (hy : ∀ i, yWs i < B) :
    let res := addVecAux B xWs yWs ls
    res.1.length = 4 * ls.length ∧
    res.2.length = ls.length ∧
    (∀ u ∈ res.2, u < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → ∀ r (hr : r < ls.length),
      (evalGates res.1 base).getD (res.2.getD r 0) false =
        decide (boolToZ2 (base.getD (xWs (ls[r]'hr)) false) + boolToZ2 (base.getD (yWs (ls[r]'hr)) false) = 1) := by
  induction ls generalizing B with
  | nil =>
    refine ⟨rfl, rfl, by simp [addVecAux], FanInTwoList_nil, ReadsBackFrom_nil B, ?_⟩
    intro _ _ r hr; simp at hr
  | cons l rest ih =>
    obtain ⟨hclen, hcout, hcfit, hcrb, hceval⟩ := xor2Gates_spec B (xWs l) (yWs l) (hx l) (hy l)
    obtain ⟨hrlen, hrwlen, hrlt, hrfit, hrrb, hreval⟩ :=
      ih (B + 4) (fun i => by have := hx i; omega) (fun i => by have := hy i; omega)
    refine ⟨?_, by simp [addVecAux, hrwlen], ?_, FanInTwoList_append hcfit hrfit,
      ReadsBackFrom_append hcrb (by simpa [hclen] using hrrb), ?_⟩
    · simp only [addVecAux, List.length_append, hclen, hrlen, List.length_cons]; omega
    · intro u hu
      simp only [addVecAux, List.mem_cons, List.length_append, hclen] at hu ⊢
      rcases hu with rfl | hur
      · omega
      · have := hrlt u hur; omega
    · intro base hblen r hr
      simp only [addVecAux]
      rw [evalGates_append]
      have hlen1 : (evalGates (xor2Gates B (xWs l) (yWs l)).1 base).length = B + 4 := by
        rw [evalGates_length, hblen, hclen]
      cases r with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [evalGates_getD_prefix _ _ _ (by rw [hlen1]; omega)]
        exact hceval base hblen
      | succ r' =>
        simp only [List.length_cons] at hr
        have hr' : r' < rest.length := by omega
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        rw [hreval _ hlen1 r' hr']
        rw [evalGates_getD_prefix _ _ _ (by rw [hblen]; exact hx _),
          evalGates_getD_prefix _ _ _ (by rw [hblen]; exact hy _)]

def splitChunksAux (u : Nat) : List Nat → Nat → List (List Nat)
  | _, 0 => []
  | l, c + 1 => l.take u :: splitChunksAux u (l.drop u) c

lemma splitChunksAux_length (u : Nat) (l : List Nat) (C : Nat) :
    (splitChunksAux u l C).length = C := by
  induction C generalizing l with
  | zero => rfl
  | succ C ih => simp [splitChunksAux, ih]

lemma splitChunksAux_spec (u : Nat) (l : List Nat) (C : Nat) :
    (splitChunksAux u l C).length = C ∧
    (∀ blk ∈ splitChunksAux u l C, blk.length ≤ u) ∧
    (∀ blk ∈ splitChunksAux u l C, ∀ w ∈ blk, w ∈ l) ∧
    (∀ (c : Nat) (hc : c < C) (r : Nat) (hr : r < ((splitChunksAux u l C)[c]'(by rw [splitChunksAux_length]; exact hc)).length),
      c * u + r < l.length ∧
      ∀ hlt : c * u + r < l.length,
        ((splitChunksAux u l C)[c]'(by rw [splitChunksAux_length]; exact hc))[r]'hr = l[c * u + r]'hlt) ∧
    (∀ idx (hidx : idx < l.length), idx < C * u →
      0 < u →
      ∃ (hc : idx / u < C) (hr : idx % u < ((splitChunksAux u l C)[idx / u]'(by rw [splitChunksAux_length]; exact hc)).length),
        ((splitChunksAux u l C)[idx / u]'(by rw [splitChunksAux_length]; exact hc))[idx % u]'hr = l[idx]'hidx) := by
  induction C generalizing l with
  | zero =>
    refine ⟨rfl, by simp [splitChunksAux], by simp [splitChunksAux], ?_, ?_⟩
    · intro c hc; omega
    · intro idx _ hlt; simp at hlt
  | succ C ih =>
    obtain ⟨hlen, hblk_len, hblk_mem, hget, hrev⟩ := ih (l.drop u)
    have hlen_succ : (splitChunksAux u l (C + 1)).length = C + 1 := by
      simp [splitChunksAux, hlen]
    refine ⟨hlen_succ, ?_, ?_, ?_, ?_⟩
    · intro blk hblk
      simp only [splitChunksAux, List.mem_cons] at hblk
      rcases hblk with rfl | hrest
      · simp [List.length_take]
      · exact hblk_len blk hrest
    · intro blk hblk w hw
      simp only [splitChunksAux, List.mem_cons] at hblk
      rcases hblk with rfl | hrest
      · exact List.mem_of_mem_take hw
      · exact List.mem_of_mem_drop (hblk_mem blk hrest w hw)
    · intro c hc r hr
      cases c with
      | zero =>
        simp only [splitChunksAux, List.getElem_cons_zero, List.length_take, zero_mul, zero_add] at hr ⊢
        have hru : r < l.length := by omega
        exact ⟨hru, fun _ => List.getElem_take⟩
      | succ c' =>
        have hc' : c' < C := by omega
        simp only [splitChunksAux, List.getElem_cons_succ] at hr ⊢
        obtain ⟨hlt_d, hget_d⟩ := hget c' hc' r hr
        have hlt_d' := hlt_d
        simp only [List.length_drop] at hlt_d'
        have hlt_l : (c' + 1) * u + r < l.length := by
          have : (c' + 1) * u + r = u + (c' * u + r) := by ring
          omega
        refine ⟨hlt_l, fun _ => ?_⟩
        rw [hget_d hlt_d, List.getElem_drop]
        congr 1; ring
    · intro idx hidx hlt hu
      by_cases hiu : idx < u
      · have hdiv0 : idx / u = 0 := Nat.div_eq_of_lt hiu
        have hmod : idx % u = idx := Nat.mod_eq_of_lt hiu
        have hc0 : idx / u < C + 1 := by rw [hdiv0]; omega
        have hr0 : idx % u < ((splitChunksAux u l (C + 1))[idx / u]'(by rw [hlen_succ]; exact hc0)).length := by
          simp only [hdiv0, hmod, splitChunksAux, List.getElem_cons_zero, List.length_take]
          omega
        refine ⟨hc0, hr0, ?_⟩
        simp only [hdiv0, hmod, splitChunksAux, List.getElem_cons_zero, List.getElem_take]
      · set idx' := idx - u
        have hidx'_lt : idx' < (l.drop u).length := by simp only [List.length_drop]; omega
        have hidx'_Cu : idx' < C * u := by
          have : (C + 1) * u = C * u + u := by ring
          omega
        obtain ⟨hc', hr', hget'⟩ := hrev idx' hidx'_lt hidx'_Cu hu
        have hdiv : idx / u = idx' / u + 1 := by
          have h1 : idx = idx' + u := by omega
          rw [h1, Nat.add_div_right _ hu]
        have hmod : idx % u = idx' % u := by
          have h1 : idx = idx' + u := by omega
          rw [h1, Nat.add_mod_right]
        have hc_ok : idx / u < C + 1 := by omega
        have hr_ok : idx % u < ((splitChunksAux u l (C + 1))[idx / u]'(by rw [hlen_succ]; exact hc_ok)).length := by
          simp only [hdiv, hmod, splitChunksAux, List.getElem_cons_succ]; exact hr'
        refine ⟨hc_ok, hr_ok, ?_⟩
        simp only [hdiv, hmod, splitChunksAux, List.getElem_cons_succ]
        rw [hget', List.getElem_drop]
        congr 1; omega

def mapXorSubsets (B falseWire : Nat) : List (List Nat) → List Gate × List (List Nat)
  | [] => ([], [])
  | blk :: rest =>
      let c := xorSubsets B falseWire blk
      let res := mapXorSubsets (B + c.1.length) falseWire rest
      (c.1 ++ res.1, c.2 :: res.2)

lemma mapXorSubsets_spec (B falseWire u : Nat) (blks : List (List Nat))
    (hfalse : falseWire < B)
    (hlen_u : ∀ blk ∈ blks, blk.length ≤ u)
    (hws : ∀ blk ∈ blks, ∀ w ∈ blk, w < B) :
    let res := mapXorSubsets B falseWire blks
    res.1.length ≤ blks.length * (4 * 2 ^ u) ∧
    res.2.length = blks.length ∧
    (∀ tbl ∈ res.2, ∀ w ∈ tbl, w < B + res.1.length) ∧
    FanInTwoList res.1 ∧
    ReadsBackFrom B res.1 ∧
    ∀ base : List Bool, base.length = B → base.getD falseWire false = false →
      ∀ c (hc : c < blks.length) (mask : Nat) (hmask : mask < 2 ^ (blks[c]'hc).length),
        (evalGates res.1 base).getD ((res.2.getD c []).getD mask 0) false =
          decide ((∑ r : Fin (blks[c]'hc).length,
            if mask.testBit ((blks[c]'hc).length - 1 - r.val) then
              boolToZ2 (base.getD ((blks[c]'hc)[r.val]'r.isLt) false) else 0) = 1) := by
  induction blks generalizing B with
  | nil =>
    refine ⟨by simp [mapXorSubsets], rfl, by simp [mapXorSubsets], FanInTwoList_nil,
      ReadsBackFrom_nil B, ?_⟩
    intro _ _ _ c hc; simp at hc
  | cons blk rest ih =>
    have hblk_u : blk.length ≤ u := hlen_u blk (List.mem_cons_self ..)
    have hblk_w : ∀ w ∈ blk, w < B := hws blk (List.mem_cons_self ..)
    obtain ⟨hclen, hcwlen, hcwlt, hcfit, hcrb, hceval⟩ := xorSubsets_spec B falseWire blk hfalse hblk_w
    let c0 := xorSubsets B falseWire blk
    have hrest_u : ∀ b ∈ rest, b.length ≤ u := fun b hb => hlen_u b (List.mem_cons_of_mem _ hb)
    have hrest_w : ∀ b ∈ rest, ∀ w ∈ b, w < B + c0.1.length := fun b hb w hw =>
      Nat.lt_of_lt_of_le (hws b (List.mem_cons_of_mem _ hb) w hw) (Nat.le_add_right _ _)
    obtain ⟨hrlen, hrwlen, hrlt, hrfit, hrrb, hreval⟩ :=
      ih (B + c0.1.length) (by omega) hrest_u hrest_w
    refine ⟨?_, ?_, ?_, FanInTwoList_append hcfit hrfit, ReadsBackFrom_append hcrb hrrb, ?_⟩
    · change (c0.1 ++ (mapXorSubsets (B + c0.1.length) falseWire rest).1).length ≤ _
      rw [List.length_append, List.length_cons]
      have hpow : 2 ^ blk.length ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hblk_u
      have hstep : (rest.length + 1) * (4 * 2 ^ u) = rest.length * (4 * 2 ^ u) + 4 * 2 ^ u := by ring
      dsimp only [c0] at hclen hrlen ⊢; omega
    · change (c0.2 :: (mapXorSubsets (B + c0.1.length) falseWire rest).2).length = (blk :: rest).length
      simp only [List.length_cons, hrwlen]
    · intro tbl htbl w hw
      change tbl ∈ c0.2 :: (mapXorSubsets (B + c0.1.length) falseWire rest).2 at htbl
      change w < B + (c0.1 ++ (mapXorSubsets (B + c0.1.length) falseWire rest).1).length
      rw [List.length_append]
      rcases List.mem_cons.mp htbl with rfl | htr
      · have := hcwlt w hw; dsimp only [c0] at this ⊢; omega
      · have := hrlt tbl htr w hw; dsimp only [c0] at this ⊢; omega
    · intro base hblen hfl idx hidx mask hmask
      simp only [mapXorSubsets]
      rw [evalGates_append]
      have hlen1 : (evalGates c0.1 base).length = B + c0.1.length := by rw [evalGates_length, hblen]
      cases idx with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero] at hmask ⊢
        have hlt : mask < c0.2.length := by rw [hcwlen]; exact hmask
        have hmem : c0.2.getD mask 0 ∈ c0.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        rw [evalGates_getD_prefix _ _ _ (by rw [hlen1]; exact hcwlt _ hmem)]
        exact hceval base hblen hfl mask hmask
      | succ idx' =>
        simp only [List.length_cons] at hidx
        have hidx' : idx' < rest.length := by omega
        simp only [List.getD_cons_succ, List.getElem_cons_succ] at hmask ⊢
        have hfl1 : (evalGates c0.1 base).getD falseWire false = false := by
          rw [evalGates_getD_prefix _ _ _ (by omega), hfl]
        rw [hreval _ hlen1 hfl1 idx' hidx' mask hmask]
        congr 2
        apply Finset.sum_congr rfl; intro r _
        split_ifs
        · congr 1
          have hwB : (rest[idx']'hidx')[r.val]'r.isLt < base.length := by
            rw [hblen]
            exact hws _ (List.mem_cons_of_mem blk (List.getElem_mem hidx')) _ (List.getElem_mem r.isLt)
          rw [evalGates_getD_prefix c0.1 base _ hwB]
        · rfl

lemma exists_bits_mask (m : Nat) (b : Fin m → Bool) :
    ∃ mask : Nat, mask < 2 ^ m ∧ ∀ r : Fin m, mask.testBit (m - 1 - r.val) = b r := by
  induction m with
  | zero => exact ⟨0, by simp, fun r => Fin.elim0 r⟩
  | succ m ih =>
    obtain ⟨mask0, hm0, hb0⟩ := ih (fun r : Fin m => b r.succ)
    refine ⟨(if b 0 then 2 ^ m else 0) + mask0, ?_, ?_⟩
    · rw [pow_succ]; split_ifs <;> omega
    · intro r
      cases r using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
        by_cases h0 : b 0 = true
        · simp only [h0, ↓reduceIte]
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (2 ^ m + mask0) / 2 ^ m = 1 := by
            have h1 : 2 ^ m + mask0 = 2 ^ m * 1 + mask0 := by ring
            rw [h1, Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt hm0, add_zero]
          rw [hdiv]; rfl
        · have h0f : b 0 = false := by cases hb : b 0 <;> simp_all
          simp only [h0f, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact Nat.testBit_eq_false_of_lt hm0
      | succ r' =>
        have hidx : m + 1 - 1 - r'.succ.val = m - 1 - r'.val := by simp; omega
        rw [hidx]
        have hmod : ((if b 0 then 2 ^ m else 0) + mask0) % 2 ^ m = mask0 := by
          split_ifs
          · rw [Nat.add_mod_left, Nat.mod_eq_of_lt hm0]
          · rw [zero_add, Nat.mod_eq_of_lt hm0]
        have hlt : m - 1 - r'.val < m := by omega
        have h1 := Nat.testBit_mod_two_pow ((if b 0 then 2 ^ m else 0) + mask0) m (m - 1 - r'.val)
        rw [hmod, decide_eq_true hlt, Bool.true_and] at h1
        rw [← h1, hb0 r']

lemma poly_eval_circuit {t r : Nat} (ht : 100 ≤ t)
    [Fact (Nat.Prime 2)]
    (φ : GaloisField 2 t ≃ₗ[ZMod 2] (Fin t → ZMod 2))
    (c : Fin r → GaloisField 2 t) (B : Nat) (hB : t + 2 ≤ B) :
    let Bblk := t ^ 3
    let u := t / 4
    let C := (Bblk * t + u - 1) / u
    let M := (r + Bblk - 1) / Bblk
    ∃ (gs : List Gate) (outW : Nat),
      gs.length ≤ 5 * Bblk * t ^ 3 + C * (4 * 2 ^ u) + M * (t * (4 * C) + 5 * t ^ 3 + 4 * t) ∧
      outW < B + gs.length ∧
      FanInTwoList gs ∧
      ReadsBackFrom B gs ∧
      ∀ (j : Nat) (base : List Bool), base.length = B →
        (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
        base.getD t false = false → base.getD (t + 1) false = true →
        let xF : GaloisField 2 t := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
        (evalGates gs base).getD outW false =
          decide (φ (∑ i : Fin r, c i * xF ^ i.val) ⟨0, by omega⟩ = 1) := by
  intro Bblk u C M
  let F := GaloisField 2 t
  let structC : Fin t → Fin t → Fin t → ZMod 2 := fun i j l =>
    φ (φ.symm (Pi.single i 1) * φ.symm (Pi.single j 1)) l
  have hmul_F : ∀ (a b : F) (l : Fin t),
      φ (a * b) l = ∑ i : Fin t, ∑ j : Fin t, structC i j l * φ a i * φ b j := by
    intro a b l
    have ha : a = ∑ i : Fin t, φ a i • φ.symm (Pi.single i 1) := by
      apply φ.injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext i'; simp [Finset.sum_apply, Pi.single_apply]
    have hb : b = ∑ j : Fin t, φ b j • φ.symm (Pi.single j 1) := by
      apply φ.injective
      simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
      ext j'; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [ha, hb, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [structC]; ring
  let oneVec : Fin t → Nat := fun l => if φ 1 l = 1 then t + 1 else t
  let xVec : Fin t → Nat := fun l => l.val
  have hone_lt : ∀ l, oneVec l < B := fun l => by dsimp only [oneVec]; split_ifs <;> omega
  have hx_lt : ∀ l, xVec l < B := fun l => by dsimp only [xVec]; omega
  have hone_val : ∀ (base : List Bool), base.getD t false = false → base.getD (t + 1) false = true →
      ∀ l : Fin t, boolToZ2 (base.getD (oneVec l) false) = φ 1 l := by
    intro base hfl htr l
    dsimp only [oneVec]
    rcases zmod2_eq_zero_or_one (φ 1 l) with h0 | h1
    · rw [h0]; simp only [zero_ne_one, ↓reduceIte, hfl]; rfl
    · rw [h1]; simp only [↓reduceIte, htr]; rfl
  have hpows : ∃ (gs1 : List Gate) (pows : Fin (Bblk + 1) → (Fin t → Nat)),
      gs1.length ≤ Bblk * (5 * t ^ 3) ∧
      (∀ s l, pows s l < B + gs1.length) ∧
      FanInTwoList gs1 ∧ ReadsBackFrom B gs1 ∧
      ∀ (j : Nat) (base : List Bool), base.length = B →
        (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
        base.getD t false = false → base.getD (t + 1) false = true →
        let xF : F := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
        ∀ (s : Fin (Bblk + 1)) (l : Fin t),
          (evalGates gs1 base).getD (pows s l) false = decide (φ (xF ^ s.val) l = 1) := by
    have haux : ∀ m : Nat, ∃ (gs1 : List Gate) (pows : Fin (m + 1) → (Fin t → Nat)),
        gs1.length ≤ m * (5 * t ^ 3) ∧
        (∀ s l, pows s l < B + gs1.length) ∧
        FanInTwoList gs1 ∧ ReadsBackFrom B gs1 ∧
        ∀ (j : Nat) (base : List Bool), base.length = B →
          (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
          base.getD t false = false → base.getD (t + 1) false = true →
          let xF : F := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
          ∀ (s : Fin (m + 1)) (l : Fin t),
            (evalGates gs1 base).getD (pows s l) false = decide (φ (xF ^ s.val) l = 1) := by
      intro m
      induction m with
      | zero =>
        refine ⟨[], fun _ => oneVec, by simp, fun _ l => hone_lt l, FanInTwoList_nil,
          ReadsBackFrom_nil B, ?_⟩
        intro j base _ _ hfl htr xF s l
        have hs0 : s.val = 0 := by omega
        simp only [evalGates, List.foldl_nil, hs0, pow_zero]
        rw [← z2ToBool_boolToZ2 (base.getD (oneVec l) false), hone_val base hfl htr l]
        rfl
      | succ m ih =>
        obtain ⟨gs0, pows0, hlen0, hlt0, hfit0, hrb0, heval0⟩ := ih
        set B0 := B + gs0.length
        have hx0 : ∀ l, xVec l < B0 := fun l => by have := hx_lt l; omega
        obtain ⟨hmlen, hmlt, hmfit, hmrb, hmeval⟩ :=
          mulVecGates_spec (by omega : 1 ≤ t) B0 t structC (pows0 ⟨m, by omega⟩) xVec
            (by omega) (hlt0 ⟨m, by omega⟩) hx0
        let resM := mulVecGates B0 t structC (pows0 ⟨m, by omega⟩) xVec
        let pows1 : Fin (m + 2) → (Fin t → Nat) := fun s =>
          if hs : s.val < m + 1 then pows0 ⟨s.val, hs⟩ else resM.2
        refine ⟨gs0 ++ resM.1, pows1, ?_, ?_, FanInTwoList_append hfit0 hmfit,
          ReadsBackFrom_append hrb0 hmrb, ?_⟩
        · rw [List.length_append]
          have : (m + 1) * (5 * t ^ 3) = m * (5 * t ^ 3) + 5 * t ^ 3 := by ring
          dsimp only [resM, B0] at hmlen ⊢; omega
        · intro s l
          rw [List.length_append]
          dsimp only [pows1]
          split_ifs with hs
          · have := hlt0 ⟨s.val, hs⟩ l; omega
          · have := hmlt l; dsimp only [resM, B0] at this ⊢; omega
        · intro j base hblen hbits hfl htr xF s l
          rw [evalGates_append]
          have hlen_b0 : (evalGates gs0 base).length = B0 := by rw [evalGates_length, hblen]
          dsimp only [pows1]
          split_ifs with hs
          · rw [evalGates_getD_prefix _ _ _ (by rw [hlen_b0]; exact hlt0 ⟨s.val, hs⟩ l)]
            exact heval0 j base hblen hbits hfl htr ⟨s.val, hs⟩ l
          · have hsm : s.val = m + 1 := by omega
            have hfl0 : (evalGates gs0 base).getD t false = false := by
              rw [evalGates_getD_prefix _ _ _ (by omega), hfl]
            rw [hmeval _ hlen_b0 hfl0 l, hsm, pow_succ]
            have h1 : ∀ i : Fin t, boolToZ2 ((evalGates gs0 base).getD (pows0 ⟨m, by omega⟩ i) false) =
                φ (xF ^ m) i := by
              intro i
              rw [heval0 j base hblen hbits hfl htr ⟨m, by omega⟩ i]
              exact boolToZ2_z2ToBool _
            have h2 : ∀ i : Fin t, boolToZ2 ((evalGates gs0 base).getD (xVec i) false) = φ xF i := by
              intro i
              dsimp only [xVec]
              rw [evalGates_getD_prefix _ _ _ (by omega), hbits i]
              have hφx : φ xF = fun i : Fin t => boolToZ2 (j.testBit i.val) :=
                LinearEquiv.apply_symm_apply φ _
              exact (congrFun hφx i).symm
            simp_rw [h1, h2]
            rw [← hmul_F (xF ^ m) xF l]
    exact haux Bblk
  obtain ⟨gs1, pows, h1len, h1lt, h1fit, h1rb, h1eval⟩ := hpows
  set B1 := B + gs1.length
  let basis : List Nat := (List.finRange Bblk).flatMap (fun s =>
    (List.finRange t).map (fun l => pows ⟨s.val, by omega⟩ l))
  have hbasis_len : basis.length = Bblk * t := by
    simp only [basis, List.length_flatMap, List.length_map, List.length_finRange,
      List.map_const', List.sum_replicate, smul_eq_mul]
  have hbasis_get : ∀ (s : Fin Bblk) (l : Fin t),
      basis[s.val * t + l.val]'(by
        rw [hbasis_len]
        have h1 : (s.val + 1) * t ≤ Bblk * t := Nat.mul_le_mul_right t (by omega)
        have h2 : (s.val + 1) * t = s.val * t + t := by ring
        have := l.isLt; omega) = pows ⟨s.val, by omega⟩ l := by
    intro s l
    have haux : ∀ (xs : List (Fin Bblk)) (idx : Nat) (hidx : idx < xs.length),
        (xs.flatMap (fun a => (List.finRange t).map (fun b => pows ⟨a.val, by omega⟩ b)))[idx * t + l.val]'(by
          have hlen : (xs.flatMap (fun a => (List.finRange t).map (fun b => pows ⟨a.val, by omega⟩ b))).length =
              xs.length * t := by
            simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
              List.sum_replicate, smul_eq_mul]
          rw [hlen]
          have h1 : (idx + 1) * t ≤ xs.length * t := Nat.mul_le_mul_right t (by omega)
          have h2 : (idx + 1) * t = idx * t + t := by ring
          have := l.isLt; omega) = pows ⟨(xs[idx]'hidx).val, by omega⟩ l := by
      intro xs
      induction xs with
      | nil => intro idx hidx; simp at hidx
      | cons a rest ih =>
        intro idx hidx
        cases idx with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
          have hlt : l.val < ((List.finRange t).map (fun b => pows ⟨a.val, by omega⟩ b)).length := by simp
          rw [List.getElem_append_left hlt]
          simp
        | succ idx' =>
          simp only [List.length_cons] at hidx
          have hidx' : idx' < rest.length := by omega
          simp only [List.flatMap_cons, List.getElem_cons_succ]
          have hge : ((List.finRange t).map (fun b => pows ⟨a.val, by omega⟩ b)).length ≤ (idx' + 1) * t + l.val := by
            simp only [List.length_map, List.length_finRange]
            have : (idx' + 1) * t = idx' * t + t := by ring
            omega
          rw [List.getElem_append_right hge]
          have hsub : (idx' + 1) * t + l.val -
              ((List.finRange t).map (fun b => pows ⟨a.val, by omega⟩ b)).length = idx' * t + l.val := by
            simp only [List.length_map, List.length_finRange]
            have : (idx' + 1) * t = idx' * t + t := by ring
            omega
          simp_rw [hsub]
          exact ih idx' hidx'
    have h1 := haux (List.finRange Bblk) s.val (by simp)
    simpa using h1
  have hbasis_lt : ∀ w ∈ basis, w < B1 := by
    intro w hw
    simp only [basis, List.mem_flatMap, List.mem_map] at hw
    rcases hw with ⟨s, _, l, _, rfl⟩
    exact h1lt ⟨s.val, by omega⟩ l
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hCu_ge : Bblk * t ≤ C * u := by
    have hdiv := Nat.div_add_mod (Bblk * t + u - 1) u
    have hmod := Nat.mod_lt (Bblk * t + u - 1) hu_pos
    have hCeq : C = (Bblk * t + u - 1) / u := rfl
    have : u * C = C * u := mul_comm u C
    rw [← hCeq] at hdiv
    omega
  let blks := splitChunksAux u basis C
  obtain ⟨hblks_len, hblks_u, hblks_mem, hblks_get, hblks_rev⟩ := splitChunksAux_spec u basis C
  have hblks_w : ∀ blk ∈ blks, ∀ w ∈ blk, w < B1 := fun blk hblk w hw =>
    hbasis_lt w (hblks_mem blk hblk w hw)
  obtain ⟨h2len, h2wlen, h2wlt, h2fit, h2rb, h2eval⟩ :=
    mapXorSubsets_spec B1 t u blks (by omega) hblks_u hblks_w
  let res2 := mapXorSubsets B1 t blks
  set B2 := B1 + res2.1.length
  have hlin_lookup : ∀ (Bcur : Nat) (hBcur : B2 ≤ Bcur) (coeff : Fin Bblk → Fin t → ZMod 2),
      ∃ (gsL : List Gate) (outL : Nat),
        gsL.length ≤ 4 * C ∧
        outL < Bcur + gsL.length ∧
        FanInTwoList gsL ∧ ReadsBackFrom Bcur gsL ∧
        ∀ (j : Nat) (base : List Bool) (extra : List Gate),
          base.length = B → (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
          base.getD t false = false → base.getD (t + 1) false = true →
          (evalGates (gs1 ++ res2.1 ++ extra) base).length = Bcur →
          let xF : F := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
          (evalGates gsL (evalGates (gs1 ++ res2.1 ++ extra) base)).getD outL false =
            decide ((∑ s : Fin Bblk, ∑ l : Fin t, coeff s l * φ (xF ^ s.val) l) = 1) := by
    intro Bcur hBcur coeff
    have hex_mask : ∀ (cIdx : Fin C),
        let blk := blks[cIdx.val]'(by rw [hblks_len]; exact cIdx.isLt)
        ∃ mask : Nat, mask < 2 ^ blk.length ∧
          ∀ r : Fin blk.length,
            mask.testBit (blk.length - 1 - r.val) =
              decide (coeff ⟨(cIdx.val * u + r.val) / t, by
                have hlt := (hblks_get cIdx.val cIdx.isLt r.val r.isLt).1
                rw [hbasis_len] at hlt; rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt⟩
                ⟨(cIdx.val * u + r.val) % t, Nat.mod_lt _ (by omega)⟩ = 1) := by
      intro cIdx
      exact exists_bits_mask _ _
    let masks : Fin C → Nat := fun cIdx => Classical.choose (hex_mask cIdx)
    have hmasks_spec : ∀ cIdx : Fin C,
        let blk := blks[cIdx.val]'(by rw [hblks_len]; exact cIdx.isLt)
        masks cIdx < 2 ^ blk.length ∧
        ∀ r : Fin blk.length,
          (masks cIdx).testBit (blk.length - 1 - r.val) =
            decide (coeff ⟨(cIdx.val * u + r.val) / t, by
              have hlt := (hblks_get cIdx.val cIdx.isLt r.val r.isLt).1
              rw [hbasis_len] at hlt; rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt⟩
              ⟨(cIdx.val * u + r.val) % t, Nat.mod_lt _ (by omega)⟩ = 1) :=
      fun cIdx => Classical.choose_spec (hex_mask cIdx)
    let pickWs : List Nat := (List.finRange C).map (fun cIdx => (res2.2.getD cIdx.val []).getD (masks cIdx) 0)
    have hpick_len : pickWs.length = C := by simp [pickWs]
    have hpick_lt : ∀ w ∈ pickWs, w < Bcur := by
      intro w hw
      simp only [pickWs, List.mem_map, List.mem_finRange, true_and] at hw
      rcases hw with ⟨cIdx, rfl⟩
      have hc2 : cIdx.val < res2.2.length := by rw [h2wlen, hblks_len]; exact cIdx.isLt
      have htbl_mem : res2.2.getD cIdx.val [] ∈ res2.2 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2, Option.getD_some]
        exact List.getElem_mem hc2
      have htbl_len : (res2.2.getD cIdx.val []).length = 2 ^ (blks[cIdx.val]'(by rw [hblks_len]; exact cIdx.isLt)).length := by
        have haux_len : ∀ (B0 : Nat) (bs : List (List Nat)) (idx : Nat) (hidx : idx < bs.length),
            ((mapXorSubsets B0 t bs).2.getD idx []).length = 2 ^ (bs[idx]'hidx).length := by
          intro B0 bs
          induction bs generalizing B0 with
          | nil => intro idx hidx; simp at hidx
          | cons b tl iht =>
            intro idx hidx
            cases idx with
            | zero =>
              simp only [mapXorSubsets, List.getD_cons_zero, List.getElem_cons_zero]
              have h_len : (xorSubsets B0 t b).2.length = 2 ^ b.length := by
                clear iht hidx
                induction b with
                | nil => simp [xorSubsets]
                | cons a as iha =>
                  simp only [xorSubsets, List.length_append, List.length_cons, pow_succ]
                  have hml : ∀ (B' w' : Nat) (ps : List Nat), (mapXor2 B' w' ps).2.length = ps.length := by
                    intro B' w' ps; induction ps generalizing B' with
                    | nil => rfl
                    | cons p ps' ihp => simp [mapXor2, ihp]
                  rw [hml, iha]; omega
              exact h_len
            | succ idx' =>
              simp only [List.length_cons] at hidx
              simp only [mapXorSubsets, List.getD_cons_succ, List.getElem_cons_succ]
              exact iht _ idx' (by omega)
        exact haux_len B1 blks cIdx.val (by rw [hblks_len]; exact cIdx.isLt)
      set tbl := res2.2.getD cIdx.val []
      have hm_lt : masks cIdx < tbl.length := by
        dsimp only [tbl]; rw [htbl_len]; exact (hmasks_spec cIdx).1
      have hw_mem : tbl.getD (masks cIdx) 0 ∈ tbl := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
        exact List.getElem_mem hm_lt
      exact Nat.lt_of_lt_of_le (h2wlt _ htbl_mem _ hw_mem) hBcur
    obtain ⟨hclen, hcout, hcfit, hcrb, hceval⟩ :=
      xorChainAux_spec Bcur t pickWs (by omega) hpick_lt
    refine ⟨(xorChainAux Bcur t pickWs).1, (xorChainAux Bcur t pickWs).2,
      by rw [hclen, hpick_len], hcout, hcfit, hcrb, ?_⟩
    intro j base extra hblen hbits hfl htr hexlen xF
    have hfl_cur : (evalGates (gs1 ++ res2.1 ++ extra) base).getD t false = false := by
      rw [evalGates_getD_prefix _ _ _ (by omega), hfl]
    rw [hceval _ hexlen, hfl_cur]
    rw [show boolToZ2 false = 0 from rfl, zero_add]
    have hlen12 : (evalGates (gs1 ++ res2.1) base).length = B2 := by
      rw [evalGates_length, hblen, List.length_append]; omega
    have hlen1 : (evalGates gs1 base).length = B1 := by rw [evalGates_length, hblen]
    have hfl1 : (evalGates gs1 base).getD t false = false := by
      rw [evalGates_getD_prefix _ _ _ (by omega), hfl]
    have hpick_val : ∀ cIdx : Fin C,
        boolToZ2 ((evalGates (gs1 ++ res2.1 ++ extra) base).getD
          ((res2.2.getD cIdx.val []).getD (masks cIdx) 0) false) =
        ∑ r : Fin (blks[cIdx.val]'(by rw [hblks_len]; exact cIdx.isLt)).length,
          coeff ⟨(cIdx.val * u + r.val) / t, by
              have hlt := (hblks_get cIdx.val cIdx.isLt r.val r.isLt).1
              rw [hbasis_len] at hlt; rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt⟩
            ⟨(cIdx.val * u + r.val) % t, Nat.mod_lt _ (by omega)⟩ *
          φ (xF ^ ((cIdx.val * u + r.val) / t)) ⟨(cIdx.val * u + r.val) % t, Nat.mod_lt _ (by omega)⟩ := by
      intro cIdx
      have hwB2 : (res2.2.getD cIdx.val []).getD (masks cIdx) 0 < B2 := by
        have hc2 : cIdx.val < res2.2.length := by rw [h2wlen, hblks_len]; exact cIdx.isLt
        have htbl_mem : res2.2.getD cIdx.val [] ∈ res2.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc2, Option.getD_some]
          exact List.getElem_mem hc2
        have htbl_len : (res2.2.getD cIdx.val []).length = 2 ^ (blks[cIdx.val]'(by rw [hblks_len]; exact cIdx.isLt)).length := by
          have haux_len : ∀ (B0 : Nat) (bs : List (List Nat)) (idx : Nat) (hidx : idx < bs.length),
              ((mapXorSubsets B0 t bs).2.getD idx []).length = 2 ^ (bs[idx]'hidx).length := by
            intro B0 bs
            induction bs generalizing B0 with
            | nil => intro idx hidx; simp at hidx
            | cons b tl iht =>
              intro idx hidx
              cases idx with
              | zero =>
                simp only [mapXorSubsets, List.getD_cons_zero, List.getElem_cons_zero]
                clear iht hidx
                induction b with
                | nil => simp [xorSubsets]
                | cons a as iha =>
                  simp only [xorSubsets, List.length_append, List.length_cons, pow_succ]
                  have hml : ∀ (B' w' : Nat) (ps : List Nat), (mapXor2 B' w' ps).2.length = ps.length := by
                    intro B' w' ps; induction ps generalizing B' with
                    | nil => rfl
                    | cons p ps' ihp => simp [mapXor2, ihp]
                  rw [hml, iha]; omega
              | succ idx' =>
                simp only [List.length_cons] at hidx
                simp only [mapXorSubsets, List.getD_cons_succ, List.getElem_cons_succ]
                exact iht _ idx' (by omega)
          exact haux_len B1 blks cIdx.val (by rw [hblks_len]; exact cIdx.isLt)
        set tbl := res2.2.getD cIdx.val []
        have hm_lt : masks cIdx < tbl.length := by
          dsimp only [tbl]; rw [htbl_len]; exact (hmasks_spec cIdx).1
        have hw_mem : tbl.getD (masks cIdx) 0 ∈ tbl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm_lt, Option.getD_some]
          exact List.getElem_mem hm_lt
        exact h2wlt _ htbl_mem _ hw_mem
      rw [evalGates_append (gs1 ++ res2.1) extra base,
        evalGates_getD_prefix extra _ _ (by rw [hlen12]; exact hwB2),
        evalGates_append gs1 res2.1 base,
        h2eval _ hlen1 hfl1 cIdx.val (by rw [hblks_len]; exact cIdx.isLt) (masks cIdx) (hmasks_spec cIdx).1,
        show boolToZ2 (decide _) = _ from boolToZ2_z2ToBool _]
      apply Finset.sum_congr rfl; intro r _
      rw [(hmasks_spec cIdx).2 r]
      have hblkg := hblks_get cIdx.val cIdx.isLt r.val r.isLt
      have hidx_lt : cIdx.val * u + r.val < Bblk * t := by rw [← hbasis_len]; exact hblkg.1
      set s_idx : Fin Bblk := ⟨(cIdx.val * u + r.val) / t, by rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hidx_lt⟩
      set l_idx : Fin t := ⟨(cIdx.val * u + r.val) % t, Nat.mod_lt _ (by omega)⟩
      have hmul_add : s_idx.val * t + l_idx.val = cIdx.val * u + r.val := by
        have := Nat.div_add_mod (cIdx.val * u + r.val) t
        dsimp only [s_idx, l_idx]; rw [Nat.mul_comm]; exact this
      have hw_eq : (blks[cIdx.val]'(by rw [hblks_len]; exact cIdx.isLt))[r.val]'r.isLt =
          pows ⟨s_idx.val, by omega⟩ l_idx := by
        rw [hblkg.2 hblkg.1]
        have hbg := hbasis_get s_idx l_idx
        simpa [hmul_add] using hbg
      rw [hw_eq, h1eval j base hblen hbits hfl htr ⟨s_idx.val, by omega⟩ l_idx,
        show boolToZ2 (decide _) = _ from boolToZ2_z2ToBool _]
      rcases zmod2_eq_zero_or_one (coeff s_idx l_idx) with h0 | h1
      · simp [h0, s_idx, l_idx, xF]
      · simp [h1, s_idx, l_idx, xF]
    have hsum_eq : (pickWs.map (fun w => boolToZ2 ((evalGates (gs1 ++ res2.1 ++ extra) base).getD w false))).sum =
        ∑ s : Fin Bblk, ∑ l : Fin t, coeff s l * φ (xF ^ s.val) l := by
      simp only [pickWs, List.map_map]
      have hlist_sum : (((List.finRange C).map (fun cIdx =>
          boolToZ2 ((evalGates (gs1 ++ res2.1 ++ extra) base).getD
            ((res2.2.getD cIdx.val []).getD (masks cIdx) 0) false)))).sum =
          ∑ cIdx : Fin C, boolToZ2 ((evalGates (gs1 ++ res2.1 ++ extra) base).getD
            ((res2.2.getD cIdx.val []).getD (masks cIdx) 0) false) := by
        rw [← List.sum_toFinset _ (List.nodup_finRange C)]
        have hfs : (List.finRange C).toFinset = Finset.univ := by ext x; simp
        rw [hfs]
      change (((List.finRange C).map (fun cIdx =>
          boolToZ2 ((evalGates (gs1 ++ res2.1 ++ extra) base).getD
            ((res2.2.getD cIdx.val []).getD (masks cIdx) 0) false)))).sum = _
      rw [hlist_sum]
      simp_rw [hpick_val]
      rw [Finset.sum_sigma', ← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun p _ =>
        (⟨(p.1.val * u + p.2.val) / t, by
          have hlt := (hblks_get p.1.val p.1.isLt p.2.val p.2.isLt).1
          rw [hbasis_len] at hlt; rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt⟩,
         ⟨(p.1.val * u + p.2.val) % t, Nat.mod_lt _ (by omega)⟩)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 _ p2 _ heq
        have hdiv : (p1.1.val * u + p1.2.val) / t = (p2.1.val * u + p2.2.val) / t :=
          congrArg (fun q : Fin Bblk × Fin t => q.1.val) heq
        have hmod : (p1.1.val * u + p1.2.val) % t = (p2.1.val * u + p2.2.val) % t :=
          congrArg (fun q : Fin Bblk × Fin t => q.2.val) heq
        have hsame : p1.1.val * u + p1.2.val = p2.1.val * u + p2.2.val := by
          have h1 := Nat.div_add_mod (p1.1.val * u + p1.2.val) t
          have h2 := Nat.div_add_mod (p2.1.val * u + p2.2.val) t
          rw [hdiv, hmod] at h1
          omega
        have hr1 : p1.2.val < u := Nat.lt_of_lt_of_le p1.2.isLt (hblks_u _ (List.getElem_mem _))
        have hr2 : p2.2.val < u := Nat.lt_of_lt_of_le p2.2.isLt (hblks_u _ (List.getElem_mem _))
        have hc_eq : p1.1.val = p2.1.val := by
          have d1 : (p1.1.val * u + p1.2.val) / u = p1.1.val := by
            rw [Nat.mul_comm p1.1.val u, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt hr1, add_zero]
          have d2 : (p2.1.val * u + p2.2.val) / u = p2.1.val := by
            rw [Nat.mul_comm p2.1.val u, Nat.mul_add_div hu_pos, Nat.div_eq_of_lt hr2, add_zero]
          rw [hsame] at d1
          omega
        have hmul_eq : p1.1.val * u = p2.1.val * u := congrArg (· * u) hc_eq
        have h2_val : p1.2.val = p2.2.val := by omega
        have h1_fin : p1.1 = p2.1 := Fin.ext hc_eq
        cases p1 with | mk a1 b1 =>
        cases p2 with | mk a2 b2 =>
        dsimp only at h1_fin h2_val
        subst h1_fin
        congr 1
        exact Fin.ext h2_val
      · intro q _
        set idx := q.1.val * t + q.2.val
        have hidx_lt : idx < basis.length := by
          rw [hbasis_len]
          have h1 : (q.1.val + 1) * t ≤ Bblk * t := Nat.mul_le_mul_right t (by omega)
          have h2 : (q.1.val + 1) * t = q.1.val * t + t := by ring
          have := q.2.isLt; omega
        have hidx_Cu : idx < C * u := Nat.lt_of_lt_of_le (by rw [← hbasis_len]; exact hidx_lt) hCu_ge
        obtain ⟨hc_ok, hr_ok, _⟩ := hblks_rev idx hidx_lt hidx_Cu hu_pos
        refine ⟨⟨⟨idx / u, hc_ok⟩, ⟨idx % u, hr_ok⟩⟩, Finset.mem_univ _, ?_⟩
        have hmul_u : idx / u * u + idx % u = idx := by
          have := Nat.div_add_mod idx u; rw [Nat.mul_comm]; exact this
        apply Prod.ext <;> apply Fin.ext <;> dsimp only
        · rw [hmul_u]
          dsimp only [idx]
          rw [Nat.mul_comm q.1.val t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt q.2.isLt, add_zero]
        · rw [hmul_u]
          dsimp only [idx]
          rw [Nat.mul_comm q.1.val t, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
      · intro _ _; rfl
    rw [hsum_eq]
  let cExt : Nat → F := fun i => if hi : i < r then c ⟨i, hi⟩ else 0
  have hhorner : ∀ (m shift : Nat) (Bcur : Nat) (hBcur : B2 ≤ Bcur),
      ∃ (gsH : List Gate) (outVec : Fin t → Nat),
        gsH.length ≤ m * (t * (4 * C) + 5 * t ^ 3 + 4 * t) ∧
        (∀ l, outVec l < Bcur + gsH.length) ∧
        FanInTwoList gsH ∧ ReadsBackFrom Bcur gsH ∧
        ∀ (j : Nat) (base : List Bool) (extra : List Gate),
          base.length = B → (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
          base.getD t false = false → base.getD (t + 1) false = true →
          (evalGates (gs1 ++ res2.1 ++ extra) base).length = Bcur →
          let xF : F := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
          ∀ l : Fin t,
            (evalGates gsH (evalGates (gs1 ++ res2.1 ++ extra) base)).getD (outVec l) false =
              decide (φ (∑ q ∈ Finset.range m,
                (∑ s : Fin Bblk, cExt ((shift + q) * Bblk + s.val) * xF ^ s.val) * (xF ^ Bblk) ^ q) l = 1) := by
    intro m
    induction m with
    | zero =>
      intro shift Bcur hBcur
      refine ⟨[], fun _ => t, by simp, fun _ => by simp only [List.length_nil, add_zero]; omega,
        FanInTwoList_nil, ReadsBackFrom_nil Bcur, ?_⟩
      intro j base extra hblen _ hfl _ _ _ l
      change (evalGates (gs1 ++ res2.1 ++ extra) base).getD t false =
        decide (φ (∑ q ∈ Finset.range 0, _) l = 1)
      rw [evalGates_getD_prefix _ _ _ (by rw [hblen]; omega), hfl]
      simp
    | succ m ih =>
      intro shift Bcur hBcur
      have hP_block : ∃ (gsP : List Gate) (pVec : Fin t → Nat),
          gsP.length ≤ t * (4 * C) ∧
          (∀ l, pVec l < Bcur + gsP.length) ∧
          FanInTwoList gsP ∧ ReadsBackFrom Bcur gsP ∧
          ∀ (j : Nat) (base : List Bool) (extra : List Gate),
            base.length = B → (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
            base.getD t false = false → base.getD (t + 1) false = true →
            (evalGates (gs1 ++ res2.1 ++ extra) base).length = Bcur →
            let xF : F := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
            ∀ l : Fin t,
              (evalGates gsP (evalGates (gs1 ++ res2.1 ++ extra) base)).getD (pVec l) false =
                decide (φ (∑ s : Fin Bblk, cExt (shift * Bblk + s.val) * xF ^ s.val) l = 1) := by
        have hbit_aux : ∀ (ls : List (Fin t)) (B0 : Nat) (hB0 : B2 ≤ B0),
            ∃ (gsB : List Gate) (wsB : List Nat),
              gsB.length ≤ ls.length * (4 * C) ∧
              wsB.length = ls.length ∧
              (∀ w ∈ wsB, w < B0 + gsB.length) ∧
              FanInTwoList gsB ∧ ReadsBackFrom B0 gsB ∧
              ∀ (j : Nat) (base : List Bool) (extra : List Gate),
                base.length = B → (∀ i : Fin t, base.getD i.val false = j.testBit i.val) →
                base.getD t false = false → base.getD (t + 1) false = true →
                (evalGates (gs1 ++ res2.1 ++ extra) base).length = B0 →
                let xF : F := φ.symm (fun i : Fin t => boolToZ2 (j.testBit i.val))
                ∀ idx (hidx : idx < ls.length),
                  (evalGates gsB (evalGates (gs1 ++ res2.1 ++ extra) base)).getD (wsB.getD idx 0) false =
                    decide (φ (∑ s : Fin Bblk, cExt (shift * Bblk + s.val) * xF ^ s.val) (ls[idx]'hidx) = 1) := by
          intro ls
          induction ls with
          | nil =>
            intro B0 _
            refine ⟨[], [], by simp, rfl, by simp, FanInTwoList_nil, ReadsBackFrom_nil B0, ?_⟩
            intro _ _ _ _ _ _ _ _ _ idx hidx; simp at hidx
          | cons l rest ihl =>
            intro B0 hB0
            let coeff : Fin Bblk → Fin t → ZMod 2 := fun s μ =>
              φ (cExt (shift * Bblk + s.val) * φ.symm (Pi.single μ 1)) l
            obtain ⟨gsL, outL, hLlen, hLout, hLfit, hLrb, hLeval⟩ := hlin_lookup B0 hB0 coeff
            obtain ⟨gsR, wsR, hRlen, hRwlen, hRlt, hRfit, hRrb, hReval⟩ :=
              ihl (B0 + gsL.length) (by omega)
            refine ⟨gsL ++ gsR, outL :: wsR, ?_, by simp [hRwlen], ?_,
              FanInTwoList_append hLfit hRfit, ReadsBackFrom_append hLrb hRrb, ?_⟩
            · rw [List.length_append, List.length_cons]
              have : (rest.length + 1) * (4 * C) = rest.length * (4 * C) + 4 * C := by ring
              omega
            · intro w hw
              rw [List.length_append]
              rcases List.mem_cons.mp hw with rfl | hwr
              · omega
              · have := hRlt w hwr; omega
            · intro j base extra hblen hbits hfl htr hexlen xF idx hidx
              rw [evalGates_append]
              have hlen_L : (evalGates gsL (evalGates (gs1 ++ res2.1 ++ extra) base)).length = B0 + gsL.length := by
                rw [evalGates_length, hexlen]
              cases idx with
              | zero =>
                simp only [List.getD_cons_zero, List.getElem_cons_zero]
                rw [evalGates_getD_prefix _ _ _ (by rw [hlen_L]; exact hLout),
                  hLeval j base extra hblen hbits hfl htr hexlen]
                apply congrArg (fun z : ZMod 2 => decide (z = 1))
                rw [map_sum, Finset.sum_apply]
                apply Finset.sum_congr rfl; intro s _
                have hxs : xF ^ s.val = ∑ μ : Fin t, φ (xF ^ s.val) μ • φ.symm (Pi.single μ 1) := by
                  apply φ.injective
                  simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
                  ext μ'; simp [Finset.sum_apply, Pi.single_apply]
                conv_rhs => rw [hxs]
                simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finset.sum_apply,
                  Pi.smul_apply, smul_eq_mul]
                apply Finset.sum_congr rfl; intro μ _
                dsimp only [coeff]; ring
              | succ idx' =>
                simp only [List.length_cons] at hidx
                have hidx' : idx' < rest.length := by omega
                simp only [List.getD_cons_succ, List.getElem_cons_succ]
                have hexlen2 : (evalGates (gs1 ++ res2.1 ++ (extra ++ gsL)) base).length = B0 + gsL.length := by
                  rw [← List.append_assoc, evalGates_append, evalGates_length, hexlen]
                have heq_ev : evalGates gsL (evalGates (gs1 ++ res2.1 ++ extra) base) =
                    evalGates (gs1 ++ res2.1 ++ (extra ++ gsL)) base := by
                  symm; rw [← List.append_assoc, evalGates_append]
                rw [heq_ev]
                exact hReval j base (extra ++ gsL) hblen hbits hfl htr hexlen2 idx' hidx'
        obtain ⟨gsB, wsB, hBlen, hBwlen, hBlt, hBfit, hBrb, hBeval⟩ := hbit_aux (List.finRange t) Bcur hBcur
        refine ⟨gsB, fun l => wsB.getD l.val 0, by simpa using hBlen, ?_, hBfit, hBrb, ?_⟩
        · intro l
          have hl : l.val < wsB.length := by rw [hBwlen]; simp
          have hmem : wsB.getD l.val 0 ∈ wsB := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
            exact List.getElem_mem hl
          exact hBlt _ hmem
        · intro j base extra hblen hbits hfl htr hexlen xF l
          have hl : l.val < (List.finRange t).length := by simp
          have h1 := hBeval j base extra hblen hbits hfl htr hexlen l.val hl
          simpa using h1
      obtain ⟨gsP, pVec, hPlen, hPlt, hPfit, hPrb, hPeval⟩ := hP_block
      set B_P := Bcur + gsP.length
      obtain ⟨gsRec, recVec, hReclen, hReclt, hRecfit, hRecrb, hReceval⟩ := ih (shift + 1) B_P (by omega)
      set B_R := B_P + gsRec.length
      have hy_lt : ∀ l, pows ⟨Bblk, by omega⟩ l < B_R := fun l => by
        have := h1lt ⟨Bblk, by omega⟩ l; omega
      obtain ⟨hMlen, hMlt, hMfit, hMrb, hMeval⟩ :=
        mulVecGates_spec (by omega : 1 ≤ t) B_R t structC recVec (pows ⟨Bblk, by omega⟩)
          (by omega) hReclt hy_lt
      let resM := mulVecGates B_R t structC recVec (pows ⟨Bblk, by omega⟩)
      set B_M := B_R + resM.1.length
      have hp_lt_M : ∀ l, pVec l < B_M := fun l => by have := hPlt l; omega
      obtain ⟨hAlen, hAwlen, hAlt, hAfit, hArb, hAeval⟩ :=
        addVecAux_spec B_M pVec resM.2 (List.finRange t) hp_lt_M hMlt
      let resA := addVecAux B_M pVec resM.2 (List.finRange t)
      refine ⟨gsP ++ gsRec ++ resM.1 ++ resA.1, fun l => resA.2.getD l.val 0, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_append]
        have hstep : (m + 1) * (t * (4 * C) + 5 * t ^ 3 + 4 * t) =
            m * (t * (4 * C) + 5 * t ^ 3 + 4 * t) + (t * (4 * C) + 5 * t ^ 3 + 4 * t) := by ring
        have hMlen' : resM.1.length ≤ 5 * t ^ 3 := hMlen
        have hAlen' : resA.1.length = 4 * t := by simpa using hAlen
        omega
      · intro l
        have hl : l.val < resA.2.length := by rw [hAwlen]; simp
        have hmem : resA.2.getD l.val 0 ∈ resA.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
          exact List.getElem_mem hl
        have hltA : resA.2.getD l.val 0 < B_M + resA.1.length := hAlt _ hmem
        simp only [List.length_append]; omega
      · exact FanInTwoList_append (FanInTwoList_append (FanInTwoList_append hPfit hRecfit) hMfit) hAfit
      · have r1 := ReadsBackFrom_append hPrb hRecrb
        have hMrb' : ReadsBackFrom (Bcur + (gsP ++ gsRec).length) resM.1 := by
          rw [List.length_append, ← Nat.add_assoc]; exact hMrb
        have r2 := ReadsBackFrom_append r1 hMrb'
        have hArb' : ReadsBackFrom (Bcur + (gsP ++ gsRec ++ resM.1).length) resA.1 := by
          rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]; exact hArb
        exact ReadsBackFrom_append r2 hArb'
      · intro j base extra hblen hbits hfl htr hexlen xF l
        set w0 := evalGates (gs1 ++ res2.1 ++ extra) base
        set w1 := evalGates gsP w0
        set w2 := evalGates gsRec w1
        set w3 := evalGates resM.1 w2
        have hw1_len : w1.length = B_P := by rw [evalGates_length, hexlen]
        have hw2_len : w2.length = B_R := by rw [evalGates_length, hw1_len]
        have hw3_len : w3.length = B_M := by rw [evalGates_length, hw2_len]
        have heval_chain : evalGates (gsP ++ gsRec ++ resM.1 ++ resA.1) w0 = evalGates resA.1 w3 := by
          simp only [evalGates_append, w1, w2, w3]
        rw [heval_chain]
        have hl_fr : l.val < (List.finRange t).length := by simp
        rw [hAeval w3 hw3_len l.val hl_fr]
        have hget_l : (List.finRange t)[l.val]'hl_fr = l := by simp
        rw [hget_l]
        have hp_val : boolToZ2 (w3.getD (pVec l) false) =
            φ (∑ s : Fin Bblk, cExt (shift * Bblk + s.val) * xF ^ s.val) l := by
          rw [evalGates_getD_prefix resM.1 w2 _ (by rw [hw2_len]; have := hPlt l; omega),
            evalGates_getD_prefix gsRec w1 _ (by rw [hw1_len]; exact hPlt l),
            hPeval j base extra hblen hbits hfl htr hexlen l]
          exact boolToZ2_z2ToBool _
        have hrec_val : ∀ i : Fin t, boolToZ2 (w2.getD (recVec i) false) =
            φ (∑ q ∈ Finset.range m,
              (∑ s : Fin Bblk, cExt ((shift + 1 + q) * Bblk + s.val) * xF ^ s.val) * (xF ^ Bblk) ^ q) i := by
          intro i
          have hw1_eq : w1 = evalGates (gs1 ++ res2.1 ++ (extra ++ gsP)) base := by
            simp only [w1, w0, ← List.append_assoc, evalGates_append]
          have hw1_ex : (evalGates (gs1 ++ res2.1 ++ (extra ++ gsP)) base).length = B_P := by
            rw [← hw1_eq]; exact hw1_len
          dsimp only [w2]; rw [hw1_eq]
          rw [hReceval j base (extra ++ gsP) hblen hbits hfl htr hw1_ex i]
          exact boolToZ2_z2ToBool _
        have hy_val : ∀ i : Fin t, boolToZ2 (w2.getD (pows ⟨Bblk, by omega⟩ i) false) = φ (xF ^ Bblk) i := by
          intro i
          have hw2_eq : w2 = evalGates (res2.1 ++ extra ++ gsP ++ gsRec) (evalGates gs1 base) := by
            simp only [w2, w1, w0, evalGates_append]
          rw [hw2_eq, evalGates_getD_prefix _ _ _ (by rw [evalGates_length, hblen]; exact h1lt ⟨Bblk, by omega⟩ i),
            h1eval j base hblen hbits hfl htr ⟨Bblk, by omega⟩ i]
          exact boolToZ2_z2ToBool _
        have hfl2 : w2.getD t false = false := by
          have hw2_eq : w2 = evalGates (gs1 ++ res2.1 ++ extra ++ gsP ++ gsRec) base := by
            simp only [w2, w1, w0, evalGates_append]
          rw [hw2_eq, evalGates_getD_prefix _ _ _ (by omega), hfl]
        have hm_val : boolToZ2 (w3.getD (resM.2 l) false) =
            φ ((∑ q ∈ Finset.range m,
              (∑ s : Fin Bblk, cExt ((shift + 1 + q) * Bblk + s.val) * xF ^ s.val) * (xF ^ Bblk) ^ q) *
              xF ^ Bblk) l := by
          dsimp only [w3]
          rw [hMeval w2 hw2_len hfl2 l, show boolToZ2 (decide _) = _ from boolToZ2_z2ToBool _]
          simp_rw [hrec_val, hy_val]
          exact (hmul_F _ _ l).symm
        rw [hp_val, hm_val, ← Pi.add_apply, ← map_add]
        apply congrArg (fun z => decide (φ z l = 1))
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_zero, Finset.sum_mul, add_comm]
        congr 1
        apply Finset.sum_congr rfl; intro q _
        have hq_eq : shift + (q + 1) = shift + 1 + q := by omega
        rw [hq_eq, pow_succ, mul_assoc]
  obtain ⟨gsH, outVec, hHlen, hHlt, hHfit, hHrb, hHeval⟩ := hhorner M 0 B2 (le_refl B2)
  refine ⟨gs1 ++ res2.1 ++ gsH, outVec ⟨0, by omega⟩, ?_, ?_,
    FanInTwoList_append (FanInTwoList_append h1fit h2fit) hHfit, ?_, ?_⟩
  · simp only [List.length_append]
    have h2len' : res2.1.length ≤ C * (4 * 2 ^ u) := by rw [← hblks_len]; exact h2len
    have h1mul : Bblk * (5 * t ^ 3) = 5 * Bblk * t ^ 3 := by ring
    omega
  · simp only [List.length_append]; have := hHlt ⟨0, by omega⟩; omega
  · have r1 := ReadsBackFrom_append h1rb h2rb
    exact ReadsBackFrom_append r1 (by simpa [List.length_append, Nat.add_assoc, B2, B1] using hHrb)
  · intro j base hblen hbits hfl htr xF
    rw [evalGates_append]
    have hex : (evalGates (gs1 ++ res2.1 ++ []) base).length = B2 := by
      simp only [List.append_nil, evalGates_length, hblen, List.length_append]; omega
    have h1 := hHeval j base [] hblen hbits hfl htr hex ⟨0, by omega⟩
    simp only [List.append_nil, zero_add] at h1
    rw [h1]
    apply congrArg (fun z => decide (φ z ⟨0, by omega⟩ = 1))
    have hMB_ge : r ≤ M * Bblk := by
      have hBpos : 0 < Bblk := Nat.pow_pos (by omega)
      have hdiv := Nat.div_add_mod (r + Bblk - 1) Bblk
      have hmod := Nat.mod_lt (r + Bblk - 1) hBpos
      have hMeq : M = (r + Bblk - 1) / Bblk := rfl
      have : Bblk * M = M * Bblk := mul_comm Bblk M
      rw [← hMeq] at hdiv
      omega
    have hreidx : ∑ q ∈ Finset.range M,
        (∑ s : Fin Bblk, cExt (q * Bblk + s.val) * xF ^ s.val) * (xF ^ Bblk) ^ q =
        ∑ i ∈ Finset.range (M * Bblk), cExt i * xF ^ i := by
      have h1 : ∀ q ∈ Finset.range M,
          (∑ s : Fin Bblk, cExt (q * Bblk + s.val) * xF ^ s.val) * (xF ^ Bblk) ^ q =
          ∑ s : Fin Bblk, cExt (q * Bblk + s.val) * xF ^ (q * Bblk + s.val) := by
        intro q _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro s _
        rw [mul_assoc, ← pow_mul, ← pow_add, mul_comm Bblk q, add_comm]
      rw [Finset.sum_congr rfl h1]
      symm
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun i _ => (i / Bblk, ⟨i % Bblk, Nat.mod_lt _ (Nat.pow_pos (by omega))⟩)) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range, Finset.mem_product, Finset.mem_univ, and_true] at hi ⊢
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by omega))]; exact hi
      · intro i1 _ i2 _ heq
        have hd : i1 / Bblk = i2 / Bblk := congrArg Prod.fst heq
        have hm : i1 % Bblk = i2 % Bblk := congrArg (fun p => p.2.val) heq
        have h1 := Nat.div_add_mod i1 Bblk
        have h2 := Nat.div_add_mod i2 Bblk
        rw [hd, hm] at h1
        omega
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hp
        refine ⟨p.1 * Bblk + p.2.val, Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : (p.1 + 1) * Bblk ≤ M * Bblk := Nat.mul_le_mul_right Bblk (by omega)
          have h2 : (p.1 + 1) * Bblk = p.1 * Bblk + Bblk := by ring
          have := p.2.isLt; omega
        · apply Prod.ext
          · dsimp only; rw [Nat.mul_comm p.1 Bblk, Nat.mul_add_div (Nat.pow_pos (by omega)),
              Nat.div_eq_of_lt p.2.isLt, add_zero]
          · apply Fin.ext; dsimp only; rw [Nat.mul_comm p.1 Bblk, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
      · intro i _
        dsimp only
        have hm : i / Bblk * Bblk + i % Bblk = i := by
          have := Nat.div_add_mod i Bblk; rw [Nat.mul_comm]; exact this
        rw [hm]
    rw [hreidx]
    rw [← Finset.sum_subset (Finset.range_mono hMB_ge)]
    · have hsum_f : ∑ i : Fin r, c i * xF ^ i.val = ∑ i : Fin r, cExt i.val * xF ^ i.val := by
        apply Finset.sum_congr rfl; intro i _; simp [cExt, i.isLt]
      rw [hsum_f, Fin.sum_univ_eq_sum_range (fun i => cExt i * xF ^ i)]
    · intro i _ hnot
      have hge : ¬ i < r := by simpa [Finset.mem_range] using hnot
      simp [cExt, hge]

lemma exists_advice_prefix {k : Nat} (S : Finset (Fin k)) (Ladv : Nat) (hL : Ladv ≤ k - S.card) :
    ∃ L0 ≤ k, (Finset.univ.filter (fun j : Fin k => j.val < L0 ∧ j ∉ S)).card = Ladv := by
  let f : Nat → Nat := fun n => (Finset.univ.filter (fun j : Fin k => j.val < n ∧ j ∉ S)).card
  have hf0 : f 0 = 0 := by simp [f]
  have hfk : f k = k - S.card := by
    have heq : Finset.univ.filter (fun j : Fin k => j.val < k ∧ j ∉ S) = Finset.univ \ S := by
      ext j; simp [j.isLt]
    simp only [f, heq, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hf_step : ∀ n < k, f (n + 1) ≤ f n + 1 := by
    intro n hn
    have hsub : Finset.univ.filter (fun j : Fin k => j.val < n + 1 ∧ j ∉ S) ⊆
        insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin k => j.val < n ∧ j ∉ S)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
      by_cases hlt : j.val < n
      · exact Or.inr ⟨hlt, hj.2⟩
      · exact Or.inl (Fin.ext (by dsimp only; omega))
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  have haux : ∀ n ≤ k, Ladv ≤ f n → ∃ L0 ≤ n, f L0 = Ladv := by
    intro n
    induction n with
    | zero => intro _ hle; exact ⟨0, le_refl 0, by omega⟩
    | succ n ih =>
      intro hnk hle
      by_cases hprev : Ladv ≤ f n
      · obtain ⟨L0, hL0n, hEq⟩ := ih (by omega) hprev
        exact ⟨L0, by omega, hEq⟩
      · have hstep := hf_step n (by omega)
        exact ⟨n + 1, le_refl _, by omega⟩
  exact haux k (le_refl k) (by rw [hfk]; exact hL)

lemma poly_subspace_properties {k t r : Nat} (ht : 1 ≤ t) (hk2 : k ≤ 2 ^ t)
    (S : Finset (Fin k)) [Fact (Nat.Prime 2)]
    (φ : GaloisField 2 t ≃ₗ[ZMod 2] (Fin t → ZMod 2)) :
    let F := GaloisField 2 t
    let embed : Fin k → F := fun j => φ.symm (fun i : Fin t => boolToZ2 (j.val.testBit i.val))
    let evalH : (Fin r → F) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
      { toFun := fun c j => if j ∈ S then φ (∑ i : Fin r, c i * (embed j) ^ i.val) ⟨0, by omega⟩ else 0
        map_add' := fun c1 c2 => by
          ext j; by_cases hj : j ∈ S <;> simp [hj, add_mul, Finset.sum_add_distrib, map_add]
        map_smul' := fun s c => by
          ext j; by_cases hj : j ∈ S <;> simp [hj, Finset.mul_sum, map_smul] }
    let H := LinearMap.range evalH
    letI : Fintype ↥H := Fintype.ofFinite ↥H
    Fintype.card ↥H ≤ 2 ^ (r * t) ∧
    (∀ h ∈ H, ∀ j, j ∉ S → h j = 0) ∧
    (∀ α : Fin k → ZMod 2, (∀ h ∈ H, ∑ j : Fin k, α j * h j = 0) →
      (∃ j ∈ S, α j ≠ 0) → r + 1 ≤ (Finset.univ.filter (fun j : Fin k => j ∈ S ∧ α j ≠ 0)).card) := by
  intro F embed evalH H
  letI : Fintype F := Fintype.ofFinite F
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  have hF_card : Fintype.card F = 2 ^ t := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 t (by omega)
  have hH_card : Fintype.card ↥H ≤ 2 ^ (r * t) := by
    have hsurj : Function.Surjective (LinearMap.rangeRestrict evalH) := LinearMap.surjective_rangeRestrict evalH
    have hle := Fintype.card_le_of_surjective _ hsurj
    simp only [Fintype.card_fun, Fintype.card_fin, hF_card, ← pow_mul, mul_comm t r] at hle
    exact hle
  have hH_supp : ∀ h ∈ H, ∀ j, j ∉ S → h j = 0 := by
    intro h hh j hj
    rcases hh with ⟨c, rfl⟩
    simp [evalH, hj]
  have hembed_inj : Function.Injective embed := by
    intro j1 j2 heq
    have h1 := congrArg φ heq
    simp only [embed, LinearEquiv.apply_symm_apply] at h1
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro idx
    by_cases hi : idx < t
    · have h2 := congrFun h1 ⟨idx, hi⟩
      dsimp only at h2
      have h3 := congrArg z2ToBool h2
      simpa only [z2ToBool_boolToZ2] using h3
    · have ha : j1.val.testBit idx = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j1.isLt hk2)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      have hb : j2.val.testBit idx = false :=
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j2.isLt hk2)
          (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [ha, hb]
  refine ⟨hH_card, hH_supp, ?_⟩
  intro α horth hex
  by_contra hlt
  set T := Finset.univ.filter (fun j : Fin k => j ∈ S ∧ α j ≠ 0)
  have hT_le : T.card ≤ r := by omega
  obtain ⟨j0, hj0S, hj0α⟩ := hex
  have hj0T : j0 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0S, hj0α⟩
  set T' := T.erase j0
  have hT'_card : T'.card < r := by
    have hpos : 0 < T.card := Finset.card_pos.mpr ⟨j0, hj0T⟩
    have h1 : T'.card = T.card - 1 := Finset.card_erase_of_mem hj0T
    omega
  let denom : F := ∏ j ∈ T', (embed j0 - embed j)
  have hdenom_ne : denom ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun h => hne (hembed_inj h.symm))
  let e0 : F := φ.symm (Pi.single ⟨0, by omega⟩ 1)
  let poly : Polynomial F := Polynomial.C (e0 * denom⁻¹) * ∏ j ∈ T', (Polynomial.X - Polynomial.C (embed j))
  have hdeg : poly.natDegree < r := by
    have h1 : poly.natDegree ≤ (∏ j ∈ T', (Polynomial.X - Polynomial.C (embed j))).natDegree :=
      Polynomial.natDegree_C_mul_le _ _
    have h2 : (∏ j ∈ T', (Polynomial.X - Polynomial.C (embed j))).natDegree ≤
        ∑ j ∈ T', (Polynomial.X - Polynomial.C (embed j)).natDegree := Polynomial.natDegree_prod_le _ _
    have h3 : ∀ j ∈ T', (Polynomial.X - Polynomial.C (embed j)).natDegree = 1 :=
      fun j _ => Polynomial.natDegree_X_sub_C (embed j)
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  let c : Fin r → F := fun i => poly.coeff i.val
  have heval_poly : ∀ j : Fin k, ∑ i : Fin r, c i * (embed j) ^ i.val = Polynomial.eval (embed j) poly := by
    intro j
    rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun i => poly.coeff i * (embed j) ^ i)]
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega : poly.natDegree + 1 ≤ r))
    intro i _ hi
    have hgt : poly.natDegree < i := by simp only [Finset.mem_range] at hi; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hval_j0 : Polynomial.eval (embed j0) poly = e0 := by
    simp only [poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    change e0 * denom⁻¹ * denom = e0
    rw [mul_assoc, inv_mul_cancel₀ hdenom_ne, mul_one]
  have hval_other : ∀ j ∈ T', Polynomial.eval (embed j) poly = 0 := by
    intro j hj
    simp only [poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X]
    have hprod0 : ∏ x ∈ T', (embed j - embed x) = 0 :=
      Finset.prod_eq_zero hj (sub_self (embed j))
    rw [hprod0, mul_zero]
  have hsum_eq : ∑ j : Fin k, α j * evalH c j = 1 := by
    rw [Finset.sum_eq_single j0]
    · have hα1 : α j0 = 1 := by
        rcases zmod2_eq_zero_or_one (α j0) with h0 | h1
        · exact False.elim (hj0α h0)
        · exact h1
      simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, if_pos hj0S, heval_poly, hval_j0, hα1,
        one_mul, e0, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
    · intro j _ hjne
      by_cases hjS : j ∈ S
      · by_cases hjα : α j = 0
        · simp [hjα]
        · have hjT' : j ∈ T' := Finset.mem_erase.mpr ⟨hjne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS, hjα⟩⟩
          simp only [evalH, LinearMap.coe_mk, AddHom.coe_mk, if_pos hjS, heval_poly,
            hval_other j hjT', map_zero, Pi.zero_apply, mul_zero]
      · simp [evalH, hjS]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsum_zero := horth (evalH c) ⟨c, rfl⟩
  rw [hsum_eq] at hsum_zero
  exact one_ne_zero hsum_zero

lemma budget_bound_1892 {a k t : Nat} (ha : 3 ≤ a) (ht : 10000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) :
    let lg := Nat.log2 t + 1
    let u := 2 * lg
    let U := 2 ^ u
    let H := 2 ^ (t - u)
    let d := t - 12 * lg
    let N := d * (2 * U + 1) * 2 ^ d
    let Pcnt := (2 * U) * (2 * U) * N
    let overhead := t + 2 * U + 3 * H + 2 * Pcnt * (U + 2)
    let m := k / a
    let r := k / (65536 * a * t ^ 2)
    let Ladv := k / 2 - m / 2
    let Bblk := t ^ 3
    let uP := t / 4
    let Cblk := (Bblk * t + uP - 1) / uP
    let Mblk := (r + Bblk - 1) / Bblk
    let polyBound := 5 * Bblk * t ^ 3 + Cblk * (4 * 2 ^ uP) + Mblk * (t * (4 * Cblk) + 5 * t ^ 3 + 4 * t)
    (k + Ladv) / d + overhead + k / (64 * a * t) + 2 * t + polyBound + 5 ≤ 3 * k / (2 * t) := by
  intro lg u U H d N Pcnt overhead m r Ladv Bblk uP Cblk Mblk polyBound
  have ht_pos : 1 ≤ t := by nlinarith only [ha, ht]
  have ht_big : 10000000 ≤ t := by nlinarith only [ha, ht]
  have h1000alg : 1000 * a * lg ≤ t := by
    apply mul_log2_le (1000 * a) t
    · omega
    · nlinarith only [ha, ht]
  have hlg_pos : 1 ≤ lg := by omega
  have h3000lg : 3000 * lg ≤ t := by
    have : 3000 * lg ≤ 1000 * a * lg := Nat.mul_le_mul_right lg (by omega)
    omega
  have hut : u ≤ t := by omega
  have hd_pos : 1 ≤ d := by omega
  have hd_le_t : d ≤ t := Nat.sub_le _ _
  have h2lg_ge : t < 2 ^ lg := Nat.lt_log2_self
  have h2lg_le : 2 ^ lg ≤ 2 * t := by
    have h1 : 2 ^ Nat.log2 t ≤ t := Nat.log2_self_le (by omega)
    have h2 : 2 ^ lg = 2 * 2 ^ Nat.log2 t := by simp only [lg, pow_succ, mul_comm]
    omega
  have hU_ge : t ^ 2 ≤ U := by
    have h1 : U = (2 ^ lg) ^ 2 := by rw [show U = 2 ^ (lg * 2) by simp only [U, u, mul_comm], pow_mul]
    rw [h1]; exact Nat.pow_le_pow_left (le_of_lt h2lg_ge) 2
  have hU_le : U ≤ 4 * t ^ 2 := by
    have h1 : U = (2 ^ lg) ^ 2 := by rw [show U = 2 ^ (lg * 2) by simp only [U, u, mul_comm], pow_mul]
    calc
      U = (2 ^ lg) ^ 2 := h1
      _ ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left h2lg_le 2
      _ = 4 * t ^ 2 := by ring
  have hHU : H * U = 2 ^ t := by simp only [H, U, ← pow_add, Nat.sub_add_cancel hut]
  have h2t_lt : 2 ^ t ≤ 2 * k := by
    have ht1 : t = (t - 1) + 1 := by omega
    have h2t : 2 ^ t = 2 * 2 ^ (t - 1) := by conv_lhs => rw [ht1, pow_succ, mul_comm]
    omega
  have hHt2 : H * t ^ 2 ≤ 2 * k := by
    have h1 : H * t ^ 2 ≤ H * U := Nat.mul_le_mul_left H hU_ge
    rw [hHU] at h1; omega
  have h2d_t12 : 2 ^ d * t ^ 12 ≤ 2 * k := by
    have ht12 : t ^ 12 ≤ 2 ^ (12 * lg) := by
      have h1 : 2 ^ (12 * lg) = (2 ^ lg) ^ 12 := by rw [← pow_mul, mul_comm]
      rw [h1]; exact Nat.pow_le_pow_left (le_of_lt h2lg_ge) 12
    have hmul : 2 ^ d * t ^ 12 ≤ 2 ^ d * 2 ^ (12 * lg) := Nat.mul_le_mul_left _ ht12
    have hpow : 2 ^ d * 2 ^ (12 * lg) = 2 ^ t := by rw [← pow_add]; congr 1; omega
    omega
  have hPcnt_le : 2 * Pcnt * (U + 2) * t ^ 2 ≤ 2 * k := by
    have hU2 : U + 2 ≤ 5 * t ^ 2 := by nlinarith only [hU_le, ht_big]
    have h576 : Pcnt ≤ 576 * t ^ 7 * 2 ^ d := by
      have h2U : 2 * U ≤ 8 * t ^ 2 := by omega
      have h1 : (2 * U) * (2 * U) ≤ 64 * t ^ 4 := by
        calc
          (2 * U) * (2 * U) ≤ (8 * t ^ 2) * (8 * t ^ 2) := Nat.mul_le_mul h2U h2U
          _ = 64 * t ^ 4 := by ring
      have h2 : 2 * U + 1 ≤ 9 * t ^ 2 := by nlinarith only [hU_le, ht_big]
      have h3 : d * (2 * U + 1) ≤ 9 * t ^ 3 := by
        calc
          d * (2 * U + 1) ≤ t * (9 * t ^ 2) := Nat.mul_le_mul hd_le_t h2
          _ = 9 * t ^ 3 := by ring
      calc
        Pcnt = ((2 * U) * (2 * U) * (d * (2 * U + 1))) * 2 ^ d := by simp only [Pcnt, N]; ring
        _ ≤ (64 * t ^ 4 * (9 * t ^ 3)) * 2 ^ d := Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h3)
        _ = 576 * t ^ 7 * 2 ^ d := by ring
    have hmul : 2 * Pcnt * (U + 2) * t ^ 2 ≤ 5760 * t ^ 11 * 2 ^ d := by
      calc
        2 * Pcnt * (U + 2) * t ^ 2
          ≤ 2 * (576 * t ^ 7 * 2 ^ d) * (5 * t ^ 2) * t ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h576) hU2)
        _ = 5760 * t ^ 11 * 2 ^ d := by ring
    have h5760 : 5760 * t ^ 11 * 2 ^ d ≤ 2 ^ d * t ^ 12 := by
      have hstep : 5760 * t ^ 11 ≤ t * t ^ 11 := Nat.mul_le_mul_right _ (by omega)
      have hpow : t * t ^ 11 = t ^ 12 := by ring
      calc
        5760 * t ^ 11 * 2 ^ d = 2 ^ d * (5760 * t ^ 11) := by ring
        _ ≤ 2 ^ d * t ^ 12 := Nat.mul_le_mul_left _ (by rw [← hpow]; exact hstep)
    exact le_trans hmul (le_trans h5760 h2d_t12)
  have ht5_uP : t ^ 5 ≤ 2 ^ (uP + 11) := by
    have huP30 : 30 ≤ uP := by dsimp only [uP]; omega
    have h5 := pow_five_le_pow_two_sub uP huP30
    have ht_le : t ≤ 5 * uP := by dsimp only [uP]; omega
    have hpow5 : t ^ 5 ≤ 3125 * uP ^ 5 := by
      calc
        t ^ 5 ≤ (5 * uP) ^ 5 := Nat.pow_le_pow_left ht_le 5
        _ = 3125 * uP ^ 5 := by ring
    have h3125 : 3125 ≤ 2 ^ 12 := by decide
    have h2 : 3125 * uP ^ 5 ≤ 2 ^ 12 * 2 ^ (uP - 1) := Nat.mul_le_mul h3125 h5
    have h3 : 2 ^ 12 * 2 ^ (uP - 1) = 2 ^ (uP + 11) := by rw [← pow_add]; congr 1; omega
    omega
  have ht10_lt_k : t ^ 10 < k := by
    have hsq : t ^ 10 ≤ 2 ^ (2 * (uP + 11)) := by
      calc
        t ^ 10 = (t ^ 5) ^ 2 := by ring
        _ ≤ (2 ^ (uP + 11)) ^ 2 := Nat.pow_le_pow_left ht5_uP 2
        _ = 2 ^ (2 * (uP + 11)) := by rw [← pow_mul, mul_comm]
    have hexp : 2 * (uP + 11) ≤ t - 1 := by dsimp only [uP]; omega
    have hle : 2 ^ (2 * (uP + 11)) ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) hexp
    omega
  have ht5_lt_k : t ^ 5 < k := by
    have h1 : t ^ 5 ≤ t ^ 10 := by
      rw [show t ^ 10 = t ^ 5 * t ^ 5 by ring]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos ht_pos)
    omega
  have hov_t2 : overhead * t ^ 2 ≤ 9 * k := by
    have h1 : (t + 2 * U) * t ^ 2 ≤ k := by
      have ha1 : t + 2 * U ≤ 9 * t ^ 2 := by nlinarith only [hU_le, ht_big]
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
  have hCblk_le : Cblk ≤ 6 * t ^ 3 := by
    dsimp only [Cblk, Bblk]
    apply Nat.div_le_of_le_mul
    have hu6 : t + uP ≤ 6 * uP := by dsimp only [uP]; omega
    have h1 : t ^ 3 * t + uP - 1 ≤ (t + uP) * t ^ 3 := by
      have hmul : (t + uP) * t ^ 3 = t ^ 3 * t + uP * t ^ 3 := by ring
      have hle : uP ≤ uP * t ^ 3 := Nat.le_mul_of_pos_right uP (Nat.pow_pos ht_pos)
      omega
    have h2 : (t + uP) * t ^ 3 ≤ (6 * uP) * t ^ 3 := Nat.mul_le_mul_right _ hu6
    have h3 : (6 * uP) * t ^ 3 = uP * (6 * t ^ 3) := by ring
    omega
  have hMblk_le : Mblk ≤ r / Bblk + 1 := by
    dsimp only [Mblk]
    have hBpos : 0 < Bblk := Nat.pow_pos ht_pos
    have h1 : r + Bblk - 1 ≤ r + Bblk := Nat.sub_le _ _
    have h2 := Nat.div_le_div_right (c := Bblk) h1
    rw [Nat.add_div_right r hBpos] at h2
    exact h2
  have hpoly_1000 : polyBound * (1000 * a * t) ≤ 3 * k := by
    have ha_t : 1000 * a ≤ t := by nlinarith only [ha, ht]
    have hC2u : Cblk * (4 * 2 ^ uP) * (1000 * a * t) ≤ k := by
      have h1 : Cblk * (4 * 2 ^ uP) * (1000 * a * t) ≤ (6 * t ^ 3) * (4 * 2 ^ uP) * (t * t) := by
        have hm1 : 1000 * a * t ≤ t * t := Nat.mul_le_mul_right t ha_t
        have hm2 := Nat.mul_le_mul_right (4 * 2 ^ uP) hCblk_le
        exact Nat.mul_le_mul hm2 hm1
      have h2 : (6 * t ^ 3) * (4 * 2 ^ uP) * (t * t) = 24 * t ^ 5 * 2 ^ uP := by ring
      have h3 : 24 * t ^ 5 * 2 ^ uP ≤ 2 ^ 5 * 2 ^ (uP + 11) * 2 ^ uP := by
        have h24 : 24 ≤ 2 ^ 5 := by decide
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h24 ht5_uP)
      have h4 : 2 ^ 5 * 2 ^ (uP + 11) * 2 ^ uP = 2 ^ (2 * uP + 16) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h5 : 2 ^ (2 * uP + 16) ≤ 2 ^ (t - 1) :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [uP]; omega)
      omega
    have hMpart : Mblk * (t * (4 * Cblk) + 5 * t ^ 3 + 4 * t) ≤ 25 * r * t + 25 * t ^ 4 := by
      have hinner : t * (4 * Cblk) + 5 * t ^ 3 + 4 * t ≤ 25 * t ^ 4 := by
        have h1 : t * (4 * Cblk) ≤ 24 * t ^ 4 := by
          calc
            t * (4 * Cblk) ≤ t * (4 * (6 * t ^ 3)) := Nat.mul_le_mul_left t (Nat.mul_le_mul_left 4 hCblk_le)
            _ = 24 * t ^ 4 := by ring
        have h2 : 5 * t ^ 3 + 4 * t ≤ t ^ 4 := by
          have ht3 : t ≤ t ^ 3 := by
            rw [show t ^ 3 = t * t ^ 2 by ring]; exact Nat.le_mul_of_pos_right t (Nat.pow_pos ht_pos)
          have h9 : 9 * t ^ 3 ≤ t ^ 4 := by
            rw [show t ^ 4 = t * t ^ 3 by ring]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      have h1 : Mblk * (t * (4 * Cblk) + 5 * t ^ 3 + 4 * t) ≤ (r / Bblk + 1) * (25 * t ^ 4) :=
        Nat.mul_le_mul hMblk_le hinner
      have h2 : (r / Bblk + 1) * (25 * t ^ 4) = (r / Bblk * Bblk) * (25 * t) + 25 * t ^ 4 := by
        dsimp only [Bblk]; ring
      have h3 : (r / Bblk * Bblk) * (25 * t) ≤ r * (25 * t) :=
        Nat.mul_le_mul_right _ (Nat.div_mul_le_self r Bblk)
      have h4 : r * (25 * t) = 25 * r * t := by ring
      omega
    have h25rt : 25 * r * t * (1000 * a * t) ≤ k := by
      have hr_mul : r * (65536 * a * t ^ 2) ≤ k := Nat.div_mul_le_self k (65536 * a * t ^ 2)
      have h1 : 25 * r * t * (1000 * a * t) = 25000 * (r * a * t ^ 2) := by ring
      have h2 : r * (65536 * a * t ^ 2) = 65536 * (r * a * t ^ 2) := by ring
      omega
    have hsmall : (5 * Bblk * t ^ 3 + 25 * t ^ 4) * (1000 * a * t) ≤ k := by
      have h1 : 5 * Bblk * t ^ 3 + 25 * t ^ 4 ≤ 6 * t ^ 6 := by
        have h25 : 25 * t ^ 4 ≤ t ^ 6 := by
          have ht2 : 25 ≤ t ^ 2 := by nlinarith only [ht_big]
          calc
            25 * t ^ 4 ≤ t ^ 2 * t ^ 4 := Nat.mul_le_mul_right _ ht2
            _ = t ^ 6 := by ring
        have hB : 5 * Bblk * t ^ 3 = 5 * t ^ 6 := by dsimp only [Bblk]; ring
        omega
      have h2 : (5 * Bblk * t ^ 3 + 25 * t ^ 4) * (1000 * a * t) ≤ (6 * t ^ 6) * (t * t) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right t ha_t)
      have h3 : (6 * t ^ 6) * (t * t) = 6 * t ^ 8 := by ring
      have h4 : 6 * t ^ 8 ≤ t ^ 10 := by
        have h6 : 6 ≤ t ^ 2 := by nlinarith only [ht_big]
        calc
          6 * t ^ 8 ≤ t ^ 2 * t ^ 8 := Nat.mul_le_mul_right _ h6
          _ = t ^ 10 := by ring
      omega
    have hsplit : polyBound * (1000 * a * t) ≤
        (5 * Bblk * t ^ 3 + 25 * t ^ 4) * (1000 * a * t) +
        Cblk * (4 * 2 ^ uP) * (1000 * a * t) +
        25 * r * t * (1000 * a * t) := by
      have hmul := Nat.mul_le_mul_right (1000 * a * t) hMpart
      have heq : polyBound * (1000 * a * t) =
          5 * Bblk * t ^ 3 * (1000 * a * t) + Cblk * (4 * 2 ^ uP) * (1000 * a * t) +
            Mblk * (t * (4 * Cblk) + 5 * t ^ 3 + 4 * t) * (1000 * a * t) := by
        dsimp only [polyBound]; ring
      have hrhs : (5 * Bblk * t ^ 3 + 25 * t ^ 4) * (1000 * a * t) +
          Cblk * (4 * 2 ^ uP) * (1000 * a * t) + 25 * r * t * (1000 * a * t) =
          5 * Bblk * t ^ 3 * (1000 * a * t) + Cblk * (4 * 2 ^ uP) * (1000 * a * t) +
            (25 * r * t + 25 * t ^ 4) * (1000 * a * t) := by ring
      omega
    omega
  have hmul_budget : ((k + Ladv) / d + overhead + k / (64 * a * t) + 2 * t + polyBound + 5) * (2 * d * t * a) ≤
      (3 * k / (2 * t)) * (2 * d * t * a) := by
    have hterm1 : (k + Ladv) / d * (2 * d * t * a) ≤ 2 * (k + Ladv) * a * t := by
      have h1 : (k + Ladv) / d * d ≤ k + Ladv := Nat.div_mul_le_self _ _
      calc
        (k + Ladv) / d * (2 * d * t * a) = ((k + Ladv) / d * d) * (2 * a * t) := by ring
        _ ≤ (k + Ladv) * (2 * a * t) := Nat.mul_le_mul_right _ h1
        _ = 2 * (k + Ladv) * a * t := by ring
    have h2kL : 2 * (k + Ladv) * a * t + k * t ≤ 3 * k * a * t + 2 * a * t := by
      have h1 : 2 * (k + Ladv) + m ≤ 3 * k + 1 := by
        have hm2 : m / 2 ≤ k / 2 := Nat.div_le_div_right (Nat.div_le_self k a)
        dsimp only [Ladv]; omega
      have hka : k < a * m + a := by
        have := Nat.div_add_mod k a
        have := Nat.mod_lt k (by omega : 0 < a)
        dsimp only [m]; omega
      have h2 : 2 * (k + Ladv) * a + k ≤ 3 * k * a + 2 * a := by
        have hm := Nat.mul_le_mul_right a h1
        nlinarith only [hm, hka]
      have h3 := Nat.mul_le_mul_right t h2
      nlinarith only [h3]
    have hterm_ov : overhead * (2 * d * t * a) ≤ 18 * a * k := by
      have hdt : d * t ≤ t ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right t hd_le_t
      calc
        overhead * (2 * d * t * a) = (overhead * (d * t)) * (2 * a) := by ring
        _ ≤ (overhead * t ^ 2) * (2 * a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdt)
        _ ≤ (9 * k) * (2 * a) := Nat.mul_le_mul_right _ hov_t2
        _ = 18 * a * k := by ring
    have hterm_S : k / (64 * a * t) * (2 * d * t * a) * 32 ≤ k * t := by
      have h1 : k / (64 * a * t) * (64 * a * t) ≤ k := Nat.div_mul_le_self _ _
      calc
        k / (64 * a * t) * (2 * d * t * a) * 32 = (k / (64 * a * t) * (64 * a * t)) * d := by ring
        _ ≤ k * d := Nat.mul_le_mul_right d h1
        _ ≤ k * t := Nat.mul_le_mul_left k hd_le_t
    have hterm_poly : polyBound * (2 * d * t * a) * 100 ≤ k * t := by
      have h2 : polyBound * (1000 * a * t) * d ≤ 3 * k * t :=
        le_trans (Nat.mul_le_mul_right d hpoly_1000) (Nat.mul_le_mul_left (3 * k) hd_le_t)
      set X := polyBound * (2 * d * t * a)
      have h500 : X * 500 ≤ 3 * k * t := by
        have h100 : X * 500 = (polyBound * (1000 * a * t)) * d := by dsimp only [X]; ring
        rw [h100]; exact h2
      have h3 : 3 * k * t = 3 * (k * t) := by ring
      omega
    have hterm_small : ((2 * t + 5) * (2 * d * t * a) + 2 * t * d * a + 2 * a * t) * 10 ≤ k * t := by
      have h1 : (2 * t + 5) * (2 * d * t * a) + 2 * t * d * a + 2 * a * t ≤ 20 * a * t ^ 3 := by
        have hd1 : d ≤ t := hd_le_t
        have ha1 : (2 * t + 5) * (2 * d * t * a) ≤ 14 * a * t ^ 3 := by
          have h2t5 : 2 * t + 5 ≤ 7 * t := by omega
          calc
            (2 * t + 5) * (2 * d * t * a) ≤ (7 * t) * (2 * t * t * a) :=
              Nat.mul_le_mul h2t5 (Nat.mul_le_mul_right a (Nat.mul_le_mul_right t (Nat.mul_le_mul_left 2 hd1)))
            _ = 14 * a * t ^ 3 := by ring
        have ha2 : 2 * t * d * a ≤ 2 * a * t ^ 3 := by
          have : t * d ≤ t ^ 3 := by
            calc
              t * d ≤ t * t := Nat.mul_le_mul_left t hd1
              _ ≤ t * t * t := Nat.le_mul_of_pos_right _ ht_pos
              _ = t ^ 3 := by ring
          calc
            2 * t * d * a = 2 * a * (t * d) := by ring
            _ ≤ 2 * a * t ^ 3 := Nat.mul_le_mul_left _ this
        have ha3 : 2 * a * t ≤ 2 * a * t ^ 3 := by
          have : t ≤ t ^ 3 := by
            rw [show t ^ 3 = t * t ^ 2 by ring]; exact Nat.le_mul_of_pos_right t (Nat.pow_pos ht_pos)
          exact Nat.mul_le_mul_left (2 * a) this
        have hsum : 14 * a * t ^ 3 + 2 * a * t ^ 3 + 2 * a * t ^ 3 = 18 * a * t ^ 3 := by ring
        have h18 : 18 * a * t ^ 3 ≤ 20 * a * t ^ 3 := by
          have : 18 * a ≤ 20 * a := by omega
          exact Nat.mul_le_mul_right _ this
        omega
      have h2 : 200 * a * t ^ 3 ≤ t ^ 5 * t := by
        have h200 : 200 * a ≤ t := by nlinarith only [ha, ht]
        have hs1 : 200 * a * t ^ 3 ≤ t ^ 4 := by
          rw [show t ^ 4 = t * t ^ 3 by ring]; exact Nat.mul_le_mul_right _ h200
        have hs2 : t ^ 4 ≤ t ^ 5 * t := by
          rw [show t ^ 5 * t = t ^ 4 * t ^ 2 by ring]
          exact Nat.le_mul_of_pos_right _ (Nat.pow_pos ht_pos)
        omega
      have h3 : t ^ 5 * t ≤ k * t := Nat.mul_le_mul_right t (le_of_lt ht5_lt_k)
      have h1' := Nat.mul_le_mul_right 10 h1
      have h200eq : 20 * a * t ^ 3 * 10 = 200 * a * t ^ 3 := by ring
      omega
    have hslack_ov : 18 * a * k * 10 ≤ k * t := by
      have : 180 * a ≤ t := by nlinarith only [ha, ht]
      calc
        18 * a * k * 10 = k * (180 * a) := by ring
        _ ≤ k * t := Nat.mul_le_mul_left k this
    have hslack_lg : 36 * k * a * lg * 10 ≤ k * t := by
      have h360 : 360 * a * lg ≤ t :=
        le_trans (Nat.mul_le_mul_right lg (by omega : 360 * a ≤ 1000 * a)) h1000alg
      calc
        36 * k * a * lg * 10 = k * (360 * a * lg) := by ring
        _ ≤ k * t := Nat.mul_le_mul_left k h360
    have hdiv3k : 3 * k ≤ (3 * k / (2 * t)) * (2 * t) + 2 * t := by
      have h1 := Nat.div_add_mod (3 * k) (2 * t)
      have h2 := Nat.mod_lt (3 * k) (by omega : 0 < 2 * t)
      rw [Nat.mul_comm] at h1; omega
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
    have hlhs_exp : ((k + Ladv) / d + overhead + k / (64 * a * t) + 2 * t + polyBound + 5) * (2 * d * t * a) =
        (k + Ladv) / d * (2 * d * t * a) + overhead * (2 * d * t * a) +
        k / (64 * a * t) * (2 * d * t * a) + polyBound * (2 * d * t * a) +
        (2 * t + 5) * (2 * d * t * a) := by ring
    omega
  have hpos : 0 < 2 * d * t * a := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hd_pos) ht_pos) (by omega)
  exact Nat.le_of_mul_le_mul_right hmul_budget hpos

lemma shared_compiler_base {a k t : Nat} (ha : 3 ≤ a) (ht : 10000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (S : Finset (Fin k)) (L0 : Nat)
    (hL0_card : (Finset.univ.filter (fun j : Fin k => j.val < L0 ∧ j ∉ S)).card = k / 2 - (k / a) / 2)
    (x vAdv : Fin k → Bool) :
    let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]
    let lg := Nat.log2 t + 1
    let u := 2 * lg
    let U := 2 ^ u
    let H := 2 ^ (t - u)
    let d := t - 12 * lg
    let N := d * (2 * U + 1) * 2 ^ d
    let Pcnt := (2 * U) * (2 * U) * N
    let Ladv := k / 2 - (k / a) / 2
    ∃ (C1 : Circuit) (out1 : Fin 2 → Fin (t + 2 + C1.size)),
      FanInTwo C1 ∧ ReadsBack (t + 2) C1 ∧
      C1.size ≤ (k + Ladv) / d + (t + 2 * U + 3 * H + 2 * Pcnt * (U + 2)) ∧
      (∀ j : Fin k, (C1.wires (raw j)).getD (out1 0).val false = x j) ∧
      (∀ j : Fin k, j.val < L0 → j ∉ S → (C1.wires (raw j)).getD (out1 1).val false = vAdv j) := by
  intro raw lg u U H d N Pcnt Ladv
  have ht_pos : 1 ≤ t := by nlinarith only [ha, ht]
  have h1000alg : 1000 * a * lg ≤ t := by
    apply mul_log2_le (1000 * a) t
    · have : 1024 ≤ 10000000 * a * a := by nlinarith only [ha]
      omega
    · nlinarith only [ha, ht]
  have h3000lg : 3000 * lg ≤ t := by
    have : 3000 * lg ≤ 1000 * a * lg := Nat.mul_le_mul_right lg (by omega)
    omega
  have hut : u ≤ t := by dsimp only [u]; omega
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  have hU_pos : 1 ≤ U := Nat.pow_pos (by omega)
  have hHU : H * U = 2 ^ t := by simp only [H, U, ← pow_add, Nat.sub_add_cancel hut]
  set Aadv : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.val < L0 ∧ j ∉ S)
  have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos hd_pos (by omega)) (Nat.pow_pos (by omega))
  have hex_pool : ∀ (a0 b0 : Fin (2 * U)) (hab : a0.val ≤ b0.val),
      ∃ T : Fin N → (Fin (b0.val + 1 - a0.val) → ZMod 2),
        ∀ (L : (Fin (b0.val + 1 - a0.val) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2),
          w ∈ LinearMap.range L → ∃ ν : Fin N, L (T ν) = w :=
    fun a0 b0 hab => exists_universal_pool (b0.val + 1 - a0.val) (2 * U) d hd_pos (by omega)
  let pool : ∀ (a0 b0 : Fin (2 * U)), a0.val ≤ b0.val → Fin N → (Fin (b0.val + 1 - a0.val) → ZMod 2) :=
    fun a0 b0 hab => Classical.choose (hex_pool a0 b0 hab)
  have hpool : ∀ (a0 b0 : Fin (2 * U)) (hab : a0.val ≤ b0.val)
      (L : (Fin (b0.val + 1 - a0.val) → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2)) (w : Fin d → ZMod 2),
      w ∈ LinearMap.range L → ∃ ν : Fin N, L (pool a0 b0 hab ν) = w :=
    fun a0 b0 hab => Classical.choose_spec (hex_pool a0 b0 hab)
  let isAct : Fin H → Fin (2 * U) → Prop := fun α q =>
    (q.val < U ∧ α.val * U + q.val < k) ∨
    (U ≤ q.val ∧ ∃ hj : α.val * U + (q.val - U) < k, ⟨α.val * U + (q.val - U), hj⟩ ∈ Aadv)
  let sliceAct : Fin H → Finset (Fin (2 * U)) := fun α => Finset.univ.filter (isAct α)
  have hsum_act : ∑ α : Fin H, (sliceAct α).card = k + Ladv := by
    have hsplit : ∀ α : Fin H, (sliceAct α).card =
        (Finset.univ.filter (fun β : Fin U => α.val * U + β.val < k)).card +
        (Finset.univ.filter (fun β : Fin U => ∃ hj : α.val * U + β.val < k, ⟨α.val * U + β.val, hj⟩ ∈ Aadv)).card := by
      intro α
      set S0 := (sliceAct α).filter (fun q : Fin (2 * U) => q.val < U)
      set S1 := (sliceAct α).filter (fun q : Fin (2 * U) => ¬ q.val < U)
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro q h1 h2
        simp only [S0, S1, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hunion : S0 ∪ S1 = sliceAct α := by
        ext q; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
        by_cases h : q.val < U <;> simp [h]
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun q hq => (⟨q.val, by simp only [S0, Finset.mem_filter] at hq; exact hq.2⟩ : Fin U)) ?_ ?_ ?_
        · intro q hq
          simp only [S0, sliceAct, isAct, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rcases hq.1 with ⟨_, hlt⟩ | ⟨hge, _⟩
          · exact hlt
          · omega
        · intro q1 _ q2 _ heq
          have hv : q1.val = q2.val := congrArg (Fin.val : Fin U → Nat) heq
          exact Fin.ext hv
        · intro β hβ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
          refine ⟨⟨β.val, by have := β.isLt; omega⟩, ?_, Fin.ext rfl⟩
          simp only [S0, sliceAct, isAct, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Or.inl ⟨β.isLt, hβ⟩, β.isLt⟩
      · refine Finset.card_bij (fun q hq => (⟨q.val - U, by have := q.isLt; omega⟩ : Fin U)) ?_ ?_ ?_
        · intro q hq
          simp only [S1, sliceAct, isAct, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          rcases hq.1 with ⟨hlt, _⟩ | ⟨_, hex⟩
          · omega
          · exact hex
        · intro q1 hq1 q2 hq2 heq
          simp only [S1, Finset.mem_filter] at hq1 hq2
          have hv : q1.val - U = q2.val - U := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro β hβ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
          refine ⟨⟨U + β.val, by have := β.isLt; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [S1, sliceAct, isAct, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨Or.inr ⟨by omega, ?_⟩, by omega⟩
          simpa [Nat.add_sub_cancel_left] using hβ
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.card_sigma]
      have hcard_k : (Finset.univ.sigma (fun α : Fin H =>
          Finset.univ.filter (fun β : Fin U => α.val * U + β.val < k))).card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun (p : Σ _ : Fin H, Fin U) hp => (⟨p.1.val * U + p.2.val, by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp; exact hp⟩ : Fin k)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p1 _ p2 _ heq
          have hv : p1.1.val * U + p1.2.val = p2.1.val * U + p2.2.val := congrArg Fin.val heq
          have hd1 : (p1.1.val * U + p1.2.val) / U = p1.1.val := by
            rw [Nat.mul_comm p1.1.val U, Nat.mul_add_div hU_pos, Nat.div_eq_of_lt p1.2.isLt, add_zero]
          have hd2 : (p2.1.val * U + p2.2.val) / U = p2.1.val := by
            rw [Nat.mul_comm p2.1.val U, Nat.mul_add_div hU_pos, Nat.div_eq_of_lt p2.2.isLt, add_zero]
          have h1 : p1.1 = p2.1 := Fin.ext (by rw [hv] at hd1; omega)
          have h2 : p1.2 = p2.2 := Fin.ext (by have h1v : p1.1.val = p2.1.val := congrArg Fin.val h1; rw [h1v] at hv; omega)
          exact Sigma.ext h1 (heq_of_eq h2)
        · intro j _
          refine ⟨⟨⟨j.val / U, by rw [Nat.div_lt_iff_lt_mul hU_pos, hHU]; exact Nat.lt_of_lt_of_le j.isLt hk2⟩,
            ⟨j.val % U, Nat.mod_lt _ hU_pos⟩⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
            have hm := Nat.div_add_mod j.val U; rw [Nat.mul_comm] at hm; rw [hm]; exact j.isLt
          · apply Fin.ext; dsimp only
            have hm := Nat.div_add_mod j.val U; rw [Nat.mul_comm] at hm; exact hm
      simpa using hcard_k
    · dsimp only [Ladv]; rw [← Finset.card_sigma, ← hL0_card]
      refine Finset.card_bij (fun (p : Σ _ : Fin H, Fin U) hp => (⟨p.1.val * U + p.2.val, by
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact hp.1⟩ : Fin k)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
        exact hp.2
      · intro p1 _ p2 _ heq
        have hv : p1.1.val * U + p1.2.val = p2.1.val * U + p2.2.val := congrArg Fin.val heq
        have hd1 : (p1.1.val * U + p1.2.val) / U = p1.1.val := by
          rw [Nat.mul_comm p1.1.val U, Nat.mul_add_div hU_pos, Nat.div_eq_of_lt p1.2.isLt, add_zero]
        have hd2 : (p2.1.val * U + p2.2.val) / U = p2.1.val := by
          rw [Nat.mul_comm p2.1.val U, Nat.mul_add_div hU_pos, Nat.div_eq_of_lt p2.2.isLt, add_zero]
        have h1 : p1.1 = p2.1 := Fin.ext (by rw [hv] at hd1; omega)
        have h2 : p1.2 = p2.2 := Fin.ext (by have h1v : p1.1.val = p2.1.val := congrArg Fin.val h1; rw [h1v] at hv; omega)
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro j hj
        refine ⟨⟨⟨j.val / U, by rw [Nat.div_lt_iff_lt_mul hU_pos, hHU]; exact Nat.lt_of_lt_of_le j.isLt hk2⟩,
          ⟨j.val % U, Nat.mod_lt _ hU_pos⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          have hm : j.val / U * U + j.val % U = j.val := by
            have := Nat.div_add_mod j.val U; rw [Nat.mul_comm]; exact this
          refine ⟨by rw [hm]; exact j.isLt, ?_⟩
          have hfin : (⟨j.val / U * U + j.val % U, by rw [hm]; exact j.isLt⟩ : Fin k) = j := Fin.ext hm
          rw [hfin]; exact hj
        · apply Fin.ext; dsimp only
          have := Nat.div_add_mod j.val U; rw [Nat.mul_comm]; exact this
  let chopOf : Fin H → List (Fin (2 * U) × Fin (2 * U)) := fun α =>
    Classical.choose (chop_intervals (2 * U) d hd_pos (sliceAct α))
  have hchopOf : ∀ α : Fin H,
      (chopOf α).length ≤ ((sliceAct α).card + d - 1) / d ∧
      (∀ p ∈ chopOf α, p.1 ∈ sliceAct α ∧ p.2 ∈ sliceAct α ∧ p.1.val ≤ p.2.val) ∧
      (chopOf α).Pairwise (fun p q => p.2.val < q.1.val) ∧
      (∀ p ∈ chopOf α, ((sliceAct α).filter (fun x => p.1.val ≤ x.val ∧ x.val ≤ p.2.val)).card ≤ d) ∧
      (∀ x ∈ sliceAct α, ∃ p ∈ chopOf α, p.1.val ≤ x.val ∧ x.val ≤ p.2.val) :=
    fun α => Classical.choose_spec (chop_intervals (2 * U) d hd_pos (sliceAct α))
  let segs : List (Fin H × Fin (2 * U) × Fin (2 * U)) :=
    (List.finRange H).flatMap (fun α => (chopOf α).map (fun p => (α, p)))
  have hsegs_len : segs.length ≤ (k + Ladv) / d + H := by
    have h1 : segs.length = ∑ α : Fin H, (chopOf α).length := by
      simp only [segs, List.length_flatMap, List.length_map]
      rw [← List.sum_toFinset _ (List.nodup_finRange H)]
      have : (List.finRange H).toFinset = Finset.univ := by ext α; simp
      rw [this]
    rw [h1]
    have h2 : ∑ α : Fin H, (chopOf α).length ≤ ∑ α : Fin H, ((sliceAct α).card / d + 1) := by
      apply Finset.sum_le_sum; intro α _
      have hch := (hchopOf α).1
      have hdiv : ((sliceAct α).card + d - 1) / d ≤ (sliceAct α).card / d + 1 := by
        have hlt : (sliceAct α).card + d - 1 ≤ (sliceAct α).card + d := Nat.sub_le _ _
        have := Nat.div_le_div_right (c := d) hlt
        rw [Nat.add_div_right _ hd_pos] at this; exact this
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    have h3 : ∑ α : Fin H, (sliceAct α).card / d ≤ (∑ α : Fin H, (sliceAct α).card) / d :=
      sum_div_le_div_sum Finset.univ (fun α => (sliceAct α).card) d
    rw [hsum_act] at h3
    omega
  have hsegs_ok : ∀ s ∈ segs, s.2.1.val ≤ s.2.2.val ∧
      ((sliceAct s.1).filter (fun q => s.2.1.val ≤ q.val ∧ q.val ≤ s.2.2.val)).card ≤ d := by
    intro s hs
    simp only [segs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hs
    rcases hs with ⟨α, p, hp, rfl⟩
    exact ⟨(hchopOf α).2.1 p hp |>.2.2, (hchopOf α).2.2.2.1 p hp⟩
  have hsegs_disj_slice : ∀ (α : Fin H) (idx1 idx2 : Fin segs.length), idx1 ≠ idx2 →
      (segs[idx1.val]'idx1.isLt).1 = α → (segs[idx2.val]'idx2.isLt).1 = α →
      ∀ q : Fin (2 * U),
        ¬ ((segs[idx1.val]'idx1.isLt).2.1.val ≤ q.val ∧ q.val ≤ (segs[idx1.val]'idx1.isLt).2.2.val ∧
           (segs[idx2.val]'idx2.isLt).2.1.val ≤ q.val ∧ q.val ≤ (segs[idx2.val]'idx2.isLt).2.2.val) := by
    have hsegs_pw : segs.Pairwise (fun s1 s2 =>
        s1.1.val * (2 * U) + s1.2.2.val + 1 ≤ s2.1.val * (2 * U) + s2.2.1.val) := by
      have hfr_pw : (List.finRange H).Pairwise (fun α1 α2 => α1.val < α2.val) := by
        rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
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
            simp only [List.mem_map] at hs1; rcases hs1 with ⟨p1, _, rfl⟩
            simp only [List.mem_flatMap, List.mem_map] at hs2; rcases hs2 with ⟨α2, hα2, p2, _, rfl⟩
            have hlt : α.val < α2.val := hl.1 α2 hα2
            have hmul : (α.val + 1) * (2 * U) ≤ α2.val * (2 * U) := Nat.mul_le_mul_right _ (by omega)
            have hadd : (α.val + 1) * (2 * U) = α.val * (2 * U) + 2 * U := by ring
            have hp1 := p1.2.isLt; dsimp only; omega
      exact haux (List.finRange H) hfr_pw
    intro α idx1 idx2 hne h1α h2α q ⟨ha1, hb1, ha2, hb2⟩
    have hpw_el := List.pairwise_iff_getElem.mp hsegs_pw
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hpw_el idx1.val idx2.val idx1.isLt idx2.isLt hlt; rw [h1α, h2α] at this; omega
    · have := hpw_el idx2.val idx1.val idx2.isLt idx1.isLt hgt; rw [h1α, h2α] at this; omega
  let targetBit : Fin H → Fin (2 * U) → ZMod 2 := fun α q =>
    if hq : q.val < U then
      if hj : α.val * U + q.val < k then boolToZ2 (x ⟨α.val * U + q.val, hj⟩) else 0
    else
      if hj : α.val * U + (q.val - U) < k then boolToZ2 (vAdv ⟨α.val * U + (q.val - U), hj⟩) else 0
  have hex_choice : ∀ idx : Fin segs.length,
      let s := segs[idx.val]'idx.isLt
      ∃ ν : Fin N, ∀ (q : Fin (2 * U)), q ∈ sliceAct s.1 →
        ∀ (hq1 : s.2.1.val ≤ q.val) (hq2 : q.val ≤ s.2.2.val),
        pool s.2.1 s.2.2 (hsegs_ok s (List.getElem_mem idx.isLt)).1 ν
          ⟨q.val - s.2.1.val, by omega⟩ =
          targetBit s.1 q := by
    intro idx s
    obtain ⟨hsab, hscard⟩ := hsegs_ok s (List.getElem_mem idx.isLt)
    set pts := (sliceAct s.1).filter (fun q => s.2.1.val ≤ q.val ∧ q.val ≤ s.2.2.val)
    set plist : List (Fin (2 * U)) := pts.toList
    have hplist_len : plist.length ≤ d := by rw [Finset.length_toList]; exact hscard
    have hplist_mem : ∀ q, q ∈ plist ↔ q ∈ pts := fun q => Finset.mem_toList
    let len := s.2.2.val + 1 - s.2.1.val
    let L : (Fin len → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
      { toFun := fun f r =>
          if hr : r.val < plist.length then
            let q := plist[r.val]'hr
            have hq_pts : q ∈ pts := (hplist_mem q).mp (List.getElem_mem hr)
            have hqr := (Finset.mem_filter.mp hq_pts).2
            f ⟨q.val - s.2.1.val, by dsimp only [len]; omega⟩
          else 0
        map_add' := fun f1 f2 => by
          ext r; dsimp only; by_cases hr : r.val < plist.length <;> simp [hr]
        map_smul' := fun c f => by
          ext r; dsimp only; by_cases hr : r.val < plist.length <;> simp [hr] }
    let f0 : Fin len → ZMod 2 := fun pos =>
      targetBit s.1 ⟨s.2.1.val + pos.val, by have := pos.isLt; have := s.2.2.isLt; dsimp only [len] at *; omega⟩
    obtain ⟨ν, hν⟩ := hpool s.2.1 s.2.2 hsab L (L f0) ⟨f0, rfl⟩
    refine ⟨ν, ?_⟩
    intro q hq_act hq1 hq2
    have hq_pts : q ∈ pts := Finset.mem_filter.mpr ⟨hq_act, hq1, hq2⟩
    obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp ((hplist_mem q).mpr hq_pts)
    have hrf : r < d := lt_of_lt_of_le hr hplist_len
    have hEq := congrFun hν ⟨r, hrf⟩
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hr] at hEq
    have hfin_eq : (⟨(plist[r]'hr).val - s.2.1.val, by
        have hqr := (Finset.mem_filter.mp ((hplist_mem _).mp (List.getElem_mem hr))).2
        dsimp only [len]; omega⟩ : Fin len) =
        ⟨q.val - s.2.1.val, by dsimp only [len]; omega⟩ := Fin.ext (by dsimp only; exact congrArg (fun a : Fin (2 * U) => a.val - s.2.1.val) hreq)
    rw [hfin_eq] at hEq
    rw [hEq]
    dsimp only [f0]
    congr 1
    apply Fin.ext; dsimp only; omega
  let choice : Fin segs.length → Fin N := fun idx => Classical.choose (hex_choice idx)
  have hchoice : ∀ idx : Fin segs.length,
      let s := segs[idx.val]'idx.isLt
      ∀ (q : Fin (2 * U)), q ∈ sliceAct s.1 → ∀ (hq1 : s.2.1.val ≤ q.val) (hq2 : q.val ≤ s.2.2.val),
        pool s.2.1 s.2.2 (hsegs_ok s (List.getElem_mem idx.isLt)).1 (choice idx)
          ⟨q.val - s.2.1.val, by omega⟩ =
          targetBit s.1 q :=
    fun idx => Classical.choose_spec (hex_choice idx)
  let encP : Fin (2 * U) → Fin (2 * U) → Fin N → Fin Pcnt := fun a0 b0 ν =>
    ⟨(a0.val * (2 * U) + b0.val) * N + ν.val, by
      have h1a : (a0.val + 1) * (2 * U) ≤ (2 * U) * (2 * U) := Nat.mul_le_mul_right _ (by omega)
      have h1b : (a0.val + 1) * (2 * U) = a0.val * (2 * U) + 2 * U := by ring
      have h1 : a0.val * (2 * U) + b0.val < (2 * U) * (2 * U) := by have := b0.isLt; omega
      have h2a : (a0.val * (2 * U) + b0.val + 1) * N ≤ ((2 * U) * (2 * U)) * N :=
        Nat.mul_le_mul_right N (by omega)
      have h2b : (a0.val * (2 * U) + b0.val + 1) * N = (a0.val * (2 * U) + b0.val) * N + N := by ring
      have := ν.isLt; dsimp only [Pcnt]; omega⟩
  let decA : Fin Pcnt → Fin (2 * U) := fun p =>
    ⟨(p.val / N) / (2 * U), by
      have h1 : p.val / N < (2 * U) * (2 * U) := by rw [Nat.div_lt_iff_lt_mul hNpos]; exact p.isLt
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact h1⟩
  let decB : Fin Pcnt → Fin (2 * U) := fun p => ⟨(p.val / N) % (2 * U), Nat.mod_lt _ (by omega)⟩
  let decN : Fin Pcnt → Fin N := fun p => ⟨p.val % N, Nat.mod_lt _ hNpos⟩
  have hdec_enc : ∀ a0 b0 ν, decA (encP a0 b0 ν) = a0 ∧ decB (encP a0 b0 ν) = b0 ∧ decN (encP a0 b0 ν) = ν := by
    intro a0 b0 ν
    have hdiv : ((a0.val * (2 * U) + b0.val) * N + ν.val) / N = a0.val * (2 * U) + b0.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt ν.isLt, add_zero]
    have hmod : ((a0.val * (2 * U) + b0.val) * N + ν.val) % N = ν.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt ν.isLt]
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
    · dsimp only [decA, encP]
      rw [hdiv, Nat.mul_comm a0.val (2 * U), Nat.mul_add_div (by omega : 0 < 2 * U),
        Nat.div_eq_of_lt b0.isLt, add_zero]
    · dsimp only [decB, encP]
      rw [hdiv, Nat.mul_comm a0.val (2 * U), Nat.mul_add_mod, Nat.mod_eq_of_lt b0.isLt]
    · dsimp only [decN, encP]; exact hmod
  let phiCore : Fin (2 * U) → Fin (2 * U) → Fin N → Fin 2 → Fin U → Bool := fun a0 b0 ν i β =>
    let q := i.val * U + β.val
    if hab : a0.val ≤ b0.val then
      if hq : a0.val ≤ q ∧ q < b0.val + 1 then
        decide (pool a0 b0 hab ν ⟨q - a0.val, by omega⟩ = 1)
      else false
    else false
  let phi : Fin Pcnt → Fin 2 → Fin U → Bool := fun p i β => phiCore (decA p) (decB p) (decN p) i β
  have hphi_encP : ∀ (a0 b0 : Fin (2 * U)) (hab : a0.val ≤ b0.val) (ν : Fin N) (i : Fin 2) (β : Fin U),
      phi (encP a0 b0 ν) i β =
        if hq : a0.val ≤ i.val * U + β.val ∧ i.val * U + β.val < b0.val + 1 then
          decide (pool a0 b0 hab ν ⟨i.val * U + β.val - a0.val, by omega⟩ = 1)
        else false := by
    intro a0 b0 hab ν i β
    obtain ⟨hA, hB, hN⟩ := hdec_enc a0 b0 ν
    change phiCore (decA (encP a0 b0 ν)) (decB (encP a0 b0 ν)) (decN (encP a0 b0 ν)) i β = _
    rw [hA, hB, hN]
    dsimp only [phiCore]
    rw [dif_pos hab]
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
      congr 1; ext idx; simp [List.mem_toFinset]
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
  obtain ⟨C1, hC1fit, hC1rb, hC1size, out1, hC1eval⟩ := build_parity_circuit hut hk2 phi buckets
  have hC1_spec : ∀ (i : Fin 2) (j : Fin k),
      let αj : Fin H := ⟨j.val / U, by rw [Nat.div_lt_iff_lt_mul hU_pos, hHU]; exact Nat.lt_of_lt_of_le j.isLt hk2⟩
      let qj : Fin (2 * U) := ⟨i.val * U + j.val % U, by
        have hi : i.val ≤ 1 := by omega
        have : i.val * U ≤ U := by simpa using Nat.mul_le_mul_right U hi
        have := Nat.mod_lt j.val hU_pos; omega⟩
      qj ∈ sliceAct αj →
      (C1.wires (raw j)).getD (out1 i).val false = decide (targetBit αj qj = 1) := by
    intro i j αj qj hqj_act
    rw [hC1eval i j]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    obtain ⟨p0, hp0_in, hp0_1, hp0_2⟩ := (hchopOf αj).2.2.2.2 qj hqj_act
    have hmem_seg : (αj, p0) ∈ segs := by
      simp only [segs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
      exact ⟨αj, p0, hp0_in, rfl⟩
    obtain ⟨idx0, hidx0, hseg0⟩ := List.mem_iff_getElem.mp hmem_seg
    let idx0F : Fin segs.length := ⟨idx0, hidx0⟩
    have hseg0_eq : segs[idx0F.val]'idx0F.isLt = (αj, p0) := hseg0
    have hseg0_1 : (segs[idx0F.val]'idx0F.isLt).1 = αj := by rw [hseg0_eq]
    constructor
    · rintro ⟨p, hαmem, hφ⟩
      simp only [buckets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hαmem
      rcases hαmem with ⟨idx, hsb, hαeq⟩
      set s := segs[idx.val]'idx.isLt
      have hsab := (hsegs_ok s (List.getElem_mem idx.isLt)).1
      rw [← hsb] at hφ
      change phi (encP s.2.1 s.2.2 (choice idx)) i _ = true at hφ
      rw [hphi_encP s.2.1 s.2.2 hsab (choice idx) i _] at hφ
      split_ifs at hφ with hq
      simp only [decide_eq_true_eq] at hφ
      have hq1 : s.2.1.val ≤ qj.val := hq.1
      have hq2 : qj.val ≤ s.2.2.val := by have hq2' := hq.2; dsimp only [qj, U] at hq2' ⊢; omega
      have hval := hchoice idx qj (by rw [hαeq]; exact hqj_act) hq1 hq2
      have ht_eq : targetBit s.1 qj = targetBit αj qj := by rw [hαeq]
      rw [ht_eq] at hval
      rw [← hval]
      exact hφ
    · intro ht1
      refine ⟨segBucket idx0F, ?_, ?_⟩
      · simp only [buckets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨idx0F, rfl, hseg0_1⟩
      · set s0 := segs[idx0F.val]'idx0F.isLt
        have hs0 : s0 = (αj, p0) := hseg0_eq
        have hs0ab := (hsegs_ok s0 (List.getElem_mem idx0F.isLt)).1
        change phi (encP s0.2.1 s0.2.2 (choice idx0F)) i _ = true
        rw [hphi_encP s0.2.1 s0.2.2 hs0ab (choice idx0F) i _]
        have hq1 : s0.2.1.val ≤ qj.val := by rw [hs0]; exact hp0_1
        have hq2 : qj.val ≤ s0.2.2.val := by rw [hs0]; exact hp0_2
        have hq_in : s0.2.1.val ≤ i.val * U + j.val % U ∧ i.val * U + j.val % U < s0.2.2.val + 1 := by
          dsimp only [qj] at hq1 hq2; omega
        rw [dif_pos hq_in, decide_eq_true_eq]
        have hval := hchoice idx0F qj (by change qj ∈ sliceAct (segs[idx0F.val]'idx0F.isLt).1; rw [hseg0_1]; exact hqj_act) hq1 hq2
        have hval' : pool s0.2.1 s0.2.2 hs0ab (choice idx0F) ⟨i.val * U + j.val % U - s0.2.1.val, by have := hq_in.1; have := hq_in.2; omega⟩ =
            targetBit αj qj := by
          change pool s0.2.1 s0.2.2 hs0ab (choice idx0F) ⟨qj.val - s0.2.1.val, by have := hq_in.1; have := hq_in.2; omega⟩ = targetBit αj qj
          rw [← hseg0_1]; exact hval
        exact hval'.trans ht1
  have hC1_x : ∀ j : Fin k, (C1.wires (raw j)).getD (out1 0).val false = x j := by
    intro j
    have hact : (⟨0 * U + j.val % U, by have := Nat.mod_lt j.val hU_pos; omega⟩ : Fin (2 * U)) ∈
        sliceAct ⟨j.val / U, by rw [Nat.div_lt_iff_lt_mul hU_pos, hHU]; exact Nat.lt_of_lt_of_le j.isLt hk2⟩ := by
      simp only [sliceAct, isAct, Finset.mem_filter, Finset.mem_univ, true_and]
      left
      have hm : j.val / U * U + j.val % U = j.val := by
        have := Nat.div_add_mod j.val U; rw [Nat.mul_comm]; exact this
      exact ⟨by simpa using Nat.mod_lt j.val hU_pos, by simpa [hm] using j.isLt⟩
    have h1 := hC1_spec 0 j hact
    rw [h1]
    have hm : j.val / U * U + j.val % U = j.val := by
      have := Nat.div_add_mod j.val U; rw [Nat.mul_comm]; exact this
    simp only [targetBit, Fin.val_zero, zero_mul, zero_add, Nat.mod_lt j.val hU_pos, dite_true]
    have hj_lt : j.val / U * U + j.val % U < k := by rw [hm]; exact j.isLt
    rw [dif_pos hj_lt]
    have hfin : (⟨j.val / U * U + j.val % U, hj_lt⟩ : Fin k) = j := Fin.ext hm
    rw [hfin]
    exact z2ToBool_boolToZ2 (x j)
  have hC1_v : ∀ j : Fin k, j.val < L0 → j ∉ S → (C1.wires (raw j)).getD (out1 1).val false = vAdv j := by
    intro j hjL hjS
    have hjA : j ∈ Aadv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjL, hjS⟩
    have hact : (⟨1 * U + j.val % U, by have := Nat.mod_lt j.val hU_pos; omega⟩ : Fin (2 * U)) ∈
        sliceAct ⟨j.val / U, by rw [Nat.div_lt_iff_lt_mul hU_pos, hHU]; exact Nat.lt_of_lt_of_le j.isLt hk2⟩ := by
      simp only [sliceAct, isAct, Finset.mem_filter, Finset.mem_univ, true_and]
      right
      have hm : j.val / U * U + j.val % U = j.val := by
        have := Nat.div_add_mod j.val U; rw [Nat.mul_comm]; exact this
      refine ⟨by omega, ?_, ?_⟩
      · simp only [one_mul, Nat.add_sub_cancel_left]; rw [hm]; exact j.isLt
      · have hfin : (⟨j.val / U * U + (1 * U + j.val % U - U), by
            simp only [one_mul, Nat.add_sub_cancel_left]; rw [hm]; exact j.isLt⟩ : Fin k) = j :=
          Fin.ext (by simp only [one_mul, Nat.add_sub_cancel_left]; exact hm)
        rw [hfin]; exact hjA
    have h1 := hC1_spec 1 j hact
    rw [h1]
    have hm : j.val / U * U + j.val % U = j.val := by
      have := Nat.div_add_mod j.val U; rw [Nat.mul_comm]; exact this
    have hnot : ¬ (U + j.val % U < U) := by omega
    simp only [targetBit, Fin.val_one, one_mul, dif_neg hnot, Nat.add_sub_cancel_left]
    have hj_lt : j.val / U * U + j.val % U < k := by rw [hm]; exact j.isLt
    rw [dif_pos hj_lt]
    have hfin : (⟨j.val / U * U + j.val % U, hj_lt⟩ : Fin k) = j := Fin.ext hm
    rw [hfin]
    exact z2ToBool_boolToZ2 (vAdv j)
  refine ⟨C1, out1, hC1fit, hC1rb, ?_, hC1_x, hC1_v⟩
  rw [hsum_buckets] at hC1size
  change C1.size ≤ t + 2 * U + 2 * H + 2 * Pcnt * (U + 2) + segs.length at hC1size
  omega

def mask5Gates (B sWire ltWire vWire hWire : Nat) : List Gate :=
  [Gate.mk GateOp.not [sWire],
   Gate.mk GateOp.and [B, ltWire],
   Gate.mk GateOp.and [B + 1, vWire],
   Gate.mk GateOp.and [sWire, hWire],
   Gate.mk GateOp.or [B + 2, B + 3]]

lemma mask5Gates_spec (B sWire ltWire vWire hWire : Nat)
    (hs : sWire < B) (hlt : ltWire < B) (hv : vWire < B) (hh : hWire < B) :
    (mask5Gates B sWire ltWire vWire hWire).length = 5 ∧
    FanInTwoList (mask5Gates B sWire ltWire vWire hWire) ∧
    ReadsBackFrom B (mask5Gates B sWire ltWire vWire hWire) ∧
    ∀ base : List Bool, base.length = B →
      (evalGates (mask5Gates B sWire ltWire vWire hWire) base).getD (B + 4) false =
        if base.getD sWire false then base.getD hWire false
        else if base.getD ltWire false then base.getD vWire false else false := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro g hg
    simp only [mask5Gates, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · intro idx hidx i hi
    simp only [mask5Gates, List.length_cons, List.length_nil] at hidx
    have h04 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 := by omega
    rcases h04 with rfl | rfl | rfl | rfl | rfl
    · simp only [mask5Gates, List.getD_cons_zero, List.mem_singleton] at hi; omega
    · simp only [mask5Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · simp only [mask5Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · simp only [mask5Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
    · simp only [mask5Gates, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> omega
  · intro base hblen
    let m0 : Gate := ⟨GateOp.not, [sWire]⟩
    let m1 : Gate := ⟨GateOp.and, [B, ltWire]⟩
    let m2 : Gate := ⟨GateOp.and, [B + 1, vWire]⟩
    let m3 : Gate := ⟨GateOp.and, [sWire, hWire]⟩
    let m4 : Gate := ⟨GateOp.or, [B + 2, B + 3]⟩
    set u1 := evalGates [m0] base
    set u2 := evalGates [m1] u1
    set u3 := evalGates [m2] u2
    set u4 := evalGates [m3] u3
    have hu1_len : u1.length = B + 1 := by rw [evalGates_length, hblen]; rfl
    have hu2_len : u2.length = B + 2 := by rw [evalGates_length, hu1_len]; rfl
    have hu3_len : u3.length = B + 3 := by rw [evalGates_length, hu2_len]; rfl
    have hu4_len : u4.length = B + 4 := by rw [evalGates_length, hu3_len]; rfl
    have hsplitM : mask5Gates B sWire ltWire vWire hWire = ((([m0] ++ [m1]) ++ [m2]) ++ [m3]) ++ [m4] := rfl
    rw [hsplitM, evalGates_append, evalGates_append, evalGates_append, evalGates_append]
    change (evalGates [m4] u4).getD (B + 4) false = _
    rw [← hu4_len, evalGates_singleton_last]
    have hvm0 : u1.getD B false = !(base.getD sWire false) := by
      dsimp only [u1]; rw [← hblen, evalGates_singleton_last]; rfl
    have hvm1 : u2.getD (B + 1) false = (!(base.getD sWire false) && base.getD ltWire false) := by
      dsimp only [u2]; rw [← hu1_len, evalGates_singleton_last]
      dsimp only [m1, GateOp.eval, List.map]
      rw [hvm0, evalGates_getD_prefix [m0] base ltWire (by omega)]; simp
    have hvm2 : u3.getD (B + 2) false =
        ((!(base.getD sWire false) && base.getD ltWire false) && base.getD vWire false) := by
      dsimp only [u3]; rw [← hu2_len, evalGates_singleton_last]
      dsimp only [m2, GateOp.eval, List.map]
      rw [hvm1, evalGates_getD_prefix [m1] u1 vWire (by omega),
        evalGates_getD_prefix [m0] base vWire (by omega)]; simp
    have hvm3 : u4.getD (B + 3) false = (base.getD sWire false && base.getD hWire false) := by
      dsimp only [u4]; rw [← hu3_len, evalGates_singleton_last]
      dsimp only [m3, GateOp.eval, List.map]
      rw [evalGates_getD_prefix [m2] u2 sWire (by omega), evalGates_getD_prefix [m1] u1 sWire (by omega),
        evalGates_getD_prefix [m0] base sWire (by omega),
        evalGates_getD_prefix [m2] u2 hWire (by omega), evalGates_getD_prefix [m1] u1 hWire (by omega),
        evalGates_getD_prefix [m0] base hWire (by omega)]; simp
    have hvm2_4 : u4.getD (B + 2) false =
        ((!(base.getD sWire false) && base.getD ltWire false) && base.getD vWire false) := by
      rw [evalGates_getD_prefix [m3] u3 (B + 2) (by omega), hvm2]
    dsimp only [m4, GateOp.eval, List.map]
    rw [hvm2_4, hvm3]
    cases base.getD sWire false <;> cases base.getD ltWire false <;> cases base.getD vWire false <;>
      cases base.getD hWire false <;> rfl

lemma shared_compiler_1892 {a k t : Nat} (ha : 3 ≤ a) (ht : 10000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (S : Finset (Fin k)) (hS_card : S.card = k / a)
    (CS : Circuit) (hCS_fit : FanInTwo CS) (hCS_rb : ReadsBack (t + 2) CS)
    (hCS_sz : CS.size ≤ k / (64 * a * t)) (pS : Fin (t + 2 + CS.size))
    (hpS : ∀ j : Fin k, (CS.wires (List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true])).getD pS.val false = decide (j ∈ S))
    (L0 : Nat) (hL0_card : (Finset.univ.filter (fun j : Fin k => j.val < L0 ∧ j ∉ S)).card = k / 2 - (k / a) / 2)
    [Fact (Nat.Prime 2)]
    (φ : GaloisField 2 t ≃ₗ[ZMod 2] (Fin t → ZMod 2))
    (x vAdv : Fin k → Bool)
    (c : Fin (k / (65536 * a * t ^ 2)) → GaloisField 2 t) :
    let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]
    let embed : Fin k → GaloisField 2 t := fun j => φ.symm (fun i : Fin t => boolToZ2 (j.val.testBit i.val))
    let y : Fin k → Bool := fun j =>
      if j ∈ S then decide (φ (∑ i : Fin (k / (65536 * a * t ^ 2)), c i * (embed j) ^ i.val) ⟨0, by nlinarith only [ha, ht]⟩ = 1)
      else if j.val < L0 then vAdv j else false
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
      ∃ p q : Fin (t + 2 + C.size), ∀ j : Fin k,
        (C.wires (raw j)).getD p.val false = x j ∧ (C.wires (raw j)).getD q.val false = y j := by
  intro raw embed y
  have ht100 : 100 ≤ t := by nlinarith only [ha, ht]
  obtain ⟨C1, out1, hC1fit, hC1rb, hC1size, hC1_x, hC1_v⟩ :=
    shared_compiler_base ha ht hk1 hk2 S L0 hL0_card x vAdv
  set B1 := t + 2 + C1.gates.length
  have hout0_lt1 : (out1 0).val < B1 := (out1 0).isLt
  have hout1_lt1 : (out1 1).val < B1 := (out1 1).isLt
  have hB1_ge : t + 2 ≤ B1 := by omega
  obtain ⟨hSlen, hSfit, hSrb, hSeval⟩ := shiftCircuit_spec t B1 CS hB1_ge hCS_fit hCS_rb
  let gsS := shiftCircuit t B1 CS
  have hSlen' : gsS.length = CS.size := hSlen
  set sWire := shiftWire t B1 pS.val
  have hsWire_lt : sWire < B1 + gsS.length := by
    rw [hSlen']; simp only [sWire, shiftWire]; have := pS.isLt; split_ifs <;> omega
  set B2 := B1 + gsS.length
  obtain ⟨hClen, hCout, hCfit, hCrb, hCeval⟩ := ltConstGates_spec t B2 L0 (by omega)
  let resC := ltConstGates t B2 L0
  have hClen' : resC.1.length ≤ 2 * t := hClen
  have hCout' : resC.2 < B2 + resC.1.length := hCout
  set B3 := B2 + resC.1.length
  obtain ⟨gsP, hWire, hPlen, hPout, hPfit, hPrb, hPeval⟩ := poly_eval_circuit ht100 φ c B3 (by omega)
  set B4 := B3 + gsP.length
  have hout0_lt4 : (out1 0).val < B4 := by omega
  have hout1_lt4 : (out1 1).val < B4 := by omega
  have hsWire_lt4 : sWire < B4 := by omega
  have hltWire_lt4 : resC.2 < B4 := by omega
  have hhWire_lt4 : hWire < B4 := by omega
  obtain ⟨hMlen, hMfit, hMrb, hMeval⟩ :=
    mask5Gates_spec B4 sWire resC.2 (out1 1).val hWire hsWire_lt4 hltWire_lt4 hout1_lt4 hhWire_lt4
  let gsM := mask5Gates B4 sWire resC.2 (out1 1).val hWire
  let allGates := C1.gates ++ gsS ++ resC.1 ++ gsP ++ gsM
  let C : Circuit := ⟨allGates, B4 + 4⟩
  have hCfit_all : FanInTwo C := by
    have hc1 : FanInTwoList C1.gates := hC1fit
    exact FanInTwoList_append (FanInTwoList_append (FanInTwoList_append (FanInTwoList_append hc1 hSfit) hCfit) hPfit) hMfit
  have hCrb_all : ReadsBack (t + 2) C := by
    have r0 : ReadsBackFrom (t + 2) C1.gates := hC1rb
    have r1 := ReadsBackFrom_append r0 hSrb
    have hCrb' : ReadsBackFrom (t + 2 + (C1.gates ++ gsS).length) resC.1 := by
      rw [List.length_append, ← Nat.add_assoc]; exact hCrb
    have r2 := ReadsBackFrom_append r1 hCrb'
    have hPrb' : ReadsBackFrom (t + 2 + (C1.gates ++ gsS ++ resC.1).length) gsP := by
      rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]; exact hPrb
    have r3 := ReadsBackFrom_append r2 hPrb'
    have hMrb' : ReadsBackFrom (t + 2 + (C1.gates ++ gsS ++ resC.1 ++ gsP).length) gsM := by
      rw [List.length_append, List.length_append, List.length_append,
        ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact hMrb
    exact ReadsBackFrom_append r3 hMrb'
  have hCsize_le : C.size ≤ 3 * k / (2 * t) := by
    have hbud := budget_bound_1892 ha ht hk1 hk2
    dsimp only at hbud hC1size hPlen
    change (C1.gates ++ gsS ++ resC.1 ++ gsP ++ gsM).length ≤ 3 * k / (2 * t)
    simp only [List.length_append]
    have hC1_eq : C1.gates.length = C1.size := rfl
    have hMlen' : gsM.length = 5 := hMlen
    omega
  have hp_lt : (out1 0).val < t + 2 + C.size := by
    change (out1 0).val < t + 2 + (C1.gates ++ gsS ++ resC.1 ++ gsP ++ gsM).length
    simp only [List.length_append]; omega
  have hq_lt : B4 + 4 < t + 2 + C.size := by
    change B4 + 4 < t + 2 + (C1.gates ++ gsS ++ resC.1 ++ gsP ++ gsM).length
    simp only [List.length_append]
    have hMlen' : gsM.length = 5 := hMlen
    omega
  refine ⟨C, hCfit_all, hCrb_all, hCsize_le, ⟨(out1 0).val, hp_lt⟩, ⟨B4 + 4, hq_lt⟩, ?_⟩
  intro j
  have hraw_len : (raw j).length = t + 2 := by simp [raw]
  have hraw_bit : ∀ i < t, (raw j).getD i false = j.val.testBit i := by
    intro i hi; simp [raw, List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
  have hraw_false : (raw j).getD t false = false := by simp [raw, List.getD_eq_getElem?_getD]
  have hraw_true : (raw j).getD (t + 1) false = true := by simp [raw, List.getD_eq_getElem?_getD]
  set w0 := raw j
  set w1 := evalGates C1.gates w0
  set w2 := evalGates gsS w1
  set w3 := evalGates resC.1 w2
  set w4 := evalGates gsP w3
  have hw1_len : w1.length = B1 := by rw [evalGates_length, hraw_len]
  have hw2_len : w2.length = B2 := by rw [evalGates_length, hw1_len]
  have hw3_len : w3.length = B3 := by rw [evalGates_length, hw2_len]
  have hw4_len : w4.length = B4 := by rw [evalGates_length, hw3_len]
  have hCw : C.wires (raw j) = evalGates gsM w4 := by
    change evalGates allGates w0 = evalGates gsM w4
    simp only [allGates, evalGates_append, w1, w2, w3, w4]
  rw [hCw]
  constructor
  · dsimp only
    rw [evalGates_getD_prefix gsM w4 _ (by rw [hw4_len]; exact hout0_lt4),
      evalGates_getD_prefix gsP w3 _ (by rw [hw3_len]; omega),
      evalGates_getD_prefix resC.1 w2 _ (by rw [hw2_len]; omega),
      evalGates_getD_prefix gsS w1 _ (by rw [hw1_len]; exact hout0_lt1)]
    exact hC1_x j
  · have hw1_agree : ∀ i < t + 2, w1.getD i false = w0.getD i false := fun i hi =>
      evalGates_getD_prefix C1.gates w0 i (by rw [hraw_len]; exact hi)
    have hs_val : w4.getD sWire false = decide (j ∈ S) := by
      rw [evalGates_getD_prefix gsP w3 _ (by rw [hw3_len]; omega),
        evalGates_getD_prefix resC.1 w2 _ (by rw [hw2_len]; exact hsWire_lt),
        hSeval w0 w1 hraw_len hw1_len hw1_agree pS.val pS.isLt]
      exact hpS j
    have hw2_bit : ∀ i < t, w2.getD i false = j.val.testBit i := fun i hi => by
      rw [evalGates_getD_prefix gsS w1 i (by omega), hw1_agree i (by omega), hraw_bit i hi]
    have hw2_false : w2.getD t false = false := by
      rw [evalGates_getD_prefix gsS w1 t (by omega), hw1_agree t (by omega), hraw_false]
    have hw2_true : w2.getD (t + 1) false = true := by
      rw [evalGates_getD_prefix gsS w1 (t + 1) (by omega), hw1_agree (t + 1) (by omega), hraw_true]
    have hlt_val : w4.getD resC.2 false = decide (j.val < L0) := by
      rw [evalGates_getD_prefix gsP w3 _ (by rw [hw3_len]; exact hCout')]
      exact hCeval j.val w2 (Nat.lt_of_lt_of_le j.isLt hk2) hw2_len hw2_bit hw2_false hw2_true
    have hw3_bit : ∀ i : Fin t, w3.getD i.val false = j.val.testBit i.val := fun i => by
      rw [evalGates_getD_prefix resC.1 w2 i.val (by omega), hw2_bit i.val i.isLt]
    have hw3_false : w3.getD t false = false := by
      rw [evalGates_getD_prefix resC.1 w2 t (by omega), hw2_false]
    have hw3_true : w3.getD (t + 1) false = true := by
      rw [evalGates_getD_prefix resC.1 w2 (t + 1) (by omega), hw2_true]
    have hh_val : w4.getD hWire false =
        decide (φ (∑ i : Fin (k / (65536 * a * t ^ 2)), c i * (embed j) ^ i.val) ⟨0, by omega⟩ = 1) :=
      hPeval j.val w3 hw3_len hw3_bit hw3_false hw3_true
    have hvraw_val : w4.getD (out1 1).val false = (C1.wires (raw j)).getD (out1 1).val false := by
      rw [evalGates_getD_prefix gsP w3 _ (by rw [hw3_len]; omega),
        evalGates_getD_prefix resC.1 w2 _ (by rw [hw2_len]; omega),
        evalGates_getD_prefix gsS w1 _ (by rw [hw1_len]; exact hout1_lt1)]
      rfl
    rw [hMeval w4 hw4_len, hs_val, hlt_val, hh_val, hvraw_val]
    dsimp only [y]
    by_cases hjS : j ∈ S
    · simp [hjS]
    · by_cases hjL : j.val < L0
      · simp only [hjS, hjL, ↓reduceIte, decide_false, Bool.false_eq_true, decide_true]
        exact hC1_v j hjL hjS
      · simp [hjS, hjL]

lemma card_joined_le {k t : Nat} (ht500 : 500 ≤ t) (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t) :
    let name := Fin k → Bool
    let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]
    let joined := fun (x y : name) => ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧ ∃ p q : Fin (t + 2 + C.size), ∀ j,
        (C.wires (raw j)).getD p.val false = x j ∧ (C.wires (raw j)).getD q.val false = y j
    (Finset.univ.filter (fun p : name × name => joined p.1 p.2)).card ≤ 2 ^ (3 * k / 2) := by
  intro name raw joined
  have hacc := card_accepts_le ht500 hk1 hk2
  dsimp only at hacc
  set Acc := Finset.univ.filter (fun y : Fin 2 → Fin k → ZMod 2 =>
    ∃ C : Circuit, FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧
      ∃ out : Fin 2 → Fin (t + 2 + C.size), ∀ i j,
        (C.wires (raw j)).getD (out i).val false = decide (y i j = 1))
  have hbij : (Finset.univ.filter (fun p : name × name => joined p.1 p.2)).card = Acc.card := by
    refine Finset.card_bij (fun p _ i j => if i.val = 0 then boolToZ2 (p.1 j) else boolToZ2 (p.2 j)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, joined] at hp
      simp only [Acc, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hp with ⟨C, h1, h2, h3, p0, q0, h4⟩
      refine ⟨C, h1, h2, h3, fun i => if i.val = 0 then p0 else q0, ?_⟩
      intro i j
      fin_cases i
      · simp only [Fin.val_zero, ↓reduceIte, (h4 j).1]
        exact (z2ToBool_boolToZ2 (p.1 j)).symm
      · simp only [Fin.val_one, one_ne_zero, ↓reduceIte, (h4 j).2]
        exact (z2ToBool_boolToZ2 (p.2 j)).symm
    · intro p1 _ p2 _ heq
      apply Prod.ext <;> funext j
      · have h0 := congrFun (congrFun heq 0) j
        simp only [Fin.val_zero, ↓reduceIte] at h0
        have := congrArg z2ToBool h0; simpa only [z2ToBool_boolToZ2] using this
      · have h1 := congrFun (congrFun heq 1) j
        simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at h1
        have := congrArg z2ToBool h1; simpa only [z2ToBool_boolToZ2] using this
    · intro y hy
      simp only [Acc, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(fun j => z2ToBool (y 0 j), fun j => z2ToBool (y 1 j)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, joined]
        rcases hy with ⟨C, h1, h2, h3, out, h4⟩
        exact ⟨C, h1, h2, h3, out 0, out 1, fun j => ⟨h4 0 j, h4 1 j⟩⟩
      · ext i j
        fin_cases i
        · simp [boolToZ2_z2ToBool]
        · simp [boolToZ2_z2ToBool]
  rw [hbij]; exact hacc

lemma exists_good_shift {k m r t : Nat}
    (S Aadv : Finset (Fin k))
    (hS_card : S.card = m)
    (hAadv_card : Aadv.card = k / 2 - m / 2)
    (hAadv_disj : Disjoint Aadv S)
    (H : Submodule (ZMod 2) (Fin k → ZMod 2))
    [Fintype ↥H]
    (hH_card : Fintype.card ↥H ≤ 2 ^ (r * t))
    (hH_supp : ∀ h ∈ H, ∀ j, j ∉ S → h j = 0)
    (hrt_le : r * t + 2 ≤ m / 4)
    (joined : (Fin k → Bool) → (Fin k → Bool) → Prop)
    (hjoined_tot : (Finset.univ.filter (fun p : (Fin k → Bool) × (Fin k → Bool) => joined p.1 p.2)).card ≤ 2 ^ (3 * k / 2)) :
    ∃ vZ sZ : Fin k → ZMod 2,
      (∀ j, j ∉ Aadv → vZ j = 0) ∧
      (∀ j, j ∉ S → sZ j = 0) ∧
      sZ ∉ H ∧
      2 ^ (m / 4) * ((Finset.univ : Finset (Fin k → Bool)).filter
        (fun x => ∃ h ∈ H, joined x (toName (vZ + sZ + h)))).card ≤ 2 ^ k := by
  let name := Fin k → Bool
  set Adv : Finset (Fin k → ZMod 2) := Finset.univ.filter (fun v => ∀ j, j ∉ Aadv → v j = 0)
  set Sbits : Finset (Fin k → ZMod 2) := Finset.univ.filter (fun s => ∀ j, j ∉ S → s j = 0)
  set Hfin : Finset (Fin k → ZMod 2) := Finset.univ.filter (fun h => h ∈ H)
  set Shift : Finset (Fin k → ZMod 2) := Sbits \ Hfin
  have hAdv_card : Adv.card = 2 ^ (k / 2 - m / 2) := by
    let eA : { v : Fin k → ZMod 2 // v ∈ Adv } ≃ (↥Aadv → ZMod 2) :=
      { toFun := fun v j => v.1 j.1
        invFun := fun f =>
          ⟨fun j => if hj : j ∈ Aadv then f ⟨j, hj⟩ else 0, by
            simp only [Adv, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj; simp [hj]⟩
        left_inv := fun ⟨v, hv⟩ => by
          apply Subtype.ext; ext j
          simp only [Adv, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          by_cases hj : j ∈ Aadv
          · simp [hj]
          · simp [hj, hv j hj]
        right_inv := fun f => by ext ⟨j, hj⟩; simp [hj] }
    rw [← Fintype.card_coe, Fintype.card_congr eA, Fintype.card_fun, Fintype.card_coe, ZMod.card 2, hAadv_card]
  have hSbits_card : Sbits.card = 2 ^ m := by
    let eS : { s : Fin k → ZMod 2 // s ∈ Sbits } ≃ (↥S → ZMod 2) :=
      { toFun := fun s j => s.1 j.1
        invFun := fun f =>
          ⟨fun j => if hj : j ∈ S then f ⟨j, hj⟩ else 0, by
            simp only [Sbits, Finset.mem_filter, Finset.mem_univ, true_and]
            intro j hj; simp [hj]⟩
        left_inv := fun ⟨s, hs⟩ => by
          apply Subtype.ext; ext j
          simp only [Sbits, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          by_cases hj : j ∈ S
          · simp [hj]
          · simp [hj, hs j hj]
        right_inv := fun f => by ext ⟨j, hj⟩; simp [hj] }
    rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_fun, Fintype.card_coe, ZMod.card 2, hS_card]
  have hHfin_sub : Hfin ⊆ Sbits := by
    intro h hh
    simp only [Hfin, Sbits, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact hH_supp h hh
  have hHfin_card : Hfin.card = Fintype.card ↥H := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨h, hh⟩ => ⟨h, (Finset.mem_filter.mp hh).2⟩
        invFun := fun ⟨h, hh⟩ => ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hShift_card : 2 ^ (m - 1) ≤ Shift.card := by
    have hdiff : Shift.card = Sbits.card - Hfin.card := Finset.card_sdiff_of_subset hHfin_sub
    rw [hdiff, hSbits_card, hHfin_card]
    have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, pow_succ, mul_comm]
    have hH_half : Fintype.card ↥H ≤ 2 ^ (m - 1) :=
      le_trans hH_card (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  let bad : (Fin k → ZMod 2) × (Fin k → ZMod 2) → Nat := fun p =>
    ((Finset.univ : Finset name).filter (fun x => ∃ h ∈ Hfin, joined x (toName (p.1 + p.2 + h)))).card
  have hsum_bad : ∑ p ∈ Adv ×ˢ Shift, bad p ≤ Hfin.card * 2 ^ (3 * k / 2) := by
    have hle1 : ∀ p ∈ Adv ×ˢ Shift, bad p ≤
        ∑ h ∈ Hfin, ((Finset.univ : Finset name).filter (fun x => joined x (toName (p.1 + p.2 + h)))).card := by
      intro p _
      have hsub : (Finset.univ : Finset name).filter (fun x => ∃ h ∈ Hfin, joined x (toName (p.1 + p.2 + h))) ⊆
          Hfin.biUnion (fun h => (Finset.univ : Finset name).filter (fun x => joined x (toName (p.1 + p.2 + h)))) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨h, hh, hj⟩
        exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hstep1 := Finset.sum_le_sum hle1
    rw [Finset.sum_comm] at hstep1
    have hfix_h : ∀ h ∈ Hfin,
        ∑ p ∈ Adv ×ˢ Shift, ((Finset.univ : Finset name).filter (fun x => joined x (toName (p.1 + p.2 + h)))).card ≤
          2 ^ (3 * k / 2) := by
      intro h hh
      have hsub_prod : Adv ×ˢ Shift ⊆ Adv ×ˢ Sbits :=
        Finset.product_subset_product (Finset.Subset.refl Adv) Finset.sdiff_subset
      have hle_sbits : ∑ p ∈ Adv ×ˢ Shift, ((Finset.univ : Finset name).filter (fun x => joined x (toName (p.1 + p.2 + h)))).card ≤
          ∑ p ∈ Adv ×ˢ Sbits, ((Finset.univ : Finset name).filter (fun x => joined x (toName (p.1 + p.2 + h)))).card :=
        Finset.sum_le_sum_of_subset hsub_prod
      refine le_trans hle_sbits (le_trans ?_ hjoined_tot)
      rw [← Finset.card_sigma]
      refine Finset.card_le_card_of_injOn (fun q => (q.2, toName (q.1.1 + q.1.2 + h))) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq.2
      · intro q1 hq1 q2 hq2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, Adv, Sbits, Finset.mem_filter, Finset.mem_univ,
          true_and] at hq1 hq2
        have hx_eq : q1.2 = q2.2 := (Prod.mk.inj heq).1
        have hy_eq : q1.1.1 + q1.1.2 + h = q2.1.1 + q2.1.2 + h := toName_inj (Prod.mk.inj heq).2
        have hsum_eq : q1.1.1 + q1.1.2 = q2.1.1 + q2.1.2 := add_right_cancel hy_eq
        have hv_eq : q1.1.1 = q2.1.1 := by
          ext j
          by_cases hj : j ∈ Aadv
          · have hjS : j ∉ S := Finset.disjoint_left.mp hAadv_disj hj
            have h1 := congrFun hsum_eq j
            simp only [Pi.add_apply, hq1.1.2 j hjS, hq2.1.2 j hjS, add_zero] at h1
            exact h1
          · rw [hq1.1.1 j hj, hq2.1.1 j hj]
        have hs_eq : q1.1.2 = q2.1.2 := by rw [hv_eq] at hsum_eq; exact add_left_cancel hsum_eq
        exact Sigma.ext (Prod.ext hv_eq hs_eq) (heq_of_eq hx_eq)
    calc
      ∑ p ∈ Adv ×ˢ Shift, bad p
        ≤ ∑ h ∈ Hfin, ∑ p ∈ Adv ×ˢ Shift,
            ((Finset.univ : Finset name).filter (fun x => joined x (toName (p.1 + p.2 + h)))).card := hstep1
      _ ≤ ∑ _ ∈ Hfin, 2 ^ (3 * k / 2) := Finset.sum_le_sum hfix_h
      _ = Hfin.card * 2 ^ (3 * k / 2) := by rw [Finset.sum_const, smul_eq_mul]
  have havg_ineq : 2 ^ (m / 4) * (Hfin.card * 2 ^ (3 * k / 2)) ≤ (Adv ×ˢ Shift).card * 2 ^ k := by
    rw [Finset.card_product, hAdv_card]
    have h1 : 2 ^ (m / 4) * (Hfin.card * 2 ^ (3 * k / 2)) ≤ 2 ^ (m / 4 + r * t + 3 * k / 2) := by
      have hHle : Hfin.card ≤ 2 ^ (r * t) := by rw [hHfin_card]; exact hH_card
      calc
        2 ^ (m / 4) * (Hfin.card * 2 ^ (3 * k / 2))
          ≤ 2 ^ (m / 4) * (2 ^ (r * t) * 2 ^ (3 * k / 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hHle)
        _ = 2 ^ (m / 4 + r * t + 3 * k / 2) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    have h2 : 2 ^ (k / 2 - m / 2 + (m - 1) + k) ≤ 2 ^ (k / 2 - m / 2) * Shift.card * 2 ^ k := by
      calc
        2 ^ (k / 2 - m / 2 + (m - 1) + k) = 2 ^ (k / 2 - m / 2) * 2 ^ (m - 1) * 2 ^ k := by
          rw [pow_add, pow_add]
        _ ≤ 2 ^ (k / 2 - m / 2) * Shift.card * 2 ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hShift_card)
    have hmk : m ≤ k := by
      have h1 : S.card ≤ k := by simpa using Finset.card_le_univ S
      omega
    have hexp : m / 4 + r * t + 3 * k / 2 ≤ k / 2 - m / 2 + (m - 1) + k := by omega
    exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by omega) hexp) h2)
  have hprod_ne : (Adv ×ˢ Shift).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hc : (Adv ×ˢ Shift).card = 0 := by rw [hemp]; rfl
    rw [Finset.card_product, hAdv_card] at hc
    have hpos1 : 0 < 2 ^ (k / 2 - m / 2) := Nat.pow_pos (by omega)
    have hpos2 : 0 < Shift.card := lt_of_lt_of_le (Nat.pow_pos (by omega)) hShift_card
    have : 0 < 2 ^ (k / 2 - m / 2) * Shift.card := Nat.mul_pos hpos1 hpos2
    omega
  have hex_good : ∃ p ∈ Adv ×ˢ Shift, 2 ^ (m / 4) * bad p ≤ 2 ^ k := by
    by_contra hall
    push_neg at hall
    have hstrict : (Adv ×ˢ Shift).card * 2 ^ k < ∑ p ∈ Adv ×ˢ Shift, (2 ^ (m / 4) * bad p) := by
      have h1 : ∑ _ ∈ Adv ×ˢ Shift, 2 ^ k < ∑ p ∈ Adv ×ˢ Shift, (2 ^ (m / 4) * bad p) :=
        Finset.sum_lt_sum_of_nonempty hprod_ne (fun p hp => hall p hp)
      simpa [Finset.sum_const, smul_eq_mul] using h1
    rw [← Finset.mul_sum] at hstrict
    have hle := le_trans (Nat.mul_le_mul_left _ hsum_bad) havg_ineq
    omega
  obtain ⟨⟨vZ, sZ⟩, hp_mem, hbad_ok⟩ := hex_good
  obtain ⟨hvAdv, hsShift⟩ := Finset.mem_product.mp hp_mem
  refine ⟨vZ, sZ, (Finset.mem_filter.mp hvAdv).2,
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hsShift).1).2, ?_, ?_⟩
  · intro hmem
    exact (Finset.mem_sdiff.mp hsShift).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  · convert hbad_ok using 3
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Hfin]

lemma part_main_1892 {a k t : Nat} (ha : 3 ≤ a) (ht : 10000000 * a * a ≤ t)
    (hk1 : 2 ^ (t - 1) < k) (hk2 : k ≤ 2 ^ t)
    (S : Finset (Fin k)) (hS_card : S.card = k / a)
    (CS : Circuit) (hCS_fit : FanInTwo CS) (hCS_rb : ReadsBack (t + 2) CS)
    (hCS_sz : CS.size ≤ k / (64 * a * t)) (pS : Fin (t + 2 + CS.size))
    (hpS : ∀ j : Fin k, (CS.wires (List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true])).getD pS.val false = decide (j ∈ S)) :
    let name := Fin k → Bool
    let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false, true]
    let joined := fun (x y : name) => ∃ C : Circuit,
      FanInTwo C ∧ ReadsBack (t + 2) C ∧ C.size ≤ 3 * k / (2 * t) ∧ ∃ p q : Fin (t + 2 + C.size), ∀ j,
        (C.wires (raw j)).getD p.val false = x j ∧ (C.wires (raw j)).getD q.val false = y j
    let m := k / a
    let r := k / (65536 * a * t ^ 2)
    ∃ (v : name) (P N : Finset name), P.Nonempty ∧ P.card = N.card ∧
      (∀ y ∈ P ∪ N, ∀ j, j ∉ S → y j = v j) ∧
      (∀ x, ∀ y ∈ P, joined x y) ∧
      2 ^ (m / 4) * ((Finset.univ : Finset name).filter (fun x => ∃ y ∈ N, joined x y)).card ≤ 2 ^ k ∧
      ∀ F : DMFormula k,
        let yes := fun (T : Finset name) => (T.filter (fun y => F.eval y = true)).card
        ((r + 1) * Nat.dist (yes P) (yes N)) ^ 2 ≤ F.leaves * P.card ^ 2 := by
  intro name raw joined m r
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 t
  letI : Fintype F := Fintype.ofFinite F
  have ht_pos : 1 ≤ t := by nlinarith only [ha, ht]
  have ht500 : 500 ≤ t := by nlinarith only [ha, ht]
  have hF_rank : Module.finrank (ZMod 2) F = t := by
    have hc : Fintype.card F = 2 ^ t := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 t (by omega)
    have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [ZMod.card 2] at h1
    have h2 : 2 ^ Module.finrank (ZMod 2) F = 2 ^ t := by rw [← h1, hc]
    exact Nat.pow_right_injective (by omega) h2
  let φ : F ≃ₗ[ZMod 2] (Fin t → ZMod 2) :=
    LinearEquiv.ofFinrankEq F (Fin t → ZMod 2) (by rw [hF_rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin])
  let embed : Fin k → F := fun j => φ.symm (fun i : Fin t => boolToZ2 (j.val.testBit i.val))
  let evalH : (Fin r → F) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    { toFun := fun c j => if j ∈ S then φ (∑ i : Fin r, c i * (embed j) ^ i.val) ⟨0, by omega⟩ else 0
      map_add' := fun c1 c2 => by
        ext j; by_cases hj : j ∈ S <;> simp [hj, add_mul, Finset.sum_add_distrib, map_add]
      map_smul' := fun s c => by
        ext j; by_cases hj : j ∈ S <;> simp [hj, Finset.mul_sum, map_smul] }
  let H := LinearMap.range evalH
  letI : Fintype ↥H := Fintype.ofFinite ↥H
  obtain ⟨hH_card, hH_supp, hH_rwise⟩ := poly_subspace_properties (r := r) ht_pos hk2 S φ
  have hH_card' : Fintype.card ↥H ≤ 2 ^ (r * t) := hH_card
  have hLadv_le : k / 2 - m / 2 ≤ k - S.card := by rw [hS_card]; dsimp only [m]; omega
  obtain ⟨L0, hL0_le, hL0_card⟩ := exists_advice_prefix S (k / 2 - m / 2) hLadv_le
  set Aadv : Finset (Fin k) := Finset.univ.filter (fun j : Fin k => j.val < L0 ∧ j ∉ S)
  have hAadv_disj : Disjoint Aadv S := by
    rw [Finset.disjoint_left]; intro j h1 h2
    exact (Finset.mem_filter.mp h1).2.2 h2
  have hrt_le : r * t + 2 ≤ m / 4 := by
    have ht_big : 10000000 ≤ t := by nlinarith only [ha, ht]
    have ht5_lt_k : t ^ 5 < k := lt_of_le_of_lt (pow_five_le_pow_two_sub t (by omega)) hk1
    have hka_big : 1000 * a ≤ k := by
      have : 1000 * a ≤ t := by nlinarith only [ha, ht]
      have : t ≤ t ^ 5 := by rw [show t ^ 5 = t * t ^ 4 by ring]; exact Nat.le_mul_of_pos_right t (Nat.pow_pos ht_pos)
      omega
    have hm_ge : 1000 ≤ m := by
      dsimp only [m]; rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hrt_m : r * t * 65536 ≤ m := by
      have h1 : r * (65536 * a * t ^ 2) ≤ k := Nat.div_mul_le_self k (65536 * a * t ^ 2)
      have h2 : (r * t * 65536) * a ≤ k := by
        have ht1 : t ≤ t ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left t ht_pos
        calc
          (r * t * 65536) * a = r * (65536 * a * t) := by ring
          _ ≤ r * (65536 * a * t ^ 2) := Nat.mul_le_mul_left r (Nat.mul_le_mul_left (65536 * a) ht1)
          _ ≤ k := h1
      dsimp only [m]; rw [Nat.le_div_iff_mul_le (by omega)]; exact h2
    omega
  have hjoined_tot : (Finset.univ.filter (fun p : name × name => joined p.1 p.2)).card ≤ 2 ^ (3 * k / 2) :=
    card_joined_le ht500 hk1 hk2
  obtain ⟨vZ, sZ, hv_zero, hs_zero, hs_not_H, hbad_ok⟩ :=
    exists_good_shift S Aadv hS_card hL0_card hAadv_disj H hH_card' hH_supp hrt_le joined hjoined_tot
  have hdual : ∀ α : Fin k → ZMod 2,
      (∀ h ∈ H, ∑ j : Fin k, α j * h j = 0) →
      (∑ j : Fin k, α j * sZ j = 1) →
      r + 1 ≤ (Finset.univ.filter (fun j : Fin k => α j ≠ 0)).card := by
    intro α horth hs1
    have hex_S : ∃ j ∈ S, α j ≠ 0 := by
      by_contra hall
      push_neg at hall
      have h0 : ∑ j : Fin k, α j * sZ j = 0 := by
        apply Finset.sum_eq_zero; intro j _
        by_cases hjS : j ∈ S
        · rw [hall j hjS, zero_mul]
        · rw [hs_zero j hjS, mul_zero]
      rw [h0] at hs1
      exact zero_ne_one hs1
    have hrS := hH_rwise α horth hex_S
    have hsub : Finset.univ.filter (fun j : Fin k => j ∈ S ∧ α j ≠ 0) ⊆
        Finset.univ.filter (fun j : Fin k => α j ≠ 0) := by
      intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.2
    exact le_trans hrS (Finset.card_le_card hsub)
  obtain ⟨hP_ne, hPN_card, hform⟩ := coset_formula_bound H vZ sZ hs_not_H hdual
  let P : Finset name := Finset.univ.filter (fun y => ∃ h ∈ H, y = toName (vZ + h))
  let N : Finset name := Finset.univ.filter (fun y => ∃ h ∈ H, y = toName (vZ + sZ + h))
  refine ⟨toName vZ, P, N, hP_ne, hPN_card, ?_, ?_, ?_, hform⟩
  · intro y hy j hjS
    simp only [Finset.mem_union, P, N, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩
    · simp [toName, Pi.add_apply, hH_supp h hh j hjS]
    · simp [toName, Pi.add_apply, hs_zero j hjS, hH_supp h hh j hjS]
  · intro x y hyP
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hyP
    rcases hyP with ⟨h, ⟨c, rfl⟩, rfl⟩
    obtain ⟨C, h1, h2, h3, p0, q0, h4⟩ :=
      shared_compiler_1892 ha ht hk1 hk2 S hS_card CS hCS_fit hCS_rb hCS_sz pS hpS
        L0 hL0_card φ x (toName vZ) c
    refine ⟨C, h1, h2, h3, p0, q0, ?_⟩
    intro j
    obtain ⟨hxj, hyj⟩ := h4 j
    refine ⟨hxj, ?_⟩
    rw [hyj]
    dsimp only [toName, z2ToBool, Pi.add_apply, evalH, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hjS : j ∈ S
    · have hjA : j ∉ Aadv := Finset.disjoint_right.mp hAadv_disj hjS
      simp [hjS, hv_zero j hjA, embed]
      rfl
    · by_cases hjL : j.val < L0
      · simp [hjS, hjL]
      · have hjA : j ∉ Aadv := by simp [Aadv, hjL]
        simp [hjS, hjL, hv_zero j hjA]
  · have hfilt_eq : (Finset.univ : Finset name).filter (fun x => ∃ y ∈ N, joined x y) =
        (Finset.univ : Finset name).filter (fun x => ∃ h ∈ H, joined x (toName (vZ + sZ + h))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, N]
      constructor
      · rintro ⟨y, ⟨h, hh, rfl⟩, hj⟩; exact ⟨h, hh, hj⟩
      · rintro ⟨h, hh, hj⟩; exact ⟨toName (vZ + sZ + h), ⟨h, hh, rfl⟩, hj⟩
    rw [hfilt_eq]
    exact hbad_ok

end PEqualNP.Outside.L_lib_1892_aux

theorem PEqualNP.Outside.L_lib_1892 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ a : Nat, 3 ≤ a → ∃ K : Nat, ∀ k t : Nat, K ≤ k → 2^(t-1) < k → k ≤ 2^t →
  let name := Fin k → Bool
  let raw := fun j : Fin k => List.ofFn (fun i : Fin t => j.val.testBit i.val) ++ [false,true]
  let legal := fun C : PEqualNP.CircuitLowerBounds.Circuit =>
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack (t+2) C
  let joined := fun (x y : name) => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    legal C ∧ C.size ≤ 3*k/(2*t) ∧ ∃ p q : Fin (t+2+C.size), ∀ j,
      (C.wires (raw j)).getD p.val false = x j ∧ (C.wires (raw j)).getD q.val false = y j
  let m := k/a
  let r := k/(65536*a*t^2)
  ∀ S : Finset (Fin k), S.card = m →
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit, legal C ∧ C.size ≤ k/(64*a*t) ∧
      ∃ p : Fin (t+2+C.size), ∀ j, (C.wires (raw j)).getD p.val false = decide (j ∈ S)) →
    ∃ (v : name) (P N : Finset name), P.Nonempty ∧ P.card = N.card ∧
      (∀ y ∈ P ∪ N, ∀ j, j ∉ S → y j = v j) ∧
      (∀ x, ∀ y ∈ P, joined x y) ∧
      2^(m/4)*((Finset.univ : Finset name).filter (fun x => ∃ y ∈ N, joined x y)).card ≤ 2^k ∧
      ∀ F : PEqualNP.MetaComplexity.DMFormula k,
        let yes := fun (T : Finset name) => (T.filter (fun y => F.eval y = true)).card
        ((r+1)*Nat.dist (yes P) (yes N))^2 ≤ F.leaves * P.card^2 := by
  intro a ha
  refine ⟨2 ^ (10000000 * a * a), ?_⟩
  intro k t hk hk1 hk2 name raw legal joined m r S hS_card hCS
  have ht_ge : 10000000 * a * a ≤ t := by
    by_contra hlt
    have h1 : t < 10000000 * a * a := by omega
    have h2 : 2 ^ t < 2 ^ (10000000 * a * a) := Nat.pow_lt_pow_right (by omega) h1
    omega
  rcases hCS with ⟨CS, ⟨hCS_fit, hCS_rb⟩, hCS_sz, pS, hpS⟩
  obtain ⟨v, P, N, h1, h2, h3, h4, h5, h6⟩ :=
    PEqualNP.Outside.L_lib_1892_aux.part_main_1892 ha ht_ge hk1 hk2 S hS_card CS hCS_fit hCS_rb hCS_sz pS
      (by intro j; convert hpS j)
  refine ⟨v, P, N, h1, h2, ?_, ?_, ?_, ?_⟩
  · intro y hy j hjS
    exact h3 y (by simpa [Finset.mem_union] using hy) j hjS
  · intro x y hyP
    rcases h4 x y hyP with ⟨C, hc1, hc2, hc3, p0, q0, hc4⟩
    exact ⟨C, ⟨hc1, hc2⟩, hc3, p0, q0, hc4⟩
  · convert h5 using 3
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, joined, legal]
    constructor
    · rintro ⟨y, hy, C, ⟨hc1, hc2⟩, hc3, hc4⟩; exact ⟨y, hy, C, hc1, hc2, hc3, hc4⟩
    · rintro ⟨y, hy, C, hc1, hc2, hc3, hc4⟩; exact ⟨y, hy, C, ⟨hc1, hc2⟩, hc3, hc4⟩
  · intro F yes
    have hF := h6 F
    dsimp only at hF
    convert hF using 5
    · ext y; simp
    · ext y; simp
