import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_642

abbrev B := ZMod 2

def trace {n : ℕ} (d : ℕ) (ask : Fin d → ℕ → (Fin n → B)) (x : Fin n → B) : ℕ :=
  (List.finRange d).foldl (fun (h : ℕ) step => 2*h + (dotProduct (ask step h) x).val) 0

def operands {n m : ℕ} (a b : Fin m → Fin n → B) (x : Fin n → B) : (Fin m → B) × (Fin m → B) :=
  ((fun i => dotProduct (a i) x), (fun i => dotProduct (b i) x))

def output {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e : Fin m → B) (x : Fin n → B) (j : Fin m) : B :=
  (dotProduct (a j) x + l j) * (dotProduct (b j) x + r j) + dotProduct (c j) x + e j

def Solve {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e y : Fin m → B) (d : ℕ) : Prop :=
  ∃ (ask : Fin d → ℕ → (Fin n → B)) (vote : ℕ → Bool), ∀ x : Fin n → B,
    vote (trace d ask x) = decide (output a b c l r e x = y)

def answers {n : ℕ} (Q : List B → (Fin n → B)) : ℕ → (Fin n → B) → List B
  | 0, _ => []
  | k+1, x => answers Q k x ++ [dotProduct (Q (answers Q k x)) x]

def S_dec : ℕ → ℕ → List B
  | 0, _ => []
  | s+1, h => S_dec s (h / 2) ++ [((h % 2 : ℕ) : B)]

lemma S_dec_step (s T : ℕ) (z : B) : S_dec (s+1) (2*T + z.val) = S_dec s T ++ [z] := by
  have hz : z.val < 2 := ZMod.val_lt z
  simp only [S_dec]
  have h1 : (2*T + z.val) / 2 = T := by omega
  have h2 : (2*T + z.val) % 2 = z.val := by omega
  rw [h1, h2, ZMod.natCast_zmod_val]

lemma S_fold {n : ℕ} (Q : List B → (Fin n → B)) (x : Fin n → B) (k : ℕ) :
    S_dec k ((List.range k).foldl (fun (h : ℕ) (i : ℕ) => 2*h + (dotProduct (Q (S_dec i h)) x).val) 0)
      = answers Q k x := by
  induction k with
  | zero => simp [S_dec, answers]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [S_dec_step, ih]
    simp [answers]

theorem sim {n : ℕ} (d : ℕ) (Q : List B → (Fin n → B)) (F : List B → Bool) (G : (Fin n → B) → Bool)
    (hF : ∀ x, F (answers Q d x) = G x) :
    ∃ (ask : Fin d → ℕ → (Fin n → B)) (vote : ℕ → Bool), ∀ x, vote (trace d ask x) = G x := by
  refine ⟨fun s h => Q (S_dec s.val h), fun h => F (S_dec d h), fun x => ?_⟩
  have key : trace d (fun s h => Q (S_dec s.val h)) x =
      (List.range d).foldl (fun (h : ℕ) (i : ℕ) => 2*h + (dotProduct (Q (S_dec i h)) x).val) 0 := by
    unfold trace
    rw [← List.map_coe_finRange_eq_range, List.foldl_map]
  simp only
  rw [key, S_fold, hF]

def U_ext {m : ℕ} {α : Type*} [Zero α] (f : Fin m → α) (j : ℕ) : α :=
  if h : j < m then f ⟨j, h⟩ else 0

lemma U_ext_fin {m : ℕ} {α : Type*} [Zero α] (f : Fin m → α) (j : Fin m) : U_ext f j.val = f j := by
  simp [U_ext, j.isLt]

lemma U_ext_ge {m : ℕ} {α : Type*} [Zero α] (f : Fin m → α) (j : ℕ) (h : m ≤ j) : U_ext f j = 0 := by
  simp [U_ext, show ¬ j < m by omega]

def U_al (α β : B) : B := if β = 0 then 1 else α
def U_A (α β s l r : B) : B := if β = 0 then 0 else if α = 0 then s + r else 1 + s + r + l
def U_Bc (α β s l : B) : B := if β = 0 then s + l else 0
def U_K (α β s l r e : B) : B :=
  (if β = 0 then (s + l) * r else if α = 0 then (s + r) * l else l * (s + r)) + e
def U_g (α β : B) : B := if α = 0 ∧ β = 0 then 0 else 1

lemma U_pair : ∀ (α β u v cx l r e : B),
    (u + l) * (v + r) + cx + e =
      U_A α β (U_al α β * u + β * v) l r * u + U_Bc α β (U_al α β * u + β * v) l * v + cx
        + U_K α β (U_al α β * u + β * v) l r e := by
  decide

lemma U_contrib : ∀ (α β u v : B), u * α + v * β = U_g α β * (U_al α β * u + β * v) := by
  decide

lemma U_g_one : ∀ (α β : B), ¬ (α = 0 ∧ β = 0) → U_g α β = 1 := by
  decide

section U
variable {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e : Fin m → B) (α β : Fin m → B)

def U_W (j : ℕ) : Fin n → B :=
  U_al (U_ext α j) (U_ext β j) • U_ext a j + U_ext β j • U_ext b j

def U_Q2 (j : ℕ) (s : B) : Fin n → B :=
  U_A (U_ext α j) (U_ext β j) s (U_ext l j) (U_ext r j) • U_ext a j +
  U_Bc (U_ext α j) (U_ext β j) s (U_ext l j) • U_ext b j + U_ext c j

def U_Kj (j : ℕ) (s : B) : B :=
  U_K (U_ext α j) (U_ext β j) s (U_ext l j) (U_ext r j) (U_ext e j)

def U_vv (x : Fin n → B) (t : ℕ) : B :=
  if t % 2 = 0 then dotProduct (U_W a b α β (t / 2)) x
  else dotProduct (U_Q2 a b c l r α β (t / 2) (dotProduct (U_W a b α β (t / 2)) x)) x

def U_pos (k s : ℕ) : ℕ := if s < 2 * k then s else s + 1

def U_virt (k : ℕ) (γ : ℕ → B) (L : List B) (t : ℕ) : B :=
  if t < 2 * k then L.getD t 0
  else if t = 2 * k then ∑ i ∈ Finset.range k, γ i * L.getD (2 * i) 0
  else L.getD (t - 1) 0

def U_Q (k : ℕ) (γ : ℕ → B) (L : List B) : Fin n → B :=
  if U_pos k L.length % 2 = 0 then U_W a b α β (U_pos k L.length / 2)
  else U_Q2 a b c l r α β (U_pos k L.length / 2) (U_virt k γ L (U_pos k L.length - 1))

def U_F (k : ℕ) (γ : ℕ → B) (y : Fin m → B) (L : List B) : Bool :=
  decide ((fun j : Fin m => U_virt k γ L (2 * j.val + 1) + U_Kj l r e α β j.val (U_virt k γ L (2 * j.val))) = y)

lemma U_vv_even (x : Fin n → B) (i : ℕ) :
    U_vv a b c l r α β x (2 * i) = dotProduct (U_W a b α β i) x := by
  simp [U_vv]

lemma U_getD_range (val : ℕ → B) (s i : ℕ) (h : i < s) :
    ((List.range s).map val).getD i 0 = val i := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_range h]

lemma U_answers_eq (Q : List B → (Fin n → B)) (x : Fin n → B) (val : ℕ → B) (d : ℕ)
    (h : ∀ s < d, dotProduct (Q ((List.range s).map val)) x = val s) :
    answers Q d x = (List.range d).map val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [answers, ih (fun s hs => h s (by omega)), h d (by omega), List.range_succ, List.map_append]
    rfl

lemma U_virt_ok (k : ℕ) (γ : ℕ → B) (x : Fin n → B)
    (hdep : k < m → dotProduct (U_W a b α β k) x =
      ∑ i ∈ Finset.range k, γ i * dotProduct (U_W a b α β i) x)
    (s t : ℕ) (ht : t < U_pos k s) (htm : t < 2 * m) :
    U_virt k γ ((List.range s).map (fun s' => U_vv a b c l r α β x (U_pos k s'))) t =
      U_vv a b c l r α β x t := by
  unfold U_pos at ht
  unfold U_virt
  by_cases h1 : t < 2 * k
  · rw [if_pos h1, U_getD_range _ _ _ (by split_ifs at ht <;> omega)]
    simp [U_pos, h1]
  · rw [if_neg h1]
    by_cases h2 : t = 2 * k
    · rw [if_pos h2]
      have hs : ¬ s < 2 * k := by intro hs; rw [if_pos hs] at ht; omega
      rw [h2, U_vv_even, hdep (by omega)]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [U_getD_range _ _ _ (by omega)]
      simp only [U_pos, show 2 * i < 2 * k by omega, if_true]
      rw [U_vv_even]
    · rw [if_neg h2]
      have hs : ¬ s < 2 * k := by intro hs; rw [if_pos hs] at ht; omega
      rw [if_neg hs] at ht
      rw [U_getD_range _ _ _ (by omega)]
      simp only [U_pos, show ¬ t - 1 < 2 * k by omega, if_false]
      congr 1
      omega

lemma U_F_ok (k : ℕ) (γ : ℕ → B) (y : Fin m → B) (x : Fin n → B) (L : List B)
    (hL : ∀ t < 2 * m, U_virt k γ L t = U_vv a b c l r α β x t) :
    U_F l r e α β k γ y L = decide (output a b c l r e x = y) := by
  have hfun : (fun j : Fin m => U_virt k γ L (2 * j.val + 1) +
      U_Kj l r e α β j.val (U_virt k γ L (2 * j.val))) = output a b c l r e x := by
    funext j
    have hj := j.isLt
    rw [hL _ (by omega), hL _ (by omega)]
    have h1 : U_vv a b c l r α β x (2 * j.val + 1) =
        dotProduct (U_Q2 a b c l r α β j.val (dotProduct (U_W a b α β j.val) x)) x := by
      simp only [U_vv, show (2 * j.val + 1) % 2 ≠ 0 by omega, if_false,
        show (2 * j.val + 1) / 2 = j.val by omega]
    rw [h1, U_vv_even]
    simp only [U_Q2, U_W, U_Kj, output, U_ext_fin, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [U_pair (α j) (β j) (dotProduct (a j) x) (dotProduct (b j) x) (dotProduct (c j) x) (l j) (r j) (e j)]
  exact decide_eq_decide.mpr (Iff.of_eq (congrArg (· = y) hfun))

lemma U_solve (k : ℕ) (γ : ℕ → B) (y : Fin m → B) (d : ℕ)
    (hdep : ∀ x, k < m → dotProduct (U_W a b α β k) x =
      ∑ i ∈ Finset.range k, γ i * dotProduct (U_W a b α β i) x)
    (hpos : ∀ s < d, U_pos k s < 2 * m) (hfin : 2 * m ≤ U_pos k d) :
    Solve a b c l r e y d := by
  obtain ⟨ask, vote, h⟩ := sim d (U_Q a b c l r α β k γ) (U_F l r e α β k γ y)
    (fun x => decide (output a b c l r e x = y)) (by
      intro x
      rw [U_answers_eq _ x (fun s => U_vv a b c l r α β x (U_pos k s)) d (by
        intro s hs
        have hp := hpos s hs
        simp only [U_Q, List.length_map, List.length_range]
        by_cases hev : U_pos k s % 2 = 0
        · rw [if_pos hev]
          have := U_vv_even a b c l r α β x (U_pos k s / 2)
          rw [show 2 * (U_pos k s / 2) = U_pos k s by omega] at this
          exact this.symm
        · rw [if_neg hev, U_virt_ok a b c l r α β k γ x (hdep x) s _ (by omega) (by omega)]
          have he : U_pos k s - 1 = 2 * (U_pos k s / 2) := by omega
          rw [he, U_vv_even]
          simp only [U_vv, hev, if_false])]
      exact U_F_ok a b c l r e α β k γ y x _ (fun t ht =>
        U_virt_ok a b c l r α β k γ x (hdep x) d t (by omega) ht))
  exact ⟨ask, vote, h⟩

end U

theorem solve_two_m {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e y : Fin m → B) :
    Solve a b c l r e y (2*m) := by
  refine U_solve a b c l r e 0 0 m 0 y (2 * m) (fun x h => absurd h (lt_irrefl m)) ?_ ?_
  · intro s hs
    simp [U_pos, hs]
  · simp [U_pos]

lemma U_split (g : ℕ → B) (K M : ℕ) (hK : K < M) (ht : ∀ i, K < i → i < M → g i = 0) :
    ∑ i ∈ Finset.range M, g i = ∑ i ∈ Finset.range K, g i + g K := by
  obtain ⟨t, rfl⟩ : ∃ t, M = (K + 1) + t := ⟨M - (K + 1), by omega⟩
  have h0 : ∑ i ∈ Finset.range t, g (K + 1 + i) = 0 :=
    Finset.sum_eq_zero (fun i hi => ht _ (by omega) (by have := Finset.mem_range.mp hi; omega))
  rw [Finset.sum_range_add, Finset.sum_range_succ, h0, add_zero]

def U_opL {n m : ℕ} (a b : Fin m → Fin n → B) : (Fin n → B) →ₗ[B] (Fin m → B) × (Fin m → B) where
  toFun := operands a b
  map_add' x y := by
    ext i <;> simp [operands, dotProduct_add]
  map_smul' t x := by
    ext i <;> simp [operands, dotProduct_smul]

theorem solve_of_not_surj {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e y : Fin m → B)
    (h : ¬ Function.Surjective (operands a b)) : ∃ d < 2*m, Solve a b c l r e y d := by
  have hlt : LinearMap.range (U_opL a b) < ⊤ := by
    refine lt_top_iff_ne_top.mpr (fun ht => h ?_)
    intro p
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp ht p
    exact ⟨x, hx⟩
  obtain ⟨f, hf0, hfk⟩ := (LinearMap.range (U_opL a b)).exists_le_ker_of_lt_top hlt
  let α : Fin m → B := fun i => f ((fun j => if i = j then 1 else 0), 0)
  let β : Fin m → B := fun i => f (0, (fun j => if i = j then 1 else 0))
  have hf : ∀ p q : Fin m → B, f (p, q) = ∑ i, (p i * α i + q i * β i) := by
    intro p q
    have e1 : f (p, q) = (f.comp (LinearMap.inl B _ _)) p + (f.comp (LinearMap.inr B _ _)) q := by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_add]
      simp
    rw [e1, LinearMap.pi_apply_eq_sum_univ (f.comp (LinearMap.inl B _ _)) p,
      LinearMap.pi_apply_eq_sum_univ (f.comp (LinearMap.inr B _ _)) q, ← Finset.sum_add_distrib]
    rfl
  have hdep0 : ∀ x : Fin n → B, ∑ i, (dotProduct (a i) x * α i + dotProduct (b i) x * β i) = 0 := by
    intro x
    have hx : U_opL a b x ∈ LinearMap.ker f := hfk (LinearMap.mem_range_self _ x)
    rw [LinearMap.mem_ker] at hx
    rw [← hx]
    exact (hf _ _).symm
  let S : Finset (Fin m) := Finset.univ.filter (fun i => ¬ (α i = 0 ∧ β i = 0))
  have hS : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    apply hf0
    apply LinearMap.ext
    intro pq
    obtain ⟨p, q⟩ := pq
    rw [hf]
    simp only [LinearMap.zero_apply]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have := not_not.mp (hne (Finset.mem_univ i))
    rw [this.1, this.2]
    ring
  let k := S.max' hS
  have hkS : k ∈ S := S.max'_mem hS
  have hk1 : ¬ (α k = 0 ∧ β k = 0) := (Finset.mem_filter.mp hkS).2
  have hk2 : ∀ i : Fin m, k < i → α i = 0 ∧ β i = 0 := by
    intro i hi
    by_contra hc
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    exact absurd (S.le_max' i this) (not_le.mpr hi)
  have hkm : k.val < m := k.isLt
  let γ : ℕ → B := fun i => U_g (U_ext α i) (U_ext β i)
  refine ⟨2 * m - 1, by omega, U_solve a b c l r e α β k.val γ y (2 * m - 1) ?_ ?_ ?_⟩
  · intro x _
    let g : ℕ → B := fun i => γ i * dotProduct (U_W a b α β i) x
    have hg : ∀ i : Fin m, g i.val = dotProduct (a i) x * α i + dotProduct (b i) x * β i := by
      intro i
      simp only [g, γ, U_W, U_ext_fin, add_dotProduct, smul_dotProduct, smul_eq_mul]
      exact (U_contrib _ _ _ _).symm
    have hsum : ∑ i ∈ Finset.range m, g i = 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [hg]
      exact hdep0 x
    have htail : ∀ i, k.val < i → i < m → g i = 0 := by
      intro i hi him
      have := hg ⟨i, him⟩
      rw [this, (hk2 ⟨i, him⟩ hi).1, (hk2 ⟨i, him⟩ hi).2]
      ring
    have hsplit : ∑ i ∈ Finset.range m, g i = ∑ i ∈ Finset.range k.val, g i + g k.val :=
      U_split g k.val m hkm htail
    have hgk : g k.val = dotProduct (U_W a b α β k.val) x := by
      simp only [g, γ, U_ext_fin, U_g_one _ _ hk1, one_mul]
    rw [hsplit, hgk] at hsum
    have : dotProduct (U_W a b α β k.val) x = -∑ i ∈ Finset.range k.val, g i := by
      linear_combination hsum
    rw [this, ZMod.neg_eq_self_mod_two]
  · intro s hs
    simp only [U_pos]
    split_ifs <;> omega
  · simp only [U_pos]
    split_ifs <;> omega

lemma P_one_add (u v : B) : 1 + (u + v) = if u = v then 1 else 0 := by
  revert u v; decide

lemma P_sum_ZMod2 : ∑ t : B, t = 1 := by decide

lemma P_deg_CX {σ : Type*} (u : B) (i : σ) : (MvPolynomial.C u * MvPolynomial.X i : MvPolynomial σ B).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma P_deg_lin {σ : Type*} [Fintype σ] (u v : B) (i k : σ) (g : σ → B) (κ : B) :
    (MvPolynomial.C u * MvPolynomial.X i + MvPolynomial.C v * MvPolynomial.X k +
      ∑ s, MvPolynomial.C (g s) * MvPolynomial.X s + MvPolynomial.C κ : MvPolynomial σ B).totalDegree ≤ 1 := by
  have h1 := P_deg_CX (σ := σ) u i
  have h2 := P_deg_CX (σ := σ) v k
  have h3 : (∑ s, MvPolynomial.C (g s) * MvPolynomial.X s : MvPolynomial σ B).totalDegree ≤ 1 :=
    MvPolynomial.totalDegree_finsetSum_le (fun s _ => P_deg_CX (g s) s)
  have h4 := MvPolynomial.totalDegree_C (σ := σ) κ
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by omega))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ h3)
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)

lemma P_deg_aux {σ : Type*} {m : ℕ} (Q A : Fin m → MvPolynomial σ B)
    (hQ : ∀ j, (Q j).totalDegree ≤ 2) (hA : ∀ j, (A j).totalDegree ≤ 1) (s : Finset (Fin m)) :
    (∏ j ∈ s, (Q j + A j)) - ∏ j ∈ s, Q j = 0 ∨
      ((∏ j ∈ s, (Q j + A j)) - ∏ j ∈ s, Q j).totalDegree < 2 * s.card := by
  classical
  refine Finset.induction_on s ?_ ?_
  · left; simp
  · intro j s hj ih
    right
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hP : (∏ i ∈ s, Q i).totalDegree ≤ 2 * s.card := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ s, (Q i).totalDegree ≤ ∑ _i ∈ s, 2 := Finset.sum_le_sum (fun i _ => hQ i)
        _ = 2 * s.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have key : (Q j + A j) * ∏ i ∈ s, (Q i + A i) - Q j * ∏ i ∈ s, Q i =
        Q j * ((∏ i ∈ s, (Q i + A i)) - ∏ i ∈ s, Q i) + A j * (∏ i ∈ s, Q i) +
          A j * ((∏ i ∈ s, (Q i + A i)) - ∏ i ∈ s, Q i) := by ring
    rw [key]
    have hQj := hQ j
    have hAj := hA j
    rcases ih with h0 | hlt
    · rw [h0, mul_zero, mul_zero, zero_add, add_zero]
      have := MvPolynomial.totalDegree_mul (A j) (∏ i ∈ s, Q i)
      omega
    · have h1 := MvPolynomial.totalDegree_mul (Q j) ((∏ i ∈ s, (Q i + A i)) - ∏ i ∈ s, Q i)
      have h2 := MvPolynomial.totalDegree_mul (A j) (∏ i ∈ s, Q i)
      have h3 := MvPolynomial.totalDegree_mul (A j) ((∏ i ∈ s, (Q i + A i)) - ∏ i ∈ s, Q i)
      refine lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _) (max_lt (by omega) (by omega))
      · omega

lemma P_sum_one {m : ℕ} (A : Fin m → MvPolynomial (Fin m ⊕ Fin m) B) (hA : ∀ j, (A j).totalDegree ≤ 1) :
    ∑ w : Fin m ⊕ Fin m → B,
      MvPolynomial.eval w (∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) + A j)) = 1 := by
  classical
  have hQ : ∀ j : Fin m, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin m ⊕ Fin m) B).totalDegree ≤ 2 := by
    intro j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  have hD := P_deg_aux (fun j => (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin m ⊕ Fin m) B)) A hQ hA Finset.univ
  set D := (∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) + A j)) -
      ∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin m) B) with hDdef
  have hsplit : (∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) + A j)) =
      (∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin m) B)) + D := by
    rw [hDdef]; ring
  rw [hsplit]
  simp only [map_add]
  rw [Finset.sum_add_distrib]
  have hDsum : ∑ w : Fin m ⊕ Fin m → B, MvPolynomial.eval w D = 0 := by
    rcases hD with h0 | hlt
    · rw [h0]; simp
    · apply MvPolynomial.sum_eval_eq_zero
      rw [Finset.card_univ, Fintype.card_fin] at hlt
      rw [ZMod.card, Fintype.card_sum, Fintype.card_fin]
      omega
  rw [hDsum, add_zero]
  have hM : ∀ w : Fin m ⊕ Fin m → B, MvPolynomial.eval w
      (∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin m ⊕ Fin m) B)) =
      ∏ s, w s := by
    intro w
    rw [map_prod, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    simp
  simp only [hM]
  have := Finset.prod_univ_sum (fun _ : Fin m ⊕ Fin m => (Finset.univ : Finset B)) (fun _ t => t)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp [P_sum_ZMod2]

theorem odd_fiber {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e y : Fin m → B)
    (offset : Fin n → B) (lift : ((Fin m → B) × (Fin m → B)) →ₗ[B] (Fin n → B))
    (hlift : ∀ pair, operands a b (lift pair) = pair) :
    Odd ((Finset.univ.filter (fun coords : (Fin m → B) × (Fin m → B) =>
      output a b c l r e (offset + lift coords) = y)).card) := by
  classical
  let E : ((Fin m ⊕ Fin m) → B) ≃ (Fin m → B) × (Fin m → B) := Equiv.sumArrowEquivProdArrow _ _ _
  let φ : Fin m → ((Fin m ⊕ Fin m) → B) →ₗ[B] B := fun j =>
    { toFun := fun w => dotProduct (c j) (lift (E w))
      map_add' := by
        intro u v
        have : E (u + v) = E u + E v := rfl
        simp only [this, map_add, dotProduct_add]
      map_smul' := by
        intro t u
        have : E (t • u) = t • E u := rfl
        simp only [this, map_smul, dotProduct_smul, RingHom.id_apply] }
  have ha : ∀ z j, dotProduct (a j) (lift z) = z.1 j := fun z j => congrFun (congrArg Prod.fst (hlift z)) j
  have hb : ∀ z j, dotProduct (b j) (lift z) = z.2 j := fun z j => congrFun (congrArg Prod.snd (hlift z)) j
  have hc : ∀ j w, dotProduct (c j) (lift (E w)) =
      ∑ s, φ j (fun t => if s = t then 1 else 0) * w s := by
    intro j w
    have := LinearMap.pi_apply_eq_sum_univ (φ j) w
    simp only [smul_eq_mul] at this
    rw [show dotProduct (c j) (lift (E w)) = φ j w from rfl, this]
    exact Finset.sum_congr rfl (fun s _ => mul_comm _ _)
  let A : Fin m → MvPolynomial (Fin m ⊕ Fin m) B := fun j =>
    MvPolynomial.C (dotProduct (b j) offset + r j) * MvPolynomial.X (Sum.inl j) +
      MvPolynomial.C (dotProduct (a j) offset + l j) * MvPolynomial.X (Sum.inr j) +
      ∑ s, MvPolynomial.C (φ j (fun t => if s = t then 1 else 0)) * MvPolynomial.X s +
      MvPolynomial.C ((dotProduct (a j) offset + l j) * (dotProduct (b j) offset + r j) +
        dotProduct (c j) offset + e j + y j + 1)
  have hA : ∀ j, (A j).totalDegree ≤ 1 := fun j => P_deg_lin _ _ _ _ _ _
  have hev : ∀ w j, MvPolynomial.eval w (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) + A j) =
      1 + (output a b c l r e (offset + lift (E w)) j + y j) := by
    intro w j
    have h1 := ha (E w) j
    have h2 := hb (E w) j
    have h3 := hc j w
    simp only [E, Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd] at h1 h2
    simp only [A, output, dotProduct_add, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, map_sum]
    rw [h1, h2, h3]
    ring
  have hind : ∀ w, MvPolynomial.eval w (∏ j, (MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) + A j)) =
      if output a b c l r e (offset + lift (E w)) = y then 1 else 0 := by
    intro w
    rw [map_prod]
    simp only [hev, P_one_add]
    rw [Fintype.prod_boole]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (funext h1) h2
    · exact absurd (fun j => congrFun h2 j) h1
    · rfl
  rw [← ZMod.natCast_eq_one_iff_odd, Finset.natCast_card_filter]
  rw [← Equiv.sum_comp E]
  exact (Finset.sum_congr rfl (fun w _ => (hind w).symm)).trans (P_sum_one A hA)

def L_step {n d : ℕ} (ask : Fin d → ℕ → (Fin n → B)) (x : Fin n → B) (h : ℕ) (s : Fin d) : ℕ :=
  2*h + (dotProduct (ask s h) x).val

def L_qs {n d : ℕ} (ask : Fin d → ℕ → (Fin n → B)) (x : Fin n → B) :
    List (Fin d) → ℕ → List (Fin n → B)
  | [], _ => []
  | s :: rest, h => ask s h :: L_qs ask x rest (L_step ask x h s)

theorem L_qs_length {n d : ℕ} (ask : Fin d → ℕ → (Fin n → B)) (x : Fin n → B) :
    ∀ (l : List (Fin d)) (h : ℕ), (L_qs ask x l h).length = l.length
  | [], _ => rfl
  | s :: rest, h => by simp [L_qs, L_qs_length ask x rest]

theorem L_invar {n d : ℕ} (ask : Fin d → ℕ → (Fin n → B)) (x w : Fin n → B) :
    ∀ (l : List (Fin d)) (h : ℕ), (∀ q ∈ L_qs ask x l h, dotProduct q w = 0) →
      l.foldl (L_step ask (x + w)) h = l.foldl (L_step ask x) h ∧
        L_qs ask (x + w) l h = L_qs ask x l h
  | [], _, _ => ⟨rfl, rfl⟩
  | s :: rest, h, hq => by
    have h1 : L_step ask (x + w) h s = L_step ask x h s := by
      have := hq (ask s h) (by simp [L_qs])
      simp [L_step, dotProduct_add, this]
    have ih := L_invar ask x w rest (L_step ask x h s)
      (fun q hq' => hq q (by simp [L_qs, hq']))
    simp only [List.foldl_cons, L_qs, h1]
    exact ⟨ih.1, by rw [ih.2]⟩

theorem L_trace {n d : ℕ} (ask : Fin d → ℕ → (Fin n → B)) (x : Fin n → B) :
    trace d ask x = (List.finRange d).foldl (L_step ask x) 0 := rfl

theorem L_kernel {n m : ℕ} (lift : ((Fin m → B) × (Fin m → B)) →ₗ[B] (Fin n → B))
    (Q : List (Fin n → B)) (hQ : Q.length < 2*m) :
    ∃ v : (Fin m → B) × (Fin m → B), v ≠ 0 ∧ ∀ q ∈ Q, dotProduct q (lift v) = 0 := by
  let φ : ((Fin m → B) × (Fin m → B)) →ₗ[B] (Fin Q.length → B) :=
    { toFun := fun z i => dotProduct (Q.get i) (lift z)
      map_add' := by intro z z'; funext i; simp [dotProduct_add]
      map_smul' := by intro c z; funext i; simp [dotProduct_smul] }
  have hk : LinearMap.ker φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun]; omega)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
  refine ⟨v, hv0, fun q hq => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hq
  have := congrFun (LinearMap.mem_ker.1 hv) i
  simpa [φ] using this

def L_path {n m d : ℕ} (ask : Fin d → ℕ → (Fin n → B))
    (lift : ((Fin m → B) × (Fin m → B)) →ₗ[B] (Fin n → B)) (z : (Fin m → B) × (Fin m → B)) :
    List (Fin n → B) :=
  L_qs ask (lift z) (List.finRange d) 0

noncomputable def L_vsel {n m : ℕ} (lift : ((Fin m → B) × (Fin m → B)) →ₗ[B] (Fin n → B))
    (Q : List (Fin n → B)) : (Fin m → B) × (Fin m → B) :=
  Classical.epsilon (fun v : (Fin m → B) × (Fin m → B) => v ≠ 0 ∧ ∀ q ∈ Q, dotProduct q (lift v) = 0)

theorem L_add_self {m : ℕ} (v : (Fin m → B) × (Fin m → B)) : v + v = 0 := by
  have h2 : ∀ t : B, t + t = 0 := by decide
  ext i
  · simp only [Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply, h2]
  · simp only [Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply, h2]

theorem lower {n m : ℕ} (a b c : Fin m → Fin n → B) (l r e y : Fin m → B)
    (hs : Function.Surjective (operands a b)) (d : ℕ) (hd : Solve a b c l r e y d) : 2*m ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ask, vote, hv⟩ := hd
  let opL : (Fin n → B) →ₗ[B] ((Fin m → B) × (Fin m → B)) :=
    { toFun := operands a b
      map_add' := by intro x x'; simp only [operands]; ext i <;> simp [dotProduct_add]
      map_smul' := by intro c x; simp only [operands]; ext i <;> simp [dotProduct_smul] }
  obtain ⟨lift, hl⟩ := opL.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
  have hlift : ∀ pair, operands a b (lift pair) = pair := fun pair => by
    have := LinearMap.congr_fun hl pair
    simpa [opL] using this
  have hodd := odd_fiber a b c l r e y 0 lift hlift
  have hvsel : ∀ z, L_vsel lift (L_path ask lift z) ≠ 0 ∧
      ∀ q ∈ L_path ask lift z, dotProduct q (lift (L_vsel lift (L_path ask lift z))) = 0 :=
    fun z => Classical.epsilon_spec (L_kernel lift (L_path ask lift z)
      (by simp only [L_path, L_qs_length, List.length_finRange]; omega))
  have hinv : ∀ z, L_path ask lift (z + L_vsel lift (L_path ask lift z)) = L_path ask lift z ∧
      trace d ask (lift (z + L_vsel lift (L_path ask lift z))) = trace d ask (lift z) := by
    intro z
    have := L_invar ask (lift z) (lift (L_vsel lift (L_path ask lift z))) (List.finRange d) 0
      (hvsel z).2
    simp only [L_path, L_trace, map_add]
    exact ⟨this.2, this.1⟩
  let T := Finset.univ.filter (fun z : (Fin m → B) × (Fin m → B) => vote (trace d ask (lift z)) = true)
  have hsum : ∑ z ∈ T, (1 : B) = 0 := by
    refine Finset.sum_involution (fun z _ => z + L_vsel lift (L_path ask lift z))
      (fun _ _ => by decide) (fun z _ _ h => (hvsel z).1 ?_) (fun z hz => ?_) (fun z _ => ?_)
    · simpa using h
    · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [(hinv z).2]; exact hz
    · simp only [(hinv z).1, add_assoc, L_add_self, add_zero]
  have heven : Even T.card := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact (ZMod.natCast_eq_zero_iff_even).1 hsum
  have heq : (Finset.univ.filter (fun coords : (Fin m → B) × (Fin m → B) =>
      output a b c l r e (0 + lift coords) = y)) = T := by
    refine Finset.filter_congr (fun z _ => ?_)
    rw [hv (lift z), zero_add, decide_eq_true_iff]
  rw [heq] at hodd
  exact (Nat.not_even_iff_odd.2 hodd) heven

end PEqualNP.Outside.L_lib_642

theorem PEqualNP.Outside.L_lib_642 : (∀ (n m : ℕ),
  let B := ZMod 2
  let V := Fin n → B
  let Y := Fin m → B
  ∀ (a b c : Fin m → V) (l r e y : Y),
    let operands : V → Y × Y := fun x =>
      ((fun i => dotProduct (a i) x), (fun i => dotProduct (b i) x))
    let output := fun (x : V) (j : Fin m) =>
      (dotProduct (a j) x+l j)*(dotProduct (b j) x+r j)+dotProduct (c j) x+e j
    let solve := fun (d : ℕ) =>
      ∃ (ask : Fin d → ℕ → V) (vote : ℕ → Bool), ∀ x : V,
        let trace := (List.finRange d).foldl (fun (h : ℕ) step =>
          2*h + (dotProduct (ask step h) x).val) 0
        vote trace = decide (output x = y)
    solve (2*m) ∧
    ((∀ d : ℕ, solve d → 2*m ≤ d) ↔ Function.Surjective operands) ∧
    (∀ (offset : V) (lift : (Y × Y) →ₗ[B] V),
      (∀ pair : Y × Y, operands (lift pair) = pair) →
      Odd ((Finset.univ.filter (fun coords : Y × Y => output (offset + lift coords) = y)).card))) := by
  intro n m B V Y a b c l r e y operands output solve
  refine ⟨PEqualNP.Outside.L_lib_642.solve_two_m a b c l r e y, ⟨fun h => ?_, fun hs d hd => PEqualNP.Outside.L_lib_642.lower a b c l r e y hs d hd⟩,
    fun offset lift hlift => PEqualNP.Outside.L_lib_642.odd_fiber a b c l r e y offset lift hlift⟩
  by_contra hns
  obtain ⟨d, hd, hsd⟩ := PEqualNP.Outside.L_lib_642.solve_of_not_surj a b c l r e y hns
  exact absurd (h d hsd) (by omega)
