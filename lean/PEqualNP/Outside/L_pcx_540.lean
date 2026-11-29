import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_540_aux

open scoped BigOperators

def Pset (n p c : Nat) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun e : Fin n × Fin n => (e.1.val < p ↔ e.2.val < c))

def legalD {n : Nat} (X : Finset (Fin n × Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, (i, j) ∈ X ↔ σ i = j

def meetP (n p c : Nat) (X Y : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  ((X ∩ Y) \ Pset n p c) ∪ ((X ∪ Y) ∩ Pset n p c)

def joinP (n p c : Nat) (X Y : Finset (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  ((X ∪ Y) \ Pset n p c) ∪ ((X ∩ Y) ∩ Pset n p c)

def pieceD (n p c : Nat) (F : Finset (Finset (Fin n × Fin n))) : Prop :=
  (∀ X ∈ F, legalD X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
    meetP n p c X Y ∈ F ∧ joinP n p c X Y ∈ F

def coversD (n p c b r : Nat) (F : Fin r → Finset (Finset (Fin n × Fin n))) : Prop :=
  (∀ i, pieceD n p c (F i)) ∧ ∀ X, legalD X →
    b ≤ (Finset.univ.filter (fun i => X ∈ F i)).card

def Wval (n u v : Nat) : Nat :=
  v.factorial * (n - v).factorial * (n - u).choose (min v ((n - u) / 2))

def graph {n : Nat} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin n => (i, σ i))

lemma mem_graph {n : Nat} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ graph σ ↔ σ i = j := by
  simp only [graph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i', rfl, rfl⟩
    rfl
  · intro h
    exact ⟨i, rfl, h⟩

lemma graph_legal {n : Nat} (σ : Equiv.Perm (Fin n)) : legalD (graph σ) :=
  ⟨σ, mem_graph σ⟩

lemma graph_inj {n : Nat} : Function.Injective (@graph n) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have h1 : (i, σ i) ∈ graph σ := (mem_graph σ i (σ i)).mpr rfl
  rw [h, mem_graph] at h1
  exact h1.symm

lemma eq_graph_of_legal {n : Nat} {X : Finset (Fin n × Fin n)} (h : legalD X) :
    ∃ σ : Equiv.Perm (Fin n), X = graph σ := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  ext ⟨i, j⟩
  rw [hσ, mem_graph]

lemma choose_mul_succ_eq (N k : Nat) (hk : k < N) :
    (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hk)
  have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hf2 : (N - k).factorial = (N - k) * (N - (k + 1)).factorial := by
    have heq : N - k = (N - (k + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  rw [hf1] at h1
  rw [hf2] at h2
  have hpos : 0 < k.factorial * (N - (k + 1)).factorial :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (N - (k + 1)))
  have hmul : (k + 1) * N.choose (k + 1) * (k.factorial * (N - (k + 1)).factorial) =
      (N - k) * N.choose k * (k.factorial * (N - (k + 1)).factorial) := by
    have hl : (k + 1) * N.choose (k + 1) * (k.factorial * (N - (k + 1)).factorial) =
        N.choose (k + 1) * ((k + 1) * k.factorial) * (N - (k + 1)).factorial := by ring
    have hr : (N - k) * N.choose k * (k.factorial * (N - (k + 1)).factorial) =
        N.choose k * k.factorial * ((N - k) * (N - (k + 1)).factorial) := by ring
    rw [hl, hr, h1, h2]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

lemma choose_le_succ_of_le_half (N k : Nat) (h : 2 * k + 1 ≤ N) :
    N.choose k ≤ N.choose (k + 1) := by
  have hk : k < N := by omega
  have heq := choose_mul_succ_eq N k hk
  have hpos : 0 < k + 1 := Nat.succ_pos k
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [heq]
  exact Nat.mul_le_mul_right _ (by omega)

lemma choose_succ_le_of_half_le (N k : Nat) (h : N ≤ 2 * k + 1) :
    N.choose (k + 1) ≤ N.choose k := by
  by_cases hk : k < N
  · have heq := choose_mul_succ_eq N k hk
    have hpos : 0 < k + 1 := Nat.succ_pos k
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [heq]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hgt : N < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    exact Nat.zero_le _

lemma choose_mono_half (N a b : Nat) (hab : a ≤ b) (hb : b ≤ N / 2) :
    N.choose a ≤ N.choose b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hbm ih =>
    have h1 := ih (by omega)
    have h2 := choose_le_succ_of_le_half N m (by omega)
    exact Nat.le_trans h1 h2

lemma choose_anti_half (N a b : Nat) (ha : N / 2 ≤ a) (hab : a ≤ b) :
    N.choose b ≤ N.choose a := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hbm ih =>
    have hm : N / 2 ≤ m := Nat.le_trans ha hbm
    have h2 := choose_succ_le_of_half_le N m (by omega)
    exact Nat.le_trans h2 ih

lemma choose_le_min_half (N c k : Nat) (hk : k ≤ c) :
    N.choose k ≤ N.choose (min c (N / 2)) := by
  by_cases hc : c ≤ N / 2
  · rw [min_eq_left hc]
    exact choose_mono_half N k c hk hc
  · rw [min_eq_right (by omega)]
    by_cases hkh : k ≤ N / 2
    · exact choose_mono_half N k (N / 2) hkh (Nat.le_refl _)
    · exact choose_anti_half N (N / 2) k (Nat.le_refl _) (by omega)

lemma choose_half_mono (M : Nat) :
    M.choose (M / 2) ≤ (M + 1).choose ((M + 1) / 2) := by
  by_cases hpar : M % 2 = 0
  · have hdiv : (M + 1) / 2 = M / 2 := by omega
    rw [hdiv]
    cases hk : M / 2 with
    | zero => simp
    | succ r =>
      rw [Nat.choose_succ_succ]
      exact Nat.le_add_left _ _
  · have hdiv : (M + 1) / 2 = M / 2 + 1 := by omega
    rw [hdiv, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

lemma Wval_step_c (n p c : Nat) (hpc : p ≤ c) (hc : c + 1 ≤ n / 2) :
    Wval n p (c + 1) ≤ Wval n p c := by
  unfold Wval
  have hf1 : (c + 1).factorial = (c + 1) * c.factorial := Nat.factorial_succ c
  have hf2 : (n - c).factorial = (n - c) * (n - (c + 1)).factorial := by
    have heq : n - c = (n - (c + 1)) + 1 := by omega
    rw [heq, Nat.factorial_succ]
  rw [hf1, hf2]
  have h1 : (c + 1) * c.factorial * (n - (c + 1)).factorial *
      (n - p).choose (min (c + 1) ((n - p) / 2)) =
      c.factorial * (n - (c + 1)).factorial *
      ((c + 1) * (n - p).choose (min (c + 1) ((n - p) / 2))) := by ring
  have h2 : c.factorial * ((n - c) * (n - (c + 1)).factorial) *
      (n - p).choose (min c ((n - p) / 2)) =
      c.factorial * (n - (c + 1)).factorial *
      ((n - c) * (n - p).choose (min c ((n - p) / 2))) := by ring
  rw [h1, h2]
  apply Nat.mul_le_mul_left
  by_cases hlt : c < (n - p) / 2
  · have hm1 : min (c + 1) ((n - p) / 2) = c + 1 := min_eq_left (by omega)
    have hm2 : min c ((n - p) / 2) = c := min_eq_left (by omega)
    rw [hm1, hm2, choose_mul_succ_eq (n - p) c (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hm1 : min (c + 1) ((n - p) / 2) = (n - p) / 2 := min_eq_right (by omega)
    have hm2 : min c ((n - p) / 2) = (n - p) / 2 := min_eq_right (by omega)
    rw [hm1, hm2]
    exact Nat.mul_le_mul_right _ (by omega)

lemma Wval_le_of_c_le (n p c : Nat) (hpc : p ≤ c) (hc : c ≤ n / 2) :
    Wval n p (n / 2) ≤ Wval n p c := by
  have hgen : ∀ d c', p ≤ c' → c' + d = n / 2 → Wval n p (n / 2) ≤ Wval n p c' := by
    intro d
    induction d with
    | zero =>
      intro c' _ heq
      have : c' = n / 2 := by omega
      rw [this]
    | succ d ih =>
      intro c' hpc' heq
      have h1 := ih (c' + 1) (by omega) (by omega)
      have h2 := Wval_step_c n p c' hpc' (by omega)
      exact Nat.le_trans h1 h2
  exact hgen (n / 2 - c) c hpc (by omega)

lemma Wval_step_p (n p : Nat) (hp : p + 1 ≤ n / 2) :
    Wval n (p + 1) (n / 2) ≤ Wval n p (n / 2) := by
  unfold Wval
  apply Nat.mul_le_mul_left
  have hm1 : min (n / 2) ((n - (p + 1)) / 2) = (n - (p + 1)) / 2 := min_eq_right (by omega)
  have hm2 : min (n / 2) ((n - p) / 2) = (n - p) / 2 := min_eq_right (by omega)
  rw [hm1, hm2]
  have heq : n - p = (n - (p + 1)) + 1 := by omega
  rw [heq]
  exact choose_half_mono (n - (p + 1))

lemma Wval_mono (n p c : Nat) (hpc : p ≤ c) (hc : c ≤ n / 2) :
    Wval n (n / 2) (n / 2) ≤ Wval n p c := by
  have h1 : Wval n (n / 2) (n / 2) ≤ Wval n p (n / 2) := by
    have hgen : ∀ d p', p' + d = n / 2 → Wval n (n / 2) (n / 2) ≤ Wval n p' (n / 2) := by
      intro d
      induction d with
      | zero =>
        intro p' heq
        have : p' = n / 2 := by omega
        rw [this]
      | succ d ih =>
        intro p' heq
        have ha := ih (p' + 1) (by omega)
        have hb := Wval_step_p n p' (by omega)
        exact Nat.le_trans ha hb
    exact hgen (n / 2 - p) p (by omega)
  exact Nat.le_trans h1 (Wval_le_of_c_le n p c hpc hc)

lemma piece_same_side_row {n p c : Nat} {F : Finset (Finset (Fin n × Fin n))}
    (hF : pieceD n p c F) {σ τ : Equiv.Perm (Fin n)}
    (hσ : graph σ ∈ F) (hτ : graph τ ∈ F)
    (i : Fin n) (hside : (σ i).val < c ↔ (τ i).val < c) :
    σ i = τ i := by
  have hm : meetP n p c (graph σ) (graph τ) ∈ F := (hF.2 _ hσ _ hτ).1
  rcases hF.1 _ hm with ⟨ρ, hρ⟩
  have hPiff : (i, σ i) ∈ Pset n p c ↔ (i, τ i) ∈ Pset n p c := by
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  by_cases hP : (i, σ i) ∈ Pset n p c
  · have hPτ : (i, τ i) ∈ Pset n p c := hPiff.mp hP
    have h1 : (i, σ i) ∈ meetP n p c (graph σ) (graph τ) := by
      unfold meetP
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((mem_graph σ _ _).mpr rfl), hP⟩
    have h2 : (i, τ i) ∈ meetP n p c (graph σ) (graph τ) := by
      unfold meetP
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((mem_graph τ _ _).mpr rfl), hPτ⟩
    have e1 : ρ i = σ i := (hρ i (σ i)).mp h1
    have e2 : ρ i = τ i := (hρ i (τ i)).mp h2
    exact e1.symm.trans e2
  · have hPτ : (i, τ i) ∉ Pset n p c := fun ht => hP (hPiff.mpr ht)
    have hmem : (i, ρ i) ∈ meetP n p c (graph σ) (graph τ) := (hρ i (ρ i)).mpr rfl
    unfold meetP at hmem
    rcases Finset.mem_union.mp hmem with hleft | hright
    · have hinter := (Finset.mem_sdiff.mp hleft).1
      have h1 : σ i = ρ i := (mem_graph σ i (ρ i)).mp (Finset.mem_inter.mp hinter).1
      have h2 : τ i = ρ i := (mem_graph τ i (ρ i)).mp (Finset.mem_inter.mp hinter).2
      exact h1.trans h2.symm
    · rcases Finset.mem_inter.mp hright with ⟨hun, hPρ⟩
      rcases Finset.mem_union.mp hun with hX | hY
      · have e : σ i = ρ i := (mem_graph σ i (ρ i)).mp hX
        exact False.elim (hP (e.symm ▸ hPρ))
      · have e : τ i = ρ i := (mem_graph τ i (ρ i)).mp hY
        exact False.elim (hPτ (e.symm ▸ hPρ))

lemma piece_same_side_col {n p c : Nat} {F : Finset (Finset (Fin n × Fin n))}
    (hF : pieceD n p c F) {σ τ : Equiv.Perm (Fin n)}
    (hσ : graph σ ∈ F) (hτ : graph τ ∈ F)
    (j : Fin n) (hside : (σ.symm j).val < p ↔ (τ.symm j).val < p) :
    σ.symm j = τ.symm j := by
  have hm : meetP n p c (graph σ) (graph τ) ∈ F := (hF.2 _ hσ _ hτ).1
  rcases hF.1 _ hm with ⟨ρ, hρ⟩
  set i1 := σ.symm j
  set i2 := τ.symm j
  have hPiff : (i1, j) ∈ Pset n p c ↔ (i2, j) ∈ Pset n p c := by
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  by_cases hP : (i1, j) ∈ Pset n p c
  · have hP2 : (i2, j) ∈ Pset n p c := hPiff.mp hP
    have h1 : (i1, j) ∈ meetP n p c (graph σ) (graph τ) := by
      unfold meetP
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((mem_graph σ _ _).mpr (σ.apply_symm_apply j)), hP⟩
    have h2 : (i2, j) ∈ meetP n p c (graph σ) (graph τ) := by
      unfold meetP
      apply Finset.mem_union_right
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((mem_graph τ _ _).mpr (τ.apply_symm_apply j)), hP2⟩
    have e1 : ρ i1 = j := (hρ i1 j).mp h1
    have e2 : ρ i2 = j := (hρ i2 j).mp h2
    exact ρ.injective (e1.trans e2.symm)
  · have hP2 : (i2, j) ∉ Pset n p c := fun ht => hP (hPiff.mpr ht)
    have hmem : (ρ.symm j, j) ∈ meetP n p c (graph σ) (graph τ) :=
      (hρ (ρ.symm j) j).mpr (ρ.apply_symm_apply j)
    unfold meetP at hmem
    rcases Finset.mem_union.mp hmem with hleft | hright
    · have hinter := (Finset.mem_sdiff.mp hleft).1
      have h1 : σ (ρ.symm j) = j := (mem_graph σ _ _).mp (Finset.mem_inter.mp hinter).1
      have h2 : τ (ρ.symm j) = j := (mem_graph τ _ _).mp (Finset.mem_inter.mp hinter).2
      have e1 : ρ.symm j = i1 := σ.injective (h1.trans (σ.apply_symm_apply j).symm)
      have e2 : ρ.symm j = i2 := τ.injective (h2.trans (τ.apply_symm_apply j).symm)
      exact e1.symm.trans e2
    · rcases Finset.mem_inter.mp hright with ⟨hun, hPρ⟩
      rcases Finset.mem_union.mp hun with hX | hY
      · have e : σ (ρ.symm j) = j := (mem_graph σ _ _).mp hX
        have eqi : ρ.symm j = i1 := σ.injective (e.trans (σ.apply_symm_apply j).symm)
        exact False.elim (hP (eqi ▸ hPρ))
      · have e : τ (ρ.symm j) = j := (mem_graph τ _ _).mp hY
        have eqi : ρ.symm j = i2 := τ.injective (e.trans (τ.apply_symm_apply j).symm)
        exact False.elim (hP2 (eqi ▸ hPρ))

def R0set (n p : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < p)

def R1set (n p : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => p ≤ i.val)

def C0set (n c : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => j.val < c)

def leftRows {n : Nat} (p c : Nat) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (R0set n p).filter (fun i => (σ i).val < c)

def layerSet (n p c j : Nat) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => (leftRows p c σ).card = j)

lemma piece_inj_leftRows {n p c : Nat} {F : Finset (Finset (Fin n × Fin n))}
    (hF : pieceD n p c F) {σ τ : Equiv.Perm (Fin n)}
    (hσ : graph σ ∈ F) (hτ : graph τ ∈ F)
    (heq : leftRows p c σ = leftRows p c τ) :
    σ = τ := by
  have hR0 : ∀ i : Fin n, i.val < p → σ i = τ i := by
    intro i hi
    apply piece_same_side_row hF hσ hτ i
    have h1 : i ∈ leftRows p c σ ↔ i ∈ leftRows p c τ := by rw [heq]
    simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and, hi] at h1
    exact h1
  have hsymm : ∀ j : Fin n, σ.symm j = τ.symm j := by
    intro j
    apply piece_same_side_col hF hσ hτ j
    constructor
    · intro hlt
      have he := hR0 (σ.symm j) hlt
      rw [σ.apply_symm_apply] at he
      have eq1 : τ.symm j = σ.symm j := τ.injective ((τ.apply_symm_apply j).trans he)
      rw [eq1]
      exact hlt
    · intro hlt
      have he := hR0 (τ.symm j) hlt
      rw [τ.apply_symm_apply] at he
      have eq1 : σ.symm j = τ.symm j := σ.injective ((σ.apply_symm_apply j).trans he.symm)
      rw [eq1]
      exact hlt
  have hs : σ.symm = τ.symm := Equiv.ext hsymm
  apply Equiv.ext
  intro i
  have := congrArg (fun e => e.symm i) hs
  simpa using this

lemma card_R0set (n p : Nat) (hp : p ≤ n) : (R0set n p).card = p := by
  have hbij : (R0set n p).card = (Finset.univ : Finset (Fin p)).card := by
    symm
    apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin n))
    · intro x _
      simp [R0set, x.isLt]
    · intro x1 _ x2 _ heq
      have hv : x1.val = x2.val := congrArg (Fin.val : Fin n → Nat) heq
      exact Fin.ext hv
    · intro i hi
      simp only [R0set, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma card_R1set (n p : Nat) (hp : p ≤ n) : (R1set n p).card = n - p := by
  have hbij : (R1set n p).card = (Finset.univ : Finset (Fin (n - p))).card := by
    symm
    apply Finset.card_bij (fun x _ => (⟨p + x.val, by omega⟩ : Fin n))
    · intro x _
      simp [R1set]
    · intro x1 _ x2 _ heq
      have hval := congrArg (Fin.val : Fin n → Nat) heq
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro i hi
      simp only [R1set, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val - p, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

lemma card_C0set (n c : Nat) (hc : c ≤ n) : (C0set n c).card = c :=
  card_R0set n c hc

lemma piece_layer_card_le {n p c : Nat} (hp : p ≤ n) {F : Finset (Finset (Fin n × Fin n))}
    (hF : pieceD n p c F) (j : Nat) :
    ((layerSet n p c j).filter (fun σ => graph σ ∈ F)).card ≤ p.choose j := by
  have hle : ((layerSet n p c j).filter (fun σ => graph σ ∈ F)).card ≤
      ((R0set n p).powersetCard j).card := by
    apply Finset.card_le_card_of_injOn (leftRows p c)
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, layerSet, Finset.mem_univ, true_and] at hσ
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ _, hσ.1⟩
    · intro σ1 hσ1 σ2 hσ2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hσ1 hσ2
      exact piece_inj_leftRows hF hσ1.2 hσ2.2 heq
  rw [Finset.card_powersetCard, card_R0set n p hp] at hle
  exact hle

lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (h : Fintype.card α = Fintype.card β) :
    Fintype.card (α ≃ β) = (Fintype.card α).factorial := by
  let e : α ≃ β := Fintype.equivOfCardEq h
  have hcongr : (α ≃ β) ≃ Equiv.Perm α :=
    { toFun := fun f => f.trans e.symm
      invFun := fun g => g.trans e
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr hcongr, Fintype.card_perm]

lemma card_perms_preimage {n c : Nat} (hc : c ≤ n) (U : Finset (Fin n)) (hU : U.card = c) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => Finset.univ.filter (fun i => (σ i).val < c) = U)).card =
      c.factorial * (n - c).factorial := by
  set S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => Finset.univ.filter (fun i => (σ i).val < c) = U)
  set C0 := C0set n c
  have hC0 : C0.card = c := card_C0set n c hc
  have hUcomp : (Finset.univ.filter (fun i : Fin n => i ∉ U)).card = n - c := by
    have hdisj : Disjoint U (Finset.univ.filter (fun i : Fin n => i ∉ U)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 hx1
    have hun : U ∪ Finset.univ.filter (fun i : Fin n => i ∉ U) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hU] at hsum
    omega
  have hC0comp : (Finset.univ.filter (fun j : Fin n => j ∉ C0)).card = n - c := by
    have hdisj : Disjoint C0 (Finset.univ.filter (fun j : Fin n => j ∉ C0)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 hx1
    have hun : C0 ∪ Finset.univ.filter (fun j : Fin n => j ∉ C0) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, hC0] at hsum
    omega
  let e : {σ : Equiv.Perm (Fin n) // σ ∈ S} ≃
      ({i : Fin n // i ∈ U} ≃ {j : Fin n // j ∈ C0}) ×
      ({i : Fin n // i ∉ U} ≃ {j : Fin n // j ∉ C0}) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hiff : ∀ i : Fin n, σ i ∈ C0 ↔ i ∈ U := by
          intro i
          have hmem : Finset.univ.filter (fun x => (σ x).val < c) = U :=
            (Finset.mem_filter.mp hσ).2
          have h1 : i ∈ Finset.univ.filter (fun x => (σ x).val < c) ↔ i ∈ U := by rw [hmem]
          simpa [C0, C0set] using h1
        have hiff_symm : ∀ j : Fin n, σ.symm j ∈ U ↔ j ∈ C0 := by
          intro j
          simpa using (hiff (σ.symm j)).symm
        ({ toFun := fun x => ⟨σ x.1, (hiff x.1).mpr x.2⟩
           invFun := fun y => ⟨σ.symm y.1, (hiff_symm y.1).mpr y.2⟩
           left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
           right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) },
         { toFun := fun x => ⟨σ x.1, fun hm => x.2 ((hiff x.1).mp hm)⟩
           invFun := fun y => ⟨σ.symm y.1, fun hm => y.2 ((hiff_symm y.1).mp hm)⟩
           left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
           right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) })
      invFun := fun ⟨f1, f2⟩ =>
        let σ : Equiv.Perm (Fin n) :=
          { toFun := fun i => if hi : i ∈ U then (f1 ⟨i, hi⟩).1 else (f2 ⟨i, hi⟩).1
            invFun := fun j => if hj : j ∈ C0 then (f1.symm ⟨j, hj⟩).1 else (f2.symm ⟨j, hj⟩).1
            left_inv := fun i => by
              by_cases hi : i ∈ U
              · simp only [dif_pos hi, dif_pos (f1 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
              · simp only [dif_neg hi, dif_neg (f2 ⟨i, hi⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            right_inv := fun j => by
              by_cases hj : j ∈ C0
              · simp only [dif_pos hj, dif_pos (f1.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
              · simp only [dif_neg hj, dif_neg (f2.symm ⟨j, hj⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
        ⟨σ, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ U
          · have hm : σ i ∈ C0 := by
              simp only [σ, Equiv.coe_fn_mk, dif_pos hi]
              exact (f1 ⟨i, hi⟩).2
            have hlt : (σ i).val < c := by
              simpa [C0, C0set] using hm
            simp [hi, hlt]
          · have hm : σ i ∉ C0 := by
              simp only [σ, Equiv.coe_fn_mk, dif_neg hi]
              exact (f2 ⟨i, hi⟩).2
            have hge : ¬ (σ i).val < c := by
              simpa [C0, C0set] using hm
            simp [hi, hge]⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext
        ext i
        by_cases hi : i ∈ U
        · simp [dif_pos hi]
        · simp [dif_neg hi]
      right_inv := fun ⟨f1, f2⟩ => by
        apply Prod.ext
        · ext x
          simp [dif_pos x.2]
        · ext x
          simp [dif_neg x.2] }
  have h1 : S.card = Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ S} := (Fintype.card_coe S).symm
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have hc1 : Fintype.card {i : Fin n // i ∈ U} = Fintype.card {j : Fin n // j ∈ C0} := by
    rw [Fintype.card_coe, Fintype.card_coe, hU, hC0]
  have hc2 : Fintype.card {i : Fin n // i ∉ U} = Fintype.card {j : Fin n // j ∉ C0} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hUcomp, hC0comp]
  rw [card_equiv_of_card_eq hc1, card_equiv_of_card_eq hc2, Fintype.card_coe, hU,
    Fintype.card_subtype, hUcomp]

lemma card_layerSet (n p c j : Nat) (hpc : p ≤ c) (hc : c ≤ n / 2) (hj : j ≤ p) :
    (layerSet n p c j).card =
      p.choose j * (n - p).choose (c - j) * c.factorial * (n - c).factorial := by
  have hpn : p ≤ n := by omega
  have hcn : c ≤ n := by omega
  set Dom := (R0set n p).powersetCard j ×ˢ (R1set n p).powersetCard (c - j)
  let proj : Equiv.Perm (Fin n) → Finset (Fin n) × Finset (Fin n) :=
    fun σ => (leftRows p c σ, (R1set n p).filter (fun i => (σ i).val < c))
  have hmaps : ∀ σ ∈ layerSet n p c j, proj σ ∈ Dom := by
    intro σ hσ
    simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [Dom, proj, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.filter_subset _ _, hσ⟩, Finset.filter_subset _ _, ?_⟩
    have hdisj : Disjoint (leftRows p c σ) ((R1set n p).filter (fun i => (σ i).val < c)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [leftRows, R0set, R1set, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hun : leftRows p c σ ∪ (R1set n p).filter (fun i => (σ i).val < c) =
        (C0set n c).image σ.symm := by
      ext i
      simp only [leftRows, R0set, R1set, C0set, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩)
        · exact ⟨σ i, hlt, σ.symm_apply_apply i⟩
        · exact ⟨σ i, hlt, σ.symm_apply_apply i⟩
      · rintro ⟨y, hy, rfl⟩
        rw [σ.apply_symm_apply]
        by_cases hlt : (σ.symm y).val < p
        · exact Or.inl ⟨hlt, hy⟩
        · exact Or.inr ⟨by omega, hy⟩
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_image_of_injective _ σ.symm.injective, card_C0set n c hcn, hσ] at hsum
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ q ∈ Dom,
      ((layerSet n p c j).filter (fun σ => proj σ = q)).card =
        c.factorial * (n - c).factorial := by
    intro q hq
    simp only [Dom, Finset.mem_product, Finset.mem_powersetCard] at hq
    rcases hq with ⟨⟨h1sub, h1card⟩, ⟨h2sub, h2card⟩⟩
    have hdisj : Disjoint q.1 q.2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have hlt : i.val < p := (Finset.mem_filter.mp (h1sub hi1)).2
      have hge : p ≤ i.val := (Finset.mem_filter.mp (h2sub hi2)).2
      omega
    have hUcard : (q.1 ∪ q.2).card = c := by
      rw [Finset.card_union_of_disjoint hdisj, h1card, h2card]
      omega
    have heq : (layerSet n p c j).filter (fun σ => proj σ = q) =
        (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
          (fun σ => Finset.univ.filter (fun i => (σ i).val < c) = q.1 ∪ q.2) := by
      rcases q with ⟨q1, q2⟩
      ext σ
      simp only [layerSet, proj, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hq1, hq2⟩
        rw [← hq1, ← hq2]
        ext i
        simp only [leftRows, R0set, R1set, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        omega
      · intro hun
        have hq1 : leftRows p c σ = q1 := by
          ext i
          simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem : i ∈ Finset.univ.filter (fun x => (σ x).val < c) ↔ i ∈ q1 ∪ q2 := by
            rw [hun]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hmem
          constructor
          · rintro ⟨hip, hic⟩
            rcases hmem.mp hic with h1 | h2
            · exact h1
            · have hge : p ≤ i.val := (Finset.mem_filter.mp (h2sub h2)).2
              omega
          · intro h1
            exact ⟨(Finset.mem_filter.mp (h1sub h1)).2, hmem.mpr (Or.inl h1)⟩
        have hq2 : (R1set n p).filter (fun i => (σ i).val < c) = q2 := by
          ext i
          simp only [R1set, Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem : i ∈ Finset.univ.filter (fun x => (σ x).val < c) ↔ i ∈ q1 ∪ q2 := by
            rw [hun]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hmem
          constructor
          · rintro ⟨hip, hic⟩
            rcases hmem.mp hic with h1 | h2
            · have hlt : i.val < p := (Finset.mem_filter.mp (h1sub h1)).2
              omega
            · exact h2
          · intro h2
            exact ⟨(Finset.mem_filter.mp (h2sub h2)).2, hmem.mpr (Or.inr h2)⟩
        exact ⟨hq1.symm ▸ h1card, hq1, hq2⟩
    rw [heq]
    exact card_perms_preimage hcn (q.1 ∪ q.2) hUcard
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  simp only [Dom, Finset.card_product, Finset.card_powersetCard,
    card_R0set n p hpn, card_R1set n p hpn]
  ring

lemma lower_bound {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (b r : Nat) (F : Fin r → Finset (Finset (Fin n × Fin n)))
    (hcov : coversD n p c b r F) :
    b * Wval n p c ≤ r := by
  have hpn : p ≤ n := by omega
  set mstar := min c ((n - p) / 2)
  have hm_le_c : mstar ≤ c := min_le_left _ _
  have hcp_le_m : c - p ≤ mstar := by
    apply le_min
    · omega
    · omega
  set jstar := c - mstar
  have hj_le_p : jstar ≤ p := by omega
  have hcj : c - jstar = mstar := by omega
  have hpos_ch : 0 < p.choose jstar := Nat.choose_pos hj_le_p
  have hdouble : b * (layerSet n p c jstar).card ≤ r * p.choose jstar := by
    have h1 : b * (layerSet n p c jstar).card ≤
        (layerSet n p c jstar).sum (fun σ => (Finset.univ.filter (fun k : Fin r => graph σ ∈ F k)).card) := by
      calc
        b * (layerSet n p c jstar).card = (layerSet n p c jstar).sum (fun _ => b) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ (layerSet n p c jstar).sum
              (fun σ => (Finset.univ.filter (fun k : Fin r => graph σ ∈ F k)).card) := by
          apply Finset.sum_le_sum
          intro σ _
          exact hcov.2 (graph σ) (graph_legal σ)
    have h2 : (layerSet n p c jstar).sum
          (fun σ => (Finset.univ.filter (fun k : Fin r => graph σ ∈ F k)).card) =
        (Finset.univ : Finset (Fin r)).sum
          (fun k => ((layerSet n p c jstar).filter (fun σ => graph σ ∈ F k)).card) := by
      have hl : ∀ σ ∈ layerSet n p c jstar,
          (Finset.univ.filter (fun k : Fin r => graph σ ∈ F k)).card =
            (Finset.univ : Finset (Fin r)).sum (fun k => if graph σ ∈ F k then 1 else 0) := by
        intro σ _
        rw [← Finset.card_filter]
      have hr : ∀ k ∈ (Finset.univ : Finset (Fin r)),
          ((layerSet n p c jstar).filter (fun σ => graph σ ∈ F k)).card =
            (layerSet n p c jstar).sum (fun σ => if graph σ ∈ F k then 1 else 0) := by
        intro k _
        rw [← Finset.card_filter]
      rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
    have h3 : (Finset.univ : Finset (Fin r)).sum
          (fun k => ((layerSet n p c jstar).filter (fun σ => graph σ ∈ F k)).card) ≤
        r * p.choose jstar := by
      calc
        (Finset.univ : Finset (Fin r)).sum
            (fun k => ((layerSet n p c jstar).filter (fun σ => graph σ ∈ F k)).card)
          ≤ (Finset.univ : Finset (Fin r)).sum (fun _ => p.choose jstar) := by
            apply Finset.sum_le_sum
            intro k _
            exact piece_layer_card_le hpn (hcov.1 k) jstar
        _ = r * p.choose jstar := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.le_trans h1 (h2 ▸ h3)
  rw [card_layerSet n p c jstar hpc hc hj_le_p, hcj] at hdouble
  have hrearr : b * (p.choose jstar * (n - p).choose mstar * c.factorial * (n - c).factorial) =
      b * Wval n p c * p.choose jstar := by
    unfold Wval
    ring
  rw [hrearr] at hdouble
  exact Nat.le_of_mul_le_mul_right hdouble hpos_ch

def basePerm {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) : Equiv.Perm (Fin n) :=
  { toFun := fun i =>
      if h1 : i.val < p then ⟨i.val, by omega⟩
      else if h2 : i.val < 2 * p then ⟨c + (i.val - p), by omega⟩
      else if h3 : i.val < p + c then ⟨i.val - p, by omega⟩
      else ⟨i.val, i.isLt⟩
    invFun := fun j =>
      if h1 : j.val < p then ⟨j.val, by omega⟩
      else if h2 : j.val < c then ⟨j.val + p, by omega⟩
      else if h3 : j.val < c + p then ⟨p + (j.val - c), by omega⟩
      else ⟨j.val, j.isLt⟩
    left_inv := fun i => by
      apply Fin.ext
      by_cases h1 : i.val < p
      · simp [h1]
      · by_cases h2 : i.val < 2 * p
        · have h1' : ¬ c + (i.val - p) < p := by omega
          have h2' : ¬ c + (i.val - p) < c := by omega
          have h3' : c + (i.val - p) < c + p := by omega
          simp only [dif_neg h1, dif_pos h2, dif_neg h1', dif_neg h2', dif_pos h3']
          omega
        · by_cases h3 : i.val < p + c
          · have h1' : ¬ i.val - p < p := by omega
            have h2' : i.val - p < c := by omega
            simp only [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1', dif_pos h2']
            omega
          · have h1' : ¬ i.val < p := by omega
            have h2' : ¬ i.val < c := by omega
            have h3' : ¬ i.val < c + p := by omega
            simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1', dif_neg h2', dif_neg h3']
    right_inv := fun j => by
      apply Fin.ext
      by_cases h1 : j.val < p
      · simp [h1]
      · by_cases h2 : j.val < c
        · have h1' : ¬ j.val + p < p := by omega
          have h2' : ¬ j.val + p < 2 * p := by omega
          have h3' : j.val + p < p + c := by omega
          simp only [dif_neg h1, dif_pos h2, dif_neg h1', dif_neg h2', dif_pos h3']
          omega
        · by_cases h3 : j.val < c + p
          · have h1' : ¬ p + (j.val - c) < p := by omega
            have h2' : p + (j.val - c) < 2 * p := by omega
            simp only [dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1', dif_pos h2']
            omega
          · have h1' : ¬ j.val < p := by omega
            have h2' : ¬ j.val < 2 * p := by omega
            have h3' : ¬ j.val < p + c := by omega
            simp only [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1', dif_neg h2', dif_neg h3'] }

def swapRow {n p : Nat} (hp : 2 * p ≤ n) (S : Finset (Fin p)) : Equiv.Perm (Fin n) :=
  { toFun := fun i =>
      if h1 : i.val < p then
        if (⟨i.val, h1⟩ : Fin p) ∈ S then ⟨p + i.val, by omega⟩ else i
      else if h2 : i.val < 2 * p then
        if (⟨i.val - p, by omega⟩ : Fin p) ∈ S then ⟨i.val - p, by omega⟩ else i
      else i
    invFun := fun i =>
      if h1 : i.val < p then
        if (⟨i.val, h1⟩ : Fin p) ∈ S then ⟨p + i.val, by omega⟩ else i
      else if h2 : i.val < 2 * p then
        if (⟨i.val - p, by omega⟩ : Fin p) ∈ S then ⟨i.val - p, by omega⟩ else i
      else i
    left_inv := fun i => by
      apply Fin.ext
      by_cases h1 : i.val < p
      · by_cases hS : (⟨i.val, h1⟩ : Fin p) ∈ S
        · have ha : ¬ p + i.val < p := by omega
          have hb : p + i.val < 2 * p := by omega
          have hS' : (⟨p + i.val - p, by omega⟩ : Fin p) ∈ S := by
            convert hS using 1
            exact Fin.ext (by dsimp only; omega)
          simp only [dif_pos h1, if_pos hS, dif_neg ha, dif_pos hb, if_pos hS']
          omega
        · simp [dif_pos h1, if_neg hS]
      · by_cases h2 : i.val < 2 * p
        · by_cases hS : (⟨i.val - p, by omega⟩ : Fin p) ∈ S
          · have ha : i.val - p < p := by omega
            simp only [dif_neg h1, dif_pos h2, if_pos hS, dif_pos ha, if_pos hS]
            omega
          · simp [dif_neg h1, dif_pos h2, if_neg hS]
        · simp [dif_neg h1, dif_neg h2]
    right_inv := fun i => by
      apply Fin.ext
      by_cases h1 : i.val < p
      · by_cases hS : (⟨i.val, h1⟩ : Fin p) ∈ S
        · have ha : ¬ p + i.val < p := by omega
          have hb : p + i.val < 2 * p := by omega
          have hS' : (⟨p + i.val - p, by omega⟩ : Fin p) ∈ S := by
            convert hS using 1
            exact Fin.ext (by dsimp only; omega)
          simp only [dif_pos h1, if_pos hS, dif_neg ha, dif_pos hb, if_pos hS']
          omega
        · simp [dif_pos h1, if_neg hS]
      · by_cases h2 : i.val < 2 * p
        · by_cases hS : (⟨i.val - p, by omega⟩ : Fin p) ∈ S
          · have ha : i.val - p < p := by omega
            simp only [dif_neg h1, dif_pos h2, if_pos hS, dif_pos ha, if_pos hS]
            omega
          · simp [dif_neg h1, dif_pos h2, if_neg hS]
        · simp [dif_neg h1, dif_neg h2] }

def cubePerm {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) (S : Finset (Fin p)) :
    Equiv.Perm (Fin n) :=
  basePerm hpc hc * swapRow (by omega : 2 * p ≤ n) S

lemma cubePerm_apply_lt_p {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S : Finset (Fin p)) (i : Fin n) (hi : i.val < p) :
    (cubePerm hpc hc S i).val =
      if (⟨i.val, hi⟩ : Fin p) ∈ S then c + i.val else i.val := by
  unfold cubePerm
  simp only [Equiv.Perm.mul_apply, swapRow, Equiv.coe_fn_mk, dif_pos hi]
  by_cases hS : (⟨i.val, hi⟩ : Fin p) ∈ S
  · rw [if_pos hS, if_pos hS]
    have h1 : ¬ p + i.val < p := by omega
    have h2 : p + i.val < 2 * p := by omega
    simp only [basePerm, Equiv.coe_fn_mk, dif_neg h1, dif_pos h2]
    omega
  · rw [if_neg hS, if_neg hS]
    simp only [basePerm, Equiv.coe_fn_mk, dif_pos hi]

lemma cubePerm_apply_mid {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S : Finset (Fin p)) (i : Fin n) (h1 : ¬ i.val < p) (h2 : i.val < 2 * p) :
    (cubePerm hpc hc S i).val =
      if (⟨i.val - p, by omega⟩ : Fin p) ∈ S then i.val - p else c + (i.val - p) := by
  unfold cubePerm
  simp only [Equiv.Perm.mul_apply, swapRow, Equiv.coe_fn_mk, dif_neg h1, dif_pos h2]
  by_cases hS : (⟨i.val - p, by omega⟩ : Fin p) ∈ S
  · rw [if_pos hS, if_pos hS]
    have ha : i.val - p < p := by omega
    simp only [basePerm, Equiv.coe_fn_mk, dif_pos ha]
  · rw [if_neg hS, if_neg hS]
    simp only [basePerm, Equiv.coe_fn_mk, dif_neg h1, dif_pos h2]

lemma cubePerm_apply_ge {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S : Finset (Fin p)) (i : Fin n) (h1 : ¬ i.val < p) (h2 : ¬ i.val < 2 * p) :
    cubePerm hpc hc S i = basePerm hpc hc i := by
  unfold cubePerm
  simp only [Equiv.Perm.mul_apply, swapRow, Equiv.coe_fn_mk, dif_neg h1, dif_neg h2]

lemma cubePerm_in_P {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S : Finset (Fin p)) (i : Fin n) :
    (∀ hi : i.val < p,
      ((i, cubePerm hpc hc S i) ∈ Pset n p c ↔ (⟨i.val, hi⟩ : Fin p) ∉ S)) ∧
    (∀ (hge : p ≤ i.val) (hlt : i.val < 2 * p),
      ((i, cubePerm hpc hc S i) ∈ Pset n p c ↔ (⟨i.val - p, by omega⟩ : Fin p) ∉ S)) := by
  constructor
  · intro hi
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, hi, true_iff]
    rw [cubePerm_apply_lt_p hpc hc S i hi]
    by_cases hS : (⟨i.val, hi⟩ : Fin p) ∈ S
    · rw [if_pos hS]
      constructor
      · intro hlt; omega
      · intro hn; exact False.elim (hn hS)
    · rw [if_neg hS]
      constructor
      · intro _; exact hS
      · intro _; omega
  · intro hge hlt
    have h1 : ¬ i.val < p := by omega
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, h1, false_iff, not_lt]
    rw [cubePerm_apply_mid hpc hc S i h1 hlt]
    by_cases hS : (⟨i.val - p, by omega⟩ : Fin p) ∈ S
    · rw [if_pos hS]
      constructor
      · intro hge'; omega
      · intro hn; exact False.elim (hn hS)
    · rw [if_neg hS]
      constructor
      · intro _; exact hS
      · intro _; omega

lemma cubePerm_meetP {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S1 S2 : Finset (Fin p)) :
    meetP n p c (graph (cubePerm hpc hc S1)) (graph (cubePerm hpc hc S2)) =
      graph (cubePerm hpc hc (S1 ∩ S2)) := by
  ext ⟨i, j⟩
  rw [mem_graph]
  unfold meetP
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_graph]
  by_cases h1 : i.val < p
  · set t : Fin p := ⟨i.val, h1⟩
    have hv1 := cubePerm_apply_lt_p hpc hc S1 i h1
    have hv2 := cubePerm_apply_lt_p hpc hc S2 i h1
    have hv12 := cubePerm_apply_lt_p hpc hc (S1 ∩ S2) i h1
    have hP1 := (cubePerm_in_P hpc hc S1 i).1 h1
    have hP2 := (cubePerm_in_P hpc hc S2 i).1 h1
    by_cases hs1 : t ∈ S1 <;> by_cases hs2 : t ∈ S2
    · have hs12 : t ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hs1, hs2⟩
      have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
      have heq1 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
      have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
      rw [heq1, ← heq12]
      constructor
      · rintro (⟨⟨h, _⟩, _⟩ | ⟨h | h, _⟩) <;> exact h
      · rintro rfl
        exact Or.inl ⟨⟨rfl, rfl⟩, hnp1⟩
    · have hs12 : t ∉ S1 ∩ S2 := fun hm => hs2 (Finset.mem_inter.mp hm).2
      have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [hv1, hv2, t, if_pos hs1, if_neg hs2] at this
        omega
      have heq2 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv2, hv12, t, hs2, hs12])
      have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
      have hp2 : (i, cubePerm hpc hc S2 i) ∈ Pset n p c := hP2.mpr hs2
      rw [heq2]
      constructor
      · rintro (⟨⟨e1, e2⟩, _⟩ | ⟨e1 | e2, hP⟩)
        · exact False.elim (hne (e1.trans e2.symm))
        · exact False.elim (hnp1 (e1 ▸ hP))
        · exact e2
      · rintro rfl
        exact Or.inr ⟨Or.inr rfl, hp2⟩
    · have hs12 : t ∉ S1 ∩ S2 := fun hm => hs1 (Finset.mem_inter.mp hm).1
      have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [hv1, hv2, t, if_neg hs1, if_pos hs2] at this
        omega
      have heq1 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
      have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
      have hnp2 : (i, cubePerm hpc hc S2 i) ∉ Pset n p c := fun hm => (hP2.mp hm) hs2
      rw [heq1]
      constructor
      · rintro (⟨⟨e1, e2⟩, _⟩ | ⟨e1 | e2, hP⟩)
        · exact False.elim (hne (e1.trans e2.symm))
        · exact e1
        · exact False.elim (hnp2 (e2 ▸ hP))
      · rintro rfl
        exact Or.inr ⟨Or.inl rfl, hp1⟩
    · have hs12 : t ∉ S1 ∩ S2 := fun hm => hs1 (Finset.mem_inter.mp hm).1
      have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
      have heq1 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
      have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
      rw [heq1, ← heq12]
      constructor
      · rintro (⟨⟨h, _⟩, _⟩ | ⟨h | h, _⟩) <;> exact h
      · rintro rfl
        exact Or.inr ⟨Or.inl rfl, hp1⟩
  · by_cases h2 : i.val < 2 * p
    · set t : Fin p := ⟨i.val - p, by omega⟩
      have hv1 := cubePerm_apply_mid hpc hc S1 i h1 h2
      have hv2 := cubePerm_apply_mid hpc hc S2 i h1 h2
      have hv12 := cubePerm_apply_mid hpc hc (S1 ∩ S2) i h1 h2
      have hP1 := (cubePerm_in_P hpc hc S1 i).2 (by omega) h2
      have hP2 := (cubePerm_in_P hpc hc S2 i).2 (by omega) h2
      by_cases hs1 : t ∈ S1 <;> by_cases hs2 : t ∈ S2
      · have hs12 : t ∈ S1 ∩ S2 := Finset.mem_inter.mpr ⟨hs1, hs2⟩
        have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
        have heq1 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
        have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
        rw [heq1, ← heq12]
        constructor
        · rintro (⟨⟨h, _⟩, _⟩ | ⟨h | h, _⟩) <;> exact h
        · rintro rfl
          exact Or.inl ⟨⟨rfl, rfl⟩, hnp1⟩
      · have hs12 : t ∉ S1 ∩ S2 := fun hm => hs2 (Finset.mem_inter.mp hm).2
        have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
          intro heq
          have := congrArg Fin.val heq
          simp only [hv1, hv2, t, if_pos hs1, if_neg hs2] at this
          omega
        have heq2 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv2, hv12, t, hs2, hs12])
        have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
        have hp2 : (i, cubePerm hpc hc S2 i) ∈ Pset n p c := hP2.mpr hs2
        rw [heq2]
        constructor
        · rintro (⟨⟨e1, e2⟩, _⟩ | ⟨e1 | e2, hP⟩)
          · exact False.elim (hne (e1.trans e2.symm))
          · exact False.elim (hnp1 (e1 ▸ hP))
          · exact e2
        · rintro rfl
          exact Or.inr ⟨Or.inr rfl, hp2⟩
      · have hs12 : t ∉ S1 ∩ S2 := fun hm => hs1 (Finset.mem_inter.mp hm).1
        have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
          intro heq
          have := congrArg Fin.val heq
          simp only [hv1, hv2, t, if_neg hs1, if_pos hs2] at this
          omega
        have heq1 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
        have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
        have hnp2 : (i, cubePerm hpc hc S2 i) ∉ Pset n p c := fun hm => (hP2.mp hm) hs2
        rw [heq1]
        constructor
        · rintro (⟨⟨e1, e2⟩, _⟩ | ⟨e1 | e2, hP⟩)
          · exact False.elim (hne (e1.trans e2.symm))
          · exact e1
          · exact False.elim (hnp2 (e2 ▸ hP))
        · rintro rfl
          exact Or.inr ⟨Or.inl rfl, hp1⟩
      · have hs12 : t ∉ S1 ∩ S2 := fun hm => hs1 (Finset.mem_inter.mp hm).1
        have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
        have heq1 : cubePerm hpc hc (S1 ∩ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
        have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
        rw [heq1, ← heq12]
        constructor
        · rintro (⟨⟨h, _⟩, _⟩ | ⟨h | h, _⟩) <;> exact h
        · rintro rfl
          exact Or.inr ⟨Or.inl rfl, hp1⟩
    · rw [cubePerm_apply_ge hpc hc S1 i h1 h2, cubePerm_apply_ge hpc hc S2 i h1 h2,
        cubePerm_apply_ge hpc hc (S1 ∩ S2) i h1 h2]
      by_cases hP : (i, basePerm hpc hc i) ∈ Pset n p c
      · constructor
        · rintro (⟨⟨h, _⟩, _⟩ | ⟨h | h, _⟩) <;> exact h
        · rintro rfl; exact Or.inr ⟨Or.inl rfl, hP⟩
      · constructor
        · rintro (⟨⟨h, _⟩, _⟩ | ⟨h | h, _⟩) <;> exact h
        · rintro rfl; exact Or.inl ⟨⟨rfl, rfl⟩, hP⟩

lemma cubePerm_joinP {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S1 S2 : Finset (Fin p)) :
    joinP n p c (graph (cubePerm hpc hc S1)) (graph (cubePerm hpc hc S2)) =
      graph (cubePerm hpc hc (S1 ∪ S2)) := by
  ext ⟨i, j⟩
  rw [mem_graph]
  unfold joinP
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_graph]
  by_cases h1 : i.val < p
  · set t : Fin p := ⟨i.val, h1⟩
    have hv1 := cubePerm_apply_lt_p hpc hc S1 i h1
    have hv2 := cubePerm_apply_lt_p hpc hc S2 i h1
    have hv12 := cubePerm_apply_lt_p hpc hc (S1 ∪ S2) i h1
    have hP1 := (cubePerm_in_P hpc hc S1 i).1 h1
    have hP2 := (cubePerm_in_P hpc hc S2 i).1 h1
    by_cases hs1 : t ∈ S1 <;> by_cases hs2 : t ∈ S2
    · have hs12 : t ∈ S1 ∪ S2 := Finset.mem_union_left S2 hs1
      have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
      have heq1 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
      have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
      rw [heq1, ← heq12]
      constructor
      · rintro (⟨h | h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
      · rintro rfl
        exact Or.inl ⟨Or.inl rfl, hnp1⟩
    · have hs12 : t ∈ S1 ∪ S2 := Finset.mem_union_left S2 hs1
      have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [hv1, hv2, t, if_pos hs1, if_neg hs2] at this
        omega
      have heq1 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
      have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
      have hp2 : (i, cubePerm hpc hc S2 i) ∈ Pset n p c := hP2.mpr hs2
      rw [heq1]
      constructor
      · rintro (⟨e1 | e2, hnP⟩ | ⟨⟨e1, e2⟩, _⟩)
        · exact e1
        · exact False.elim (hnP (e2 ▸ hp2))
        · exact False.elim (hne (e1.trans e2.symm))
      · rintro rfl
        exact Or.inl ⟨Or.inl rfl, hnp1⟩
    · have hs12 : t ∈ S1 ∪ S2 := Finset.mem_union_right S1 hs2
      have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
        intro heq
        have := congrArg Fin.val heq
        simp only [hv1, hv2, t, if_neg hs1, if_pos hs2] at this
        omega
      have heq2 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv2, hv12, t, hs2, hs12])
      have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
      have hnp2 : (i, cubePerm hpc hc S2 i) ∉ Pset n p c := fun hm => (hP2.mp hm) hs2
      rw [heq2]
      constructor
      · rintro (⟨e1 | e2, hnP⟩ | ⟨⟨e1, e2⟩, _⟩)
        · exact False.elim (hnP (e1 ▸ hp1))
        · exact e2
        · exact False.elim (hne (e1.trans e2.symm))
      · rintro rfl
        exact Or.inl ⟨Or.inr rfl, hnp2⟩
    · have hs12 : t ∉ S1 ∪ S2 := by simp [hs1, hs2]
      have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
      have heq1 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
      have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
      rw [heq1, ← heq12]
      constructor
      · rintro (⟨h | h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
      · rintro rfl
        exact Or.inr ⟨⟨rfl, rfl⟩, hp1⟩
  · by_cases h2 : i.val < 2 * p
    · set t : Fin p := ⟨i.val - p, by omega⟩
      have hv1 := cubePerm_apply_mid hpc hc S1 i h1 h2
      have hv2 := cubePerm_apply_mid hpc hc S2 i h1 h2
      have hv12 := cubePerm_apply_mid hpc hc (S1 ∪ S2) i h1 h2
      have hP1 := (cubePerm_in_P hpc hc S1 i).2 (by omega) h2
      have hP2 := (cubePerm_in_P hpc hc S2 i).2 (by omega) h2
      by_cases hs1 : t ∈ S1 <;> by_cases hs2 : t ∈ S2
      · have hs12 : t ∈ S1 ∪ S2 := Finset.mem_union_left S2 hs1
        have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
        have heq1 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
        have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
        rw [heq1, ← heq12]
        constructor
        · rintro (⟨h | h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
        · rintro rfl
          exact Or.inl ⟨Or.inl rfl, hnp1⟩
      · have hs12 : t ∈ S1 ∪ S2 := Finset.mem_union_left S2 hs1
        have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
          intro heq
          have := congrArg Fin.val heq
          simp only [hv1, hv2, t, if_pos hs1, if_neg hs2] at this
          omega
        have heq1 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
        have hnp1 : (i, cubePerm hpc hc S1 i) ∉ Pset n p c := fun hm => (hP1.mp hm) hs1
        have hp2 : (i, cubePerm hpc hc S2 i) ∈ Pset n p c := hP2.mpr hs2
        rw [heq1]
        constructor
        · rintro (⟨e1 | e2, hnP⟩ | ⟨⟨e1, e2⟩, _⟩)
          · exact e1
          · exact False.elim (hnP (e2 ▸ hp2))
          · exact False.elim (hne (e1.trans e2.symm))
        · rintro rfl
          exact Or.inl ⟨Or.inl rfl, hnp1⟩
      · have hs12 : t ∈ S1 ∪ S2 := Finset.mem_union_right S1 hs2
        have hne : cubePerm hpc hc S1 i ≠ cubePerm hpc hc S2 i := by
          intro heq
          have := congrArg Fin.val heq
          simp only [hv1, hv2, t, if_neg hs1, if_pos hs2] at this
          omega
        have heq2 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv2, hv12, t, hs2, hs12])
        have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
        have hnp2 : (i, cubePerm hpc hc S2 i) ∉ Pset n p c := fun hm => (hP2.mp hm) hs2
        rw [heq2]
        constructor
        · rintro (⟨e1 | e2, hnP⟩ | ⟨⟨e1, e2⟩, _⟩)
          · exact False.elim (hnP (e1 ▸ hp1))
          · exact e2
          · exact False.elim (hne (e1.trans e2.symm))
        · rintro rfl
          exact Or.inl ⟨Or.inr rfl, hnp2⟩
      · have hs12 : t ∉ S1 ∪ S2 := by simp [hs1, hs2]
        have heq12 : cubePerm hpc hc S1 i = cubePerm hpc hc S2 i := Fin.ext (by simp [hv1, hv2, t, hs1, hs2])
        have heq1 : cubePerm hpc hc (S1 ∪ S2) i = cubePerm hpc hc S1 i := Fin.ext (by simp [hv1, hv12, t, hs1, hs12])
        have hp1 : (i, cubePerm hpc hc S1 i) ∈ Pset n p c := hP1.mpr hs1
        rw [heq1, ← heq12]
        constructor
        · rintro (⟨h | h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
        · rintro rfl
          exact Or.inr ⟨⟨rfl, rfl⟩, hp1⟩
    · rw [cubePerm_apply_ge hpc hc S1 i h1 h2, cubePerm_apply_ge hpc hc S2 i h1 h2,
        cubePerm_apply_ge hpc hc (S1 ∪ S2) i h1 h2]
      by_cases hP : (i, basePerm hpc hc i) ∈ Pset n p c
      · constructor
        · rintro (⟨h | h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
        · rintro rfl; exact Or.inr ⟨⟨rfl, rfl⟩, hP⟩
      · constructor
        · rintro (⟨h | h, _⟩ | ⟨⟨h, _⟩, _⟩) <;> exact h
        · rintro rfl; exact Or.inl ⟨Or.inl rfl, hP⟩

def baseCube {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) :
    Finset (Finset (Fin n × Fin n)) :=
  (Finset.univ : Finset (Finset (Fin p))).image (fun S => graph (cubePerm hpc hc S))

lemma cubePerm_inj {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) :
    Function.Injective (cubePerm hpc hc) := by
  intro S1 S2 heq
  ext t
  have h1 := cubePerm_apply_lt_p hpc hc S1 ⟨t.val, by omega⟩ t.isLt
  have h2 := cubePerm_apply_lt_p hpc hc S2 ⟨t.val, by omega⟩ t.isLt
  have hv : (cubePerm hpc hc S1 ⟨t.val, by omega⟩).val =
      (cubePerm hpc hc S2 ⟨t.val, by omega⟩).val := by rw [heq]
  rw [h1, h2] at hv
  have ht : (⟨t.val, t.isLt⟩ : Fin p) = t := Fin.ext rfl
  rw [ht] at hv
  by_cases hs1 : t ∈ S1 <;> by_cases hs2 : t ∈ S2
  · simp [hs1, hs2]
  · simp only [if_pos hs1, if_neg hs2] at hv
    omega
  · simp only [if_neg hs1, if_pos hs2] at hv
    omega
  · simp [hs1, hs2]

lemma card_baseCube {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) :
    (baseCube hpc hc).card = 2 ^ p := by
  unfold baseCube
  rw [Finset.card_image_of_injective _ (fun S1 S2 h => cubePerm_inj hpc hc (graph_inj h)),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

lemma baseCube_piece {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) :
    pieceD n p c (baseCube hpc hc) := by
  constructor
  · intro X hX
    simp only [baseCube, Finset.mem_image, Finset.mem_univ, true_and] at hX
    rcases hX with ⟨S, rfl⟩
    exact graph_legal _
  · intro X hX Y hY
    simp only [baseCube, Finset.mem_image, Finset.mem_univ, true_and] at hX hY
    rcases hX with ⟨S1, rfl⟩
    rcases hY with ⟨S2, rfl⟩
    constructor
    · rw [cubePerm_meetP]
      exact Finset.mem_image.mpr ⟨S1 ∩ S2, Finset.mem_univ _, rfl⟩
    · rw [cubePerm_joinP]
      exact Finset.mem_image.mpr ⟨S1 ∪ S2, Finset.mem_univ _, rfl⟩

lemma cubePerm_leftRows_card {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2)
    (S : Finset (Fin p)) :
    (leftRows p c (cubePerm hpc hc S)).card = p - S.card := by
  have hbij : (leftRows p c (cubePerm hpc hc S)).card =
      ((Finset.univ : Finset (Fin p)).filter (fun t => t ∉ S)).card := by
    symm
    apply Finset.card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin n))
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨t.isLt, ?_⟩
      rw [cubePerm_apply_lt_p hpc hc S ⟨t.val, by omega⟩ t.isLt]
      have ht' : (⟨t.val, t.isLt⟩ : Fin p) = t := Fin.ext rfl
      rw [ht', if_neg ht]
      omega
    · intro t1 _ t2 _ heq
      exact Fin.ext (congrArg (Fin.val : Fin n → Nat) heq)
    · intro i hi
      simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨⟨i.val, hi.1⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hmem
      have hval := cubePerm_apply_lt_p hpc hc S i hi.1
      rw [if_pos hmem] at hval
      omega
  rw [hbij]
  have hdisj : Disjoint S ((Finset.univ : Finset (Fin p)).filter (fun t => t ∉ S)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 hx1
  have hun : S ∪ (Finset.univ : Finset (Fin p)).filter (fun t => t ∉ S) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
  omega

def splitPerm {k n : Nat} (hk : k ≤ n)
    (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n - k))) : Equiv.Perm (Fin n) :=
  { toFun := fun i =>
      if hi : i.val < k then ⟨(a ⟨i.val, hi⟩).val, by omega⟩
      else ⟨k + (b ⟨i.val - k, by omega⟩).val, by omega⟩
    invFun := fun i =>
      if hi : i.val < k then ⟨(a.symm ⟨i.val, hi⟩).val, by omega⟩
      else ⟨k + (b.symm ⟨i.val - k, by omega⟩).val, by omega⟩
    left_inv := fun i => by
      apply Fin.ext
      by_cases hi : i.val < k
      · have h1 : (a ⟨i.val, hi⟩).val < k := (a ⟨i.val, hi⟩).isLt
        simp only [dif_pos hi, dif_pos h1]
        exact congrArg Fin.val (a.symm_apply_apply ⟨i.val, hi⟩)
      · have h1 : ¬ k + (b ⟨i.val - k, by omega⟩).val < k := by omega
        have hblt : (b ⟨i.val - k, by omega⟩).val < n - k := (b ⟨i.val - k, by omega⟩).isLt
        simp only [dif_neg hi, dif_neg h1]
        have hsub : (⟨k + (b ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (n - k)) =
            b ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, b.symm_apply_apply]
        dsimp only
        omega
    right_inv := fun i => by
      apply Fin.ext
      by_cases hi : i.val < k
      · have h1 : (a.symm ⟨i.val, hi⟩).val < k := (a.symm ⟨i.val, hi⟩).isLt
        simp only [dif_pos hi, dif_pos h1]
        exact congrArg Fin.val (a.apply_symm_apply ⟨i.val, hi⟩)
      · have h1 : ¬ k + (b.symm ⟨i.val - k, by omega⟩).val < k := by omega
        have hblt : (b.symm ⟨i.val - k, by omega⟩).val < n - k := (b.symm ⟨i.val - k, by omega⟩).isLt
        simp only [dif_neg hi, dif_neg h1]
        have hsub : (⟨k + (b.symm ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (n - k)) =
            b.symm ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hsub, b.apply_symm_apply]
        dsimp only
        omega }

lemma splitPerm_lt_iff {k n : Nat} (hk : k ≤ n)
    (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n - k))) (i : Fin n) :
    (splitPerm hk a b i).val < k ↔ i.val < k := by
  by_cases hi : i.val < k
  · simp [splitPerm, dif_pos hi, (a ⟨i.val, hi⟩).isLt, hi]
  · simp only [splitPerm, Equiv.coe_fn_mk, dif_neg hi]
    omega

lemma splitPerm_mul {k n : Nat} (hk : k ≤ n)
    (a1 a2 : Equiv.Perm (Fin k)) (b1 b2 : Equiv.Perm (Fin (n - k))) :
    splitPerm hk (a1 * a2) (b1 * b2) = splitPerm hk a1 b1 * splitPerm hk a2 b2 := by
  ext i
  simp only [Equiv.Perm.mul_apply]
  by_cases hi : i.val < k
  · have h2 : (a2 ⟨i.val, hi⟩).val < k := (a2 ⟨i.val, hi⟩).isLt
    simp only [splitPerm, Equiv.coe_fn_mk, dif_pos hi, dif_pos h2, Equiv.Perm.mul_apply]
  · have h2 : ¬ k + (b2 ⟨i.val - k, by omega⟩).val < k := by omega
    have hblt : (b2 ⟨i.val - k, by omega⟩).val < n - k := (b2 ⟨i.val - k, by omega⟩).isLt
    simp only [splitPerm, Equiv.coe_fn_mk, dif_neg hi, dif_neg h2, Equiv.Perm.mul_apply]
    congr 2
    have hsub : (⟨k + (b2 ⟨i.val - k, by omega⟩).val - k, by omega⟩ : Fin (n - k)) =
        b2 ⟨i.val - k, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hsub]

lemma splitPerm_surj {k n : Nat} (hk : k ≤ n) (ρ : Equiv.Perm (Fin n))
    (hpres : ∀ i : Fin n, (ρ i).val < k ↔ i.val < k) :
    ∃ (a : Equiv.Perm (Fin k)) (b : Equiv.Perm (Fin (n - k))), splitPerm hk a b = ρ := by
  have hpres_symm : ∀ j : Fin n, (ρ.symm j).val < k ↔ j.val < k := by
    intro j
    simpa using (hpres (ρ.symm j)).symm
  let a : Equiv.Perm (Fin k) :=
    { toFun := fun x => ⟨(ρ ⟨x.val, by omega⟩).val, (hpres ⟨x.val, by omega⟩).mpr x.isLt⟩
      invFun := fun x => ⟨(ρ.symm ⟨x.val, by omega⟩).val, (hpres_symm ⟨x.val, by omega⟩).mpr x.isLt⟩
      left_inv := fun x => by
        apply Fin.ext
        dsimp only
        have h := congrArg (Fin.val : Fin n → Nat) (ρ.symm_apply_apply ⟨x.val, by omega⟩)
        exact h
      right_inv := fun x => by
        apply Fin.ext
        dsimp only
        have h := congrArg (Fin.val : Fin n → Nat) (ρ.apply_symm_apply ⟨x.val, by omega⟩)
        exact h }
  let b : Equiv.Perm (Fin (n - k)) :=
    { toFun := fun x => ⟨(ρ ⟨k + x.val, by omega⟩).val - k, by
        have hlt := (ρ ⟨k + x.val, by omega⟩).isLt
        have hge : ¬ (ρ ⟨k + x.val, by omega⟩).val < k := by rw [hpres]; dsimp only; omega
        omega⟩
      invFun := fun x => ⟨(ρ.symm ⟨k + x.val, by omega⟩).val - k, by
        have hlt := (ρ.symm ⟨k + x.val, by omega⟩).isLt
        have hge : ¬ (ρ.symm ⟨k + x.val, by omega⟩).val < k := by rw [hpres_symm]; dsimp only; omega
        omega⟩
      left_inv := fun x => by
        apply Fin.ext
        have hge : ¬ (ρ ⟨k + x.val, by omega⟩).val < k := by
          rw [hpres]; dsimp only; omega
        have hlt := (ρ ⟨k + x.val, by omega⟩).isLt
        have heq : (⟨k + ((ρ ⟨k + x.val, by omega⟩).val - k), by omega⟩ : Fin n) =
            ρ ⟨k + x.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only
        rw [heq, ρ.symm_apply_apply]
        dsimp only
        omega
      right_inv := fun x => by
        apply Fin.ext
        have hge : ¬ (ρ.symm ⟨k + x.val, by omega⟩).val < k := by
          rw [hpres_symm]; dsimp only; omega
        have hlt := (ρ.symm ⟨k + x.val, by omega⟩).isLt
        have heq : (⟨k + ((ρ.symm ⟨k + x.val, by omega⟩).val - k), by omega⟩ : Fin n) =
            ρ.symm ⟨k + x.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only
        rw [heq, ρ.apply_symm_apply]
        dsimp only
        omega }
  refine ⟨a, b, ?_⟩
  apply Equiv.ext
  intro i
  apply Fin.ext
  by_cases hi : i.val < k
  · simp [splitPerm, dif_pos hi, a]
  · simp only [splitPerm, Equiv.coe_fn_mk, dif_neg hi, b]
    have hge : ¬ (ρ i).val < k := by rw [hpres]; exact hi
    have heqi : (⟨k + (i.val - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
    rw [heqi]
    omega

abbrev CutGrp (n p c : Nat) :=
  Equiv.Perm (Fin p) × Equiv.Perm (Fin (n - p)) × Equiv.Perm (Fin c) × Equiv.Perm (Fin (n - c))

def rowPerm {n p c : Nat} (hp : p ≤ n) (g : CutGrp n p c) : Equiv.Perm (Fin n) :=
  splitPerm hp g.1 g.2.1

def colPerm {n p c : Nat} (hc : c ≤ n) (g : CutGrp n p c) : Equiv.Perm (Fin n) :=
  splitPerm hc g.2.2.1 g.2.2.2

def actPerm {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n) (g : CutGrp n p c)
    (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  colPerm hc g * σ * (rowPerm hp g)⁻¹

lemma actPerm_mul {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n)
    (g1 g2 : CutGrp n p c) (σ : Equiv.Perm (Fin n)) :
    actPerm hp hc (g1 * g2) σ = actPerm hp hc g1 (actPerm hp hc g2 σ) := by
  unfold actPerm rowPerm colPerm
  change splitPerm hc (g1.2.2.1 * g2.2.2.1) (g1.2.2.2 * g2.2.2.2) * σ *
      (splitPerm hp (g1.1 * g2.1) (g1.2.1 * g2.2.1))⁻¹ = _
  rw [splitPerm_mul hc, splitPerm_mul hp, mul_inv_rev]
  group

lemma actPerm_layer {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n)
    (g : CutGrp n p c) (σ : Equiv.Perm (Fin n)) :
    (leftRows p c (actPerm hp hc g σ)).card = (leftRows p c σ).card := by
  symm
  apply Finset.card_bij (fun i _ => rowPerm hp g i)
  · intro i hi
    simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    constructor
    · exact (splitPerm_lt_iff hp g.1 g.2.1 i).mpr hi.1
    · unfold actPerm
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact (splitPerm_lt_iff hc g.2.2.1 g.2.2.2 (σ i)).mpr hi.2
  · intro i1 _ i2 _ heq
    exact (rowPerm hp g).injective heq
  · intro j hj
    simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(rowPerm hp g).symm j, ?_, (rowPerm hp g).apply_symm_apply j⟩
    simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : ((rowPerm hp g).symm j).val < p := by
      have hiff := splitPerm_lt_iff hp g.1 g.2.1 ((rowPerm hp g).symm j)
      change (rowPerm hp g ((rowPerm hp g).symm j)).val < p ↔ _ at hiff
      rw [(rowPerm hp g).apply_symm_apply] at hiff
      exact hiff.mp hj.1
    have h2 : (σ ((rowPerm hp g).symm j)).val < c := by
      have hact : (colPerm hc g (σ ((rowPerm hp g).symm j))).val < c := by
        simpa [actPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hj.2
      exact (splitPerm_lt_iff hc g.2.2.1 g.2.2.2 (σ ((rowPerm hp g).symm j))).mp hact
    exact ⟨h1, h2⟩

def actCell {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n) (g : CutGrp n p c) :
    Equiv.Perm (Fin n × Fin n) :=
  Equiv.prodCongr (rowPerm hp g) (colPerm hc g)

lemma actCell_mem_P {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n) (g : CutGrp n p c)
    (e : Fin n × Fin n) :
    actCell hp hc g e ∈ Pset n p c ↔ e ∈ Pset n p c := by
  rcases e with ⟨i, j⟩
  simp only [actCell, Pset, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.prodCongr_apply,
    Prod.map_apply, rowPerm, colPerm, splitPerm_lt_iff]

lemma image_actCell_graph {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n) (g : CutGrp n p c)
    (σ : Equiv.Perm (Fin n)) :
    (graph σ).image (actCell hp hc g) = graph (actPerm hp hc g σ) := by
  ext ⟨i, j⟩
  rw [mem_graph]
  simp only [Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨i', j', hmem, heq⟩
    rw [mem_graph] at hmem
    simp only [actCell, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    unfold actPerm
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, hmem]
  · intro heq
    refine ⟨(rowPerm hp g).symm i, σ ((rowPerm hp g).symm i), (mem_graph σ _ _).mpr rfl, ?_⟩
    simp only [actCell, Equiv.prodCongr_apply, Prod.map_apply, Prod.mk.injEq]
    exact ⟨(rowPerm hp g).apply_symm_apply i,
      by simpa [actPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using heq⟩

lemma image_actCell_piece {n p c : Nat} (hp : p ≤ n) (hc : c ≤ n) (g : CutGrp n p c)
    {F : Finset (Finset (Fin n × Fin n))} (hF : pieceD n p c F) :
    pieceD n p c (F.image (fun X => X.image (actCell hp hc g))) := by
  set φ := actCell hp hc g
  have hPimg : (Pset n p c).image φ = Pset n p c := by
    ext e
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e', he', rfl⟩
      exact (actCell_mem_P hp hc g e').mpr he'
    · intro he
      exact ⟨φ.symm e, (actCell_mem_P hp hc g (φ.symm e)).mp (by simpa [φ] using he), φ.apply_symm_apply e⟩
  have hmeet : ∀ X Y : Finset (Fin n × Fin n),
      meetP n p c (X.image φ) (Y.image φ) = (meetP n p c X Y).image φ := by
    intro X Y
    unfold meetP
    rw [Finset.image_union, Finset.image_sdiff _ _ φ.injective, Finset.image_inter _ _ φ.injective,
      Finset.image_inter _ _ φ.injective, Finset.image_union, hPimg]
  have hjoin : ∀ X Y : Finset (Fin n × Fin n),
      joinP n p c (X.image φ) (Y.image φ) = (joinP n p c X Y).image φ := by
    intro X Y
    unfold joinP
    rw [Finset.image_union, Finset.image_sdiff _ _ φ.injective, Finset.image_union,
      Finset.image_inter _ _ φ.injective, Finset.image_inter _ _ φ.injective, hPimg]
  constructor
  · intro X hX
    simp only [Finset.mem_image] at hX
    rcases hX with ⟨X0, hX0, rfl⟩
    rcases eq_graph_of_legal (hF.1 X0 hX0) with ⟨σ, rfl⟩
    rw [image_actCell_graph]
    exact graph_legal _
  · intro X hX Y hY
    simp only [Finset.mem_image] at hX hY
    rcases hX with ⟨X0, hX0, rfl⟩
    rcases hY with ⟨Y0, hY0, rfl⟩
    constructor
    · rw [hmeet]
      exact Finset.mem_image.mpr ⟨meetP n p c X0 Y0, (hF.2 X0 hX0 Y0 hY0).1, rfl⟩
    · rw [hjoin]
      exact Finset.mem_image.mpr ⟨joinP n p c X0 Y0, (hF.2 X0 hX0 Y0 hY0).2, rfl⟩

lemma perm_mapping_subset {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) (h : S.card = T.card) :
    ∃ e : Equiv.Perm α, ∀ x : α, e x ∈ T ↔ x ∈ S := by
  have h1 : Fintype.card {x : α // x ∈ S} = Fintype.card {x : α // x ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, h]
  have h2 : Fintype.card {x : α // x ∉ S} = Fintype.card {x : α // x ∉ T} := by
    have hS : S.card + (Finset.univ.filter (fun x : α => x ∉ S)).card = Fintype.card α := by
      have hd : Disjoint S (Finset.univ.filter (fun x : α => x ∉ S)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : S ∪ Finset.univ.filter (fun x : α => x ∉ S) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    have hT : T.card + (Finset.univ.filter (fun x : α => x ∉ T)).card = Fintype.card α := by
      have hd : Disjoint T (Finset.univ.filter (fun x : α => x ∉ T)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : T ∪ Finset.univ.filter (fun x : α => x ∉ T) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let f1 := Fintype.equivOfCardEq h1
  let f2 := Fintype.equivOfCardEq h2
  let e : Equiv.Perm α :=
    { toFun := fun x => if hx : x ∈ S then (f1 ⟨x, hx⟩).1 else (f2 ⟨x, hx⟩).1
      invFun := fun y => if hy : y ∈ T then (f1.symm ⟨y, hy⟩).1 else (f2.symm ⟨y, hy⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · simp only [dif_pos hx, dif_pos (f1 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [dif_neg hx, dif_neg (f2 ⟨x, hx⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · simp only [dif_pos hy, dif_pos (f1.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [dif_neg hy, dif_neg (f2.symm ⟨y, hy⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply] }
  refine ⟨e, ?_⟩
  intro x
  by_cases hx : x ∈ S
  · simp [e, dif_pos hx, (f1 ⟨x, hx⟩).2, hx]
  · simp [e, dif_neg hx, (f2 ⟨x, hx⟩).2, hx]

lemma cutGrp_transitive_layer {n p c j : Nat} (hp : p ≤ n) (hc : c ≤ n)
    {σ τ : Equiv.Perm (Fin n)} (hσ : σ ∈ layerSet n p c j) (hτ : τ ∈ layerSet n p c j) :
    ∃ g : CutGrp n p c, actPerm hp hc g σ = τ := by
  simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hτ
  set S0 := (Finset.univ : Finset (Fin p)).filter (fun x => (σ ⟨x.val, by omega⟩).val < c)
  set T0 := (Finset.univ : Finset (Fin p)).filter (fun x => (τ ⟨x.val, by omega⟩).val < c)
  have hcard0 : ∀ π : Equiv.Perm (Fin n),
      ((Finset.univ : Finset (Fin p)).filter (fun x => (π ⟨x.val, by omega⟩).val < c)).card =
        (leftRows p c π).card := by
    intro π
    apply Finset.card_bij (fun x _ => (⟨x.val, by omega⟩ : Fin n))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x.isLt, hx⟩
    · intro x1 _ x2 _ heq
      exact Fin.ext (congrArg (Fin.val : Fin n → Nat) heq)
    · intro i hi
      simp only [leftRows, R0set, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.val, hi.1⟩, by simpa using hi.2, Fin.ext rfl⟩
  have hS0T0 : S0.card = T0.card := by
    rw [hcard0 σ, hcard0 τ, hσ, hτ]
  obtain ⟨ρ0, hρ0⟩ := perm_mapping_subset S0 T0 hS0T0
  set S1 := (Finset.univ : Finset (Fin (n - p))).filter (fun x => (σ ⟨p + x.val, by omega⟩).val < c)
  set T1 := (Finset.univ : Finset (Fin (n - p))).filter (fun x => (τ ⟨p + x.val, by omega⟩).val < c)
  have hcard1 : ∀ π : Equiv.Perm (Fin n),
      (leftRows p c π).card +
        ((Finset.univ : Finset (Fin (n - p))).filter (fun x => (π ⟨p + x.val, by omega⟩).val < c)).card = c := by
    intro π
    have hbij : ((Finset.univ : Finset (Fin (n - p))).filter
          (fun x => (π ⟨p + x.val, by omega⟩).val < c)).card =
        ((R1set n p).filter (fun i => (π i).val < c)).card := by
      apply Finset.card_bij (fun x _ => (⟨p + x.val, by omega⟩ : Fin n))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [R1set, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, hx⟩
      · intro x1 _ x2 _ heq
        have hv := congrArg (Fin.val : Fin n → Nat) heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro i hi
        simp only [R1set, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨⟨i.val - p, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heqi : (⟨p + (i.val - p), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [heqi]
        exact hi.2
    rw [hbij]
    have hdisj : Disjoint (leftRows p c π) ((R1set n p).filter (fun i => (π i).val < c)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [leftRows, R0set, R1set, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have hun : leftRows p c π ∪ (R1set n p).filter (fun i => (π i).val < c) =
        (C0set n c).image π.symm := by
      ext i
      simp only [leftRows, R0set, R1set, C0set, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (⟨_, hlt⟩ | ⟨_, hlt⟩)
        · exact ⟨π i, hlt, π.symm_apply_apply i⟩
        · exact ⟨π i, hlt, π.symm_apply_apply i⟩
      · rintro ⟨y, hy, rfl⟩
        rw [π.apply_symm_apply]
        by_cases hlt : (π.symm y).val < p
        · exact Or.inl ⟨hlt, hy⟩
        · exact Or.inr ⟨by omega, hy⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun,
      Finset.card_image_of_injective _ π.symm.injective, card_C0set n c hc]
  have hS1T1 : S1.card = T1.card := by
    have h1 := hcard1 σ
    have h2 := hcard1 τ
    change (leftRows p c σ).card + S1.card = c at h1
    change (leftRows p c τ).card + T1.card = c at h2
    omega
  obtain ⟨ρ1, hρ1⟩ := perm_mapping_subset S1 T1 hS1T1
  set ρ := splitPerm hp ρ0 ρ1
  have hρ_iff : ∀ i : Fin n, (τ (ρ i)).val < c ↔ (σ i).val < c := by
    intro i
    by_cases hi : i.val < p
    · have hmem := hρ0 ⟨i.val, hi⟩
      simp only [S0, T0, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hρi : ρ i = ⟨(ρ0 ⟨i.val, hi⟩).val, by omega⟩ := by
        simp [ρ, splitPerm, dif_pos hi]
      rw [hρi]
      simpa using hmem
    · have hmem := hρ1 ⟨i.val - p, by omega⟩
      simp only [S1, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hρi : ρ i = ⟨p + (ρ1 ⟨i.val - p, by omega⟩).val, by omega⟩ := by
        simp [ρ, splitPerm, dif_neg hi]
      have heqi : (⟨p + (i.val - p), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
      rw [hρi]
      rw [heqi] at hmem
      exact hmem
  set γ : Equiv.Perm (Fin n) := τ * ρ * σ⁻¹
  have hγ_pres : ∀ y : Fin n, (γ y).val < c ↔ y.val < c := by
    intro y
    simp only [γ, Equiv.Perm.mul_apply]
    rw [hρ_iff (σ⁻¹ y)]
    simp
  obtain ⟨γ0, γ1, hγeq⟩ := splitPerm_surj hc γ hγ_pres
  refine ⟨(ρ0, ρ1, γ0, γ1), ?_⟩
  unfold actPerm rowPerm colPerm
  dsimp only
  rw [hγeq]
  simp only [γ, ρ]
  group

lemma upper_bound {n p c : Nat} (hpc : p ≤ c) (hc : c ≤ n / 2) :
    ∃ b : Nat, 0 < b ∧ ∃ F : Fin (b * Wval n p c) → Finset (Finset (Fin n × Fin n)),
      coversD n p c b (b * Wval n p c) F ∧ ∀ i, (F i).card = 2 ^ p := by
  have hpn : p ≤ n := by omega
  have hcn : c ≤ n := by omega
  set mstar := min c ((n - p) / 2)
  have hm_le : mstar ≤ n - p := by
    have : mstar ≤ (n - p) / 2 := min_le_right _ _
    omega
  set b := p.factorial * mstar.factorial * (n - p - mstar).factorial
  have hb_pos : 0 < b :=
    Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos mstar))
      (Nat.factorial_pos (n - p - mstar))
  have hcardG : Fintype.card (CutGrp n p c) = b * Wval n p c := by
    simp only [CutGrp, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    have hch := Nat.choose_mul_factorial_mul_factorial hm_le
    unfold Wval
    have h1 : b * (c.factorial * (n - c).factorial * (n - p).choose mstar) =
        p.factorial * ((n - p).choose mstar * mstar.factorial * (n - p - mstar).factorial) *
        c.factorial * (n - c).factorial := by
      simp only [b]
      ring
    rw [h1, hch]
    ring
  let Q0 := baseCube hpc hc
  let Fg : CutGrp n p c → Finset (Finset (Fin n × Fin n)) :=
    fun g => Q0.image (fun X => X.image (actCell hpn hcn g))
  have hFg_piece : ∀ g, pieceD n p c (Fg g) :=
    fun g => image_actCell_piece hpn hcn g (baseCube_piece hpc hc)
  have hFg_card : ∀ g, (Fg g).card = 2 ^ p := by
    intro g
    have hinj : Function.Injective (fun X : Finset (Fin n × Fin n) => X.image (actCell hpn hcn g)) := by
      intro X Y heq
      have := congrArg (fun Z : Finset (Fin n × Fin n) => Z.image (actCell hpn hcn g).symm) heq
      simpa [Finset.image_image] using this
    rw [Finset.card_image_of_injective _ hinj]
    exact card_baseCube hpc hc
  have hmem_Fg : ∀ (g : CutGrp n p c) (σ : Equiv.Perm (Fin n)),
      graph σ ∈ Fg g ↔ ∃ S : Finset (Fin p), actPerm hpn hcn g (cubePerm hpc hc S) = σ := by
    intro g σ
    simp only [Fg, Q0, baseCube, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨X, ⟨S, rfl⟩, heq⟩
      rw [image_actCell_graph] at heq
      exact ⟨S, graph_inj heq⟩
    · rintro ⟨S, rfl⟩
      exact ⟨graph (cubePerm hpc hc S), ⟨S, rfl⟩, image_actCell_graph hpn hcn g _⟩
  have hFg_layer_card : ∀ (g : CutGrp n p c) (j : Nat), j ≤ p →
      ((layerSet n p c j).filter (fun σ => graph σ ∈ Fg g)).card = p.choose j := by
    intro g j hj
    have hbij : ((layerSet n p c j).filter (fun σ => graph σ ∈ Fg g)).card =
        ((Finset.univ : Finset (Finset (Fin p))).filter (fun S => S.card = p - j)).card := by
      symm
      apply Finset.card_bij (fun S _ => actPerm hpn hcn g (cubePerm hpc hc S))
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, (hmem_Fg g _).mpr ⟨S, rfl⟩⟩
        rw [actPerm_layer, cubePerm_leftRows_card hpc hc S, hS]
        omega
      · intro S1 _ S2 _ heq
        have h1 : cubePerm hpc hc S1 = cubePerm hpc hc S2 := by
          unfold actPerm at heq
          have h2 := congrArg (fun π => (colPerm hcn g)⁻¹ * π * rowPerm hpn g) heq
          simpa [mul_assoc] using h2
        exact cubePerm_inj hpc hc h1
      · intro σ hσ
        simp only [layerSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases (hmem_Fg g σ).mp hσ.2 with ⟨S, rfl⟩
        refine ⟨S, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcS := hσ.1
        rw [actPerm_layer, cubePerm_leftRows_card hpc hc S] at hcS
        have hSle : S.card ≤ p := by
          have := Finset.card_le_univ S
          simpa using this
        omega
    rw [hbij]
    have hpow : (Finset.univ : Finset (Finset (Fin p))).filter (fun S => S.card = p - j) =
        (Finset.univ : Finset (Fin p)).powersetCard (p - j) := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_symm hj]
  have hcov_Fg : ∀ σ : Equiv.Perm (Fin n),
      b ≤ (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card := by
    intro σ
    set j := (leftRows p c σ).card
    have hj_le : j ≤ p := by
      have hsub : leftRows p c σ ⊆ R0set n p := Finset.filter_subset _ _
      exact Nat.le_trans (Finset.card_le_card hsub) (by rw [card_R0set n p hpn])
    have hσ_mem : σ ∈ layerSet n p c j := by
      simp [layerSet, j]
    have hunif : ∀ τ ∈ layerSet n p c j,
        (Finset.univ.filter (fun g : CutGrp n p c => graph τ ∈ Fg g)).card =
          (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card := by
      intro τ hτ
      obtain ⟨g0, hg0⟩ := cutGrp_transitive_layer hpn hcn hσ_mem hτ
      symm
      apply Finset.card_bij (fun g _ => g0 * g)
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        rcases (hmem_Fg g σ).mp hg with ⟨S, hS⟩
        rw [hmem_Fg]
        refine ⟨S, ?_⟩
        rw [actPerm_mul, hS, hg0]
      · intro g1 _ g2 _ heq
        exact mul_left_cancel heq
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨g0⁻¹ * g, ?_, mul_inv_cancel_left g0 g⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases (hmem_Fg g τ).mp hg with ⟨S, hS⟩
        rw [hmem_Fg]
        refine ⟨S, ?_⟩
        have h1 : actPerm hpn hcn g0 (actPerm hpn hcn (g0⁻¹ * g) (cubePerm hpc hc S)) =
            actPerm hpn hcn g0 σ := by
          rw [← actPerm_mul, mul_inv_cancel_left, hS, hg0]
        unfold actPerm at h1 ⊢
        have h2 := congrArg (fun π => (colPerm hcn g0)⁻¹ * π * rowPerm hpn g0) h1
        simpa [mul_assoc] using h2
    have hdouble : (layerSet n p c j).card *
          (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card =
        Fintype.card (CutGrp n p c) * p.choose j := by
      have h1 : (layerSet n p c j).card *
            (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card =
          (layerSet n p c j).sum
            (fun τ => (Finset.univ.filter (fun g : CutGrp n p c => graph τ ∈ Fg g)).card) := by
        rw [Finset.sum_congr rfl hunif, Finset.sum_const, smul_eq_mul]
      have h2 : (layerSet n p c j).sum
            (fun τ => (Finset.univ.filter (fun g : CutGrp n p c => graph τ ∈ Fg g)).card) =
          (Finset.univ : Finset (CutGrp n p c)).sum
            (fun g => ((layerSet n p c j).filter (fun τ => graph τ ∈ Fg g)).card) := by
        have hl : ∀ τ ∈ layerSet n p c j,
            (Finset.univ.filter (fun g : CutGrp n p c => graph τ ∈ Fg g)).card =
              (Finset.univ : Finset (CutGrp n p c)).sum (fun g => if graph τ ∈ Fg g then 1 else 0) := by
          intro τ _
          rw [← Finset.card_filter]
        have hr : ∀ g ∈ (Finset.univ : Finset (CutGrp n p c)),
            ((layerSet n p c j).filter (fun τ => graph τ ∈ Fg g)).card =
              (layerSet n p c j).sum (fun τ => if graph τ ∈ Fg g then 1 else 0) := by
          intro g _
          rw [← Finset.card_filter]
        rw [Finset.sum_congr rfl hl, Finset.sum_comm, Finset.sum_congr rfl hr]
      have h3 : (Finset.univ : Finset (CutGrp n p c)).sum
            (fun g => ((layerSet n p c j).filter (fun τ => graph τ ∈ Fg g)).card) =
          Fintype.card (CutGrp n p c) * p.choose j := by
        rw [Finset.sum_congr rfl (fun g _ => hFg_layer_card g j hj_le),
          Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact h1.trans (h2.trans h3)
    rw [card_layerSet n p c j hpc hc hj_le, hcardG] at hdouble
    have hch_pos : 0 < (n - p).choose (c - j) := Nat.choose_pos (by omega)
    have hch_le : (n - p).choose (c - j) ≤ (n - p).choose mstar :=
      choose_le_min_half (n - p) c (c - j) (by omega)
    have hfac_pos : 0 < p.choose j * c.factorial * (n - c).factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hj_le) (Nat.factorial_pos c))
        (Nat.factorial_pos (n - c))
    have hmul_eq : (n - p).choose (c - j) *
          (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card *
          (p.choose j * c.factorial * (n - c).factorial) =
        b * (n - p).choose mstar * (p.choose j * c.factorial * (n - c).factorial) := by
      have hl : (n - p).choose (c - j) *
            (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card *
            (p.choose j * c.factorial * (n - c).factorial) =
          p.choose j * (n - p).choose (c - j) * c.factorial * (n - c).factorial *
            (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card := by ring
      have hr : b * (n - p).choose mstar * (p.choose j * c.factorial * (n - c).factorial) =
          b * Wval n p c * p.choose j := by
        unfold Wval
        ring
      rw [hl, hr, hdouble]
    have hcancel := Nat.eq_of_mul_eq_mul_right hfac_pos hmul_eq
    have hle_mul : (n - p).choose (c - j) * b ≤
        (n - p).choose (c - j) *
          (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card := by
      rw [hcancel, Nat.mul_comm]
      exact Nat.mul_le_mul_left b hch_le
    exact Nat.le_of_mul_le_mul_left hle_mul hch_pos
  let e : Fin (b * Wval n p c) ≃ CutGrp n p c := (Fintype.equivFinOfCardEq hcardG).symm
  refine ⟨b, hb_pos, fun i => Fg (e i), ⟨?_, ?_⟩, fun i => hFg_card (e i)⟩
  · intro i
    exact hFg_piece (e i)
  · intro X hX
    rcases eq_graph_of_legal hX with ⟨σ, rfl⟩
    have hcard_eq : (Finset.univ.filter (fun i : Fin (b * Wval n p c) => graph σ ∈ Fg (e i))).card =
        (Finset.univ.filter (fun g : CutGrp n p c => graph σ ∈ Fg g)).card := by
      apply Finset.card_bij (fun i _ => e i)
      · intro i hi
        simpa using hi
      · intro i1 _ i2 _ heq
        exact e.injective heq
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
        simpa using hg
    rw [hcard_eq]
    exact hcov_Fg σ

lemma main_core (n p c : Nat) (hpc : p ≤ c) (hc : c ≤ n / 2) :
    Wval n (n / 2) (n / 2) ≤ Wval n p c ∧
      (∀ (b r : Nat) (F : Fin r → Finset (Finset (Fin n × Fin n))),
        coversD n p c b r F → b * Wval n p c ≤ r) ∧
      ∃ b : Nat, 0 < b ∧ ∃ F : Fin (b * Wval n p c) → Finset (Finset (Fin n × Fin n)),
        coversD n p c b (b * Wval n p c) F ∧ ∀ i, (F i).card = 2 ^ p :=
  ⟨Wval_mono n p c hpc hc, lower_bound hpc hc, upper_bound hpc hc⟩

lemma main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ n p c : Nat, p ≤ c → c ≤ n/2 →
      let V := Fin n
      let Cell := V × V
      let P := Finset.univ.filter (fun e : Cell => (e.1.val < p ↔ e.2.val < c))
      let legal := fun (X : Finset Cell) =>
        ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
      let piece := fun (F : Finset (Finset Cell)) =>
        (∀ X ∈ F, legal X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
      let covers := fun (b r : Nat) (F : Fin r → Finset (Finset Cell)) =>
        (∀ i, piece (F i)) ∧ ∀ X, legal X →
          b ≤ (Finset.univ.filter (fun i => X ∈ F i)).card
      let W := fun (u v : Nat) => v.factorial * (n-v).factorial *
        (n-u).choose (min v ((n-u)/2))
      W (n/2) (n/2) ≤ W p c ∧
        (∀ (b r : Nat) (F : Fin r → Finset (Finset Cell)), covers b r F → b * W p c ≤ r) ∧
        ∃ b : Nat, 0 < b ∧ ∃ F : Fin (b * W p c) → Finset (Finset Cell),
          covers b (b * W p c) F ∧ ∀ i, (F i).card = 2^p := by
  intro n p c hpc hc
  have h := main_core n p c hpc hc
  unfold Wval coversD pieceD legalD meetP joinP Pset at h
  convert h using 30

end PEqualNP.Outside.L_pcx_540_aux

theorem PEqualNP.Outside.L_pcx_540 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n p c : Nat, p ≤ c → c ≤ n/2 →
  let V := Fin n
  let Cell := V × V
  let P := Finset.univ.filter (fun e : Cell => (e.1.val < p ↔ e.2.val < c))
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  let piece := fun (F : Finset (Finset Cell)) =>
    (∀ X ∈ F, legal X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
  let covers := fun (b r : Nat) (F : Fin r → Finset (Finset Cell)) =>
    (∀ i, piece (F i)) ∧ ∀ X, legal X →
      b ≤ (Finset.univ.filter (fun i => X ∈ F i)).card
  let W := fun (u v : Nat) => v.factorial * (n-v).factorial *
    (n-u).choose (min v ((n-u)/2))
  W (n/2) (n/2) ≤ W p c ∧
    (∀ (b r : Nat) (F : Fin r → Finset (Finset Cell)), covers b r F → b * W p c ≤ r) ∧
    ∃ b : Nat, 0 < b ∧ ∃ F : Fin (b * W p c) → Finset (Finset Cell),
      covers b (b * W p c) F ∧ ∀ i, (F i).card = 2^p := by
  exact PEqualNP.Outside.L_pcx_540_aux.main
