import Mathlib
import PEqualNP.Defs

open Matrix

namespace PEqualNP.Outside.L_pcx_577

variable {K : Type} [Field K] {n : Nat}

def cell (e : Fin n × Fin n) (w : K) : Matrix (Fin n) (Fin n) K :=
  fun i j => if (i, j) = e then w else 0

theorem cell_eq_vecMulVec (e : Fin n × Fin n) (w : K) :
    cell e w = vecMulVec (Pi.single e.1 w) (Pi.single e.2 1) := by
  ext i j
  obtain ⟨a, b⟩ := e
  simp only [cell, vecMulVec_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]

theorem det_congr_inst (d : DecidableEq (Fin n)) (M : Matrix (Fin n) (Fin n) K) :
    @Matrix.det (Fin n) d _ K _ M = @Matrix.det (Fin n) (instDecidableEqFin n) _ K _ M := by
  congr

theorem card_compl_union (d : DecidableEq (Fin n)) (C J : Finset (Fin n)) (h : Disjoint C J) :
    (Finset.univ \ (C ∪ J)).card + C.card + J.card = n := by
  have h1 := Finset.card_union_of_disjoint h
  have h2 := Finset.card_le_univ (C ∪ J)
  rw [Finset.card_univ_sdiff]
  simp only [Fintype.card_fin] at h2 ⊢
  omega

theorem rank_cell_le (e : Fin n × Fin n) (w : K) : (cell e w).rank ≤ 1 := by
  rw [cell_eq_vecMulVec]; exact rank_vecMulVec_le _ _

theorem cell_zero (e : Fin n × Fin n) : cell e (0 : K) = 0 := by
  ext i j; simp [cell]

theorem cell_add (e : Fin n × Fin n) (w z : K) : cell e (w + z) = cell e w + cell e z := by
  ext i j; simp only [cell, Matrix.add_apply]; split_ifs <;> simp

theorem cell_neg (e : Fin n × Fin n) (w : K) : cell e (-w) = - cell e w := by
  ext i j; simp only [cell, Matrix.neg_apply]; split_ifs <;> simp

theorem rank_add_le' {m o : Type} [Fintype o] (M N : Matrix m o K) :
    (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _)) ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

theorem det_eq_zero_of_rank_lt (M : Matrix (Fin n) (Fin n) K) (h : M.rank < n) : M.det = 0 := by
  by_contra hd
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hd)
  have := rank_of_isUnit M hu
  simp at this; omega

theorem rank_lt_of_det_eq_zero (M : Matrix (Fin n) (Fin n) K) (h : M.det = 0) : M.rank < n := by
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hk := M.mulVecLin.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hk
  have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.2
    exact ⟨⟨v, by simpa using hv⟩, by simpa using hv0⟩
  unfold Matrix.rank; omega

theorem rank_le_n (M : Matrix (Fin n) (Fin n) K) : M.rank ≤ n := by
  simpa using M.rank_le_card_width

theorem rank_lt_add_cell (B : Matrix (Fin n) (Fin n) K) (h : B.rank < n) :
    ∃ r s : Fin n, B.rank < (B + cell (r, s) 1).rank := by
  classical
  have hli : ¬ LinearIndependent K B.col := by
    intro hl
    have := (linearIndependent_iff_card_eq_finrank_span.1 hl)
    rw [rank_eq_finrank_span_cols] at h
    simp only [Fintype.card_fin] at this
    rw [Set.finrank] at this
    omega
  rw [linearIndependent_iff_notMem_span] at hli
  push Not at hli
  obtain ⟨s, hs⟩ := hli
  set V := Submodule.span K (Set.range B.col) with hV
  have hVne : V ≠ ⊤ := by
    intro htop
    rw [rank_eq_finrank_span_cols, ← hV, htop, finrank_top] at h
    simp at h
  have : ∃ r : Fin n, (Pi.single r (1 : K) : Fin n → K) ∉ V := by
    by_contra hc
    push Not at hc
    apply hVne
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    have he : (fun j => if r = j then (1:K) else 0) = Pi.single r 1 := by
      ext j; simp [Pi.single_apply, eq_comm]
    rw [he]; exact hc r
  obtain ⟨r, hr⟩ := this
  refine ⟨r, s, ?_⟩
  set B2 := B + cell (r, s) 1
  have hcol : ∀ x, B2.col x = B.col x + if x = s then Pi.single r 1 else 0 := by
    intro x; ext t
    simp only [B2, Matrix.col_apply, Matrix.add_apply, cell, Pi.add_apply, Prod.mk.injEq]
    by_cases hx : x = s
    · subst hx; by_cases ht : t = r
      · subst ht; simp
      · simp [ht, Pi.single_apply]
    · simp [hx]
  set V2 := Submodule.span K (Set.range B2.col) with hV2
  have hsub : Submodule.span K (B.col '' (Set.univ \ {s})) ≤ V2 := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hxs : x ≠ s := by simpa using hx
    have : B.col x = B2.col x := by rw [hcol]; simp [hxs]
    rw [this]; exact Submodule.subset_span ⟨x, rfl⟩
  have hle : V ≤ V2 := by
    rw [hV, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    by_cases hxs : x = s
    · subst hxs; exact hsub hs
    · exact hsub (Submodule.subset_span ⟨x, by simp [hxs], rfl⟩)
  have hlt : V < V2 := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h2 : B2.col s ∈ V := heq ▸ Submodule.subset_span ⟨s, rfl⟩
    have h3 : B.col s ∈ V := Submodule.subset_span ⟨s, rfl⟩
    apply hr
    have := Submodule.sub_mem _ h2 h3
    rw [hcol] at this; simpa using this
  rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
  exact Submodule.finrank_lt_finrank_of_lt hlt

theorem schur {m : Nat} (B' : Matrix (Fin n) (Fin n) K) (h : B'.det ≠ 0)
    (a b : Fin m → Fin n) (w : Fin m → K) :
    (B' + ∑ k, cell (a k, b k) (w k)).det =
      B'.det * (1 + Matrix.of fun k l => w l * B'⁻¹ (b k) (a l)).det := by
  classical
  let U : Matrix (Fin n) (Fin m) K := Matrix.of fun t l => if t = a l then w l else 0
  let V : Matrix (Fin m) (Fin n) K := Matrix.of fun k x => if x = b k then 1 else 0
  have hUV : U * V = ∑ k, cell (a k, b k) (w k) := by
    ext t x
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, cell, Prod.mk.injEq]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : t = a k <;> by_cases h2 : x = b k <;> simp [h1, h2]
  have hVGU : V * B'⁻¹ * U = Matrix.of fun k l => w l * B'⁻¹ (b k) (a l) := by
    ext k l
    simp only [U, V, Matrix.mul_apply, Matrix.of_apply]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      mul_ite, mul_zero, Finset.sum_ite_eq]
    ring
  rw [← hUV, Matrix.det_add_mul U V (isUnit_iff_ne_zero.2 h), hVGU]

theorem block_rank (B' G : Matrix (Fin n) (Fin n) K) (hBG : B' * G = 1)
    (Z W : Finset (Fin n)) (hz : ∀ t ∈ Z, ∀ x, x ∉ W → B' t x = 0)
    {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Fin n) (hf : ∀ i, f i ∉ Z)
    (g : κ → Fin n) (hg : ∀ j, g j ∈ W) :
    (G.submatrix g f).rank + Z.card ≤ W.card := by
  classical
  have key : ∀ t ∈ Z, ∀ y, ∑ x : W, B' t x * G x y = if t = y then 1 else 0 := by
    intro t ht y
    have h1 : (B' * G) t y = if t = y then 1 else 0 := by
      rw [hBG, Matrix.one_apply]
    rw [← h1, Matrix.mul_apply]
    rw [Finset.sum_coe_sort W (fun x => B' t x * G x y)]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    rw [hz t ht x hx, zero_mul]
  let T : Matrix Z W K := Matrix.of fun t x => B' t x
  let M : Matrix W ι K := Matrix.of fun x i => G x (f i)
  let N : Matrix W Z K := Matrix.of fun x t => G x t
  have hTM : T * M = 0 := by
    ext t i
    simp only [T, M, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [key t t.2 (f i)]
    have : (t : Fin n) ≠ f i := fun he => hf i (he ▸ t.2)
    simp [this]
  have hTN : T * N = 1 := by
    ext t t'
    simp only [T, N, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [key t t.2 t']
    by_cases h : t = t'
    · subst h; simp
    · have h' : (t : Fin n) ≠ t' := fun he => h (Subtype.ext he)
      rw [if_neg h', if_neg h]
  have hT : Z.card ≤ T.rank := by
    have := rank_mul_le_left T N
    rw [hTN, rank_one] at this
    simpa using this
  have hsum := rank_add_rank_le_card_of_mul_eq_zero hTM
  have hsub : G.submatrix g f = M.submatrix (fun j => (⟨g j, hg j⟩ : W)) id := by
    ext j i; simp [M]
  have hM : (G.submatrix g f).rank ≤ M.rank := by
    rw [hsub]; exact rank_submatrix_le _ _ _
  simp only [Fintype.card_coe] at hsum
  omega

theorem corank_one (B B' : Matrix (Fin n) (Fin n) K) (r s : Fin n) (hB' : B' = B + cell (r, s) 1)
    (hdet' : B'.det ≠ 0) (hdet : B.det = 0) (a b c d : Fin n) (u v : K)
    (hu : (B + cell (a, b) u).det = 0) (hv : (B + cell (c, d) v).det = 0) :
    B'⁻¹ s r = 1 ∧ u * B'⁻¹ s a * B'⁻¹ b r = 0 ∧ v * B'⁻¹ s c * B'⁻¹ d r = 0 ∧
    (B + cell (a, b) u + cell (c, d) v).det =
      - B'.det * u * v * (B'⁻¹ s a * B'⁻¹ d r * B'⁻¹ b c + B'⁻¹ s c * B'⁻¹ b r * B'⁻¹ d a) := by
  have hBe : B = B' + cell (r, s) (-1) := by rw [hB', cell_neg]; abel
  have e0 : B = B' + ∑ k : Fin 1, cell (![r] k, ![s] k) (![(-1 : K)] k) := by
    rw [hBe]; simp
  have e1 : ∀ (x y : Fin n) (w : K), B + cell (x, y) w =
      B' + ∑ k : Fin 2, cell (![r, x] k, ![s, y] k) (![(-1 : K), w] k) := by
    intro x y w; rw [hBe]; simp [Fin.sum_univ_two, add_assoc]
  have e2 : B + cell (a, b) u + cell (c, d) v =
      B' + ∑ k : Fin 3, cell (![r, a, c] k, ![s, b, d] k) (![(-1 : K), u, v] k) := by
    rw [hBe]; simp [Fin.sum_univ_three, add_assoc]
  have h0 := hdet
  rw [e0, schur B' hdet'] at h0
  simp [Matrix.det_unique, hdet'] at h0
  have g0 : B'⁻¹ s r = 1 := by linear_combination -h0
  have h1 := hu
  rw [e1, schur B' hdet'] at h1
  simp [Matrix.det_fin_two, hdet', Matrix.one_apply] at h1
  have h1' : u * B'⁻¹ s a * B'⁻¹ b r = 0 := by linear_combination h1 - (1 + u * B'⁻¹ b a) * h0
  have h2 := hv
  rw [e1, schur B' hdet'] at h2
  simp [Matrix.det_fin_two, hdet', Matrix.one_apply] at h2
  have h2' : v * B'⁻¹ s c * B'⁻¹ d r = 0 := by linear_combination h2 - (1 + v * B'⁻¹ d c) * h0
  refine ⟨g0, ?_, ?_, ?_⟩
  · exact h1'
  · exact h2'
  · rw [e2, schur B' hdet']
    simp [Matrix.det_fin_three, Matrix.one_apply, g0]
    linear_combination (B'.det) * (1 + v * B'⁻¹ d c) * h1' + B'.det * (1 + u * B'⁻¹ b a) * h2'

theorem corank_two (B B' : Matrix (Fin n) (Fin n) K) (r1 s1 r2 s2 : Fin n)
    (hB' : B' = B + cell (r1, s1) 1 + cell (r2, s2) 1)
    (hdet' : B'.det ≠ 0) (hF : ∀ x y : Fin n, ∀ w : K, (B + cell (x, y) w).det = 0)
    (a b c d : Fin n) (u v : K) :
    (B + cell (a, b) u + cell (c, d) v).det =
      B'.det * u * v * (B'⁻¹ s1 a * B'⁻¹ s2 c - B'⁻¹ s1 c * B'⁻¹ s2 a) *
        (B'⁻¹ b r1 * B'⁻¹ d r2 - B'⁻¹ b r2 * B'⁻¹ d r1) := by
  have hBe : B = B' + cell (r1, s1) (-1) + cell (r2, s2) (-1) := by
    rw [hB', cell_neg, cell_neg]; abel
  have e3 : ∀ (x y : Fin n) (w : K), B + cell (x, y) w =
      B' + ∑ k : Fin 3, cell (![r1, r2, x] k, ![s1, s2, y] k) (![(-1 : K), -1, w] k) := by
    intro x y w; rw [hBe]; simp [Fin.sum_univ_three, add_assoc]
  have e4 : B + cell (a, b) u + cell (c, d) v =
      B' + ∑ k : Fin 4, cell (![r1, r2, a, c] k, ![s1, s2, b, d] k) (![(-1 : K), -1, u, v] k) := by
    rw [hBe]; simp [Fin.sum_univ_four, add_assoc]
  have h22 := hF r1 s1 1
  rw [e3, schur B' hdet'] at h22
  simp [Matrix.det_fin_three, hdet', Matrix.one_apply] at h22
  have g22 : B'⁻¹ s2 r2 = 1 := by linear_combination -h22
  have h11 := hF r2 s2 1
  rw [e3, schur B' hdet'] at h11
  simp [Matrix.det_fin_three, hdet', Matrix.one_apply] at h11
  have g11 : B'⁻¹ s1 r1 = 1 := by linear_combination -h11
  have h00 := hF r1 s1 0
  rw [e3, schur B' hdet'] at h00
  simp [Matrix.det_fin_three, hdet', Matrix.one_apply, g11, g22] at h00
  have h21 := hF r1 s2 1
  rw [e3, schur B' hdet'] at h21
  simp [Matrix.det_fin_three, hdet', Matrix.one_apply, g11, g22] at h21
  have h12 := hF r2 s1 1
  rw [e3, schur B' hdet'] at h12
  simp [Matrix.det_fin_three, hdet', Matrix.one_apply, g11, g22] at h12
  have hp : B'⁻¹ s1 r2 * B'⁻¹ s2 r1 = 0 := by rcases h00 with h | h <;> simp [h]
  have g21 : B'⁻¹ s2 r1 = 0 := by linear_combination h21 + hp
  have g12 : B'⁻¹ s1 r2 = 0 := by linear_combination h12 + hp
  rw [e4, schur B' hdet']
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.one_apply,
    g11, g22, g12, g21, Fin.succAbove]
  ring

end PEqualNP.Outside.L_pcx_577

open PEqualNP.Outside.L_pcx_577
theorem PEqualNP.Outside.L_pcx_577 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ (K : Type) [Field K] (n p q : Nat) (A C J : Finset (Fin n)),
  let S := Finset.univ \ (C ∪ J)
  let k := A.card - C.card
  let L := A.product (C ∪ S)
  let R := (Finset.univ \ A).product (J ∪ S)
  Disjoint C J → C.card ≤ A.card → k ≤ S.card →
  ∀ (B : Matrix (Fin n) (Fin n) K) (P : Fin p → Fin n × Fin n)
    (Q : Fin q → Fin n × Fin n) (u : Fin p → K) (v : Fin q → K),
    (∀ i j, (i,j) ∉ L ∪ R → B i j = 0) →
    (∀ i, P i ∈ L) → (∀ j, Q j ∈ R) →
    let cell : (Fin n × Fin n) → K → Matrix (Fin n) (Fin n) K :=
      fun e w i j => if (i,j) = e then w else 0
    B.det = 0 → (∀ i, (B + cell (P i) (u i)).det = 0) →
    (∀ j, (B + cell (Q j) (v j)).det = 0) →
    let D : Matrix (Fin p) (Fin q) K := fun i j =>
      (B + cell (P i) (u i) + cell (Q j) (v j)).det
    (B.rank + 3 ≤ n → D = 0) ∧ (B.rank + 2 ≤ n → D.rank ≤ 4) ∧
    (B.rank + 1 = n → D.rank ≤ S.card + 1 ∧
      ∃ (X : Finset (Fin p)) (Y : Finset (Fin q)),
        (∀ i j, D i j ≠ 0 → (i ∈ X ↔ j ∈ Y)) ∧
        (D.submatrix (fun i : ↥X => i.val) (fun j : ↥Y => j.val)).rank ≤ S.card-k+1 ∧
        (D.submatrix (fun i : ↥(Finset.univ \ X) => i.val)
          (fun j : ↥(Finset.univ \ Y) => j.val)).rank ≤ k+1)) := by
  intro K _ n p q A C J S k L R hCJ hCA hkS B P Q u v hB hP hQ cl hdet hu hv D
  have hcl : ∀ e w, cl e w = cell e w := fun e w => by
    funext i j
    simp only [cl, cell]
    try (split_ifs <;> rfl)
  replace hdet : B.det = 0 :=
    (det_congr_inst (K := K) (n := n) (fun a b => Classical.propDecidable (a = b)) B).symm.trans hdet
  have hD : ∀ i j, D i j = (B + cell (P i) (u i) + cell (Q j) (v j)).det := by
    intro i j; rw [← hcl, ← hcl]
    exact det_congr_inst (K := K) (n := n) (fun a b => Classical.propDecidable (a = b)) _
  replace hu : ∀ i, (B + cell ((P i).1, (P i).2) (u i)).det = 0 := fun i => by
    rw [Prod.mk.eta, ← hcl]
    exact (det_congr_inst (K := K) (n := n) (fun a b => Classical.propDecidable (a = b)) _).symm.trans (hu i)
  replace hv : ∀ j, (B + cell ((Q j).1, (Q j).2) (v j)).det = 0 := fun j => by
    rw [Prod.mk.eta, ← hcl]
    exact (det_congr_inst (K := K) (n := n) (fun a b => Classical.propDecidable (a = b)) _).symm.trans (hv j)
  have hF1 : B.rank + 2 ≤ n → ∀ x y : Fin n, ∀ w : K, (B + cell (x, y) w).det = 0 := by
    intro h x y w; apply det_eq_zero_of_rank_lt
    have := rank_add_le' B (cell (x, y) w); have := rank_cell_le (x, y) w; omega
  have hF2 : B.rank + 3 ≤ n → D = 0 := by
    intro h; ext i j; rw [hD, Matrix.zero_apply]; apply det_eq_zero_of_rank_lt
    have h1 := rank_add_le' (B + cell (P i) (u i)) (cell (Q j) (v j))
    have h2 := rank_add_le' B (cell (P i) (u i))
    have := rank_cell_le (P i) (u i); have := rank_cell_le (Q j) (v j); omega
  have hrB := rank_le_n B
  refine ⟨hF2, fun h => ?_, fun h => ?_⟩
  · by_cases h3 : B.rank + 3 ≤ n
    · rw [hF2 h3, Matrix.rank_zero]; omega
    obtain ⟨r1, s1, h1⟩ := rank_lt_add_cell B (by omega)
    have h1' := rank_add_le' B (cell (r1, s1) (1 : K))
    have := rank_cell_le (r1, s1) (1 : K)
    obtain ⟨r2, s2, h2⟩ := rank_lt_add_cell (B + cell (r1, s1) 1) (by omega)
    have h2' := rank_le_n (B + cell (r1, s1) 1 + cell (r2, s2) 1)
    have hdet' : (B + cell (r1, s1) 1 + cell (r2, s2) 1).det ≠ 0 := by
      intro h0; have := rank_lt_of_det_eq_zero _ h0; omega
    have hform := corank_two B _ r1 s1 r2 s2 rfl hdet' (hF1 (by omega))
    set B' := B + cell (r1, s1) 1 + cell (r2, s2) 1
    set G := B'⁻¹
    let pa : Fin p → K := fun i => G s1 (P i).1
    let qa : Fin p → K := fun i => G s2 (P i).1
    let hb : Fin p → K := fun i => G (P i).2 r1
    let kb : Fin p → K := fun i => G (P i).2 r2
    let pc : Fin q → K := fun j => G s1 (Q j).1
    let qc : Fin q → K := fun j => G s2 (Q j).1
    let hd : Fin q → K := fun j => G (Q j).2 r1
    let kd : Fin q → K := fun j => G (Q j).2 r2
    have hDe : D = vecMulVec (fun i => B'.det * u i * pa i * hb i) (fun j => v j * qc j * kd j)
        + vecMulVec (fun i => - (B'.det * u i * pa i * kb i)) (fun j => v j * qc j * hd j)
        + vecMulVec (fun i => - (B'.det * u i * qa i * hb i)) (fun j => v j * pc j * kd j)
        + vecMulVec (fun i => B'.det * u i * qa i * kb i) (fun j => v j * pc j * hd j) := by
      ext i j
      have e := hform (P i).1 (P i).2 (Q j).1 (Q j).2 (u i) (v j)
      simp only [Prod.mk.eta] at e
      rw [hD, e]
      simp only [Matrix.add_apply, vecMulVec_apply, pa, qa, hb, kb, pc, qc, hd, kd]
      ring
    rw [hDe]
    refine le_trans (rank_add_le' _ _) ?_
    have := rank_add_le' (vecMulVec (fun i => B'.det * u i * pa i * hb i) (fun j => v j * qc j * kd j)
        + vecMulVec (fun i => - (B'.det * u i * pa i * kb i)) (fun j => v j * qc j * hd j))
        (vecMulVec (fun i => - (B'.det * u i * qa i * hb i)) (fun j => v j * pc j * kd j))
    have := rank_add_le' (vecMulVec (fun i => B'.det * u i * pa i * hb i) (fun j => v j * qc j * kd j))
        (vecMulVec (fun i => - (B'.det * u i * pa i * kb i)) (fun j => v j * qc j * hd j))
    have := rank_vecMulVec_le (fun i => B'.det * u i * pa i * hb i) (fun j => v j * qc j * kd j)
    have := rank_vecMulVec_le (fun i => - (B'.det * u i * pa i * kb i)) (fun j => v j * qc j * hd j)
    have := rank_vecMulVec_le (fun i => - (B'.det * u i * qa i * hb i)) (fun j => v j * pc j * kd j)
    have := rank_vecMulVec_le (fun i => B'.det * u i * qa i * kb i) (fun j => v j * pc j * hd j)
    omega
  · obtain ⟨r, s, h1⟩ := rank_lt_add_cell B (by omega)
    have h2' := rank_le_n (B + cell (r, s) 1)
    have hdet' : (B + cell (r, s) 1).det ≠ 0 := by
      intro h0; have := rank_lt_of_det_eq_zero _ h0; omega
    have hc := corank_one B _ r s rfl hdet' hdet
    set B' := B + cell (r, s) 1 with hB'
    set G := B'⁻¹
    have hBG : B' * G = 1 := Matrix.mul_nonsing_inv B' (isUnit_iff_ne_zero.2 hdet')
    have hB0 : ∀ (x y : Fin n), (B + cell (x, y) (0 : K)).det = 0 := by
      intro x y; rw [cell_zero, add_zero]; exact hdet
    have hu' : ∀ i, u i * G s (P i).1 * G (P i).2 r = 0 := fun i =>
      (hc (P i).1 (P i).2 (P i).1 (P i).2 (u i) 0 (hu i) (hB0 _ _)).2.1
    have hv' : ∀ j, v j * G s (Q j).1 * G (Q j).2 r = 0 := fun j =>
      (hc (Q j).1 (Q j).2 (Q j).1 (Q j).2 0 (v j) (hB0 _ _) (hv j)).2.2.1
    have hDf : ∀ i j, D i j = - B'.det * u i * v j * (G s (P i).1 * G (Q j).2 r * G (P i).2 (Q j).1
        + G s (Q j).1 * G (P i).2 r * G (Q j).2 (P i).1) := by
      intro i j
      have e := (hc _ _ _ _ (u i) (v j) (hu i) (hv j)).2.2.2
      simp only [Prod.mk.eta] at e
      rw [hD, e]
    classical
    let X : Finset (Fin p) := Finset.univ.filter (fun i => G (P i).2 r ≠ 0)
    let Y : Finset (Fin q) := Finset.univ.filter (fun j => G s (Q j).1 ≠ 0)
    have hX : ∀ i, i ∈ X ↔ G (P i).2 r ≠ 0 := fun i => by simp [X]
    have hY : ∀ j, j ∈ Y ↔ G s (Q j).1 ≠ 0 := fun j => by simp [Y]
    let α1 : Fin p → K := fun i => if i ∈ X then - B'.det * u i * G (P i).2 r else 0
    let β1 : Fin q → K := fun j => if j ∈ Y then G s (Q j).1 * v j else 0
    let α2 : Fin p → K := fun i => if i ∈ X then 0 else - B'.det * u i * G s (P i).1
    let β2 : Fin q → K := fun j => if j ∈ Y then 0 else G (Q j).2 r * v j
    let D1 : Matrix (Fin p) (Fin q) K := Matrix.of fun i j => α1 i * G (Q j).2 (P i).1 * β1 j
    let D2 : Matrix (Fin p) (Fin q) K := Matrix.of fun i j => α2 i * G (P i).2 (Q j).1 * β2 j
    have hsplit : ∀ i j, D i j = D1 i j + D2 i j := by
      intro i j
      rw [hDf]
      simp only [D1, D2, α1, β1, α2, β2, Matrix.of_apply]
      by_cases hi : i ∈ X <;> by_cases hj : j ∈ Y
      · rw [if_pos hi, if_pos hj, if_pos hi, if_pos hj]
        have h0 : u i * G s (P i).1 = 0 := by
          rcases mul_eq_zero.1 (hu' i) with h | h
          · exact h
          · exact absurd h ((hX i).1 hi)
        linear_combination (- B'.det * v j * G (Q j).2 r * G (P i).2 (Q j).1) * h0
      · rw [if_pos hi, if_neg hj, if_pos hi, if_neg hj]
        have h0 : u i * G s (P i).1 = 0 := by
          rcases mul_eq_zero.1 (hu' i) with h | h
          · exact h
          · exact absurd h ((hX i).1 hi)
        have h1 : G s (Q j).1 = 0 := by
          by_contra h; exact hj ((hY j).2 h)
        linear_combination (- B'.det * v j * G (Q j).2 r * G (P i).2 (Q j).1) * h0
          + (- B'.det * u i * v j * G (P i).2 r * G (Q j).2 (P i).1) * h1
      · rw [if_neg hi, if_pos hj, if_neg hi, if_pos hj]
        have h0 : v j * G (Q j).2 r = 0 := by
          have := hv' j
          rcases mul_eq_zero.1 this with h | h
          · rcases mul_eq_zero.1 h with h | h
            · rw [h, zero_mul]
            · exact absurd h ((hY j).1 hj)
          · rw [h, mul_zero]
        have h1 : G (P i).2 r = 0 := by
          by_contra h; exact hi ((hX i).2 h)
        linear_combination (- B'.det * u i * G s (P i).1 * G (P i).2 (Q j).1) * h0
          + (- B'.det * u i * v j * G s (Q j).1 * G (Q j).2 (P i).1) * h1
      · rw [if_neg hi, if_neg hj, if_neg hi, if_neg hj]
        have h1 : G (P i).2 r = 0 := by
          by_contra h; exact hi ((hX i).2 h)
        linear_combination (- B'.det * u i * v j * G s (Q j).1 * G (Q j).2 (P i).1) * h1
    have hD1z : ∀ i j, i ∉ X ∨ j ∉ Y → D1 i j = 0 := by
      intro i j h
      rcases h with h | h
      · simp [D1, α1, h]
      · simp [D1, β1, h]
    have hD2z : ∀ i j, i ∈ X ∨ j ∈ Y → D2 i j = 0 := by
      intro i j h
      rcases h with h | h
      · simp [D2, α2, h]
      · simp [D2, β2, h]

    have hD1r : D1.rank ≤ (G.submatrix (fun j => (Q j).2) (fun i => (P i).1)).rank := by
      have e : D1 = diagonal α1 * (G.submatrix (fun j => (Q j).2) (fun i => (P i).1))ᵀ *
          diagonal β1 := by
        ext i j; simp [D1, diagonal_mul, mul_diagonal]
      rw [e]
      refine le_trans (rank_mul_le_left _ _) (le_trans (rank_mul_le_right _ _) ?_)
      rw [rank_transpose]
    have hD2r : D2.rank ≤ (G.submatrix (fun i => (P i).2) (fun j => (Q j).1)).rank := by
      have e : D2 = diagonal α2 * (G.submatrix (fun i => (P i).2) (fun j => (Q j).1)) *
          diagonal β2 := by
        ext i j; simp [D2, diagonal_mul, mul_diagonal]
      rw [e]
      exact le_trans (rank_mul_le_left _ _) (rank_mul_le_right _ _)

    have hPm : ∀ i, (P i).1 ∈ A ∧ ((P i).2 ∈ C ∨ (P i).2 ∈ S) := fun i => by
      have := hP i
      simp only [L, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_union] at this
      exact this
    have hQm : ∀ j, (Q j).1 ∉ A ∧ ((Q j).2 ∈ J ∨ (Q j).2 ∈ S) := fun j => by
      have := hQ j
      simp only [R, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_sdiff,
        Finset.mem_univ, true_and, Finset.mem_union] at this
      exact this
    have hSm : ∀ x, x ∈ S ↔ x ∉ C ∧ x ∉ J := fun x => by simp [S]
    let Z1 : Finset (Fin n) := (Finset.univ \ A).filter (fun t => ¬ (t = r ∧ s ∈ C))
    let Z2 : Finset (Fin n) := A.filter (fun t => ¬ (t = r ∧ s ∈ J))
    have hB'e : ∀ t x, B' t x = B t x + cell (r, s) 1 t x := fun t x => rfl
    have hz1 : ∀ t ∈ Z1, ∀ x, x ∉ J ∪ S → B' t x = 0 := by
      intro t ht x hx
      simp only [Z1, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at ht
      have hxJ : x ∉ J := fun h => hx (Finset.mem_union.2 (Or.inl h))
      have hxS : x ∉ S := fun h => hx (Finset.mem_union.2 (Or.inr h))
      have hxC : x ∈ C := by
        by_contra h; exact hxS ((hSm x).2 ⟨h, hxJ⟩)
      have hb0 : B t x = 0 := by
        apply hB t x
        intro hm
        simp only [L, R, Finset.product_eq_sprod, Finset.mem_union, Finset.mem_product,
          Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
        rcases hm with h | h
        · exact ht.1 h.1
        · rcases h.2 with h' | h'
          · exact hxJ h'
          · exact hxS h'
      rw [hB'e, hb0, zero_add]; simp only [cell]; rw [if_neg]
      rintro he; simp only [Prod.mk.injEq] at he; exact ht.2 ⟨he.1, he.2 ▸ hxC⟩
    have hz2 : ∀ t ∈ Z2, ∀ x, x ∉ C ∪ S → B' t x = 0 := by
      intro t ht x hx
      simp only [Z2, Finset.mem_filter] at ht
      have hxC : x ∉ C := fun h => hx (Finset.mem_union.2 (Or.inl h))
      have hxS : x ∉ S := fun h => hx (Finset.mem_union.2 (Or.inr h))
      have hxJ : x ∈ J := by
        by_contra h; exact hxS ((hSm x).2 ⟨hxC, h⟩)
      have hb0 : B t x = 0 := by
        apply hB t x
        intro hm
        simp only [L, R, Finset.product_eq_sprod, Finset.mem_union, Finset.mem_product,
          Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
        rcases hm with h | h
        · rcases h.2 with h' | h'
          · exact hxC h'
          · exact hxS h'
        · exact h.1 ht.1
      rw [hB'e, hb0, zero_add]; simp only [cell]; rw [if_neg]
      rintro he; simp only [Prod.mk.injEq] at he; exact ht.2 ⟨he.1, he.2 ▸ hxJ⟩
    have hb1 := block_rank B' G hBG Z1 (J ∪ S) hz1 (fun i => (P i).1)
      (fun i h => by
        simp only [Z1, Finset.mem_filter, Finset.mem_sdiff] at h; exact h.1.2 (hPm i).1)
      (fun j => (Q j).2) (fun j => Finset.mem_union.2 (hQm j).2)
    have hb2 := block_rank B' G hBG Z2 (C ∪ S) hz2 (fun j => (Q j).1)
      (fun j h => by simp only [Z2, Finset.mem_filter] at h; exact (hQm j).1 h.1)
      (fun i => (P i).2) (fun i => Finset.mem_union.2 (hPm i).2)

    have hSc : S.card + C.card + J.card = n := card_compl_union _ C J hCJ
    have hJS : (J ∪ S).card = J.card + S.card := by
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]; intro x hx hs; exact ((hSm x).1 hs).2 hx
    have hCS : (C ∪ S).card = C.card + S.card := by
      apply Finset.card_union_of_disjoint
      rw [Finset.disjoint_left]; intro x hx hs; exact ((hSm x).1 hs).1 hx
    have hAc : (Finset.univ \ A).card + A.card = n := by
      have := Finset.card_le_univ A
      rw [Finset.card_univ_sdiff]; simp only [Fintype.card_fin] at this ⊢; omega
    have hZ1 : (Finset.univ \ A).card ≤ Z1.card + 1 := by
      have : (Finset.univ \ A).erase r ⊆ Z1 := by
        intro t ht
        simp only [Finset.mem_erase] at ht
        simp only [Z1, Finset.mem_filter]; exact ⟨ht.2, fun h => ht.1 h.1⟩
      have := Finset.card_le_card this
      have := Finset.pred_card_le_card_erase (s := Finset.univ \ A) (a := r)
      omega
    have hZ2 : A.card ≤ Z2.card + 1 := by
      have : A.erase r ⊆ Z2 := by
        intro t ht
        simp only [Finset.mem_erase] at ht
        simp only [Z2, Finset.mem_filter]; exact ⟨ht.2, fun h => ht.1 h.1⟩
      have := Finset.card_le_card this
      have := Finset.pred_card_le_card_erase (s := A) (a := r)
      omega
    have hZ12 : n ≤ Z1.card + Z2.card + 1 := by
      have hdis : Disjoint Z1 Z2 := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Z1, Z2, Finset.mem_filter, Finset.mem_sdiff] at h1 h2; exact h1.1.2 h2.1
      have hsub : (Finset.univ : Finset (Fin n)).erase r ⊆ Z1 ∪ Z2 := by
        intro t ht
        simp only [Finset.mem_erase] at ht
        simp only [Z1, Z2, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        by_cases htA : t ∈ A
        · exact Or.inr ⟨htA, fun h => ht.1 h.1⟩
        · exact Or.inl ⟨htA, fun h => ht.1 h.1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin] at this
      omega
    have hk : k = A.card - C.card := rfl
    have key2 : ∀ {ι κ : Type} [Fintype κ] (f : ι → Fin p) (g : κ → Fin q),
        (∀ x, f x ∉ X) → (D.submatrix f g).rank ≤ D2.rank := by
      intro ι κ _ f g hf
      have e : D.submatrix f g = D2.submatrix f g := by
        ext x y; simp only [Matrix.submatrix_apply]
        rw [hsplit, hD1z _ _ (Or.inl (hf x)), zero_add]
      rw [e]; exact rank_submatrix_le _ _ _
    have key1 : ∀ {ι κ : Type} [Fintype κ] (f : ι → Fin p) (g : κ → Fin q),
        (∀ x, f x ∈ X) → (D.submatrix f g).rank ≤ D1.rank := by
      intro ι κ _ f g hf
      have e : D.submatrix f g = D1.submatrix f g := by
        ext x y; simp only [Matrix.submatrix_apply]
        rw [hsplit, hD2z _ _ (Or.inl (hf x)), add_zero]
      rw [e]; exact rank_submatrix_le _ _ _
    refine ⟨?_, Finset.univ \ X, Finset.univ \ Y, ?_, ?_, ?_⟩
    · have hDs : D = D1 + D2 := by ext i j; rw [hsplit, Matrix.add_apply]
      rw [hDs]
      refine le_trans (rank_add_le' _ _) ?_
      omega
    · intro i j hne
      rw [hsplit] at hne
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [not_iff_not]
      constructor
      · intro hi
        by_contra hj
        apply hne
        rw [hD1z i j (Or.inr hj), hD2z i j (Or.inl hi), add_zero]
      · intro hj
        by_contra hi
        apply hne
        rw [hD1z i j (Or.inl hi), hD2z i j (Or.inr hj), add_zero]
    · refine le_trans (key2 _ _ (fun x => (Finset.mem_sdiff.1 x.2).2)) (le_trans hD2r ?_)
      omega
    · refine le_trans (key1 _ _ (fun x => ?_)) (le_trans hD1r ?_)
      · have := x.2; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at this
        exact this
      · omega
