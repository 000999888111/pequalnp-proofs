import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7549 :
∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (colour : Fin n → Fin 3) (r : ℚ) (α : Fin n → Fin n → ℚ),
  (∀ v, v ∉ N v) →
  (∀ v w, w ∈ N v ↔ v ∈ N w) →
  (∀ v w, w ∈ N v → colour w ≠ colour v) →
  1 < r →
  (∀ u v, α u v = α v u) →
  (∀ u v, v ∈ N u → -r < α u v ∧ α u v < r) →
  (Finset.univ : Finset (Fin n)).sum (fun u => (N u).sum (fun v => α u v)) =
    (Finset.univ : Finset (Fin n)).sum (fun u => ((N u).card : ℚ)) →
  let x : Fin n → ℚ := fun v => if colour v = 0 then (2 : ℚ) else (-1 : ℚ);
  let y : Fin n → ℚ := fun v =>
    if colour v = 0 then (0 : ℚ) else if colour v = 1 then (1 : ℚ) else (-1 : ℚ);
  let wbh : (Fin n → ℚ) → Fin n → ℚ := fun f u =>
    (1 + (N u).sum (fun v => (α u v) ^ 2 / (r ^ 2 - (α u v) ^ 2))) * f u +
    (N u).sum (fun v => (r * α u v / (r ^ 2 - (α u v) ^ 2)) * f v);
  let wQuad : ℚ := (Finset.univ : Finset (Fin n)).sum
    (fun u => x u * wbh x u + 3 * (y u * wbh y u));
  let degSum : ℚ := (Finset.univ : Finset (Fin n)).sum (fun u => ((N u).card : ℚ));
  let uQuad : ℚ := 4 * (n : ℚ) + 2 * degSum * ((2 - r) / (r ^ 2 - 1));
  wQuad - uQuad = r * (Finset.univ : Finset (Fin n)).sum (fun u =>
    (N u).sum (fun v => (α u v - 1) ^ 2 *
      (1 / ((r - 1) ^ 2 * (r - α u v)) + 3 / ((r + 1) ^ 2 * (r + α u v))))) ∧
  uQuad ≤ wQuad := by
  intro n N colour r α _ _ hc hr _ ha hm x y wbh wQuad degSum uQuad
  let B := (2-r)/(r^2-1)
  let L := r * (1/(r-1)^2 - 3/(r+1)^2)
  let D := fun a : ℚ => (a-1)^2 *
    (1 / ((r-1)^2 * (r-a)) + 3 / ((r+1)^2 * (r+a)))
  have hnorm (u : Fin n) : x u * x u + 3 * (y u * y u) = 4 := by
    unfold x y
    generalize colour u = i
    fin_cases i <;> norm_num
  have hdot (u v : Fin n) (h : v ∈ N u) :
      x u * x v + 3 * (y u * y v) = -2 := by
    have hn := hc u v h
    unfold x y
    generalize colour u = i at hn ⊢
    generalize colour v = j at hn ⊢
    fin_cases i <;> fin_cases j <;> norm_num at hn <;> norm_num
  have edge (a : ℚ) (h : -r < a ∧ a < r) :
      a^2/(r^2-a^2) * 4 + (r*a/(r^2-a^2)) * (-2) =
      2 * B + L * (a-1) + r * D a := by
    have h₁ : 0 < r-1 := by linarith
    have h₂ : 0 < r+1 := by linarith
    have h₃ : 0 < r-a := by linarith [h.2]
    have h₄ : 0 < r+a := by linarith [h.1]
    dsimp only [B,L,D]
    rw [show r^2-a^2=(r-a)*(r+a) by ring, show r^2-1=(r-1)*(r+1) by ring]
    field_simp
    ring
  have row (u : Fin n) :
      x u * wbh x u + 3 * (y u * wbh y u) =
        4 + (N u).sum (fun v => 2 * B + L * (α u v - 1) + r * D (α u v)) := by
    calc
      _ = (x u*x u + 3*(y u*y u)) + (N u).sum (fun v =>
           (α u v)^2/(r^2-(α u v)^2) * (x u*x u + 3*(y u*y u)) +
           r*α u v/(r^2-(α u v)^2) * (x u*x v + 3*(y u*y v))) := by
        dsimp only [wbh]
        simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
        simp only [sub_eq_add_neg]
        ring_nf
        ring_nf
      _ = _ := by
        rw [hnorm u]
        congr 1
        apply Finset.sum_congr rfl
        intro v hv
        rw [hdot u v hv]
        exact edge _ (ha u v hv)
  have hw : wQuad = 4 * (n : ℚ) + (2 * B * degSum +
      L * ((Finset.univ : Finset (Fin n)).sum (fun u => (N u).sum (fun v => α u v)) - degSum) +
      r * (Finset.univ : Finset (Fin n)).sum (fun u => (N u).sum (fun v => D (α u v)))) := by
    dsimp only [wQuad, degSum]
    simp only [row, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    ring
  have eqn : wQuad - uQuad =
      r * (Finset.univ : Finset (Fin n)).sum (fun u => (N u).sum (fun v => D (α u v))) := by
    rw [hw, hm]
    dsimp only [uQuad, B, degSum]
    ring
  refine ⟨eqn, sub_nonneg.mp ?_⟩
  rw [eqn]
  have hr0 : 0 < r := by linarith
  refine mul_nonneg hr0.le (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v hv => ?_)
  have h₁ : 0 < r-1 := by linarith
  have h₂ : 0 < r-α u v := by linarith [(ha u v hv).2]
  have h₃ : 0 < r+α u v := by linarith [(ha u v hv).1]
  dsimp only [D]
  positivity
