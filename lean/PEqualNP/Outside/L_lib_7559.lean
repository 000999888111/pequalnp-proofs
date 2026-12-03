import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7559_aux

def xFun (c : ZMod 3) : ℤ := if c = 0 then (2 : ℤ) else (-1 : ℤ)

def yFun (c : ZMod 3) : ℤ :=
  if c = 0 then (0 : ℤ) else if c = 1 then (1 : ℤ) else (-1 : ℤ)

def rotReFun (w : ZMod 3) (a b : ℤ) : ℤ :=
  if w = 0 then 2 * a else if w = 1 then -a - 3 * b else -a + 3 * b

def rotImFun (w : ZMod 3) (a b : ℤ) : ℤ :=
  if w = 0 then 2 * b else if w = 1 then a - b else -a - b

def sgnFun (d : ZMod 3) : ℤ :=
  (if d = 1 then (1 : ℤ) else 0) - (if d = 2 then (1 : ℤ) else 0)

lemma norm_eq (c : ZMod 3) : (xFun c) ^ 2 + 3 * (yFun c) ^ 2 = 4 := by
  fin_cases c <;> decide

lemma adj_eq (c1 c2 w : ZMod 3) (h : c2 - c1 + w ≠ 0) :
    xFun c1 * rotReFun w (xFun c2) (yFun c2) +
    3 * yFun c1 * rotImFun w (xFun c2) (yFun c2) = -4 := by
  revert h
  fin_cases c1 <;> fin_cases c2 <;> fin_cases w <;> decide

lemma opRe_eq (c1 c2 w : ZMod 3) (h : c2 - c1 + w ≠ 0) :
    rotReFun w (xFun c2) (yFun c2) + xFun c1 = sgnFun (c2 - c1 + w) * (-3 * yFun c1) := by
  revert h
  fin_cases c1 <;> fin_cases c2 <;> fin_cases w <;> decide

lemma opIm_eq (c1 c2 w : ZMod 3) (h : c2 - c1 + w ≠ 0) :
    rotImFun w (xFun c2) (yFun c2) + yFun c1 = sgnFun (c2 - c1 + w) * xFun c1 := by
  revert h
  fin_cases c1 <;> fin_cases c2 <;> fin_cases w <;> decide

lemma sum_sgn_eq {n : ℕ} (S : Finset (Fin n)) (d : Fin n → ZMod 3) :
    S.sum (fun v => sgnFun (d v)) =
    ((S.filter (fun v => d v = 1)).card : ℤ) - ((S.filter (fun v => d v = 2)).card : ℤ) := by
  simp only [sgnFun, Finset.sum_sub_distrib, Finset.sum_boole]

lemma core_identities (n : ℕ) (N : Fin n → Finset (Fin n)) (volt : Fin n → Fin n → ZMod 3)
    (f : Fin n → ZMod 3) (r : ℤ)
    (hcol : ∀ u v, v ∈ N u → f v - f u + volt u v ≠ 0) :
    let degSum : ℤ := (Finset.univ : Finset (Fin n)).sum (fun u => ((N u).card : ℤ))
    let twAdj : ℤ := (Finset.univ : Finset (Fin n)).sum (fun u =>
      (N u).sum (fun v =>
        xFun (f u) * rotReFun (volt u v) (xFun (f v)) (yFun (f v)) +
        3 * yFun (f u) * rotImFun (volt u v) (xFun (f v)) (yFun (f v))))
    let twBH : ℤ := 2 * (Finset.univ : Finset (Fin n)).sum (fun u =>
      (r ^ 2 - 1 + ((N u).card : ℤ)) * ((xFun (f u)) ^ 2 + 3 * (yFun (f u)) ^ 2)) -
      r * twAdj
    let twEn : ℤ := (Finset.univ : Finset (Fin n)).sum (fun u =>
      ((N u).sum (fun v => rotReFun (volt u v) (xFun (f v)) (yFun (f v))) + ((N u).card : ℤ) * xFun (f u)) ^ 2 +
      3 * ((N u).sum (fun v => rotImFun (volt u v) (xFun (f v)) (yFun (f v))) + ((N u).card : ℤ) * yFun (f u)) ^ 2)
    let twImb : Fin n → ℤ := fun u =>
      (((N u).filter (fun v => f v - f u + volt u v = 1)).card : ℤ) -
      (((N u).filter (fun v => f v - f u + volt u v = 2)).card : ℤ)
    twAdj = -4 * degSum ∧
    twBH = 8 * (r ^ 2 - 1) * (n : ℤ) + 4 * (r + 2) * degSum ∧
    twEn = 12 * (Finset.univ : Finset (Fin n)).sum (fun u => (twImb u) ^ 2) := by
  intro degSum twAdj twBH twEn twImb
  have hAdj : twAdj = -4 * degSum := by
    dsimp only [twAdj, degSum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hinner : (N u).sum (fun v =>
        xFun (f u) * rotReFun (volt u v) (xFun (f v)) (yFun (f v)) +
        3 * yFun (f u) * rotImFun (volt u v) (xFun (f v)) (yFun (f v))) =
        (N u).sum (fun _ => (-4 : ℤ)) :=
      Finset.sum_congr rfl fun v hv => adj_eq (f u) (f v) (volt u v) (hcol u v hv)
    rw [hinner, Finset.sum_const, nsmul_eq_mul]
    ring
  have hBH : twBH = 8 * (r ^ 2 - 1) * (n : ℤ) + 4 * (r + 2) * degSum := by
    dsimp only [twBH]
    rw [hAdj]
    have hsum1 : (Finset.univ : Finset (Fin n)).sum (fun u =>
        (r ^ 2 - 1 + ((N u).card : ℤ)) * ((xFun (f u)) ^ 2 + 3 * (yFun (f u)) ^ 2)) =
        (Finset.univ : Finset (Fin n)).sum (fun u => 4 * (r ^ 2 - 1) + 4 * ((N u).card : ℤ)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [norm_eq (f u)]
      ring
    rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    dsimp only [degSum]
    ring
  have hEn : twEn = 12 * (Finset.univ : Finset (Fin n)).sum (fun u => (twImb u) ^ 2) := by
    dsimp only [twEn]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hRe : (N u).sum (fun v => rotReFun (volt u v) (xFun (f v)) (yFun (f v))) + ((N u).card : ℤ) * xFun (f u) =
        twImb u * (-3 * yFun (f u)) := by
      have hc : ((N u).card : ℤ) * xFun (f u) = (N u).sum (fun _ => xFun (f u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hc, ← Finset.sum_add_distrib]
      have h1 : (N u).sum (fun v => rotReFun (volt u v) (xFun (f v)) (yFun (f v)) + xFun (f u)) =
          (N u).sum (fun v => sgnFun (f v - f u + volt u v) * (-3 * yFun (f u))) :=
        Finset.sum_congr rfl fun v hv => opRe_eq (f u) (f v) (volt u v) (hcol u v hv)
      rw [h1, ← Finset.sum_mul, sum_sgn_eq]
    have hIm : (N u).sum (fun v => rotImFun (volt u v) (xFun (f v)) (yFun (f v))) + ((N u).card : ℤ) * yFun (f u) =
        twImb u * xFun (f u) := by
      have hc : ((N u).card : ℤ) * yFun (f u) = (N u).sum (fun _ => yFun (f u)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hc, ← Finset.sum_add_distrib]
      have h1 : (N u).sum (fun v => rotImFun (volt u v) (xFun (f v)) (yFun (f v)) + yFun (f u)) =
          (N u).sum (fun v => sgnFun (f v - f u + volt u v) * xFun (f u)) :=
        Finset.sum_congr rfl fun v hv => opIm_eq (f u) (f v) (volt u v) (hcol u v hv)
      rw [h1, ← Finset.sum_mul, sum_sgn_eq]
    rw [hRe, hIm]
    have hn := norm_eq (f u)
    linear_combination 3 * (twImb u) ^ 2 * hn
  exact ⟨hAdj, hBH, hEn⟩

end PEqualNP.Outside.L_lib_7559_aux

theorem PEqualNP.Outside.L_lib_7559 :
∀ (n : ℕ) (N : Fin n → Finset (Fin n)) (volt : Fin n → Fin n → ZMod 3)
  (f g : Fin n → ZMod 3) (r : ℤ),
  (∀ v, v ∉ N v) →
  (∀ u v, v ∈ N u ↔ u ∈ N v) →
  (∀ u v, v ∈ N u → volt v u = -volt u v) →
  (∀ u v, v ∈ N u → f v - f u + volt u v ≠ 0) →
  let x : ZMod 3 → ℤ := fun c => if c = 0 then (2 : ℤ) else (-1 : ℤ);
  let y : ZMod 3 → ℤ := fun c =>
    if c = 0 then (0 : ℤ) else if c = 1 then (1 : ℤ) else (-1 : ℤ);
  let rotRe : ZMod 3 → ℤ → ℤ → ℤ := fun w a b =>
    if w = 0 then 2 * a else if w = 1 then -a - 3 * b else -a + 3 * b;
  let rotIm : ZMod 3 → ℤ → ℤ → ℤ := fun w a b =>
    if w = 0 then 2 * b else if w = 1 then a - b else -a - b;
  let twAdjQuad : (Fin n → Fin n → ZMod 3) → (Fin n → ZMod 3) → ℤ := fun vol col =>
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      (N u).sum (fun v =>
        x (col u) * rotRe (vol u v) (x (col v)) (y (col v)) +
        3 * y (col u) * rotIm (vol u v) (x (col v)) (y (col v))));
  let twBHQuad : (Fin n → Fin n → ZMod 3) → (Fin n → ZMod 3) → ℤ := fun vol col =>
    2 * (Finset.univ : Finset (Fin n)).sum (fun u =>
      (r ^ 2 - 1 + ((N u).card : ℤ)) * ((x (col u)) ^ 2 + 3 * (y (col u)) ^ 2)) -
    r * twAdjQuad vol col;
  let twOpRe : (Fin n → Fin n → ZMod 3) → (Fin n → ZMod 3) → Fin n → ℤ := fun vol col u =>
    (N u).sum (fun v => rotRe (vol u v) (x (col v)) (y (col v))) +
    ((N u).card : ℤ) * x (col u);
  let twOpIm : (Fin n → Fin n → ZMod 3) → (Fin n → ZMod 3) → Fin n → ℤ := fun vol col u =>
    (N u).sum (fun v => rotIm (vol u v) (x (col v)) (y (col v))) +
    ((N u).card : ℤ) * y (col u);
  let twEnergy : (Fin n → Fin n → ZMod 3) → (Fin n → ZMod 3) → ℤ := fun vol col =>
    (Finset.univ : Finset (Fin n)).sum (fun u =>
      (twOpRe vol col u) ^ 2 + 3 * (twOpIm vol col u) ^ 2);
  let twImb : Fin n → ℤ := fun u =>
    (((N u).filter (fun v => f v - f u + volt u v = 1)).card : ℤ) -
    (((N u).filter (fun v => f v - f u + volt u v = 2)).card : ℤ);
  let degSum : ℤ := (Finset.univ : Finset (Fin n)).sum (fun u => ((N u).card : ℤ));
  let voltG : Fin n → Fin n → ZMod 3 := fun u v => volt u v + g u - g v;
  let fG : Fin n → ZMod 3 := fun u => f u + g u;
  twAdjQuad volt f = -4 * degSum ∧
  twBHQuad volt f = 8 * (r ^ 2 - 1) * (n : ℤ) + 4 * (r + 2) * degSum ∧
  twEnergy volt f = 12 * (Finset.univ : Finset (Fin n)).sum (fun u => (twImb u) ^ 2) ∧
  twAdjQuad voltG fG = twAdjQuad volt f ∧
  twBHQuad voltG fG = twBHQuad volt f ∧
  twEnergy voltG fG = twEnergy volt f := by
  intro n N volt f g r _ _ _ hcol
  intro x y rotRe rotIm twAdjQuad twBHQuad twOpRe twOpIm twEnergy twImb degSum voltG fG
  have h1 := PEqualNP.Outside.L_lib_7559_aux.core_identities n N volt f r hcol
  have hshift : ∀ u v, fG v - fG u + voltG u v = f v - f u + volt u v := fun u v => by
    dsimp only [fG, voltG]; ring
  have hcolG : ∀ u v, v ∈ N u → fG v - fG u + voltG u v ≠ 0 := fun u v hv => by
    rw [hshift u v]; exact hcol u v hv
  have h2 := PEqualNP.Outside.L_lib_7559_aux.core_identities n N voltG fG r hcolG
  refine ⟨h1.1, h1.2.1, h1.2.2, ?_, ?_, ?_⟩
  · exact h2.1.trans h1.1.symm
  · exact h2.2.1.trans h1.2.1.symm
  · exact h2.2.2.trans ((congrArg (fun s => (12 : ℤ) * s) (Finset.sum_congr rfl fun u _ => by dsimp only; simp only [hshift])).trans h1.2.2.symm)
