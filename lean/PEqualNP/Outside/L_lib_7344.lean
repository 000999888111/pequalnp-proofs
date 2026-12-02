import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7344

lemma sum_ite_eq_one {n : ℕ} (a : Fin n) :
    (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => if j = a then (1 : ZMod 2) else 0) = 1 := by
  simp

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma part1 (n m : ℕ) (hn : 0 < n) (idx : Fin m → Fin 5 → Fin n) (y : Fin m → ZMod 2) :
    let Mobs (c : Fin m) (j : Fin n) : ZMod 2 :=
      (if j = idx c 0 then (1 : ZMod 2) else 0) +
      (if j = idx c 1 then (1 : ZMod 2) else 0) +
      (if j = idx c 2 then (1 : ZMod 2) else 0) +
      (if j = idx c 4 then (1 : ZMod 2) else 0)
    let Jsym (c : Fin m) (j : Fin n) : ZMod 2 :=
      Mobs c j + (if j = idx c 3 then (1 : ZMod 2) else 0)
    let augM : Matrix (Fin m) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of (fun c k => if h : k.val < n then Mobs c ⟨k.val, h⟩ else y c)
    (∀ c : Fin m, (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => Mobs c j) = (0 : ZMod 2)) ∧
    (∀ R : Matrix (Fin (n + 1)) (Fin m) (ZMod 2), Matrix.det (R * augM) = (0 : ZMod 2)) ∧
    (∀ c : Fin m, (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => Jsym c j) = (1 : ZMod 2)) := by
  intro Mobs Jsym augM
  have hMobs : ∀ c : Fin m, (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => Mobs c j) = 0 := by
    intro c
    simp only [Mobs, Finset.sum_add_distrib, sum_ite_eq_one]
    decide
  refine ⟨hMobs, ?_, ?_⟩
  · intro R
    let v : Fin (n + 1) → ZMod 2 := fun k => if k.val < n then 1 else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have h00 : v ⟨0, by omega⟩ = 0 := congrFun h0 ⟨0, by omega⟩
      simp [v, hn] at h00
    have hmul : (R * augM).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have haug : augM.mulVec v = 0 := by
        ext c
        simp only [Matrix.mulVec, dotProduct, augM, Matrix.of_apply, v, Pi.zero_apply]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.is_lt, dite_true, ite_true, mul_one, Fin.val_last,
          lt_self_iff_false, dite_false, ite_false, mul_zero, add_zero]
        exact hMobs c
      rw [haug, Matrix.mulVec_zero]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  · intro c
    simp only [Jsym, Finset.sum_add_distrib, hMobs c, sum_ite_eq_one, zero_add]

def mkIdx (n : ℕ) (hn : 6 ≤ n) (c : Fin (n + 1)) (i : Fin 5) : Fin n :=
  if c.val < 6 then
    ⟨if i.val < c.val then i.val else i.val + 1, by split_ifs <;> omega⟩
  else if hc : c.val < n then
    if i.val < 4 then ⟨i.val, by omega⟩ else ⟨c.val, hc⟩
  else
    ⟨i.val, by omega⟩

lemma mkIdx_injective (n : ℕ) (hn : 6 ≤ n) (c : Fin (n + 1)) :
    Function.Injective (mkIdx n hn c) := by
  intro i j hij
  have hval : (mkIdx n hn c i).val = (mkIdx n hn c j).val := congrArg Fin.val hij
  by_cases h1 : c.val < 6
  · simp only [mkIdx, h1, ↓reduceIte] at hval
    ext
    split_ifs at hval <;> omega
  · by_cases h2 : c.val < n
    · simp only [mkIdx, h1, h2, ↓reduceIte, ↓reduceDIte] at hval
      ext
      split_ifs at hval <;> simp at hval <;> omega
    · simp only [mkIdx, h1, h2, ↓reduceIte, ↓reduceDIte] at hval
      ext
      exact hval

lemma part2 (n : ℕ) (hn : 6 ≤ n) :
    ∃ (idx : Fin (n + 1) → Fin 5 → Fin n) (y : Fin (n + 1) → ZMod 2),
      let Jsym (c : Fin (n + 1)) (j : Fin n) : ZMod 2 :=
        (if j = idx c 0 then (1 : ZMod 2) else 0) +
        (if j = idx c 1 then (1 : ZMod 2) else 0) +
        (if j = idx c 2 then (1 : ZMod 2) else 0) +
        (if j = idx c 3 then (1 : ZMod 2) else 0) +
        (if j = idx c 4 then (1 : ZMod 2) else 0)
      let augJ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
        Matrix.of (fun c k => if h : k.val < n then Jsym c ⟨k.val, h⟩ else y c)
      (∀ c : Fin (n + 1), Function.Injective (idx c)) ∧
      Matrix.det augJ = (1 : ZMod 2) := by
  refine ⟨mkIdx n hn, fun c => if c.val = n then 1 else 0, ?_, ?_⟩
  · exact mkIdx_injective n hn
  · let Jsym (c : Fin (n + 1)) (j : Fin n) : ZMod 2 :=
      (if j = mkIdx n hn c 0 then (1 : ZMod 2) else 0) +
      (if j = mkIdx n hn c 1 then (1 : ZMod 2) else 0) +
      (if j = mkIdx n hn c 2 then (1 : ZMod 2) else 0) +
      (if j = mkIdx n hn c 3 then (1 : ZMod 2) else 0) +
      (if j = mkIdx n hn c 4 then (1 : ZMod 2) else 0)
    let augJ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
      Matrix.of (fun c k => if h : k.val < n then Jsym c ⟨k.val, h⟩ else if c.val = n then 1 else 0)
    change Matrix.det augJ = (1 : ZMod 2)
    refine zmod2_eq_one_of_ne_zero ?_
    intro hdet
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow : ∀ c : Fin (n + 1),
        v ⟨(mkIdx n hn c 0).val, by omega⟩ +
        v ⟨(mkIdx n hn c 1).val, by omega⟩ +
        v ⟨(mkIdx n hn c 2).val, by omega⟩ +
        v ⟨(mkIdx n hn c 3).val, by omega⟩ +
        v ⟨(mkIdx n hn c 4).val, by omega⟩ +
        (if c.val = n then 1 else 0) * v ⟨n, by omega⟩ = 0 := by
      intro c
      have hvc : (augJ.mulVec v) c = 0 := congrFun hv c
      simp only [Matrix.mulVec, dotProduct, augJ, Matrix.of_apply] at hvc
      rw [Fin.sum_univ_castSucc] at hvc
      simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.val_last, lt_self_iff_false,
        dite_false] at hvc
      have hsum : ∀ a : Fin n,
          (Finset.univ : Finset (Fin n)).sum
            (fun j : Fin n => (if j = a then (1 : ZMod 2) else 0) * v j.castSucc) =
          v ⟨a.val, by omega⟩ := by
        intro a
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rfl
      simp only [Jsym, add_mul, Finset.sum_add_distrib, hsum] at hvc
      exact hvc
    have hlt6 : ∀ k : Fin 6, v ⟨k.val, by omega⟩ = 0 := by
      let S : ZMod 2 :=
        v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ +
        v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩
      have h0 := hrow ⟨0, by omega⟩
      have h1 := hrow ⟨1, by omega⟩
      have h2 := hrow ⟨2, by omega⟩
      have h3 := hrow ⟨3, by omega⟩
      have h4 := hrow ⟨4, by omega⟩
      have h5 := hrow ⟨5, by omega⟩
      have hc0 : v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩ = 0 := by
        simpa [mkIdx, show (0 : ℕ) ≠ n by omega] using h0
      have hc1 : v ⟨0, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩ = 0 := by
        simpa [mkIdx, show (1 : ℕ) ≠ n by omega] using h1
      have hc2 : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩ = 0 := by
        simpa [mkIdx, show (2 : ℕ) ≠ n by omega] using h2
      have hc3 : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩ = 0 := by
        simpa [mkIdx, show (3 : ℕ) ≠ n by omega] using h3
      have hc4 : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨5, by omega⟩ = 0 := by
        simpa [mkIdx, show (4 : ℕ) ≠ n by omega] using h4
      have hc5 : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ = 0 := by
        simpa [mkIdx, show (5 : ℕ) ≠ n by omega] using h5
      have hS : S = 0 := by
        have hadd :
            (v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩) = 0 := by
          rw [hc0, hc1, hc2, hc3, hc4, hc5]
          decide
        have hS_eq : S =
            (v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨4, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨5, by omega⟩) +
            (v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + v ⟨2, by omega⟩ + v ⟨3, by omega⟩ + v ⟨4, by omega⟩) := by
          dsimp only [S]
          have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
              x0 + x1 + x2 + x3 + x4 + x5 =
              (x1 + x2 + x3 + x4 + x5) + (x0 + x2 + x3 + x4 + x5) +
              (x0 + x1 + x3 + x4 + x5) + (x0 + x1 + x2 + x4 + x5) +
              (x0 + x1 + x2 + x3 + x5) + (x0 + x1 + x2 + x3 + x4) := by
            decide
          exact this _ _ _ _ _ _
        rw [hS_eq, hadd]
      intro k
      fin_cases k
      · dsimp only [S] at hS
        have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
            x0 + x1 + x2 + x3 + x4 + x5 = 0 → x1 + x2 + x3 + x4 + x5 = 0 → x0 = 0 := by decide
        exact this _ _ _ _ _ _ hS hc0
      · dsimp only [S] at hS
        have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
            x0 + x1 + x2 + x3 + x4 + x5 = 0 → x0 + x2 + x3 + x4 + x5 = 0 → x1 = 0 := by decide
        exact this _ _ _ _ _ _ hS hc1
      · dsimp only [S] at hS
        have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
            x0 + x1 + x2 + x3 + x4 + x5 = 0 → x0 + x1 + x3 + x4 + x5 = 0 → x2 = 0 := by decide
        exact this _ _ _ _ _ _ hS hc2
      · dsimp only [S] at hS
        have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
            x0 + x1 + x2 + x3 + x4 + x5 = 0 → x0 + x1 + x2 + x4 + x5 = 0 → x3 = 0 := by decide
        exact this _ _ _ _ _ _ hS hc3
      · dsimp only [S] at hS
        have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
            x0 + x1 + x2 + x3 + x4 + x5 = 0 → x0 + x1 + x2 + x3 + x5 = 0 → x4 = 0 := by decide
        exact this _ _ _ _ _ _ hS hc4
      · dsimp only [S] at hS
        have : ∀ x0 x1 x2 x3 x4 x5 : ZMod 2,
            x0 + x1 + x2 + x3 + x4 + x5 = 0 → x0 + x1 + x2 + x3 + x4 = 0 → x5 = 0 := by decide
        exact this _ _ _ _ _ _ hS hc5
    have hv0 : v = 0 := by
      ext k
      simp only [Pi.zero_apply]
      by_cases hk6 : k.val < 6
      · exact hlt6 ⟨k.val, hk6⟩
      · by_cases hkn : k.val < n
        · have hr := hrow k
          have hne : k.val ≠ n := by omega
          simp only [mkIdx, hk6, ↓reduceIte, hkn, ↓reduceDIte, hne, zero_mul, add_zero] at hr
          have hv0 : v 0 = 0 := hlt6 0
          have hv1 : v ⟨1, by omega⟩ = 0 := hlt6 1
          have hv2 : v ⟨2, by omega⟩ = 0 := hlt6 2
          have hv3 : v ⟨3, by omega⟩ = 0 := hlt6 3
          simpa [hv0, hv1, hv2, hv3] using hr
        · have hkeq : k.val = n := by omega
          have hn6 : ¬ n < 6 := by omega
          have hr := hrow k
          simp only [mkIdx, hkeq, hn6, lt_self_iff_false, ↓reduceIte, ↓reduceDIte, one_mul] at hr
          have hv0 : v 0 = 0 := hlt6 0
          have hv1 : v ⟨1, by omega⟩ = 0 := hlt6 1
          have hv2 : v ⟨2, by omega⟩ = 0 := hlt6 2
          have hv3 : v ⟨3, by omega⟩ = 0 := hlt6 3
          have hv4 : v ⟨4, by omega⟩ = 0 := hlt6 4
          have hkeq' : (⟨n, by omega⟩ : Fin (n + 1)) = k := by ext; exact hkeq.symm
          rw [hkeq'] at hr
          simpa [hv0, hv1, hv2, hv3, hv4] using hr
    exact hv_ne hv0

end PEqualNP.Outside.L_lib_7344

theorem PEqualNP.Outside.L_lib_7344 :
    (∀ (n m : ℕ), 0 < n → ∀ (idx : Fin m → Fin 5 → Fin n) (y : Fin m → ZMod 2),
      let Mobs (c : Fin m) (j : Fin n) : ZMod 2 :=
        (if j = idx c 0 then (1 : ZMod 2) else 0) +
        (if j = idx c 1 then (1 : ZMod 2) else 0) +
        (if j = idx c 2 then (1 : ZMod 2) else 0) +
        (if j = idx c 4 then (1 : ZMod 2) else 0)
      let Jsym (c : Fin m) (j : Fin n) : ZMod 2 :=
        Mobs c j + (if j = idx c 3 then (1 : ZMod 2) else 0)
      let augM : Matrix (Fin m) (Fin (n + 1)) (ZMod 2) :=
        Matrix.of (fun c k => if h : k.val < n then Mobs c ⟨k.val, h⟩ else y c)
      (∀ c : Fin m, (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => Mobs c j) = (0 : ZMod 2)) ∧
      (∀ R : Matrix (Fin (n + 1)) (Fin m) (ZMod 2), Matrix.det (R * augM) = (0 : ZMod 2)) ∧
      (∀ c : Fin m, (Finset.univ : Finset (Fin n)).sum (fun j : Fin n => Jsym c j) = (1 : ZMod 2))) ∧
    (∀ (n : ℕ), 6 ≤ n →
      ∃ (idx : Fin (n + 1) → Fin 5 → Fin n) (y : Fin (n + 1) → ZMod 2),
        let Jsym (c : Fin (n + 1)) (j : Fin n) : ZMod 2 :=
          (if j = idx c 0 then (1 : ZMod 2) else 0) +
          (if j = idx c 1 then (1 : ZMod 2) else 0) +
          (if j = idx c 2 then (1 : ZMod 2) else 0) +
          (if j = idx c 3 then (1 : ZMod 2) else 0) +
          (if j = idx c 4 then (1 : ZMod 2) else 0)
        let augJ : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2) :=
          Matrix.of (fun c k => if h : k.val < n then Jsym c ⟨k.val, h⟩ else y c)
        (∀ c : Fin (n + 1), Function.Injective (idx c)) ∧
        Matrix.det augJ = (1 : ZMod 2)) :=
  ⟨PEqualNP.Outside.L_lib_7344.part1, PEqualNP.Outside.L_lib_7344.part2⟩
