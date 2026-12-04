import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_lib_18531

theorem zmod3_cases (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

theorem nbr_sum (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3)
    (hp : ∀ v w : Fin n, adj v w = true → c v ≠ c w)
    (hk : ∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
      (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k)
    (v : Fin n) (f : Fin n → ℤ) (G : ZMod 3 → ℤ) (hf : ∀ z, f z = G (c z)) :
    (Finset.univ.filter (fun z : Fin n => adj v z = true)).sum f
      = (k : ℤ) * (G 0 + G 1 + G 2 - G (c v)) := by
  have hfib : ∀ a : ZMod 3,
      ((Finset.univ.filter (fun z : Fin n => adj v z = true)).filter (fun z => c z = a)).sum f
        = if a = c v then 0 else (k : ℤ) * G a := by
    intro a
    rw [Finset.filter_filter]
    have hcong : ∀ z ∈ Finset.univ.filter (fun z : Fin n => adj v z = true ∧ c z = a),
        f z = G a := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [hf z, hz.2]
    rw [Finset.sum_congr rfl hcong, Finset.sum_const, nsmul_eq_mul]
    split_ifs with ha
    · have hempty : Finset.univ.filter (fun z : Fin n => adj v z = true ∧ c z = a) = ∅ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hz hcz
        exact hp v z hz (by rw [hcz, ha])
      rw [hempty]; simp
    · rw [hk v a ha]
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun z : Fin n => adj v z = true)) c f]
  rw [Finset.sum_congr rfl (fun a _ => hfib a)]
  have h3 : ∀ F : ZMod 3 → ℤ, (Finset.univ : Finset (ZMod 3)).sum F = F 0 + F 1 + F 2 := by
    intro F; exact Fin.sum_univ_three F
  rw [h3]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  rcases zmod3_cases (c v) with h | h | h <;> rw [h] <;>
    simp only [h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring

theorem pair_sum {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (F : Fin n → Fin n → ℤ) :
    (Finset.univ.filter (fun p : Fin n × Fin n => P p.1 ∧ P p.2 ∧ p.1 ≠ p.2)).sum
        (fun p => F p.1 p.2)
      = (Finset.univ.filter P).sum (fun x => (Finset.univ.filter P).sum (fun y => F x y))
        - (Finset.univ.filter P).sum (fun x => F x x) := by
  have hoff : Finset.univ.filter (fun p : Fin n × Fin n => P p.1 ∧ P p.2 ∧ p.1 ≠ p.2)
      = (Finset.univ.filter P).offDiag := by
    ext p; simp [Finset.mem_offDiag]
  rw [hoff, eq_sub_iff_add_eq, ← Finset.sum_product']
  rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  rw [add_comm]
  congr 1
  have hd : (Finset.univ.filter P).diag = (Finset.univ.filter P).image (fun x => (x, x)) := by
    ext p
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_diag, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨a, h1, rfl, rfl⟩
    · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨hx, rfl⟩
  rw [hd, Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).1)]

end PEqualNP.Outside.L_lib_18531

theorem PEqualNP.Outside.L_lib_18531 : (let u1 : ZMod 3 → ℤ := fun a => if a = 0 then 2 else -1;
let u2 : ZMod 3 → ℤ := fun a => if a = 0 then 0 else if a = 1 then 1 else -1;
∀ (n k : ℕ) (adj : Fin n → Fin n → Bool) (c : Fin n → ZMod 3),
  (∀ v w : Fin n, adj v w = adj w v) →
  (∀ v w : Fin n, adj v w = true → c v ≠ c w) →
  (∀ (v : Fin n) (a : ZMod 3), a ≠ c v →
    (Finset.univ.filter (fun w : Fin n => adj v w = true ∧ c w = a)).card = k) →
  let S1 : Fin n → ℤ := fun w => (Finset.univ.filter (fun z : Fin n => adj w z = true)).sum (fun z => u1 (c z));
  let S2 : Fin n → ℤ := fun w => (Finset.univ.filter (fun z : Fin n => adj w z = true)).sum (fun z => u2 (c z));
  let ch1 : Fin n → ℤ := fun u =>
    (Finset.univ.filter (fun p : Fin n × Fin n => adj u p.1 = true ∧ adj u p.2 = true ∧ p.1 ≠ p.2)).sum
      (fun p => u1 (c p.1) * u1 (c p.2) - 3 * u2 (c p.1) * u2 (c p.2));
  let ch2 : Fin n → ℤ := fun u =>
    (Finset.univ.filter (fun p : Fin n × Fin n => adj u p.1 = true ∧ adj u p.2 = true ∧ p.1 ≠ p.2)).sum
      (fun p => u1 (c p.1) * u2 (c p.2) + u2 (c p.1) * u1 (c p.2));
  let L1 : Fin n → ℤ := fun u =>
    (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum
      (fun w => u1 (c w) * (S1 w - u1 (c u)) - 3 * u2 (c w) * (S2 w - u2 (c u)));
  let L2 : Fin n → ℤ := fun u =>
    (Finset.univ.filter (fun w : Fin n => adj u w = true)).sum
      (fun w => -u1 (c w) * (S2 w - u2 (c u)) - u2 (c w) * (S1 w - u1 (c u)));
  ∀ u : Fin n,
    L1 u = 2 * (k : ℤ) * ((k : ℤ) + 1) * u1 (c u) ∧
    L2 u = 2 * (k : ℤ) * ((k : ℤ) + 1) * u2 (c u) ∧
    ch1 u + 2 * L1 u = 6 * (k : ℤ) * ((k : ℤ) + 1) * u1 (c u) ∧
    -ch2 u + 2 * L2 u = 6 * (k : ℤ) * ((k : ℤ) + 1) * u2 (c u)) := by

  intro u1 u2 n k adj c _hsym hp hk S1 S2 ch1 ch2 L1 L2 u
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hS1 : ∀ w, S1 w = -(k : ℤ) * u1 (c w) := by
    intro w
    refine (PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk w _ u1 (fun z => rfl)).trans ?_
    rcases PEqualNP.Outside.L_lib_18531.zmod3_cases (c w) with h | h | h <;> rw [h] <;>
      simp only [u1, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring
  have hS2 : ∀ w, S2 w = -(k : ℤ) * u2 (c w) := by
    intro w
    refine (PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk w _ u2 (fun z => rfl)).trans ?_
    rcases PEqualNP.Outside.L_lib_18531.zmod3_cases (c w) with h | h | h <;> rw [h] <;>
      simp only [u2, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring
  have hL1 : L1 u = 2 * (k : ℤ) * ((k : ℤ) + 1) * u1 (c u) := by
    refine (PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
      (fun a => u1 a * (-(k : ℤ) * u1 a - u1 (c u)) - 3 * u2 a * (-(k : ℤ) * u2 a - u2 (c u)))
      (fun z => by simp only [hS1 z, hS2 z])).trans ?_
    rcases PEqualNP.Outside.L_lib_18531.zmod3_cases (c u) with h | h | h <;> rw [h] <;>
      simp only [u1, u2, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring
  have hL2 : L2 u = 2 * (k : ℤ) * ((k : ℤ) + 1) * u2 (c u) := by
    refine (PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
      (fun a => -u1 a * (-(k : ℤ) * u2 a - u2 (c u)) - u2 a * (-(k : ℤ) * u1 a - u1 (c u)))
      (fun z => by simp only [hS1 z, hS2 z])).trans ?_
    rcases PEqualNP.Outside.L_lib_18531.zmod3_cases (c u) with h | h | h <;> rw [h] <;>
      simp only [u1, u2, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring
  have hch1 : ch1 u = 2 * (k : ℤ) * ((k : ℤ) + 1) * u1 (c u) := by
    refine (PEqualNP.Outside.L_lib_18531.pair_sum (fun x => adj u x = true)
      (fun x y => u1 (c x) * u1 (c y) - 3 * u2 (c x) * u2 (c y))).trans ?_
    have hin : ∀ x, (Finset.univ.filter (fun y : Fin n => adj u y = true)).sum
        (fun y => u1 (c x) * u1 (c y) - 3 * u2 (c x) * u2 (c y))
        = (k : ℤ) * ((fun b => u1 (c x) * u1 b - 3 * u2 (c x) * u2 b) 0
          + (fun b => u1 (c x) * u1 b - 3 * u2 (c x) * u2 b) 1
          + (fun b => u1 (c x) * u1 b - 3 * u2 (c x) * u2 b) 2
          - (fun b => u1 (c x) * u1 b - 3 * u2 (c x) * u2 b) (c u)) := fun x =>
      PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
        (fun b => u1 (c x) * u1 b - 3 * u2 (c x) * u2 b) (fun y => rfl)
    rw [Finset.sum_congr rfl (fun x _ => hin x)]
    rw [PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
      (fun a => (k : ℤ) * ((fun b => u1 a * u1 b - 3 * u2 a * u2 b) 0
          + (fun b => u1 a * u1 b - 3 * u2 a * u2 b) 1
          + (fun b => u1 a * u1 b - 3 * u2 a * u2 b) 2
          - (fun b => u1 a * u1 b - 3 * u2 a * u2 b) (c u))) (fun y => rfl)]
    rw [PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
      (fun a => u1 a * u1 a - 3 * u2 a * u2 a) (fun y => rfl)]
    rcases PEqualNP.Outside.L_lib_18531.zmod3_cases (c u) with h | h | h <;> rw [h] <;>
      simp only [u1, u2, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring
  have hch2 : ch2 u = -(2 * (k : ℤ) * ((k : ℤ) + 1) * u2 (c u)) := by
    refine (PEqualNP.Outside.L_lib_18531.pair_sum (fun x => adj u x = true)
      (fun x y => u1 (c x) * u2 (c y) + u2 (c x) * u1 (c y))).trans ?_
    have hin : ∀ x, (Finset.univ.filter (fun y : Fin n => adj u y = true)).sum
        (fun y => u1 (c x) * u2 (c y) + u2 (c x) * u1 (c y))
        = (k : ℤ) * ((fun b => u1 (c x) * u2 b + u2 (c x) * u1 b) 0
          + (fun b => u1 (c x) * u2 b + u2 (c x) * u1 b) 1
          + (fun b => u1 (c x) * u2 b + u2 (c x) * u1 b) 2
          - (fun b => u1 (c x) * u2 b + u2 (c x) * u1 b) (c u)) := fun x =>
      PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
        (fun b => u1 (c x) * u2 b + u2 (c x) * u1 b) (fun y => rfl)
    rw [Finset.sum_congr rfl (fun x _ => hin x)]
    rw [PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
      (fun a => (k : ℤ) * ((fun b => u1 a * u2 b + u2 a * u1 b) 0
          + (fun b => u1 a * u2 b + u2 a * u1 b) 1
          + (fun b => u1 a * u2 b + u2 a * u1 b) 2
          - (fun b => u1 a * u2 b + u2 a * u1 b) (c u))) (fun y => rfl)]
    rw [PEqualNP.Outside.L_lib_18531.nbr_sum n k adj c hp hk u _
      (fun a => u1 a * u2 a + u2 a * u1 a) (fun y => rfl)]
    rcases PEqualNP.Outside.L_lib_18531.zmod3_cases (c u) with h | h | h <;> rw [h] <;>
      simp only [u1, u2, h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte] <;> ring
  refine ⟨hL1, hL2, ?_, ?_⟩
  · rw [hch1, hL1]; ring
  · rw [hch2, hL2]; ring
