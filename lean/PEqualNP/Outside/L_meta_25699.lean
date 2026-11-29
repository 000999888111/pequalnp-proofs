import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_25699

open PEqualNP.MetaComplexity

theorem cs_real (e1 e2 L1 L2 a1 a2 b : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb : 0 ≤ b)
    (h1 : e1 ^ 2 ≤ L1 * a1 * b) (h2 : e2 ^ 2 ≤ L2 * a2 * b) :
    (e1 + e2) ^ 2 ≤ (L1 + L2) * (a1 + a2) * b := by
  have h12 : 4 * (L1 * a2) * (L2 * a1) ≤ (L1 * a2 + L2 * a1) ^ 2 := by
    nlinarith [sq_nonneg (L1 * a2 - L2 * a1)]
  have hsq : (2 * e1 * e2) ^ 2 ≤ ((L1 * a2 + L2 * a1) * b) ^ 2 := by
    calc (2 * e1 * e2) ^ 2 = 4 * e1 ^ 2 * e2 ^ 2 := by ring
      _ ≤ 4 * (L1 * a1 * b) * (L2 * a2 * b) := by
          have := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
          nlinarith
      _ = 4 * (L1 * a2) * (L2 * a1) * b ^ 2 := by ring
      _ ≤ (L1 * a2 + L2 * a1) ^ 2 * b ^ 2 := by
          exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
      _ = ((L1 * a2 + L2 * a1) * b) ^ 2 := by ring
  have hmid : 2 * e1 * e2 ≤ (L1 * a2 + L2 * a1) * b := by
    have hp : 0 ≤ (L1 * a2 + L2 * a1) * b := by positivity
    exact (abs_le_of_sq_le_sq' hsq hp).2
  nlinarith

theorem sum_fst_le {N : ℕ} (w : (Fin N → Bool) → ℝ) (A : Finset (Fin N → Bool))
    (E : Finset ((Fin N → Bool) × (Fin N → Bool))) (i : Fin N)
    (hsub : ∀ p ∈ E, p.1 ∈ A) (hdiff : ∀ p ∈ E, p.1 i ≠ p.2 i)
    (hm : ∀ x, (E.filter (fun p => p.1 = x ∧ p.1 i ≠ p.2 i)).card ≤ 1) :
    ∑ p ∈ E, w p.1 ^ 2 ≤ ∑ x ∈ A, w x ^ 2 := by
  have hinj : Set.InjOn Prod.fst (↑E : Set ((Fin N → Bool) × (Fin N → Bool))) := by
    intro p1 hp1 p2 hp2 hfst
    have hc := hm p1.1
    have hm1 : p1 ∈ E.filter (fun p => p.1 = p1.1 ∧ p.1 i ≠ p.2 i) :=
      Finset.mem_filter.mpr ⟨hp1, rfl, hdiff p1 hp1⟩
    have hm2 : p2 ∈ E.filter (fun p => p.1 = p1.1 ∧ p.1 i ≠ p.2 i) :=
      Finset.mem_filter.mpr ⟨hp2, hfst.symm, hdiff p2 hp2⟩
    exact Finset.card_le_one.mp hc p1 hm1 p2 hm2
  rw [← Finset.sum_image (f := fun x => w x ^ 2) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hsub p hp
  · intro x _ _; positivity

theorem sum_snd_le {N : ℕ} (w : (Fin N → Bool) → ℝ) (B : Finset (Fin N → Bool))
    (E : Finset ((Fin N → Bool) × (Fin N → Bool))) (i : Fin N)
    (hsub : ∀ p ∈ E, p.2 ∈ B) (hdiff : ∀ p ∈ E, p.1 i ≠ p.2 i)
    (hm : ∀ y, (E.filter (fun p => p.2 = y ∧ p.1 i ≠ p.2 i)).card ≤ 1) :
    ∑ p ∈ E, w p.2 ^ 2 ≤ ∑ y ∈ B, w y ^ 2 := by
  have hinj : Set.InjOn Prod.snd (↑E : Set ((Fin N → Bool) × (Fin N → Bool))) := by
    intro p1 hp1 p2 hp2 hfst
    have hc := hm p1.2
    have hm1 : p1 ∈ E.filter (fun p => p.2 = p1.2 ∧ p.1 i ≠ p.2 i) :=
      Finset.mem_filter.mpr ⟨hp1, rfl, hdiff p1 hp1⟩
    have hm2 : p2 ∈ E.filter (fun p => p.2 = p1.2 ∧ p.1 i ≠ p.2 i) :=
      Finset.mem_filter.mpr ⟨hp2, hfst.symm, hdiff p2 hp2⟩
    exact Finset.card_le_one.mp hc p1 hm1 p2 hm2
  rw [← Finset.sum_image (f := fun x => w x ^ 2) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hsub p hp
  · intro x _ _; positivity

theorem khr {N : ℕ} (w : (Fin N → Bool) → ℝ) (φ : DMFormula N) :
    ∀ (A B : Finset (Fin N → Bool)) (E : Finset ((Fin N → Bool) × (Fin N → Bool))),
      (∀ x ∈ A, φ.eval x = true) →
      (∀ y ∈ B, φ.eval y = false) →
      (∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ B) →
      (∀ i x, (E.filter (fun p => p.1 = x ∧ p.1 i ≠ p.2 i)).card ≤ 1) →
      (∀ i y, (E.filter (fun p => p.2 = y ∧ p.1 i ≠ p.2 i)).card ≤ 1) →
      (∑ p ∈ E, w p.1 * w p.2) ^ 2 ≤
        (φ.leaves : ℝ) * (∑ x ∈ A, w x ^ 2) * (∑ y ∈ B, w y ^ 2) := by
  induction φ with
  | lit i b =>
    intro A B E hA hB hEsub hEm1 hEm2
    have hdiff : ∀ p ∈ E, p.1 i ≠ p.2 i := by
      intro p hp heq
      have h1 := hA p.1 (hEsub p hp).1
      have h2 := hB p.2 (hEsub p hp).2
      dsimp only [DMFormula.eval] at h1 h2
      rw [heq] at h1
      rw [h1] at h2
      exact Bool.false_ne_true h2.symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun p => w p.1) (fun p => w p.2)
    have ha := sum_fst_le w A E i (fun p hp => (hEsub p hp).1) hdiff (hEm1 i)
    have hb := sum_snd_le w B E i (fun p hp => (hEsub p hp).2) hdiff (hEm2 i)
    simp only [DMFormula.leaves, Nat.cast_one, one_mul]
    calc _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul ha hb (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  | or φ1 φ2 ih1 ih2 =>
    intro A B E hA hB hEsub hEm1 hEm2
    let A1 := A.filter (fun x => φ1.eval x = true)
    let A2 := A.filter (fun x => ¬ φ1.eval x = true)
    let E1 := E.filter (fun p => φ1.eval p.1 = true)
    let E2 := E.filter (fun p => ¬ φ1.eval p.1 = true)
    have hA2 : ∀ x ∈ A2, φ2.eval x = true := by
      intro x hx
      obtain ⟨hxA, hxn⟩ := Finset.mem_filter.mp hx
      have hor := hA x hxA
      dsimp only [DMFormula.eval] at hor
      cases hv1 : φ1.eval x
      · simpa [hv1] using hor
      · exact False.elim (hxn hv1)
    have hB1 : ∀ y ∈ B, φ1.eval y = false := by
      intro y hy; have h := hB y hy; dsimp only [DMFormula.eval] at h
      exact (Bool.or_eq_false_iff.mp h).1
    have hB2 : ∀ y ∈ B, φ2.eval y = false := by
      intro y hy; have h := hB y hy; dsimp only [DMFormula.eval] at h
      exact (Bool.or_eq_false_iff.mp h).2
    have hsub_m1 : ∀ E' : Finset _, E' ⊆ E →
        ∀ i x, (E'.filter (fun p => p.1 = x ∧ p.1 i ≠ p.2 i)).card ≤ 1 := by
      intro E' hE' i x
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hE')).trans (hEm1 i x)
    have hsub_m2 : ∀ E' : Finset _, E' ⊆ E →
        ∀ i y, (E'.filter (fun p => p.2 = y ∧ p.1 i ≠ p.2 i)).card ≤ 1 := by
      intro E' hE' i y
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hE')).trans (hEm2 i y)
    have hc1 := ih1 A1 B E1 (fun x hx => (Finset.mem_filter.mp hx).2) hB1
      (fun p hp => ⟨Finset.mem_filter.mpr ⟨(hEsub p (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩, (hEsub p (Finset.mem_filter.mp hp).1).2⟩)
      (hsub_m1 E1 (Finset.filter_subset _ _)) (hsub_m2 E1 (Finset.filter_subset _ _))
    have hc2 := ih2 A2 B E2 hA2 hB2
      (fun p hp => ⟨Finset.mem_filter.mpr ⟨(hEsub p (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2⟩, (hEsub p (Finset.mem_filter.mp hp).1).2⟩)
      (hsub_m1 E2 (Finset.filter_subset _ _)) (hsub_m2 E2 (Finset.filter_subset _ _))
    rw [← Finset.sum_filter_add_sum_filter_not E (fun p => φ1.eval p.1 = true),
      ← Finset.sum_filter_add_sum_filter_not A (fun x => φ1.eval x = true)]
    simp only [DMFormula.leaves, Nat.cast_add]
    exact cs_real _ _ _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hc1 hc2
  | and φ1 φ2 ih1 ih2 =>
    intro A B E hA hB hEsub hEm1 hEm2
    let B1 := B.filter (fun y => φ1.eval y = false)
    let B2 := B.filter (fun y => ¬ φ1.eval y = false)
    let E1 := E.filter (fun p => φ1.eval p.2 = false)
    let E2 := E.filter (fun p => ¬ φ1.eval p.2 = false)
    have hB2 : ∀ y ∈ B2, φ2.eval y = false := by
      intro y hy
      obtain ⟨hyB, hyn⟩ := Finset.mem_filter.mp hy
      have hand := hB y hyB
      dsimp only [DMFormula.eval] at hand
      cases hv1 : φ1.eval y
      · exact False.elim (hyn hv1)
      · simpa [hv1] using hand
    have hA1 : ∀ x ∈ A, φ1.eval x = true := by
      intro x hx; have h := hA x hx; dsimp only [DMFormula.eval] at h
      exact (Bool.and_eq_true _ _ |>.mp h).1
    have hA2 : ∀ x ∈ A, φ2.eval x = true := by
      intro x hx; have h := hA x hx; dsimp only [DMFormula.eval] at h
      exact (Bool.and_eq_true _ _ |>.mp h).2
    have hsub_m1 : ∀ E' : Finset _, E' ⊆ E →
        ∀ i x, (E'.filter (fun p => p.1 = x ∧ p.1 i ≠ p.2 i)).card ≤ 1 := by
      intro E' hE' i x
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hE')).trans (hEm1 i x)
    have hsub_m2 : ∀ E' : Finset _, E' ⊆ E →
        ∀ i y, (E'.filter (fun p => p.2 = y ∧ p.1 i ≠ p.2 i)).card ≤ 1 := by
      intro E' hE' i y
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hE')).trans (hEm2 i y)
    have hc1 := ih1 A B1 E1 hA1 (fun y hy => (Finset.mem_filter.mp hy).2)
      (fun p hp => ⟨(hEsub p (Finset.mem_filter.mp hp).1).1,
        Finset.mem_filter.mpr ⟨(hEsub p (Finset.mem_filter.mp hp).1).2,
        (Finset.mem_filter.mp hp).2⟩⟩)
      (hsub_m1 E1 (Finset.filter_subset _ _)) (hsub_m2 E1 (Finset.filter_subset _ _))
    have hc2 := ih2 A B2 E2 hA2 hB2
      (fun p hp => ⟨(hEsub p (Finset.mem_filter.mp hp).1).1,
        Finset.mem_filter.mpr ⟨(hEsub p (Finset.mem_filter.mp hp).1).2,
        (Finset.mem_filter.mp hp).2⟩⟩)
      (hsub_m1 E2 (Finset.filter_subset _ _)) (hsub_m2 E2 (Finset.filter_subset _ _))
    rw [← Finset.sum_filter_add_sum_filter_not E (fun p => φ1.eval p.2 = false),
      ← Finset.sum_filter_add_sum_filter_not B (fun y => φ1.eval y = false)]
    simp only [DMFormula.leaves, Nat.cast_add]
    have hsA : 0 ≤ ∑ x ∈ A, w x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have key := cs_real (∑ p ∈ E1, w p.1 * w p.2) (∑ p ∈ E2, w p.1 * w p.2)
      (φ1.leaves : ℝ) (φ2.leaves : ℝ) (∑ y ∈ B1, w y ^ 2) (∑ y ∈ B2, w y ^ 2)
      (∑ x ∈ A, w x ^ 2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      hsA (by calc _ ≤ _ := hc1
                _ = _ := by ring) (by calc _ ≤ _ := hc2
                _ = _ := by ring)
    calc _ ≤ _ := key
      _ = _ := by ring
section Tree
variable {N : ℕ}

def good (it : DMFormula N × DMFormula N × ℕ) : Prop :=
  (∀ x, it.2.1.eval x = !it.1.eval x) ∧ it.2.1.leaves = it.1.leaves

def xorL (l : List (DMFormula N × DMFormula N × ℕ)) (x : Fin N → Bool) : Bool :=
  l.foldr (fun it b => xor (it.1.eval x) b) false

def costL (l : List (DMFormula N × DMFormula N × ℕ)) : ℕ :=
  (l.map (fun it => 2 ^ it.2.2 * it.1.leaves)).sum

def kraftL (D : ℕ) (l : List (DMFormula N × DMFormula N × ℕ)) : ℕ :=
  (l.map (fun it => 2 ^ (D - it.2.2))).sum

def mrg (D : ℕ) (a b : DMFormula N × DMFormula N × ℕ) : DMFormula N × DMFormula N × ℕ :=
  (.or (.and a.1 b.2.1) (.and a.2.1 b.1), .or (.and a.1 b.1) (.and a.2.1 b.2.1), D)

def red (D : ℕ) : Option (DMFormula N × DMFormula N × ℕ) → List (DMFormula N × DMFormula N × ℕ) →
    List (DMFormula N × DMFormula N × ℕ)
  | none, [] => []
  | some p, [] => [(p.1, p.2.1, D)]
  | o, it :: rest => if it.2.2 ≤ D then it :: red D o rest else
      match o with
      | none => red D (some it) rest
      | some p => mrg D p it :: red D none rest

def oval (o : Option (DMFormula N × DMFormula N × ℕ)) (x : Fin N → Bool) : Bool :=
  match o with
  | none => false
  | some p => p.1.eval x

def ocost (D : ℕ) (o : Option (DMFormula N × DMFormula N × ℕ)) : ℕ :=
  match o with
  | none => 0
  | some p => 2 ^ (D + 1) * p.1.leaves

def ok (o : Option (DMFormula N × DMFormula N × ℕ)) : ℕ :=
  match o with
  | none => 0
  | some _ => 1

def ogood (o : Option (DMFormula N × DMFormula N × ℕ)) : Prop :=
  match o with
  | none => True
  | some p => good p

theorem mrg_good (D : ℕ) (a b : DMFormula N × DMFormula N × ℕ) (ha : good a) (hb : good b) :
    good (mrg D a b) ∧ (∀ x, (mrg D a b).1.eval x = xor (a.1.eval x) (b.1.eval x)) ∧
      (mrg D a b).1.leaves = 2 * (a.1.leaves + b.1.leaves) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [mrg, DMFormula.eval, ha1, hb1]
    cases a.1.eval x <;> cases b.1.eval x <;> rfl
  · simp only [mrg, DMFormula.leaves, ha2, hb2] <;> omega
  · intro x
    simp only [mrg, DMFormula.eval, ha1, hb1]
    cases a.1.eval x <;> cases b.1.eval x <;> rfl
  · simp only [mrg, DMFormula.leaves, ha2, hb2] <;> omega

theorem red_props (D : ℕ) : ∀ (l : List (DMFormula N × DMFormula N × ℕ))
    (o : Option (DMFormula N × DMFormula N × ℕ)),
    (∀ it ∈ l, good it ∧ it.2.2 ≤ D + 1) → ogood o →
    (∀ it ∈ red D o l, good it ∧ it.2.2 ≤ D) ∧
    (∀ x, xorL (red D o l) x = xor (oval o x) (xorL l x)) ∧
    costL (red D o l) ≤ ocost D o + costL l ∧
    2 * kraftL D (red D o l) ≤ kraftL (D + 1) l + ok o + 1 ∧
    (o.isSome ∨ l ≠ [] → red D o l ≠ []) := by
  intro l
  induction l with
  | nil =>
    intro o _ ho
    cases o with
    | none => simp [red, xorL, costL, kraftL, oval, ocost, ok]
    | some p =>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro it hit
        simp only [red, List.mem_singleton] at hit
        subst hit
        exact ⟨ho, le_refl _⟩
      · intro x; simp [red, xorL, oval]
      · simp only [red, costL, ocost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith [Nat.zero_le p.1.leaves]
      · simp [red, kraftL, ok]
      · simp [red]
  | cons it rest ih =>
    intro o hl ho
    have hit := hl it (List.mem_cons_self)
    have hrest : ∀ it ∈ rest, good it ∧ it.2.2 ≤ D + 1 :=
      fun it' h' => hl it' (List.mem_cons_of_mem _ h')
    by_cases hd : it.2.2 ≤ D
    · obtain ⟨h1, h2, h3, h4, _⟩ := ih o hrest ho
      have hr : red D o (it :: rest) = it :: red D o rest := by cases o <;> simp [red, hd]
      rw [hr]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro it' h'
        rcases List.mem_cons.mp h' with rfl | h'
        · exact ⟨hit.1, hd⟩
        · exact h1 it' h'
      · intro x
        simp only [xorL, List.foldr_cons] at h2 ⊢
        rw [h2 x]
        cases oval o x <;> cases it.1.eval x <;> simp
      · simp only [costL, List.map_cons, List.sum_cons] at h3 ⊢
        omega
      · simp only [kraftL, List.map_cons, List.sum_cons] at h4 ⊢
        have : 2 ^ (D + 1 - it.2.2) = 2 * 2 ^ (D - it.2.2) := by
          rw [show D + 1 - it.2.2 = (D - it.2.2) + 1 by omega, pow_succ]; ring
        omega
      · intro _; simp
    · have hdd : it.2.2 = D + 1 := by have := hit.2; omega
      cases o with
      | none =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (some it) hrest hit.1
        have hr : red D none (it :: rest) = red D (some it) rest := by simp [red, hd]
        rw [hr]
        refine ⟨h1, ?_, ?_, ?_, ?_⟩
        · intro x
          rw [h2 x]
          simp [xorL, oval]
        · simp only [costL, ocost, List.map_cons, List.sum_cons] at h3 ⊢
          rw [hdd]; omega
        · simp only [kraftL, ok, List.map_cons, List.sum_cons] at h4 ⊢
          rw [hdd, Nat.sub_self, pow_zero]; omega
        · intro _; exact h5 (Or.inl rfl)
      | some p =>
        obtain ⟨h1, h2, h3, h4, _⟩ := ih none hrest trivial
        have hr : red D (some p) (it :: rest) = mrg D p it :: red D none rest := by
          simp [red, hd]
        rw [hr]
        obtain ⟨mg, mv, ml⟩ := mrg_good D p it ho hit.1
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro it' h'
          rcases List.mem_cons.mp h' with rfl | h'
          · exact ⟨mg, le_refl _⟩
          · exact h1 it' h'
        · intro x
          simp only [xorL, List.foldr_cons] at h2 ⊢
          rw [h2 x, mv x]
          simp only [oval]
          cases p.1.eval x <;> cases it.1.eval x <;> simp
        · simp only [costL, ocost, List.map_cons, List.sum_cons] at h3 ⊢
          rw [ml, hdd]
          simp only [mrg]
          rw [pow_succ]
          nlinarith
        · simp only [kraftL, ok, List.map_cons, List.sum_cons, mrg] at h4 ⊢
          rw [hdd, Nat.sub_self, pow_zero, Nat.sub_self, pow_zero]; omega
        · intro _; simp

theorem tree : ∀ (D : ℕ) (l : List (DMFormula N × DMFormula N × ℕ)), l ≠ [] →
    (∀ it ∈ l, good it ∧ it.2.2 ≤ D) → kraftL D l ≤ 2 ^ D →
    ∃ F : DMFormula N, (∀ x, F.eval x = xorL l x) ∧ F.leaves ≤ costL l := by
  intro D
  induction D with
  | zero =>
    intro l hne hl hk
    match l, hne, hl, hk with
    | [it], _, hl, _ =>
      refine ⟨it.1, ?_, ?_⟩
      · intro x; simp [xorL]
      · have := (hl it (List.mem_singleton_self _)).2
        simp [costL, Nat.le_zero.mp this]
    | it :: it' :: rest, _, hl, hk =>
      simp only [kraftL, List.map_cons, List.sum_cons, pow_zero] at hk
      have : (0:ℕ) - it.2.2 = 0 := by omega
      simp at hk
  | succ D ih =>
    intro l hne hl hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := red_props D l none hl trivial
    have hk' : kraftL D (red D none l) ≤ 2 ^ D := by
      simp only [ok] at h4
      rw [pow_succ] at hk
      omega
    obtain ⟨F, hF, hc⟩ := ih (red D none l) (h5 (Or.inr hne)) h1 hk'
    refine ⟨F, ?_, ?_⟩
    · intro x; rw [hF x, h2 x]; simp [oval]
    · simp only [ocost] at h3; omega

end Tree

theorem block_formula {N : ℕ} : ∀ (L : List (Fin N)), L ≠ [] →
    ∃ F G : DMFormula N, (∀ x, F.eval x = L.all (fun i => x i)) ∧ (∀ x, G.eval x = !F.eval x) ∧
      F.leaves = L.length ∧ G.leaves = L.length := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    by_cases hr : rest = []
    · subst hr
      refine ⟨.lit a true, .lit a false, ?_, ?_, ?_, ?_⟩
      · intro x; simp [DMFormula.eval]
      · intro x; simp [DMFormula.eval]
      · simp [DMFormula.leaves]
      · simp [DMFormula.leaves]
    · obtain ⟨F, G, h1, h2, h3, h4⟩ := ih hr
      refine ⟨.and (.lit a true) F, .or (.lit a false) G, ?_, ?_, ?_, ?_⟩
      · intro x; simp [DMFormula.eval, h1]
      · intro x; simp [DMFormula.eval, h2, h1]
      · simp [DMFormula.leaves, h3]; omega
      · simp [DMFormula.leaves, h4]; omega

theorem xor_fold {m : ℕ} (P : Fin m → Bool) : ∀ L : List (Fin m),
    L.foldr (fun j b => xor (P j) b) false =
      decide ((L.map (fun j => if P j = true then 1 else 0)).sum % 2 = 1) := by
  intro L
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
    generalize (List.map (fun j => if P j = true then 1 else 0) rest).sum = s
    cases P a <;> rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h, Nat.add_mod]

section Setup
variable {N m : ℕ} (owner : Fin N → Fin m)

def blk (j : Fin m) : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun i => owner i = j)

abbrev ctr (x : Fin N → Bool) (j : Fin m) : Prop := ∀ i ∈ blk owner j, x i = true

abbrev prom (x : Fin N → Bool) : Prop :=
  ∀ j : Fin m, ((blk owner j).filter (fun i => x i = false)).card ≤ 1

noncomputable def cf (x : Fin N → Bool) (j : Fin m) : ℝ :=
  if ctr owner x j then Real.sqrt ((blk owner j).card : ℝ) else 1

noncomputable def wt (x : Fin N → Bool) : ℝ := ∏ j, cf owner x j

def flp (i : Fin N) (x : Fin N → Bool) : Fin N → Bool := Function.update x i (!x i)

theorem flp_self (i : Fin N) (x : Fin N → Bool) : flp i x i = !x i := by
  simp [flp]

theorem flp_ne (i i' : Fin N) (x : Fin N → Bool) (h : i' ≠ i) : flp i x i' = x i' := by
  simp [flp, Function.update_of_ne h]

theorem flp_flp (i : Fin N) (x : Fin N → Bool) : flp i (flp i x) = x := by
  funext i'
  by_cases h : i' = i
  · subst h; simp [flp_self]
  · rw [flp_ne _ _ _ h, flp_ne _ _ _ h]

theorem mem_blk {i : Fin N} {j : Fin m} : i ∈ blk owner j ↔ owner i = j := by
  simp [blk]

theorem cf_pos (x : Fin N → Bool) (j : Fin m) (hne : (blk owner j).Nonempty) :
    0 < cf owner x j := by
  unfold cf
  split_ifs
  · apply Real.sqrt_pos.mpr
    exact_mod_cast hne.card_pos
  · exact one_pos

theorem cf_flp_ne (x : Fin N → Bool) (i : Fin N) (l : Fin m) (hl : l ≠ owner i) :
    cf owner (flp i x) l = cf owner x l := by
  unfold cf ctr
  have : (∀ i' ∈ blk owner l, flp i x i' = true) ↔ (∀ i' ∈ blk owner l, x i' = true) := by
    apply forall₂_congr
    intro i' hi'
    have : i' ≠ i := by
      intro h; subst h; exact hl ((mem_blk owner).mp hi').symm
    rw [flp_ne _ _ _ this]
  simp only [this]

theorem filt_flp_ne (x : Fin N → Bool) (i : Fin N) (l : Fin m) (hl : l ≠ owner i) :
    (blk owner l).filter (fun i' => flp i x i' = false) =
      (blk owner l).filter (fun i' => x i' = false) := by
  apply Finset.filter_congr
  intro i' hi'
  have : i' ≠ i := by
    intro h; subst h; exact hl ((mem_blk owner).mp hi').symm
  rw [flp_ne _ _ _ this]

theorem unique_false (x : Fin N → Bool) (hx : prom owner x) (j : Fin m) (hc : ¬ ctr owner x j) :
    ∃ i0 ∈ blk owner j, x i0 = false ∧ ∀ i ∈ blk owner j, i ≠ i0 → x i = true := by
  unfold ctr at hc
  push Not at hc
  obtain ⟨i0, hi0, hf⟩ := hc
  simp only [ne_eq, Bool.not_eq_true] at hf
  refine ⟨i0, hi0, hf, ?_⟩
  intro i hi hne
  by_contra hn
  simp only [Bool.not_eq_true] at hn
  have h2 : ({i, i0} : Finset (Fin N)) ⊆ (blk owner j).filter (fun i => x i = false) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hi, hn⟩
    · exact Finset.mem_filter.mpr ⟨hi0, hf⟩
  have := Finset.card_le_card h2
  rw [Finset.card_pair hne] at this
  have := hx j
  omega

theorem prom_flp_iff (x : Fin N → Bool) (hx : prom owner x) (i : Fin N) :
    prom owner (flp i x) ↔ (ctr owner x (owner i) ∨ x i = false) := by
  have hi : i ∈ blk owner (owner i) := (mem_blk owner).mpr rfl
  constructor
  · intro hp
    by_contra hcon
    push Not at hcon
    obtain ⟨hc, hxi⟩ := hcon
    simp only [ne_eq, Bool.not_eq_false] at hxi
    obtain ⟨i0, hi0, hf, _⟩ := unique_false owner x hx (owner i) hc
    have hne : i0 ≠ i := by
      intro h; subst h; rw [hxi] at hf; exact Bool.noConfusion hf
    have h2 : ({i, i0} : Finset (Fin N)) ⊆
        (blk owner (owner i)).filter (fun i' => flp i x i' = false) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hi, by rw [flp_self, hxi]; rfl⟩
      · exact Finset.mem_filter.mpr ⟨hi0, by rw [flp_ne _ _ _ hne, hf]⟩
    have := Finset.card_le_card h2
    rw [Finset.card_pair (Ne.symm hne)] at this
    have := hp (owner i)
    omega
  · intro h l
    by_cases hl : l = owner i
    · subst hl
      rcases h with hc | hxi
      · apply Finset.card_le_one.mpr
        intro a ha b hb
        have key : ∀ c ∈ (blk owner (owner i)).filter (fun i' => flp i x i' = false), c = i := by
          intro c hc'
          obtain ⟨hcb, hcf⟩ := Finset.mem_filter.mp hc'
          by_contra hne
          rw [flp_ne _ _ _ hne, hc c hcb] at hcf
          exact Bool.noConfusion hcf
        rw [key a ha, key b hb]
      · refine le_trans (Finset.card_le_card ?_) (hx (owner i))
        intro c hc'
        obtain ⟨hcb, hcf⟩ := Finset.mem_filter.mp hc'
        have hne : c ≠ i := by
          intro h; subst h; rw [flp_self, hxi] at hcf; exact Bool.noConfusion hcf
        exact Finset.mem_filter.mpr ⟨hcb, by rw [flp_ne _ _ _ hne] at hcf; exact hcf⟩
    · rw [filt_flp_ne owner x i l hl]; exact hx l

theorem ctr_flp_ne (x : Fin N → Bool) (i : Fin N) (l : Fin m) (hl : l ≠ owner i) :
    ctr owner (flp i x) l ↔ ctr owner x l := by
  apply forall₂_congr
  intro i' hi'
  have : i' ≠ i := by
    intro h; subst h; exact hl ((mem_blk owner).mp hi').symm
  rw [flp_ne _ _ _ this]

theorem ctr_flp_self (x : Fin N → Bool) (hx : prom owner x) (i : Fin N)
    (hp : prom owner (flp i x)) :
    ctr owner (flp i x) (owner i) ↔ ¬ ctr owner x (owner i) := by
  have hi : i ∈ blk owner (owner i) := (mem_blk owner).mpr rfl
  constructor
  · intro hc hc'
    have := hc i hi
    rw [flp_self, hc' i hi] at this
    exact Bool.noConfusion this
  · intro hc
    have hxi : x i = false := by
      rcases (prom_flp_iff owner x hx i).mp hp with h | h
      · exact absurd h hc
      · exact h
    obtain ⟨i0, hi0, hf, hrest⟩ := unique_false owner x hx (owner i) hc
    intro i' hi'
    by_cases h : i' = i
    · subst h; rw [flp_self, hxi]; rfl
    · rw [flp_ne _ _ _ h]
      apply hrest i' hi'
      intro h'
      subst h'
      have : i = i' := by
        by_contra hne
        exact Bool.noConfusion ((hrest i hi hne).symm.trans hxi)
      exact h this.symm

theorem cf_yes (x : Fin N → Bool) (j : Fin m) (h : ctr owner x j) :
    cf owner x j = Real.sqrt ((blk owner j).card : ℝ) := by
  unfold cf; exact if_pos h

theorem cf_no (x : Fin N → Bool) (j : Fin m) (h : ¬ ctr owner x j) :
    cf owner x j = 1 := by
  unfold cf; exact if_neg h

theorem wt_split (x : Fin N → Bool) (j : Fin m) :
    wt owner x = cf owner x j * ∏ l ∈ Finset.univ.erase j, cf owner x l := by
  unfold wt
  rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j)]

theorem wt_flp (x : Fin N → Bool) (i : Fin N) :
    wt owner (flp i x) = cf owner (flp i x) (owner i) *
      ∏ l ∈ Finset.univ.erase (owner i), cf owner x l := by
  rw [wt_split owner (flp i x) (owner i)]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  exact cf_flp_ne owner x i l (Finset.ne_of_mem_erase hl)

theorem block_sum (x : Fin N → Bool) (hx : prom owner x) (j : Fin m) :
    ∑ i ∈ blk owner j, (if prom owner (flp i x) then wt owner (flp i x) else 0) =
      Real.sqrt ((blk owner j).card : ℝ) * wt owner x := by
  set R := ∏ l ∈ Finset.univ.erase j, cf owner x l with hR
  by_cases hc : ctr owner x j
  · have hterm : ∀ i ∈ blk owner j,
        (if prom owner (flp i x) then wt owner (flp i x) else 0) = R := by
      intro i hi
      have hoi : owner i = j := (mem_blk owner).mp hi
      have hp : prom owner (flp i x) := (prom_flp_iff owner x hx i).mpr (Or.inl (hoi ▸ hc))
      rw [if_pos hp, wt_flp, hoi]
      have hnc : ¬ ctr owner (flp i x) j := by
        intro h
        have := h i hi
        rw [flp_self, hc i hi] at this
        exact Bool.noConfusion this
      rw [cf_no owner _ _ hnc, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, wt_split owner x j,
      cf_yes owner x j hc, ← hR, ← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · obtain ⟨i0, hi0, hf, hrest⟩ := unique_false owner x hx j hc
    have hterm : ∀ i ∈ blk owner j,
        (if prom owner (flp i x) then wt owner (flp i x) else 0) =
          if i0 = i then Real.sqrt ((blk owner j).card : ℝ) * R else 0 := by
      intro i hi
      have hoi : owner i = j := (mem_blk owner).mp hi
      by_cases hii : i0 = i
      · subst hii
        have hp : prom owner (flp i0 x) := (prom_flp_iff owner x hx i0).mpr (Or.inr hf)
        rw [if_pos hp, if_pos rfl, wt_flp, hoi]
        have hcc : ctr owner (flp i0 x) j := by
          have := (ctr_flp_self owner x hx i0 hp).mpr (hoi ▸ hc)
          rw [hoi] at this; exact this
        rw [cf_yes owner _ _ hcc]
      · have hxi : x i = true := hrest i hi (Ne.symm hii)
        have hp : ¬ prom owner (flp i x) := by
          rw [prom_flp_iff owner x hx i, hoi]
          rintro (h | h)
          · exact hc h
          · rw [hxi] at h; exact Bool.noConfusion h
        rw [if_neg hp, if_neg hii]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq _ _ _, if_pos hi0, wt_split owner x j,
      cf_no owner x j hc, one_mul]

theorem nbr_sum (x : Fin N → Bool) (hx : prom owner x) :
    ∑ i, (if prom owner (flp i x) then wt owner (flp i x) else 0) =
      (∑ j, Real.sqrt ((blk owner j).card : ℝ)) * wt owner x := by
  rw [← Finset.sum_fiberwise Finset.univ owner, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact block_sum owner x hx j

def cnt (x : Fin N → Bool) : ℕ := ((Finset.univ : Finset (Fin m)).filter (fun j => ctr owner x j)).card

theorem cnt_flp (x : Fin N → Bool) (hx : prom owner x) (i : Fin N)
    (hp : prom owner (flp i x)) :
    (cnt owner (flp i x)).testBit 0 = !(cnt owner x).testBit 0 := by
  unfold cnt
  set S := (Finset.univ : Finset (Fin m)).filter (fun j => ctr owner x j) with hS
  have hmem : ∀ l, l ≠ owner i → (l ∈ (Finset.univ : Finset (Fin m)).filter
      (fun j => ctr owner (flp i x) j) ↔ l ∈ S) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS]
    exact ctr_flp_ne owner x i l hl
  have hself := ctr_flp_self owner x hx i hp
  by_cases hc : ctr owner x (owner i)
  · have hin : owner i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have heq : (Finset.univ : Finset (Fin m)).filter (fun j => ctr owner (flp i x) j) =
        S.erase (owner i) := by
      ext l
      by_cases hl : l = owner i
      · subst hl
        simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => hself.mp h hc
      · rw [hmem l hl, Finset.mem_erase]; exact ⟨fun h => ⟨hl, h⟩, fun h => h.2⟩
    rw [heq, Finset.card_erase_of_mem hin]
    have h1 := Finset.card_pos.mpr ⟨_, hin⟩
    rw [Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;>
      · have : (S.card - 1) % 2 = 1 - S.card % 2 := by omega
        simp [this, h]
  · have hin : owner i ∉ S := fun h => hc (Finset.mem_filter.mp h).2
    have heq : (Finset.univ : Finset (Fin m)).filter (fun j => ctr owner (flp i x) j) =
        insert (owner i) S := by
      ext l
      by_cases hl : l = owner i
      · subst hl
        simp only [Finset.mem_insert, true_or, iff_true, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact hself.mpr hc
      · rw [hmem l hl, Finset.mem_insert]; exact ⟨fun h => Or.inr h, fun h => h.resolve_left hl⟩
    rw [heq, Finset.card_insert_of_notMem hin]
    rw [Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one S.card with h | h <;>
      · have : (S.card + 1) % 2 = 1 - S.card % 2 := by omega
        simp [this, h]

theorem flp_diff (x : Fin N → Bool) (i i' : Fin N) (h : x i' ≠ flp i x i') : i' = i := by
  by_contra hne
  exact h (flp_ne _ _ _ hne).symm

theorem wt_pos (hs : Function.Surjective owner) (x : Fin N → Bool) : 0 < wt owner x := by
  apply Finset.prod_pos
  intro j _
  obtain ⟨i, hi⟩ := hs j
  exact cf_pos owner x j ⟨i, (mem_blk owner).mpr hi⟩

theorem lower (hm : 0 < m) (hs : Function.Surjective owner) (F : DMFormula N)
    (hF : ∀ x, prom owner x → F.eval x = (cnt owner x).testBit 0) :
    (∑ j, Real.sqrt ((blk owner j).card : ℝ)) ^ 2 ≤ (F.leaves : ℝ) := by
  set V := ∑ j, Real.sqrt ((blk owner j).card : ℝ) with hV
  let A := (Finset.univ : Finset (Fin N → Bool)).filter
    (fun x => prom owner x ∧ (cnt owner x).testBit 0 = true)
  let B := (Finset.univ : Finset (Fin N → Bool)).filter
    (fun x => prom owner x ∧ (cnt owner x).testBit 0 = false)
  let E := ((A ×ˢ (Finset.univ : Finset (Fin N))).filter (fun q => prom owner (flp q.2 q.1))).image
    (fun q => (q.1, flp q.2 q.1))
  let E' := ((B ×ˢ (Finset.univ : Finset (Fin N))).filter (fun q => prom owner (flp q.2 q.1))).image
    (fun q => (flp q.2 q.1, q.1))
  have hEE : E = E' := by
    ext p
    simp only [E, E', A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, and_true, Prod.exists]
    constructor
    · rintro ⟨x, i, ⟨⟨hx, ht⟩, hp⟩, rfl⟩
      refine ⟨flp i x, i, ⟨⟨hp, ?_⟩, by rw [flp_flp]; exact hx⟩, by rw [flp_flp]⟩
      rw [cnt_flp owner x hx i hp, ht]; rfl
    · rintro ⟨y, i, ⟨⟨hy, ht⟩, hp⟩, rfl⟩
      refine ⟨flp i y, i, ⟨⟨hp, ?_⟩, by rw [flp_flp]; exact hy⟩, by rw [flp_flp]⟩
      rw [cnt_flp owner y hy i hp, ht]; rfl
  have hinj1 : Set.InjOn (fun q : (Fin N → Bool) × Fin N => (q.1, flp q.2 q.1))
      (↑((A ×ˢ (Finset.univ : Finset (Fin N))).filter (fun q => prom owner (flp q.2 q.1)))) := by
    rintro ⟨x, i⟩ _ ⟨x', i'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : i = i' := by
      apply flp_diff x i' i
      rw [← h2, flp_self]; cases x i <;> simp
    rw [this]
  have hinj2 : Set.InjOn (fun q : (Fin N → Bool) × Fin N => (flp q.2 q.1, q.1))
      (↑((B ×ˢ (Finset.univ : Finset (Fin N))).filter (fun q => prom owner (flp q.2 q.1)))) := by
    rintro ⟨x, i⟩ _ ⟨x', i'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h2, rfl⟩ := h
    have : i = i' := by
      apply flp_diff x i' i
      rw [← h2, flp_self]; cases x i <;> simp
    rw [this]
  let w := wt owner
  have hsum1 : ∑ p ∈ E, w p.1 * w p.2 = V * ∑ x ∈ A, w x ^ 2 := by
    simp only [E]
    rw [Finset.sum_image hinj1, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hpx : prom owner x := (Finset.mem_filter.mp hx).2.1
    have := nbr_sum owner x hpx
    calc ∑ i, (if prom owner (flp i x) then w x * w (flp i x) else 0)
        = w x * ∑ i, (if prom owner (flp i x) then wt owner (flp i x) else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          split_ifs <;> simp [w]
      _ = V * w x ^ 2 := by rw [this]; simp only [w]; ring
  have hsum2 : ∑ p ∈ E', w p.1 * w p.2 = V * ∑ y ∈ B, w y ^ 2 := by
    simp only [E']
    rw [Finset.sum_image hinj2, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hpx : prom owner x := (Finset.mem_filter.mp hx).2.1
    have := nbr_sum owner x hpx
    calc ∑ i, (if prom owner (flp i x) then w (flp i x) * w x else 0)
        = w x * ∑ i, (if prom owner (flp i x) then wt owner (flp i x) else 0) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
          split_ifs <;> simp [w, mul_comm]
      _ = V * w x ^ 2 := by rw [this]; simp only [w]; ring
  have hkh := khr w F A B E
    (fun x hx => by
      obtain ⟨hp, ht⟩ := (Finset.mem_filter.mp hx).2
      rw [hF x hp, ht])
    (fun x hx => by
      obtain ⟨hp, ht⟩ := (Finset.mem_filter.mp hx).2
      rw [hF x hp, ht])
    (by
      intro p hp
      simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.exists] at hp
      obtain ⟨x, i, ⟨hxA, hpr⟩, rfl⟩ := hp
      obtain ⟨hpx, ht⟩ := (Finset.mem_filter.mp hxA).2
      refine ⟨hxA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, ?_⟩⟩
      rw [cnt_flp owner x hpx i hpr, ht]; rfl)
    (by
      intro i x
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.exists] at ha hb
      obtain ⟨⟨x1, i1, _, rfl⟩, h1, d1⟩ := ha
      obtain ⟨⟨x2, i2, _, rfl⟩, h2, d2⟩ := hb
      simp only at h1 h2 d1 d2
      subst h1; subst h2
      have e1 := flp_diff _ i1 i d1
      have e2 := flp_diff _ i2 i d2
      rw [← e1, ← e2])
    (by
      intro i y
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, and_true, Prod.exists] at ha hb
      obtain ⟨⟨x1, i1, _, rfl⟩, h1, d1⟩ := ha
      obtain ⟨⟨x2, i2, _, rfl⟩, h2, d2⟩ := hb
      simp only at h1 h2 d1 d2
      have e1 := flp_diff x1 i1 i d1
      have e2 := flp_diff x2 i2 i d2
      subst e1; subst e2
      have : x1 = x2 := by rw [← flp_flp i x1, ← flp_flp i x2, h1, h2]
      rw [this])
  have hsum3 : ∑ p ∈ E, w p.1 * w p.2 = V * ∑ y ∈ B, w y ^ 2 := by
    rw [hEE]; exact hsum2
  rw [hsum1] at hkh
  have hVpos : 0 < V := by
    obtain ⟨i, hi⟩ := hs ⟨0, hm⟩
    have h0 : 0 < Real.sqrt ((blk owner ⟨0, hm⟩).card : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast (Finset.card_pos.mpr ⟨i, (mem_blk owner).mpr hi⟩)
    calc 0 < Real.sqrt ((blk owner ⟨0, hm⟩).card : ℝ) := h0
      _ ≤ V := Finset.single_le_sum (f := fun j => Real.sqrt ((blk owner j).card : ℝ))
          (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ _)
  have hab : ∑ x ∈ A, w x ^ 2 = ∑ y ∈ B, w y ^ 2 := by
    exact mul_left_cancel₀ hVpos.ne' (hsum1.symm.trans hsum3)
  set a := ∑ x ∈ A, w x ^ 2
  have hapos : 0 < a := by
    let one : Fin N → Bool := fun _ => true
    have hp1 : prom owner one := by
      intro j
      simp [one]
    have hw1 := wt_pos owner hs one
    have hpos : 0 < a + ∑ y ∈ B, w y ^ 2 := by
      by_cases ht : (cnt owner one).testBit 0 = true
      · have hmem : one ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, ht⟩
        have := Finset.single_le_sum (f := fun x => w x ^ 2) (fun _ _ => sq_nonneg _) hmem
        have h2 : 0 ≤ ∑ y ∈ B, w y ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have : 0 < w one ^ 2 := by positivity
        linarith
      · have hmem : one ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, by simpa using ht⟩
        have := Finset.single_le_sum (f := fun x => w x ^ 2) (fun _ _ => sq_nonneg _) hmem
        have h2 : 0 ≤ a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        have : 0 < w one ^ 2 := by positivity
        linarith
    rw [← hab] at hpos; linarith
  rw [← hab] at hkh
  have : V ^ 2 * a ^ 2 ≤ (F.leaves : ℝ) * a ^ 2 := by nlinarith [hkh]
  exact le_of_mul_le_mul_right this (by positivity)

end Setup

end PEqualNP.Outside.L_meta_25699

theorem PEqualNP.Outside.L_meta_25699 : (∀ (N m : Nat), 0 < m → ∀ owner : Fin N → Fin m, Function.Surjective owner →
  let block := fun j : Fin m => (Finset.univ : Finset (Fin N)).filter (fun i => owner i = j)
  let V := ∑ j : Fin m, Real.sqrt ((block j).card : ℝ)
  let target := fun (x : Fin N → Bool) =>
    (((Finset.univ : Finset (Fin m)).filter (fun j => ∀ i ∈ block j, x i = true)).card).testBit 0
  let promised := fun (x : Fin N → Bool) => ∀ j : Fin m,
    ((block j).filter (fun i => x i = false)).card ≤ 1
  (∀ F : PEqualNP.MetaComplexity.DMFormula N,
    (∀ x, promised x → F.eval x = target x) → V^2 ≤ (F.leaves : ℝ)) ∧
    ∃ F : PEqualNP.MetaComplexity.DMFormula N, (∀ x, F.eval x = target x) ∧
      (F.leaves : ℝ) ≤ 2*V^2 ∧
      ((∃ d : Fin m → Nat, ∀ j, (2:ℝ)^(d j) * Real.sqrt ((block j).card : ℝ) = V) →
        (F.leaves : ℝ) = V^2)) := by
  intro N m hm owner hs block V target promised
  have low : ∀ F : PEqualNP.MetaComplexity.DMFormula N,
      (∀ x, promised x → F.eval x = target x) → V^2 ≤ (F.leaves : ℝ) :=
    fun F hF => PEqualNP.Outside.L_meta_25699.lower owner hm hs F hF
  refine ⟨low, ?_⟩
  classical
  have hne : ∀ j, (block j).Nonempty := by
    intro j
    obtain ⟨i, hi⟩ := hs j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hsq : ∀ j, 0 < Real.sqrt ((block j).card : ℝ) := by
    intro j
    apply Real.sqrt_pos.mpr
    exact_mod_cast (hne j).card_pos
  have hsqle : ∀ j, Real.sqrt ((block j).card : ℝ) ≤ V := by
    intro j
    exact Finset.single_le_sum (f := fun j => Real.sqrt ((block j).card : ℝ))
      (fun j _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  have hVpos : 0 < V := lt_of_lt_of_le (hsq ⟨0, hm⟩) (hsqle ⟨0, hm⟩)
  have hex : ∀ j, ∃ d : ℕ, V ≤ (2:ℝ) ^ d * Real.sqrt ((block j).card : ℝ) := by
    intro j
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (V / Real.sqrt ((block j).card : ℝ))
      (by norm_num : (1:ℝ) < 2)
    refine ⟨n, ?_⟩
    rw [div_lt_iff₀ (hsq j)] at hn
    exact hn.le
  let dd : Fin m → ℕ := fun j => Nat.find (hex j)
  have hd1 : ∀ j, V ≤ (2:ℝ) ^ (dd j) * Real.sqrt ((block j).card : ℝ) :=
    fun j => Nat.find_spec (hex j)
  have hsqsq : ∀ j, Real.sqrt ((block j).card : ℝ) * Real.sqrt ((block j).card : ℝ) =
      ((block j).card : ℝ) := fun j => Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hd2 : ∀ j, (2:ℝ) ^ (dd j) * ((block j).card : ℝ) ≤
      2 * V * Real.sqrt ((block j).card : ℝ) := by
    intro j
    have e : (2:ℝ) ^ (dd j) * ((block j).card : ℝ) =
        ((2:ℝ) ^ (dd j) * Real.sqrt ((block j).card : ℝ)) * Real.sqrt ((block j).card : ℝ) := by
      rw [mul_assoc, hsqsq j]
    rw [e]
    have hs0 := hsq j
    apply mul_le_mul_of_nonneg_right _ hs0.le
    rcases Nat.eq_zero_or_eq_succ_pred (dd j) with h0 | hk
    · rw [h0, pow_zero, one_mul]
      have := hsqle j
      linarith
    · have hmin := Nat.find_min (hex j) (show (dd j).pred < dd j by omega)
      push Not at hmin
      have hp : (2:ℝ) ^ (dd j) = 2 * 2 ^ (dd j).pred := by
        conv_lhs => rw [hk]
        rw [pow_succ]; ring
      rw [hp, mul_assoc]
      linarith
  have hfb : ∀ j, ∃ F G : PEqualNP.MetaComplexity.DMFormula N,
      (∀ x, F.eval x = (block j).toList.all (fun i => x i)) ∧ (∀ x, G.eval x = !F.eval x) ∧
      F.leaves = (block j).toList.length ∧ G.leaves = (block j).toList.length := by
    intro j
    apply PEqualNP.Outside.L_meta_25699.block_formula
    intro h
    have := congrArg List.length h
    rw [Finset.length_toList] at this
    have := (hne j).card_pos
    simp_all
  choose Fb Gb hFb hGb hFl hGl using hfb
  let l0 : List (PEqualNP.MetaComplexity.DMFormula N × PEqualNP.MetaComplexity.DMFormula N × ℕ) :=
    (List.finRange m).map (fun j => (Fb j, Gb j, dd j))
  let D := ∑ j, dd j
  have hdD : ∀ j, dd j ≤ D := fun j =>
    Finset.single_le_sum (f := dd) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hl0ne : l0 ≠ [] := by
    simp only [l0, ne_eq, List.map_eq_nil_iff]
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have hgood : ∀ it ∈ l0, PEqualNP.Outside.L_meta_25699.good it ∧ it.2.2 ≤ D := by
    intro it hit
    simp only [l0, List.mem_map, List.mem_finRange, true_and] at hit
    obtain ⟨j, rfl⟩ := hit
    exact ⟨⟨hGb j, by rw [hGl j, hFl j]⟩, hdD j⟩
  have hkraft : PEqualNP.Outside.L_meta_25699.kraftL D l0 ≤ 2 ^ D := by
    have heq : PEqualNP.Outside.L_meta_25699.kraftL D l0 = ∑ j, 2 ^ (D - dd j) := by
      simp only [PEqualNP.Outside.L_meta_25699.kraftL, l0, List.map_map]
      rw [Fin.sum_univ_def]
      rfl
    rw [heq]
    have hr : (∑ j, (2:ℝ) ^ (D - dd j)) ≤ 2 ^ D := by
      have hterm : ∀ j, (2:ℝ) ^ (D - dd j) ≤ 2 ^ D * (Real.sqrt ((block j).card : ℝ) / V) := by
        intro j
        have h2 : (2:ℝ) ^ D = 2 ^ (D - dd j) * 2 ^ (dd j) := by
          rw [← pow_add, Nat.sub_add_cancel (hdD j)]
        rw [h2, mul_assoc]
        apply le_mul_of_one_le_right (by positivity)
        rw [mul_div_assoc', le_div_iff₀ hVpos, one_mul]
        exact hd1 j
      calc (∑ j, (2:ℝ) ^ (D - dd j)) ≤ ∑ j, 2 ^ D * (Real.sqrt ((block j).card : ℝ) / V) :=
            Finset.sum_le_sum (fun j _ => hterm j)
        _ = 2 ^ D * ((∑ j, Real.sqrt ((block j).card : ℝ)) / V) := by
            rw [← Finset.mul_sum, Finset.sum_div]
        _ = 2 ^ D := by
            rw [show (∑ j, Real.sqrt ((block j).card : ℝ)) = V from rfl, div_self hVpos.ne',
              mul_one]
    exact_mod_cast hr
  obtain ⟨F, hF, hc⟩ := PEqualNP.Outside.L_meta_25699.tree D l0 hl0ne hgood hkraft
  have hcost : PEqualNP.Outside.L_meta_25699.costL l0 = ∑ j, 2 ^ (dd j) * (block j).card := by
    simp only [PEqualNP.Outside.L_meta_25699.costL, l0, List.map_map]
    rw [Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro j _
    simp [hFl j, Finset.length_toList]
  have hcostR : (F.leaves : ℝ) ≤ ∑ j, (2:ℝ) ^ (dd j) * ((block j).card : ℝ) := by
    have := hc
    rw [hcost] at this
    exact_mod_cast this
  have heval : ∀ x, F.eval x = target x := by
    intro x
    rw [hF x]
    simp only [PEqualNP.Outside.L_meta_25699.xorL, l0, List.foldr_map]
    have hb : ∀ j, (Fb j).eval x = decide (∀ i ∈ block j, x i = true) := by
      intro j
      rw [hFb j]
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, decide_eq_true_iff]
      exact ⟨fun h i hi => h i (Finset.mem_toList.mpr hi), fun h i hi => by
        simpa using h i (Finset.mem_toList.mp hi)⟩
    simp only [hb]
    rw [PEqualNP.Outside.L_meta_25699.xor_fold (fun j => decide (∀ i ∈ block j, x i = true))]
    show _ = Nat.testBit _ 0
    rw [Nat.testBit_zero, Finset.card_filter, Fin.sum_univ_def]
    simp
  refine ⟨F, heval, ?_, ?_⟩
  · calc (F.leaves : ℝ) ≤ ∑ j, (2:ℝ) ^ (dd j) * ((block j).card : ℝ) := hcostR
      _ ≤ ∑ j, 2 * V * Real.sqrt ((block j).card : ℝ) := Finset.sum_le_sum (fun j _ => hd2 j)
      _ = 2 * V ^ 2 := by
          rw [← Finset.mul_sum, show (∑ j, Real.sqrt ((block j).card : ℝ)) = V from rfl]; ring
  · rintro ⟨d, hd⟩
    apply le_antisymm _ (low F (fun x _ => heval x))
    have hdd : ∀ j, dd j ≤ d j := fun j => Nat.find_min' (hex j) (hd j).ge
    calc (F.leaves : ℝ) ≤ ∑ j, (2:ℝ) ^ (dd j) * ((block j).card : ℝ) := hcostR
      _ ≤ ∑ j, (2:ℝ) ^ (d j) * ((block j).card : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact pow_le_pow_right₀ (by norm_num) (hdd j)
      _ = ∑ j, V * Real.sqrt ((block j).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [show (2:ℝ) ^ (d j) * ((block j).card : ℝ) =
            ((2:ℝ) ^ (d j) * Real.sqrt ((block j).card : ℝ)) * Real.sqrt ((block j).card : ℝ) by
              rw [mul_assoc, hsqsq j], hd j]
      _ = V ^ 2 := by
          rw [← Finset.mul_sum, show (∑ j, Real.sqrt ((block j).card : ℝ)) = V from rfl]; ring
