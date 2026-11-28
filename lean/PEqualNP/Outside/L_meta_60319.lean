import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60319

noncomputable section

open Classical

private abbrev W (n : Nat) := Finset (Fin n)
private abbrev Edge (n : Nat) := Fin n × Fin n
private abbrev F (n : Nat) := (Fin n → Bool) → Bool

private abbrev bitOf {n : Nat} (i : Fin n) (x : W n) : Bool := decide (i ∈ x)
private abbrev negOf {n : Nat} (i : Fin n) (x : W n) : Bool := !(bitOf i x)
private abbrev sameOf {n : Nat} (e : Edge n) (x : W n) : Bool := bitOf e.1 x == bitOf e.2 x

private abbrev rawW {n : Nat} (E : Finset (Edge n)) : Finset (W n → Bool) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image bitOf ∪
    E.image sameOf ∪ E.image (fun e x => !(sameOf e x))

private abbrev needW {n : Nat} (E : Finset (Edge n)) : Finset (W n → Bool) :=
  Finset.univ.image negOf ∪ E.image (fun e x => negOf e.1 x && negOf e.2 x) ∪
    E.image (fun e x => bitOf e.1 x && negOf e.2 x) ∪ E.image (fun e x => negOf e.1 x && bitOf e.2 x)

private abbrev valF {n : Nat} (f : F n) (u : W n) : Bool := f (fun i => decide (i ∈ u))

private abbrev rawF {n : Nat} (E : Finset (Edge n)) : Finset (F n) :=
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (fun i x => x i) ∪
    E.image (fun e x => x e.1 == x e.2) ∪ E.image (fun e x => xor (x e.1) (x e.2))

private abbrev targetF {n : Nat} (E : Finset (Edge n)) : Finset (F n) :=
  Finset.univ.image (fun i x => !(x i)) ∪
    E.image (fun e x => !(x e.1) && !(x e.2)) ∪ E.image (fun e x => x e.1 && !(x e.2)) ∪
    E.image (fun e x => !(x e.1) && x e.2)

private abbrev compOf {n c : Nat} (color : Fin n → Fin c) (j : Fin c) : W n :=
  Finset.univ.filter (fun i : Fin n => color i = j)

private abbrev lowOf {n c : Nat} (color : Fin n → Fin c) (j : Fin c) : Finset (W n) :=
  Finset.univ.filter (fun x : W n => Disjoint x (compOf color j))

private abbrev overlapOf {n c : Nat} (color : Fin n → Fin c) (w : W n → Nat) (j : Fin c) : Nat :=
  (lowOf color j).sum (fun x => min (w x) (w (x ∪ compOf color j)))

private abbrev distF {n : Nat} (w : W n → Nat) (f g : F n) : Nat :=
  (Finset.univ.filter (fun u : W n => valF f u ≠ valF g u)).sum w

private lemma bankSet_eq {n : Nat} (E : Finset (Edge n)) (S : W n) :
    rawW E ∪ S.image negOf =
    (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
      Finset.univ.image (fun i u => decide (i ∈ u)) ∪
      E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
      E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
      S.image (fun i u => decide (i ∉ u))) := by
  have hbit : (fun (i : Fin n) (u : W n) => bitOf i u) = fun i u => decide (i ∈ u) := rfl
  have hneg : (fun (i : Fin n) (u : W n) => negOf i u) = fun i u => decide (i ∉ u) := by
    funext i u
    by_cases h : i ∈ u <;> simp [h]
  have hsame : (fun (e : Edge n) (u : W n) => sameOf e u) = fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u) := by
    funext e u
    by_cases h1 : e.1 ∈ u <;> by_cases h2 : e.2 ∈ u <;> simp [h1, h2]
  have hnsame : (fun (e : Edge n) (x : W n) => !(sameOf e x)) =
      fun (e : Edge n) (u : W n) => !(decide (e.1 ∈ u ↔ e.2 ∈ u)) := by
    funext e u
    have h := congrFun (congrFun hsame e) u
    exact congrArg (!·) h
  show (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
      Finset.univ.image (fun i u => bitOf i u) ∪
      E.image (fun e u => sameOf e u) ∪
      E.image (fun e u => !(sameOf e u)) ∪
      S.image (fun i u => negOf i u)) = _
  rw [hbit, hneg, hsame, hnsame]

private lemma needW_eq {n : Nat} (E : Finset (Edge n)) :
    needW E = (targetF E).image valF := by
  simp only [Finset.image_union, Finset.image_image]
  rfl

private lemma valid_iff_linear {n c : Nat} (E : Finset (Edge n)) (color : Fin n → Fin c)
    (hE : ∀ e ∈ E, e.1 < e.2) (hsurj : Function.Surjective color)
    (hpart : ∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
      ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z))
    (D : Nat) (w : W n → Nat) :
    (∀ lost : W n → Nat, (∑ x, lost x) < D →
      ∀ (S : W n) (p : Nat),
        let L := (rawW E ∪ S.image negOf).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needW E, ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
    (∀ j, D ≤ overlapOf color w j) ∧
    (∀ f ∈ targetF E, ∀ g ∈ targetF E, f ≠ g → D ≤ distF w f g) ∧
    (∀ f ∈ targetF E, ∀ g ∈ rawF E, D ≤ distF w f g) := by
  cases D with
  | zero =>
    constructor
    · intro _
      exact ⟨fun _ => Nat.zero_le _, fun _ _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => Nat.zero_le _⟩
    · intro _ lost hlt
      exact absurd hlt (Nat.not_lt_zero _)
  | succ d0 =>
    let A : Finset (W n) := Finset.univ.filter (fun u => 0 < w u)
    have hApos : ∀ u ∈ A, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
    have hcrit := PEqualNP.GraphSampleDistance.criterion n c E color hsurj hE hpart A w d0 hApos
    dsimp only at hcrit
    have hfilt : ∀ lost : W n → Nat,
        Finset.univ.filter (fun x => lost x < w x) = A.filter (fun x => lost x < w x) := by
      intro lost
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A]
      constructor
      · intro h; exact ⟨lt_of_le_of_lt (Nat.zero_le _) h, h⟩
      · exact And.right
    have hlhs :
        (∀ lost : W n → Nat, (∑ x, lost x) < d0 + 1 →
          ∀ (S : W n) (p : Nat),
            let L := (rawW E ∪ S.image negOf).toList
            (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
              PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
              C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needW E, ∃ j < L.length + C.size,
                ∀ x ∈ Finset.univ.filter (fun x => lost x < w x),
                  (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
            (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
        (∀ lost : W n → Nat, A.sum lost ≤ d0 →
          ∀ (S : W n) (p : Nat),
            let L := (rawW E ∪ S.image negOf).toList
            (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
              PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
              C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needW E, ∃ j < L.length + C.size,
                ∀ x ∈ A.filter (fun x => lost x < w x),
                  (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
            (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) := by
      constructor
      · intro h lost hsum S p
        let lost' : W n → Nat := fun x => if x ∈ A then lost x else 0
        have hsum' : (∑ x, lost' x) < d0 + 1 := by
          have heq : (∑ x, lost' x) = A.sum lost := by
            simp only [lost', ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
          omega
        have hfeq : Finset.univ.filter (fun x => lost' x < w x) = A.filter (fun x => lost x < w x) := by
          rw [hfilt]
          ext x
          by_cases hx : x ∈ A <;> simp [lost', hx]
        simpa only [hfeq] using h lost' hsum' S p
      · intro h lost hlt S p
        have hsum : A.sum lost ≤ d0 := by
          have hle : A.sum lost ≤ ∑ x, lost x :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          omega
        simpa only [hfilt] using h lost hsum S p
    have hover : ∀ j : Fin c,
        (A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A)).sum
          (fun u => min (w u) (w (u ∪ compOf color j))) = overlapOf color w j := by
      intro j
      apply Finset.sum_subset
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2.1
      · intro u hu hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt, Nat.le_zero] at hnot
        by_cases hw : 0 < w u
        · have hw2 : w (u ∪ compOf color j) = 0 := hnot hw hu
          simp [hw2]
        · have hw1 : w u = 0 := Nat.eq_zero_of_not_pos hw
          simp [hw1]
    have hgap : ∀ f g : F n,
        (A.filter (fun u => valF f u ≠ valF g u)).sum w = distF w f g := by
      intro f g
      apply Finset.sum_subset
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.2
      · intro u hu hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hnot
        by_contra hne
        exact hnot (Nat.pos_of_ne_zero hne) hu
    rw [hlhs]
    have hcrit' :
        (∀ lost : W n → Nat, A.sum lost ≤ d0 →
          ∀ (S : W n) (p : Nat),
            let L := (rawW E ∪ S.image negOf).toList
            (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
              PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
              C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needW E, ∃ j < L.length + C.size,
                ∀ x ∈ A.filter (fun x => lost x < w x),
                  (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
            (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p) ↔
        (∀ j, d0 < (A.filter (fun u => Disjoint u (compOf color j) ∧ u ∪ compOf color j ∈ A)).sum
          (fun u => min (w u) (w (u ∪ compOf color j)))) ∧
        (∀ f ∈ targetF E, ∀ g ∈ targetF E, f ≠ g → d0 < (A.filter (fun u => valF f u ≠ valF g u)).sum w) ∧
        (∀ f ∈ targetF E, ∀ g ∈ rawF E, d0 < (A.filter (fun u => valF f u ≠ valF g u)).sum w) := by
      have hbank : ∀ S : W n,
          (rawW E ∪ S.image negOf).toList =
          (({fun _ : W n => false, fun _ : W n => true} : Finset (W n → Bool)) ∪
            Finset.univ.image (fun i u => decide (i ∈ u)) ∪
            E.image (fun e u => decide (e.1 ∈ u ↔ e.2 ∈ u)) ∪
            E.image (fun e u => !(decide (e.1 ∈ u ↔ e.2 ∈ u))) ∪
            S.image (fun i u => decide (i ∉ u))).toList := fun S => congrArg Finset.toList (bankSet_eq E S)
      have hneed := needW_eq E
      dsimp only
      simp_rw [hbank, hneed]
      exact hcrit
    rw [hcrit']
    simp only [hover, hgap, Nat.succ_le_iff]

private def inCone {α : Type} [Fintype α] (R : Finset (α → ℤ)) (x : α → ℚ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ r ∈ R, 0 ≤ ∑ i, (r i : ℚ) * x i

private def tightKer {α : Type} [Fintype α] (R : Finset (α → ℤ)) (x : α → ℚ) : Submodule ℚ (α → ℚ) :=
  ⟨⟨⟨{ z | (∀ i, x i = 0 → z i = 0) ∧ ∀ r ∈ R, (∑ i, (r i : ℚ) * x i) = 0 → (∑ i, (r i : ℚ) * z i) = 0 },
    by
      rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
      refine ⟨fun i hi => by simp [ha1 i hi, hb1 i hi], fun r hr hrx => ?_⟩
      have hsum : (∑ i, (r i : ℚ) * (a + b) i) = (∑ i, (r i : ℚ) * a i) + (∑ i, (r i : ℚ) * b i) := by
        simp [mul_add, Finset.sum_add_distrib]
      rw [hsum, ha2 r hr hrx, hb2 r hr hrx, add_zero]⟩,
    ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩⟩,
    by
      rintro c a ⟨ha1, ha2⟩
      refine ⟨fun i hi => by simp [ha1 i hi], fun r hr hrx => ?_⟩
      have hsum : (∑ i, (r i : ℚ) * (c • a) i) = c * (∑ i, (r i : ℚ) * a i) := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum, ha2 r hr hrx, mul_zero]⟩

private lemma self_mem_tightKer {α : Type} [Fintype α] (R : Finset (α → ℤ)) (x : α → ℚ) :
    x ∈ tightKer R x :=
  ⟨fun _ h => h, fun _ _ h => h⟩

private lemma prod_abs_le_pow {ι : Type} (s : Finset ι) (f : ι → ℤ) (M : ℕ)
    (hf : ∀ i ∈ s, |f i| ≤ (M : ℤ)) :
    ∏ i ∈ s, |f i| ≤ ((M ^ s.card : ℕ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ', Nat.cast_mul]
    have h1 : |f a| ≤ (M : ℤ) := hf a (Finset.mem_insert_self a s)
    have h2 : ∏ i ∈ s, |f i| ≤ ((M ^ s.card : ℕ) : ℤ) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hnn1 : 0 ≤ ∏ i ∈ s, |f i| := Finset.prod_nonneg (fun i _ => abs_nonneg _)
    have hnn2 : (0 : ℤ) ≤ (M : ℤ) := Nat.cast_nonneg M
    exact mul_le_mul h1 h2 hnn1 hnn2

private lemma det_abs_le_fact_mul_pow {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (M : ℕ)
    (hA : ∀ j k, |A j k| ≤ (M : ℤ)) :
    |A.det| ≤ ((Nat.factorial m * M ^ m : ℕ) : ℤ) := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * ∏ j : Fin m, A (σ j) j|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℤ) * ∏ j : Fin m, A (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ((M ^ m : ℕ) : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        simpa using prod_abs_le_pow Finset.univ (fun j => A (σ j) j) M (fun j _ => hA (σ j) j)
    _ = ((Nat.factorial m * M ^ m : ℕ) : ℤ) := by
        simp [Fintype.card_perm, mul_comm]

private lemma mulVec_cofactor_eq_zero {m : ℕ} (A : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    let w : Fin (m + 1) → ℤ := fun k => (-1 : ℤ) ^ (k : ℕ) * (A.submatrix id k.succAbove).det
    ∀ j0 : Fin m, ∑ k : Fin (m + 1), A j0 k * w k = 0 := by
  intro w j0
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of (fun r c => Fin.cases (A j0 c) (fun j => A j c) r)
  have hdet0 : B.det = 0 := by
    apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j0).symm
    ext k
    rfl
  rw [Matrix.det_succ_row_zero B] at hdet0
  have hterm : ∀ k : Fin (m + 1),
      (-1 : ℤ) ^ (k : ℕ) * B 0 k * (B.submatrix Fin.succ k.succAbove).det = A j0 k * w k := by
    intro k
    have hsub : B.submatrix Fin.succ k.succAbove = A.submatrix id k.succAbove := rfl
    have hb0 : B 0 k = A j0 k := rfl
    rw [hsub, hb0]
    dsimp [w]
    ring
  simpa only [hterm] using hdet0

private lemma extreme_ray_int {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (R : Finset (α → ℤ)) (feat : α → ι → ℚ) (M : ℕ) (hM : 1 ≤ M)
    (hbound : ∀ r ∈ R, ∀ i : α, |r i| ≤ (M : ℤ))
    (hfactor : ∀ r ∈ R, ∃ c : ι → ℚ, ∀ i : α, (r i : ℚ) = ∑ u : ι, c u * feat i u)
    (x : α → ℚ) (hx : inCone R x) (hxne : x ≠ 0)
    (h1 : Module.finrank ℚ (tightKer R x) ≤ 1) :
    ∃ (y : α → ℕ) (lam : ℚ),
      0 < lam ∧ (∀ i, x i = lam * (y i : ℚ)) ∧
      0 < (∑ i, y i) ∧
      (∑ i, y i) ≤ (Fintype.card ι + 1) * Nat.factorial (Fintype.card ι) * M ^ (Fintype.card ι) := by
  let d := Fintype.card ι
  let P : Finset α := Finset.univ.filter (fun i => x i ≠ 0)
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hxne
    funext i
    by_contra hi
    have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  let b := P.card
  have hbpos : 1 ≤ b := Finset.one_le_card.mpr hPne
  let e : Fin b ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let T : Finset (α → ℤ) := R.filter (fun r => (∑ i, (r i : ℚ) * x i) = 0)
  let extP : (Fin b → ℚ) →ₗ[ℚ] (α → ℚ) :=
    { toFun := fun v i => if h : i ∈ P then v (e.symm ⟨i, h⟩) else 0
      map_add' := by
        intro u v; funext i; by_cases h : i ∈ P <;> simp [h]
      map_smul' := by
        intro c v; funext i; by_cases h : i ∈ P <;> simp [h] }
  let L : (Fin b → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun v r => ∑ k : Fin b, (r.1 (e k).1 : ℚ) * v k
      map_add' := by
        intro u v; funext r; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v; funext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring }
  have hsum_ext : ∀ (r : α → ℤ) (v : Fin b → ℚ),
      (∑ i : α, (r i : ℚ) * extP v i) = ∑ k : Fin b, (r (e k).1 : ℚ) * v k := by
    intro r v
    calc
      (∑ i : α, (r i : ℚ) * extP v i) = ∑ i ∈ P, (r i : ℚ) * extP v i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ P)
        intro i _ hi
        simp [extP, hi]
      _ = ∑ i : P, (r i.1 : ℚ) * v (e.symm i) := by
        rw [← Finset.sum_coe_sort P]
        apply Finset.sum_congr rfl
        intro i _
        simp [extP, i.2]
      _ = ∑ k : Fin b, (r (e k).1 : ℚ) * v k := by
        rw [← Equiv.sum_comp e]
        simp
  have hker_map : ∀ v : Fin b → ℚ, v ∈ LinearMap.ker L ↔ extP v ∈ tightKer R x := by
    intro v
    constructor
    · intro hv
      refine ⟨fun i hi => ?_, fun r hr hrx => ?_⟩
      · have hnot : i ∉ P := by simp [P, hi]
        simp [extP, hnot]
      · rw [hsum_ext]
        have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, hrx⟩
        exact congrFun hv ⟨r, hrT⟩
    · intro hv
      funext r
      have hrR : r.1 ∈ R := (Finset.mem_filter.mp r.2).1
      have hrx : (∑ i, (r.1 i : ℚ) * x i) = 0 := (Finset.mem_filter.mp r.2).2
      change ∑ k : Fin b, (r.1 (e k).1 : ℚ) * v k = 0
      rw [← hsum_ext]
      exact hv.2 r.1 hrR hrx
  have hext_inj : Function.Injective extP := by
    intro u v huv
    funext k
    have h := congrFun huv (e k).1
    simp [extP, (e k).2] at h
    exact h
  have hker_le : Module.finrank ℚ (LinearMap.ker L) ≤ 1 := by
    let f : LinearMap.ker L →ₗ[ℚ] tightKer R x :=
      { toFun := fun v => ⟨extP v.1, (hker_map v.1).mp v.2⟩
        map_add' := fun u v => Subtype.ext (extP.map_add u.1 v.1)
        map_smul' := fun c v => Subtype.ext (extP.map_smul c v.1) }
    have hf_inj : Function.Injective f := fun u v huv =>
      Subtype.ext (hext_inj (congrArg Subtype.val huv))
    exact (LinearMap.finrank_le_finrank_of_injective hf_inj).trans h1
  let xP : Fin b → ℚ := fun k => x (e k).1
  have hxP_ne : xP ≠ 0 := by
    intro h0
    have h := congrFun h0 ⟨0, by omega⟩
    exact (Finset.mem_filter.mp (e ⟨0, by omega⟩).2).2 h
  have hxP_ker : xP ∈ LinearMap.ker L := by
    rw [hker_map]
    have heq : extP xP = x := by
      funext i
      by_cases h : i ∈ P
      · simp [extP, xP, h]
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
        simp [extP, P, h]
    rw [heq]
    exact self_mem_tightKer R x
  have hker_eq_span : LinearMap.ker L = Submodule.span ℚ {xP} := by
    have hle : Submodule.span ℚ {xP} ≤ LinearMap.ker L := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact hxP_ker
    have hfr : Module.finrank ℚ (Submodule.span ℚ {xP}) = 1 := finrank_span_singleton hxP_ne
    exact (Submodule.eq_of_le_of_finrank_le hle (hker_le.trans (le_of_eq hfr.symm))).symm
  have hker_dim : Module.finrank ℚ (LinearMap.ker L) = 1 := by
    rw [hker_eq_span, finrank_span_singleton hxP_ne]
  let L1 : (Fin b → ℚ) →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun v u => ∑ k : Fin b, feat (e k).1 u * v k
      map_add' := fun u v => by funext w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        funext w
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring }
  have hker1_le : LinearMap.ker L1 ≤ LinearMap.ker L := by
    intro v hv
    funext r
    have hrR : r.1 ∈ R := (Finset.mem_filter.mp r.2).1
    obtain ⟨c, hc⟩ := hfactor r.1 hrR
    change ∑ k : Fin b, (r.1 (e k).1 : ℚ) * v k = 0
    have hrew : (∑ k : Fin b, (r.1 (e k).1 : ℚ) * v k) =
        ∑ u : ι, c u * (L1 v u) := by
      simp_rw [hc, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      simp only [L1, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hrew]
    apply Finset.sum_eq_zero
    intro u _
    have hvu : L1 v u = 0 := congrFun hv u
    rw [hvu, mul_zero]
  have hb_le : b ≤ d + 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L1
    simp only [Module.finrank_pi, Fintype.card_fin] at hrn
    have hr1 : Module.finrank ℚ (LinearMap.range L1) ≤ d := by
      have h := Submodule.finrank_le (LinearMap.range L1)
      simpa [Module.finrank_pi, d] using h
    have hk1 : Module.finrank ℚ (LinearMap.ker L1) ≤ 1 :=
      (Submodule.finrank_mono hker1_le).trans hker_le
    omega
  cases hbc : b with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      let i0 : α := (e ⟨0, by omega⟩).1
      have hi0P : i0 ∈ P := (e ⟨0, by omega⟩).2
      have hx0pos : 0 < x i0 := lt_of_le_of_ne (hx.1 i0) (Ne.symm (Finset.mem_filter.mp hi0P).2)
      let y : α → ℕ := fun i => if i = i0 then 1 else 0
      refine ⟨y, x i0, hx0pos, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i0
        · subst hi; simp [y]
        · have hnot : i ∉ P := by
            intro hmem
            have hk0 : e.symm ⟨i, hmem⟩ = ⟨0, by omega⟩ := Fin.ext (by omega)
            have heq : (⟨i, hmem⟩ : P) = e ⟨0, by omega⟩ := by
              rw [← hk0]; exact (e.apply_symm_apply ⟨i, hmem⟩).symm
            exact hi (congrArg Subtype.val heq)
          have hxi : x i = 0 := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            exact hnot
          simp [y, hi, hxi]
      · simp [y]
      · have hsum1 : (∑ i : α, y i) = 1 := by simp [y]
        rw [hsum1]
        have h1d : 1 ≤ d + 1 := Nat.succ_le_succ (Nat.zero_le d)
        have h1f : 1 ≤ Nat.factorial d := Nat.factorial_pos d
        have h1p : 1 ≤ M ^ d := Nat.one_le_pow d M hM
        have h12 : 1 ≤ (d + 1) * Nat.factorial d := Nat.mul_pos h1d h1f
        exact Nat.mul_pos h12 h1p
    | succ m' =>
      let m := m' + 1
      have hbm : b = m + 1 := hbc
      have hmd : m ≤ d := by omega
      let rowVec : T → (Fin (m + 1) → ℚ) := fun r k => (r.1 (e (Fin.cast hbm.symm k)).1 : ℚ)
      let Wrow : Submodule ℚ (Fin (m + 1) → ℚ) := Submodule.span ℚ (Set.range rowVec)
      have hker_orth : ∀ v : Fin (m + 1) → ℚ,
          (∀ w ∈ Wrow, dotProduct w v = 0) ↔ (v ∘ Fin.cast hbm) ∈ LinearMap.ker L := by
        intro v
        constructor
        · intro hv
          funext r
          have h := hv (rowVec r) (Submodule.subset_span ⟨r, rfl⟩)
          change ∑ k : Fin b, (r.1 (e k).1 : ℚ) * v (Fin.cast hbm k) = 0
          rw [← Equiv.sum_comp (finCongr hbm.symm)]
          simpa [dotProduct, rowVec, finCongr] using h
        · intro hv w hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
          · rintro _ ⟨r, rfl⟩
            have h := congrFun hv r
            change ∑ k : Fin b, (r.1 (e k).1 : ℚ) * v (Fin.cast hbm k) = 0 at h
            rw [← Equiv.sum_comp (finCongr hbm.symm)] at h
            simpa [dotProduct, rowVec, finCongr] using h
          · simp [dotProduct]
          · intro u1 u2 _ _ h1 h2
            simp [add_dotProduct, h1, h2]
          · intro c u _ hu
            simp [smul_dotProduct, hu]
      obtain ⟨sB, hsB_sub, hsB_span, hsB_ind⟩ := exists_linearIndependent ℚ (Set.range rowVec)
      have hsB_fin : sB.Finite := (Set.finite_range rowVec).subset hsB_sub
      let Fb := hsB_fin.toFinset
      let Bmap : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fb → ℚ) :=
        { toFun := fun v w => dotProduct w.1 v
          map_add' := fun u v => by funext w; simp [dotProduct_add]
          map_smul' := fun c v => by funext w; simp [dotProduct_smul] }
      have hkerB : ∀ v : Fin (m + 1) → ℚ, v ∈ LinearMap.ker Bmap ↔ (v ∘ Fin.cast hbm) ∈ LinearMap.ker L := by
        intro v
        rw [← hker_orth]
        constructor
        · intro hv w hw
          have hw' : w ∈ Submodule.span ℚ sB := by
            rw [hsB_span]; exact hw
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hw'
          · intro u hu
            exact congrFun hv ⟨u, hsB_fin.mem_toFinset.mpr hu⟩
          · simp [dotProduct]
          · intro u1 u2 _ _ h1 h2; simp [add_dotProduct, h1, h2]
          · intro c u _ hu; simp [smul_dotProduct, hu]
        · intro hv
          funext w
          exact hv w.1 (Submodule.subset_span (hsB_sub (hsB_fin.mem_toFinset.mp w.2)))
      have hkerB_dim : Module.finrank ℚ (LinearMap.ker Bmap) = 1 := by
        let eC : (Fin (m + 1) → ℚ) ≃ₗ[ℚ] (Fin b → ℚ) :=
          LinearEquiv.funCongrLeft ℚ ℚ (finCongr hbm)
        have hker_eq : LinearMap.ker Bmap = (LinearMap.ker L).comap eC.toLinearMap := by
          ext v
          exact hkerB v
        have hmap : Submodule.map eC.toLinearMap ((LinearMap.ker L).comap eC.toLinearMap) = LinearMap.ker L :=
          Submodule.map_comap_eq_of_surjective eC.surjective _
        rw [hker_eq]
        have heq := LinearEquiv.finrank_eq (eC.submoduleMap ((LinearMap.ker L).comap eC.toLinearMap))
        rw [hmap] at heq
        exact heq.trans hker_dim
      have hFb_card_ge : m ≤ Fb.card := by
        have hrn := LinearMap.finrank_range_add_finrank_ker Bmap
        simp only [Module.finrank_pi, Fintype.card_fin, hkerB_dim] at hrn
        have hle : Module.finrank ℚ (LinearMap.range Bmap) ≤ Fb.card := by
          have h := Submodule.finrank_le (LinearMap.range Bmap)
          simpa [Module.finrank_pi, Fintype.card_coe] using h
        omega
      have hFb_card_le : Fb.card ≤ m := by
        let xM : Fin (m + 1) → ℚ := fun k => xP (Fin.cast hbm.symm k)
        have hxM_ne : xM ≠ 0 := by
          intro h0
          apply hxP_ne
          funext k
          simpa [xM] using congrFun h0 (Fin.cast hbm k)
        let dotX : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ :=
          { toFun := fun w => dotProduct w xM
            map_add' := fun u v => add_dotProduct u v xM
            map_smul' := fun c u => smul_dotProduct c u xM }
        have hW_le : Wrow ≤ LinearMap.ker dotX := by
          intro w hw
          have hxM_ker : (xM ∘ Fin.cast hbm) ∈ LinearMap.ker L := by
            have heq : xM ∘ Fin.cast hbm = xP := by funext k; simp [xM]
            rw [heq]; exact hxP_ker
          exact (hker_orth xM).mpr hxM_ker w hw
        have hdotX_surj : Function.Surjective dotX := by
          have hex : ∃ k, xM k ≠ 0 := Function.ne_iff.mp hxM_ne
          obtain ⟨k0, hk0⟩ := hex
          intro q
          refine ⟨fun k => if k = k0 then q / xM k0 else 0, ?_⟩
          simp [dotX, dotProduct, hk0]
        have hkerX_dim : Module.finrank ℚ (LinearMap.ker dotX) = m := by
          have hrn := LinearMap.finrank_range_add_finrank_ker dotX
          simp only [Module.finrank_pi, Fintype.card_fin] at hrn
          have hrg : Module.finrank ℚ (LinearMap.range dotX) = 1 := by
            rw [LinearMap.range_eq_top.mpr hdotX_surj, finrank_top, Module.finrank_self]
          omega
        have hW_dim : Module.finrank ℚ Wrow ≤ m :=
          (Submodule.finrank_mono hW_le).trans (le_of_eq hkerX_dim)
        have hFb_ind : LinearIndependent ℚ (fun w : Fb => w.1) := by
          let f : Fb → sB := fun w => ⟨w.1, hsB_fin.mem_toFinset.mp w.2⟩
          have hf_inj : Function.Injective f := fun u v huv =>
            Subtype.ext (congrArg (Subtype.val : sB → _) huv)
          exact hsB_ind.comp f hf_inj
        have hFb_mem : ∀ w : Fb, w.1 ∈ Wrow := fun w =>
          Submodule.subset_span (hsB_sub (hsB_fin.mem_toFinset.mp w.2))
        have hFb_indW : LinearIndependent ℚ (fun w : Fb => (⟨w.1, hFb_mem w⟩ : Wrow)) :=
          LinearIndependent.of_comp Wrow.subtype hFb_ind
        have hle := hFb_indW.fintype_card_le_finrank
        simpa [Fintype.card_coe] using hle.trans hW_dim
      have hFb_card : Fb.card = m := le_antisymm hFb_card_le hFb_card_ge
      let eFb : Fin m ≃ Fb := (Fintype.equivFinOfCardEq (by simp [hFb_card])).symm
      have hrow_ex : ∀ j : Fin m, ∃ r : T, rowVec r = (eFb j).1 := fun j =>
        hsB_sub (hsB_fin.mem_toFinset.mp (eFb j).2)
      let rowT : Fin m → T := fun j => (hrow_ex j).choose
      have hrowT_eq : ∀ j : Fin m, rowVec (rowT j) = (eFb j).1 := fun j => (hrow_ex j).choose_spec
      let A : Matrix (Fin m) (Fin (m + 1)) ℤ :=
        fun j k => (rowT j).1 (e (Fin.cast hbm.symm k)).1
      let w : Fin (m + 1) → ℤ :=
        fun k => (-1 : ℤ) ^ (k : ℕ) * (A.submatrix id k.succAbove).det
      let wQ : Fin (m + 1) → ℚ := fun k => (w k : ℚ)
      have hwQ_ker : (wQ ∘ Fin.cast hbm) ∈ LinearMap.ker L := by
        rw [← hkerB]
        funext u
        let j := eFb.symm u
        have hu : u.1 = rowVec (rowT j) := by
          rw [hrowT_eq j]; simp [j]
        change dotProduct u.1 wQ = 0
        rw [hu]
        have h0 := mulVec_cofactor_eq_zero A j
        have hq : (∑ k : Fin (m + 1), (A j k : ℚ) * (w k : ℚ)) = 0 := by
          exact_mod_cast h0
        simpa [dotProduct, rowVec, A, wQ] using hq
      have hw0_ne : w 0 ≠ 0 := by
        let A0 : Matrix (Fin m) (Fin m) ℚ :=
          fun j i => (A j (Fin.succ i) : ℚ)
        have hA0_inj : LinearMap.ker A0.mulVecLin = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro u hu
          let v : Fin (m + 1) → ℚ := Fin.cons 0 u
          have hv_ker : (v ∘ Fin.cast hbm) ∈ LinearMap.ker L := by
            rw [← hkerB]
            funext f
            let j := eFb.symm f
            have hf : f.1 = rowVec (rowT j) := by rw [hrowT_eq j]; simp [j]
            change dotProduct f.1 v = 0
            rw [hf]
            have hu_j : ∑ i : Fin m, A0 j i * u i = 0 := congrFun hu j
            calc
              dotProduct (rowVec (rowT j)) v = ∑ k : Fin (m + 1), (A j k : ℚ) * v k := rfl
              _ = (A j 0 : ℚ) * v 0 + ∑ i : Fin m, (A j i.succ : ℚ) * v i.succ := Fin.sum_univ_succ _
              _ = 0 + ∑ i : Fin m, A0 j i * u i := by simp [v, A0]
              _ = 0 := by rw [zero_add, hu_j]
          rw [hker_eq_span, Submodule.mem_span_singleton] at hv_ker
          obtain ⟨c, hc⟩ := hv_ker
          have hv0 : v 0 = c * xP (Fin.cast hbm.symm 0) := by
            have h := congrFun hc (Fin.cast hbm.symm 0)
            simpa using h.symm
          have hx0ne : xP (Fin.cast hbm.symm 0) ≠ 0 :=
            (Finset.mem_filter.mp (e (Fin.cast hbm.symm 0)).2).2
          have hc0 : c = 0 := by
            simp only [v, Fin.cons_zero] at hv0
            exact (mul_eq_zero.mp hv0.symm).resolve_right hx0ne
          funext i
          have hvi := congrFun hc (Fin.cast hbm.symm i.succ)
          simp only [hc0, zero_smul, Pi.zero_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, v, Fin.cons_succ] at hvi
          exact hvi.symm
        have hA0_det : A0.det ≠ 0 := by
          intro hdet
          obtain ⟨u, hu_ne, hu_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          have hmem : u ∈ LinearMap.ker A0.mulVecLin := hu_zero
          rw [hA0_inj, Submodule.mem_bot] at hmem
          exact hu_ne hmem
        intro hw0
        apply hA0_det
        have hsub : A0 = RingHom.mapMatrix (Int.castRingHom ℚ) (A.submatrix id (0 : Fin (m + 1)).succAbove) := by
          ext j i
          simp [A0]
        rw [hsub, ← RingHom.map_det]
        have hdet0 : (A.submatrix id (0 : Fin (m + 1)).succAbove).det = 0 := by
          simpa [w] using hw0
        rw [hdet0, map_zero]
      rw [hker_eq_span, Submodule.mem_span_singleton] at hwQ_ker
      obtain ⟨c, hc⟩ := hwQ_ker
      have hc_ne : c ≠ 0 := by
        intro hc0
        have h := congrFun hc (Fin.cast hbm.symm 0)
        simp only [hc0, zero_smul, Pi.zero_apply, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, wQ] at h
        exact hw0_ne (by exact_mod_cast h.symm)
      let y : α → ℕ := fun i => if h : i ∈ P then (w (Fin.cast hbm (e.symm ⟨i, h⟩))).natAbs else 0
      let lam : ℚ := |c⁻¹|
      have hlam_pos : 0 < lam := abs_pos.mpr (inv_ne_zero hc_ne)
      have hw_bound : ∀ k : Fin (m + 1), (w k).natAbs ≤ Nat.factorial d * M ^ d := by
        intro k
        have hA_bd : ∀ j i : Fin m, |(A.submatrix id k.succAbove) j i| ≤ (M : ℤ) := by
          intro j i
          have hrR : (rowT j).1 ∈ R := (Finset.mem_filter.mp (rowT j).2).1
          exact hbound (rowT j).1 hrR _
        have hdet_bd := det_abs_le_fact_mul_pow (A.submatrix id k.succAbove) M hA_bd
        have hw_abs : |w k| = |(A.submatrix id k.succAbove).det| := by
          simp [w, abs_mul]
        have hnat : (w k).natAbs ≤ Nat.factorial m * M ^ m := by
          have hz : ((w k).natAbs : ℤ) ≤ ((Nat.factorial m * M ^ m : ℕ) : ℤ) := by
            rw [← Int.abs_eq_natAbs, hw_abs]
            exact hdet_bd
          exact_mod_cast hz
        exact hnat.trans (Nat.mul_le_mul (Nat.factorial_le hmd) (Nat.pow_le_pow_right hM hmd))
      refine ⟨y, lam, hlam_pos, ?_, ?_, ?_⟩
      · intro i
        by_cases h : i ∈ P
        · have hk := congrFun hc (e.symm ⟨i, h⟩)
          simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, xP, wQ, Equiv.apply_symm_apply] at hk
          have hxi_eq : x i = c⁻¹ * (w (Fin.cast hbm (e.symm ⟨i, h⟩)) : ℚ) := by
            rw [← hk, inv_mul_cancel_left₀ hc_ne]
          have hxi_nn : 0 ≤ x i := hx.1 i
          have habs_nat : |(w (Fin.cast hbm (e.symm ⟨i, h⟩)) : ℚ)| = (y i : ℚ) := by
            simp only [y, h, ↓reduceDIte]
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          calc
            x i = |x i| := (abs_of_nonneg hxi_nn).symm
            _ = |c⁻¹ * (w (Fin.cast hbm (e.symm ⟨i, h⟩)) : ℚ)| := by rw [hxi_eq]
            _ = |c⁻¹| * |(w (Fin.cast hbm (e.symm ⟨i, h⟩)) : ℚ)| := abs_mul _ _
            _ = lam * (y i : ℚ) := by rw [habs_nat]
        · have hxi : x i = 0 := by
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
            exact h
          simp [y, h, hxi]
      · let i0 : α := (e (Fin.cast hbm.symm 0)).1
        have hi0 : i0 ∈ P := (e (Fin.cast hbm.symm 0)).2
        have hy0 : 0 < y i0 := by
          have hcast : Fin.cast hbm (e.symm ⟨i0, hi0⟩) = 0 := by
            simp [i0]
          simp only [y, hi0, ↓reduceDIte, hcast]
          exact Int.natAbs_pos.mpr hw0_ne
        exact lt_of_lt_of_le hy0 (Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
      · calc
          (∑ i : α, y i) = ∑ i ∈ P, y i := by
            symm
            apply Finset.sum_subset (Finset.subset_univ P)
            intro i _ hi
            simp [y, hi]
          _ ≤ ∑ _i ∈ P, (Nat.factorial d * M ^ d) := by
            apply Finset.sum_le_sum
            intro i hi
            simp only [y, hi, ↓reduceDIte]
            exact hw_bound _
          _ = b * (Nat.factorial d * M ^ d) := by simp [b]
          _ ≤ (d + 1) * (Nat.factorial d * M ^ d) := Nat.mul_le_mul_right _ hb_le
          _ = (d + 1) * Nat.factorial d * M ^ d := (mul_assoc _ _ _).symm

private lemma step_boundary {α : Type} [Fintype α] [DecidableEq α]
    (R : Finset (α → ℤ)) (x z : α → ℚ)
    (hx : inCone R x) (hz : z ∈ tightKer R x) (hz_neg : ∃ i, z i < 0) :
    ∃ (t : ℚ), 0 < t ∧ inCone R (x + t • z) ∧ tightKer R (x + t • z) < tightKer R x := by
  let Ineg : Finset α := Finset.univ.filter (fun i => z i < 0)
  let Rneg : Finset (α → ℤ) := R.filter (fun r => (∑ i, (r i : ℚ) * z i) < 0)
  have hIneg : Ineg.Nonempty := by
    obtain ⟨i, hi⟩ := hz_neg
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let S : Finset ℚ :=
    Ineg.image (fun i => x i / (-z i)) ∪
    Rneg.image (fun r => (∑ i, (r i : ℚ) * x i) / (-(∑ i, (r i : ℚ) * z i)))
  have hSne : S.Nonempty := Finset.Nonempty.inl (hIneg.image _)
  let t : ℚ := S.min' hSne
  have ht_mem : t ∈ S := Finset.min'_mem S hSne
  have ht_le : ∀ q ∈ S, t ≤ q := fun q hq => Finset.min'_le S q hq
  have ht_pos : 0 < t := by
    rw [Finset.mem_union] at ht_mem
    rcases ht_mem with h1 | h2
    · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h1
      have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
      have hxi : 0 < x i := lt_of_le_of_ne (hx.1 i) (fun h0 => by
        have := hz.1 i h0.symm; linarith)
      rw [← heq]
      exact div_pos hxi (neg_pos.mpr hzi)
    · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h2
      have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
      have hrz : (∑ i, (r i : ℚ) * z i) < 0 := (Finset.mem_filter.mp hr).2
      have hrx : 0 < ∑ i, (r i : ℚ) * x i := lt_of_le_of_ne (hx.2 r hrR) (fun h0 => by
        have := hz.2 r hrR h0.symm; linarith)
      rw [← heq]
      exact div_pos hrx (neg_pos.mpr hrz)
  have hcone : inCone R (x + t • z) := by
    constructor
    · intro i
      change 0 ≤ x i + t * z i
      by_cases hzi : z i < 0
      · have hmem : x i / (-z i) ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩))
        have hle := ht_le _ hmem
        have hpos : 0 < -z i := neg_pos.mpr hzi
        have hmul : t * (-z i) ≤ x i := (le_div_iff₀ hpos).mp hle
        linarith
      · have hnn : 0 ≤ z i := le_of_not_gt hzi
        nlinarith [hx.1 i]
    · intro r hr
      have hsum : (∑ i, (r i : ℚ) * (x + t • z) i) =
          (∑ i, (r i : ℚ) * x i) + t * (∑ i, (r i : ℚ) * z i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum]
      by_cases hrz : (∑ i, (r i : ℚ) * z i) < 0
      · have hmem : (∑ i, (r i : ℚ) * x i) / (-(∑ i, (r i : ℚ) * z i)) ∈ S :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr, hrz⟩))
        have hle := ht_le _ hmem
        have hpos : 0 < -(∑ i, (r i : ℚ) * z i) := neg_pos.mpr hrz
        have hmul : t * (-(∑ i, (r i : ℚ) * z i)) ≤ ∑ i, (r i : ℚ) * x i := (le_div_iff₀ hpos).mp hle
        linarith
      · have hnn : 0 ≤ ∑ i, (r i : ℚ) * z i := le_of_not_gt hrz
        nlinarith [hx.2 r hr]
  have hsub : tightKer R (x + t • z) ≤ tightKer R x := by
    intro u hu
    refine ⟨fun i hi => hu.1 i ?_, fun r hr hrx => hu.2 r hr ?_⟩
    · simp [hi, hz.1 i hi]
    · have hsum : (∑ i, (r i : ℚ) * (x + t • z) i) =
          (∑ i, (r i : ℚ) * x i) + t * (∑ i, (r i : ℚ) * z i) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro i _; ring
      rw [hsum, hrx, hz.2 r hr hrx]
      ring
  have hlt : tightKer R (x + t • z) < tightKer R x := by
    refine lt_of_le_of_ne hsub ?_
    intro heq
    have hx_in : x ∈ tightKer R (x + t • z) := heq ▸ self_mem_tightKer R x
    rw [Finset.mem_union] at ht_mem
    rcases ht_mem with h1 | h2
    · obtain ⟨i, hi, heqt⟩ := Finset.mem_image.mp h1
      have hzi : z i < 0 := (Finset.mem_filter.mp hi).2
      have hxi : 0 < x i := lt_of_le_of_ne (hx.1 i) (fun h0 => by
        have := hz.1 i h0.symm; linarith)
      have hzero : (x + t • z) i = 0 := by
        change x i + t * z i = 0
        rw [← heqt]
        have hne : z i ≠ 0 := ne_of_lt hzi
        field_simp [hne]
        ring
      exact ne_of_gt hxi (hx_in.1 i hzero)
    · obtain ⟨r, hr, heqt⟩ := Finset.mem_image.mp h2
      have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
      have hrz : (∑ i, (r i : ℚ) * z i) < 0 := (Finset.mem_filter.mp hr).2
      have hrx : 0 < ∑ i, (r i : ℚ) * x i := lt_of_le_of_ne (hx.2 r hrR) (fun h0 => by
        have := hz.2 r hrR h0.symm; linarith)
      have hzero : (∑ i, (r i : ℚ) * (x + t • z) i) = 0 := by
        have hsum : (∑ i, (r i : ℚ) * (x + t • z) i) =
            (∑ i, (r i : ℚ) * x i) + t * (∑ i, (r i : ℚ) * z i) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hsum, ← heqt]
        have hne : (∑ i, (r i : ℚ) * z i) ≠ 0 := ne_of_lt hrz
        field_simp [hne]
        ring
      exact ne_of_gt hrx (hx_in.2 r hrR hzero)
  exact ⟨t, ht_pos, hcone, hlt⟩

private lemma cone_ray_decomp {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (R : Finset (α → ℤ)) (feat : α → ι → ℚ) (M : ℕ) (hM : 1 ≤ M)
    (hbound : ∀ r ∈ R, ∀ i : α, |r i| ≤ (M : ℤ))
    (hfactor : ∀ r ∈ R, ∃ c : ι → ℚ, ∀ i : α, (r i : ℚ) = ∑ u : ι, c u * feat i u) :
    ∀ (K : ℕ) (x : α → ℚ),
      Module.finrank ℚ (tightKer R x) ≤ K → inCone R x → x ≠ 0 →
      ∃ (L : ℕ) (c : Fin L → ℚ) (y : Fin L → α → ℕ),
        (∀ k, 0 < c k) ∧
        (∀ k, inCone R (fun i => (y k i : ℚ))) ∧
        (∀ k, 0 < (∑ i, y k i) ∧ (∑ i, y k i) ≤ (Fintype.card ι + 1) * Nat.factorial (Fintype.card ι) * M ^ (Fintype.card ι)) ∧
        (∀ i, x i = ∑ k, c k * (y k i : ℚ)) := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro x hK hx hxne
    by_cases h1 : Module.finrank ℚ (tightKer R x) ≤ 1
    · obtain ⟨y, lam, hlam, hxy, hypos, hybd⟩ := extreme_ray_int R feat M hM hbound hfactor x hx hxne h1
      have hycone : inCone R (fun i => (y i : ℚ)) := by
        constructor
        · intro i; exact Nat.cast_nonneg _
        · intro r hr
          have hsum : (∑ i, (r i : ℚ) * x i) = lam * (∑ i, (r i : ℚ) * (y i : ℚ)) := by
            simp_rw [hxy, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          have hnn := hx.2 r hr
          rw [hsum] at hnn
          exact nonneg_of_mul_nonneg_right hnn hlam
      refine ⟨1, fun _ => lam, fun _ => y, fun _ => hlam, fun _ => hycone, fun _ => ⟨hypos, hybd⟩, fun i => ?_⟩
      simp [hxy i]
    · have hspan_lt : Submodule.span ℚ {x} < tightKer R x := by
        refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem x (tightKer R x)).mpr (self_mem_tightKer R x)) ?_
        intro heq
        have hfr : Module.finrank ℚ (Submodule.span ℚ {x}) = 1 := finrank_span_singleton hxne
        rw [heq] at hfr
        omega
      have hex_z : ∃ z ∈ tightKer R x, z ∉ Submodule.span ℚ {x} := by
        by_contra h
        push Not at h
        exact ne_of_lt hspan_lt (le_antisymm (le_of_lt hspan_lt) h)
      obtain ⟨z, hz_mem, hz_not⟩ := hex_z
      have hSx_pos : 0 < ∑ i, x i := by
        have hex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hxne
        obtain ⟨i0, hi0⟩ := hex
        have hpos : 0 < x i0 := lt_of_le_of_ne (hx.1 i0) (Ne.symm hi0)
        exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ i0))
      let z' : α → ℚ := z - ((∑ i, z i) / (∑ i, x i)) • x
      have hz'_mem : z' ∈ tightKer R x :=
        Submodule.sub_mem _ hz_mem (Submodule.smul_mem _ _ (self_mem_tightKer R x))
      have hz'_ne : z' ≠ 0 := by
        intro h0
        apply hz_not
        rw [Submodule.mem_span_singleton]
        refine ⟨(∑ i, z i) / (∑ i, x i), ?_⟩
        exact (sub_eq_zero.mp h0).symm
      have hz'_sum : (∑ i, z' i) = 0 := by
        simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hne : (∑ i, x i) ≠ 0 := ne_of_gt hSx_pos
        field_simp [hne]
        ring
      have hz'_neg : ∃ i, z' i < 0 := by
        by_contra h
        push Not at h
        have h0 : ∀ i, z' i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp hz'_sum i (Finset.mem_univ i)
        exact hz'_ne (funext h0)
      have hz'_pos : ∃ i, (-z') i < 0 := by
        by_contra h
        push Not at h
        have h0 : ∀ i, (-z') i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp (by simp [hz'_sum]) i (Finset.mem_univ i)
        exact hz'_ne (funext (fun i => neg_eq_zero.mp (h0 i)))
      obtain ⟨t1, ht1_pos, hx1_cone, hx1_lt⟩ := step_boundary R x z' hx hz'_mem hz'_neg
      obtain ⟨t2, ht2_pos, hx2_cone, hx2_lt⟩ := step_boundary R x (-z') hx (Submodule.neg_mem _ hz'_mem) hz'_pos
      let x1 := x + t1 • z'
      let x2 := x + t2 • (-z')
      have hx1_ne : x1 ≠ 0 := by
        intro h0
        have hsum : (∑ i, x1 i) = ∑ i, x i := by
          simp [x1, Finset.sum_add_distrib, ← Finset.mul_sum, hz'_sum]
        rw [h0] at hsum
        simp at hsum
        linarith
      have hx2_ne : x2 ≠ 0 := by
        intro h0
        have hsum : (∑ i, x2 i) = ∑ i, x i := by
          simp [x2, Finset.sum_add_distrib, ← Finset.mul_sum, hz'_sum]
        rw [h0] at hsum
        simp at hsum
        linarith
      have hK1 : Module.finrank ℚ (tightKer R x1) < K :=
        lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hx1_lt) hK
      have hK2 : Module.finrank ℚ (tightKer R x2) < K :=
        lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hx2_lt) hK
      obtain ⟨L1, c1, y1, hc1, hy1c, hy1b, hx1_eq⟩ := ih _ hK1 x1 le_rfl hx1_cone hx1_ne
      obtain ⟨L2, c2, y2, hc2, hy2c, hy2b, hx2_eq⟩ := ih _ hK2 x2 le_rfl hx2_cone hx2_ne
      let w1 : ℚ := t2 / (t1 + t2)
      let w2 : ℚ := t1 / (t1 + t2)
      have hw1_pos : 0 < w1 := div_pos ht2_pos (add_pos ht1_pos ht2_pos)
      have hw2_pos : 0 < w2 := div_pos ht1_pos (add_pos ht1_pos ht2_pos)
      let c : Fin (L1 + L2) → ℚ := Fin.addCases (fun k => w1 * c1 k) (fun k => w2 * c2 k)
      let y : Fin (L1 + L2) → α → ℕ := Fin.addCases y1 y2
      refine ⟨L1 + L2, c, y, ?_, ?_, ?_, ?_⟩
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro k1; simpa [c] using mul_pos hw1_pos (hc1 k1)
        · intro k2; simpa [c] using mul_pos hw2_pos (hc2 k2)
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro k1; simpa [y] using hy1c k1
        · intro k2; simpa [y] using hy2c k2
      · intro k
        refine Fin.addCases ?_ ?_ k
        · intro k1; simpa [y] using hy1b k1
        · intro k2; simpa [y] using hy2b k2
      · intro i
        rw [Fin.sum_univ_add]
        have h1 : (∑ k : Fin L1, c (Fin.castAdd L2 k) * (y (Fin.castAdd L2 k) i : ℚ)) = w1 * x1 i := by
          rw [hx1_eq i, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          simp [c, y, mul_assoc]
        have h2 : (∑ k : Fin L2, c (Fin.natAdd L1 k) * (y (Fin.natAdd L1 k) i : ℚ)) = w2 * x2 i := by
          rw [hx2_eq i, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          simp [c, y, mul_assoc]
        rw [h1, h2]
        have hden : t1 + t2 ≠ 0 := ne_of_gt (add_pos ht1_pos ht2_pos)
        dsimp [w1, w2, x1, x2]
        field_simp [hden]
        ring

private lemma caratheodory_reduce {α : Type} [Fintype α] [DecidableEq α]
    (P : (α → ℕ) → Prop) (x : α → ℚ) :
    ∀ (L : ℕ) (c : Fin L → ℚ) (y : Fin L → α → ℕ),
      (∀ k, 0 < c k) → (∀ k, P (y k)) → (∀ i, x i = ∑ k, c k * (y k i : ℚ)) →
      ∃ (L' : ℕ) (c' : Fin L' → ℚ) (y' : Fin L' → α → ℕ),
        L' ≤ Fintype.card α ∧
        (∀ k, 0 < c' k) ∧ (∀ k, P (y' k)) ∧ (∀ i, x i = ∑ k, c' k * (y' k i : ℚ)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro c y hc hy hxy
    by_cases hle : L ≤ Fintype.card α
    · exact ⟨L, c, y, hle, hc, hy, hxy⟩
    · have hgt : Fintype.card α < L := Nat.lt_of_not_ge hle
      have hnot_ind : ¬ LinearIndependent ℚ (fun k : Fin L => (fun i : α => (y k i : ℚ))) := by
        intro hind
        have hcard := hind.fintype_card_le_finrank
        simp only [Fintype.card_fin, Module.finrank_pi] at hcard
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot_ind
      obtain ⟨g0, hg0_sum, k_ne, hk_ne⟩ := hnot_ind
      let g : Fin L → ℚ := if 0 < g0 k_ne then g0 else fun k => -g0 k
      have hg_sum : (∑ k : Fin L, g k • (fun i : α => (y k i : ℚ))) = 0 := by
        dsimp [g]
        split_ifs
        · exact hg0_sum
        · simp only [neg_smul, Finset.sum_neg_distrib, hg0_sum, neg_zero]
      have hg_pos : ∃ k : Fin L, 0 < g k := by
        refine ⟨k_ne, ?_⟩
        dsimp [g]
        split_ifs with h
        · exact h
        · exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hk_ne)
      let Gpos : Finset (Fin L) := Finset.univ.filter (fun k => 0 < g k)
      have hGne : Gpos.Nonempty := by
        obtain ⟨k, hk⟩ := hg_pos
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image Gpos (fun k => c k / g k) hGne
      have hgk0 : 0 < g k0 := (Finset.mem_filter.mp hk0_mem).2
      let θ : ℚ := c k0 / g k0
      have hθ_pos : 0 < θ := div_pos (hc k0) hgk0
      let c_new : Fin L → ℚ := fun k => c k - θ * g k
      have hc_new_nn : ∀ k, 0 ≤ c_new k := by
        intro k
        dsimp [c_new]
        by_cases hgk : 0 < g k
        · have hle' : θ ≤ c k / g k := hk0_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk⟩)
          have hmul : θ * g k ≤ c k := (le_div_iff₀ hgk).mp hle'
          linarith
        · have hle0 : g k ≤ 0 := le_of_not_gt hgk
          nlinarith [hc k]
      have hc_new_k0 : c_new k0 = 0 := by
        dsimp [c_new, θ]
        have hne : g k0 ≠ 0 := ne_of_gt hgk0
        field_simp [hne]
        ring
      have hsum_new : ∀ i, x i = ∑ k : Fin L, c_new k * (y k i : ℚ) := by
        intro i
        have hg_i : (∑ k : Fin L, g k * (y k i : ℚ)) = 0 := by
          have h := congrFun hg_sum i
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
        rw [hxy i]
        simp only [c_new, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hg_i, mul_zero, sub_zero]
      let kept : Finset (Fin L) := Finset.univ.filter (fun k => 0 < c_new k)
      have hk0_not : k0 ∉ kept := by
        simp [kept, hc_new_k0]
      have hkept_lt : kept.card < L := by
        have hss : kept ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
          have := Finset.mem_univ k0
          rw [← heq] at this
          exact hk0_not this⟩
        simpa using Finset.card_lt_card hss
      let ek : Fin kept.card ≃ kept := (Fintype.equivFinOfCardEq (Fintype.card_coe kept)).symm
      refine ih kept.card hkept_lt (fun j => c_new (ek j).1) (fun j => y (ek j).1) ?_ ?_ ?_
      · intro j; exact (Finset.mem_filter.mp (ek j).2).2
      · intro j; exact hy (ek j).1
      · intro i
        rw [hsum_new i]
        calc
          (∑ k : Fin L, c_new k * (y k i : ℚ)) = ∑ k ∈ kept, c_new k * (y k i : ℚ) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ kept)
            intro k _ hk
            have h0 : c_new k = 0 := le_antisymm (le_of_not_gt (by simpa [kept] using hk)) (hc_new_nn k)
            simp [h0]
          _ = ∑ k : kept, c_new k.1 * (y k.1 i : ℚ) := (Finset.sum_coe_sort kept _).symm
          _ = ∑ j : Fin kept.card, c_new (ek j).1 * (y (ek j).1 i : ℚ) := (Equiv.sum_comp ek _).symm

private lemma nat_cone_split {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
    (R : Finset (α → ℤ)) (feat : α → ι → ℚ) (M : ℕ) (hM : 1 ≤ M)
    (hbound : ∀ r ∈ R, ∀ i : α, |r i| ≤ (M : ℤ))
    (hfactor : ∀ r ∈ R, ∃ c : ι → ℚ, ∀ i : α, (r i : ℚ) = ∑ u : ι, c u * feat i u) :
    let B_ray := (Fintype.card ι + 1) * Nat.factorial (Fintype.card ι) * M ^ (Fintype.card ι)
    ∀ (N : ℕ) (a : α → ℕ), (∑ i, a i) = N → inCone R (fun i => (a i : ℚ)) →
      ∃ (s : ℕ) (v : Fin s → α → ℕ),
        (∀ i, (∑ g, v g i) = a i) ∧
        ∀ g, 0 < (∑ i, v g i) ∧ (∑ i, v g i) ≤ Fintype.card α * B_ray ∧
          inCone R (fun i => (v g i : ℚ)) := by
  intro B_ray N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a hN ha
    cases N with
    | zero =>
      have ha0 : ∀ i, a i = 0 := fun i =>
        (Finset.sum_eq_zero_iff.mp hN) i (Finset.mem_univ i)
      exact ⟨0, Fin.elim0, fun i => by simp [ha0 i], fun g => Fin.elim0 g⟩
    | succ N' =>
      have hane : (fun i => (a i : ℚ)) ≠ 0 := by
        intro h0
        have ha0 : ∀ i, a i = 0 := fun i => Nat.cast_eq_zero.mp (congrFun h0 i)
        simp [ha0] at hN
      have hα_pos : 1 ≤ Fintype.card α := by
        by_contra h
        have h0 : Fintype.card α = 0 := by omega
        have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
        simp at hN
      obtain ⟨L0, c0, y0, hc0, hy0c, hy0b, hxy0⟩ :=
        cone_ray_decomp R feat M hM hbound hfactor (Fintype.card α) (fun i => (a i : ℚ))
          (by simpa [Module.finrank_pi] using Submodule.finrank_le (tightKer R (fun i => (a i : ℚ))))
          ha hane
      let P_ray : (α → ℕ) → Prop := fun y =>
        inCone R (fun i => (y i : ℚ)) ∧ 0 < (∑ i, y i) ∧ (∑ i, y i) ≤ B_ray
      obtain ⟨L, c, y, hL_le, hc, hyP, hxy⟩ :=
        caratheodory_reduce P_ray (fun i => (a i : ℚ)) L0 c0 y0 hc0 (fun k => ⟨hy0c k, hy0b k⟩) hxy0
      by_cases hge1 : ∃ k0 : Fin L, 1 ≤ c k0
      · obtain ⟨k0, hk0⟩ := hge1
        have hyle : ∀ i, y k0 i ≤ a i := by
          intro i
          have hq : (y k0 i : ℚ) ≤ (a i : ℚ) := by
            rw [hxy i]
            have hterm : (y k0 i : ℚ) ≤ c k0 * (y k0 i : ℚ) := by
              nlinarith [Nat.cast_nonneg (α := ℚ) (y k0 i)]
            have hsingle : c k0 * (y k0 i : ℚ) ≤ ∑ k : Fin L, c k * (y k i : ℚ) :=
              Finset.single_le_sum (fun k _ => mul_nonneg (le_of_lt (hc k)) (Nat.cast_nonneg _)) (Finset.mem_univ k0)
            exact hterm.trans hsingle
          exact_mod_cast hq
        let a' : α → ℕ := fun i => a i - y k0 i
        have ha'_cast : ∀ i, (a' i : ℚ) = (a i : ℚ) - (y k0 i : ℚ) := fun i => Nat.cast_sub (hyle i)
        have ha'_cone : inCone R (fun i => (a' i : ℚ)) := by
          constructor
          · intro i; exact Nat.cast_nonneg _
          · intro r hr
            have hdecomp : ∀ i, (a' i : ℚ) = (c k0 - 1) * (y k0 i : ℚ) +
                ∑ k ∈ Finset.univ.erase k0, c k * (y k i : ℚ) := by
              intro i
              rw [ha'_cast i, hxy i, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
              ring
            have hsum : (∑ i, (r i : ℚ) * (a' i : ℚ)) =
                (c k0 - 1) * (∑ i, (r i : ℚ) * (y k0 i : ℚ)) +
                ∑ k ∈ Finset.univ.erase k0, c k * (∑ i, (r i : ℚ) * (y k i : ℚ)) := by
              simp_rw [hdecomp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              · apply Finset.sum_congr rfl; intro i _; ring
              · rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                apply Finset.sum_congr rfl; intro i _; ring
            rw [hsum]
            apply add_nonneg
            · exact mul_nonneg (sub_nonneg.mpr hk0) ((hyP k0).1.2 r hr)
            · exact Finset.sum_nonneg (fun k _ => mul_nonneg (le_of_lt (hc k)) ((hyP k).1.2 r hr))
        have hN'_lt : (∑ i, a' i) < N' + 1 := by
          have hadd : (∑ i, a' i) + (∑ i, y k0 i) = N' + 1 := by
            rw [← Finset.sum_add_distrib, ← hN]
            apply Finset.sum_congr rfl
            intro i _
            exact Nat.sub_add_cancel (hyle i)
          have hpos := (hyP k0).2.1
          omega
        obtain ⟨s', v', hv'_sum, hv'_ok⟩ := ih (∑ i, a' i) hN'_lt a' rfl ha'_cone
        refine ⟨s' + 1, Fin.cons (y k0) v', ?_, ?_⟩
        · intro i
          rw [Fin.sum_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, hv'_sum i]
          exact Nat.add_sub_of_le (hyle i)
        · intro g
          refine Fin.cases ?_ ?_ g
          · simp only [Fin.cons_zero]
            refine ⟨(hyP k0).2.1, ?_, (hyP k0).1⟩
            calc
              (∑ i, y k0 i) ≤ B_ray := (hyP k0).2.2
              _ = 1 * B_ray := (one_mul B_ray).symm
              _ ≤ Fintype.card α * B_ray := Nat.mul_le_mul_right B_ray hα_pos
          · intro g'
            simpa only [Fin.cons_succ] using hv'_ok g'
      · push Not at hge1
        have hsum_le : (∑ i, a i) ≤ Fintype.card α * B_ray := by
          have hq : ((∑ i, a i : ℕ) : ℚ) ≤ ((Fintype.card α * B_ray : ℕ) : ℚ) := by
            calc
              ((∑ i, a i : ℕ) : ℚ) = ∑ i, (a i : ℚ) := by simp
              _ = ∑ i, ∑ k : Fin L, c k * (y k i : ℚ) := by
                apply Finset.sum_congr rfl; intro i _; exact hxy i
              _ = ∑ k : Fin L, c k * (∑ i, (y k i : ℚ)) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
              _ ≤ ∑ _k : Fin L, (B_ray : ℚ) := by
                apply Finset.sum_le_sum
                intro k _
                have hck : c k ≤ 1 := le_of_lt (hge1 k)
                have hyk : (∑ i, (y k i : ℚ)) ≤ (B_ray : ℚ) := by
                  have h := (hyP k).2.2
                  exact_mod_cast h
                have hnn : 0 ≤ ∑ i, (y k i : ℚ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
                nlinarith
              _ = (L : ℚ) * (B_ray : ℚ) := by simp
              _ ≤ (Fintype.card α : ℚ) * (B_ray : ℚ) := by
                apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL_le) (Nat.cast_nonneg _)
              _ = ((Fintype.card α * B_ray : ℕ) : ℚ) := by simp
          exact_mod_cast hq
        refine ⟨1, fun _ => a, fun i => by simp, fun _ => ?_⟩
        exact ⟨by rw [hN]; exact Nat.succ_pos N', hsum_le, ha⟩

private lemma pick_injOn {n c : Nat} (color : Fin n → Fin c) (w : W n → Nat) (j : Fin c) :
    Set.InjOn (fun x => if w x ≤ w (x ∪ compOf color j) then x else x ∪ compOf color j)
      (lowOf color j) := by
  intro x hx y hy heq
  have hdx : Disjoint x (compOf color j) := (Finset.mem_filter.mp hx).2
  have hdy : Disjoint y (compOf color j) := (Finset.mem_filter.mp hy).2
  have hrec : ∀ z : W n, Disjoint z (compOf color j) →
      (if w z ≤ w (z ∪ compOf color j) then z else z ∪ compOf color j) \ compOf color j = z := by
    intro z hdz
    split_ifs
    · exact Finset.sdiff_eq_self_of_disjoint hdz
    · exact Finset.union_sdiff_cancel_right hdz
  calc
    x = (if w x ≤ w (x ∪ compOf color j) then x else x ∪ compOf color j) \ compOf color j := (hrec x hdx).symm
    _ = (if w y ≤ w (y ∪ compOf color j) then y else y ∪ compOf color j) \ compOf color j := congrArg (· \ compOf color j) heq
    _ = y := hrec y hdy

private lemma int_sub_abs_le {x y H : ℕ} (hx : x ≤ H) (hy : y ≤ H) :
    |(x : ℤ) - (y : ℤ)| ≤ ((max 1 H : ℕ) : ℤ) := by
  have hH : (H : ℤ) ≤ ((max 1 H : ℕ) : ℤ) := Nat.cast_le.mpr (le_max_right 1 H)
  rw [abs_le]
  omega

private theorem main_proof : ∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let overlap := fun (w : W → Nat) (j : Fin c) =>
    (low j).sum (fun x => min (w x) (w (x ∪ comp j)))
  ∀ (m H D : Nat) (q : Fin c → Nat) (B : Fin m → W → Nat),
    D ≤ H → (∀ j, q j ≤ H) → (∀ i, (∑ x, B i x) ≤ H) →
    let count := fun a : Fin m → Nat => ∑ i, a i
    let pool := fun (a : Fin m → Nat) (x : W) => ∑ i, a i * B i x
    let good := fun a : Fin m → Nat =>
      valid (count a * D) (pool a) ∧ ∀ j, count a * q j ≤ overlap (pool a) j
    let d := 2^n + 1
    ∀ a : Fin m → Nat, good a →
      let bound := (Finset.univ.filter (fun i => 0 < a i)).card *
        (d+1) * Nat.factorial d * (max 1 H)^d
      ∃ (s : Nat) (v : Fin s → Fin m → Nat),
        (∀ i, (∑ g, v g i) = a i) ∧
        ∀ g, 0 < count (v g) ∧ count (v g) ≤ bound ∧ good (v g) ∧
          ∀ j, ∀ x ∈ low j,
            let y := x ∪ comp j
            (pool a x ≤ pool a y → pool (v g) x ≤ pool (v g) y) ∧
            (pool a y ≤ pool a x → pool (v g) y ≤ pool (v g) x) := by
  intro n c E color hE hsurj hpart
  dsimp only
  intro m H D q B hDH hqH hBH a hgood
  let count : (Fin m → Nat) → Nat := fun u => ∑ i, u i
  let pool : (Fin m → Nat) → W n → Nat := fun u x => ∑ i, u i * B i x
  let d := 2 ^ n + 1
  let Spos : Finset (Fin m) := Finset.univ.filter (fun i => 0 < a i)
  let α := { i : Fin m // i ∈ Spos }
  let ι := W n ⊕ Unit
  have hcard_ι : Fintype.card ι = d := by
    simp [ι, W, d]
  have hcard_α : Fintype.card α = Spos.card := Fintype.card_coe Spos
  let feat : α → ι → ℚ := fun i => Sum.elim (fun x => (B i.1 x : ℚ)) (fun _ => 1)
  let pick : Fin c → W n → W n := fun j x =>
    if pool a x ≤ pool a (x ∪ compOf color j) then x else x ∪ compOf color j
  let rowFlip1 : (Fin c × W n) → (α → ℤ) := fun p i =>
    (B i.1 (p.2 ∪ compOf color p.1) : ℤ) - (B i.1 p.2 : ℤ)
  let rowFlip2 : (Fin c × W n) → (α → ℤ) := fun p i =>
    (B i.1 p.2 : ℤ) - (B i.1 (p.2 ∪ compOf color p.1) : ℤ)
  let rowOverQ : Fin c → (α → ℤ) := fun j i =>
    (∑ x ∈ lowOf color j, (B i.1 (pick j x) : ℤ)) - (q j : ℤ)
  let rowOverD : Fin c → (α → ℤ) := fun j i =>
    (∑ x ∈ lowOf color j, (B i.1 (pick j x) : ℤ)) - (D : ℤ)
  let rowDist : (F n × F n) → (α → ℤ) := fun p i =>
    (∑ x ∈ Finset.univ.filter (fun u : W n => valF p.1 u ≠ valF p.2 u), (B i.1 x : ℤ)) - (D : ℤ)
  let P1 : Finset (Fin c × W n) :=
    Finset.univ.filter (fun p => p.2 ∈ lowOf color p.1 ∧ pool a p.2 ≤ pool a (p.2 ∪ compOf color p.1))
  let P2 : Finset (Fin c × W n) :=
    Finset.univ.filter (fun p => p.2 ∈ lowOf color p.1 ∧ pool a (p.2 ∪ compOf color p.1) ≤ pool a p.2)
  let PTT : Finset (F n × F n) :=
    (targetF E ×ˢ targetF E).filter (fun p => p.1 ≠ p.2)
  let PTR : Finset (F n × F n) :=
    targetF E ×ˢ rawF E
  let R : Finset (α → ℤ) :=
    P1.image rowFlip1 ∪ P2.image rowFlip2 ∪ Finset.univ.image rowOverQ ∪
    Finset.univ.image rowOverD ∪ PTT.image rowDist ∪ PTR.image rowDist
  let M : ℕ := max 1 H
  have hM : 1 ≤ M := le_max_left 1 H
  have hB_le : ∀ (i : Fin m) (x : W n), B i x ≤ H := fun i x =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans (hBH i)
  have hpick_inj : ∀ j : Fin c, Set.InjOn (pick j) (lowOf color j) :=
    fun j => pick_injOn color (pool a) j
  have hsum_pick_le : ∀ (i : Fin m) (j : Fin c), (∑ x ∈ lowOf color j, B i (pick j x)) ≤ H := by
    intro i j
    have heq : (∑ x ∈ lowOf color j, B i (pick j x)) = ((lowOf color j).image (pick j)).sum (B i) :=
      (Finset.sum_image (hpick_inj j)).symm
    rw [heq]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (hBH i)
  have hR_bound : ∀ r ∈ R, ∀ i : α, |r i| ≤ (M : ℤ) := by
    intro r hr i
    simp only [R, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with (((((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩)
    · exact int_sub_abs_le (hB_le i.1 _) (hB_le i.1 _)
    · exact int_sub_abs_le (hB_le i.1 _) (hB_le i.1 _)
    · simpa only [rowOverQ, ← Nat.cast_sum] using int_sub_abs_le (hsum_pick_le i.1 j) (hqH j)
    · simpa only [rowOverD, ← Nat.cast_sum] using int_sub_abs_le (hsum_pick_le i.1 j) hDH
    · have hle : (Finset.univ.filter (fun u : W n => valF p.1 u ≠ valF p.2 u)).sum (B i.1) ≤ H :=
        (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (hBH i.1)
      simpa only [rowDist, ← Nat.cast_sum] using int_sub_abs_le hle hDH
    · have hle : (Finset.univ.filter (fun u : W n => valF p.1 u ≠ valF p.2 u)).sum (B i.1) ≤ H :=
        (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (hBH i.1)
      simpa only [rowDist, ← Nat.cast_sum] using int_sub_abs_le hle hDH
  have hR_factor : ∀ r ∈ R, ∃ f : ι → ℚ, ∀ i : α, (r i : ℚ) = ∑ u : ι, f u * feat i u := by
    intro r hr
    simp only [R, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with (((((⟨p, _, rfl⟩ | ⟨p, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩)
    · refine ⟨Sum.elim (fun x => (if x = p.2 ∪ compOf color p.1 then (1 : ℚ) else 0) -
        (if x = p.2 then (1 : ℚ) else 0)) (fun _ => 0), fun i => ?_⟩
      rw [Fintype.sum_sum_type]
      simp [rowFlip1, feat, sub_mul, Finset.sum_sub_distrib]
    · refine ⟨Sum.elim (fun x => (if x = p.2 then (1 : ℚ) else 0) -
        (if x = p.2 ∪ compOf color p.1 then (1 : ℚ) else 0)) (fun _ => 0), fun i => ?_⟩
      rw [Fintype.sum_sum_type]
      simp [rowFlip2, feat, sub_mul, Finset.sum_sub_distrib]
    · let img := (lowOf color j).image (pick j)
      refine ⟨Sum.elim (fun x => if x ∈ img then (1 : ℚ) else 0) (fun _ => -(q j : ℚ)), fun i => ?_⟩
      have hsum : (∑ x ∈ lowOf color j, (B i.1 (pick j x) : ℚ)) = ∑ x ∈ img, (B i.1 x : ℚ) :=
        (Finset.sum_image (f := fun x => (B i.1 x : ℚ)) (hpick_inj j)).symm
      rw [Fintype.sum_sum_type]
      simp [rowOverQ, feat, hsum, sub_eq_add_neg]
    · let img := (lowOf color j).image (pick j)
      refine ⟨Sum.elim (fun x => if x ∈ img then (1 : ℚ) else 0) (fun _ => -(D : ℚ)), fun i => ?_⟩
      have hsum : (∑ x ∈ lowOf color j, (B i.1 (pick j x) : ℚ)) = ∑ x ∈ img, (B i.1 x : ℚ) :=
        (Finset.sum_image (f := fun x => (B i.1 x : ℚ)) (hpick_inj j)).symm
      rw [Fintype.sum_sum_type]
      simp [rowOverD, feat, hsum, sub_eq_add_neg]
    · let S := Finset.univ.filter (fun u : W n => valF p.1 u ≠ valF p.2 u)
      refine ⟨Sum.elim (fun x => if x ∈ S then (1 : ℚ) else 0) (fun _ => -(D : ℚ)), fun i => ?_⟩
      dsimp only [rowDist, feat]
      push_cast
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, mul_one,
        ite_mul, one_mul, zero_mul, sub_eq_add_neg]
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro x _; simp [S]
    · let S := Finset.univ.filter (fun u : W n => valF p.1 u ≠ valF p.2 u)
      refine ⟨Sum.elim (fun x => if x ∈ S then (1 : ℚ) else 0) (fun _ => -(D : ℚ)), fun i => ?_⟩
      dsimp only [rowDist, feat]
      push_cast
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, mul_one,
        ite_mul, one_mul, zero_mul, sub_eq_add_neg]
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro x _; simp [S]
  let extA : (α → ℕ) → (Fin m → ℕ) := fun u i => if h : i ∈ Spos then u ⟨i, h⟩ else 0
  have hcount_ext : ∀ u : α → ℕ, count (extA u) = ∑ i : α, u i := by
    intro u
    calc
      (∑ i : Fin m, extA u i) = ∑ i ∈ Spos, extA u i := by
        symm
        apply Finset.sum_subset (Finset.subset_univ Spos)
        intro i _ hi; simp [extA, hi]
      _ = ∑ i : α, u i := by
        rw [← Finset.sum_coe_sort Spos]
        apply Finset.sum_congr rfl; intro i _; simp [extA, i.2]
  have hpool_ext : ∀ (u : α → ℕ) (x : W n), pool (extA u) x = ∑ i : α, u i * B i.1 x := by
    intro u x
    calc
      (∑ i : Fin m, extA u i * B i x) = ∑ i ∈ Spos, extA u i * B i x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ Spos)
        intro i _ hi; simp [extA, hi]
      _ = ∑ i : α, u i * B i.1 x := by
        rw [← Finset.sum_coe_sort Spos]
        apply Finset.sum_congr rfl; intro i _; simp [extA, i.2]
  have ha_ext : extA (fun i : α => a i.1) = a := by
    funext i
    by_cases h : i ∈ Spos
    · simp [extA, h]
    · have h0 : a i = 0 := by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at h
        exact h
      simp [extA, h, h0]
  have hdot_flip1 : ∀ (u : α → ℕ) (p : Fin c × W n),
      (∑ i : α, (rowFlip1 p i : ℚ) * (u i : ℚ)) =
      (pool (extA u) (p.2 ∪ compOf color p.1) : ℚ) - (pool (extA u) p.2 : ℚ) := by
    intro u p
    simp only [rowFlip1, hpool_ext, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
  have hdot_flip2 : ∀ (u : α → ℕ) (p : Fin c × W n),
      (∑ i : α, (rowFlip2 p i : ℚ) * (u i : ℚ)) =
      (pool (extA u) p.2 : ℚ) - (pool (extA u) (p.2 ∪ compOf color p.1) : ℚ) := by
    intro u p
    simp only [rowFlip2, hpool_ext, Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
    congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
  have hdot_overQ : ∀ (u : α → ℕ) (j : Fin c),
      (∑ i : α, (rowOverQ j i : ℚ) * (u i : ℚ)) =
      (∑ x ∈ lowOf color j, (pool (extA u) (pick j x) : ℚ)) - ((count (extA u) * q j : ℕ) : ℚ) := by
    intro u j
    simp only [rowOverQ, Int.cast_sub, Int.cast_sum, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, hcount_ext, Nat.cast_mul, Nat.cast_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      simp only [hpool_ext, Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    · apply Finset.sum_congr rfl; intro i _; ring
  have hdot_overD : ∀ (u : α → ℕ) (j : Fin c),
      (∑ i : α, (rowOverD j i : ℚ) * (u i : ℚ)) =
      (∑ x ∈ lowOf color j, (pool (extA u) (pick j x) : ℚ)) - ((count (extA u) * D : ℕ) : ℚ) := by
    intro u j
    simp only [rowOverD, Int.cast_sub, Int.cast_sum, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, hcount_ext, Nat.cast_mul, Nat.cast_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      simp only [hpool_ext, Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    · apply Finset.sum_congr rfl; intro i _; ring
  have hdot_dist : ∀ (u : α → ℕ) (p : F n × F n),
      (∑ i : α, (rowDist p i : ℚ) * (u i : ℚ)) =
      (distF (pool (extA u)) p.1 p.2 : ℚ) - ((count (extA u) * D : ℕ) : ℚ) := by
    intro u p
    simp only [rowDist, Int.cast_sub, Int.cast_sum, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, hcount_ext, Nat.cast_mul, Nat.cast_sum]
    congr 1
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      simp only [hpool_ext, Nat.cast_sum, Nat.cast_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    · apply Finset.sum_congr rfl; intro i _; ring
  have hgood1 : ∀ lost : W n → Nat, (∑ x, lost x) < count a * D →
      ∀ (S : W n) (p : Nat),
        let L := (rawW E ∪ S.image negOf).toList
        (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
          PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
          C.output < L.length + C.size ∧ C.size ≤ p ∧ ∀ f ∈ needW E, ∃ j < L.length + C.size,
            ∀ x ∈ Finset.univ.filter (fun x => lost x < pool a x),
              (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
        (∀ j, ∃ i ∈ S, color i = j) ∧ n + 3 * E.card - S.card ≤ p := by
    convert hgood.1
  have hgood2 : ∀ j : Fin c, count a * q j ≤ overlapOf color (pool a) j := fun j => by
    convert hgood.2 j
  have ha_lin := (valid_iff_linear E color hE hsurj hpart (count a * D) (pool a)).mp hgood1
  have ha_over_pick : ∀ j : Fin c, (∑ x ∈ lowOf color j, pool a (pick j x)) = overlapOf color (pool a) j := by
    intro j
    apply Finset.sum_congr rfl
    intro x _
    dsimp [pick]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have ha_cone : inCone R (fun i : α => (a i.1 : ℚ)) := by
    constructor
    · intro i; exact Nat.cast_nonneg _
    · intro r hr
      simp only [R, Finset.mem_union, Finset.mem_image] at hr
      rcases hr with (((((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · rw [hdot_flip1, ha_ext]
        have hle : pool a p.2 ≤ pool a (p.2 ∪ compOf color p.1) := (Finset.mem_filter.mp hp).2.2
        have hq : (pool a p.2 : ℚ) ≤ (pool a (p.2 ∪ compOf color p.1) : ℚ) := Nat.cast_le.mpr hle
        linarith
      · rw [hdot_flip2, ha_ext]
        have hle : pool a (p.2 ∪ compOf color p.1) ≤ pool a p.2 := (Finset.mem_filter.mp hp).2.2
        have hq : (pool a (p.2 ∪ compOf color p.1) : ℚ) ≤ (pool a p.2 : ℚ) := Nat.cast_le.mpr hle
        linarith
      · rw [hdot_overQ, ha_ext]
        have hsum : (∑ x ∈ lowOf color j, (pool a (pick j x) : ℚ)) = (overlapOf color (pool a) j : ℚ) := by
          rw [← ha_over_pick j]; simp
        rw [hsum]
        have hq : ((count a * q j : ℕ) : ℚ) ≤ (overlapOf color (pool a) j : ℚ) := Nat.cast_le.mpr (hgood2 j)
        exact sub_nonneg.mpr hq
      · rw [hdot_overD, ha_ext]
        have hsum : (∑ x ∈ lowOf color j, (pool a (pick j x) : ℚ)) = (overlapOf color (pool a) j : ℚ) := by
          rw [← ha_over_pick j]; simp
        rw [hsum]
        have hq : ((count a * D : ℕ) : ℚ) ≤ (overlapOf color (pool a) j : ℚ) := Nat.cast_le.mpr (ha_lin.1 j)
        exact sub_nonneg.mpr hq
      · rw [hdot_dist, ha_ext]
        have hp' := Finset.mem_filter.mp hp
        have hmem := Finset.mem_product.mp hp'.1
        have hq : ((count a * D : ℕ) : ℚ) ≤ (distF (pool a) p.1 p.2 : ℚ) :=
          Nat.cast_le.mpr (ha_lin.2.1 p.1 hmem.1 p.2 hmem.2 hp'.2)
        exact sub_nonneg.mpr hq
      · rw [hdot_dist, ha_ext]
        have hmem := Finset.mem_product.mp hp
        have hq : ((count a * D : ℕ) : ℚ) ≤ (distF (pool a) p.1 p.2 : ℚ) :=
          Nat.cast_le.mpr (ha_lin.2.2 p.1 hmem.1 p.2 hmem.2)
        exact sub_nonneg.mpr hq
  obtain ⟨s, v, hv_sum, hv_ok⟩ :=
    nat_cone_split R feat M hM hR_bound hR_factor (∑ i : α, a i.1) (fun i : α => a i.1) rfl ha_cone
  refine ⟨s, fun g => extA (v g), ?_, ?_⟩
  · intro i
    by_cases h : i ∈ Spos
    · simp only [extA, h, ↓reduceDIte]
      exact hv_sum ⟨i, h⟩
    · have h0 : a i = 0 := by
        simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at h
        exact h
      simp [extA, h, h0]
  · intro g
    obtain ⟨hpos, hbd, hcone⟩ := hv_ok g
    have hflips : ∀ (j : Fin c), ∀ x ∈ lowOf color j,
        (pool a x ≤ pool a (x ∪ compOf color j) → pool (extA (v g)) x ≤ pool (extA (v g)) (x ∪ compOf color j)) ∧
        (pool a (x ∪ compOf color j) ≤ pool a x → pool (extA (v g)) (x ∪ compOf color j) ≤ pool (extA (v g)) x) := by
      intro j x hx
      constructor
      · intro hle
        have hmem : rowFlip1 (j, x) ∈ R := by
          simp only [R, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(j, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hle⟩, rfl⟩))))
        have hnn := hcone.2 _ hmem
        rw [hdot_flip1] at hnn
        have hq : (pool (extA (v g)) x : ℚ) ≤ (pool (extA (v g)) (x ∪ compOf color j) : ℚ) := by linarith
        exact Nat.cast_le.mp hq
      · intro hle
        have hmem : rowFlip2 (j, x) ∈ R := by
          simp only [R, Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(j, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hle⟩, rfl⟩))))
        have hnn := hcone.2 _ hmem
        rw [hdot_flip2] at hnn
        have hq : (pool (extA (v g)) (x ∪ compOf color j) : ℚ) ≤ (pool (extA (v g)) x : ℚ) := by linarith
        exact Nat.cast_le.mp hq
    have hover_pick : ∀ j : Fin c,
        (∑ x ∈ lowOf color j, pool (extA (v g)) (pick j x)) = overlapOf color (pool (extA (v g))) j := by
      intro j
      apply Finset.sum_congr rfl
      intro x hx
      dsimp [pick]
      split_ifs with h
      · exact (min_eq_left ((hflips j x hx).1 h)).symm
      · exact (min_eq_right ((hflips j x hx).2 (le_of_not_ge h))).symm
    have hoverQ : ∀ j : Fin c, count (extA (v g)) * q j ≤ overlapOf color (pool (extA (v g))) j := by
      intro j
      have hmem : rowOverQ j ∈ R := by
        simp only [R, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, Finset.mem_univ j, rfl⟩)))
      have hnn := hcone.2 _ hmem
      rw [hdot_overQ] at hnn
      have hsum : (∑ x ∈ lowOf color j, (pool (extA (v g)) (pick j x) : ℚ)) =
          (overlapOf color (pool (extA (v g))) j : ℚ) := by
        rw [← hover_pick j]; simp
      rw [hsum] at hnn
      exact Nat.cast_le.mp (sub_nonneg.mp hnn)
    have hoverD : ∀ j : Fin c, count (extA (v g)) * D ≤ overlapOf color (pool (extA (v g))) j := by
      intro j
      have hmem : rowOverD j ∈ R := by
        simp only [R, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl (Or.inr ⟨j, Finset.mem_univ j, rfl⟩))
      have hnn := hcone.2 _ hmem
      rw [hdot_overD] at hnn
      have hsum : (∑ x ∈ lowOf color j, (pool (extA (v g)) (pick j x) : ℚ)) =
          (overlapOf color (pool (extA (v g))) j : ℚ) := by
        rw [← hover_pick j]; simp
      rw [hsum] at hnn
      exact Nat.cast_le.mp (sub_nonneg.mp hnn)
    have hdistTT : ∀ f ∈ targetF E, ∀ g' ∈ targetF E, f ≠ g' →
        count (extA (v g)) * D ≤ distF (pool (extA (v g))) f g' := by
      intro f hf g' hg' hne
      have hmem : rowDist (f, g') ∈ R := by
        simp only [R, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨(f, g'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hg'⟩, hne⟩, rfl⟩)
      have hnn := hcone.2 _ hmem
      rw [hdot_dist] at hnn
      exact Nat.cast_le.mp (sub_nonneg.mp hnn)
    have hdistTR : ∀ f ∈ targetF E, ∀ g' ∈ rawF E,
        count (extA (v g)) * D ≤ distF (pool (extA (v g))) f g' := by
      intro f hf g' hg'
      have hmem : rowDist (f, g') ∈ R := by
        simp only [R, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨(f, g'), Finset.mem_product.mpr ⟨hf, hg'⟩, rfl⟩
      have hnn := hcone.2 _ hmem
      rw [hdot_dist] at hnn
      exact Nat.cast_le.mp (sub_nonneg.mp hnn)
    have hval := (valid_iff_linear E color hE hsurj hpart (count (extA (v g)) * D) (pool (extA (v g)))).mpr
      ⟨hoverD, hdistTT, hdistTR⟩
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · change 0 < count (extA (v g))
      rw [hcount_ext]; exact hpos
    · have hbd' : count (extA (v g)) ≤ Spos.card * (d + 1) * Nat.factorial d * M ^ d := by
        rw [hcount_ext]
        simpa only [hcard_α, hcard_ι, mul_assoc] using hbd
      convert hbd'
    · convert hval
    · intro j; convert hoverQ j
    · intro j x hx
      convert hflips j x (by convert hx)

end

end PEqualNP.Outside.L_meta_60319

theorem PEqualNP.Outside.L_meta_60319 : (∀ (n c : Nat) (E : Finset (Fin n × Fin n)) (color : Fin n → Fin c),
  (∀ e ∈ E, e.1 < e.2) → Function.Surjective color →
  (∀ Z : Finset (Fin n), (∀ e ∈ E, e.1 ∈ Z ↔ e.2 ∈ Z) ↔
    ∀ i j, color i = color j → (i ∈ Z ↔ j ∈ Z)) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let same := fun (e : Fin n × Fin n) (x : W) => bit e.1 x == bit e.2 x
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit ∪
    E.image same ∪ E.image (fun e x => !(same e x))
  let need := Finset.univ.image neg ∪ E.image (fun e x => neg e.1 x && neg e.2 x) ∪
    E.image (fun e x => bit e.1 x && neg e.2 x) ∪ E.image (fun e x => neg e.1 x && bit e.2 x)
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ j, ∃ i ∈ S, color i = j) ∧ n+3*E.card-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))
  let comp := fun j : Fin c => Finset.univ.filter (fun i : Fin n => color i = j)
  let low := fun j : Fin c => Finset.univ.filter (fun x : W => Disjoint x (comp j))
  let overlap := fun (w : W → Nat) (j : Fin c) =>
    (low j).sum (fun x => min (w x) (w (x ∪ comp j)))
  ∀ (m H D : Nat) (q : Fin c → Nat) (B : Fin m → W → Nat),
    D ≤ H → (∀ j, q j ≤ H) → (∀ i, (∑ x, B i x) ≤ H) →
    let count := fun a : Fin m → Nat => ∑ i, a i
    let pool := fun (a : Fin m → Nat) (x : W) => ∑ i, a i * B i x
    let good := fun a : Fin m → Nat =>
      valid (count a * D) (pool a) ∧ ∀ j, count a * q j ≤ overlap (pool a) j
    let d := 2^n + 1
    ∀ a : Fin m → Nat, good a →
      let bound := (Finset.univ.filter (fun i => 0 < a i)).card *
        (d+1) * Nat.factorial d * (max 1 H)^d
      ∃ (s : Nat) (v : Fin s → Fin m → Nat),
        (∀ i, (∑ g, v g i) = a i) ∧
        ∀ g, 0 < count (v g) ∧ count (v g) ≤ bound ∧ good (v g) ∧
          ∀ j, ∀ x ∈ low j,
            let y := x ∪ comp j
            (pool a x ≤ pool a y → pool (v g) x ≤ pool (v g) y) ∧
            (pool a y ≤ pool a x → pool (v g) y ≤ pool (v g) x)) :=
  PEqualNP.Outside.L_meta_60319.main_proof
