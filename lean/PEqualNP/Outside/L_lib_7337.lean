import PEqualNP.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators

namespace PEqualNP.Outside.L_lib_7337

abbrev Words (k : ℕ) := Fin k → Fin 3

def diff {k : ℕ} (x y : Words k) : Prop := ∀ i, x i ≠ y i

def valid (k : ℕ) : Finset (Words k × Words k) :=
  Finset.univ.filter (fun p => ∀ i : Fin k, p.1 i ≠ p.2 i)

lemma rectangle {k : ℕ} (A B : Finset (Words k))
    (h : ∀ x ∈ A, ∀ y ∈ B, diff x y) : A.card * B.card ≤ 2^k := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · let X (i : Fin k) := A.image (fun x => x i)
      let Y (i : Fin k) := B.image (fun x => x i)
      have xA : A ⊆ Fintype.piFinset X := by
        intro x hx
        exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hx)
      have yB : B ⊆ Fintype.piFinset Y := by
        intro y hy
        exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image_of_mem _ hy)
      have localBound (i : Fin k) : (X i).card * (Y i).card ≤ 2 := by
        have apart : Disjoint (X i) (Y i) := by
          rw [Finset.disjoint_left]
          intro z hz hz'
          obtain ⟨x,hx,xeq⟩ := Finset.mem_image.mp hz
          obtain ⟨y,hy,yeq⟩ := Finset.mem_image.mp hz'
          exact h x hx y hy i (xeq.trans yeq.symm)
        have below : (X i).card + (Y i).card ≤ 3 := by
          rw [← Finset.card_union_of_disjoint apart]
          simpa using Finset.card_le_univ (X i ∪ Y i)
        have xpos : 0 < (X i).card := by
          obtain ⟨x,hx⟩ := hA
          exact Finset.card_pos.mpr ⟨x i,Finset.mem_image_of_mem _ hx⟩
        have ypos : 0 < (Y i).card := by
          obtain ⟨y,hy⟩ := hB
          exact Finset.card_pos.mpr ⟨y i,Finset.mem_image_of_mem _ hy⟩
        have someOne : (X i).card = 1 ∨ (Y i).card = 1 := by omega
        rcases someOne with one | one <;> simp [one] <;> omega
      calc
        A.card * B.card ≤ (Fintype.piFinset X).card * (Fintype.piFinset Y).card :=
          Nat.mul_le_mul (Finset.card_le_card xA) (Finset.card_le_card yB)
        _ = ∏ i, (X i).card * (Y i).card := by
          rw [Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_mul_distrib]
        _ ≤ ∏ _ : Fin k, (2 : ℕ) := Finset.prod_le_prod' (fun i _ => localBound i)
        _ = 2^k := by simp
    · simp [Finset.not_nonempty_iff_eq_empty.mp hB]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

def off : Finset (Fin 3 × Fin 3) := Finset.univ.filter (fun z => z.1 ≠ z.2)

lemma off_card : off.card = 6 := by decide +kernel

def unpack (k : ℕ) : (Fin k → Fin 3 × Fin 3) ≃ (Words k × Words k) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv f := by
    funext i
    change ((f i).1, (f i).2) = f i
    exact Prod.eta _
  right_inv p := by cases p; rfl

lemma valid_card (k : ℕ) : (valid k).card = 6^k := by
  classical
  have same : valid k = (Fintype.piFinset (fun _ : Fin k => off)).map (unpack k).toEmbedding := by
    ext p
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fintype.mem_piFinset, off]
    constructor
    · intro h
      refine ⟨(unpack k).symm p, ?_, (unpack k).apply_symm_apply p⟩
      simpa [unpack] using h
    · rintro ⟨f,h,rfl⟩
      simpa [unpack] using h
  rw [same, Finset.card_map, Fintype.card_piFinset]
  simp [off_card]

lemma cover_bound {k : ℕ} (R : List (Finset (Words k) × Finset (Words k)))
    (good : ∀ rect ∈ R, ∀ x ∈ rect.1, ∀ y ∈ rect.2, diff x y)
    (cover : ∀ x y : Words k, diff x y → ∃ rect ∈ R, x ∈ rect.1 ∧ y ∈ rect.2) :
    3^k ≤ R.length := by
  classical
  have included : valid k ⊆ R.toFinset.biUnion (fun r => r.1.product r.2) := by
    intro p hp
    have hp' : diff p.1 p.2 := (Finset.mem_filter.mp hp).2
    obtain ⟨r, hr, hx, hy⟩ := cover p.1 p.2 hp'
    exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr, Finset.mem_product.mpr ⟨hx,hy⟩⟩
  have total : 6^k ≤ R.length * 2^k := calc
    6^k = (valid k).card := (valid_card k).symm
    _ ≤ (R.toFinset.biUnion (fun r => r.1.product r.2)).card := Finset.card_le_card included
    _ ≤ ∑ r ∈ R.toFinset, (r.1.product r.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ R.toFinset, (2 : ℕ)^k := Finset.sum_le_sum fun r hr => by
      rw [show (r.1.product r.2).card = r.1.card * r.2.card from Finset.card_product _ _]
      exact rectangle r.1 r.2 (good r (List.mem_toFinset.mp hr))
    _ = R.toFinset.card * 2^k := by simp
    _ ≤ R.length * 2^k := Nat.mul_le_mul_right _ (List.toFinset_card_le R)
  have eqpow : 6^k = 3^k * 2^k := by
    rw [← mul_pow]
    rfl
  rw [eqpow] at total
  exact Nat.le_of_mul_le_mul_right total (by positivity)


def entry (K : Type) [Zero K] [One K] (x y : Fin 3) : K := if x = y then 0 else 1

def row (K : Type) [CommSemiring K] {k : ℕ} (x : Words k) (y : Words k) : K :=
  ∏ i : Fin k, entry K (x i) (y i)

lemma product_delta {K I A : Type} [CommSemiring K] [Fintype I] [DecidableEq A]
    (x y : I → A) [Decidable (x = y)] :
    (∏ i, if x i = y i then (1 : K) else 0) = if x = y then 1 else 0 := by
  classical
  by_cases same : x = y
  · subst y
    simp
  · have differs : ∃ i, x i ≠ y i := by
      by_contra! eq
      exact same (funext eq)
    obtain ⟨i,hi⟩ := differs
    rw [if_neg same]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma independent_of_dual {K I V : Type} [Field K] [AddCommGroup V] [Module K V]
    [DecidableEq I] (v : I → V) (dual : I → V →ₗ[K] K)
    (delta : ∀ i j, dual i (v j) = if j = i then 1 else 0) : LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s c vanish i hi
  have checked := congrArg (dual i) vanish
  simp only [map_sum, map_smul, map_zero, smul_eq_mul, delta] at checked
  simpa [mul_ite, hi] using checked

def three (a : Fin 2) : Fin 3 := ⟨a.val, by omega⟩

def liftWord {k : ℕ} (u : Fin k → Fin 2) : Words k := fun i => three (u i)

def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

def prefix2 {k : ℕ} (u : Fin k → Fin 2) : Words k → ZMod 2 := row (ZMod 2) (liftWord u)

def weight2 (x : Fin 3) (b : Fin 2) : ZMod 2 := if x.val = 2 ∨ x.val = b.val then 1 else 0

lemma point2 : ∀ a b : Fin 2, entry (ZMod 2) (three a) (three (flip b)) =
    if a = b then 1 else 0 := by decide +kernel

lemma sum2 : ∀ x y : Fin 3, (∑ b : Fin 2, weight2 x b * entry (ZMod 2) (three b) y) =
    entry (ZMod 2) x y := by decide +kernel

lemma prefix2_independent (k : ℕ) : LinearIndependent (ZMod 2) (@prefix2 k) := by
  apply independent_of_dual _ (fun u => LinearMap.proj (liftWord (fun i => flip (u i))))
  intro a b
  change (∏ i : Fin k, entry (ZMod 2) (three (b i)) (three (flip (a i)))) =
    if b = a then 1 else 0
  simp only [point2]
  exact product_delta b a

lemma row2_expand {k : ℕ} (x : Words k) : row (ZMod 2) x =
    ∑ u : Fin k → Fin 2, (∏ i : Fin k, weight2 (x i) (u i)) • prefix2 u := by
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    row (ZMod 2) x y = ∏ i : Fin k, ∑ d : Fin 2, weight2 (x i) d * entry (ZMod 2) (three d) (y i) := by
      simp only [sum2, row]
    _ = ∑ u : Fin k → Fin 2, ∏ i : Fin k, weight2 (x i) (u i) * entry (ZMod 2) (three (u i)) (y i) := by
      simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 2))
        (fun (i : Fin k) d => weight2 (x i) d * entry (ZMod 2) (three d) (y i))).symm
    _ = ∑ u : Fin k → Fin 2, (∏ i : Fin k, weight2 (x i) (u i)) * prefix2 u y := by
      simp only [Finset.prod_mul_distrib, prefix2, row, liftWord]

lemma rank2 (k : ℕ) : Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2) (Set.range (@row (ZMod 2) _ k))) = 2^k := by
  have spanEq : Submodule.span (ZMod 2) (Set.range (@row (ZMod 2) _ k)) =
      Submodule.span (ZMod 2) (Set.range (@prefix2 k)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      rw [row2_expand]
      exact Submodule.sum_mem _ (fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,rfl⟩))
    · apply Submodule.span_mono
      rintro _ ⟨u,rfl⟩
      exact ⟨liftWord u,rfl⟩
  rw [spanEq, finrank_span_eq_card (prefix2_independent k)]
  simp

def invert3 (a b : Fin 3) : ZMod 3 := if a = b then 1 else 2

lemma sum3 : ∀ a c : Fin 3, (∑ b : Fin 3, invert3 c b * entry (ZMod 3) a b) =
    if a = c then 1 else 0 := by decide +kernel

def dual3 {k : ℕ} (u : Words k) : (Words k → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
  ∑ v : Words k, (∏ i : Fin k, invert3 (u i) (v i)) • LinearMap.proj v

lemma dual3_row {k : ℕ} (u v : Words k) : dual3 u (row (ZMod 3) v) =
    if v = u then 1 else 0 := by
  simp only [dual3, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply, row]
  simp_rw [← Finset.prod_mul_distrib]
  calc
    (∑ z : Words k, ∏ i : Fin k, invert3 (u i) (z i) * entry (ZMod 3) (v i) (z i)) =
        ∏ i : Fin k, ∑ b : Fin 3, invert3 (u i) b * entry (ZMod 3) (v i) b := by
      simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin 3))
        (fun (i : Fin k) b => invert3 (u i) b * entry (ZMod 3) (v i) b))
    _ = if v = u then 1 else 0 := by
      simp only [sum3]
      exact product_delta v u

lemma rank3 (k : ℕ) : Module.finrank (ZMod 3)
    (Submodule.span (ZMod 3) (Set.range (@row (ZMod 3) _ k))) = 3^k := by
  rw [finrank_span_eq_card (independent_of_dual _ dual3 dual3_row)]
  simp


end PEqualNP.Outside.L_lib_7337

open PEqualNP.Outside.L_lib_7337 in
theorem PEqualNP.Outside.L_lib_7337 : (∀ (k : ℕ),
  let neq3 (x y : Fin k → Fin 3) : Prop := ∀ i : Fin k, x i ≠ y i
  let validPairs : Finset ((Fin k → Fin 3) × (Fin k → Fin 3)) :=
    (Finset.univ : Finset ((Fin k → Fin 3) × (Fin k → Fin 3))).filter (fun p => ∀ i : Fin k, p.1 i ≠ p.2 i)
  let row2 (x : Fin k → Fin 3) : (Fin k → Fin 3) → ZMod 2 :=
    fun y => (Finset.univ : Finset (Fin k)).prod (fun i : Fin k => if x i = y i then (0 : ZMod 2) else (1 : ZMod 2))
  let row3 (x : Fin k → Fin 3) : (Fin k → Fin 3) → ZMod 3 :=
    fun y => (Finset.univ : Finset (Fin k)).prod (fun i : Fin k => if x i = y i then (0 : ZMod 3) else (1 : ZMod 3))
  (∀ A B : Finset (Fin k → Fin 3),
    (∀ x ∈ A, ∀ y ∈ B, neq3 x y) → A.card * B.card ≤ 2 ^ k) ∧
  (validPairs.card = 6 ^ k) ∧
  (∀ R : List (Finset (Fin k → Fin 3) × Finset (Fin k → Fin 3)),
    (∀ rect ∈ R, ∀ x ∈ rect.1, ∀ y ∈ rect.2, neq3 x y) →
    (∀ x y : Fin k → Fin 3, neq3 x y → ∃ rect ∈ R, x ∈ rect.1 ∧ y ∈ rect.2) →
    3 ^ k ≤ R.length) ∧
  (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range row2)) = 2 ^ k) ∧
  (Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (Set.range row3)) = 3 ^ k)) := by
  intro k
  exact ⟨rectangle, valid_card k, cover_bound, rank2 k, rank3 k⟩
