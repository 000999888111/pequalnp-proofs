import Mathlib



namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def CoversPairs (A B : Finset α) : Prop := ∀ i, i ∈ A ∨ i ∈ B

theorem cover_union (A B : Finset α) (h : CoversPairs A B) : A ∪ B = univ := by
  ext i
  simp only [mem_union,mem_univ,iff_true]
  exact h i

theorem cover_card (A B : Finset α) (h : CoversPairs A B) :
    A.card + B.card = Fintype.card α + (A ∩ B).card := by
  have e := card_union_add_card_inter A B
  rw [cover_union A B h,card_univ] at e
  omega

theorem cover_exact (A B : Finset α) (h : CoversPairs A B)
    (size : A.card + B.card ≤ Fintype.card α) : A = univ \ B := by
  have empty : A ∩ B = ∅ := card_eq_zero.mp (by have := cover_card A B h;omega)
  ext i
  simp only [mem_sdiff,mem_univ,true_and]
  constructor
  · intro ha hb
    have hi : i ∈ A ∩ B := mem_inter.mpr ⟨ha,hb⟩
    simpa [empty] using hi
  · intro hb
    exact (h i).resolve_right hb

def price (L H w : α → ℕ) (t : ℚ) (A B : Finset α) : ℚ :=
  (A.sum L + B.sum H : ℕ) + t*(B.sum w : ℕ)

theorem sum_weight_lower (M : ℕ) (L : α → ℕ) (h : ∀ i, M ≤ L i) (A : Finset α) :
    M*A.card ≤ A.sum L := by
  calc
    M*A.card = ∑ _i ∈ A, M := by simp [Nat.mul_comm]
    _ ≤ A.sum L := sum_le_sum (fun i _ => h i)

theorem large_weight_exact (M : ℕ) (L H w : α → ℕ)
    (left : ∀ i, M ≤ L i) (right : ∀ i, M ≤ H i)
    (leftTotal : (univ.sum L) < M*(Fintype.card α+1))
    (rightTotal : (univ.sum H) < M*(Fintype.card α+1))
    (t : ℚ) (A B : Finset α) (cover : CoversPairs A B)
    (optLeft : price L H w t A B ≤ price L H w t univ ∅)
    (optRight : price L H w t A B ≤ price L H w t ∅ univ) :
    A = univ \ B := by
  apply cover_exact A B cover
  by_contra large
  have count : Fintype.card α+1 ≤ A.card+B.card := by omega
  have lower : M*(Fintype.card α+1) ≤ A.sum L+B.sum H := by
    have la := sum_weight_lower M L left A
    have lb := sum_weight_lower M H right B
    calc
      M*(Fintype.card α+1) ≤ M*(A.card+B.card) := Nat.mul_le_mul_left _ count
      _ = M*A.card+M*B.card := Nat.mul_add _ _ _
      _ ≤ A.sum L+B.sum H := Nat.add_le_add la lb
  have lowerQ : (M*(Fintype.card α+1) : ℕ) ≤ (A.sum L+B.sum H : ℕ) := lower
  by_cases ht : 0 ≤ t
  · have nonneg : 0 ≤ t*((B.sum w : ℕ) : ℚ) := mul_nonneg ht (Nat.cast_nonneg _)
    have totalQ : ((univ.sum L : ℕ) : ℚ) < (M*(Fintype.card α+1) : ℕ) := by exact_mod_cast leftTotal
    have lowQ : ((M*(Fintype.card α+1) : ℕ) : ℚ) ≤ (A.sum L+B.sum H : ℕ) := by exact_mod_cast lower
    simp only [price,sum_empty,Nat.add_zero, Nat.cast_zero,mul_zero,add_zero] at optLeft
    linarith
  · have sub : B.sum w ≤ univ.sum w := sum_le_sum_of_subset_of_nonneg (subset_univ B) (by intros;omega)
    have subQ : ((B.sum w : ℕ) : ℚ) ≤ ((univ.sum w : ℕ) : ℚ) := by exact_mod_cast sub
    have mul : t*((univ.sum w : ℕ) : ℚ) ≤ t*((B.sum w : ℕ) : ℚ) := mul_le_mul_of_nonpos_left subQ (le_of_not_ge ht)
    have totalQ : ((univ.sum H : ℕ) : ℚ) < (M*(Fintype.card α+1) : ℕ) := by exact_mod_cast rightTotal
    have lowQ : ((M*(Fintype.card α+1) : ℕ) : ℚ) ≤ (A.sum L+B.sum H : ℕ) := by exact_mod_cast lower
    simp only [price,sum_empty,Nat.zero_add] at optRight
    linarith

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def thresholdCost (β : α → ℚ) (w : α → ℕ) (t : ℚ) (X : Finset α) : ℚ :=
  ∑ i ∈ X, (w i : ℚ)*(t-β i)

def baseline (β : α → ℚ) (w : α → ℕ) (t : ℚ) : ℚ :=
  ∑ i, (w i : ℚ)*min 0 (t-β i)

def Thresholds (β : α → ℚ) (t : ℚ) (X : Finset α) : Prop :=
  (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X)

theorem term_bound (a t β : ℚ) (ha : 0 ≤ a) (p : Prop) [Decidable p] :
    a*min 0 (t-β) ≤ if p then a*(t-β) else 0 := by
  split_ifs
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) ha
  · exact mul_nonpos_of_nonneg_of_nonpos ha (min_le_left _ _)

theorem term_eq (a t β : ℚ) (ha : 0 < a) (p : Prop) [Decidable p] :
    a*min 0 (t-β) = (if p then a*(t-β) else 0) ↔
      (t < β → p) ∧ (β < t → ¬p) := by
  by_cases hp : p
  · simp only [hp,ite_true,implies_true,not_true_eq_false,imp_false,true_and,not_lt]
    constructor
    · intro h
      have he := mul_left_cancel₀ (ne_of_gt ha) h
      have hm := min_le_left (0 : ℚ) (t-β)
      rw [he] at hm
      linarith
    · intro ht
      rw [min_eq_right (sub_nonpos.mpr ht)]
  · simp only [hp,ite_false,imp_false,not_lt,not_false_eq_true,implies_true,and_true]
    constructor
    · intro h
      have he : min 0 (t-β) = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt ha)
      have hm := min_le_right (0 : ℚ) (t-β)
      rw [he] at hm
      linarith
    · intro ht
      rw [min_eq_left (sub_nonneg.mpr ht),mul_zero]

theorem cost_as_terms (β : α → ℚ) (w : α → ℕ) (t : ℚ) (X : Finset α) :
    thresholdCost β w t X = ∑ i, if i ∈ X then (w i : ℚ)*(t-β i) else 0 := by
  simp [thresholdCost]

theorem threshold_bound (β : α → ℚ) (w : α → ℕ) (t : ℚ) (X : Finset α) :
    baseline β w t ≤ thresholdCost β w t X := by
  rw [cost_as_terms]
  exact sum_le_sum (fun i _ => term_bound (w i) t (β i) (Nat.cast_nonneg _) (i∈X))

theorem threshold_equal (β : α → ℚ) (w : α → ℕ) (hw : ∀ i, 0 < w i) (t : ℚ) (X : Finset α) :
    baseline β w t = thresholdCost β w t X ↔ Thresholds β t X := by
  rw [cost_as_terms]
  have bounds : ∀ i ∈ (univ : Finset α), (w i : ℚ)*min 0 (t-β i) ≤
      if i∈X then (w i : ℚ)*(t-β i) else 0 :=
    fun i _ => term_bound (w i) t (β i) (Nat.cast_nonneg _) (i∈X)
  change (∑ i, (w i : ℚ)*min 0 (t-β i)) = _ ↔ _
  rw [sum_eq_sum_iff_of_le bounds]
  simp only [mem_univ,true_implies]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro i hi;exact ((term_eq (w i) t (β i) (by exact_mod_cast hw i) (i∈X)).mp (h i)).1 hi
    · intro i hi;exact ((term_eq (w i) t (β i) (by exact_mod_cast hw i) (i∈X)).mp (h i)).2 hi
  · rintro ⟨lo,hi⟩ i
    exact (term_eq (w i) t (β i) (by exact_mod_cast hw i) (i∈X)).mpr ⟨lo i,hi i⟩

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem allocate_blocks (rep : α → α) (idem : ∀ i, rep (rep i) = rep i)
    (cost : α → ℤ) (h : α → ℚ)
    (blockSum : ∀ r, rep r = r →
      ∑ i ∈ univ.filter (fun i => rep i = r), h i = (cost r : ℚ)) :
    ∃ z : α → ℤ, ∀ X : Finset α,
      (∀ i j, rep i = rep j → i ∈ X → j ∈ X) →
      ∑ i ∈ X, (z i : ℚ) = ∑ i ∈ X, h i := by
  classical
  let z : α → ℤ := fun i => if rep i = i then cost i else 0
  refine ⟨z,?_⟩
  intro X closed
  have maps : ∀ i ∈ X, rep i ∈ X.image rep := fun i hi => mem_image.mpr ⟨i,hi,rfl⟩
  rw [←sum_fiberwise_of_maps_to maps (fun i => (z i : ℚ)),←sum_fiberwise_of_maps_to maps h]
  apply sum_congr rfl
  intro r hr
  obtain ⟨i,hi,eq⟩ := mem_image.mp hr
  have fixed : rep r = r := by rw [←eq,idem]
  have rX : r ∈ X := closed i r (eq.trans fixed.symm) hi
  have fiber : X.filter (fun j => rep j=r) = univ.filter (fun j => rep j=r) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · exact And.right
    · intro hj
      exact ⟨closed r j (fixed.trans hj.symm) rX,hj⟩
  rw [fiber,blockSum r fixed]
  calc
    ∑ j ∈ univ.filter (fun j => rep j=r), (z j : ℚ) = (z r : ℚ) := by
      apply sum_eq_single r
      · intro j hj ne
        have ej := (mem_filter.mp hj).2
        have nf : rep j ≠ j := by intro fj;exact ne (fj.symm.trans ej)
        simp [z,nf]
      · intro no
        exact (no (mem_filter.mpr ⟨mem_univ _,fixed⟩)).elim
    _ = cost r := by simp [z,fixed]

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [LinearOrder α]

noncomputable def block (R : α → α → Prop) (i : α) : Finset α :=
  univ.filter (fun j => R i j ∧ R j i)

theorem block_self (R : α → α → Prop) (refl : ∀ i, R i i) (i : α) : i ∈ block R i := by
  simp [block,refl]

theorem block_equal (R : α → α → Prop) (trans : ∀ i j k, R i j → R j k → R i k)
    (i j : α) (ij : R i j) (ji : R j i) : block R i = block R j := by
  ext a
  simp only [block,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨ia,ai⟩ => ⟨trans _ _ _ ji ia,trans _ _ _ ai ij⟩,
    fun ⟨ja,aj⟩ => ⟨trans _ _ _ ij ja,trans _ _ _ aj ji⟩⟩

noncomputable def representative (R : α → α → Prop) (refl : ∀ i, R i i) (i : α) : α :=
  (block R i).min' ⟨i,block_self R refl i⟩

theorem rep_related (R : α → α → Prop) (refl : ∀ i, R i i) (i : α) :
    R i (representative R refl i) ∧ R (representative R refl i) i := by
  have h := min'_mem (block R i) ⟨i,block_self R refl i⟩
  exact (mem_filter.mp h).2

theorem rep_same (R : α → α → Prop) (refl : ∀ i, R i i)
    (trans : ∀ i j k, R i j → R j k → R i k) (i j : α) :
    representative R refl i = representative R refl j ↔ R i j ∧ R j i := by
  constructor
  · intro eq
    obtain ⟨ir,ri⟩ := rep_related R refl i
    obtain ⟨jr,rj⟩ := rep_related R refl j
    rw [eq] at ir ri
    exact ⟨trans _ _ _ ir rj,trans _ _ _ jr ri⟩
  · rintro ⟨ij,ji⟩
    unfold representative
    congr 1
    exact block_equal R trans i j ij ji

theorem integer_charges (R : α → α → Prop) (refl : ∀ i, R i i)
    (trans : ∀ i j k, R i j → R j k → R i k) (β : α → ℚ) (w : α → ℕ)
    (same : ∀ i j, R i j → β i = β j)
    (integral : ∀ i, ∃ z : ℤ, (z : ℚ) = β i * ((block R i).sum w : ℕ)) :
    ∃ z : α → ℤ, ∀ X : Finset α, (∀ i j, R i j → i∈X → j∈X) →
      ∑ i ∈ X, (z i : ℚ) = ∑ i ∈ X, β i*(w i : ℚ) := by
  classical
  choose cost cost_eq using integral
  let rep := representative R refl
  have idem : ∀ i, rep (rep i) = rep i := by
    intro i
    exact (rep_same R refl trans (rep i) i).mpr (rep_related R refl i).symm
  have sums : ∀ r, rep r = r →
      ∑ i ∈ univ.filter (fun i => rep i = r), β i*(w i : ℚ) = (cost r : ℚ) := by
    intro r fixed
    have fiber : univ.filter (fun i => rep i = r) = block R r := by
      ext i
      simp only [block,mem_filter,mem_univ,true_and]
      rw [←fixed,rep_same R refl trans,fixed]
      exact and_comm
    rw [fiber,cost_eq r]
    calc
      ∑ i ∈ block R r, β i*(w i : ℚ) = ∑ i ∈ block R r, β r*(w i : ℚ) := by
        apply sum_congr rfl
        intro i hi
        rw [same r i (mem_filter.mp hi).2.1]
      _ = β r*((block R r).sum w : ℕ) := by rw [Nat.cast_sum,mul_sum]
  obtain ⟨z,hz⟩ := allocate_blocks rep idem cost (fun i => β i*(w i : ℚ)) sums
  refine ⟨z,?_⟩
  intro X closed
  apply hz X
  intro i j eq hi
  exact closed i j ((rep_same R refl trans i j).mp eq).1 hi

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem positive_weights (z : α → ℤ) :
    ∃ M : ℕ, ∃ L H : α → ℕ,
      (∀ i, 0 < L i ∧ 0 < H i ∧ M ≤ L i ∧ M ≤ H i) ∧
      (univ.sum L < M*(Fintype.card α+1)) ∧
      (univ.sum H < M*(Fintype.card α+1)) ∧
      ∀ i, (L i : ℚ) - (H i : ℚ) = z i := by
  classical
  have bound (v : ℤ) : v.toNat ≤ v.natAbs := by cases v <;> simp
  let total := ∑ i, (z i).natAbs
  let M := total+1
  let L : α → ℕ := fun i => M+(z i).toNat
  let H : α → ℕ := fun i => M+(-z i).toNat
  have lm : ∀ i, M ≤ L i := fun i => Nat.le_add_right _ _
  have hm : ∀ i, M ≤ H i := fun i => Nat.le_add_right _ _
  have mp : 0 < M := by dsimp [M];omega
  refine ⟨M,L,H,?_,?_,?_,?_⟩
  · intro i;exact ⟨lt_of_lt_of_le mp (lm i),lt_of_lt_of_le mp (hm i),lm i,hm i⟩
  · have bounds : ∑ i, (z i).toNat ≤ total := sum_le_sum (fun i _ => bound _)
    simp only [L,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    dsimp [M] at *
    nlinarith
  · have bounds : ∑ i, (-z i).toNat ≤ total := by
      apply sum_le_sum
      intro i _
      simpa using bound (-z i)
    simp only [H,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
    dsimp [M] at *
    nlinarith
  · intro i
    simp only [L,H,Nat.cast_add]
    have h : ((z i).toNat : ℤ) - ((-z i).toNat : ℤ) = z i := Int.toNat_sub_toNat_neg _
    have q : (((z i).toNat : ℕ) : ℚ) - (((-z i).toNat : ℕ) : ℚ) = z i := by exact_mod_cast h
    linarith

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [DecidableEq α]

def Legal (R : α → α → Prop) (A B : Finset α) : Prop := ∀ i j, R i j → i∈A ∨ j∈B

def Closed (R : α → α → Prop) (X : Finset α) : Prop := ∀ i j, R i j → i∈X → j∈X

theorem legal_complement (R : α → α → Prop) (X : Finset α) :
    Legal R (univ \ X) X ↔ Closed R X := by
  simp only [Legal,Closed,mem_sdiff,mem_univ,true_and]
  constructor
  · intro h i j rij hi;exact (h i j rij).resolve_left (not_not.mpr hi)
  · intro h i j rij;by_cases hi : i∈X
    · exact Or.inr (h i j rij hi)
    · exact Or.inl hi

theorem price_complement (β : α → ℚ) (w L H : α → ℕ) (t : ℚ) (X : Finset α)
    (charges : ∑ i ∈ X, ((L i : ℚ)-(H i : ℚ)) = ∑ i ∈ X, β i*(w i : ℚ)) :
    price L H w t (univ \ X) X = (univ.sum L : ℕ) + thresholdCost β w t X := by
  have sumL : (univ \ X).sum L + X.sum L = univ.sum L := sum_sdiff (subset_univ X)
  have sumQ : (((univ \ X).sum L : ℕ) : ℚ) + ((X.sum L : ℕ) : ℚ) = ((univ.sum L : ℕ) : ℚ) := by exact_mod_cast sumL
  have charges' : ((X.sum L : ℕ) : ℚ) - ((X.sum H : ℕ) : ℚ) = ∑ i ∈ X, β i*(w i : ℚ) := by
    simpa only [sum_sub_distrib,←Nat.cast_sum] using charges
  have threshold : thresholdCost β w t X = t*((X.sum w : ℕ) : ℚ) - ∑ i ∈ X, β i*(w i : ℚ) := by
    simp only [thresholdCost,mul_sub,sum_sub_distrib,Nat.cast_sum]
    rw [mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
  dsimp [price]
  rw [threshold,Nat.cast_add]
  linarith

theorem threshold_closed (R : α → α → Prop) (β : α → ℚ)
    (same : ∀ i j, R i j → β i=β j) (t : ℚ) :
    Closed R (univ.filter (fun i => t < β i)) := by
  intro i j rij hi
  simp only [mem_filter,mem_univ,true_and] at *
  rwa [←same i j rij]

theorem threshold_mask (β : α → ℚ) (t : ℚ) :
    Thresholds β t (univ.filter (fun i => t < β i)) := by
  constructor
  · intro i hi;exact mem_filter.mpr ⟨mem_univ _,hi⟩
  · intro i hi h;exact (not_lt_of_gt hi) (mem_filter.mp h).2

theorem exists_min_cover (R : α → α → Prop) (L H w : α → ℕ) (t : ℚ) :
    ∃ A B, Legal R A B ∧ ∀ A' B', Legal R A' B' → price L H w t A B ≤ price L H w t A' B' := by
  classical
  let covers := (univ : Finset (Finset α × Finset α)).filter (fun p => Legal R p.1 p.2)
  have nonempty : covers.Nonempty := by
    refine ⟨(univ,∅),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro i j _;exact Or.inl (mem_univ _)
  obtain ⟨p,hp,hmin⟩ := exists_min_image covers (fun p => price L H w t p.1 p.2) nonempty
  refine ⟨p.1,p.2,(mem_filter.mp hp).2,?_⟩
  intro A B hab
  exact hmin (A,B) (mem_filter.mpr ⟨mem_univ _,hab⟩)

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical
variable {α : Type*} [Fintype α] [LinearOrder α]

theorem optimal_menu (R : α → α → Prop) (refl : ∀ i, R i i)
    (β : α → ℚ) (w L H : α → ℕ) (hw : ∀ i, 0 < w i)
    (same : ∀ i j, R i j → β i=β j)
    (M : ℕ) (lm : ∀ i, M ≤ L i) (hm : ∀ i, M ≤ H i)
    (ltotal : univ.sum L < M*(Fintype.card α+1))
    (htotal : univ.sum H < M*(Fintype.card α+1))
    (charges : ∀ X, Closed R X →
      ∑ i ∈ X, ((L i : ℚ)-(H i : ℚ)) = ∑ i ∈ X, β i*(w i : ℚ))
    (t : ℚ) (A B : Finset α) (legal : Legal R A B)
    (opt : ∀ A' B', Legal R A' B' → price L H w t A B ≤ price L H w t A' B') :
    Thresholds β t B ∧ Closed R B ∧
      price L H w t A B = (univ.sum L : ℕ)+baseline β w t := by
  have leftLegal : Legal R univ ∅ := fun i j _ => Or.inl (mem_univ i)
  have rightLegal : Legal R ∅ univ := fun i j _ => Or.inr (mem_univ j)
  have pairCover : CoversPairs A B := fun i => legal i i (refl i)
  have exactA := large_weight_exact M L H w lm hm ltotal htotal t A B pairCover
    (opt _ _ leftLegal) (opt _ _ rightLegal)
  subst A
  have closed := (legal_complement R B).mp legal
  have formula := price_complement β w L H t B (charges B closed)
  let X := univ.filter (fun i => t < β i)
  have xc : Closed R X := threshold_closed R β same t
  have xt : Thresholds β t X := threshold_mask β t
  have xprice : price L H w t (univ \ X) X = (univ.sum L : ℕ)+baseline β w t := by
    rw [price_complement β w L H t X (charges X xc),←(threshold_equal β w hw t X).mpr xt]
  have upper := opt (univ\X) X ((legal_complement R X).mpr xc)
  rw [xprice,formula] at upper
  have lower := threshold_bound β w t B
  have eq : baseline β w t = thresholdCost β w t B := by linarith
  exact ⟨(threshold_equal β w hw t B).mp eq,closed,by rw [formula,←eq]⟩

theorem construct_weights (R : α → α → Prop) (refl : ∀ i, R i i)
    (trans : ∀ i j k, R i j → R j k → R i k) (β : α → ℚ) (w : α → ℕ)
    (hw : ∀ i, 0 < w i) (same : ∀ i j, R i j → β i=β j)
    (integral : ∀ i, ∃ z : ℤ, (z : ℚ) = β i*((block R i).sum w : ℕ)) :
    ∃ L H : α → ℕ, (∀ i, 0 < L i ∧ 0 < H i) ∧
      ∀ t X value,
      (∃ A, Legal R A X ∧ price L H w t A X = value ∧
        ∀ A' B', Legal R A' B' → value ≤ price L H w t A' B') ↔
      Thresholds β t X ∧ Closed R X ∧ value = (univ.sum L : ℕ)+baseline β w t := by
  obtain ⟨z,hz⟩ := integer_charges R refl trans β w same integral
  obtain ⟨M,L,H,weights,ltotal,htotal,diff⟩ := positive_weights z
  have charges : ∀ X, Closed R X →
      ∑ i ∈ X, ((L i : ℚ)-(H i : ℚ)) = ∑ i ∈ X, β i*(w i : ℚ) := by
    intro X closed
    simpa only [diff] using hz X closed
  have menu := optimal_menu R refl β w L H hw same M
    (fun i => (weights i).2.2.1) (fun i => (weights i).2.2.2) ltotal htotal charges
  refine ⟨L,H,fun i => ⟨(weights i).1,(weights i).2.1⟩,?_⟩
  intro t X value
  constructor
  · rintro ⟨A,legal,eq,opt⟩
    obtain ⟨th,cl,pv⟩ := menu t A X legal (by rw [eq];exact opt)
    exact ⟨th,cl,eq.symm.trans pv⟩
  · rintro ⟨th,cl,pv⟩
    have formula : price L H w t (univ\X) X = value := by
      rw [price_complement β w L H t X (charges X cl),←(threshold_equal β w hw t X).mpr th,pv]
    refine ⟨univ\X,(legal_complement R X).mpr cl,formula,?_⟩
    obtain ⟨A,B,legal,opt⟩ := exists_min_cover R L H w t
    have minimum := (menu t A B legal opt).2.2
    intro A' B' legal'
    rw [pv,←minimum]
    exact opt A' B' legal'

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical

noncomputable def portWord {k r : ℕ} (p : Fin k → Fin r) (B : Finset (Fin r)) : Finset (Fin k) :=
  univ.filter (fun i => p i ∈ B)

def GraphLegal {l r : ℕ} (F : Finset (Fin l × Fin r)) (A : Finset (Fin l)) (B : Finset (Fin r)) :=
  ∀ e ∈ F, e.1∈A ∨ e.2∈B

noncomputable def graphPrice {k l r : ℕ} (u : Fin l → ℕ) (v : Fin r → ℕ) (w : Fin k → ℕ)
    (p : Fin k → Fin r) (t : ℚ) (A : Finset (Fin l)) (B : Finset (Fin r)) : ℚ :=
  (A.sum u+B.sum v : ℕ)+t*((portWord p B).sum w : ℕ)

theorem word_erase {k r : ℕ} (p : Fin k → Fin r) (inj : Function.Injective p)
    (B : Finset (Fin r)) (i : Fin k) : portWord p (B.erase (p i)) = (portWord p B).erase i := by
  ext j
  simp [portWord,inj.eq_iff]

theorem selected_neighbor {k l r : ℕ} (F : Finset (Fin l × Fin r))
    (u : Fin l → ℕ) (v : Fin r → ℕ) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (p : Fin k → Fin r) (inj : Function.Injective p) (t : ℚ) (ht : 0 < t)
    (A : Finset (Fin l)) (B : Finset (Fin r)) (legal : GraphLegal F A B)
    (opt : ∀ A' B', GraphLegal F A' B' → graphPrice u v w p t A B ≤ graphPrice u v w p t A' B')
    (i : Fin k) (hi : p i ∈ B) : ∃ a, (a,p i) ∈ F ∧ a∉A := by
  classical
  by_contra no
  have covered : ∀ a, (a,p i) ∈ F → a∈A := by
    intro a edge
    by_contra na
    exact no ⟨a,edge,na⟩
  have lessLegal : GraphLegal F A (B.erase (p i)) := by
    intro e he
    by_cases ep : e.2=p i
    · exact Or.inl (covered e.1 (by simpa only [←ep,Prod.mk.eta] using he))
    · rcases legal e he with ha | hb
      · exact Or.inl ha
      · exact Or.inr (mem_erase.mpr ⟨ep,hb⟩)
  have cost := opt A (B.erase (p i)) lessLegal
  have imem : i ∈ portWord p B := mem_filter.mpr ⟨mem_univ _,hi⟩
  have sv := sum_erase_add B v hi
  have sw := sum_erase_add (portWord p B) w imem
  have svq : (((B.erase (p i)).sum v : ℕ) : ℚ)+(v (p i) : ℚ) = (B.sum v : ℕ) := by exact_mod_cast sv
  have swq : ((((portWord p B).erase i).sum w : ℕ) : ℚ)+(w i : ℚ) = ((portWord p B).sum w : ℕ) := by exact_mod_cast sw
  have positive : 0 < t*(w i : ℚ) := mul_pos ht (by exact_mod_cast hw i)
  have nonneg : (0 : ℚ) ≤ v (p i) := Nat.cast_nonneg _
  simp only [graphPrice,word_erase p inj,Nat.cast_add] at cost
  nlinarith

theorem shore_bound_from_stages {k l r : ℕ} (F : Finset (Fin l × Fin r))
    (u : Fin l → ℕ) (v : Fin r → ℕ) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (p : Fin k → Fin r) (inj : Function.Injective p)
    (stages : ∀ i : Fin k, ∃ t : ℚ, 0 < t ∧ ∃ A B,
      GraphLegal F A B ∧ p i ∈ B ∧ (∀ j : Fin k, j < i → p j ∉ B) ∧
      ∀ A' B', GraphLegal F A' B' → graphPrice u v w p t A B ≤ graphPrice u v w p t A' B') :
    k ≤ l := by
  classical
  have witnesses : ∀ i : Fin k, ∃ a : Fin l, (a,p i) ∈ F ∧ ∀ j : Fin k, j < i → (a,p j) ∉ F := by
    intro i
    obtain ⟨t,ht,A,B,legal,hi,previous,opt⟩ := stages i
    obtain ⟨a,edge,na⟩ := selected_neighbor F u v w hw p inj t ht A B legal opt i hi
    refine ⟨a,edge,?_⟩
    intro j ji ej
    exact (legal (a,p j) ej).elim na (previous j ji)
  choose f edge previous using witnesses
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ne
    rcases lt_or_gt_of_ne ne with ij | ji
    · exact previous j i ij (eq ▸ edge i)
    · exact previous i j ji (eq.symm ▸ edge j)
  simpa using Fintype.card_le_of_injective f fi

end PEqualNP.Outside.L_lib_2543_aux


namespace PEqualNP.Outside.L_lib_2543_aux
open Finset
open scoped Classical

noncomputable def Entry {k : ℕ} (w : Fin k → ℕ) (l r : ℕ) (G : Finset (Fin l × Fin r))
    (u : Fin l → ℕ) (v : Fin r → ℕ) (p : Fin k → Fin l ⊕ Fin r)
    (t : ℚ) (X : Finset (Fin k)) (z : ℚ) : Prop :=
  let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => ∀ e∈G, e.1∈A ∨ e.2∈B
  let word := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => univ.filter
    (fun i => (p i).elim (fun a => a∉A) (fun b => b∈B))
  let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
    ((A.sum u+B.sum v : ℕ) : ℚ)+t*(((word A B).sum w : ℕ) : ℚ)
  ∃ A B, legal A B ∧ word A B=X ∧ cost A B=z ∧ ∀ A' B', legal A' B' → z≤cost A' B'

noncomputable def Ties {k : ℕ} (w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) : Prop :=
  (∀ i,R i i) ∧ (∀ i j l,R i j → R j l → R i l) ∧
  (∀ i j,R i j → β i=β j) ∧
  ∀ i, ∃ num : ℤ, (num : ℚ)=β i*(((univ.filter (fun j => R i j ∧ R j i)).sum w : ℕ) : ℚ)

def Menu {k : ℕ} (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (t : ℚ) (X : Finset (Fin k)) : Prop :=
  (∀ i,t<β i → i∈X) ∧ (∀ i,β i<t → i∉X) ∧ ∀ i j,R i j → i∈X → j∈X

noncomputable def Curve {k : ℕ} (w : Fin k → ℕ) (c : ℕ) (β : Fin k → ℚ) (t : ℚ) : ℚ :=
  c+∑ i,(w i : ℚ)*min 0 (t-β i)

theorem entry_right {k l r : ℕ} (w : Fin k → ℕ) (G : Finset (Fin l × Fin r))
    (u : Fin l → ℕ) (v : Fin r → ℕ) (p : Fin k → Fin r)
    (t : ℚ) (X : Finset (Fin k)) (z : ℚ) :
    Entry w l r G u v (fun i => Sum.inr (p i)) t X z ↔
    ∃ A B, GraphLegal G A B ∧ portWord p B=X ∧ graphPrice u v w p t A B=z ∧
      ∀ A' B', GraphLegal G A' B' → z≤graphPrice u v w p t A' B' := by
  simp only [Entry, GraphLegal, graphPrice, portWord, Sum.elim_inr]
  congr! (config := .unfoldSameFun) 30

theorem word_identity {k : ℕ} (B : Finset (Fin k)) : portWord id B=B := by
  ext i;simp [portWord]

theorem entry_identity {k : ℕ} (w L H : Fin k → ℕ) (R : Fin k → Fin k → Prop)
    (t : ℚ) (X : Finset (Fin k)) (z : ℚ) :
    Entry w k k (univ.filter (fun e => R e.1 e.2)) L H Sum.inr t X z ↔
    ∃ A, Legal R A X ∧ price L H w t A X=z ∧
      ∀ A' B', Legal R A' B' → z≤price L H w t A' B' := by
  have legal (A B : Finset (Fin k)) : GraphLegal (univ.filter (fun e => R e.1 e.2)) A B ↔ Legal R A B := by
    constructor
    · intro h i j rij;exact h (i,j) (mem_filter.mpr ⟨mem_univ _,rij⟩)
    · intro h e he;exact h e.1 e.2 (mem_filter.mp he).2
  have cost (A B : Finset (Fin k)) : graphPrice L H w id t A B=price L H w t A B := by
    simp only [graphPrice,word_identity,price]
  change Entry w k k _ L H (fun i => Sum.inr (id i)) t X z ↔ _
  rw [entry_right]
  simp only [word_identity,legal,cost]
  constructor
  · rintro ⟨A,B,h,rfl,e,opt⟩;exact ⟨A,h,e,opt⟩
  · rintro ⟨A,h,e,opt⟩;exact ⟨A,X,h,rfl,e,opt⟩

theorem construction_exact (k : ℕ) (w : Fin k → ℕ) (hw : ∀ i,0<w i)
    (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (ties : Ties w β R) :
    ∃ (E : Finset (Fin k × Fin k)) (L H : Fin k → ℕ) (c : ℕ),
      (∀ i,(i,i)∈E ∧ 0<L i ∧ 0<H i) ∧
      ∀ t X z, Entry w k k E L H Sum.inr t X z ↔ Menu β R t X ∧ z=Curve w c β t := by
  obtain ⟨refl,trans,same,integral⟩ := ties
  obtain ⟨L,H,pos,works⟩ := construct_weights R refl trans β w hw same integral
  refine ⟨univ.filter (fun e => R e.1 e.2),L,H,univ.sum L,?_,?_⟩
  · intro i;exact ⟨mem_filter.mpr ⟨mem_univ _,refl i⟩,pos i⟩
  · intro t X z
    rw [entry_identity,works]
    simp only [Thresholds,Closed,Menu,Curve,baseline]
    tauto

theorem lower_exact (k : ℕ) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i)
    (l r : ℕ) (F : Finset (Fin l × Fin r)) (u : Fin l → ℕ) (v : Fin r → ℕ)
    (p : Fin k → Fin r) (inj : Function.Injective p)
    (menus : ∀ t X, (∃ z, Entry w l r F u v (fun i => Sum.inr (p i)) t X z) ↔
      Menu (fun i => (i.val : ℚ)+1) Eq t X) : k ≤ l := by
  apply shore_bound_from_stages F u v w hw p inj
  intro i
  let t : ℚ := (i.val : ℚ)+1/2
  let X : Finset (Fin k) := univ.filter (fun j => t < (j.val : ℚ)+1)
  have menu : Menu (fun j => (j.val : ℚ)+1) Eq t X := by
    refine ⟨?_,?_,?_⟩
    · intro j hj;exact mem_filter.mpr ⟨mem_univ _,hj⟩
    · intro j hj hjX
      have := (mem_filter.mp hjX).2
      linarith
    · intro a b eq ha;simpa only [←eq] using ha
  obtain ⟨z,hz⟩ := (menus t X).mpr menu
  obtain ⟨A,B,legal,word,cost,opt⟩ := (entry_right w F u v p t X z).mp hz
  have ht : 0 < t := by dsimp [t];positivity
  refine ⟨t,ht,A,B,legal,?_,?_,?_⟩
  · have hi : i ∈ X := by simp only [X,mem_filter,mem_univ,true_and];dsimp [t];linarith
    rw [←word] at hi
    exact (mem_filter.mp hi).2
  · intro j ji hjB
    have jX : j ∈ X := by rw [←word];exact mem_filter.mpr ⟨mem_univ _,hjB⟩
    have q : (j.val : ℚ)+1 ≤ (i.val : ℚ) := by exact_mod_cast (show j.val+1 ≤ i.val from ji)
    have := (mem_filter.mp jX).2
    dsimp [t] at this
    linarith
  · intro A' B' h
    rw [cost]
    exact opt A' B' h

end PEqualNP.Outside.L_lib_2543_aux

open PEqualNP.Outside.L_lib_2543_aux

theorem PEqualNP.Outside.L_lib_2543 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k : ℕ) (w : Fin k → ℕ), (∀ i, 0 < w i) →
  let entry := fun (leftSize rightSize : ℕ) (G : Finset (Fin leftSize × Fin rightSize))
      (u : Fin leftSize → ℕ) (v : Fin rightSize → ℕ) (p : Fin k → Fin leftSize ⊕ Fin rightSize)
      (t : ℚ) (X : Finset (Fin k)) (z : ℚ) =>
    let legal := fun (A : Finset (Fin leftSize)) (B : Finset (Fin rightSize)) =>
      ∀ edge ∈ G, edge.1 ∈ A ∨ edge.2 ∈ B
    let word := fun (A : Finset (Fin leftSize)) (B : Finset (Fin rightSize)) =>
      Finset.univ.filter (fun i => (p i).elim (fun l => l ∉ A) (fun r => r ∈ B))
    let price := fun (A : Finset (Fin leftSize)) (B : Finset (Fin rightSize)) =>
      ((A.sum u + B.sum v : ℕ) : ℚ) + t * (((word A B).sum w : ℕ) : ℚ)
    ∃ A B, legal A B ∧ word A B = X ∧ price A B = z ∧
      ∀ A' B', legal A' B' → z ≤ price A' B'
  let ties := fun (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) =>
    (∀ i, R i i) ∧ (∀ i j l, R i j → R j l → R i l) ∧
    (∀ i j, R i j → β i = β j) ∧
    (∀ i, ∃ num : ℤ, (num : ℚ) = β i *
      (((Finset.univ.filter (fun j => R i j ∧ R j i)).sum w : ℕ) : ℚ))
  let menu := fun (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
      (t : ℚ) (X : Finset (Fin k)) =>
    (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧
    (∀ i j, R i j → i ∈ X → j ∈ X)
  let curve := fun (c : ℕ) (β : Fin k → ℚ) (t : ℚ) =>
    (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i)
  (∀ (β : Fin k → ℚ) (R : Fin k → Fin k → Prop), ties β R →
    ∃ (E : Finset (Fin k × Fin k)) (L H : Fin k → ℕ) (c : ℕ),
      (∀ i, (i,i) ∈ E ∧ 0 < L i ∧ 0 < H i) ∧
      ∀ priceLevel mask value, entry k k E L H Sum.inr priceLevel mask value ↔
        menu β R priceLevel mask ∧ value = curve c β priceLevel) ∧
  (∀ (l r : ℕ) (F : Finset (Fin l × Fin r)) (leftCost : Fin l → ℕ) (rightCost : Fin r → ℕ)
    (port : Fin k → Fin r), Function.Injective port →
    (∀ fee bits, (∃ value, entry l r F leftCost rightCost (fun i => Sum.inr (port i)) fee bits value) ↔
      menu (fun i => (i.val : ℚ)+1) Eq fee bits) → k ≤ l)) := by
  classical
  intro k w hw
  dsimp only
  convert And.intro (construction_exact k w hw) (lower_exact k w hw) using 1 <;>
    simp only [Entry, Ties, Menu, Curve] <;> congr! (config := .unfoldSameFun) 30
