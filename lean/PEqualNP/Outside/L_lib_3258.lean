import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3258

noncomputable def W {α : Type*} (p : ℝ) (S : Finset α) (F : Finset α → ℝ) : ℝ :=
  S.powerset.sum (fun A => (p ^ A.card * (1 - p) ^ (S.card - A.card)) * F A)

theorem W_congr {α : Type*} (p : ℝ) (S : Finset α) (F G : Finset α → ℝ)
    (h : ∀ A ⊆ S, F A = G A) : W p S F = W p S G := by
  unfold W
  refine Finset.sum_congr rfl (fun A hA => ?_)
  rw [h A (Finset.mem_powerset.1 hA)]

theorem W_const {α : Type*} (p : ℝ) (S : Finset α) (c : ℝ) : W p S (fun _ => c) = c := by
  unfold W
  rw [← Finset.sum_mul, Finset.sum_pow_mul_eq_add_pow]
  simp

theorem W_mul_const {α : Type*} (p : ℝ) (S : Finset α) (F : Finset α → ℝ) (c : ℝ) :
    W p S (fun A => F A * c) = W p S F * c := by
  unfold W
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun A _ => by ring)

theorem W_const_mul {α : Type*} (p : ℝ) (S : Finset α) (F : Finset α → ℝ) (c : ℝ) :
    W p S (fun A => c * F A) = c * W p S F := by
  unfold W
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun A _ => by ring)

theorem W_sub {α : Type*} (p : ℝ) (S : Finset α) (F G : Finset α → ℝ) :
    W p S (fun A => F A - G A) = W p S F - W p S G := by
  unfold W
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun A _ => by ring)

theorem W_comm {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F : Finset α → Finset β → ℝ) :
    W p S (fun a => W p T (fun b => F a b)) = W p T (fun b => W p S (fun a => F a b)) := by
  unfold W
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => by ring))

noncomputable def ind (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0

theorem ind_pos {P : Prop} (h : P) : ind P = 1 := by
  unfold ind; rw [if_pos h]

theorem ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := by
  unfold ind; rw [if_neg h]

theorem ind_congr {P P' : Prop} (h : P ↔ P') : ind P = ind P' := by
  rw [propext h]

theorem ind_and (A B : Prop) : ind (A ∧ B) = ind A * ind B := by
  by_cases hA : A <;> by_cases hB : B
  · rw [ind_pos ⟨hA, hB⟩, ind_pos hA, ind_pos hB]; ring
  · rw [ind_neg (fun h => hB h.2), ind_pos hA, ind_neg hB]; ring
  · rw [ind_neg (fun h => hA h.1), ind_neg hA, ind_pos hB]; ring
  · rw [ind_neg (fun h => hA h.1), ind_neg hA, ind_neg hB]; ring

theorem ind_prod {ι : Type*} [DecidableEq ι] (P : ι → Prop) (I : Finset ι) :
    ∏ i ∈ I, ind (P i) = ind (∀ i ∈ I, P i) := by
  induction I using Finset.induction_on with
  | empty => rw [Finset.prod_empty, ind_pos (fun i hi => absurd hi (Finset.notMem_empty i))]
  | insert a I ha ih =>
    rw [Finset.prod_insert ha, ih, ← ind_and]
    apply ind_congr
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Finset.mem_insert.1 hi with e | e
      · rw [e]; exact h1
      · exact h2 i e
    · intro h
      exact ⟨h a (Finset.mem_insert_self a I), fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

theorem W_empty_ind {α : Type*} [DecidableEq α] (p : ℝ) (S : Finset α) :
    W p S (fun A => ind (A = ∅)) = (1 - p) ^ S.card := by
  have e : ∀ A : Finset α, ind (A = ∅) = if A = ∅ then 1 else 0 := by
    intro A
    by_cases h : A = ∅
    · rw [ind_pos h, if_pos h]
    · rw [ind_neg h, if_neg h]
  unfold W
  simp only [e, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' S.powerset ∅]
  simp

theorem inter_aux1 {α : Type*} [DecidableEq α] {X Y b b' : Finset α} (hb : b ⊆ X)
    (hd : Disjoint X Y) (hb' : b' ⊆ Y) : (b ∪ b') ∩ X = b := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd (hb' h1) (Finset.disjoint_left.1 hd h2)
  · intro h
    exact ⟨Or.inl h, hb h⟩

theorem inter_aux2 {α : Type*} [DecidableEq α] {X Z b b' : Finset α} (hb : b ⊆ X)
    (hd : Disjoint X Z) : (b ∪ b') ∩ Z = b' ∩ Z := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h2 (Finset.disjoint_left.1 hd (hb h1))
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, h2⟩

theorem W_split {α : Type*} [DecidableEq α] (p : ℝ) (X Y : Finset α) (hd : Disjoint X Y)
    (F : Finset α → ℝ) :
    W p (X ∪ Y) F = W p X (fun b => W p Y (fun c => F (b ∪ c))) := by
  unfold W
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun A => (A ∩ X, A ∩ Y)) (fun z => z.1 ∪ z.2) ?_ ?_ ?_ ?_ ?_
  · intro A _
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_powerset] at hz ⊢
    exact Finset.union_subset_union hz.1 hz.2
  · intro A hA
    have hA' := Finset.mem_powerset.1 hA
    show A ∩ X ∪ A ∩ Y = A
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hA']
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_powerset] at hz
    show ((z.1 ∪ z.2) ∩ X, (z.1 ∪ z.2) ∩ Y) = z
    rw [inter_aux1 hz.1 hd hz.2, Finset.union_comm, inter_aux1 hz.2 hd.symm hz.1]
  · intro A hA
    have hA' := Finset.mem_powerset.1 hA
    have e1 : A ∩ X ∪ A ∩ Y = A := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hA']
    have dd : Disjoint (A ∩ X) (A ∩ Y) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hd)
    have c1 : A.card = (A ∩ X).card + (A ∩ Y).card := by
      rw [← Finset.card_union_of_disjoint dd, e1]
    have c2 : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hd
    have c3 : (A ∩ X).card ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    have c4 : (A ∩ Y).card ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
    have c5 : (X ∪ Y).card - A.card = (X.card - (A ∩ X).card) + (Y.card - (A ∩ Y).card) := by
      omega
    show _ = _ * (_ * F (A ∩ X ∪ A ∩ Y))
    rw [e1, c5, pow_add, c1, pow_add]
    ring

noncomputable def W2 {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F : Finset α → Finset β → ℝ) : ℝ :=
  W p S (fun a => W p T (fun h => F a h))

theorem W2_congr {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F G : Finset α → Finset β → ℝ) (h : ∀ a ⊆ S, ∀ c ⊆ T, F a c = G a c) :
    W2 p S T F = W2 p S T G := by
  unfold W2
  exact W_congr p S _ _ (fun a ha => W_congr p T _ _ (fun c hc => h a ha c hc))

theorem W2_const {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β) (c : ℝ) :
    W2 p S T (fun _ _ => c) = c := by
  unfold W2
  simp only [W_const]

theorem W2_mul_const {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F : Finset α → Finset β → ℝ) (c : ℝ) :
    W2 p S T (fun a h => F a h * c) = W2 p S T F * c := by
  unfold W2
  simp only [W_mul_const]

theorem W2_const_mul {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F : Finset α → Finset β → ℝ) (c : ℝ) :
    W2 p S T (fun a h => c * F a h) = c * W2 p S T F := by
  unfold W2
  simp only [W_const_mul]

theorem W2_sub {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F G : Finset α → Finset β → ℝ) :
    W2 p S T (fun a h => F a h - G a h) = W2 p S T F - W2 p S T G := by
  unfold W2
  simp only [W_sub]

theorem W2_ite {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β) (P : Prop) [Decidable P]
    (F G : Finset α → Finset β → ℝ) :
    W2 p S T (fun a h => if P then F a h else G a h) = if P then W2 p S T F else W2 p S T G := by
  split_ifs <;> rfl

theorem W2_prodsep {α β : Type*} (p : ℝ) (S : Finset α) (T : Finset β)
    (F : Finset α → ℝ) (G : Finset β → ℝ) :
    W2 p S T (fun a h => F a * G h) = W p S F * W p T G := by
  unfold W2
  simp only [W_const_mul]
  exact W_mul_const p S F _

theorem W2_split {α β : Type*} [DecidableEq α] [DecidableEq β] (p : ℝ) (X X' : Finset α)
    (Y Y' : Finset β) (h1 : Disjoint X X') (h2 : Disjoint Y Y')
    (F : Finset α → Finset β → ℝ) :
    W2 p (X ∪ X') (Y ∪ Y') F =
      W2 p X Y (fun b c => W2 p X' Y' (fun b' c' => F (b ∪ b') (c ∪ c'))) := by
  unfold W2
  rw [W_split p X X' h1]
  simp only [W_split p Y Y' h2]
  congr 1
  funext b
  exact W_comm p X' Y (fun b' c => W p Y' (fun c' => F (b ∪ b') (c ∪ c')))


theorem W2_prod_cover {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β] (p : ℝ)
    (P : ι → Finset α) (Q : ι → Finset β) (f : ι → Finset α → Finset β → ℝ)
    (hf : ∀ i a h, f i a h = f i (a ∩ P i) (h ∩ Q i)) :
    ∀ I : Finset ι, (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j) ∧ Disjoint (Q i) (Q j)) →
    W2 p (I.biUnion P) (I.biUnion Q) (fun a h => ∏ i ∈ I, f i a h) =
      ∏ i ∈ I, W2 p (P i) (Q i) (f i) := by
  intro I
  induction I using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty]
    exact W2_const p _ _ 1
  | insert i I hi ih =>
    intro hd
    have hdI : ∀ j ∈ I, Disjoint (P i) (P j) ∧ Disjoint (Q i) (Q j) := fun j hj =>
      hd i (Finset.mem_insert_self i I) j (Finset.mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))
    have d1 : Disjoint (P i) (I.biUnion P) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => (hdI j hj).1
    have d2 : Disjoint (Q i) (I.biUnion Q) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun j hj => (hdI j hj).2
    rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.prod_insert hi]
    simp only [Finset.prod_insert hi]
    rw [W2_split p _ _ _ _ d1 d2]
    rw [← ih (fun a ha b hb hab => hd a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb) hab)]
    rw [← W2_mul_const]
    apply W2_congr
    intro b hb c hc
    rw [← W2_const_mul]
    apply W2_congr
    intro b' hb' c' hc'
    congr 1
    · rw [hf i, inter_aux1 hb d1 hb', inter_aux1 hc d2 hc']
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [hf j, inter_aux2 hb (hdI j hj).1, inter_aux2 hc (hdI j hj).2, ← hf j]

theorem W2_prod {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β] (p : ℝ)
    (S : Finset α) (T : Finset β)
    (P : ι → Finset α) (Q : ι → Finset β) (f : ι → Finset α → Finset β → ℝ)
    (hf : ∀ i a h, f i a h = f i (a ∩ P i) (h ∩ Q i)) (I : Finset ι)
    (hP : ∀ i ∈ I, P i ⊆ S) (hQ : ∀ i ∈ I, Q i ⊆ T)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (P i) (P j) ∧ Disjoint (Q i) (Q j)) :
    W2 p S T (fun a h => ∏ i ∈ I, f i a h) = ∏ i ∈ I, W2 p (P i) (Q i) (f i) := by
  have hX : I.biUnion P ⊆ S := Finset.biUnion_subset.2 hP
  have hY : I.biUnion Q ⊆ T := Finset.biUnion_subset.2 hQ
  calc W2 p S T (fun a h => ∏ i ∈ I, f i a h)
      = W2 p (I.biUnion P ∪ (S \ I.biUnion P)) (I.biUnion Q ∪ (T \ I.biUnion Q))
          (fun a h => ∏ i ∈ I, f i a h) := by
        rw [Finset.union_sdiff_of_subset hX, Finset.union_sdiff_of_subset hY]
    _ = W2 p (I.biUnion P) (I.biUnion Q) (fun a h => ∏ i ∈ I, f i a h) := by
        rw [W2_split p _ _ _ _ Finset.disjoint_sdiff Finset.disjoint_sdiff]
        apply W2_congr
        intro b _ c _
        rw [← W2_const p (S \ I.biUnion P) (T \ I.biUnion Q) (∏ i ∈ I, f i b c)]
        apply W2_congr
        intro b' hb' c' hc'
        refine Finset.prod_congr rfl (fun i hi => ?_)
        have e1 : Disjoint (S \ I.biUnion P) (P i) :=
          Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem P hi) Finset.sdiff_disjoint
        have e2 : Disjoint (T \ I.biUnion Q) (Q i) :=
          Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Q hi) Finset.sdiff_disjoint
        rw [hf i, Finset.union_comm b, Finset.union_comm c, inter_aux2 hb' e1, inter_aux2 hc' e2,
          ← hf i]
    _ = _ := W2_prod_cover p P Q f hf I hd


theorem ex_inter {α : Type*} [DecidableEq α] (X a : Finset α) :
    (∃ e ∈ X, e ∈ a) ↔ (∃ e ∈ X, e ∈ a ∩ X) :=
  ⟨fun ⟨e, he, h⟩ => ⟨e, he, Finset.mem_inter.2 ⟨h, he⟩⟩,
    fun ⟨e, he, h⟩ => ⟨e, he, (Finset.mem_inter.1 h).1⟩⟩

theorem W2_or {α β : Type*} [DecidableEq α] [DecidableEq β] (p : ℝ) (X : Finset α)
    (Y : Finset β) :
    W2 p X Y (fun a h => ind ((∃ e ∈ X, e ∈ a) ∨ (∃ e ∈ Y, e ∈ h))) =
      1 - (1 - p) ^ (X.card + Y.card) := by
  rw [W2_congr p X Y _ (fun a h => 1 - ind (a = ∅) * ind (h = ∅)) ?_]
  · rw [W2_sub, W2_const, W2_prodsep, W_empty_ind, W_empty_ind, pow_add]
  · intro a ha c hc
    rw [← ind_and]
    by_cases h1 : (∃ e ∈ X, e ∈ a) ∨ (∃ e ∈ Y, e ∈ c)
    · rw [ind_pos h1, ind_neg]
      · ring
      · rintro ⟨e1, e2⟩
        rcases h1 with ⟨e, _, he⟩ | ⟨e, _, he⟩
        · rw [e1] at he; exact Finset.notMem_empty e he
        · rw [e2] at he; exact Finset.notMem_empty e he
    · rw [ind_neg h1, ind_pos]
      · ring
      · exact ⟨Finset.eq_empty_of_forall_notMem (fun e he => h1 (Or.inl ⟨e, ha he, he⟩)),
          Finset.eq_empty_of_forall_notMem (fun e he => h1 (Or.inr ⟨e, hc he, he⟩))⟩

theorem ind_split (t r : ℕ) (A B : Prop) (hBA : t ≠ 0 → t < r → B → A) :
    ind ((t < r → A) ∧ (t ≠ 0 → ¬ B)) =
      (if t < r then ind A else 1) - (if t = 0 then 0 else ind B) := by
  by_cases h1 : t < r <;> by_cases h2 : t = 0
  · rw [if_pos h1, if_pos h2, sub_zero]
    apply ind_congr
    exact ⟨fun h => h.1 h1, fun h => ⟨fun _ => h, fun h' => absurd h2 h'⟩⟩
  · rw [if_pos h1, if_neg h2]
    by_cases hA : A <;> by_cases hB : B
    · rw [ind_pos hA, ind_pos hB, ind_neg (fun h => h.2 h2 hB)]; ring
    · rw [ind_pos hA, ind_neg hB, ind_pos ⟨fun _ => hA, fun _ => hB⟩]; ring
    · exact absurd (hBA h2 h1 hB) hA
    · rw [ind_neg hA, ind_neg hB, ind_neg (fun h => hA (h.1 h1))]; ring
  · rw [if_neg h1, if_pos h2, ind_pos ⟨fun h => absurd h h1, fun h => absurd h2 h⟩]; ring
  · rw [if_neg h1, if_neg h2]
    by_cases hB : B
    · rw [ind_pos hB, ind_neg (fun h => h.2 h2 hB)]; ring
    · rw [ind_neg hB, ind_pos ⟨fun h => absurd h h1, fun _ => hB⟩]; ring

theorem rounds {V : Type*} (r : ℕ) (ag : V → ℕ) (hag : ∀ x, ag x ≤ r)
    (lay : ℕ → Finset V) (hlay : ∀ k x, x ∈ lay k ↔ ag x < k)
    (C : V → Finset V → Prop) (hC : ∀ x L L', L ⊆ L' → C x L → C x L')
    (act : ℕ → Finset V) (h0 : act 0 = ∅) (hs : ∀ k x, x ∈ act (k+1) ↔ x ∈ act k ∨ C x (act k)) :
    (∀ k ∈ Finset.range (r+1), act k = lay k) ↔
      ∀ x, (ag x < r → C x (lay (ag x))) ∧ (ag x ≠ 0 → ¬ C x (lay (ag x - 1))) := by
  have hsub : ∀ k m, k ≤ m → lay k ⊆ lay m := by
    intro k m hkm y hy
    rw [hlay] at hy ⊢
    omega
  constructor
  · intro H x
    have Hk : ∀ k, k ≤ r → act k = lay k := fun k hk => H k (Finset.mem_range.2 (by omega))
    constructor
    · intro ht
      have h1 : x ∈ act (ag x + 1) := by rw [Hk _ (by omega), hlay]; omega
      rcases (hs (ag x) x).1 h1 with h | h
      · rw [Hk _ (by omega), hlay] at h; omega
      · rw [Hk _ (by omega)] at h; exact h
    · intro ht0 hc
      have hx := hag x
      have h1 : x ∈ act (ag x - 1 + 1) := (hs _ x).2 (Or.inr (by rw [Hk _ (by omega)]; exact hc))
      rw [show ag x - 1 + 1 = ag x by omega, Hk _ (hag x), hlay] at h1
      omega
  · intro H k hk
    rw [Finset.mem_range] at hk
    induction k with
    | zero =>
      rw [h0]
      ext y
      rw [hlay]
      simp
    | succ k ih =>
      ext y
      rw [hs, ih (by omega), hlay, hlay]
      constructor
      · rintro (h | h)
        · omega
        · by_contra hn
          have h3 : ag y ≠ 0 := by omega
          exact (H y).2 h3 (hC y _ _ (hsub _ _ (by omega)) h)
      · intro h
        by_cases h' : ag y < k
        · exact Or.inl h'
        · right
          have e : ag y = k := by omega
          have := (H y).1 (by omega)
          rw [e] at this
          exact this

section

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

def edge (col : V → Fin q) (x y : V) : V × V := if col x < col y then (x, y) else (y, x)

theorem edge_cases (col : V → Fin q) (x y : V) :
    edge col x y = (x, y) ∨ edge col x y = (y, x) := by
  unfold edge
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem edge_inj (col : V → Fin q) {x y y' : V} (hy : col y ≠ col x)
    (h : edge col x y = edge col x y') : y = y' := by
  rcases edge_cases col x y with e1 | e1 <;> rcases edge_cases col x y' with e2 | e2 <;>
    rw [e1, e2] at h <;> simp only [Prod.mk.injEq] at h
  · exact h.2
  · exact absurd (congrArg col h.2) hy
  · exact absurd (congrArg col h.1) hy
  · exact h.1

theorem edge_lt (col : V → Fin q) {x y : V} (hy : col y ≠ col x) :
    col (edge col x y).1 < col (edge col x y).2 := by
  unfold edge
  split_ifs with h
  · exact h
  · show col y < col x
    exact lt_of_le_of_ne (not_lt.1 h) hy

theorem edge_iff (col : V → Fin q) {h : Finset (V × V)} (hh : ∀ e ∈ h, col e.1 < col e.2)
    {x y : V} (hy : col y ≠ col x) : ((x, y) ∈ h ∨ (y, x) ∈ h) ↔ edge col x y ∈ h := by
  unfold edge
  split_ifs with hl
  · constructor
    · rintro (h1 | h1)
      · exact h1
      · exact absurd (hh _ h1) (not_lt.2 hl.le)
    · intro h1; exact Or.inl h1
  · constructor
    · rintro (h1 | h1)
      · exact absurd (hh _ h1) hl
      · exact h1
    · intro h1; exact Or.inr h1

def Rx (col : V → Fin q) (x : V) : Finset (V × Fin q) :=
  (Finset.univ.erase (col x)).image (fun j => (x, j))

def Ex (col : V → Fin q) (ag : V → ℕ) (x : V) : Finset (V × V) :=
  (Finset.univ.filter (fun y => ag y < ag x ∧ col y ≠ col x)).image (edge col x)

def Cd (col : V → Fin q) (x : V) (L : Finset V) (a : Finset (V × Fin q))
    (h : Finset (V × V)) : Prop :=
  ∀ j, col x ≠ j → (x, j) ∈ a ∨ ∃ y ∈ L, col y = j ∧ edge col x y ∈ h

def Cs (col : V → Fin q) (a : Finset (V × Fin q)) (h : Finset (V × V)) (x : V)
    (L : Finset V) : Prop :=
  ∀ j, col x ≠ j → (x, j) ∈ a ∨ ∃ y ∈ L, col y = j ∧ ((x, y) ∈ h ∨ (y, x) ∈ h)

theorem cs_cd (col : V → Fin q) (a : Finset (V × Fin q)) (h : Finset (V × V))
    (hh : ∀ e ∈ h, col e.1 < col e.2) (x : V) (L : Finset V) :
    Cs col a h x L ↔ Cd col x L a h := by
  unfold Cs Cd
  constructor
  · intro H j hj
    rcases H j hj with h1 | ⟨y, hy, hcy, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hy, hcy, (edge_iff col hh (by rw [hcy]; exact Ne.symm hj)).1 he⟩
  · intro H j hj
    rcases H j hj with h1 | ⟨y, hy, hcy, he⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hy, hcy, (edge_iff col hh (by rw [hcy]; exact Ne.symm hj)).2 he⟩

theorem cs_mono (col : V → Fin q) (a : Finset (V × Fin q)) (h : Finset (V × V)) (x : V)
    (L L' : Finset V) (hL : L ⊆ L') (H : Cs col a h x L) : Cs col a h x L' := by
  intro j hj
  rcases H j hj with h1 | ⟨y, hy, hcy, he⟩
  · exact Or.inl h1
  · exact Or.inr ⟨y, hL hy, hcy, he⟩

theorem cd_mono (col : V → Fin q) (a : Finset (V × Fin q)) (h : Finset (V × V)) (x : V)
    (L L' : Finset V) (hL : L ⊆ L') (H : Cd col x L a h) : Cd col x L' a h := by
  intro j hj
  rcases H j hj with h1 | ⟨y, hy, hcy, he⟩
  · exact Or.inl h1
  · exact Or.inr ⟨y, hL hy, hcy, he⟩

theorem cd_loc (col : V → Fin q) (ag : V → ℕ) (lay : ℕ → Finset V)
    (hlay : ∀ k y, y ∈ lay k ↔ ag y < k) (x : V) (s : ℕ) (hs : s ≤ ag x)
    (a : Finset (V × Fin q)) (h : Finset (V × V)) :
    Cd col x (lay s) a h ↔ Cd col x (lay s) (a ∩ Rx col x) (h ∩ Ex col ag x) := by
  unfold Cd
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  apply or_congr
  · have hm : (x, j) ∈ Rx col x :=
      Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ _⟩, rfl⟩
    rw [Finset.mem_inter]
    exact ⟨fun h1 => ⟨h1, hm⟩, fun h1 => h1.1⟩
  · constructor
    · rintro ⟨y, hy, hcy, he⟩
      refine ⟨y, hy, hcy, Finset.mem_inter.2 ⟨he, ?_⟩⟩
      have h2 := (hlay _ _).1 hy
      exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega,
        by rw [hcy]; exact Ne.symm hj⟩, rfl⟩
    · rintro ⟨y, hy, hcy, he⟩
      exact ⟨y, hy, hcy, (Finset.mem_inter.1 he).1⟩

end


section

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem hit_lemma (col : V → Fin q) (ag : V → ℕ) (p : ℝ) (x : V) (s : ℕ) (hs : s ≤ ag x)
    (lay : ℕ → Finset V) (hlay : ∀ k y, y ∈ lay k ↔ ag y < k)
    (Er : Fin q → Finset (Fin q)) (hEr : ∀ i j, j ∈ Er i ↔ j ≠ i)
    (Lj : Fin q → ℕ → Finset V) (hLj : ∀ j k y, y ∈ Lj j k ↔ ag y < k ∧ col y = j) :
    W2 p (Rx col x) (Ex col ag x) (fun a h => ind (Cd col x (lay s) a h)) =
      ∏ j ∈ Er (col x), (1 - (1 - p) ^ (1 + (Lj j s).card)) := by
  rw [W2_congr p _ _ _ (fun a h => ∏ j ∈ Er (col x),
      ind ((∃ e ∈ ({(x, j)} : Finset (V × Fin q)), e ∈ a) ∨
        (∃ e ∈ (Lj j s).image (edge col x), e ∈ h))) ?_]
  · rw [W2_prod p (Rx col x) (Ex col ag x) (fun j => ({(x, j)} : Finset (V × Fin q)))
      (fun j => (Lj j s).image (edge col x))
      (fun j a h => ind ((∃ e ∈ ({(x, j)} : Finset (V × Fin q)), e ∈ a) ∨
        (∃ e ∈ (Lj j s).image (edge col x), e ∈ h)))
      (fun j a h => ind_congr (or_congr (ex_inter _ _) (ex_inter _ _))) (Er (col x))]
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      rw [W2_or, Finset.card_singleton]
      congr 3
      apply Finset.card_image_of_injOn
      intro y hy y' _ e
      have h3 := ((hLj _ _ _).1 (Finset.mem_coe.1 hy)).2
      have h4 := (hEr _ _).1 hj
      exact edge_inj col (by rw [h3]; exact h4) e
    · intro j hj
      exact Finset.singleton_subset_iff.2 (Finset.mem_image.2
        ⟨j, Finset.mem_erase.2 ⟨(hEr _ _).1 hj, Finset.mem_univ _⟩, rfl⟩)
    · intro j hj e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨h2, h3⟩ := (hLj _ _ _).1 hy
      exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega,
        by rw [h3]; exact (hEr _ _).1 hj⟩, rfl⟩
    · intro i hi j hj hij
      constructor
      · exact Finset.disjoint_singleton.2 (fun e => hij (congrArg Prod.snd e))
      · refine Finset.disjoint_left.2 (fun e he he' => ?_)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨y', hy', e2⟩ := Finset.mem_image.1 he'
        have h3 := ((hLj _ _ _).1 hy).2
        have h3' := ((hLj _ _ _).1 hy').2
        have h4 := (hEr _ _).1 hi
        have e3 := edge_inj col (by rw [h3]; exact h4) e2.symm
        rw [← e3, h3] at h3'
        exact hij h3'
  · intro a _ h _
    rw [ind_prod]
    apply ind_congr
    unfold Cd
    constructor
    · intro H j hj
      have hj' := (hEr _ _).1 hj
      rcases H j (Ne.symm hj') with h1 | ⟨y, hy, hcy, he⟩
      · exact Or.inl ⟨_, Finset.mem_singleton_self _, h1⟩
      · exact Or.inr ⟨edge col x y, Finset.mem_image.2
          ⟨y, (hLj _ _ _).2 ⟨(hlay _ _).1 hy, hcy⟩, rfl⟩, he⟩
    · intro H j hj
      rcases H j ((hEr _ _).2 (Ne.symm hj)) with ⟨e, he, h1⟩ | ⟨e, he, h1⟩
      · left
        rw [Finset.mem_singleton.1 he] at h1
        exact h1
      · right
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨h2, h3⟩ := (hLj _ _ _).1 hy
        exact ⟨y, (hlay _ _).2 h2, h3, h1⟩

def Ax (col : V → Fin q) (ag : V → ℕ) (r : ℕ) (lay : ℕ → Finset V) (x : V)
    (a : Finset (V × Fin q)) (h : Finset (V × V)) : Prop :=
  (ag x < r → Cd col x (lay (ag x)) a h) ∧ (ag x ≠ 0 → ¬ Cd col x (lay (ag x - 1)) a h)

theorem main (col : V → Fin q) (ag : V → ℕ) (r : ℕ) (hag : ∀ x, ag x ≤ r) (p : ℝ)
    (R : Finset (V × Fin q)) (hR : ∀ e, e ∈ R ↔ col e.1 ≠ e.2)
    (E : Finset (V × V)) (hE : ∀ e, e ∈ E ↔ col e.1 < col e.2)
    (act : Finset (V × Fin q) → Finset (V × V) → ℕ → Finset V)
    (h0 : ∀ a h, act a h 0 = ∅)
    (hs : ∀ a h k x, x ∈ act a h (k+1) ↔ x ∈ act a h k ∨ Cs col a h x (act a h k))
    (lay : ℕ → Finset V) (hlay : ∀ k y, y ∈ lay k ↔ ag y < k)
    (Er : Fin q → Finset (Fin q)) (hEr : ∀ i j, j ∈ Er i ↔ j ≠ i)
    (Lj : Fin q → ℕ → Finset V) (hLj : ∀ j k y, y ∈ Lj j k ↔ ag y < k ∧ col y = j)
    (hit : Fin q → ℕ → ℝ)
    (hhit : ∀ i k, hit i k = ∏ j ∈ Er i, (1 - (1 - p) ^ (1 + (Lj j k).card)))
    (ev : Finset (V × Fin q) → Finset (V × V) → ℝ)
    (hev : ∀ a h, ev a h = ind (∀ k ∈ Finset.range (r+1), act a h k = lay k) *
      (p ^ h.card * (1 - p) ^ (E.card - h.card)))
    (G : V → ℝ) (hG : ∀ x, G x = (if ag x < r then hit (col x) (ag x) else 1) -
      (if ag x = 0 then 0 else hit (col x) (ag x - 1))) :
    R.powerset.sum (fun a => (p ^ a.card * (1 - p) ^ (R.card - a.card)) *
      E.powerset.sum (fun h => ev a h)) = Finset.univ.prod G := by
  have L : R.powerset.sum (fun a => (p ^ a.card * (1 - p) ^ (R.card - a.card)) *
      E.powerset.sum (fun h => ev a h)) =
      W2 p R E (fun a h => ind (∀ k ∈ Finset.range (r+1), act a h k = lay k)) := by
    unfold W2 W
    refine Finset.sum_congr rfl (fun a _ => ?_)
    congr 1
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [hev]
    ring
  rw [L, W2_congr p R E _ (fun a h => ∏ x ∈ Finset.univ, ind (Ax col ag r lay x a h)) ?_]
  · rw [W2_prod p R E (Rx col) (Ex col ag) (fun x a h => ind (Ax col ag r lay x a h)) ?_
      Finset.univ ?_ ?_ ?_]
    · refine Finset.prod_congr rfl (fun x _ => ?_)
      rw [hG x]
      rw [W2_congr p _ _ _ (fun a h => (if ag x < r then ind (Cd col x (lay (ag x)) a h) else 1) -
        (if ag x = 0 then 0 else ind (Cd col x (lay (ag x - 1)) a h))) ?_]
      · rw [W2_sub, W2_ite, W2_ite, W2_const, W2_const,
          hit_lemma col ag p x (ag x) (le_refl _) lay hlay Er hEr Lj hLj,
          hit_lemma col ag p x (ag x - 1) (Nat.sub_le _ _) lay hlay Er hEr Lj hLj, hhit, hhit]
      · intro a _ h _
        unfold Ax
        apply ind_split
        intro _ _ hB
        refine cd_mono col a h x _ _ ?_ hB
        intro y hy
        rw [hlay] at hy ⊢
        omega
    · intro x a h
      unfold Ax
      apply ind_congr
      rw [← cd_loc col ag lay hlay x (ag x) (le_refl _),
        ← cd_loc col ag lay hlay x (ag x - 1) (Nat.sub_le _ _)]
    · intro x _ e he
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
      rw [hR]
      exact Ne.symm (Finset.mem_erase.1 hj).1
    · intro x _ e he
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
      rw [hE]
      exact edge_lt col (Finset.mem_filter.1 hy).2.2
    · intro x _ x' _ hxx'
      constructor
      · refine Finset.disjoint_left.2 (fun e he he' => ?_)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨j', _, e2⟩ := Finset.mem_image.1 he'
        exact hxx' (congrArg Prod.fst e2).symm
      · refine Finset.disjoint_left.2 (fun e he he' => ?_)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨y', hy', e2⟩ := Finset.mem_image.1 he'
        have hA := (Finset.mem_filter.1 hy).2.1
        have hB := (Finset.mem_filter.1 hy').2.1
        rcases edge_cases col x y with c1 | c1 <;> rcases edge_cases col x' y' with c2 | c2 <;>
          rw [c1, c2] at e2 <;> simp only [Prod.mk.injEq] at e2
        · exact hxx' e2.1.symm
        · rw [e2.1, e2.2] at hB; omega
        · rw [e2.1, e2.2] at hB; omega
        · exact hxx' e2.2.symm
  · intro a _ h hh
    have hh' : ∀ e ∈ h, col e.1 < col e.2 := fun e he => (hE e).1 (hh he)
    rw [ind_prod]
    apply ind_congr
    rw [rounds r ag hag lay hlay (fun x L => Cs col a h x L)
      (fun x L L' hL H => cs_mono col a h x L L' hL H) (act a h) (h0 a h) (hs a h)]
    constructor
    · intro H x _
      unfold Ax
      rw [← cs_cd col a h hh', ← cs_cd col a h hh']
      exact H x
    · intro H x
      have := H x (Finset.mem_univ x)
      unfold Ax at this
      rw [← cs_cd col a h hh', ← cs_cd col a h hh'] at this
      exact this

end


theorem mem_filter_g {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p d s ↔ a ∈ s ∧ p a := Finset.mem_filter

theorem mem_union_g {α : Type*} {d : DecidableEq α} {s t : Finset α} {a : α} :
    a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union

theorem mem_erase_g {α : Type*} {d : DecidableEq α} {s : Finset α} {a b : α} :
    a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s := Finset.mem_erase

theorem ite_ind {P : Prop} {d : Decidable P} (w : ℝ) : @ite ℝ P d w 0 = ind P * w := by
  by_cases h : P
  · rw [if_pos h, ind_pos h, one_mul]
  · rw [if_neg h, ind_neg h, zero_mul]

theorem ite_c {P : Prop} {d d' : Decidable P} (a b : ℝ) : @ite ℝ P d a b = @ite ℝ P d' a b := by
  rw [Subsingleton.elim d d']

end PEqualNP.Outside.L_lib_3258

theorem PEqualNP.Outside.L_lib_3258 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q n r : Nat, 2 ≤ q → ∀ colors : Fin n → Fin q, ∀ age : Fin n → Fin (r+1),
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
  let V := Fin n
  let U := (Finset.univ : Finset V)
  let Q := (Finset.univ : Finset (Fin q))
  let col : V → Fin q := colors
  let R := (U ×ˢ Q).filter (fun e => col e.1 ≠ e.2)
  let E := (U ×ˢ U).filter (fun e => col e.1 < col e.2)
  let step := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (T : Finset V) =>
    T ∪ U.filter (fun x => ∀ j : Fin q, col x ≠ j →
      (x,j) ∈ a ∨ ∃ y ∈ T, col y = j ∧ ((x,y) ∈ h ∨ (y,x) ∈ h))
  let active := fun (a : Finset (V × Fin q)) (h : Finset (V × V)) (k : Nat) =>
    Nat.rec (motive := fun _ => Finset V) (∅ : Finset V) (fun _ T => step a h T) k
  let wt := fun (prob : ℝ) (M k : Nat) => prob ^ k * (1-prob) ^ (M-k)
  let layer := fun (k : Nat) => U.filter (fun x => (age x).val < k)
  let hit := fun (i : Fin q) (k : Nat) =>
    (Q.erase i).prod (fun j =>
      1 - (1-p)^(1 + ((layer k).filter (fun x => col x = j)).card))
  let prev := fun (i : Fin q) (k : Nat) => if k = 0 then (0 : ℝ) else hit i (k-1)
  R.powerset.sum (fun a => wt p R.card a.card * E.powerset.sum (fun h =>
    if ∀ k ∈ Finset.range (r+1), active a h k = layer k then wt p E.card h.card else 0)) =
    U.prod (fun x =>
      let k := (age x).val
      (if k < r then hit (col x) k else 1) - prev (col x) k)) := by
  intro q n r hq colors age p hp0 hp1 V U Q col R E step active wt layer hit prev
  have hl : ∀ k (y : Fin n), y ∈ layer k ↔ (age y).val < k := fun k y =>
    PEqualNP.Outside.L_lib_3258.mem_filter_g.trans (and_iff_right (Finset.mem_univ y))
  refine PEqualNP.Outside.L_lib_3258.main (V := Fin n) col (fun x => (age x).val) r
    (fun x => Nat.lt_succ_iff.1 (age x).isLt) p R ?_ E ?_ active ?_ ?_ layer hl _ ?_ _ ?_
    hit (fun i k => rfl) _ ?_ _ ?_
  · intro e
    exact PEqualNP.Outside.L_lib_3258.mem_filter_g.trans (and_iff_right (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
  · intro e
    exact PEqualNP.Outside.L_lib_3258.mem_filter_g.trans (and_iff_right (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩))
  · intro a h
    rfl
  · intro a h k x
    exact PEqualNP.Outside.L_lib_3258.mem_union_g.trans (or_congr Iff.rfl
      (PEqualNP.Outside.L_lib_3258.mem_filter_g.trans (and_iff_right (Finset.mem_univ x))))
  · intro i j
    exact PEqualNP.Outside.L_lib_3258.mem_erase_g.trans (and_iff_left (Finset.mem_univ j))
  · intro j k y
    exact PEqualNP.Outside.L_lib_3258.mem_filter_g.trans (and_congr_left' (hl k y))
  · intro a h
    exact PEqualNP.Outside.L_lib_3258.ite_ind _
  · intro x
    exact congrArg₂ HSub.hSub (PEqualNP.Outside.L_lib_3258.ite_c _ _)
      (PEqualNP.Outside.L_lib_3258.ite_c _ _)
