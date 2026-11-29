import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2985_aux

noncomputable def monomial {B : Type*} (s : Finset B) (x : B → Bool) : ZMod 3 :=
  ∏ v ∈ s, if x v then 1 else 0

noncomputable def lowDegree {B : Type*} [Fintype B] (d : ℕ) (f : (B → Bool) → ZMod 3) : Prop :=
  ∃ coeff : Finset B → ZMod 3, (∀ s, d < s.card → coeff s = 0) ∧
    ∀ x, f x = ∑ s : Finset B, coeff s * monomial s x

noncomputable def weight {B : Type*} [Fintype B] (f : (B → Bool) → ZMod 3) : ℕ := by
  classical
  exact (Finset.univ.filter fun x => f x ≠ 0).card

end PEqualNP.Outside.L_lib_2985_aux

namespace PEqualNP.Outside.L_lib_2985_aux

open scoped BigOperators

open scoped Classical in
private theorem monomial_eq_ite {B : Type*} (s : Finset B) (x : B → Bool) :
    monomial s x = if ∀ i ∈ s, x i = true then 1 else 0 := by
  classical
  unfold monomial
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hins : (∀ j ∈ insert i s, x j = true) ↔
        x i = true ∧ (∀ j ∈ s, x j = true) := by
      constructor
      · intro h
        exact ⟨h i (Finset.mem_insert_self i s),
          fun j hj => h j (Finset.mem_insert_of_mem hj)⟩
      · rintro ⟨hxi, hs⟩ j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hxi
        · exact hs j hj
    rw [Finset.prod_insert hi, ih]
    simp only [hins]
    cases hxi : x i <;> by_cases hs : ∀ j ∈ s, x j = true <;> simp [hxi, hs]

theorem monomial_mul {B : Type*} [DecidableEq B] (s t : Finset B) (x : B → Bool) :
    monomial s x * monomial t x = monomial (s ∪ t) x := by
  classical
  have hunion : (∀ i ∈ s ∪ t, x i = true) ↔
      (∀ i ∈ s, x i = true) ∧ (∀ i ∈ t, x i = true) := by
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)),
        fun i hi => h i (Finset.mem_union.mpr (Or.inr hi))⟩
    · rintro ⟨hs, ht⟩ i hi
      exact (Finset.mem_union.mp hi).elim (hs i) (ht i)
  simp only [monomial_eq_ite, hunion]
  by_cases hs : ∀ i ∈ s, x i = true
  · by_cases ht : ∀ i ∈ t, x i = true
    · rw [if_pos hs, if_pos ht, if_pos (And.intro hs ht), one_mul]
    · rw [if_pos hs, if_neg ht, if_neg (fun h => ht h.2), mul_zero]
  · by_cases ht : ∀ i ∈ t, x i = true
    · rw [if_neg hs, if_pos ht, if_neg (fun h => hs h.1), zero_mul]
    · rw [if_neg hs, if_neg ht, if_neg (fun h => hs h.1), zero_mul]

variable {B : Type*} [Fintype B]

private theorem low_scaled_monomial (t : Finset B) (c : ZMod 3) :
    lowDegree t.card (fun x => c * monomial t x) := by
  classical
  refine ⟨fun s => if s = t then c else 0, ?_, ?_⟩
  · intro s hs
    have hst : s ≠ t := by
      rintro rfl
      exact (Nat.lt_irrefl _) hs
    simp [hst]
  · intro x
    rw [Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)]
    simp

theorem low_const (c : ZMod 3) : lowDegree (B := B) 0 (fun _ => c) := by
  simpa [monomial] using low_scaled_monomial (∅ : Finset B) c

theorem low_bit (i : B) : lowDegree 1 (fun x : B → Bool => if x i then 1 else 0) := by
  simpa [monomial] using low_scaled_monomial ({i} : Finset B) (1 : ZMod 3)

variable {d e : ℕ} {f g : (B → Bool) → ZMod 3}

theorem low_add (hf : lowDegree d f) (hg : lowDegree e g) :
    lowDegree (max d e) (fun x => f x + g x) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun s => a s + b s, ?_, ?_⟩
  · intro s hs
    simp [ha s (lt_of_le_of_lt (le_max_left d e) hs),
      hb s (lt_of_le_of_lt (le_max_right d e) hs)]
  · intro x
    simp only [hfa x, hgb x, add_mul, Finset.sum_add_distrib]

theorem low_sub (hf : lowDegree d f) (hg : lowDegree e g) :
    lowDegree (max d e) (fun x => f x - g x) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun s => a s - b s, ?_, ?_⟩
  · intro s hs
    simp [ha s (lt_of_le_of_lt (le_max_left d e) hs),
      hb s (lt_of_le_of_lt (le_max_right d e) hs)]
  · intro x
    simp only [hfa x, hgb x, sub_mul, Finset.sum_sub_distrib]

theorem low_smul (c : ZMod 3) (hf : lowDegree d f) :
    lowDegree d (fun x => c * f x) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨fun s => c * a s, ?_, ?_⟩
  · intro s hs
    simp [ha s hs]
  · intro x
    simp only [hfa x, Finset.mul_sum, mul_assoc]

theorem low_ite_bit (i : B) (a b : ZMod 3) :
    lowDegree 1 (fun x : B → Bool => if x i then a else b) := by
  have heq : (fun x : B → Bool => b + (a - b) * (if x i then 1 else 0)) =
      (fun x => if x i then a else b) := by
    funext x
    cases hx : x i <;> simp [hx] <;> ring
  rw [← heq]
  simpa using low_add (low_const (B := B) b) (low_smul (a - b) (low_bit i))

theorem low_mul (hf : lowDegree d f) (hg : lowDegree e g) :
    lowDegree (d + e) (fun x => f x * g x) := by
  classical
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg

  let coeff : Finset B → ZMod 3 := fun s =>
    ∑ p : Finset B × Finset B, if p.1 ∪ p.2 = s then a p.1 * b p.2 else 0
  refine ⟨coeff, ?_, ?_⟩
  · intro s hs
    unfold coeff
    apply Finset.sum_eq_zero
    intro p _
    by_cases h : p.1 ∪ p.2 = s
    · have hcard : s.card ≤ p.1.card + p.2.card :=
        h ▸ Finset.card_union_le p.1 p.2
      by_cases hp : d < p.1.card
      · simp [h, ha p.1 hp]
      · have hq : e < p.2.card := by omega
        simp [h, hb p.2 hq]
    · simp [h]
  · intro x
    calc
      f x * g x =
          (∑ s : Finset B, a s * monomial s x) *
            (∑ t : Finset B, b t * monomial t x) := by rw [hfa x, hgb x]
      _ = ∑ p : Finset B × Finset B,
            (a p.1 * monomial p.1 x) * (b p.2 * monomial p.2 x) := by
        rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      _ = ∑ p : Finset B × Finset B, (a p.1 * b p.2) * monomial (p.1 ∪ p.2) x := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← monomial_mul p.1 p.2 x]
        ac_rfl
      _ = ∑ p : Finset B × Finset B, ∑ s : Finset B,
            (if p.1 ∪ p.2 = s then a p.1 * b p.2 else 0) * monomial s x := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_eq_single (p.1 ∪ p.2)
          (fun s _ hs => by simp [Ne.symm hs]) (by simp), if_pos rfl]
      _ = ∑ s : Finset B, ∑ p : Finset B × Finset B,
            (if p.1 ∪ p.2 = s then a p.1 * b p.2 else 0) * monomial s x := Finset.sum_comm
      _ = ∑ s : Finset B, coeff s * monomial s x := by
        simp only [coeff, Finset.sum_mul]

theorem low_prod {ι : Type*} (E : Finset ι) (F : ι → (B → Bool) → ZMod 3)
    (h : ∀ i ∈ E, lowDegree 1 (F i)) :
    lowDegree E.card (fun x => ∏ i ∈ E, F i x) := by
  classical
  revert h
  induction E using Finset.induction_on with
  | empty =>
    intro _
    simpa using low_const (B := B) 1
  | @insert i E hi ih =>
    intro h
    have h₁ := h i (Finset.mem_insert_self i E)
    have hE := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Nat.add_comm 1 E.card]
      using low_mul h₁ hE

end PEqualNP.Outside.L_lib_2985_aux

namespace PEqualNP.Outside.L_lib_2985_aux

private def weightCompletion {B : Type*} [Fintype B] [DecidableEq B]
    (s : Finset B) (y : (sᶜ : Finset B) → Bool) (u : Finset B) (i : B) : Bool :=
  if hi : i ∈ s then decide (i ∈ u) else y ⟨i, Finset.mem_compl.mpr hi⟩

private theorem weightCompletion_monomial {B : Type*} [Fintype B] [DecidableEq B]
    (s t u : Finset B) (y : (sᶜ : Finset B) → Bool) :
    monomial t (weightCompletion s y u) =
      if t ∩ s ⊆ u then monomial t (weightCompletion s y s) else 0 := by
  unfold monomial
  by_cases h : t ∩ s ⊆ u
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i hit
    by_cases his : i ∈ s
    · have hiu := h (Finset.mem_inter.mpr ⟨hit, his⟩)
      simp [weightCompletion, his, hiu]
    · simp [weightCompletion, his]
  · rw [if_neg h]
    obtain ⟨i, hi, hiu⟩ := Finset.not_subset.mp h
    obtain ⟨hit, his⟩ := Finset.mem_inter.mp hi
    exact Finset.prod_eq_zero hit (by simp [weightCompletion, his, hiu])

theorem lowDegree_weight {B : Type*} [Fintype B] {d : ℕ} {f : (B → Bool) → ZMod 3}
    (hf : lowDegree d f) (hn : ∃ x, f x ≠ 0) :
    2 ^ (Fintype.card B - d) ≤ weight f := by
  classical
  obtain ⟨c, hc, heval⟩ := hf
  obtain ⟨x, hx⟩ := hn
  let support := (Finset.univ : Finset (Finset B)).filter (fun t => c t ≠ 0)
  have hsupp : support.Nonempty := by
    by_contra h
    apply hx
    rw [heval x]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases hz : c t = 0
    · simp [hz]
    · exact (h ⟨t, Finset.mem_filter.mpr ⟨ht, hz⟩⟩).elim
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image support Finset.card hsupp
  have hcs : c s ≠ 0 := (Finset.mem_filter.mp hs).2
  have hsd : s.card ≤ d := le_of_not_gt (fun h => hcs (hc s h))

  have hex : ∀ y : (sᶜ : Finset B) → Bool, ∃ u, f (weightCompletion s y u) ≠ 0 := by
    intro y
    let a : Finset B → ZMod 3 := fun t => c t * monomial t (weightCompletion s y s)
    let g : Finset B → ZMod 3 := fun u =>
      ∑ t ∈ Finset.univ.filter (fun t : Finset B => t ∩ s = u), a t
    have hgs : g s = c s := by
      calc
        g s = a s := by
          dsimp only [g]
          refine Finset.sum_eq_single_of_mem s (by simp) ?_
          intro t ht hts
          have hst : s ⊆ t := by
            rw [← (Finset.mem_filter.mp ht).2]
            exact Finset.inter_subset_left
          have hzero : c t = 0 := by
            by_contra hct
            have hcard := hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hct⟩)
            exact hts (Finset.eq_of_subset_of_card_le hst hcard).symm
          simp [a, hzero]
        _ = c s := by
          have hmono : monomial s (weightCompletion s y s) = 1 := by
            unfold monomial
            exact Finset.prod_eq_one (fun i hi => by simp [weightCompletion, hi])
          simp [a, hmono]

    let nonzero := (Finset.univ : Finset (Finset B)).filter (fun t => g t ≠ 0)
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image nonzero Finset.card
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hgs]⟩⟩
    let subsets := (Finset.univ : Finset (Finset B)).filter (fun t => t ⊆ u)
    have hvalue : f (weightCompletion s y u) = g u := by
      calc
        f (weightCompletion s y u) =
            ∑ t : Finset B, if t ∩ s ⊆ u then a t else 0 := by
          rw [heval]
          apply Finset.sum_congr rfl
          intro t _
          rw [weightCompletion_monomial]
          by_cases htu : t ∩ s ⊆ u <;> simp [htu, a]
        _ = ∑ v ∈ subsets, g v := by
          rw [← Finset.sum_filter]
          symm
          simpa only [g, subsets, Finset.mem_filter, Finset.mem_univ, true_and] using
            Finset.sum_fiberwise_eq_sum_filter Finset.univ subsets (fun t => t ∩ s) a
        _ = g u := by
          refine Finset.sum_eq_single_of_mem u (by simp [subsets]) ?_
          intro t ht htu
          by_contra hgt
          have hcard := hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          exact htu (Finset.eq_of_subset_of_card_le (Finset.mem_filter.mp ht).2 hcard)
    refine ⟨u, ?_⟩
    rw [hvalue]
    exact (Finset.mem_filter.mp hu).2

  let lift (y : (sᶜ : Finset B) → Bool) : {z : B → Bool // f z ≠ 0} :=
    ⟨weightCompletion s y (Classical.choose (hex y)), Classical.choose_spec (hex y)⟩
  have hinj : Function.Injective lift := by
    intro y z hyz
    funext i
    have hi : (i : B) ∉ s := Finset.mem_compl.mp i.property
    simpa [lift, weightCompletion, hi] using congrFun (congrArg Subtype.val hyz) (i : B)
  calc
    2 ^ (Fintype.card B - d) ≤ 2 ^ (Fintype.card B - s.card) :=
      pow_le_pow_right' (by decide : (1 : ℕ) ≤ 2) (Nat.sub_le_sub_left hsd _)
    _ = Fintype.card ((sᶜ : Finset B) → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl]
    _ ≤ Fintype.card {z : B → Bool // f z ≠ 0} := Fintype.card_le_of_injective lift hinj
    _ = weight f := by
      unfold weight
      exact Fintype.card_of_subtype _ (by intro z; simp)

end PEqualNP.Outside.L_lib_2985_aux

namespace PEqualNP.Outside.L_lib_2985_aux

private def colorField : Fin 3 ≃ ZMod 3 where
  toFun c := (c.val : ZMod 3)
  invFun a := ⟨a.val, ZMod.val_lt a⟩
  left_inv c := Fin.ext (ZMod.val_natCast_of_lt c.isLt)
  right_inv a := ZMod.natCast_zmod_val a

private def colorPick {A : Type*} (lo hi : A) (b : Bool) : A :=
  if b then hi else lo

private theorem colorPick_injective {A : Type*} {lo hi : A} (hne : lo ≠ hi) :
    Function.Injective (colorPick lo hi) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (hne (by simpa [colorPick] using h)).elim
  · exact (hne (by simpa [colorPick] using h.symm)).elim
  · rfl

private theorem colorStep_ne (b : Bool) : colorPick (1 : ZMod 3) 2 b ≠ 0 := by
  cases b <;> decide

private theorem colorStep_exists {a : ZMod 3} (ha : a ≠ 0) :
    ∃ b : Bool, colorPick (1 : ZMod 3) 2 b = a := by
  have h : ∀ c : Fin 3, colorField c ≠ 0 →
      ∃ b : Bool, colorPick (1 : ZMod 3) 2 b = colorField c := by
    intro c hc
    fin_cases c
    · exact (hc (by decide)).elim
    · exact ⟨false, by decide⟩
    · exact ⟨true, by decide⟩
  simpa only [Equiv.apply_symm_apply] using
    h (colorField.symm a) (by simpa only [Equiv.apply_symm_apply] using ha)

noncomputable def colorFixed {k : ℕ} (L : Fin k → Finset (Fin 3)) (P : Finset (Fin k)) :
    Finset (Fin k) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter fun i => (L i).card = 1 ∨ i ∈ P

def colorProper {k m : ℕ} (L : Fin k → Finset (Fin 3)) (N : Fin m → Finset (Fin k))
    (R : Finset (Fin m × Fin k)) (P : Finset (Fin k)) (x : Fin k → Fin 3)
    (z : (Fin k → Fin 3) × (Fin m → Fin 3)) : Prop :=
  (∀ i, z.1 i ∈ L i) ∧ (∀ i ∈ P, z.1 i = x i) ∧
    ∀ j, ∀ i ∈ N j, (j, i) ∉ R → z.1 i ≠ z.2 j

noncomputable def colorings {k m : ℕ} (L : Fin k → Finset (Fin 3))
    (N : Fin m → Finset (Fin k)) (R : Finset (Fin m × Fin k))
    (P : Finset (Fin k)) (x : Fin k → Fin 3) :
    Finset ((Fin k → Fin 3) × (Fin m → Fin 3)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  Finset.univ.filter (colorProper L N R P x)

noncomputable def colorNonpivot {k m : ℕ} (N : Fin m → Finset (Fin k))
    (R : Finset (Fin m × Fin k)) (p : Fin m → Fin k) : Finset (Fin m × Fin k) := by
  classical
  exact Finset.univ.filter fun e => e.2 ∈ N e.1 ∧ e ∉ R ∧ e.2 ≠ p e.1

private theorem colorLow_const_one {B : Type*} [Fintype B] (a : ZMod 3) :
    lowDegree 1 (fun _ : B → Bool => a) := by
  have h : lowDegree 0 (fun _ : B → Bool => a) := low_const a
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, fun s hs => hc s (by omega), he⟩

theorem color_count_nonpivot {k m : ℕ} (L : Fin k → Finset (Fin 3))
    (N : Fin m → Finset (Fin k)) (R : Finset (Fin m × Fin k))
    (P : Finset (Fin k)) (x : Fin k → Fin 3)
    (hL : ∀ i, (L i).card = 1 ∨ (L i).card = 2)
    (p : Fin m → Fin k) (hp : ∀ j, p j ∈ N j ∧ (j, p j) ∉ R)
    (hpos : 0 < (colorings L N R P x).card) :
    2 ^ (k - (colorFixed L P).card + m - (colorNonpivot N R p).card) ≤
      (colorings L N R P x).card := by
  classical
  let Z := (Fin k → Fin 3) × (Fin m → Fin 3)
  let F := (Finset.univ : Finset (Fin k)) \ colorFixed L P
  let B := (↑F : Type) ⊕ Fin m
  let E := colorNonpivot N R p
  have hB : Fintype.card B = k - (colorFixed L P).card + m := by
    dsimp only [B]
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    simp only [F, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hF (i : Fin k) : i ∈ F ↔ ¬ ((L i).card = 1 ∨ i ∈ P) := by
    simp [F, colorFixed]
  have hE (j : Fin m) (i : Fin k) :
      (j, i) ∈ E ↔ i ∈ N j ∧ (j, i) ∉ R ∧ i ≠ p j := by
    simp [E, colorNonpivot]
  have hProper (z : Z) : z ∈ colorings L N R P x ↔ colorProper L N R P x z := by
    simp [colorings]
  obtain ⟨z0, hz0⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzL, hzP, _⟩ := (hProper z0).mp hz0

  have hAlt : ∀ i : (↑F : Type), ∃ c : Fin 3, c ∈ L i.1 ∧ c ≠ z0.1 i.1 ∧
      ∀ a ∈ L i.1, a = z0.1 i.1 ∨ a = c := by
    intro i
    have ht : (L i.1).card = 2 :=
      (hL i.1).resolve_left (fun h => (hF i.1).mp i.2 (Or.inl h))
    have hs : ((L i.1).erase (z0.1 i.1)).card = 1 := by
      rw [Finset.card_erase_of_mem (hzL i.1), ht]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hs
    have hcm : c ∈ (L i.1).erase (z0.1 i.1) := by simp [hc]
    refine ⟨c, (Finset.mem_erase.mp hcm).2, (Finset.mem_erase.mp hcm).1, ?_⟩
    intro a ha
    by_cases he : a = z0.1 i.1
    · exact Or.inl he
    · have ham : a ∈ (L i.1).erase (z0.1 i.1) := Finset.mem_erase.mpr ⟨he, ha⟩
      rw [hc] at ham
      exact Or.inr (Finset.mem_singleton.mp ham)
  choose alt ha using hAlt

  let terminal (b : B → Bool) (i : Fin k) : Fin 3 :=
    if hi : i ∈ F then colorPick (z0.1 i) (alt ⟨i, hi⟩) (b (.inl ⟨i, hi⟩)) else z0.1 i
  let center (b : B → Bool) (j : Fin m) : ZMod 3 :=
    colorField (terminal b (p j)) + colorPick 1 2 (b (.inr j))
  let decode (b : B → Bool) : Z :=
    (terminal b, fun j => colorField.symm (center b j))
  let factor (e : Fin m × Fin k) (b : B → Bool) : ZMod 3 :=
    colorField (terminal b e.2) - center b e.1
  let product (b : B → Bool) : ZMod 3 := ∏ e ∈ E, factor e b

  have hdecode_inj : Function.Injective decode := by
    intro a b hab
    have ht (i : Fin k) : terminal a i = terminal b i :=
      congrArg (fun z : Z => z.1 i) hab
    funext v
    cases v with
    | inl i =>
      have he := ht i.1
      simp only [terminal, dif_pos i.2] at he
      exact colorPick_injective (ha i).2.1.symm he
    | inr j =>
      have hc : center a j = center b j := by
        simpa only [decode, Equiv.apply_symm_apply] using
          congrArg (fun z : Z => colorField (z.2 j)) hab
      simp only [center, ht (p j)] at hc
      exact colorPick_injective (by decide : (1 : ZMod 3) ≠ 2) (add_left_cancel hc)

  have hencode (z : Z) (hz : z ∈ colorings L N R P x) : ∃ b, decode b = z := by
    obtain ⟨hzL', hzP', hzE'⟩ := (hProper z).mp hz
    have htc (i : (↑F : Type)) :
        ∃ b : Bool, colorPick (z0.1 i.1) (alt i) b = z.1 i.1 := by
      rcases (ha i).2.2 _ (hzL' i.1) with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    have hcc (j : Fin m) : ∃ b : Bool, colorPick (1 : ZMod 3) 2 b =
        colorField (z.2 j) - colorField (z.1 (p j)) := by
      apply colorStep_exists
      intro he
      exact hzE' j (p j) (hp j).1 (hp j).2
        (colorField.injective (sub_eq_zero.mp he).symm)
    choose t ht using htc
    choose c hc using hcc
    let b : B → Bool := Sum.elim t c
    have hterminal (i : Fin k) : terminal b i = z.1 i := by
      by_cases hi : i ∈ F
      · simpa only [terminal, dif_pos hi, b, Sum.elim_inl] using ht ⟨i, hi⟩
      · have hfixed : (L i).card = 1 ∨ i ∈ P := by
          by_contra hn
          exact hi ((hF i).mpr hn)
        rw [show terminal b i = z0.1 i by simp only [terminal, dif_neg hi]]
        rcases hfixed with hsingle | hpin
        · exact Finset.card_le_one.mp (by omega : (L i).card ≤ 1) _ (hzL i) _ (hzL' i)
        · exact (hzP i hpin).trans (hzP' i hpin).symm
    refine ⟨b, Prod.ext (funext hterminal) (funext fun j => ?_)⟩
    apply colorField.injective
    change colorField (colorField.symm (center b j)) = colorField (z.2 j)
    rw [Equiv.apply_symm_apply]
    change colorField (terminal b (p j)) + colorPick 1 2 (c j) = colorField (z.2 j)
    rw [hterminal, hc]
    ring

  have hfactor (b : B → Bool) (e : Fin m × Fin k) :
      factor e b ≠ 0 ↔ (decode b).1 e.2 ≠ (decode b).2 e.1 := by
    change colorField (terminal b e.2) - center b e.1 ≠ 0 ↔
      terminal b e.2 ≠ colorField.symm (center b e.1)
    constructor
    · intro hn he
      exact hn (sub_eq_zero.mpr (by
        simpa only [Equiv.apply_symm_apply] using congrArg colorField he))
    · intro hn he
      apply hn
      apply colorField.injective
      simpa only [Equiv.apply_symm_apply] using sub_eq_zero.mp he

  have hvalid (b : B → Bool) : product b ≠ 0 ↔ decode b ∈ colorings L N R P x := by
    rw [hProper]
    constructor
    · intro hb
      have hn : ∀ e ∈ E, factor e b ≠ 0 := Finset.prod_ne_zero_iff.mp hb
      refine ⟨?_, ?_, ?_⟩
      · intro i
        change terminal b i ∈ L i
        by_cases hi : i ∈ F
        · cases hb' : b (.inl ⟨i, hi⟩)
          · simpa [terminal, hi, hb', colorPick] using hzL i
          · simpa [terminal, hi, hb', colorPick] using (ha ⟨i, hi⟩).1
        · simpa only [terminal, dif_neg hi] using hzL i
      · intro i hi
        have hnot : i ∉ F := fun h => (hF i).mp h (Or.inr hi)
        change terminal b i = x i
        simpa only [terminal, dif_neg hnot] using hzP i hi
      · intro j i hi hR
        by_cases he : i = p j
        · subst i
          intro h
          have hc : colorField (terminal b (p j)) =
              colorField (terminal b (p j)) + colorPick 1 2 (b (.inr j)) := by
            simpa only [decode, center, Equiv.apply_symm_apply] using congrArg colorField h
          have hcancel : colorField (terminal b (p j)) + 0 =
              colorField (terminal b (p j)) + colorPick 1 2 (b (.inr j)) := by
            simpa only [add_zero] using hc
          exact colorStep_ne _ (add_left_cancel hcancel).symm
        · exact (hfactor b (j, i)).mp (hn (j, i) ((hE j i).mpr ⟨hi, hR, he⟩))
    · intro hb
      apply Finset.prod_ne_zero_iff.mpr
      rintro ⟨j, i⟩ he
      obtain ⟨hi, hR, _⟩ := (hE j i).mp he
      exact (hfactor b (j, i)).mpr (hb.2.2 j i hi hR)

  have hterminalLow (i : Fin k) : lowDegree 1 (fun b => colorField (terminal b i)) := by
    by_cases hi : i ∈ F
    · have hchoice : (fun b : B → Bool => colorField (terminal b i)) =
          (fun b => if b (.inl ⟨i, hi⟩) then colorField (alt ⟨i, hi⟩) else colorField (z0.1 i)) := by
        funext b
        cases hb : b (.inl ⟨i, hi⟩) <;> simp [terminal, hi, colorPick, hb]
      rw [hchoice]
      apply low_ite_bit
    · simpa only [terminal, dif_neg hi] using
        (colorLow_const_one (B := B) (colorField (z0.1 i)))
  have hcenterLow (j : Fin m) : lowDegree 1 (fun b => center b j) := by
    have hs : lowDegree 1 (fun b : B → Bool => colorPick (1 : ZMod 3) 2 (b (.inr j))) := by
      simp only [colorPick]
      apply low_ite_bit
    simpa only [max_self] using low_add (hterminalLow (p j)) hs
  have hfactorLow (e : Fin m × Fin k) : lowDegree 1 (factor e) := by
    simpa only [max_self] using low_sub (hterminalLow e.2) (hcenterLow e.1)
  have hproductLow : lowDegree E.card product := by
    exact low_prod E factor (fun e _ => hfactorLow e)
  have hnonzero : ∃ b, product b ≠ 0 := by
    obtain ⟨b, hb⟩ := hencode z0 hz0
    exact ⟨b, (hvalid b).mpr (hb.symm ▸ hz0)⟩
  have hweight : weight product ≤ (colorings L N R P x).card := by
    unfold weight
    refine Finset.card_le_card_of_injOn decode ?_ hdecode_inj.injOn
    intro b hb
    exact (hvalid b).mp (Finset.mem_filter.mp hb).2
  have hlower := (lowDegree_weight hproductLow hnonzero).trans hweight
  simpa only [hB, E] using hlower

theorem color_count_bound {k m : ℕ} (L : Fin k → Finset (Fin 3))
    (N : Fin m → Finset (Fin k))
    (hL : ∀ i, (L i).card = 1 ∨ (L i).card = 2)
    (R : Finset (Fin m × Fin k)) (P : Finset (Fin k)) (x : Fin k → Fin 3)
    (p : Fin m → Fin k) (hpN : ∀ j, p j ∈ N j) (hpR : ∀ j, (j, p j) ∉ R) :
    let E := (Finset.univ : Finset (Fin m × Fin k)).filter
      (fun e => e.2 ∈ N e.1 ∧ e ∉ R ∧ e.2 ≠ p e.1)
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let count := ((Finset.univ : Finset ((Fin k → Fin 3) × (Fin m → Fin 3))).filter
      (fun z => (∀ i, z.1 i ∈ L i) ∧ (∀ i ∈ P, z.1 i = x i) ∧
        ∀ j, ∀ i ∈ N j, (j, i) ∉ R → z.1 i ≠ z.2 j)).card
    let fixed := (Finset.univ.filter (fun i : Fin k => (L i).card = 1 ∨ i ∈ P)).card
    0 < count → E.card = 3 * m - R.card - m →
      2 ^ (k - fixed + m - (3 * m - R.card - m)) ≤ count := by
  classical
  dsimp only
  intro hpos hbudget
  have hp (j : Fin m) : p j ∈ N j ∧ (j, p j) ∉ R := ⟨hpN j, hpR j⟩
  have hE : colorNonpivot N R p =
      (Finset.univ : Finset (Fin m × Fin k)).filter
        (fun e => e.2 ∈ N e.1 ∧ e ∉ R ∧ e.2 ≠ p e.1) := by
    ext e
    simp [colorNonpivot]
  have h := color_count_nonpivot L N R P x hL p hp hpos
  rw [hE, hbudget] at h
  exact h

end PEqualNP.Outside.L_lib_2985_aux

namespace PEqualNP.Outside.L_lib_2985_aux

noncomputable def incidenceEdges {k m : ℕ} (N : Fin m → Finset (Fin k)) :
    Finset (Fin m × Fin k) :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  Finset.univ.filter (fun e => e.2 ∈ N e.1)

theorem incidenceEdges_card {k m : ℕ} (N : Fin m → Finset (Fin k))
    (hN : ∀ j, (N j).card = 3) : (incidenceEdges N).card = 3 * m := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  rw [incidenceEdges, Finset.card_filter, Fintype.sum_prod_type]
  calc
    (∑ j : Fin m, ∑ i : Fin k, if i ∈ N j then 1 else 0) =
        ∑ j : Fin m, (N j).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfilter : (Finset.univ.filter (fun i : Fin k => i ∈ N j)) = N j := by
        ext i
        simp
      rw [← Finset.card_filter, hfilter]
    _ = 3 * m := by simp [hN, Nat.mul_comm]

theorem sum_incidence_degrees {k m : ℕ} (N : Fin m → Finset (Fin k))
    (hN : ∀ j, (N j).card = 3) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∑ i : Fin k, (Finset.univ.filter (fun j : Fin m => i ∈ N j)).card) =
      3 * m := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  calc
    (∑ i : Fin k, (Finset.univ.filter (fun j : Fin m => i ∈ N j)).card) =
        (incidenceEdges N).card := by
      conv_rhs => rw [incidenceEdges, Finset.card_filter, Fintype.sum_prod_type,
        Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
    _ = 3 * m := incidenceEdges_card N hN

theorem nonpivot_incidence_card {k m : ℕ} (N : Fin m → Finset (Fin k))
    (hN : ∀ j, (N j).card = 3) (R : Finset (Fin m × Fin k))
    (hR : ∀ e ∈ R, e.2 ∈ N e.1) (pivot : Fin m → Fin k)
    (hpN : ∀ j, pivot j ∈ N j) (hpR : ∀ j, (j, pivot j) ∉ R) :
    R.card ≤ 2 * m ∧ (colorNonpivot N R pivot).card = 3 * m - R.card - m := by
  classical
  let Q : Finset (Fin m × Fin k) := Finset.univ.image (fun j => (j, pivot j))
  have hQR : Q ⊆ incidenceEdges N \ R := by
    intro e he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    simp [incidenceEdges, hpN j, hpR j]
  have hRsub : R ⊆ incidenceEdges N := by
    intro e he
    simp [incidenceEdges, hR e he]
  have hQcard : Q.card = m := by
    have hinj : Function.Injective (fun j : Fin m => (j, pivot j)) :=
      fun _ _ h => congrArg Prod.fst h
    simp [Q, Finset.card_image_of_injective _ hinj]
  have hSurvCard : (incidenceEdges N \ R).card = 3 * m - R.card := by
    rw [Finset.card_sdiff_of_subset hRsub, incidenceEdges_card N hN]
  have hRle : R.card ≤ 2 * m := by
    have hPivotLe := Finset.card_le_card hQR
    have hRemovedLe := Finset.card_le_card hRsub
    rw [hQcard, hSurvCard] at hPivotLe
    rw [incidenceEdges_card N hN] at hRemovedLe
    omega
  have hE : colorNonpivot N R pivot = (incidenceEdges N \ R) \ Q := by
    have hQmem (e : Fin m × Fin k) : e ∈ Q ↔ e.2 = pivot e.1 := by
      constructor
      · intro he
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
        rfl
      · intro he
        apply Finset.mem_image.mpr
        exact ⟨e.1, Finset.mem_univ _, Prod.ext rfl he.symm⟩
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      colorNonpivot, incidenceEdges, hQmem]
    tauto
  refine ⟨hRle, ?_⟩
  rw [hE, Finset.card_sdiff_of_subset hQR, hSurvCard, hQcard]

theorem incidence_deficiency_balance {k m : ℕ} (deg : Fin k → ℕ)
    (hdeg : (∑ i : Fin k, deg i) = 3 * m) :
    ((∑ i : Fin k, (3 - deg i) : ℕ) : ℤ) -
      ((∑ i : Fin k, (deg i - 3) : ℕ) : ℤ) = 3 * (k : ℤ) - 3 * (m : ℤ) := by
  have hdegInt : (∑ i : Fin k, (deg i : ℤ)) = 3 * (m : ℤ) := by
    exact_mod_cast hdeg
  have hsplit (i : Fin k) :
      ((3 - deg i : ℕ) : ℤ) - ((deg i - 3 : ℕ) : ℤ) = 3 - (deg i : ℤ) := by
    by_cases h : deg i ≤ 3
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, Nat.cast_sub h] <;> omega
    · have h' : 3 ≤ deg i := by omega
      rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, Nat.cast_sub h'] <;> omega
  simp only [Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  simp only [hsplit, Finset.sum_sub_distrib, hdegInt, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem terminal_budget_of_countBound {k m removed fixed count : ℕ}
    (hfixed : fixed ≤ k) (hR : removed ≤ 2 * m) (hcount : 0 < count)
    (countBound : 2 ^ (k - fixed + m - (3 * m - removed - m)) ≤ count) :
    k + removed ≤ m + fixed + Nat.log2 count := by
  have hlog : k - fixed + m - (3 * m - removed - m) ≤ Nat.log2 count :=
    (Nat.le_log2 (by omega : count ≠ 0)).mpr countBound
  by_cases hsmall : k + removed ≤ m + fixed
  · omega
  · have hexponent :
        k - fixed + m - (3 * m - removed - m) + (m + fixed) = k + removed := by
      omega
    omega

theorem incidence_budget_of_countBound {k m removed fixed count : ℕ}
    (deg : Fin k → ℕ) (hdeg : (∑ i : Fin k, deg i) = 3 * m)
    (hfixed : fixed ≤ k) (hR : removed ≤ 2 * m) (hcount : 0 < count)
    (countBound : 2 ^ (k - fixed + m - (3 * m - removed - m)) ≤ count) :
    3 * removed + (∑ i : Fin k, (3 - deg i)) ≤
      (∑ i : Fin k, (deg i - 3)) + 3 * (fixed + Nat.log2 count) := by
  have hbudget := terminal_budget_of_countBound hfixed hR hcount countBound
  have hbalance := incidence_deficiency_balance deg hdeg
  omega

end PEqualNP.Outside.L_lib_2985_aux

open PEqualNP.Outside.L_lib_2985_aux in
theorem PEqualNP.Outside.L_lib_2985 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k m : Nat),
  let I := Fin k
  let J := Fin m
  let C := Fin 3
  ∀ (L : I → Finset C) (N : J → Finset I),
    (∀ i, (L i).card = 1 ∨ (L i).card = 2) → (∀ j, (N j).card = 3) →
    ∀ (R : Finset (J × I)), (∀ e ∈ R, e.2 ∈ N e.1) →
      (∀ j, ∃ i ∈ N j, (j,i) ∉ R) →
      ∀ (P : Finset I) (x : I → C),
        let Z := (I → C) × (J → C)
        let count := ((Finset.univ : Finset Z).filter (fun z =>
          (∀ i, z.1 i ∈ L i) ∧ (∀ i ∈ P, z.1 i = x i) ∧
          ∀ j, ∀ i ∈ N j, (j,i) ∉ R → z.1 i ≠ z.2 j)).card
        let deg := fun i : I => (Finset.univ.filter (fun j : J => i ∈ N j)).card
        let fixed := (Finset.univ.filter (fun i : I => (L i).card = 1 ∨ i ∈ P)).card
        0 < count →
          3*R.card + (∑ i : I, (3-deg i)) ≤
            (∑ i : I, (deg i-3)) + 3*(fixed + Nat.log2 count)) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro k m
  dsimp only
  intro L N hL hN R hR hsurv P x
  intro hcount
  have hColorings : (colorings L N R P x).card =
      ((Finset.univ : Finset ((Fin k → Fin 3) × (Fin m → Fin 3))).filter (fun z =>
        (∀ i, z.1 i ∈ L i) ∧ (∀ i ∈ P, z.1 i = x i) ∧
        ∀ j, ∀ i ∈ N j, (j, i) ∉ R → z.1 i ≠ z.2 j)).card := by
    unfold colorings
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  have hFixed : (colorFixed L P).card =
      (Finset.univ.filter (fun i : Fin k => (L i).card = 1 ∨ i ∈ P)).card := by
    unfold colorFixed
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  rw [← hColorings] at hcount ⊢
  rw [← hFixed]
  choose pivot hpN hpR using hsurv
  obtain ⟨hRcard, hEcard⟩ := nonpivot_incidence_card N hN R hR pivot hpN hpR
  have hFixedLe : (colorFixed L P).card ≤ k := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ (colorFixed L P))
  apply incidence_budget_of_countBound _ (sum_incidence_degrees N hN) hFixedLe hRcard hcount
  simpa only [hEcard] using
    color_count_nonpivot L N R P x hL pivot (fun j => ⟨hpN j, hpR j⟩) hcount
