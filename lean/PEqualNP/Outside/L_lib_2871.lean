import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2871

private abbrev V (k n : ℕ) := Fin k × Bool × Fin n × Bool

private def F (k n : ℕ) (x : V k n → Bool) : Prop :=
  ∀ a : Fin k, ∃ b : Bool, ∀ i : Fin n, x (a, b, i, false) = x (a, b, i, true)

private def merge {k n : ℕ} (S : Finset (V k n)) (x y : V k n → Bool) : V k n → Bool :=
  fun v => if v ∈ S then x v else y v

private def res {k n : ℕ} (S : Finset (V k n)) (x : V k n → Bool) : (V k n → Bool) → Prop :=
  fun y => F k n (merge S x y)

private def onePred {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) (i : Fin n) : Prop :=
  ((a, b, i, false) ∈ S) ≠ ((a, b, i, true) ∈ S)

private instance instDecOnePred {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) (i : Fin n) :
    Decidable (onePred S a b i) := by
  unfold onePred
  infer_instance

private def bothPred {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) (i : Fin n) : Prop :=
  (a, b, i, false) ∈ S ∧ (a, b, i, true) ∈ S

private instance instDecBothPred {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) (i : Fin n) :
    Decidable (bothPred S a b i) := by
  unfold bothPred
  infer_instance

private def oneSet {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => onePred S a b i)

private def bothSet {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => bothPred S a b i)

private def uClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) : ℕ :=
  (if (bothSet S a b).card < n then 2 ^ (oneSet S a b).card else 0) +
  (if 0 < (bothSet S a b).card then 1 else 0)

private def fullClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) : Prop :=
  ∀ (i : Fin n) (s : Bool), (a, b, i, s) ∈ S

private instance instDecFullClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    Decidable (fullClean S a b) := by
  unfold fullClean
  infer_instance

private def deadClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) : Prop :=
  ∀ b : Bool, ∃ i : Fin n, (a, b, i, false) ∈ S ∧ (a, b, i, true) ∈ S

private instance instDecDeadClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    Decidable (deadClean S a) := by
  unfold deadClean
  infer_instance

private def countClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) : ℕ :=
  uClean S a false * uClean S a true + (if ∃ b : Bool, fullClean S a b then 1 else 0)

private lemma bothCard_eq_n_iff {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    (bothSet S a b).card = n ↔ fullClean S a b := by
  have hle : (bothSet S a b).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_fin] at hle
  constructor
  · intro hcard i s
    have huniv : bothSet S a b = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_fin]
      exact hcard
    have hi : i ∈ bothSet S a b := by rw [huniv]; exact Finset.mem_univ i
    have hb := (Finset.mem_filter.mp hi).2
    cases s
    · exact hb.1
    · exact hb.2
  · intro hfull
    have huniv : bothSet S a b = Finset.univ := by
      ext i
      rw [bothSet, Finset.mem_filter]
      simp [bothPred, hfull i false, hfull i true]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

private lemma bothCard_lt_n_iff {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    (bothSet S a b).card < n ↔ ¬ fullClean S a b := by
  have hle : (bothSet S a b).card ≤ n := by
    calc (bothSet S a b).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  rw [← bothCard_eq_n_iff]
  omega

private lemma bothCard_pos_iff {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    0 < (bothSet S a b).card ↔ ∃ i : Fin n, (a, b, i, false) ∈ S ∧ (a, b, i, true) ∈ S := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · rintro ⟨i, h0, h1⟩
    refine ⟨i, ?_⟩
    rw [bothSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ i, h0, h1⟩

-- Canonical code for non-universal bank residuals
private abbrev BankCode {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :=
  ({ _u : Unit // (bothSet S a b).card < n } × ({ i : Fin n // i ∈ oneSet S a b } → Bool)) ⊕
  { _u : Unit // 0 < (bothSet S a b).card }

private lemma card_BankCode {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    Fintype.card (BankCode S a b) = uClean S a b := by
  unfold BankCode uClean
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  have h1 : Fintype.card { _u : Unit // (bothSet S a b).card < n } =
      if (bothSet S a b).card < n then 1 else 0 := by
    by_cases h : (bothSet S a b).card < n
    · rw [if_pos h]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨(), h⟩, fun ⟨u, _⟩ => by cases u; rfl⟩
    · rw [if_neg h]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hlt⟩ => h hlt⟩
  have h2 : Fintype.card { _u : Unit // 0 < (bothSet S a b).card } =
      if 0 < (bothSet S a b).card then 1 else 0 := by
    by_cases h : 0 < (bothSet S a b).card
    · rw [if_pos h]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨(), h⟩, fun ⟨u, _⟩ => by cases u; rfl⟩
    · rw [if_neg h]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hpos⟩ => h hpos⟩
  rw [h1, h2]
  by_cases h : (bothSet S a b).card < n <;> simp [h]

private def evalBank {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (c : BankCode S a b) (y : Fin n → Bool → Bool) : Prop :=
  match c with
  | Sum.inr _ => False
  | Sum.inl ⟨_, pat⟩ =>
      ∀ i : Fin n,
        if h1 : i ∈ oneSet S a b then
          (if (a, b, i, false) ∈ S then pat ⟨i, h1⟩ = y i true else y i false = pat ⟨i, h1⟩)
        else if (a, b, i, false) ∈ S then True
        else y i false = y i true

private lemma evalBank_live_sat {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (h : (bothSet S a b).card < n) (pat : { i : Fin n // i ∈ oneSet S a b } → Bool) :
    ∃ y : Fin n → Bool → Bool, evalBank S a b (Sum.inl ⟨⟨(), h⟩, pat⟩) y := by
  refine ⟨fun i _ => if h1 : i ∈ oneSet S a b then pat ⟨i, h1⟩ else false, ?_⟩
  intro i
  by_cases h1 : i ∈ oneSet S a b
  · simp [h1]
  · simp only [dif_neg h1]
    split_ifs <;> rfl

private lemma evalBank_ne_top {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (c : BankCode S a b) :
    ∃ y : Fin n → Bool → Bool, ¬ evalBank S a b c y := by
  cases c with
  | inr _ =>
    exact ⟨fun _ _ => false, fun hf => hf⟩
  | inl p =>
    rcases p with ⟨⟨_, hlt⟩, pat⟩
    have hnf : ¬ fullClean S a b := (bothCard_lt_n_iff S a b).mp hlt
    have hex : ∃ i : Fin n, ¬ ((a, b, i, false) ∈ S ∧ (a, b, i, true) ∈ S) := by
      by_contra hall
      push_neg at hall
      apply hnf
      intro i s
      cases s
      · exact (hall i).1
      · exact (hall i).2
    obtain ⟨i0, hi0⟩ := hex
    by_cases h1 : i0 ∈ oneSet S a b
    · refine ⟨fun i _ => !(pat ⟨i0, h1⟩), ?_⟩
      intro hev
      have hi := hev i0
      simp only [dif_pos h1] at hi
      cases hp : pat ⟨i0, h1⟩ <;> simp [hp] at hi
    · have h0not : (a, b, i0, false) ∉ S := by
        intro hmem
        have h1not : (a, b, i0, true) ∉ S := fun h2 => hi0 ⟨hmem, h2⟩
        apply h1
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ i0, ?_⟩
        simp [onePred, hmem, h1not]
      refine ⟨fun _ s => s, ?_⟩
      intro hev
      have hi := hev i0
      simp only [dif_neg h1, if_neg h0not] at hi
      exact Bool.noConfusion hi

private lemma evalBank_inj {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    Function.Injective (evalBank S a b) := by
  intro c1 c2 heq
  cases c1 with
  | inr u1 =>
    cases c2 with
    | inr u2 =>
      rcases u1 with ⟨x1, _⟩; rcases u2 with ⟨x2, _⟩
      cases x1; cases x2; rfl
    | inl p2 =>
      rcases p2 with ⟨⟨x2, h2⟩, pat2⟩
      cases x2
      obtain ⟨y, hy⟩ := evalBank_live_sat S a b h2 pat2
      have hfalse : evalBank S a b (Sum.inr u1) y := by rw [heq]; exact hy
      exact hfalse.elim
  | inl p1 =>
    rcases p1 with ⟨⟨x1, h1⟩, pat1⟩
    cases x1
    cases c2 with
    | inr u2 =>
      obtain ⟨y, hy⟩ := evalBank_live_sat S a b h1 pat1
      have hfalse : evalBank S a b (Sum.inr u2) y := by rw [← heq]; exact hy
      exact hfalse.elim
    | inl p2 =>
      rcases p2 with ⟨⟨x2, h2⟩, pat2⟩
      cases x2
      congr 2
      funext idx
      rcases idx with ⟨i0, hi0⟩
      let y : Fin n → Bool → Bool :=
        fun i _ => if hi : i ∈ oneSet S a b then pat1 ⟨i, hi⟩ else false
      have hy1 : evalBank S a b (Sum.inl ⟨⟨(), h1⟩, pat1⟩) y := by
        intro i
        by_cases hi : i ∈ oneSet S a b
        · simp [y, hi]
        · simp only [dif_neg hi, y]
          split_ifs <;> rfl
      have hy2 : evalBank S a b (Sum.inl ⟨⟨(), h2⟩, pat2⟩) y := by rw [← heq]; exact hy1
      have h_i0 := hy2 i0
      simp only [dif_pos hi0, y] at h_i0
      split_ifs at h_i0
      · exact h_i0.symm
      · exact h_i0

private def bankRes {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (x y : Fin n → Bool → Bool) : Prop :=
  ∀ i : Fin n,
    (if (a, b, i, false) ∈ S then x i false else y i false) =
    (if (a, b, i, true) ∈ S then x i true else y i true)

private lemma bankRes_classify {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (x : Fin n → Bool → Bool) :
    (fullClean S a b ∧ bankRes S a b x = fun _ => True) ∨
    ∃ c : BankCode S a b, bankRes S a b x = evalBank S a b c := by
  by_cases hbad : ∃ i : Fin n, ((a, b, i, false) ∈ S ∧ (a, b, i, true) ∈ S) ∧ x i false ≠ x i true
  · right
    obtain ⟨i0, ⟨h0, h1⟩, hne⟩ := hbad
    have hpos : 0 < (bothSet S a b).card := (bothCard_pos_iff S a b).mpr ⟨i0, h0, h1⟩
    refine ⟨Sum.inr ⟨(), hpos⟩, ?_⟩
    funext y
    apply propext
    constructor
    · intro hr
      have hi := hr i0
      simp only [if_pos h0, if_pos h1] at hi
      exact (hne hi).elim
    · intro hf
      exact hf.elim
  · push_neg at hbad
    by_cases hfull : fullClean S a b
    · left
      refine ⟨hfull, ?_⟩
      funext y
      apply propext
      constructor
      · intro _; trivial
      · intro _ i
        have h0 := hfull i false
        have h1 := hfull i true
        simp only [if_pos h0, if_pos h1]
        exact hbad i ⟨h0, h1⟩
    · right
      have hlt : (bothSet S a b).card < n := (bothCard_lt_n_iff S a b).mpr hfull
      let pat : { i : Fin n // i ∈ oneSet S a b } → Bool :=
        fun ⟨i, _⟩ => if (a, b, i, false) ∈ S then x i false else x i true
      refine ⟨Sum.inl ⟨⟨(), hlt⟩, pat⟩, ?_⟩
      funext y
      apply propext
      constructor
      · intro hr i
        have hi := hr i
        by_cases h1 : i ∈ oneSet S a b
        · simp only [dif_pos h1, pat]
          have hone := (Finset.mem_filter.mp h1).2
          unfold onePred at hone
          by_cases hf : (a, b, i, false) ∈ S
          · have ht : (a, b, i, true) ∉ S := by
              intro ht
              exact hone (by simp [hf, ht])
            simp only [if_pos hf]
            simpa [hf, ht] using hi
          · have ht : (a, b, i, true) ∈ S := by
              by_contra hnt
              exact hone (by simp [hf, hnt])
            simp only [if_neg hf]
            simpa [hf, ht] using hi
        · simp only [dif_neg h1]
          by_cases hf : (a, b, i, false) ∈ S
          · simp [hf]
          · have ht : (a, b, i, true) ∉ S := by
              intro ht
              apply h1
              apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ i, by simp [onePred, hf, ht]⟩
            simp only [if_neg hf]
            simpa [hf, ht] using hi
      · intro hev i
        have hi := hev i
        by_cases h1 : i ∈ oneSet S a b
        · simp only [dif_pos h1, pat] at hi
          have hone := (Finset.mem_filter.mp h1).2
          unfold onePred at hone
          by_cases hf : (a, b, i, false) ∈ S
          · have ht : (a, b, i, true) ∉ S := fun ht => hone (by simp [hf, ht])
            simpa [hf, ht] using hi
          · have ht : (a, b, i, true) ∈ S := by
              by_contra hnt
              exact hone (by simp [hf, hnt])
            simpa [hf, ht] using hi
        · simp only [dif_neg h1] at hi
          by_cases hf : (a, b, i, false) ∈ S
          · have ht : (a, b, i, true) ∈ S := by
              by_contra hnt
              apply h1
              apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ i, by simp [onePred, hf, hnt]⟩
            simp only [if_pos hf, if_pos ht]
            exact hbad i ⟨hf, ht⟩
          · have ht : (a, b, i, true) ∉ S := by
              intro ht
              apply h1
              apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ i, by simp [onePred, hf, ht]⟩
            simp only [if_neg hf] at hi
            simpa [hf, ht] using hi

private lemma bankRes_realize_code {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (c : BankCode S a b) :
    ∃ x : Fin n → Bool → Bool, bankRes S a b x = evalBank S a b c := by
  cases c with
  | inr u =>
    rcases u with ⟨_, hpos⟩
    obtain ⟨i0, h0, h1⟩ := (bothCard_pos_iff S a b).mp hpos
    refine ⟨fun _ s => s, ?_⟩
    funext y
    apply propext
    constructor
    · intro hr
      have hi := hr i0
      simp only [if_pos h0, if_pos h1] at hi
      exact Bool.noConfusion hi
    · intro hf; exact hf.elim
  | inl p =>
    rcases p with ⟨⟨_, hlt⟩, pat⟩
    refine ⟨fun i _ => if h1 : i ∈ oneSet S a b then pat ⟨i, h1⟩ else false, ?_⟩
    funext y
    apply propext
    constructor
    · intro hr i
      have hi := hr i
      by_cases h1 : i ∈ oneSet S a b
      · simp only [dif_pos h1]
        have hone := (Finset.mem_filter.mp h1).2
        unfold onePred at hone
        by_cases hf : (a, b, i, false) ∈ S
        · have ht : (a, b, i, true) ∉ S := fun ht => hone (by simp [hf, ht])
          simp only [if_pos hf]
          simpa [hf, ht, h1] using hi
        · have ht : (a, b, i, true) ∈ S := by
            by_contra hnt
            exact hone (by simp [hf, hnt])
          simp only [if_neg hf]
          simpa [hf, ht, h1] using hi
      · simp only [dif_neg h1]
        by_cases hf : (a, b, i, false) ∈ S
        · simp [hf]
        · have ht : (a, b, i, true) ∉ S := by
            intro ht
            apply h1
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ i, by simp [onePred, hf, ht]⟩
          simp only [if_neg hf]
          simpa [hf, ht] using hi
    · intro hev i
      have hi := hev i
      by_cases h1 : i ∈ oneSet S a b
      · simp only [dif_pos h1] at hi
        have hone := (Finset.mem_filter.mp h1).2
        unfold onePred at hone
        by_cases hf : (a, b, i, false) ∈ S
        · have ht : (a, b, i, true) ∉ S := fun ht => hone (by simp [hf, ht])
          simpa [hf, ht, h1] using hi
        · have ht : (a, b, i, true) ∈ S := by
            by_contra hnt
            exact hone (by simp [hf, hnt])
          simpa [hf, ht, h1] using hi
      · simp only [dif_neg h1] at hi
        by_cases hf : (a, b, i, false) ∈ S
        · have ht : (a, b, i, true) ∈ S := by
            by_contra hnt
            apply h1
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ i, by simp [onePred, hf, hnt]⟩
          simp [hf, ht, h1]
        · have ht : (a, b, i, true) ∉ S := by
            intro ht
            apply h1
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ i, by simp [onePred, hf, ht]⟩
          simp only [if_neg hf] at hi
          simpa [hf, ht] using hi

private lemma bankRes_realize_top {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool)
    (hfull : fullClean S a b) :
    ∃ x : Fin n → Bool → Bool, bankRes S a b x = fun _ => True := by
  refine ⟨fun _ _ => false, ?_⟩
  funext y
  apply propext
  constructor
  · intro _; trivial
  · intro _ i
    simp [hfull i false, hfull i true]

-- Level 2: District codes
private abbrev DistCode {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :=
  (BankCode S a false × BankCode S a true) ⊕ { _u : Unit // ∃ b : Bool, fullClean S a b }

private lemma card_DistCode {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    Fintype.card (DistCode S a) = countClean S a := by
  unfold DistCode countClean
  rw [Fintype.card_sum, Fintype.card_prod, card_BankCode, card_BankCode]
  have h : Fintype.card { _u : Unit // ∃ b : Bool, fullClean S a b } =
      if ∃ b : Bool, fullClean S a b then 1 else 0 := by
    by_cases hfull : ∃ b : Bool, fullClean S a b
    · rw [if_pos hfull]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨(), hfull⟩, fun ⟨u, _⟩ => by cases u; rfl⟩
    · rw [if_neg hfull]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hf⟩ => hfull hf⟩
  rw [h]

private def evalDist {k n : ℕ} (S : Finset (V k n)) (a : Fin k)
    (d : DistCode S a) (y : Bool → Fin n → Bool → Bool) : Prop :=
  match d with
  | Sum.inr _ => True
  | Sum.inl (c0, c1) => evalBank S a false c0 (y false) ∨ evalBank S a true c1 (y true)

private lemma evalDist_inj {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    Function.Injective (evalDist S a) := by
  intro d1 d2 heq
  cases d1 with
  | inr u1 =>
    cases d2 with
    | inr u2 =>
      rcases u1 with ⟨x1, _⟩; rcases u2 with ⟨x2, _⟩
      cases x1; cases x2; rfl
    | inl p2 =>
      rcases p2 with ⟨c0, c1⟩
      obtain ⟨y0, hy0⟩ := evalBank_ne_top S a false c0
      obtain ⟨y1, hy1⟩ := evalBank_ne_top S a true c1
      have htrue : evalDist S a (Sum.inl (c0, c1)) (fun b => if b then y1 else y0) := by
        rw [← heq]; trivial
      rcases htrue with h0 | h1
      · exact (hy0 h0).elim
      · exact (hy1 h1).elim
  | inl p1 =>
    rcases p1 with ⟨c0, c1⟩
    cases d2 with
    | inr u2 =>
      obtain ⟨y0, hy0⟩ := evalBank_ne_top S a false c0
      obtain ⟨y1, hy1⟩ := evalBank_ne_top S a true c1
      have htrue : evalDist S a (Sum.inl (c0, c1)) (fun b => if b then y1 else y0) := by
        rw [heq]; trivial
      rcases htrue with h0 | h1
      · exact (hy0 h0).elim
      · exact (hy1 h1).elim
    | inl p2 =>
      rcases p2 with ⟨c0', c1'⟩
      have h0eq : c0 = c0' := by
        apply evalBank_inj S a false
        funext y0
        obtain ⟨y1, hy1⟩ := evalBank_ne_top S a true c1
        have hy1' : ¬ evalBank S a true c1' y1 := by
          intro ht1'
          obtain ⟨z0, hz0⟩ := evalBank_ne_top S a false c0
          have h := congrFun heq (fun b => if b then y1 else z0)
          have hr : evalDist S a (Sum.inl (c0', c1')) (fun b => if b then y1 else z0) :=
            Or.inr ht1'
          rw [← h] at hr
          rcases hr with h0 | h1
          · exact hz0 h0
          · exact hy1 h1
        have h := congrFun heq (fun b => if b then y1 else y0)
        dsimp only [evalDist] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact propext ⟨fun h0 => by
          have hr : evalBank S a false c0' y0 ∨ evalBank S a true c1' y1 := by
            rw [← h]; exact Or.inl h0
          exact hr.resolve_right hy1', fun h0' => by
          have hl : evalBank S a false c0 y0 ∨ evalBank S a true c1 y1 := by
            rw [h]; exact Or.inl h0'
          exact hl.resolve_right hy1⟩
      have h1eq : c1 = c1' := by
        apply evalBank_inj S a true
        funext y1
        obtain ⟨y0, hy0⟩ := evalBank_ne_top S a false c0
        have hy0' : ¬ evalBank S a false c0' y0 := by rwa [← h0eq]
        have h := congrFun heq (fun b => if b then y1 else y0)
        dsimp only [evalDist] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact propext ⟨fun h1 => by
          have hr : evalBank S a false c0' y0 ∨ evalBank S a true c1' y1 := by
            rw [← h]; exact Or.inr h1
          exact hr.resolve_left hy0', fun h1' => by
          have hl : evalBank S a false c0 y0 ∨ evalBank S a true c1 y1 := by
            rw [h]; exact Or.inr h1'
          exact hl.resolve_left hy0⟩
      rw [h0eq, h1eq]

private def distRes {k n : ℕ} (S : Finset (V k n)) (a : Fin k)
    (x y : Bool → Fin n → Bool → Bool) : Prop :=
  bankRes S a false (x false) (y false) ∨ bankRes S a true (x true) (y true)

private lemma distRes_classify {k n : ℕ} (S : Finset (V k n)) (a : Fin k)
    (x : Bool → Fin n → Bool → Bool) :
    ∃ d : DistCode S a, distRes S a x = evalDist S a d := by
  rcases bankRes_classify S a false (x false) with ⟨hf0, ht0⟩ | ⟨c0, hc0⟩
  · refine ⟨Sum.inr ⟨(), ⟨false, hf0⟩⟩, ?_⟩
    funext y
    apply propext
    simp [distRes, evalDist, ht0]
  · rcases bankRes_classify S a true (x true) with ⟨hf1, ht1⟩ | ⟨c1, hc1⟩
    · refine ⟨Sum.inr ⟨(), ⟨true, hf1⟩⟩, ?_⟩
      funext y
      apply propext
      simp [distRes, evalDist, ht1]
    · refine ⟨Sum.inl (c0, c1), ?_⟩
      funext y
      simp [distRes, evalDist, hc0, hc1]

private lemma distRes_realize {k n : ℕ} (S : Finset (V k n)) (a : Fin k)
    (d : DistCode S a) :
    ∃ x : Bool → Fin n → Bool → Bool, distRes S a x = evalDist S a d := by
  cases d with
  | inr u =>
    rcases u with ⟨_, b0, hb0⟩
    obtain ⟨xb, hxb⟩ := bankRes_realize_top S a b0 hb0
    refine ⟨fun b => if b = b0 then xb else fun _ _ => false, ?_⟩
    funext y
    apply propext
    cases b0
    · simp [distRes, evalDist, hxb]
    · simp [distRes, evalDist, hxb]
  | inl p =>
    rcases p with ⟨c0, c1⟩
    obtain ⟨x0, hx0⟩ := bankRes_realize_code S a false c0
    obtain ⟨x1, hx1⟩ := bankRes_realize_code S a true c1
    refine ⟨fun b => if b then x1 else x0, ?_⟩
    funext y
    simp [distRes, evalDist, hx0, hx1]

private def isBotDist {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (d : DistCode S a) : Prop :=
  evalDist S a d = fun _ => False

private lemma isBotDist_iff {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (d : DistCode S a) :
    isBotDist S a d ↔
      ∃ (h0 : 0 < (bothSet S a false).card) (h1 : 0 < (bothSet S a true).card),
        d = Sum.inl (Sum.inr ⟨(), h0⟩, Sum.inr ⟨(), h1⟩) := by
  constructor
  · intro hbot
    cases d with
    | inr _ =>
      have hf : True = False := congrFun hbot (fun _ _ _ => false)
      exact (hf ▸ trivial).elim
    | inl p =>
      rcases p with ⟨c0, c1⟩
      cases c0 with
      | inl p0 =>
        rcases p0 with ⟨⟨_, hlt⟩, pat⟩
        obtain ⟨y0, hy0⟩ := evalBank_live_sat S a false hlt pat
        have hf := congrFun hbot (fun b => if b then fun _ _ => false else y0)
        have ht : evalDist S a (Sum.inl (Sum.inl ⟨⟨(), hlt⟩, pat⟩, c1))
            (fun b => if b then fun _ _ => false else y0) := Or.inl hy0
        rw [hf] at ht
        exact ht.elim
      | inr u0 =>
        rcases u0 with ⟨x0, h0⟩
        cases x0
        cases c1 with
        | inl p1 =>
          rcases p1 with ⟨⟨_, hlt⟩, pat⟩
          obtain ⟨y1, hy1⟩ := evalBank_live_sat S a true hlt pat
          have hf := congrFun hbot (fun b => if b then y1 else fun _ _ => false)
          have ht : evalDist S a (Sum.inl (Sum.inr ⟨(), h0⟩, Sum.inl ⟨⟨(), hlt⟩, pat⟩))
              (fun b => if b then y1 else fun _ _ => false) := Or.inr hy1
          rw [hf] at ht
          exact ht.elim
        | inr u1 =>
          rcases u1 with ⟨x1, h1⟩
          cases x1
          exact ⟨h0, h1, rfl⟩
  · rintro ⟨h0, h1, rfl⟩
    funext y
    apply propext
    simp [evalDist, evalBank]

private lemma exists_botDist_iff {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    (∃ d : DistCode S a, isBotDist S a d) ↔ deadClean S a := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨h0, h1, _⟩ := (isBotDist_iff S a d).mp hd
    intro b
    cases b
    · exact (bothCard_pos_iff S a false).mp h0
    · exact (bothCard_pos_iff S a true).mp h1
  · intro hdead
    have h0 := (bothCard_pos_iff S a false).mpr (hdead false)
    have h1 := (bothCard_pos_iff S a true).mpr (hdead true)
    refine ⟨Sum.inl (Sum.inr ⟨(), h0⟩, Sum.inr ⟨(), h1⟩), ?_⟩
    exact (isBotDist_iff S a _).mpr ⟨h0, h1, rfl⟩

private def DistNE {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :=
  { d : DistCode S a // ¬ isBotDist S a d }

private noncomputable instance instFintypeDistNE {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    Fintype (DistNE S a) := by
  classical
  unfold DistNE
  infer_instance

private lemma card_DistNE {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    Fintype.card (DistNE S a) = countClean S a - (if deadClean S a then 1 else 0) := by
  classical
  unfold DistNE
  have hcompl := Fintype.card_subtype_compl (fun d : DistCode S a => isBotDist S a d)
  rw [card_DistCode] at hcompl
  have hbot : Fintype.card { d : DistCode S a // isBotDist S a d } =
      if deadClean S a then 1 else 0 := by
    by_cases hdead : deadClean S a
    · rw [if_pos hdead]
      obtain ⟨d0, hd0⟩ := (exists_botDist_iff S a).mpr hdead
      refine Fintype.card_eq_one_iff.mpr ⟨⟨d0, hd0⟩, ?_⟩
      rintro ⟨d, hd⟩
      apply Subtype.ext
      exact evalDist_inj S a (hd.trans hd0.symm)
    · rw [if_neg hdead]
      refine Fintype.card_eq_zero_iff.mpr ⟨fun ⟨d, hd⟩ => ?_⟩
      exact hdead ((exists_botDist_iff S a).mp ⟨d, hd⟩)
  rw [hbot] at hcompl
  exact hcompl

-- Level 3: Global codes
private abbrev GlobalCode {k n : ℕ} (S : Finset (V k n)) :=
  (∀ a : Fin k, DistNE S a) ⊕ { _u : Unit // ∃ a : Fin k, deadClean S a }

private noncomputable instance instFintypeGlobalCode {k n : ℕ} (S : Finset (V k n)) :
    Fintype (GlobalCode S) := by
  classical
  unfold GlobalCode
  infer_instance

private lemma card_GlobalCode {k n : ℕ} (S : Finset (V k n)) :
    Fintype.card (GlobalCode S) =
      (∏ a : Fin k, (countClean S a - (if deadClean S a then 1 else 0))) +
      (if ∃ a : Fin k, deadClean S a then 1 else 0) := by
  classical
  unfold GlobalCode
  rw [Fintype.card_sum, Fintype.card_pi]
  congr 1
  · apply Finset.prod_congr rfl
    intro a _
    exact card_DistNE S a
  · by_cases h : ∃ a : Fin k, deadClean S a
    · rw [if_pos h]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨(), h⟩, fun ⟨u, _⟩ => by cases u; rfl⟩
    · rw [if_neg h]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨_, hex⟩ => h hex⟩

private def evalGlobal {k n : ℕ} (S : Finset (V k n))
    (g : GlobalCode S) (y : V k n → Bool) : Prop :=
  match g with
  | Sum.inr _ => False
  | Sum.inl f => ∀ a : Fin k, evalDist S a (f a).val (fun b i s => y (a, b, i, s))

private lemma distNE_sat {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (d : DistNE S a) :
    ∃ y : Bool → Fin n → Bool → Bool, evalDist S a d.val y := by
  by_contra hno
  push_neg at hno
  apply d.property
  funext y
  exact propext ⟨fun h => (hno y h).elim, fun hf => hf.elim⟩

private lemma evalGlobal_inj {k n : ℕ} (S : Finset (V k n)) :
    Function.Injective (evalGlobal S) := by
  intro g1 g2 heq
  cases g1 with
  | inr u1 =>
    cases g2 with
    | inr u2 =>
      rcases u1 with ⟨x1, _⟩; rcases u2 with ⟨x2, _⟩
      cases x1; cases x2; rfl
    | inl f2 =>
      have hsat : ∀ a : Fin k, ∃ ya, evalDist S a (f2 a).val ya := fun a => distNE_sat S a (f2 a)
      let y : V k n → Bool := fun v => Classical.choose (hsat v.1) v.2.1 v.2.2.1 v.2.2.2
      have hy : evalGlobal S (Sum.inl f2) y := fun a => Classical.choose_spec (hsat a)
      have hf : evalGlobal S (Sum.inr u1) y := by rw [heq]; exact hy
      exact hf.elim
  | inl f1 =>
    cases g2 with
    | inr u2 =>
      have hsat : ∀ a : Fin k, ∃ ya, evalDist S a (f1 a).val ya := fun a => distNE_sat S a (f1 a)
      let y : V k n → Bool := fun v => Classical.choose (hsat v.1) v.2.1 v.2.2.1 v.2.2.2
      have hy : evalGlobal S (Sum.inl f1) y := fun a => Classical.choose_spec (hsat a)
      have hf : evalGlobal S (Sum.inr u2) y := by rw [← heq]; exact hy
      exact hf.elim
    | inl f2 =>
      congr 1
      funext a0
      apply Subtype.ext
      apply evalDist_inj S a0
      have hsat1 : ∀ a : Fin k, ∃ ya, evalDist S a (f1 a).val ya := fun a => distNE_sat S a (f1 a)
      have hsat1_for2 : ∀ a : Fin k, a ≠ a0 → evalDist S a (f2 a).val (Classical.choose (hsat1 a)) := by
        intro a hne
        let y : V k n → Bool := fun v => Classical.choose (hsat1 v.1) v.2.1 v.2.2.1 v.2.2.2
        have hy1 : evalGlobal S (Sum.inl f1) y := fun a' => Classical.choose_spec (hsat1 a')
        have hy2 : evalGlobal S (Sum.inl f2) y := by rw [← heq]; exact hy1
        exact hy2 a
      funext ya0
      let y : V k n → Bool := fun v =>
        if hv : v.1 = a0 then ya0 v.2.1 v.2.2.1 v.2.2.2
        else Classical.choose (hsat1 v.1) v.2.1 v.2.2.1 v.2.2.2
      have hslice : (fun b i s => y (a0, b, i, s)) = ya0 := by
        funext b i s; simp [y]
      have hother : ∀ a : Fin k, a ≠ a0 →
          (fun b i s => y (a, b, i, s)) = Classical.choose (hsat1 a) := by
        intro a hne
        funext b i s; simp [y, hne]
      have h := congrFun heq y
      apply propext
      constructor
      · intro h1
        have hy1 : evalGlobal S (Sum.inl f1) y := by
          intro a
          by_cases ha : a = a0
          · subst ha; rw [hslice]; exact h1
          · rw [hother a ha]; exact Classical.choose_spec (hsat1 a)
        have hy2 : evalGlobal S (Sum.inl f2) y := by rw [← h]; exact hy1
        have h2 := hy2 a0
        rwa [hslice] at h2
      · intro h2
        have hy2 : evalGlobal S (Sum.inl f2) y := by
          intro a
          by_cases ha : a = a0
          · subst ha; rw [hslice]; exact h2
          · rw [hother a ha]; exact hsat1_for2 a ha
        have hy1 : evalGlobal S (Sum.inl f1) y := by rw [h]; exact hy2
        have h1 := hy1 a0
        rwa [hslice] at h1

private lemma res_eq_forall_distRes {k n : ℕ} (S : Finset (V k n)) (x y : V k n → Bool) :
    res S x y ↔ ∀ a : Fin k,
      distRes S a (fun b i s => x (a, b, i, s)) (fun b i s => y (a, b, i, s)) := by
  unfold res F merge distRes bankRes
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := h a
    cases b
    · left; exact hb
    · right; exact hb
  · intro h a
    rcases h a with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩

private lemma range_res_eq_range_evalGlobal {k n : ℕ} (S : Finset (V k n)) :
    Set.range (res S) = Set.range (evalGlobal S) := by
  ext fn
  constructor
  · rintro ⟨x, rfl⟩
    have hcl : ∀ a : Fin k, ∃ d : DistCode S a,
        distRes S a (fun b i s => x (a, b, i, s)) = evalDist S a d :=
      fun a => distRes_classify S a (fun b i s => x (a, b, i, s))
    let d : ∀ a : Fin k, DistCode S a := fun a => Classical.choose (hcl a)
    have hd : ∀ a : Fin k, distRes S a (fun b i s => x (a, b, i, s)) = evalDist S a (d a) :=
      fun a => Classical.choose_spec (hcl a)
    by_cases hbot : ∃ a : Fin k, isBotDist S a (d a)
    · obtain ⟨a0, ha0⟩ := hbot
      have hdead : ∃ a : Fin k, deadClean S a := ⟨a0, (exists_botDist_iff S a0).mp ⟨d a0, ha0⟩⟩
      refine ⟨Sum.inr ⟨(), hdead⟩, ?_⟩
      funext y
      apply propext
      rw [res_eq_forall_distRes]
      constructor
      · intro hf; exact hf.elim
      · intro hall
        have h0 := hall a0
        rw [hd a0, ha0] at h0
        exact h0
    · push_neg at hbot
      refine ⟨Sum.inl (fun a => ⟨d a, hbot a⟩), ?_⟩
      funext y
      apply propext
      rw [res_eq_forall_distRes]
      dsimp only [evalGlobal]
      constructor
      · intro hall a; rw [hd a]; exact hall a
      · intro hall a; rw [← hd a]; exact hall a
  · rintro ⟨g, rfl⟩
    cases g with
    | inr u =>
      rcases u with ⟨_, a0, hdead0⟩
      obtain ⟨d0, hd0⟩ := (exists_botDist_iff S a0).mpr hdead0
      obtain ⟨x0, hx0⟩ := distRes_realize S a0 d0
      refine ⟨fun v => if v.1 = a0 then x0 v.2.1 v.2.2.1 v.2.2.2 else false, ?_⟩
      funext y
      apply propext
      rw [res_eq_forall_distRes]
      constructor
      · intro hall
        have h0 := hall a0
        have hslice : (fun b i s => (if (a0, b, i, s).1 = a0 then x0 b i s else false)) = x0 := by
          funext b i s; simp
        rw [hslice, hx0, hd0] at h0
        exact h0
      · intro hf; exact hf.elim
    | inl f =>
      have hreal : ∀ a : Fin k, ∃ xa, distRes S a xa = evalDist S a (f a).val :=
        fun a => distRes_realize S a (f a).val
      refine ⟨fun v => Classical.choose (hreal v.1) v.2.1 v.2.2.1 v.2.2.2, ?_⟩
      funext y
      apply propext
      rw [res_eq_forall_distRes]
      dsimp only [evalGlobal]
      constructor
      · intro hall a; rw [← Classical.choose_spec (hreal a)]; exact hall a
      · intro hall a; rw [Classical.choose_spec (hreal a)]; exact hall a

private lemma part1_clean {k n : ℕ} (S : Finset (V k n)) :
    (Set.range (res S)).ncard =
      (∏ a : Fin k, (countClean S a - (if deadClean S a then 1 else 0))) +
      (if ∃ a : Fin k, deadClean S a then 1 else 0) := by
  rw [range_res_eq_range_evalGlobal S, Set.ncard_range_of_injective (evalGlobal_inj S),
      Nat.card_eq_fintype_card, card_GlobalCode S]

private lemma part2_clean {k n : ℕ} (hn : 2 ≤ n) :
    (Set.range (res (Finset.univ.filter (fun v : V k n => v.2.2.2 = false)))).ncard =
      2 ^ (2 * n * k) := by
  let S : Finset (V k n) := Finset.univ.filter (fun v : V k n => v.2.2.2 = false)
  rw [part1_clean S]
  have hboth : ∀ (a : Fin k) (b : Bool), bothSet S a b = ∅ := by
    intro a b
    ext i
    simp [bothSet, bothPred, S]
  have hone : ∀ (a : Fin k) (b : Bool), oneSet S a b = Finset.univ := by
    intro a b
    ext i
    simp [oneSet, onePred, S]
  have hfull : ∀ (a : Fin k) (b : Bool), ¬ fullClean S a b := by
    intro a b hf
    have h := hf ⟨0, by omega⟩ true
    simp [S] at h
  have hdead : ∀ a : Fin k, ¬ deadClean S a := by
    intro a hd
    obtain ⟨i, _, h1⟩ := hd false
    simp [S] at h1
  have hu : ∀ (a : Fin k) (b : Bool), uClean S a b = 2 ^ n := by
    intro a b
    unfold uClean
    rw [hboth a b, hone a b, Finset.card_empty, Finset.card_univ, Fintype.card_fin]
    have hlt : 0 < n := by omega
    simp [hlt]
  have hcnt : ∀ a : Fin k, countClean S a = 2 ^ (2 * n) := by
    intro a
    unfold countClean
    rw [hu a false, hu a true]
    have hnf : ¬ ∃ b : Bool, fullClean S a b := fun ⟨b, hb⟩ => hfull a b hb
    rw [if_neg hnf, Nat.add_zero, ← Nat.pow_add, show n + n = 2 * n by omega]
  have hnd : ¬ ∃ a : Fin k, deadClean S a := fun ⟨a, ha⟩ => hdead a ha
  rw [if_neg hnd, Nat.add_zero]
  have hprod : (∏ a : Fin k, (countClean S a - if deadClean S a then 1 else 0)) =
      ∏ _a : Fin k, 2 ^ (2 * n) := by
    apply Finset.prod_congr rfl
    intro a _
    rw [hcnt a, if_neg (hdead a), Nat.sub_zero]
  rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Nat.pow_mul]

private lemma part3_mp {k n B : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n)
    (order : V k n ≃ Fin (4 * n * k))
    (hB : ∀ t : ℕ, (Set.range (res (Finset.univ.filter (fun v : V k n => (order v).val < t)))).ncard ≤ B) :
    4 ≤ B := by
  have hpos : 0 < 4 * n * k := by
    have h1 : 0 < 4 * n := by omega
    exact Nat.mul_pos h1 hk
  let t : ℕ := 4 * n * k - 1
  let v0 : V k n := order.symm ⟨t, by omega⟩
  let S : Finset (V k n) := Finset.univ.filter (fun v : V k n => (order v).val < t)
  have hmemS : ∀ v : V k n, v ∈ S ↔ v ≠ v0 := by
    intro v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt heq
      subst heq
      simp only [v0, Equiv.apply_symm_apply] at hlt
      omega
    · intro hne
      have hov : order v ≠ ⟨t, by omega⟩ := by
        intro heq
        apply hne
        have := congrArg order.symm heq
        simpa [v0] using this
      have hlt := (order v).isLt
      have hne_val : (order v).val ≠ t := fun hv => hov (Fin.ext hv)
      omega
  rcases v0 with ⟨a0, b0, i0, s0⟩
  have hfull_other : ∀ (a : Fin k) (b : Bool), (a ≠ a0 ∨ b ≠ b0) → fullClean S a b := by
    intro a b hab i s
    rw [hmemS]
    intro heq
    have ha : a = a0 := congrArg Prod.fst heq
    have hb : b = b0 := congrArg (fun p : V k n => p.2.1) heq
    rcases hab with h1 | h2
    · exact h1 ha
    · exact h2 hb
  have hboth_full : ∀ (a : Fin k) (b : Bool), fullClean S a b →
      (bothSet S a b).card = n ∧ (oneSet S a b).card = 0 := by
    intro a b hf
    refine ⟨(bothCard_eq_n_iff S a b).mpr hf, ?_⟩
    have hemp : oneSet S a b = ∅ := by
      ext i
      simp [oneSet, onePred, hf i false, hf i true]
    rw [hemp, Finset.card_empty]
  have hu_full : ∀ (a : Fin k) (b : Bool), fullClean S a b → uClean S a b = 1 := by
    intro a b hf
    obtain ⟨hb, _⟩ := hboth_full a b hf
    unfold uClean
    rw [hb]
    have hnpos : 0 < n := by omega
    simp [hnpos]
  have hboth_b0 : (bothSet S a0 b0).card = n - 1 := by
    have heq : bothSet S a0 b0 = Finset.univ.erase i0 := by
      ext i
      simp only [bothSet, bothPred, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, hmemS]
      constructor
      · rintro ⟨h0, h1⟩
        refine ⟨?_, trivial⟩
        intro hi
        subst hi
        cases s0
        · exact h0 rfl
        · exact h1 rfl
      · rintro ⟨hne, _⟩
        constructor
        · intro heq; exact hne (congrArg (fun p : V k n => p.2.2.1) heq)
        · intro heq; exact hne (congrArg (fun p : V k n => p.2.2.1) heq)
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hone_b0 : (oneSet S a0 b0).card = 1 := by
    have heq : oneSet S a0 b0 = {i0} := by
      ext i
      simp only [oneSet, onePred, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, hmemS]
      constructor
      · intro hne
        by_contra hi
        have h0 : (a0, b0, i, false) ≠ (a0, b0, i0, s0) :=
          fun heq => hi (congrArg (fun p : V k n => p.2.2.1) heq)
        have h1 : (a0, b0, i, true) ≠ (a0, b0, i0, s0) :=
          fun heq => hi (congrArg (fun p : V k n => p.2.2.1) heq)
        exact hne (propext ⟨fun _ => h1, fun _ => h0⟩)
      · rintro rfl
        cases s0
        · intro h
          exact (h.mpr (fun heq => Bool.noConfusion (congrArg (fun p : V k n => p.2.2.2) heq))) rfl
        · intro h
          exact (h.mp (fun heq => Bool.noConfusion (congrArg (fun p : V k n => p.2.2.2) heq))) rfl
    rw [heq, Finset.card_singleton]
  have hu_b0 : uClean S a0 b0 = 3 := by
    unfold uClean
    rw [hboth_b0, hone_b0]
    have hlt : n - 1 < n := by omega
    have hpos1 : 0 < n - 1 := by omega
    simp [hlt, hpos1]
  have hdead_a0 : deadClean S a0 := by
    intro b
    by_cases hb : b = b0
    · subst hb
      rw [← bothCard_pos_iff, hboth_b0]
      omega
    · rw [← bothCard_pos_iff, (bothCard_eq_n_iff S a0 b).mpr (hfull_other a0 b (Or.inr hb))]
      omega
  have hcnt_a0 : countClean S a0 - (if deadClean S a0 then 1 else 0) = 3 := by
    rw [if_pos hdead_a0]
    unfold countClean
    have hex_full : ∃ b : Bool, fullClean S a0 b := ⟨!b0, hfull_other a0 (!b0) (Or.inr (by cases b0 <;> decide))⟩
    rw [if_pos hex_full]
    cases b0
    · rw [hu_b0, hu_full a0 true (hfull_other a0 true (Or.inr (by decide)))]
    · rw [hu_b0, hu_full a0 false (hfull_other a0 false (Or.inr (by decide)))]
  have hcnt_other : ∀ a : Fin k, a ≠ a0 →
      countClean S a - (if deadClean S a then 1 else 0) = 1 := by
    intro a ha
    have hf0 := hfull_other a false (Or.inl ha)
    have hf1 := hfull_other a true (Or.inl ha)
    have hda : deadClean S a := by
      intro b
      rw [← bothCard_pos_iff, (bothCard_eq_n_iff S a b).mpr (hfull_other a b (Or.inl ha))]
      omega
    rw [if_pos hda]
    unfold countClean
    rw [hu_full a false hf0, hu_full a true hf1, if_pos ⟨false, hf0⟩]
  have hwidth : (Set.range (res S)).ncard = 4 := by
    rw [part1_clean S, if_pos ⟨a0, hdead_a0⟩]
    have hprod : (∏ a : Fin k, (countClean S a - if deadClean S a then 1 else 0)) = 3 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0), hcnt_a0]
      have hrest : (∏ a ∈ Finset.univ.erase a0, (countClean S a - if deadClean S a then 1 else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro a ha
        exact hcnt_other a (Finset.mem_erase.mp ha).1
      rw [hrest, Nat.mul_one]
    rw [hprod]
  have hle := hB t
  change (Set.range (res S)).ncard ≤ B at hle
  omega

private lemma part3_mpr {k n B : ℕ} (hn : 2 ≤ n) (h4 : 4 ≤ B) :
    ∃ order : V k n ≃ Fin (4 * n * k),
      ∀ t : ℕ, (Set.range (res (Finset.univ.filter (fun v : V k n => (order v).val < t)))).ncard ≤ B := by
  let toIdx : V k n → Fin (4 * n * k) := fun v =>
    ⟨(((v.1.val * 2 + v.2.1.toNat) * n + v.2.2.1.val) * 2 + v.2.2.2.toNat), by
      have ha := v.1.isLt
      have hi := v.2.2.1.isLt
      have hb : v.2.1.toNat ≤ 1 := by cases v.2.1 <;> decide
      have hs : v.2.2.2.toNat ≤ 1 := by cases v.2.2.2 <;> decide
      have h1 : (v.1.val * 2 + v.2.1.toNat) * n + v.2.2.1.val < (v.1.val * 2 + 2) * n := by
        have : (v.1.val * 2 + v.2.1.toNat + 1) * n ≤ (v.1.val * 2 + 2) * n :=
          Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h2 : (((v.1.val * 2 + v.2.1.toNat) * n + v.2.2.1.val) * 2 + v.2.2.2.toNat) <
          (v.1.val + 1) * (4 * n) := by
        have : (v.1.val + 1) * (4 * n) = ((v.1.val * 2 + 2) * n) * 2 := by ring
        omega
      have h3 : (v.1.val + 1) * (4 * n) ≤ k * (4 * n) := Nat.mul_le_mul_right (4 * n) ha
      rw [Nat.mul_comm k (4 * n)] at h3
      omega⟩
  have htoIdx_inj : Function.Injective toIdx := by
    rintro ⟨a1, b1, i1, s1⟩ ⟨a2, b2, i2, s2⟩ heq
    have hv := congrArg Fin.val heq
    dsimp only [toIdx] at hv
    have hs1 : s1.toNat < 2 := by cases s1 <;> decide
    have hs2 : s2.toNat < 2 := by cases s2 <;> decide
    have hb1 : b1.toNat < 2 := by cases b1 <;> decide
    have hb2 : b2.toNat < 2 := by cases b2 <;> decide
    have hi1 := i1.isLt
    have hi2 := i2.isLt
    have hs : s1.toNat = s2.toNat := by omega
    have hs_eq : s1 = s2 := by cases s1 <;> cases s2 <;> simp_all
    have hmid : (a1.val * 2 + b1.toNat) * n + i1.val = (a2.val * 2 + b2.toNat) * n + i2.val := by omega
    have hi : i1.val = i2.val := by
      have hmod := congrArg (· % n) hmid
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hmod
      exact hmod
    have hi_eq : i1 = i2 := Fin.ext hi
    have hq : a1.val * 2 + b1.toNat = a2.val * 2 + b2.toNat := by
      have hmid' : n * (a1.val * 2 + b1.toNat) + i1.val = n * (a2.val * 2 + b2.toNat) + i2.val := by
        rw [Nat.mul_comm n _, Nat.mul_comm n _]; exact hmid
      have hdiv := congrArg (· / n) hmid'
      have hn0 : 0 < n := by omega
      rw [Nat.mul_add_div hn0, Nat.mul_add_div hn0,
          Nat.div_eq_of_lt hi1, Nat.div_eq_of_lt hi2] at hdiv
      omega
    have hb : b1.toNat = b2.toNat := by omega
    have hb_eq : b1 = b2 := by cases b1 <;> cases b2 <;> simp_all
    have ha_eq : a1 = a2 := Fin.ext (by omega)
    subst ha_eq; subst hb_eq; subst hi_eq; subst hs_eq; rfl
  have hcard_eq : Fintype.card (V k n) = Fintype.card (Fin (4 * n * k)) := by
    simp only [V, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have : k * (2 * (n * 2)) = 4 * n * k := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc, Nat.mul_comm n 2, ← Nat.mul_assoc]
      ac_rfl
    exact this
  let order : V k n ≃ Fin (4 * n * k) :=
    Equiv.ofBijective toIdx ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨htoIdx_inj, hcard_eq⟩)
  refine ⟨order, ?_⟩
  intro t
  let S : Finset (V k n) := Finset.univ.filter (fun v : V k n => (order v).val < t)
  change (Set.range (res S)).ncard ≤ B
  rw [part1_clean S]
  have hval : ∀ v : V k n, (order v).val =
      (((v.1.val * 2 + v.2.1.toNat) * n + v.2.2.1.val) * 2 + v.2.2.2.toNat) := fun _ => rfl
  -- Helper: any bank has at most one split pair (oneSet card <= 1)
  have hone_le1 : ∀ (a : Fin k) (b : Bool), (oneSet S a b).card ≤ 1 := by
    intro a b
    apply Finset.card_le_one.mpr
    intro i1 hi1 i2 hi2
    have h1 := (Finset.mem_filter.mp hi1).2
    have h2 := (Finset.mem_filter.mp hi2).2
    unfold onePred at h1 h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval] at h1 h2
    have h1eq : ((a.val * 2 + b.toNat) * n + i1.val) * 2 + 1 = t := by
      have hfalse : ((a.val * 2 + b.toNat) * n + i1.val) * 2 < t := by
        by_contra hge
        have hgt : ¬ (((a.val * 2 + b.toNat) * n + i1.val) * 2 + 1 < t) := by omega
        exact h1 (propext ⟨fun h => (hge h).elim, fun h => (hgt h).elim⟩)
      have htrue : ¬ (((a.val * 2 + b.toNat) * n + i1.val) * 2 + 1 < t) := by
        intro ht
        exact h1 (propext ⟨fun _ => ht, fun _ => hfalse⟩)
      omega
    have h2eq : ((a.val * 2 + b.toNat) * n + i2.val) * 2 + 1 = t := by
      have hfalse : ((a.val * 2 + b.toNat) * n + i2.val) * 2 < t := by
        by_contra hge
        have hgt : ¬ (((a.val * 2 + b.toNat) * n + i2.val) * 2 + 1 < t) := by omega
        exact h2 (propext ⟨fun h => (hge h).elim, fun h => (hgt h).elim⟩)
      have htrue : ¬ (((a.val * 2 + b.toNat) * n + i2.val) * 2 + 1 < t) := by
        intro ht
        exact h2 (propext ⟨fun _ => ht, fun _ => hfalse⟩)
      omega
    exact Fin.ext (by omega)
  have hu_le3 : ∀ (a : Fin k) (b : Bool), uClean S a b ≤ 3 := by
    intro a b
    unfold uClean
    have ho := hone_le1 a b
    have hpow : 2 ^ (oneSet S a b).card ≤ 2 := by
      calc 2 ^ (oneSet S a b).card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) ho
        _ = 2 := by norm_num
    split_ifs <;> omega
  -- District classification based on a.val * (4 * n) vs t
  have hdist_full : ∀ a : Fin k, (a.val + 1) * (4 * n) ≤ t →
      countClean S a - (if deadClean S a then 1 else 0) = 1 := by
    intro a hle
    have hfa : ∀ b : Bool, fullClean S a b := by
      intro b i s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval]
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have hs : s.toNat ≤ 1 := by cases s <;> decide
      have hi := i.isLt
      have h1 : (a.val * 2 + b.toNat) * n + i.val < (a.val * 2 + 2) * n := by
        have : (a.val * 2 + b.toNat + 1) * n ≤ (a.val * 2 + 2) * n :=
          Nat.mul_le_mul_right n (by omega)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have h2 : (a.val + 1) * (4 * n) = ((a.val * 2 + 2) * n) * 2 := by ring
      omega
    have hda : deadClean S a := by
      intro b
      rw [← bothCard_pos_iff, (bothCard_eq_n_iff S a b).mpr (hfa b)]
      omega
    have hu1 : ∀ b : Bool, uClean S a b = 1 := by
      intro b
      unfold uClean
      rw [(bothCard_eq_n_iff S a b).mpr (hfa b)]
      have hnpos : 0 < n := by omega
      simp [hnpos]
    rw [if_pos hda]
    unfold countClean
    rw [hu1 false, hu1 true, if_pos ⟨false, hfa false⟩]
  have hdist_empty : ∀ a : Fin k, t ≤ a.val * (4 * n) →
      countClean S a - (if deadClean S a then 1 else 0) = 1 := by
    intro a hle
    have hne_mem : ∀ (b : Bool) (i : Fin n) (s : Bool), (a, b, i, s) ∉ S := by
      intro b i s hm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval] at hm
      have h1 : a.val * (4 * n) ≤ (((a.val * 2 + b.toNat) * n + i.val) * 2 + s.toNat) := by
        have : a.val * (4 * n) = (a.val * 2 * n) * 2 := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm n 2, ← Nat.mul_assoc]
          ac_rfl
        have h2 : a.val * 2 * n ≤ (a.val * 2 + b.toNat) * n :=
          Nat.mul_le_mul_right n (by omega)
        omega
      omega
    have hboth0 : ∀ b : Bool, (bothSet S a b).card = 0 := by
      intro b
      have hemp : bothSet S a b = ∅ := by ext i; simp [bothSet, bothPred, hne_mem]
      rw [hemp, Finset.card_empty]
    have hone0 : ∀ b : Bool, (oneSet S a b).card = 0 := by
      intro b
      have hemp : oneSet S a b = ∅ := by ext i; simp [oneSet, onePred, hne_mem]
      rw [hemp, Finset.card_empty]
    have hu1 : ∀ b : Bool, uClean S a b = 1 := by
      intro b
      unfold uClean
      rw [hboth0 b, hone0 b]
      have hnpos : 0 < n := by omega
      simp [hnpos]
    have hnd : ¬ deadClean S a := by
      intro hd
      obtain ⟨i, h0, _⟩ := hd false
      exact hne_mem false i false h0
    have hnf : ¬ ∃ b : Bool, fullClean S a b := by
      rintro ⟨b, hb⟩
      exact hne_mem b ⟨0, by omega⟩ false (hb ⟨0, by omega⟩ false)
    rw [if_neg hnd, Nat.sub_zero]
    unfold countClean
    rw [hu1 false, hu1 true, if_neg hnf]
  -- At most one active district a0 has a0 * (4*n) < t < (a0 + 1) * (4*n)
  have hact_le3 : ∀ a : Fin k, a.val * (4 * n) < t → t < (a.val + 1) * (4 * n) →
      countClean S a - (if deadClean S a then 1 else 0) ≤ 3 := by
    intro a hlo hhi
    by_cases hmid : t ≤ a.val * (4 * n) + 2 * n
    · -- Bank true is completely empty!
      have htrue_empty : ∀ (i : Fin n) (s : Bool), (a, true, i, s) ∉ S := by
        intro i s hm
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval, Bool.toNat_true] at hm
        have : a.val * (4 * n) + 2 * n = ((a.val * 2 + 1) * n) * 2 := by ring
        omega
      have hu_t : uClean S a true = 1 := by
        have hb0 : (bothSet S a true).card = 0 := by
          have : bothSet S a true = ∅ := by ext i; simp [bothSet, bothPred, htrue_empty]
          rw [this, Finset.card_empty]
        have ho0 : (oneSet S a true).card = 0 := by
          have : oneSet S a true = ∅ := by ext i; simp [oneSet, onePred, htrue_empty]
          rw [this, Finset.card_empty]
        unfold uClean
        rw [hb0, ho0]
        have hnpos : 0 < n := by omega
        simp [hnpos]
      have hnf_t : ¬ fullClean S a true := fun hf =>
        htrue_empty ⟨0, by omega⟩ false (hf ⟨0, by omega⟩ false)
      by_cases hf_f : fullClean S a false
      · have hu_f : uClean S a false = 1 := by
          unfold uClean
          rw [(bothCard_eq_n_iff S a false).mpr hf_f]
          have hnpos : 0 < n := by omega
          simp [hnpos]
        unfold countClean
        rw [hu_f, hu_t, if_pos ⟨false, hf_f⟩]
        omega
      · have hnf : ¬ ∃ b : Bool, fullClean S a b := by
          rintro ⟨b, hb⟩; cases b; exact hf_f hb; exact hnf_t hb
        have huf := hu_le3 a false
        unfold countClean
        rw [hu_t, if_neg hnf]
        omega
    · -- Bank false is completely full!
      have hf_f : fullClean S a false := by
        intro i s
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hval, Bool.toNat_false, Nat.add_zero]
        have hs : s.toNat ≤ 1 := by cases s <;> decide
        have hi := i.isLt
        have : a.val * (4 * n) + 2 * n = (a.val * 2 * n + n) * 2 := by
          rw [Nat.add_mul]
          have h1 : a.val * (4 * n) = a.val * 2 * n * 2 := by
            rw [Nat.mul_assoc a.val 2 n, Nat.mul_assoc a.val (2 * n) 2, Nat.mul_comm (2 * n) 2,
                ← Nat.mul_assoc 2 2 n]
          omega
        omega
      have hu_f : uClean S a false = 1 := by
        unfold uClean
        rw [(bothCard_eq_n_iff S a false).mpr hf_f]
        have hnpos : 0 < n := by omega
        simp [hnpos]
      by_cases hdt : 0 < (bothSet S a true).card
      · have hda : deadClean S a := by
          intro b
          cases b
          · rw [← bothCard_pos_iff, (bothCard_eq_n_iff S a false).mpr hf_f]; omega
          · exact (bothCard_pos_iff S a true).mp hdt
        have hut := hu_le3 a true
        rw [if_pos hda]
        unfold countClean
        rw [hu_f, if_pos ⟨false, hf_f⟩]
        omega
      · have hb0 : (bothSet S a true).card = 0 := by omega
        have ho := hone_le1 a true
        have hut : uClean S a true ≤ 2 := by
          unfold uClean
          rw [hb0]
          have hpow : 2 ^ (oneSet S a true).card ≤ 2 := by
            calc 2 ^ (oneSet S a true).card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) ho
              _ = 2 := by norm_num
          split_ifs <;> omega
        unfold countClean
        rw [hu_f, if_pos ⟨false, hf_f⟩]
        omega
  -- Now bound the product over all a : Fin k by 3!
  have hprod_le3 : (∏ a : Fin k, (countClean S a - if deadClean S a then 1 else 0)) ≤ 3 := by
    by_cases hex : ∃ a0 : Fin k, a0.val * (4 * n) < t ∧ t < (a0.val + 1) * (4 * n)
    · obtain ⟨a0, hlo, hhi⟩ := hex
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a0)]
      have hrest : (∏ a ∈ Finset.univ.erase a0,
          (countClean S a - if deadClean S a then 1 else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro a ha
        have hne : a.val ≠ a0.val := fun hv => (Finset.mem_erase.mp ha).1 (Fin.ext hv)
        by_cases hlt : a.val < a0.val
        · apply hdist_full a
          have : (a.val + 1) * (4 * n) ≤ a0.val * (4 * n) := Nat.mul_le_mul_right (4 * n) hlt
          omega
        · apply hdist_empty a
          have : (a0.val + 1) * (4 * n) ≤ a.val * (4 * n) := Nat.mul_le_mul_right (4 * n) (by omega)
          omega
      rw [hrest, Nat.mul_one]
      exact hact_le3 a0 hlo hhi
    · push_neg at hex
      have hprod1 : (∏ a : Fin k, (countClean S a - if deadClean S a then 1 else 0)) = 1 := by
        apply Finset.prod_eq_one
        intro a _
        by_cases hlo : a.val * (4 * n) < t
        · exact hdist_full a (hex a hlo)
        · exact hdist_empty a (by omega)
      omega
  have hdead_le1 : (if ∃ a : Fin k, deadClean S a then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

-- Bridge from Classical.propDecidable in the target statement to clean definitions
private lemma filter_classical_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      Finset.univ.filter p) = Finset.univ.filter p := by
  ext x; simp

private lemma u_eq_uClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) (b : Bool) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      let one := (Finset.univ.filter (fun i : Fin n =>
        ((a,b,i,false) ∈ S) ≠ ((a,b,i,true) ∈ S))).card;
      let both := (Finset.univ.filter (fun i : Fin n =>
        (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S)).card;
      (if both < n then 2^one else 0) + (if 0 < both then 1 else 0)) = uClean S a b := by
  have hone : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      Finset.univ.filter (fun i : Fin n => ((a,b,i,false) ∈ S) ≠ ((a,b,i,true) ∈ S))) =
      oneSet S a b := filter_classical_eq (onePred S a b)
  have hboth : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      Finset.univ.filter (fun i : Fin n => (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S)) =
      bothSet S a b := filter_classical_eq (bothPred S a b)
  dsimp only
  rw [hone, hboth]
  unfold uClean
  congr 1
  · by_cases h : (bothSet S a b).card < n <;> simp [h]
  · by_cases h : 0 < (bothSet S a b).card <;> simp [h]

private lemma count_eq_countClean {k n : ℕ} (S : Finset (V k n)) (a : Fin k) :
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
      let u := fun (S : Finset (V k n)) (a : Fin k) (b : Bool) =>
        let one := (Finset.univ.filter (fun i : Fin n =>
          ((a,b,i,false) ∈ S) ≠ ((a,b,i,true) ∈ S))).card;
        let both := (Finset.univ.filter (fun i : Fin n =>
          (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S)).card;
        (if both < n then 2^one else 0) + (if 0 < both then 1 else 0);
      let full := fun (S : Finset (V k n)) (a : Fin k) (b : Bool) =>
        ∀ (i : Fin n) (s : Bool), (a,b,i,s) ∈ S;
      u S a false * u S a true + (if ∃ b, full S a b then 1 else 0)) = countClean S a := by
  dsimp only
  rw [u_eq_uClean S a false, u_eq_uClean S a true]
  unfold countClean fullClean
  congr 1
  by_cases h : ∃ b : Bool, ∀ (i : Fin n) (s : Bool), (a, b, i, s) ∈ S <;> simp [h]

private lemma ite_classical_eq {α : Type*} (P : Prop) [Decidable P] (a b : α) :
    @ite α P (Classical.propDecidable P) a b = if P then a else b := by
  by_cases h : P <;> simp [h]

private theorem main :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 1 ≤ k → 2 ≤ n →
  let V := Fin k × Bool × Fin n × Bool
  let F := fun x : V → Bool => ∀ a : Fin k, ∃ b : Bool, ∀ i : Fin n,
    x (a,b,i,false) = x (a,b,i,true)
  let width := fun S : Finset V =>
    (Set.range (fun x : V → Bool => fun y : V → Bool =>
      F (fun v => if v ∈ S then x v else y v))).ncard
  let u := fun (S : Finset V) (a : Fin k) (b : Bool) =>
    let one := (Finset.univ.filter (fun i : Fin n =>
      ((a,b,i,false) ∈ S) ≠ ((a,b,i,true) ∈ S))).card
    let both := (Finset.univ.filter (fun i : Fin n =>
      (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S)).card
    (if both < n then 2^one else 0) + (if 0 < both then 1 else 0)
  let full := fun (S : Finset V) (a : Fin k) (b : Bool) =>
    ∀ (i : Fin n) (s : Bool), (a,b,i,s) ∈ S
  let dead := fun (S : Finset V) (a : Fin k) =>
    ∀ b : Bool, ∃ i : Fin n, (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S
  let count := fun (S : Finset V) (a : Fin k) =>
    u S a false * u S a true + (if ∃ b, full S a b then 1 else 0)
  (∀ S, width S = (∏ a, (count S a - (if dead S a then 1 else 0))) +
    (if ∃ a, dead S a then 1 else 0)) ∧
  width (Finset.univ.filter (fun v : V => v.2.2.2 = false)) = 2^(2*n*k) ∧
  ∀ B : Nat,
    (∃ order : V ≃ Fin (4*n*k), ∀ t : Nat,
      width (Finset.univ.filter (fun v => (order v).val < t)) ≤ B) ↔ 4 ≤ B := by
  intro k n hk hn
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro S
    have h1 := part1_clean (k := k) (n := n) S
    have hres' : (Set.range (fun x : V k n → Bool => fun y : V k n → Bool =>
        ∀ a : Fin k, ∃ b : Bool, ∀ i : Fin n,
          (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
            if (a, b, i, false) ∈ S then x (a, b, i, false) else y (a, b, i, false)) =
          (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
            if (a, b, i, true) ∈ S then x (a, b, i, true) else y (a, b, i, true)))) =
        Set.range (res S) := by
      congr 1
      funext x y
      apply propext
      unfold res F merge
      have hite : ∀ v : V k n,
          (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; if v ∈ S then x v else y v) =
          (if v ∈ S then x v else y v) := by
        intro v
        by_cases hv : v ∈ S <;> simp [hv]
      simp only [hite]
    rw [hres', h1]
    congr 1
    · apply Finset.prod_congr rfl
      intro a _
      rw [count_eq_countClean S a]
      congr 1
      exact (ite_classical_eq (deadClean S a) 1 0).symm
    · exact (ite_classical_eq (∃ a : Fin k, deadClean S a) 1 0).symm
  · have h2 := part2_clean (k := k) (n := n) hn
    have hfilt : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
        Finset.univ.filter (fun v : V k n => v.2.2.2 = false)) =
        Finset.univ.filter (fun v : V k n => v.2.2.2 = false) := filter_classical_eq _
    rw [hfilt]
    have hres' : ∀ S : Finset (V k n),
        (Set.range (fun x : V k n → Bool => fun y : V k n → Bool =>
          ∀ a : Fin k, ∃ b : Bool, ∀ i : Fin n,
            (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
              if (a, b, i, false) ∈ S then x (a, b, i, false) else y (a, b, i, false)) =
            (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
              if (a, b, i, true) ∈ S then x (a, b, i, true) else y (a, b, i, true)))) =
          Set.range (res S) := by
      intro S
      congr 1
      funext x y
      apply propext
      unfold res F merge
      have hite : ∀ v : V k n,
          (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; if v ∈ S then x v else y v) =
          (if v ∈ S then x v else y v) := by
        intro v; by_cases hv : v ∈ S <;> simp [hv]
      simp only [hite]
    rw [hres', h2]
  · intro B
    have hres' : ∀ S : Finset (V k n),
        (Set.range (fun x : V k n → Bool => fun y : V k n → Bool =>
          ∀ a : Fin k, ∃ b : Bool, ∀ i : Fin n,
            (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
              if (a, b, i, false) ∈ S then x (a, b, i, false) else y (a, b, i, false)) =
            (letI : ∀ P : Prop, Decidable P := Classical.propDecidable;
              if (a, b, i, true) ∈ S then x (a, b, i, true) else y (a, b, i, true)))) =
          Set.range (res S) := by
      intro S
      congr 1
      funext x y
      apply propext
      unfold res F merge
      have hite : ∀ v : V k n,
          (letI : ∀ P : Prop, Decidable P := Classical.propDecidable; if v ∈ S then x v else y v) =
          (if v ∈ S then x v else y v) := by
        intro v; by_cases hv : v ∈ S <;> simp [hv]
      simp only [hite]
    constructor
    · rintro ⟨order, hord⟩
      apply part3_mp hk hn order
      intro t
      have ht := hord t
      rw [filter_classical_eq, hres'] at ht
      exact ht
    · intro h4
      obtain ⟨order, hord⟩ := part3_mpr (k := k) (n := n) hn h4
      refine ⟨order, fun t => ?_⟩
      rw [filter_classical_eq, hres']
      exact hord t

end PEqualNP.Outside.L_lib_2871

theorem PEqualNP.Outside.L_lib_2871 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k n : Nat, 1 ≤ k → 2 ≤ n →
  let V := Fin k × Bool × Fin n × Bool
  let F := fun x : V → Bool => ∀ a : Fin k, ∃ b : Bool, ∀ i : Fin n,
    x (a,b,i,false) = x (a,b,i,true)
  let width := fun S : Finset V =>
    (Set.range (fun x : V → Bool => fun y : V → Bool =>
      F (fun v => if v ∈ S then x v else y v))).ncard
  let u := fun (S : Finset V) (a : Fin k) (b : Bool) =>
    let one := (Finset.univ.filter (fun i : Fin n =>
      ((a,b,i,false) ∈ S) ≠ ((a,b,i,true) ∈ S))).card
    let both := (Finset.univ.filter (fun i : Fin n =>
      (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S)).card
    (if both < n then 2^one else 0) + (if 0 < both then 1 else 0)
  let full := fun (S : Finset V) (a : Fin k) (b : Bool) =>
    ∀ (i : Fin n) (s : Bool), (a,b,i,s) ∈ S
  let dead := fun (S : Finset V) (a : Fin k) =>
    ∀ b : Bool, ∃ i : Fin n, (a,b,i,false) ∈ S ∧ (a,b,i,true) ∈ S
  let count := fun (S : Finset V) (a : Fin k) =>
    u S a false * u S a true + (if ∃ b, full S a b then 1 else 0)
  (∀ S, width S = (∏ a, (count S a - (if dead S a then 1 else 0))) +
    (if ∃ a, dead S a then 1 else 0)) ∧
  width (Finset.univ.filter (fun v : V => v.2.2.2 = false)) = 2^(2*n*k) ∧
  ∀ B : Nat,
    (∃ order : V ≃ Fin (4*n*k), ∀ t : Nat,
      width (Finset.univ.filter (fun v => (order v).val < t)) ≤ B) ↔ 4 ≤ B :=
  PEqualNP.Outside.L_lib_2871.main
