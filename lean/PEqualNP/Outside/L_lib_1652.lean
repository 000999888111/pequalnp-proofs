import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1652_aux

noncomputable def cfilter {α : Type*} (p : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α p (fun x => Classical.propDecidable (p x)) s

theorem mem_cfilter {α : Type*} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ cfilter p s ↔ x ∈ s ∧ p x := by
  unfold cfilter
  exact @Finset.mem_filter α p (fun y => Classical.propDecidable (p y)) s x

theorem cfilter_subset {α : Type*} {p : α → Prop} {s : Finset α} :
    cfilter p s ⊆ s := by
  unfold cfilter
  exact @Finset.filter_subset α p (fun y => Classical.propDecidable (p y)) s

theorem cfilter_eq_filter {α : Type*} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    cfilter p s = s.filter p := by
  ext x
  simp [mem_cfilter]

def hitC {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def joinedC {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, hitC G C ∧ hitC F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

def idealC {p n : Nat} (q : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, hitC G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hitC G C ∧ C.sum w + q ≤ b)

def eligibleC {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = a i

def maskReadC {p t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hitC F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b

def demandC {p : Nat} (q : Nat) (a : Fin p → Nat) (X : Finset (Fin p)) : Nat :=
  min q (X.sum a)

noncomputable def boundaryB (p q : Nat) (a : Fin p → Nat) : Finset (Finset (Fin p)) :=
  cfilter (fun X =>
    X.Nonempty ∧ ((X.sum a ≤ q ∧ ∀ i : Fin p, i ∉ X → q < X.sum a + a i) ∨
    (q ≤ X.sum a ∧ ∀ i ∈ X, (X.erase i).sum a < q))) Finset.univ

def fitsC {p t : Nat} (a : Fin p → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) : Prop :=
  maskReadC a X A F ((Finset.univ \ X).sum a + b)

def safeAtC {p t : Nat} (q : Nat) (a : Fin p → Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (r : Nat) : Prop :=
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    eligibleC G s w a → ∀ b, joinedC G s w A F b → idealC q G s w (b + r)

def noisyC {m : Nat} (e z : Nat) (v : Fin m → Nat) (o : Fin m → Option Nat) : Prop :=
  (cfilter (fun j => o j = none) Finset.univ).card ≤ z ∧
  (cfilter (fun j => o j ≠ none ∧ o j ≠ some (v j)) Finset.univ).card ≤ e

def recoversC {p m : Nat} (q : Nat) (a : Fin p → Nat) (e z : Nat)
    (S : Fin m → Finset (Fin p)) : Prop :=
  ∃ dec : (Fin m → Option Nat) → Nat,
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (v : Fin m → Nat),
      (∀ f ∈ F, f.1 < f.2) →
      (∀ (j : Fin m) (b : Nat), fitsC a A F (S j) b ↔ v j ≤ b) →
      ∀ o, noisyC e z v o → ∀ r : Nat, safeAtC q a A F r ↔ dec o ≤ r

def isCov {p t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (U : Finset (Fin p)) (I : Finset (Fin t)) : Prop :=
  U ⊆ X ∧ hitC F I ∧ ∀ e ∈ A, e.1 ∈ X → e.1 ∈ U ∨ e.2 ∈ I

theorem sum_split_compl {p : Nat} (a : Fin p → Nat) (X C : Finset (Fin p)) :
    C.sum a + ((Finset.univ \ X) \ C).sum a = (C ∩ X).sum a + (Finset.univ \ X).sum a := by
  have h1 : C.sum a = (C ∩ X).sum a + (C \ X).sum a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter C X).symm]
    congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h2 : (C \ X).sum a + ((Finset.univ \ X) \ C).sum a = (Finset.univ \ X).sum a := by
    rw [← Finset.sum_union]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_sdiff] at hi1 hi2
      exact hi2.2 hi1.1
  omega

theorem fitsC_iff_exists_cov {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) :
    fitsC a A F X b ↔ ∃ U I, isCov A F X U I ∧ U.sum a + I.card ≤ b := by
  constructor
  · rintro ⟨C, L, I, hF, hL, hA, hcost⟩
    refine ⟨C ∩ X, I, ⟨Finset.inter_subset_right, hF, ?_⟩, ?_⟩
    · intro e he hex
      rcases hA e he with hc | hi
      · exact Or.inl (Finset.mem_inter.mpr ⟨hc, hex⟩)
      · exact Or.inr hi
    · have hsub : (Finset.univ \ X) \ C ⊆ L := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        rcases hL i hi.1 with hc | hl
        · exact False.elim (hi.2 hc)
        · exact hl
      have hle : ((Finset.univ \ X) \ C).sum a ≤ L.sum a :=
        Finset.sum_le_sum_of_subset hsub
      have hsp := sum_split_compl a X C
      omega
  · rintro ⟨U, I, ⟨hUX, hF, hA⟩, hcost⟩
    let C := U ∪ (Finset.univ \ X)
    refine ⟨C, ∅, I, hF, ?_, ?_, ?_⟩
    · intro i hi
      left
      exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩)
    · intro e he
      by_cases hex : e.1 ∈ X
      · rcases hA e he hex with hu | hi
        · exact Or.inl (Finset.mem_union_left _ hu)
        · exact Or.inr hi
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hex⟩))
    · have hdisj : Disjoint U (Finset.univ \ X) := by
        rw [Finset.disjoint_left]
        intro i hiU hiX
        exact (Finset.mem_sdiff.mp hiX).2 (hUX hiU)
      have hCsum : C.sum a = U.sum a + (Finset.univ \ X).sum a := by
        simp only [C, Finset.sum_union hdisj]
      simp only [Finset.sum_empty, Nat.add_zero, hCsum]
      omega

noncomputable def valC {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) : Nat :=
  sInf {k : Nat | ∃ U I, isCov A F X U I ∧ U.sum a + I.card = k}

theorem valC_nonempty {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) :
    {k : Nat | ∃ U I, isCov A F X U I ∧ U.sum a + I.card = k}.Nonempty := by
  refine ⟨X.sum a + (Finset.univ : Finset (Fin t)).card, X, Finset.univ, ⟨subset_refl X, ?_, ?_⟩, rfl⟩
  · intro e _
    exact Or.inl (Finset.mem_univ _)
  · intro e _ hex
    exact Or.inl hex

theorem valC_spec {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) :
    ∃ U I, isCov A F X U I ∧ U.sum a + I.card = valC a A F X :=
  Nat.sInf_mem (valC_nonempty a A F X)

theorem valC_le {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X U : Finset (Fin p)) (I : Finset (Fin t)) (h : isCov A F X U I) :
    valC a A F X ≤ U.sum a + I.card :=
  Nat.sInf_le ⟨U, I, h, rfl⟩

theorem fitsC_iff_valC_le {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) :
    fitsC a A F X b ↔ valC a A F X ≤ b := by
  rw [fitsC_iff_exists_cov]
  constructor
  · rintro ⟨U, I, hcov, hle⟩
    exact le_trans (valC_le a A F X U I hcov) hle
  · intro hle
    rcases valC_spec a A F X with ⟨U, I, hcov, heq⟩
    exact ⟨U, I, hcov, by omega⟩

theorem valC_mono {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    {X Y : Finset (Fin p)} (hXY : X ⊆ Y) :
    valC a A F X ≤ valC a A F Y := by
  rcases valC_spec a A F Y with ⟨U, I, ⟨hUY, hF, hA⟩, hval⟩
  have hcov : isCov A F X (U ∩ X) I := by
    refine ⟨Finset.inter_subset_right, hF, ?_⟩
    intro e he hex
    rcases hA e he (hXY hex) with hu | hi
    · exact Or.inl (Finset.mem_inter.mpr ⟨hu, hex⟩)
    · exact Or.inr hi
  have h1 := valC_le a A F X (U ∩ X) I hcov
  have h2 : (U ∩ X).sum a ≤ U.sum a := Finset.sum_le_sum_of_subset Finset.inter_subset_left
  omega

theorem valC_sub_add_le {p t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    {X Y : Finset (Fin p)} (hXY : X ⊆ Y) :
    valC a A F Y ≤ valC a A F X + (Y \ X).sum a := by
  rcases valC_spec a A F X with ⟨U, I, ⟨hUX, hF, hA⟩, hval⟩
  have hcov : isCov A F Y (U ∪ (Y \ X)) I := by
    refine ⟨Finset.union_subset (Finset.Subset.trans hUX hXY) Finset.sdiff_subset, hF, ?_⟩
    intro e he hey
    by_cases hex : e.1 ∈ X
    · rcases hA e he hex with hu | hi
      · exact Or.inl (Finset.mem_union_left _ hu)
      · exact Or.inr hi
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hey, hex⟩))
  have hdisj : Disjoint U (Y \ X) := by
    rw [Finset.disjoint_left]
    intro i hiU hiYX
    exact (Finset.mem_sdiff.mp hiYX).2 (hUX hiU)
  have h1 := valC_le a A F Y (U ∪ (Y \ X)) I hcov
  have hsum : (U ∪ (Y \ X)).sum a = U.sum a + (Y \ X).sum a := Finset.sum_union hdisj
  omega

theorem safeAtC_iff_forall_X {p t : Nat} (q : Nat) (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) :
    safeAtC q a A F r ↔ ∀ X : Finset (Fin p), demandC q a X ≤ valC a A F X + r := by
  constructor
  · intro hsafe X
    rcases valC_spec a A F X with ⟨U, I, ⟨hUX, hF, hA⟩, hval⟩
    let M : Nat := (Finset.univ : Finset (Fin p)).sum a + I.card + r + 1
    let s : Fin p → Fin (2 * p) := fun i => ⟨i.val, by have := i.isLt; omega⟩
    let w : Fin (2 * p) → Nat := fun v => if h : v.val < p then a ⟨v.val, h⟩ else M
    let G : Finset (Fin (2 * p) × Fin (2 * p)) :=
      (Finset.univ \ X).image (fun i : Fin p =>
        (⟨i.val, by have := i.isLt; omega⟩, ⟨p + i.val, by have := i.isLt; omega⟩))
    have helig : eligibleC G s w a := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        change i.val < p + i.val
        have := i.isLt
        omega
      · intro i j hij
        have : i.val = j.val := congrArg (fun x : Fin (2 * p) => x.val) hij
        exact Fin.ext this
      · intro i
        dsimp only [s, w]
        simp [i.isLt]
    let C : Finset (Fin (2 * p)) := (U ∪ (Finset.univ \ X)).image s
    have hdisjU : Disjoint U (Finset.univ \ X) := by
      rw [Finset.disjoint_left]
      intro i hiU hiX
      exact (Finset.mem_sdiff.mp hiX).2 (hUX hiU)
    have hCsum : C.sum w = U.sum a + (Finset.univ \ X).sum a := by
      rw [Finset.sum_image (fun i _ j _ hij => helig.2.1 hij)]
      rw [Finset.sum_union hdisjU]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => helig.2.2 i)
      · exact Finset.sum_congr rfl (fun i _ => helig.2.2 i)
    let b : Nat := (Finset.univ \ X).sum a + valC a A F X
    have hjoin : joinedC G s w A F b := by
      refine ⟨C, I, ?_, hF, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
        left
        exact Finset.mem_image.mpr ⟨i, Finset.mem_union_right _ hi, rfl⟩
      · intro e he
        by_cases hex : e.1 ∈ X
        · rcases hA e he hex with hu | hi
          · exact Or.inl (Finset.mem_image.mpr ⟨e.1, Finset.mem_union_left _ hu, rfl⟩)
          · exact Or.inr hi
        · exact Or.inl (Finset.mem_image.mpr ⟨e.1, Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hex⟩), rfl⟩)
      · omega
    have hideal := hsafe (2 * p) G s w helig b hjoin
    have hM_gt : b + r < M := by
      have hsub1 : (Finset.univ \ X).sum a + U.sum a ≤ (Finset.univ : Finset (Fin p)).sum a := by
        rw [← Finset.sum_union hdisjU.symm]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
    rcases hideal with ⟨C', hhit', hall, hle'⟩ | ⟨C', hhit', hle'⟩
    · have himg : (Finset.univ : Finset (Fin p)).image s ⊆ C' := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact hall i
      have hsum_le : (Finset.univ : Finset (Fin p)).sum a ≤ C'.sum w := by
        calc (Finset.univ : Finset (Fin p)).sum a
            = ((Finset.univ : Finset (Fin p)).image s).sum w := by
                rw [Finset.sum_image (fun i _ j _ hij => helig.2.1 hij)]
                exact Finset.sum_congr rfl (fun i _ => (helig.2.2 i).symm)
          _ ≤ C'.sum w := Finset.sum_le_sum_of_subset himg
      have hsplit : (Finset.univ : Finset (Fin p)).sum a = (Finset.univ \ X).sum a + X.sum a := by
        rw [← Finset.sum_union Finset.sdiff_disjoint]
        congr 1
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
        tauto
      have hXle : X.sum a ≤ valC a A F X + r := by omega
      exact le_trans (min_le_right _ _) hXle
    · have himg : (Finset.univ \ X).image s ⊆ C' := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
        have hedge : (s i, ⟨p + i.val, by have := i.isLt; omega⟩) ∈ G :=
          Finset.mem_image.mpr ⟨i, hi, rfl⟩
        rcases hhit' _ hedge with h1 | h2
        · exact h1
        · have hgeM : M ≤ C'.sum w := by
            have h1 : w ⟨p + i.val, by have := i.isLt; omega⟩ ≤ C'.sum w :=
              Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) h2
            have hw2 : w ⟨p + i.val, by have := i.isLt; omega⟩ = M := by
              dsimp only [w]
              have hnot : ¬ (p + i.val < p) := by omega
              simp [hnot]
            omega
          omega
      have hsum_le : (Finset.univ \ X).sum a ≤ C'.sum w := by
        calc (Finset.univ \ X).sum a
            = ((Finset.univ \ X).image s).sum w := by
                rw [Finset.sum_image (fun i _ j _ hij => helig.2.1 hij)]
                exact Finset.sum_congr rfl (fun i _ => (helig.2.2 i).symm)
          _ ≤ C'.sum w := Finset.sum_le_sum_of_subset himg
      have hqle : q ≤ valC a A F X + r := by omega
      exact le_trans (min_le_left _ _) hqle
  · intro hall n G s w helig b hjoin
    rcases hjoin with ⟨C, I, hG, hF, hA, hcost⟩
    let X : Finset (Fin p) := Finset.univ.filter (fun i => s i ∉ C)
    have hcov : isCov A F X ∅ I := by
      refine ⟨Finset.empty_subset X, hF, ?_⟩
      intro e he hex
      have hnot : s e.1 ∉ C := (Finset.mem_filter.mp hex).2
      rcases hA e he with hc | hi
      · exact False.elim (hnot hc)
      · exact Or.inr hi
    have hval_le : valC a A F X ≤ I.card := by
      have := valC_le a A F X ∅ I hcov
      simpa using this
    have hdem : min q (X.sum a) ≤ I.card + r := le_trans (hall X) (by omega)
    by_cases hXq : X.sum a ≤ q
    · left
      have hXle : X.sum a ≤ I.card + r := by
        rw [min_eq_right hXq] at hdem
        exact hdem
      refine ⟨C ∪ X.image s, ?_, ?_, ?_⟩
      · intro e he
        rcases hG e he with h1 | h2
        · exact Or.inl (Finset.mem_union_left _ h1)
        · exact Or.inr (Finset.mem_union_left _ h2)
      · intro i
        by_cases hsi : s i ∈ C
        · exact Finset.mem_union_left _ hsi
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩, rfl⟩)
      · have hdisj : Disjoint C (X.image s) := by
          rw [Finset.disjoint_left]
          intro v hvC hvX
          rcases Finset.mem_image.mp hvX with ⟨i, hiX, rfl⟩
          exact (Finset.mem_filter.mp hiX).2 hvC
        have hsum1 : (C ∪ X.image s).sum w = C.sum w + (X.image s).sum w := Finset.sum_union hdisj
        have hsum2 : (X.image s).sum w = X.sum a := by
          rw [Finset.sum_image (fun i _ j _ hij => helig.2.1 hij)]
          exact Finset.sum_congr rfl (fun i _ => helig.2.2 i)
        omega
    · right
      have hqle : q ≤ I.card + r := by
        rw [min_eq_left (by omega)] at hdem
        exact hdem
      exact ⟨C, hG, by omega⟩

theorem exists_maximal_below {p : Nat} (q : Nat) (a : Fin p → Nat)
    (X : Finset (Fin p)) (hX : X.sum a ≤ q) :
    ∃ Q : Finset (Fin p), X ⊆ Q ∧ Q.sum a ≤ q ∧ ∀ i : Fin p, i ∉ Q → q < Q.sum a + a i := by
  let S := Finset.univ.filter (fun Y : Finset (Fin p) => X ⊆ Y ∧ Y.sum a ≤ q)
  have hSne : S.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_refl X, hX⟩⟩
  rcases Finset.exists_max_image S Finset.card hSne with ⟨Q, hQS, hQmax⟩
  have hQprop := (Finset.mem_filter.mp hQS).2
  refine ⟨Q, hQprop.1, hQprop.2, ?_⟩
  intro i hi
  by_contra hle
  push Not at hle
  have hQ'S : insert i Q ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.trans hQprop.1 (Finset.subset_insert i Q), ?_⟩
    have hsum : (insert i Q).sum a = a i + Q.sum a := Finset.sum_insert hi
    omega
  have hcard := hQmax (insert i Q) hQ'S
  rw [Finset.card_insert_of_notMem hi] at hcard
  omega

theorem exists_minimal_above {p : Nat} (q : Nat) (a : Fin p → Nat)
    (X : Finset (Fin p)) (hX : q ≤ X.sum a) :
    ∃ Q : Finset (Fin p), Q ⊆ X ∧ q ≤ Q.sum a ∧ ∀ i ∈ Q, (Q.erase i).sum a < q := by
  let S := Finset.univ.filter (fun Y : Finset (Fin p) => Y ⊆ X ∧ q ≤ Y.sum a)
  have hSne : S.Nonempty := ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, subset_refl X, hX⟩⟩
  rcases Finset.exists_min_image S Finset.card hSne with ⟨Q, hQS, hQmin⟩
  have hQprop := (Finset.mem_filter.mp hQS).2
  refine ⟨Q, hQprop.1, hQprop.2, ?_⟩
  intro i hi
  by_contra hge
  push Not at hge
  have hQ'S : Q.erase i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.trans (Finset.erase_subset i Q) hQprop.1, hge⟩
  have hcard := hQmin (Q.erase i) hQ'S
  have hlt : (Q.erase i).card < Q.card := Finset.card_erase_lt_of_mem hi
  omega

theorem safeAtC_iff_boundary {p t : Nat} (q : Nat) (hq : 0 < q) (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) :
    safeAtC q a A F r ↔ ∀ Q ∈ boundaryB p q a, demandC q a Q ≤ valC a A F Q + r := by
  rw [safeAtC_iff_forall_X]
  constructor
  · intro hall Q _
    exact hall Q
  · intro hB X
    by_cases hXempty : X = ∅
    · rw [hXempty]
      simp [demandC]
    · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
      by_cases hXq : X.sum a ≤ q
      · rcases exists_maximal_below q a X hXq with ⟨Q, hXQ, hQq, hQmax⟩
        have hQB : Q ∈ boundaryB p q a := by
          rw [boundaryB, mem_cfilter]
          exact ⟨Finset.mem_univ _, hXne.mono hXQ, Or.inl ⟨hQq, hQmax⟩⟩
        have h1 := hB Q hQB
        have h2 := valC_sub_add_le a A F hXQ
        have hsumQ : Q.sum a = X.sum a + (Q \ X).sum a := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hXQ]
        have hdX : demandC q a X = X.sum a := min_eq_right hXq
        have hdQ : demandC q a Q = Q.sum a := min_eq_right hQq
        omega
      · rcases exists_minimal_above q a X (by omega) with ⟨Q, hQX, hQq, hQmin⟩
        have hQne : Q.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          rw [hempty, Finset.sum_empty] at hQq
          omega
        have hQB : Q ∈ boundaryB p q a := by
          rw [boundaryB, mem_cfilter]
          exact ⟨Finset.mem_univ _, hQne, Or.inr ⟨hQq, hQmin⟩⟩
        have h1 := hB Q hQB
        have h2 := valC_mono a A F hQX
        have hdX : demandC q a X = q := min_eq_left (by omega)
        have hdQ : demandC q a Q = q := min_eq_left hQq
        omega

theorem safeAtC_iff_sup_le {p t : Nat} (q : Nat) (hq : 0 < q) (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) :
    safeAtC q a A F r ↔
      (boundaryB p q a).sup (fun Q => demandC q a Q - valC a A F Q) ≤ r := by
  rw [safeAtC_iff_boundary q hq, Finset.sup_le_iff]
  constructor
  · intro h Q hQ
    have := h Q hQ
    omega
  · intro h Q hQ
    have := h Q hQ
    omega

theorem probe1_val {p : Nat} (q : Nat) (a : Fin p → Nat) (X : Finset (Fin p)) :
    valC a (Finset.univ : Finset (Fin p × Fin q)) (∅ : Finset (Fin q × Fin q)) X = demandC q a X := by
  apply le_antisymm
  · rw [demandC, le_min_iff]
    constructor
    · have hcov : isCov (Finset.univ : Finset (Fin p × Fin q)) ∅ X ∅ Finset.univ := by
        refine ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
        intro e _ _
        exact Or.inr (Finset.mem_univ _)
      have := valC_le a Finset.univ ∅ X ∅ Finset.univ hcov
      simpa using this
    · have hcov : isCov (Finset.univ : Finset (Fin p × Fin q)) ∅ X X ∅ := by
        refine ⟨subset_refl _, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
        intro e _ hex
        exact Or.inl hex
      have := valC_le a Finset.univ ∅ X X ∅ hcov
      simpa using this
  · rcases valC_spec a (Finset.univ : Finset (Fin p × Fin q)) ∅ X with ⟨U, I, ⟨hUX, _, hA⟩, hval⟩
    by_cases hEq : U = X
    · rw [hEq] at hval
      have : demandC q a X ≤ X.sum a := min_le_right _ _
      omega
    · have hne : (X \ U).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hEq (Finset.Subset.antisymm hUX hsub)
      rcases hne with ⟨i0, hi0⟩
      rw [Finset.mem_sdiff] at hi0
      have hIuniv : ∀ u : Fin q, u ∈ I := by
        intro u
        rcases hA (i0, u) (Finset.mem_univ _) hi0.1 with hu | hi
        · exact False.elim (hi0.2 hu)
        · exact hi
      have hIeq : I = Finset.univ := by
        ext u
        exact ⟨fun _ => Finset.mem_univ _, fun _ => hIuniv u⟩
      have hIcard : I.card = q := by rw [hIeq, Finset.card_univ, Fintype.card_fin]
      have : demandC q a X ≤ q := min_le_left _ _
      omega

def probe2A {p : Nat} (q : Nat) (a : Fin p → Nat) (Q : Finset (Fin p)) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun e : Fin p × Fin q => e.2.val + 1 < demandC q a Q ∨ e.1 ∉ Q)

theorem boundary_demand_pos {p : Nat} {q : Nat} (hq : 0 < q) {a : Fin p → Nat}
    (ha : ∀ i, 0 < a i) {Q : Finset (Fin p)} (hQ : Q ∈ boundaryB p q a) :
    1 ≤ demandC q a Q := by
  rw [boundaryB, mem_cfilter] at hQ
  rcases hQ.2.1 with ⟨i, hi⟩
  have h1 : a i ≤ Q.sum a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  have h2 := ha i
  rw [demandC]
  omega

theorem boundary_proper_sub_le {p : Nat} {q : Nat} {a : Fin p → Nat}
    (ha : ∀ i, 0 < a i) {Q X : Finset (Fin p)} (hQ : Q ∈ boundaryB p q a) (hXQ : X ⊂ Q) :
    X.sum a ≤ demandC q a Q - 1 := by
  rw [boundaryB, mem_cfilter] at hQ
  rcases Finset.exists_of_ssubset hXQ with ⟨i, hiQ, hiX⟩
  have hsub : X ⊆ Q.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun heq => hiX (heq ▸ hj), hXQ.1 hj⟩
  have hXle : X.sum a ≤ (Q.erase i).sum a := Finset.sum_le_sum_of_subset hsub
  have herase : (Q.erase i).sum a + a i = Q.sum a := Finset.sum_erase_add Q a hiQ
  have hai := ha i
  rcases hQ.2.2 with ⟨hQq, _⟩ | ⟨hQq, hmin⟩
  · have hd : demandC q a Q = Q.sum a := min_eq_right hQq
    omega
  · have hd : demandC q a Q = q := min_eq_left hQq
    have hlt := hmin i hiQ
    omega

theorem boundary_outside_add {p : Nat} {q : Nat} {a : Fin p → Nat}
    (ha : ∀ i, 0 < a i) {Q : Finset (Fin p)} (hQ : Q ∈ boundaryB p q a)
    {j0 : Fin p} (hj0 : j0 ∉ Q) :
    q ≤ a j0 + (demandC q a Q - 1) := by
  rw [boundaryB, mem_cfilter] at hQ
  have haj := ha j0
  rcases hQ.2.2 with ⟨hQq, hmax⟩ | ⟨hQq, _⟩
  · have hd : demandC q a Q = Q.sum a := min_eq_right hQq
    have hlt := hmax j0 hj0
    omega
  · have hd : demandC q a Q = q := min_eq_left hQq
    omega

theorem probe2_val_at_Q {p : Nat} (q : Nat) (hq : 0 < q) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) {Q : Finset (Fin p)} (hQ : Q ∈ boundaryB p q a) :
    valC a (probe2A q a Q) (∅ : Finset (Fin q × Fin q)) Q = demandC q a Q - 1 := by
  have hd_pos : 1 ≤ demandC q a Q := boundary_demand_pos hq ha hQ
  have hd_le_q : demandC q a Q ≤ q := min_le_left _ _
  let I0 : Finset (Fin q) := Finset.univ.filter (fun u : Fin q => u.val + 1 < demandC q a Q)
  have hI0_card : I0.card = demandC q a Q - 1 := by
    let f : Fin (demandC q a Q - 1) → Fin q := fun k => ⟨k.val, by have := k.isLt; omega⟩
    have hf_inj : Function.Injective f := fun x y hxy => Fin.ext (congrArg (fun z : Fin q => z.val) hxy)
    have hI0_eq : I0 = Finset.univ.image f := by
      ext u
      simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨⟨u.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        have := k.isLt
        dsimp only [f]
        omega
    rw [hI0_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  apply le_antisymm
  · have hcov : isCov (probe2A q a Q) ∅ Q ∅ I0 := by
      refine ⟨Finset.empty_subset _, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
      intro e he heQ
      simp only [probe2A, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with hlt | hnotQ
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      · exact False.elim (hnotQ heQ)
    have := valC_le a (probe2A q a Q) ∅ Q ∅ I0 hcov
    simp only [Finset.sum_empty, Nat.zero_add, hI0_card] at this
    exact this
  · rcases valC_spec a (probe2A q a Q) ∅ Q with ⟨U, I, ⟨hUQ, _, hA⟩, hval⟩
    by_cases hEq : U = Q
    · rw [hEq] at hval
      have : demandC q a Q ≤ Q.sum a := min_le_right _ _
      omega
    · have hne : (Q \ U).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hEq (Finset.Subset.antisymm hUQ hsub)
      rcases hne with ⟨i0, hi0⟩
      rw [Finset.mem_sdiff] at hi0
      have hIsub : I0 ⊆ I := by
        intro u hu
        have hlt := (Finset.mem_filter.mp hu).2
        have hedge : (i0, u) ∈ probe2A q a Q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩
        rcases hA (i0, u) hedge hi0.1 with hU | hI
        · exact False.elim (hi0.2 hU)
        · exact hI
      have hcard : demandC q a Q - 1 ≤ I.card := by
        rw [← hI0_card]
        exact Finset.card_le_card hIsub
      omega

theorem probe2_val_ne_Q {p : Nat} (q : Nat) (hq : 0 < q) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) {Q : Finset (Fin p)} (hQ : Q ∈ boundaryB p q a)
    {X : Finset (Fin p)} (hXQ : X ≠ Q) :
    valC a (probe2A q a Q) (∅ : Finset (Fin q × Fin q)) X = demandC q a X := by
  have hd_pos : 1 ≤ demandC q a Q := boundary_demand_pos hq ha hQ
  have hd_le_q : demandC q a Q ≤ q := min_le_left _ _
  let I0 : Finset (Fin q) := Finset.univ.filter (fun u : Fin q => u.val + 1 < demandC q a Q)
  have hI0_card : I0.card = demandC q a Q - 1 := by
    let f : Fin (demandC q a Q - 1) → Fin q := fun k => ⟨k.val, by have := k.isLt; omega⟩
    have hf_inj : Function.Injective f := fun x y hxy => Fin.ext (congrArg (fun z : Fin q => z.val) hxy)
    have hI0_eq : I0 = Finset.univ.image f := by
      ext u
      simp only [I0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hu
        exact ⟨⟨u.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        have := k.isLt
        dsimp only [f]
        omega
    rw [hI0_eq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  apply le_antisymm
  · rw [← probe1_val q a X]
    rcases valC_spec a (Finset.univ : Finset (Fin p × Fin q)) ∅ X with ⟨U, I, ⟨hUX, hF, hA⟩, hval⟩
    have hcov : isCov (probe2A q a Q) ∅ X U I :=
      ⟨hUX, hF, fun e _ hex => hA e (Finset.mem_univ _) hex⟩
    have := valC_le a (probe2A q a Q) ∅ X U I hcov
    omega
  · rcases valC_spec a (probe2A q a Q) ∅ X with ⟨U, I, ⟨hUX, _, hA⟩, hval⟩
    by_cases hEq : U = X
    · rw [hEq] at hval
      have : demandC q a X ≤ X.sum a := min_le_right _ _
      omega
    · have hne : (X \ U).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact hEq (Finset.Subset.antisymm hUX hsub)
      rcases hne with ⟨i0, hi0⟩
      rw [Finset.mem_sdiff] at hi0
      have hIsub : I0 ⊆ I := by
        intro u hu
        have hlt := (Finset.mem_filter.mp hu).2
        have hedge : (i0, u) ∈ probe2A q a Q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hlt⟩
        rcases hA (i0, u) hedge hi0.1 with hU | hI
        · exact False.elim (hi0.2 hU)
        · exact hI
      have hIcard : demandC q a Q - 1 ≤ I.card := by
        rw [← hI0_card]
        exact Finset.card_le_card hIsub
      by_cases hsubQ : X ⊆ Q
      · have hssub : X ⊂ Q := ssubset_iff_subset_ne.mpr ⟨hsubQ, hXQ⟩
        have hXle := boundary_proper_sub_le ha hQ hssub
        have hdemX : demandC q a X ≤ X.sum a := min_le_right _ _
        omega
      · have hex_out : ∃ j0 ∈ X, j0 ∉ Q := by
          by_contra hnone
          push Not at hnone
          exact hsubQ hnone
        rcases hex_out with ⟨j0, hj0X, hj0Q⟩
        by_cases hj0U : j0 ∈ U
        · have hUge : a j0 ≤ U.sum a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj0U
          have hqle := boundary_outside_add ha hQ hj0Q
          have hdemX : demandC q a X ≤ q := min_le_left _ _
          omega
        · have hIuniv : ∀ u : Fin q, u ∈ I := by
            intro u
            have hedge : (j0, u) ∈ probe2A q a Q :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hj0Q⟩
            rcases hA (j0, u) hedge hj0X with hU | hI
            · exact False.elim (hj0U hU)
            · exact hI
          have hIeq : I = Finset.univ := by
            ext u
            exact ⟨fun _ => Finset.mem_univ _, fun _ => hIuniv u⟩
          have hIc : I.card = q := by rw [hIeq, Finset.card_univ, Fintype.card_fin]
          have hdemX : demandC q a X ≤ q := min_le_left _ _
          omega

theorem recovers_iff_copies {p m : Nat} (q : Nat) (hq : 0 < q) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (e z : Nat) (S : Fin m → Finset (Fin p)) :
    recoversC q a e z S ↔
      ∀ Q ∈ boundaryB p q a, 2 * e + z + 1 ≤ (cfilter (fun j => S j = Q) Finset.univ).card := by
  constructor
  · intro hrec Q hQ
    by_contra hlt
    push Not at hlt
    rcases hrec with ⟨dec, hdec⟩
    let JQ : Finset (Fin m) := cfilter (fun j => S j = Q) Finset.univ
    have hJQ_lt : JQ.card ≤ 2 * e + z := by dsimp only [JQ]; omega
    let A1 : Finset (Fin p × Fin q) := Finset.univ
    let A2 : Finset (Fin p × Fin q) := probe2A q a Q
    let F0 : Finset (Fin q × Fin q) := ∅
    let v1 : Fin m → Nat := fun j => valC a A1 F0 (S j)
    let v2 : Fin m → Nat := fun j => valC a A2 F0 (S j)
    have hv_eq_out : ∀ j : Fin m, j ∉ JQ → v1 j = v2 j := by
      intro j hj
      have hne : S j ≠ Q := fun heq => hj (mem_cfilter.mpr ⟨Finset.mem_univ _, heq⟩)
      dsimp only [v1, v2, A1, A2, F0]
      rw [probe1_val, probe2_val_ne_Q q hq a ha hQ hne]
    let eJ : JQ ≃ Fin JQ.card := JQ.equivFin
    let o : Fin m → Option Nat := fun j =>
      if hj : j ∈ JQ then
        let k := (eJ ⟨j, hj⟩).val
        if k < z then none
        else if k < z + e then some (v2 j)
        else some (v1 j)
      else some (v1 j)
    have hnone_le : (cfilter (fun j => o j = none) Finset.univ).card ≤ z := by
      let S0 := cfilter (fun j => o j = none) Finset.univ
      have hmem : ∀ j ∈ S0, ∃ hj : j ∈ JQ, (eJ ⟨j, hj⟩).val < z := by
        intro j hj
        have ho := (mem_cfilter.mp hj).2
        dsimp only [o] at ho
        by_cases h1 : j ∈ JQ
        · simp only [h1, ↓reduceDIte] at ho
          by_cases h2 : (eJ ⟨j, h1⟩).val < z
          · exact ⟨h1, h2⟩
          · simp only [h2, ↓reduceIte] at ho
            by_cases h3 : (eJ ⟨j, h1⟩).val < z + e
            · simp only [h3, ↓reduceIte] at ho; cases ho
            · simp only [h3, ↓reduceIte] at ho; cases ho
        · simp only [h1, ↓reduceDIte] at ho
          cases ho
      have hinj : ∀ j1 ∈ S0, ∀ j2 ∈ S0,
          (if h1 : j1 ∈ JQ then (eJ ⟨j1, h1⟩).val else 0) =
          (if h2 : j2 ∈ JQ then (eJ ⟨j2, h2⟩).val else 0) → j1 = j2 := by
        intro j1 hj1 j2 hj2 heq
        rcases hmem j1 hj1 with ⟨h1, _⟩
        rcases hmem j2 hj2 with ⟨h2, _⟩
        simp only [h1, h2, ↓reduceDIte] at heq
        have hfin : eJ ⟨j1, h1⟩ = eJ ⟨j2, h2⟩ := Fin.ext heq
        have hsub : (⟨j1, h1⟩ : JQ) = ⟨j2, h2⟩ := eJ.injective hfin
        exact congrArg Subtype.val hsub
      let g : Fin m → Nat := fun j => if h1 : j ∈ JQ then (eJ ⟨j, h1⟩).val else 0
      have hsub_rng : S0.image g ⊆ Finset.range z := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rcases hmem j hj with ⟨h1, hk⟩
        rw [Finset.mem_range]
        simp only [g, h1, ↓reduceDIte]
        exact hk
      have hcard_eq : (S0.image g).card = S0.card := Finset.card_image_of_injOn hinj
      calc S0.card = (S0.image g).card := hcard_eq.symm
        _ ≤ (Finset.range z).card := Finset.card_le_card hsub_rng
        _ = z := Finset.card_range z
    have hnoisy1 : noisyC e z v1 o := by
      refine ⟨hnone_le, ?_⟩
      let S1 := cfilter (fun j => o j ≠ none ∧ o j ≠ some (v1 j)) Finset.univ
      have hmem : ∀ j ∈ S1, ∃ hj : j ∈ JQ, z ≤ (eJ ⟨j, hj⟩).val ∧ (eJ ⟨j, hj⟩).val < z + e := by
        intro j hj
        have ho := (mem_cfilter.mp hj).2
        dsimp only [o] at ho
        split_ifs at ho with h1 h2 h3
        · exact False.elim (ho.1 rfl)
        · exact ⟨h1, by omega, h3⟩
        · exact False.elim (ho.2 rfl)
        · exact False.elim (ho.2 rfl)
      let g : Fin m → Nat := fun j => if h1 : j ∈ JQ then (eJ ⟨j, h1⟩).val - z else 0
      have hinj : Set.InjOn g S1 := by
        intro j1 hj1 j2 hj2 heq
        rcases hmem j1 hj1 with ⟨h1, hz1, _⟩
        rcases hmem j2 hj2 with ⟨h2, hz2, _⟩
        simp only [g, h1, h2, ↓reduceDIte] at heq
        have hval_eq : (eJ ⟨j1, h1⟩).val = (eJ ⟨j2, h2⟩).val := by omega
        exact congrArg Subtype.val (eJ.injective (Fin.ext hval_eq))
      have hsub_rng : S1.image g ⊆ Finset.range e := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rcases hmem j hj with ⟨h1, hz1, hze⟩
        rw [Finset.mem_range]
        simp only [g, h1, ↓reduceDIte]
        omega
      calc S1.card = (S1.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range e).card := Finset.card_le_card hsub_rng
        _ = e := Finset.card_range e
    have hnoisy2 : noisyC e z v2 o := by
      refine ⟨hnone_le, ?_⟩
      let S2 := cfilter (fun j => o j ≠ none ∧ o j ≠ some (v2 j)) Finset.univ
      have hmem : ∀ j ∈ S2, ∃ hj : j ∈ JQ, z + e ≤ (eJ ⟨j, hj⟩).val := by
        intro j hj
        have ho := (mem_cfilter.mp hj).2
        dsimp only [o] at ho
        split_ifs at ho with h1 h2 h3
        · exact False.elim (ho.1 rfl)
        · exact False.elim (ho.2 rfl)
        · exact ⟨h1, by omega⟩
        · rw [hv_eq_out j h1] at ho
          exact False.elim (ho.2 rfl)
      let g : Fin m → Nat := fun j => if h1 : j ∈ JQ then (eJ ⟨j, h1⟩).val - (z + e) else 0
      have hinj : Set.InjOn g S2 := by
        intro j1 hj1 j2 hj2 heq
        rcases hmem j1 hj1 with ⟨h1, hze1⟩
        rcases hmem j2 hj2 with ⟨h2, hze2⟩
        simp only [g, h1, h2, ↓reduceDIte] at heq
        have hval_eq : (eJ ⟨j1, h1⟩).val = (eJ ⟨j2, h2⟩).val := by omega
        exact congrArg Subtype.val (eJ.injective (Fin.ext hval_eq))
      have hsub_rng : S2.image g ⊆ Finset.range e := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rcases hmem j hj with ⟨h1, hze1⟩
        have hlt_n := (eJ ⟨j, h1⟩).isLt
        rw [Finset.mem_range]
        simp only [g, h1, ↓reduceDIte]
        omega
      calc S2.card = (S2.image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range e).card := Finset.card_le_card hsub_rng
        _ = e := Finset.card_range e
    have hsafe1 : safeAtC q a A1 F0 0 := by
      rw [safeAtC_iff_forall_X]
      intro X
      dsimp only [A1, F0]
      rw [probe1_val]
      omega
    have hnsafe2 : ¬ safeAtC q a A2 F0 0 := by
      rw [safeAtC_iff_forall_X]
      intro hall
      have h1 := hall Q
      dsimp only [A2, F0] at h1
      rw [probe2_val_at_Q q hq a ha hQ] at h1
      have hpos := boundary_demand_pos hq ha hQ
      omega
    have hdec1 := (hdec q A1 F0 v1 (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun j b => fitsC_iff_valC_le a A1 F0 (S j) b) o hnoisy1 0).mp hsafe1
    have hdec2 := (hdec q A2 F0 v2 (fun _ h => False.elim (Finset.notMem_empty _ h))
      (fun j b => fitsC_iff_valC_le a A2 F0 (S j) b) o hnoisy2 0).mpr hdec1
    exact hnsafe2 hdec2
  · intro hcopies
    let readQ : (Fin m → Option Nat) → Finset (Fin p) → Nat := fun o Q =>
      @dite Nat (∃ x : Nat, e + 1 ≤ (cfilter (fun j => S j = Q ∧ o j = some x) Finset.univ).card)
        (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)
    let dec : (Fin m → Option Nat) → Nat := fun o =>
      (boundaryB p q a).sup (fun Q => demandC q a Q - readQ o Q)
    refine ⟨dec, ?_⟩
    intro t A F v _ hfits o hnoisy r
    have hv_eq : ∀ j : Fin m, v j = valC a A F (S j) := by
      intro j
      apply le_antisymm
      · exact (hfits j (valC a A F (S j))).mp ((fitsC_iff_valC_le a A F (S j) _).mpr (le_refl _))
      · exact (fitsC_iff_valC_le a A F (S j) (v j)).mp ((hfits j (v j)).mpr (le_refl _))
    have hread : ∀ Q ∈ boundaryB p q a, readQ o Q = valC a A F Q := by
      intro Q hQ
      let wQ := valC a A F Q
      let JQ := cfilter (fun j => S j = Q) Finset.univ
      let E0 := cfilter (fun j => o j = none) Finset.univ
      let E1 := cfilter (fun j => o j ≠ none ∧ o j ≠ some (v j)) Finset.univ
      let GoodJ := cfilter (fun j => S j = Q ∧ o j = some wQ) Finset.univ
      have hsub : JQ ⊆ E0 ∪ E1 ∪ GoodJ := by
        intro j hj
        have hSj : S j = Q := (mem_cfilter.mp hj).2
        have hvj : v j = wQ := by rw [hv_eq j, hSj]
        by_cases hnone : o j = none
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_cfilter.mpr ⟨Finset.mem_univ _, hnone⟩))
        · by_cases hgood : o j = some wQ
          · exact Finset.mem_union_right _ (mem_cfilter.mpr ⟨Finset.mem_univ _, hSj, hgood⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_cfilter.mpr ⟨Finset.mem_univ _, hnone, by rwa [hvj]⟩))
      have hcard_le : JQ.card ≤ E0.card + E1.card + GoodJ.card := by
        calc JQ.card ≤ (E0 ∪ E1 ∪ GoodJ).card := Finset.card_le_card hsub
          _ ≤ (E0 ∪ E1).card + GoodJ.card := Finset.card_union_le _ _
          _ ≤ E0.card + E1.card + GoodJ.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      have hJQ_ge : 2 * e + z + 1 ≤ JQ.card := hcopies Q hQ
      have hE0_le : E0.card ≤ z := hnoisy.1
      have hE1_le : E1.card ≤ e := hnoisy.2
      have hGood_ge : e + 1 ≤ GoodJ.card := by omega
      have hex : ∃ x : Nat, e + 1 ≤ (cfilter (fun j => S j = Q ∧ o j = some x) Finset.univ).card :=
        ⟨wQ, hGood_ge⟩
      dsimp only [readQ]
      simp only [hex, ↓reduceDIte]
      by_contra hne
      let BadX := cfilter (fun j => S j = Q ∧ o j = some (Classical.choose hex)) Finset.univ
      have hx_ge : e + 1 ≤ BadX.card := Classical.choose_spec hex
      have hBadSub : BadX ⊆ E1 := by
        intro j hj
        have hjp := (mem_cfilter.mp hj).2
        have hvj : v j = wQ := by rw [hv_eq j, hjp.1]
        refine mem_cfilter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hjp.2]
          exact Option.some_ne_none _
        · rw [hjp.2, hvj]
          intro hsome
          exact hne (Option.some.inj hsome)
      have hBadLe : BadX.card ≤ e := le_trans (Finset.card_le_card hBadSub) hE1_le
      omega
    rw [safeAtC_iff_sup_le q hq]
    have hsup_eq : dec o = (boundaryB p q a).sup (fun Q => demandC q a Q - valC a A F Q) := by
      dsimp only [dec]
      exact Finset.sup_congr rfl (fun Q hQ => by rw [hread Q hQ])
    rw [hsup_eq]

theorem exists_recovers_iff {p m : Nat} (q : Nat) (hq : 0 < q) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (e z : Nat) :
    (∃ S : Fin m → Finset (Fin p), recoversC q a e z S) ↔
      (2 * e + z + 1) * (boundaryB p q a).card ≤ m := by
  let L := 2 * e + z + 1
  have hLpos : 0 < L := by omega
  constructor
  · rintro ⟨S, hrec⟩
    rw [recovers_iff_copies q hq a ha e z S] at hrec
    let J : Finset (Fin p) → Finset (Fin m) := fun Q => cfilter (fun j => S j = Q) Finset.univ
    have hdisj : Set.PairwiseDisjoint (boundaryB p q a : Set (Finset (Fin p))) J := by
      intro Q1 _ Q2 _ hne
      change Disjoint (J Q1) (J Q2)
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (mem_cfilter.mp hj1).2
      have h2 := (mem_cfilter.mp hj2).2
      exact hne (h1.symm.trans h2)
    have h1 : L * (boundaryB p q a).card = (boundaryB p q a).sum (fun _ => L) := by
      rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have h2 : (boundaryB p q a).sum (fun _ => L) ≤ (boundaryB p q a).sum (fun Q => (J Q).card) :=
      Finset.sum_le_sum (fun Q hQ => hrec Q hQ)
    have h3 : (boundaryB p q a).sum (fun Q => (J Q).card) = ((boundaryB p q a).biUnion J).card :=
      (Finset.card_biUnion hdisj).symm
    have h4 : ((boundaryB p q a).biUnion J).card ≤ m := by
      calc ((boundaryB p q a).biUnion J).card
          ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := by rw [Finset.card_univ, Fintype.card_fin]
    have hL : L * (boundaryB p q a).card ≤ m := by omega
    exact hL
  · intro hm
    let k := (boundaryB p q a).card
    let eB : Fin k ≃ boundaryB p q a := (boundaryB p q a).equivFin.symm
    let S : Fin m → Finset (Fin p) := fun j =>
      if h : j.val / L < k then (eB ⟨j.val / L, h⟩).val else ∅
    refine ⟨S, ?_⟩
    rw [recovers_iff_copies q hq a ha e z S]
    intro Q hQ
    let idx : Fin k := eB.symm ⟨Q, hQ⟩
    let f : Fin L → Fin m := fun r =>
      ⟨idx.val * L + r.val, by
        have h1 : idx.val + 1 ≤ k := idx.isLt
        have h2 : (idx.val + 1) * L ≤ k * L := Nat.mul_le_mul_right L h1
        have h3 : (idx.val + 1) * L = idx.val * L + L := by rw [Nat.add_mul, one_mul]
        have h4 : k * L = L * k := Nat.mul_comm k L
        have h5 := r.isLt
        have h6 : L * k ≤ m := hm
        omega⟩
    have hf_inj : Function.Injective f := by
      intro r1 r2 hr
      have hval : idx.val * L + r1.val = idx.val * L + r2.val := congrArg Fin.val hr
      exact Fin.ext (by omega)
    have hsub : (Finset.univ : Finset (Fin L)).image f ⊆ cfilter (fun j => S j = Q) Finset.univ := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
      refine mem_cfilter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [S, f]
      have hdiv : (idx.val * L + r.val) / L = idx.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hLpos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hlt : (idx.val * L + r.val) / L < k := by rw [hdiv]; exact idx.isLt
      rw [dif_pos hlt]
      have hfin : (⟨(idx.val * L + r.val) / L, hlt⟩ : Fin k) = idx := Fin.ext hdiv
      rw [hfin]
      exact congrArg Subtype.val (eB.apply_symm_apply ⟨Q, hQ⟩)
    calc L = (Finset.univ : Finset (Fin L)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ = ((Finset.univ : Finset (Fin L)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (cfilter (fun j => S j = Q) Finset.univ).card := Finset.card_le_card hsub

theorem boundary_no_three_chain {p : Nat} (q : Nat) (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    {X Y Z : Finset (Fin p)} (hX : X ∈ boundaryB p q a) (hY : Y ∈ boundaryB p q a)
    (hZ : Z ∈ boundaryB p q a) (hXY : X ⊂ Y) (hYZ : Y ⊂ Z) : False := by
  rw [boundaryB, mem_cfilter] at hX hY hZ
  have hsum_lt : ∀ {U V : Finset (Fin p)}, U ⊂ V → U.sum a < V.sum a := by
    intro U V hUV
    rcases Finset.exists_of_ssubset hUV with ⟨i, hiV, hiU⟩
    have hsub : U ⊆ V.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun heq => hiU (heq ▸ hj), hUV.1 hj⟩
    have h1 : U.sum a ≤ (V.erase i).sum a := Finset.sum_le_sum_of_subset (f := a) hsub
    have h2 : (V.erase i).sum a + a i = V.sum a := Finset.sum_erase_add V a hiV
    have h3 := ha i
    omega
  have hXY_sum : X.sum a < Y.sum a := hsum_lt hXY
  have hYZ_sum : Y.sum a < Z.sum a := hsum_lt hYZ
  by_cases hYq : Y.sum a ≤ q
  · have hXq : X.sum a < q := by omega
    rcases hX.2.2 with ⟨_, hXmax⟩ | ⟨hXge, _⟩
    · rcases Finset.exists_of_ssubset hXY with ⟨i, hiY, hiX⟩
      have hlt := hXmax i hiX
      have hsub : insert i X ⊆ Y := Finset.insert_subset_iff.mpr ⟨hiY, hXY.1⟩
      have hle : (insert i X).sum a ≤ Y.sum a := Finset.sum_le_sum_of_subset (f := a) hsub
      have hins : (insert i X).sum a = a i + X.sum a := Finset.sum_insert hiX
      omega
    · omega
  · have hZq : q < Z.sum a := by omega
    rcases hZ.2.2 with ⟨hZle, _⟩ | ⟨_, hZmin⟩
    · omega
    · rcases Finset.exists_of_ssubset hYZ with ⟨i, hiZ, hiY⟩
      have hlt := hZmin i hiZ
      have hsub : Y ⊆ Z.erase i := fun j hj => Finset.mem_erase.mpr ⟨fun heq => hiY (heq ▸ hj), hYZ.1 hj⟩
      have hle : Y.sum a ≤ (Z.erase i).sum a := Finset.sum_le_sum_of_subset (f := a) hsub
      omega

def lymSum {p : Nat} (F : Finset (Finset (Fin p))) (s : Finset (Fin p)) : Nat :=
  (F.filter (fun X => X ⊆ s)).sum (fun X => X.card.factorial * (s.card - X.card).factorial)

theorem lymSum_step {p : Nat} (F : Finset (Finset (Fin p))) (s : Finset (Fin p))
    (hs : s ∉ F) (hne : s.Nonempty) :
    lymSum F s = s.sum (fun i => lymSum F (s.erase i)) := by
  dsimp only [lymSum]
  have h1 : s.sum (fun i => (F.filter (fun X => X ⊆ s.erase i)).sum
      (fun X => X.card.factorial * ((s.erase i).card - X.card).factorial)) =
      s.sum (fun i => (F.filter (fun X => X ⊆ s)).sum
      (fun X => if i ∉ X then X.card.factorial * (s.card - 1 - X.card).factorial else 0)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.card_erase_of_mem hi, ← Finset.sum_filter]
    congr 1
    ext X
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hXF, hsub⟩
      refine ⟨⟨hXF, Finset.Subset.trans hsub (Finset.erase_subset i s)⟩, ?_⟩
      intro hiX
      exact (Finset.mem_erase.mp (hsub hiX)).1 rfl
    · rintro ⟨⟨hXF, hsub⟩, hiX⟩
      refine ⟨hXF, fun j hj => Finset.mem_erase.mpr ⟨fun heq => hiX (heq ▸ hj), hsub hj⟩⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun X hX => ?_)
  have hXF : X ∈ F := (Finset.mem_filter.mp hX).1
  have hXs : X ⊆ s := (Finset.mem_filter.mp hX).2
  have hneX : X ≠ s := fun heq => hs (heq ▸ hXF)
  have hlt : X.card < s.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hXs, hneX⟩)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hflt : (s.filter (fun i => i ∉ X)) = s \ X := by
    ext i
    simp [Finset.mem_filter, Finset.mem_sdiff]
  rw [hflt, Finset.card_sdiff, Finset.inter_eq_left.mpr hXs]
  have hfac : (s.card - X.card) * (s.card - 1 - X.card).factorial = (s.card - X.card).factorial := by
    have hsub_eq : s.card - 1 - X.card = (s.card - X.card) - 1 := by omega
    rw [hsub_eq]
    exact Nat.mul_factorial_pred (by omega)
  symm
  calc (s.card - X.card) * (X.card.factorial * (s.card - 1 - X.card).factorial)
      = X.card.factorial * ((s.card - X.card) * (s.card - 1 - X.card).factorial) := by ring
    _ = X.card.factorial * (s.card - X.card).factorial := by rw [hfac]

theorem lym_one_chain {p : Nat} :
    ∀ (k : Nat) (s : Finset (Fin p)), s.card = k →
      ∀ (F : Finset (Finset (Fin p))),
        (∀ X ∈ F, ∀ Y ∈ F, X ⊂ Y → ¬ Y ⊆ s) →
        lymSum F s ≤ s.card.factorial := by
  intro k
  induction k with
  | zero =>
    intro s hs F _
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    subst hempty
    by_cases h0 : (∅ : Finset (Fin p)) ∈ F
    · have hflt : F.filter (fun X => X ⊆ ∅) = {∅} := by
        ext X
        simp only [Finset.mem_filter, Finset.subset_empty, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h0, rfl⟩⟩
      rw [lymSum, hflt]
      simp
    · have hflt : F.filter (fun X => X ⊆ ∅) = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨hXF, rfl⟩
        exact h0 hXF
      rw [lymSum, hflt]
      simp
  | succ k ih =>
    intro s hs F hno2
    by_cases hsF : s ∈ F
    · have hflt : F.filter (fun X => X ⊆ s) = {s} := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hXF, hXs⟩
          by_contra hne
          exact hno2 X hXF s hsF (ssubset_iff_subset_ne.mpr ⟨hXs, hne⟩) (subset_refl s)
        · intro h
          rw [h]
          exact ⟨hsF, subset_refl s⟩
      simp [lymSum, hflt]
    · have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      rw [lymSum_step F s hsF hne]
      have hle : s.sum (fun i => lymSum F (s.erase i)) ≤ s.sum (fun _ => k.factorial) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hcard : (s.erase i).card = k := by
          rw [Finset.card_erase_of_mem hi, hs]
          omega
        have hstep := ih (s.erase i) hcard F (fun X hX Y hY hXY hYsub =>
          hno2 X hX Y hY hXY (Finset.Subset.trans hYsub (Finset.erase_subset i s)))
        rw [hcard] at hstep
        exact hstep
      rw [Finset.sum_const, smul_eq_mul, hs] at hle
      rw [hs, Nat.factorial_succ]
      exact hle

theorem lym_two_chain {p : Nat} :
    ∀ (k : Nat) (s : Finset (Fin p)), s.card = k →
      ∀ (F : Finset (Finset (Fin p))),
        (∀ X ∈ F, ∀ Y ∈ F, ∀ Z ∈ F, X ⊂ Y → Y ⊂ Z → ¬ Z ⊆ s) →
        lymSum F s ≤ 2 * s.card.factorial := by
  intro k
  induction k with
  | zero =>
    intro s hs F _
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    subst hempty
    by_cases h0 : (∅ : Finset (Fin p)) ∈ F
    · have hflt : F.filter (fun X => X ⊆ ∅) = {∅} := by
        ext X
        simp only [Finset.mem_filter, Finset.subset_empty, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h0, rfl⟩⟩
      rw [lymSum, hflt]
      simp
    · have hflt : F.filter (fun X => X ⊆ ∅) = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨hXF, rfl⟩
        exact h0 hXF
      rw [lymSum, hflt]
      simp
  | succ k ih =>
    intro s hs F hno3
    by_cases hsF : s ∈ F
    · have hno2 : ∀ X ∈ F.erase s, ∀ Y ∈ F.erase s, X ⊂ Y → ¬ Y ⊆ s := by
        intro X hX Y hY hXY hYs
        have hXF := (Finset.mem_erase.mp hX).2
        have hYF := (Finset.mem_erase.mp hY).2
        have hYne := (Finset.mem_erase.mp hY).1
        exact hno3 X hXF Y hYF s hsF hXY (ssubset_iff_subset_ne.mpr ⟨hYs, hYne⟩) (subset_refl s)
      have h1 := lym_one_chain (k + 1) s hs (F.erase s) hno2
      have hsplit : lymSum F s = s.card.factorial + lymSum (F.erase s) s := by
        dsimp only [lymSum]
        have hs_in : s ∈ F.filter (fun X => X ⊆ s) := Finset.mem_filter.mpr ⟨hsF, subset_refl s⟩
        rw [← Finset.add_sum_erase _ _ hs_in]
        have hself : s.card.factorial * (s.card - s.card).factorial = s.card.factorial := by simp
        rw [hself]
        congr 1
        congr 1
        ext X
        simp only [Finset.mem_erase, Finset.mem_filter]
        tauto
      omega
    · have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      rw [lymSum_step F s hsF hne]
      have hle : s.sum (fun i => lymSum F (s.erase i)) ≤ s.sum (fun _ => 2 * k.factorial) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hcard : (s.erase i).card = k := by
          rw [Finset.card_erase_of_mem hi, hs]
          omega
        have hstep := ih (s.erase i) hcard F (fun X hX Y hY Z hZ hXY hYZ hZsub =>
          hno3 X hX Y hY Z hZ hXY hYZ (Finset.Subset.trans hZsub (Finset.erase_subset i s)))
        rw [hcard] at hstep
        exact hstep
      rw [Finset.sum_const, smul_eq_mul, hs] at hle
      rw [hs, Nat.factorial_succ]
      calc s.sum (fun i => lymSum F (s.erase i)) ≤ (k + 1) * (2 * k.factorial) := hle
        _ = 2 * ((k + 1) * k.factorial) := by ring

theorem choose_succ_le_of_ge_half (p j : Nat) (hj : p / 2 + 1 ≤ j) :
    Nat.choose p (j + 1) ≤ Nat.choose p j := by
  have hmul : Nat.choose p (j + 1) * (j + 1) = Nat.choose p j * (p - j) :=
    Nat.choose_succ_right_eq p j
  have hle : p - j ≤ j + 1 := by omega
  have h1 : Nat.choose p (j + 1) * (j + 1) ≤ Nat.choose p j * (j + 1) := by
    rw [hmul]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

theorem choose_le_second_middle (p k : Nat) (hp : 2 ≤ p) (hk : k ≤ p) (hne : k ≠ p / 2) :
    Nat.choose p k ≤ Nat.choose p (p / 2 + 1) := by
  have htail : ∀ d : Nat, Nat.choose p (p / 2 + 1 + d) ≤ Nat.choose p (p / 2 + 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := choose_succ_le_of_ge_half p (p / 2 + 1 + d) (by omega)
      have hidx : p / 2 + 1 + (d + 1) = (p / 2 + 1 + d) + 1 := by omega
      rw [hidx]
      exact le_trans hstep ih
  by_cases hgt : p / 2 + 1 ≤ k
  · have hkeq : k = p / 2 + 1 + (k - (p / 2 + 1)) := by omega
    rw [hkeq]
    exact htail (k - (p / 2 + 1))
  · have hk_lt : k < p / 2 := by omega
    rw [← Nat.choose_symm hk]
    have hge : p / 2 + 1 ≤ p - k := by omega
    have hkeq : p - k = p / 2 + 1 + (p - k - (p / 2 + 1)) := by omega
    rw [hkeq]
    exact htail (p - k - (p / 2 + 1))

theorem choose_second_le_first (p : Nat) :
    Nat.choose p (p / 2 + 1) ≤ Nat.choose p (p / 2) := by
  have hmul : Nat.choose p (p / 2 + 1) * (p / 2 + 1) = Nat.choose p (p / 2) * (p - p / 2) :=
    Nat.choose_succ_right_eq p (p / 2)
  have hle : p - p / 2 ≤ p / 2 + 1 := by omega
  have h1 : Nat.choose p (p / 2 + 1) * (p / 2 + 1) ≤ Nat.choose p (p / 2) * (p / 2 + 1) := by
    rw [hmul]
    exact Nat.mul_le_mul_left _ hle
  exact Nat.le_of_mul_le_mul_right h1 (by omega)

theorem boundary_card_bound {p : Nat} (hp : 2 ≤ p) (q : Nat) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) :
    (boundaryB p q a).card ≤ Nat.choose p (p / 2) + Nat.choose p (p / 2 + 1) := by
  let B := boundaryB p q a
  let r := p / 2
  let m1 := Nat.choose p r
  let m2 := Nat.choose p (r + 1)
  have hm2_le_m1 : m2 ≤ m1 := choose_second_le_first p
  have hm1_pos : 0 < m1 := Nat.choose_pos (by omega)
  have hfac_pos : 0 < p.factorial := Nat.factorial_pos p
  have hlym : B.sum (fun X => X.card.factorial * (p - X.card).factorial) ≤ 2 * p.factorial := by
    have h1 := lym_two_chain p (Finset.univ : Finset (Fin p))
      (by rw [Finset.card_univ, Fintype.card_fin]) B
      (fun X hX Y hY Z hZ hXY hYZ _ => boundary_no_three_chain q a ha hX hY hZ hXY hYZ)
    have hflt : B.filter (fun X => X ⊆ Finset.univ) = B := by
      ext X
      simp
    simp only [lymSum, hflt, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  let Br := B.filter (fun X => X.card = r)
  let Bo := B.filter (fun X => X.card ≠ r)
  have hcard_split : B.card = Br.card + Bo.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := B) (p := fun X => X.card = r)
    exact h1.symm
  have hBr_le : Br.card ≤ m1 := by
    have hsub : Br ⊆ (Finset.univ : Finset (Fin p)).powersetCard r := by
      intro X hX
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hX).2⟩
    calc Br.card ≤ ((Finset.univ : Finset (Fin p)).powersetCard r).card := Finset.card_le_card hsub
      _ = Nat.choose p r := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum_split : B.sum (fun X => X.card.factorial * (p - X.card).factorial) =
      Br.sum (fun X => X.card.factorial * (p - X.card).factorial) +
      Bo.sum (fun X => X.card.factorial * (p - X.card).factorial) := by
    rw [← Finset.sum_filter_add_sum_filter_not B (fun X => X.card = r)]
  have hBr_mul : m1 * m2 * Br.sum (fun X => X.card.factorial * (p - X.card).factorial) =
      Br.card * m2 * p.factorial := by
    rw [Finset.mul_sum]
    have hterm : ∀ X ∈ Br, m1 * m2 * (X.card.factorial * (p - X.card).factorial) = m2 * p.factorial := by
      intro X hX
      have hXr : X.card = r := (Finset.mem_filter.mp hX).2
      rw [hXr]
      have hch : m1 * r.factorial * (p - r).factorial = p.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      calc m1 * m2 * (r.factorial * (p - r).factorial)
          = m2 * (m1 * r.factorial * (p - r).factorial) := by ring
        _ = m2 * p.factorial := by rw [hch]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    ring
  have hBo_mul : Bo.card * m1 * p.factorial ≤
      m1 * m2 * Bo.sum (fun X => X.card.factorial * (p - X.card).factorial) := by
    rw [Finset.mul_sum]
    have hconst : Bo.card * m1 * p.factorial = Bo.sum (fun _ => m1 * p.factorial) := by
      rw [Finset.sum_const, smul_eq_mul]
      ring
    rw [hconst]
    refine Finset.sum_le_sum (fun X hX => ?_)
    have hXne : X.card ≠ r := (Finset.mem_filter.mp hX).2
    have hXle : X.card ≤ p := by
      calc X.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = p := by rw [Finset.card_univ, Fintype.card_fin]
    have hch_le : Nat.choose p X.card ≤ m2 := choose_le_second_middle p X.card hp hXle hXne
    have hch : Nat.choose p X.card * X.card.factorial * (p - X.card).factorial = p.factorial :=
      Nat.choose_mul_factorial_mul_factorial hXle
    calc m1 * p.factorial
        = m1 * (Nat.choose p X.card * X.card.factorial * (p - X.card).factorial) := by rw [hch]
      _ = m1 * Nat.choose p X.card * (X.card.factorial * (p - X.card).factorial) := by ring
      _ ≤ m1 * m2 * (X.card.factorial * (p - X.card).factorial) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch_le)
  have hcombined : (Br.card * m2 + Bo.card * m1) * p.factorial ≤ (2 * m1 * m2) * p.factorial := by
    calc (Br.card * m2 + Bo.card * m1) * p.factorial
        = Br.card * m2 * p.factorial + Bo.card * m1 * p.factorial := by ring
      _ ≤ m1 * m2 * Br.sum (fun X => X.card.factorial * (p - X.card).factorial) +
          m1 * m2 * Bo.sum (fun X => X.card.factorial * (p - X.card).factorial) := by omega
      _ = m1 * m2 * B.sum (fun X => X.card.factorial * (p - X.card).factorial) := by
          rw [hsum_split, Nat.mul_add]
      _ ≤ m1 * m2 * (2 * p.factorial) := Nat.mul_le_mul_left _ hlym
      _ = (2 * m1 * m2) * p.factorial := by ring
  have hineq : Br.card * m2 + Bo.card * m1 ≤ 2 * m1 * m2 :=
    Nat.le_of_mul_le_mul_right hcombined hfac_pos
  have hstep : (Br.card + Bo.card) * m1 ≤ (m1 + m2) * m1 := by
    have hcross : Br.card * m1 + m1 * m2 ≤ m1 * m1 + Br.card * m2 := by
      zify [hBr_le, hm2_le_m1]
      nlinarith
    nlinarith
  have hfinal : Br.card + Bo.card ≤ m1 + m2 := Nat.le_of_mul_le_mul_right hstep hm1_pos
  exact hcard_split.symm ▸ hfinal

theorem boundary_exact_two {p : Nat} (hp : 2 ≤ p) (q : Nat) (a : Fin p → Nat)
    (ha2 : ∀ i, a i = 2) (hq : q = 2 * (p / 2) + 1) :
    boundaryB p q a =
      (Finset.univ : Finset (Fin p)).powersetCard (p / 2) ∪
      (Finset.univ : Finset (Fin p)).powersetCard (p / 2 + 1) ∧
    (boundaryB p q a).card = Nat.choose p (p / 2) + Nat.choose p (p / 2 + 1) := by
  have hsum : ∀ X : Finset (Fin p), X.sum a = 2 * X.card := by
    intro X
    rw [Finset.sum_congr rfl (fun i _ => ha2 i), Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have heq : boundaryB p q a =
      (Finset.univ : Finset (Fin p)).powersetCard (p / 2) ∪
      (Finset.univ : Finset (Fin p)).powersetCard (p / 2 + 1) := by
    ext X
    rw [boundaryB, mem_cfilter, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
    simp only [Finset.mem_univ, true_and, Finset.subset_univ]
    constructor
    · rintro ⟨hXne, ⟨hle, hmax⟩ | ⟨hge, hmin⟩⟩
      · left
        rw [hsum X, hq] at hle
        have hlt_p : X.card < p := by omega
        have hex_out : ∃ i : Fin p, i ∉ X := by
          by_contra hall
          push Not at hall
          have hXuniv : X = Finset.univ := by
            ext i
            exact ⟨fun _ => Finset.mem_univ _, fun _ => hall i⟩
          rw [hXuniv, Finset.card_univ, Fintype.card_fin] at hlt_p
          omega
        rcases hex_out with ⟨i, hi⟩
        have hgt := hmax i hi
        rw [hsum X, ha2 i, hq] at hgt
        omega
      · right
        rcases hXne with ⟨i, hi⟩
        have hlt := hmin i hi
        rw [hsum (X.erase i), Finset.card_erase_of_mem hi, hq] at hlt
        rw [hsum X, hq] at hge
        have hpos : 0 < X.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
    · rintro (hc | hc)
      · refine ⟨Finset.card_pos.mp (by omega), Or.inl ⟨?_, ?_⟩⟩
        · rw [hsum X, hc, hq]; omega
        · intro i _
          rw [hsum X, hc, ha2 i, hq]; omega
      · refine ⟨Finset.card_pos.mp (by omega), Or.inr ⟨?_, ?_⟩⟩
        · rw [hsum X, hc, hq]; omega
        · intro i hi
          rw [hsum (X.erase i), Finset.card_erase_of_mem hi, hc, hq]; omega
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_union_of_disjoint]
  · rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]
    intro X h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    omega

theorem main_core (p q : Nat) (hq : 0 < q) (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (e z : Nat) :
    (∀ (m : Nat) (S : Fin m → Finset (Fin p)),
      recoversC q a e z S ↔
        ∀ Q ∈ boundaryB p q a, 2 * e + z + 1 ≤ (cfilter (fun j => S j = Q) Finset.univ).card) ∧
    (∀ m : Nat, (∃ S : Fin m → Finset (Fin p), recoversC q a e z S) ↔
      (2 * e + z + 1) * (boundaryB p q a).card ≤ m) ∧
    (2 ≤ p →
      (boundaryB p q a).card ≤ Nat.choose p (p / 2) + Nat.choose p (p / 2 + 1) ∧
      ((∀ i, a i = 2) → q = 2 * (p / 2) + 1 →
        boundaryB p q a =
          (Finset.univ : Finset (Fin p)).powersetCard (p / 2) ∪
          (Finset.univ : Finset (Fin p)).powersetCard (p / 2 + 1) ∧
        (boundaryB p q a).card = Nat.choose p (p / 2) + Nat.choose p (p / 2 + 1))) := by
  refine ⟨fun m S => recovers_iff_copies q hq a ha e z S,
    fun m => exists_recovers_iff q hq a ha e z, ?_⟩
  intro hp
  exact ⟨boundary_card_bound hp q a ha, fun ha2 hq2 => boundary_exact_two hp q a ha2 hq2⟩

theorem main :
    letI : ∀ a : Prop, Decidable a := Classical.propDecidable
    let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
      ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    ∀ (p q : Nat), 0 < q →
    let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
        (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
      ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
    let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
        (w : Fin n → Nat) (b : Nat) =>
      (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
      (∃ C, hit G C ∧ C.sum w+q ≤ b)
    let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
        (w : Fin n → Nat) (a : Fin p → Nat) =>
      (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
    let maskRead := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
        (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
      ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
        (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
        C.sum a + L.sum a + I.card ≤ b
    ∀ (a : Fin p → Nat), (∀ i, 0 < a i) → q ≤ ∑ i, a i →
    let demand := fun (X : Finset (Fin p)) => min q (X.sum a)
    let B := (Finset.univ : Finset (Finset (Fin p))).filter (fun X =>
      X.Nonempty ∧ ((X.sum a ≤ q ∧ ∀ i : Fin p, i ∉ X → q < X.sum a+a i) ∨
      (q ≤ X.sum a ∧ ∀ i ∈ X, (X.erase i).sum a < q)))
    let fits := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
        (X : Finset (Fin p)) (b : Nat) =>
      maskRead a X A F ((Finset.univ \ X).sum a+b)
    let safeAt := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
      ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
        eligible G s w a → ∀ b, joined G s w A F b → ideal G s w (b+r)
    ∀ e z : Nat,
    let L := 2*e+z+1
    let noisy := fun {m : Nat} (v : Fin m → Nat) (o : Fin m → Option Nat) =>
      (Finset.univ.filter (fun j => o j=none)).card ≤ z ∧
      (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e
    let recovers := fun {m : Nat} (S : Fin m → Finset (Fin p)) =>
      ∃ dec : (Fin m → Option Nat) → Nat,
        ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (v : Fin m → Nat),
          (∀ f ∈ F, f.1 < f.2) →
          (∀ (j : Fin m) (b : Nat), fits A F (S j) b ↔ v j ≤ b) →
          ∀ o, noisy v o → ∀ r : Nat, safeAt A F r ↔ dec o ≤ r
    (∀ (m : Nat) (S : Fin m → Finset (Fin p)),
      recovers S ↔ ∀ Q ∈ B, L ≤ (Finset.univ.filter (fun j => S j=Q)).card) ∧
    (∀ m : Nat, (∃ S : Fin m → Finset (Fin p), recovers S) ↔ L*B.card ≤ m) ∧
    (2 ≤ p →
      B.card ≤ Nat.choose p (p/2) + Nat.choose p (p/2+1) ∧
      ((∀ i, a i=2) → q=2*(p/2)+1 →
        B = (Finset.univ : Finset (Fin p)).powersetCard (p/2) ∪
            (Finset.univ : Finset (Fin p)).powersetCard (p/2+1) ∧
        B.card = Nat.choose p (p/2)+Nat.choose p (p/2+1))) := by
  dsimp only
  intro p q hq a ha _ e z
  have h := main_core p q hq a ha e z
  unfold recoversC boundaryB fitsC maskReadC noisyC safeAtC eligibleC joinedC idealC hitC cfilter at h
  convert h using 40

end PEqualNP.Outside.L_lib_1652_aux

theorem PEqualNP.Outside.L_lib_1652 :
letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) =>
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w+q ≤ b)
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
let maskRead := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b
∀ (a : Fin p → Nat), (∀ i, 0 < a i) → q ≤ ∑ i, a i →
let demand := fun (X : Finset (Fin p)) => min q (X.sum a)
let B := (Finset.univ : Finset (Finset (Fin p))).filter (fun X =>
  X.Nonempty ∧ ((X.sum a ≤ q ∧ ∀ i : Fin p, i ∉ X → q < X.sum a+a i) ∨
  (q ≤ X.sum a ∧ ∀ i ∈ X, (X.erase i).sum a < q)))
let fits := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) =>
  maskRead a X A F ((Finset.univ \ X).sum a+b)
let safeAt := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    eligible G s w a → ∀ b, joined G s w A F b → ideal G s w (b+r)
∀ e z : Nat,
let L := 2*e+z+1
let noisy := fun {m : Nat} (v : Fin m → Nat) (o : Fin m → Option Nat) =>
  (Finset.univ.filter (fun j => o j=none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e
let recovers := fun {m : Nat} (S : Fin m → Finset (Fin p)) =>
  ∃ dec : (Fin m → Option Nat) → Nat,
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (v : Fin m → Nat),
      (∀ f ∈ F, f.1 < f.2) →
      (∀ (j : Fin m) (b : Nat), fits A F (S j) b ↔ v j ≤ b) →
      ∀ o, noisy v o → ∀ r : Nat, safeAt A F r ↔ dec o ≤ r
(∀ (m : Nat) (S : Fin m → Finset (Fin p)),
  recovers S ↔ ∀ Q ∈ B, L ≤ (Finset.univ.filter (fun j => S j=Q)).card) ∧
(∀ m : Nat, (∃ S : Fin m → Finset (Fin p), recovers S) ↔ L*B.card ≤ m) ∧
(2 ≤ p →
  B.card ≤ Nat.choose p (p/2) + Nat.choose p (p/2+1) ∧
  ((∀ i, a i=2) → q=2*(p/2)+1 →
    B = (Finset.univ : Finset (Fin p)).powersetCard (p/2) ∪
        (Finset.univ : Finset (Fin p)).powersetCard (p/2+1) ∧
    B.card = Nat.choose p (p/2)+Nat.choose p (p/2+1))) := by
  exact PEqualNP.Outside.L_lib_1652_aux.main
