import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1629

abbrev V (p q : Nat) (m : Fin p → Nat) := (Fin p ⊕ Fin p) ⊕ (Fin q × (Σ i : Fin p, Fin (m i)))

def R {p q : Nat} {m : Fin p → Nat} : V p q m → V p q m → Prop
  | Sum.inl (Sum.inl i), Sum.inl (Sum.inr j) => i = j
  | Sum.inl (Sum.inr i), Sum.inr x => x.2.1 = i
  | Sum.inr x, Sum.inr y => (x.1 = y.1 ∨ x.2 = y.2) ∧ x ≠ y
  | _, _ => False

def wt {p q : Nat} {m : Fin p → Nat} (a : Fin p → Nat) : V p q m → Nat
  | Sum.inl (Sum.inl i) => a i
  | Sum.inl (Sum.inr i) => a i
  | Sum.inr _ => 1

def cov {p q : Nat} {m : Fin p → Nat} (X : Finset (Fin p))
    (K : Finset (Fin q × (Σ i : Fin p, Fin (m i)))) : V p q m → Prop
  | Sum.inl (Sum.inl i) => i ∉ X
  | Sum.inl (Sum.inr i) => i ∈ X
  | Sum.inr x => x ∉ K

theorem minsum {p : Nat} (q : Nat) (a : Fin p → Nat) (X : Finset (Fin p)) :
    min q (X.sum a) ≤ X.sum (fun i => min q (a i)) := by
  by_cases h : ∃ i ∈ X, q ≤ a i
  · obtain ⟨i, hi, hq⟩ := h
    have := Finset.single_le_sum (f := fun i => min q (a i)) (fun _ _ => Nat.zero_le _) hi
    simp only [min_eq_left hq] at this
    exact le_trans (min_le_left _ _) this
  · push Not at h
    calc min q (X.sum a) ≤ X.sum a := min_le_right _ _
      _ = _ := Finset.sum_congr rfl (fun i hi => (min_eq_right (h i hi).le).symm)

theorem build (p q : Nat) (a : Fin p → Nat) (m : Fin p → Nat) (hm : ∀ i, m i ≤ a i)
    (hmX : ∀ X : Finset (Fin p), min q (X.sum a) ≤ X.sum m) :
    ∃ (G : Finset (Fin (2*p+q*∑ i, m i) × Fin (2*p+q*∑ i, m i)))
      (s : Fin p → Fin (2*p+q*∑ i, m i)) (w : Fin (2*p+q*∑ i, m i) → Nat),
      ((∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = a i) ∧
      ((∀ i, a i = 1) → ∀ v, w v = 1) ∧
      ∀ (X : Finset (Fin p)) (b : Nat),
        (∃ C : Finset (Fin (2*p+q*∑ i, m i)), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ i, s i ∉ C ↔ i ∈ X) ∧ C.sum w ≤ b) ↔
          (∑ i, a i) + q*(∑ i, m i) ≤ b + min q (X.sum a) := by
  classical
  have hcard : Fintype.card (V p q m) = 2*p+q*∑ i, m i := by
    simp [V, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]; ring
  have hcc : Fintype.card (Fin q × (Σ i : Fin p, Fin (m i))) = q*∑ i, m i := by
    simp [Fintype.card_prod, Fintype.card_sigma]
  obtain ⟨e⟩ : Nonempty (V p q m ≃ Fin (2*p+q*∑ i, m i)) := ⟨Fintype.equivFinOfCardEq hcard⟩
  have hne : ∀ x y : V p q m, R x y → x ≠ y := by
    rintro ((i|i)|x) _ h rfl <;> simp [R] at h
  let E : Finset (V p q m × V p q m) := Finset.univ.filter (fun xy => R xy.1 xy.2)
  let G := E.image (fun xy => if e xy.1 < e xy.2 then (e xy.1, e xy.2) else (e xy.2, e xy.1))
  have hG : ∀ C : Finset (Fin (2*p+q*∑ i, m i)), (∀ f ∈ G, f.1 ∈ C ∨ f.2 ∈ C) ↔ ∀ x y, R x y → e x ∈ C ∨ e y ∈ C := by
    intro C
    simp only [G, E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h x y hxy
      have := h _ ⟨(x, y), hxy, rfl⟩
      split_ifs at this
      · exact this
      · exact this.symm
    · rintro h f ⟨⟨x, y⟩, hxy, rfl⟩
      have := h x y hxy
      split_ifs
      · exact this
      · exact this.symm
  have hcost : ∀ C : Finset (Fin (2*p+q*∑ i, m i)), C.sum (fun v => wt a (e.symm v)) =
      (Finset.univ.filter fun i => e (Sum.inl (Sum.inl i)) ∈ C).sum a +
      (Finset.univ.filter fun i => e (Sum.inl (Sum.inr i)) ∈ C).sum a +
      (Finset.univ.filter fun x => e (Sum.inr x) ∈ C).card := by
    intro C
    calc C.sum (fun v => wt a (e.symm v)) = ∑ v, if v ∈ C then wt a (e.symm v) else 0 :=
          (Fintype.sum_ite_mem C _).symm
      _ = ∑ x, if e x ∈ C then wt a (e.symm (e x)) else 0 :=
          (Equiv.sum_comp e (fun v => if v ∈ C then wt a (e.symm v) else 0)).symm
      _ = _ := by
          simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, wt]
          rw [Finset.sum_filter, Finset.sum_filter, Finset.card_filter]
  refine ⟨G, fun i => e (Sum.inl (Sum.inl i)), fun v => wt a (e.symm v), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [G, E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro f ⟨⟨x, y⟩, hxy, rfl⟩
    have : e x ≠ e y := fun h => hne x y hxy (e.injective h)
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm this)
  · intro i j h
    simpa using e.injective h
  · intro i
    simp [wt]
  · intro h v
    obtain ⟨x, rfl⟩ := e.surjective v
    rcases x with (i|i)|x <;> simp [wt, h]
  · intro X b
    simp only [hG, hcost]
    constructor
    · rintro ⟨C, hC, hX, hb⟩
      have hT : (Finset.univ.filter fun i => e (Sum.inl (Sum.inl i)) ∈ C) = Finset.univ \ X := by
        ext i
        have := hX i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        tauto
      have hTX : (Finset.univ \ X).sum a + X.sum a = ∑ i, a i := Finset.sum_sdiff (Finset.subset_univ X)
      have hXY : X ⊆ Finset.univ.filter fun i => e (Sum.inl (Sum.inr i)) ∈ C := by
        intro i hi
        have := hC _ _ (show R (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr i)) from rfl)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact this.resolve_left (fun h => (hX i).2 hi h)
      have hXYs : X.sum a ≤ (Finset.univ.filter fun i => e (Sum.inl (Sum.inr i)) ∈ C).sum a :=
        Finset.sum_le_sum_of_subset hXY
      have hcells := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x : Fin q × (Σ i : Fin p, Fin (m i)) => e (Sum.inr x) ∈ C)
      rw [Finset.card_univ, hcc] at hcells
      have hq1 : (Finset.univ.filter fun x : Fin q × (Σ i : Fin p, Fin (m i)) =>
          ¬ e (Sum.inr x) ∈ C).card ≤ q := by
        have := Finset.card_le_card_of_injOn (fun x => x.1)
          (s := Finset.univ.filter fun x : Fin q × (Σ i : Fin p, Fin (m i)) => ¬ e (Sum.inr x) ∈ C)
          (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
            intro x hx y hy hxy
            by_contra hn
            have := hC _ _ (show R (Sum.inr x) (Sum.inr y) from ⟨Or.inl hxy, hn⟩)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
            tauto)
        simpa using this
      have hq2 : (Finset.univ.filter fun x : Fin q × (Σ i : Fin p, Fin (m i)) =>
          ¬ e (Sum.inr x) ∈ C).card ≤
          (Finset.univ.filter fun i => e (Sum.inl (Sum.inr i)) ∈ C).sum a := by
        have := Finset.card_le_card_of_injOn (fun x => x.2)
          (s := Finset.univ.filter fun x : Fin q × (Σ i : Fin p, Fin (m i)) => ¬ e (Sum.inr x) ∈ C)
          (t := (Finset.univ.filter fun i => e (Sum.inl (Sum.inr i)) ∈ C).sigma
            fun i => (Finset.univ : Finset (Fin (m i)))) (by
            intro x hx
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
            have := hC _ _ (show R (Sum.inl (Sum.inr x.2.1)) (Sum.inr x) from rfl)
            simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Finset.mem_univ,
              true_and, Set.mem_setOf_eq, Finset.coe_univ, Set.mem_univ, and_true]
            tauto) (by
            intro x hx y hy hxy
            by_contra hn
            have := hC _ _ (show R (Sum.inr x) (Sum.inr y) from ⟨Or.inr hxy, hn⟩)
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
            tauto)
        rw [Finset.card_sigma] at this
        simp only [Finset.card_univ, Fintype.card_fin] at this
        exact this.trans (Finset.sum_le_sum fun i _ => hm i)
      rw [hT] at hb
      omega
    · intro hb
      have hr := hmX X
      have hcard' : min q (X.sum a) ≤ (X.sigma fun i => (Finset.univ : Finset (Fin (m i)))).card := by
        rw [Finset.card_sigma]; simpa using hr
      obtain ⟨K, hK, hKc⟩ := Finset.exists_subset_card_eq hcard'
      have hrq : min q (X.sum a) ≤ q := min_le_left _ _
      let rk : K → Fin q × (Σ i : Fin p, Fin (m i)) := fun c =>
        (⟨(K.equivFin c).1, by have := (K.equivFin c).2; omega⟩, c.1)
      have rkinj : Function.Injective rk := fun c c' h => Subtype.ext (congrArg Prod.snd h)
      have hRk : (Finset.univ.image rk).card = min q (X.sum a) := by
        rw [Finset.card_image_of_injective _ rkinj]; simp [hKc]
      refine ⟨Finset.univ.filter fun v => cov X (Finset.univ.image rk) (e.symm v), ?_, ?_, ?_⟩
      · intro x y hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
        rcases x with (i|i)|x <;> rcases y with (j|j)|y <;> simp only [R] at hxy <;>
          simp only [cov]
        · subst hxy; tauto
        · by_cases hy : y ∈ Finset.univ.image rk
          · left
            obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
            have := hK c.2
            rw [Finset.mem_sigma] at this
            rw [← hxy]; exact this.1
          · right; exact hy
        · by_contra hn
          push Not at hn
          obtain ⟨⟨c, -, rfl⟩, ⟨c', -, rfl⟩⟩ := And.intro (Finset.mem_image.1 hn.1) (Finset.mem_image.1 hn.2)
          apply hxy.2
          rcases hxy.1 with h | h
          · have : c = c' := K.equivFin.injective (Fin.ext (by have h' := congrArg Fin.val h; exact h'))
            rw [this]
          · have : c = c' := Subtype.ext h
            rw [this]
      · intro i
        simp [cov]
      · have e1 : (Finset.univ.filter fun i => e (Sum.inl (Sum.inl i)) ∈
            Finset.univ.filter fun v => cov X (Finset.univ.image rk) (e.symm v)) =
            Finset.univ.filter (fun i => ¬ i ∈ X) := by ext i; simp [cov]
        have e2 : (Finset.univ.filter fun i => e (Sum.inl (Sum.inr i)) ∈
            Finset.univ.filter fun v => cov X (Finset.univ.image rk) (e.symm v)) =
            Finset.univ.filter (fun i => i ∈ X) := by ext i; simp [cov]
        have e3 : (Finset.univ.filter fun x => e (Sum.inr x) ∈
            Finset.univ.filter fun v => cov X (Finset.univ.image rk) (e.symm v)) =
            Finset.univ.filter (fun x => ¬ x ∈ Finset.univ.image rk) := by ext i; simp [cov]
        rw [e1, e2, e3]
        have h1 : (Finset.univ.filter (fun i => i ∈ X)).sum a +
            (Finset.univ.filter (fun i => ¬ i ∈ X)).sum a = ∑ i, a i :=
          Finset.sum_filter_add_sum_filter_not _ _ _
        have h2 : (Finset.univ.filter (fun x => x ∈ Finset.univ.image rk)).card +
            (Finset.univ.filter (fun x => ¬ x ∈ Finset.univ.image rk)).card = q * ∑ i, m i := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, hcc]
        have h3 : Finset.univ.filter (fun x => x ∈ Finset.univ.image rk) = Finset.univ.image rk := by
          ext; simp
        rw [h3, hRk] at h2
        omega

theorem uni {α : Type} [DecidableEq α] (s t : Finset α) (f : α → Nat) :
    (s ∪ t).sum f ≤ s.sum f + t.sum f :=
  le_of_le_of_eq (Nat.le_add_right _ _) Finset.sum_union_inter

abbrev hitD {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

abbrev joinedD {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, hitD G C ∧ hitD F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

abbrev idealD (q : Nat) {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, hitD G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨ (∃ C, hitD G C ∧ C.sum w + q ≤ b)

abbrev eligD {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = a i

abbrev mR {p t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hitD F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b

theorem part4 {p q : Nat} {inst : DecidableEq (Fin p)} (a : Fin p → Nat) (N : Nat) (hN : q ≤ N)
    (hqW : q ≤ ∑ i, a i) {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (hel : eligD G s w a)
    (h3 : ∀ (X : Finset (Fin p)) (b : Nat),
      (∃ C, hitD G C ∧ (∀ i, s i ∉ C ↔ i ∈ X) ∧ C.sum w ≤ b) ↔ N ≤ b + min q (X.sum a))
    {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) :
    ((∀ n (H : Finset (Fin n × Fin n)) (z : Fin p → Fin n) (c : Fin n → Nat),
        eligD H z c a → ∀ b, joinedD H z c A F b ↔ idealD q H z c b) ↔
      (∀ b, mR a Finset.univ A F b ↔
        (Finset.univ \ Finset.univ).sum a + min q ((Finset.univ : Finset (Fin p)).sum a) ≤ b) ∧
      (∀ b, mR a ∅ A F b ↔ (Finset.univ \ ∅).sum a + min q ((∅ : Finset (Fin p)).sum a) ≤ b) ∧
      ∀ b, joinedD G s w A F b ↔ N ≤ b) ∧
    ∀ u v : Nat,
      (∀ h (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
        eligD H z c a → ∀ b,
          (joinedD H z c A F b → idealD q H z c (b+u)) ∧
          (idealD q H z c b → joinedD H z c A F (b+v))) ↔
      (∀ b, joinedD G s w A F b → N ≤ b+u) ∧
      mR a ∅ A F ((∑ i, a i)+v) ∧ mR a Finset.univ A F (q+v) := by
  classical
  have mono_j : ∀ b b', b ≤ b' → joinedD G s w A F b → joinedD G s w A F b' := by
    rintro b b' hb ⟨C, I, h1, h2, h4, h5⟩
    exact ⟨C, I, h1, h2, h4, by omega⟩
  have mono_m : ∀ X b b', b ≤ b' → mR a X A F b → mR a X A F b' := by
    rintro X b b' hb ⟨C, L, I, h1, h2, h4, h5⟩
    exact ⟨C, L, I, h1, h2, h4, by omega⟩
  have idG : ∀ b, idealD q G s w b → N ≤ b := by
    rintro b (⟨C, hC, hs, hb⟩ | ⟨C, hC, hb⟩)
    · have := (h3 ∅ b).1 ⟨C, hC, fun i => by simp [hs i], hb⟩
      simpa using this
    · have := (h3 (Finset.univ.filter fun i => s i ∉ C) (C.sum w)).1 ⟨C, hC, fun i => by simp, le_rfl⟩
      have := min_le_left q ((Finset.univ.filter fun i => s i ∉ C).sum a)
      omega
  have idG' : idealD q G s w N := by
    obtain ⟨C, hC, hs, hb⟩ := (h3 ∅ N).2 (by simp)
    exact Or.inl ⟨C, hC, fun i => by simpa using hs i, hb⟩
  have K : ∀ u, (∀ b, joinedD G s w A F b → N ≤ b + u) → ∀ (Y : Finset (Fin p)) (I : Finset (Fin t)),
      hitD F I → (∀ e ∈ A, e.1 ∉ Y ∨ e.2 ∈ I) → min q (Y.sum a) ≤ I.card + u := by
    intro u hu Y I hI hA
    have hm : min q (Y.sum a) ≤ N := le_trans (min_le_left _ _) hN
    obtain ⟨C, hC, hs, hb⟩ := (h3 Y (N - min q (Y.sum a))).2 (by omega)
    have := hu _ ⟨C, I, hC, hI, fun e he => (hA e he).imp
      (fun h => by by_contra h'; exact h ((hs _).1 h')) id, le_refl _⟩
    omega
  have U : ∀ u, (∀ b, joinedD G s w A F b → N ≤ b + u) → ∀ {h} (H : Finset (Fin h × Fin h)) z c,
      eligD H z c a → ∀ b, joinedD H z c A F b → idealD q H z c (b+u) := by
    rintro u hu h H z c ⟨-, hz, hc⟩ b ⟨C, I, hC, hI, hA, hb⟩
    have hk := K u hu (Finset.univ.filter fun i => z i ∉ C) I hI (fun e he => by
      rcases hA e he with h | h
      · left; simp [h]
      · right; exact h)
    by_cases hY : (Finset.univ.filter fun i => z i ∉ C).sum a ≤ q
    · left
      refine ⟨C ∪ (Finset.univ.filter fun i => z i ∉ C).image z, fun e he => ?_, fun i => ?_, ?_⟩
      · rcases hC e he with h | h <;> simp [h]
      · by_cases h : z i ∈ C
        · simp [h]
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [h]))
      · have h1 := uni C ((Finset.univ.filter fun i => z i ∉ C).image z) c
        rw [Finset.sum_image (fun x _ y _ hxy => hz hxy)] at h1
        have h2 : (Finset.univ.filter fun i => z i ∉ C).sum (fun i => c (z i)) =
            (Finset.univ.filter fun i => z i ∉ C).sum a := Finset.sum_congr rfl (fun i _ => hc i)
        omega
    · right
      exact ⟨C, hC, by omega⟩
  have O : ∀ v, mR a ∅ A F ((∑ i, a i) + v) → mR a Finset.univ A F (q+v) →
      ∀ {h} (H : Finset (Fin h × Fin h)) z c,
      eligD H z c a → ∀ b, idealD q H z c b → joinedD H z c A F (b+v) := by
    rintro v ⟨C1, L1, I1, hI1, hcov1, -, hb1⟩ ⟨C2, L2, I2, hI2, -, hA2, hb2⟩ h H z c ⟨-, hz, hc⟩ b
      (⟨C, hC, hs, hb⟩ | ⟨C, hC, hb⟩)
    · refine ⟨C, I1, hC, hI1, fun e _ => Or.inl (hs _), ?_⟩
      have h1 : ∑ i, a i ≤ (C1 ∪ L1).sum a := Finset.sum_le_sum_of_subset
        (fun i _ => Finset.mem_union.2 (hcov1 i (Finset.notMem_empty i)))
      have h2 := uni C1 L1 a
      omega
    · refine ⟨C ∪ C2.image z, I2, fun e he => ?_, hI2, fun e he => ?_, ?_⟩
      · rcases hC e he with h | h <;> simp [h]
      · rcases hA2 e he with h | h
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
        · exact Or.inr h
      · have h1 := uni C (C2.image z) c
        rw [Finset.sum_image (fun x _ y _ hxy => hz hxy)] at h1
        have h2 : C2.sum (fun i => c (z i)) = C2.sum a := Finset.sum_congr rfl (fun i _ => hc i)
        omega
  have B : ∀ u v : Nat,
      (∀ h (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
        eligD H z c a → ∀ b,
          (joinedD H z c A F b → idealD q H z c (b+u)) ∧
          (idealD q H z c b → joinedD H z c A F (b+v))) ↔
      (∀ b, joinedD G s w A F b → N ≤ b+u) ∧
      mR a ∅ A F ((∑ i, a i)+v) ∧ mR a Finset.univ A F (q+v) := by
    intro u v
    constructor
    · intro hE
      refine ⟨fun b hb => idG _ ((hE _ G s w hel b).1 hb), ?_, ?_⟩
      · have hel2 : eligD (Finset.univ.image fun i => (Fin.castAdd p i, Fin.natAdd p i))
            (Fin.castAdd p) (Fin.append a a) a := by
          refine ⟨fun e he => ?_, Fin.castAdd_injective p p, fun i => Fin.append_left a a i⟩
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
          obtain ⟨i, rfl⟩ := he
          simp only [Fin.lt_def, Fin.coe_castAdd, Fin.coe_natAdd]
          have := i.isLt
          omega
        obtain ⟨C, I, hC, hI, hA, hb⟩ := (hE _ _ _ _ hel2 (∑ i, a i)).2 (Or.inl
          ⟨Finset.univ.image (Fin.castAdd p), fun e he => by
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
            obtain ⟨i, rfl⟩ := he
            left; simp, fun i => by simp, by
            rw [Finset.sum_image (fun x _ y _ hxy => Fin.castAdd_injective p p hxy)]
            simp⟩)
        refine ⟨Finset.univ.filter (fun i => Fin.castAdd p i ∈ C),
          Finset.univ.filter (fun i => Fin.natAdd p i ∈ C), I, hI, fun i _ => ?_,
          fun e he => by simpa using hA e he, ?_⟩
        · have := hC _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          simpa using this
        · have : C.sum (Fin.append a a) = (Finset.univ.filter (fun i => Fin.castAdd p i ∈ C)).sum a +
              (Finset.univ.filter (fun i => Fin.natAdd p i ∈ C)).sum a := by
            rw [Finset.sum_filter, Finset.sum_filter, ← Fintype.sum_ite_mem, Fin.sum_univ_add]
            simp only [Fin.append_left, Fin.append_right]
          omega
      · obtain ⟨C, I, -, hI, hA, hb⟩ := (hE p ∅ id a ⟨by simp, Function.injective_id, fun i => rfl⟩ q).2
          (Or.inr ⟨∅, by simp, by simp⟩)
        exact ⟨C, ∅, I, hI, fun i hi => absurd (Finset.mem_univ i) hi, hA, by simpa using hb⟩
    · rintro ⟨h1, h2, h4⟩ h H z c he b
      exact ⟨U u h1 H z c he b, O v h2 h4 H z c he b⟩
  refine ⟨⟨fun hw => ?_, fun ⟨hu, h0, hG⟩ => ?_⟩, B⟩
  · have hE := (B 0 0).1 (fun h H z c he b => ⟨(hw h H z c he b).1, (hw h H z c he b).2⟩)
    obtain ⟨g0, m0, mu⟩ := hE
    refine ⟨fun b => ⟨fun hm => ?_, fun hb => ?_⟩, fun b => ⟨fun hm => ?_, fun hb => ?_⟩,
      fun b => ⟨fun hj => by simpa using g0 b hj, fun hb => ?_⟩⟩
    · obtain ⟨C, L1, I, hI, -, hA, hc⟩ := hm
      have hk := K 0 g0 (Finset.univ \ C) I hI (fun e he => by
        rcases hA e he with h | h
        · left; simp [h]
        · right; exact h)
      have hs : (Finset.univ \ C).sum a + C.sum a = ∑ i, a i := Finset.sum_sdiff (Finset.subset_univ C)
      simp only [Finset.sdiff_self, Finset.sum_empty, zero_add]
      omega
    · have h' : min q ((Finset.univ : Finset (Fin p)).sum a) = q := min_eq_left hqW
      exact mono_m _ _ _ (by simp only [Finset.sdiff_self, Finset.sum_empty, zero_add, h'] at hb; omega) mu
    · obtain ⟨C, L1, I, -, hcov, -, hc⟩ := hm
      have h1 : ∑ i, a i ≤ (C ∪ L1).sum a := Finset.sum_le_sum_of_subset
        (fun i _ => Finset.mem_union.2 (hcov i (Finset.notMem_empty i)))
      have h2 := uni C L1 a
      simp only [Finset.sdiff_empty, Finset.sum_empty, min_zero, add_zero]
      omega
    · exact mono_m _ _ _ (by simp at hb; omega) m0
    · exact mono_j _ _ (by omega) ((B 0 0).2 ⟨g0, m0, mu⟩ _ G s w hel N |>.2 idG')
  · have hE := (B 0 0).2 ⟨fun b hb => by simpa using (hG b).1 hb, (h0 _).2 (by simp),
      (hu _).2 (by simp)⟩
    intro h H z c he b
    exact ⟨fun hj => by simpa using (hE h H z c he b).1 hj, fun hi => (hE h H z c he b).2 hi⟩

end PEqualNP.Outside.L_lib_1629

theorem PEqualNP.Outside.L_lib_1629 :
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
let test := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) =>
  ∀ b : Nat, joined G s w A F b ↔ ideal G s w b
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
let works := fun {t : Nat} (a : Fin p → Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) =>
  ∀ n (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    eligible G s w a → test G s w A F
let maskRead := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b
let maskTest := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) =>
  ∀ b, maskRead a X A F b ↔ (Finset.univ \ X).sum a + min q (X.sum a) ≤ b
∀ (a : Fin p → Nat), (∀ i, 0 < a i) → q ≤ ∑ i, a i →
  let W := ∑ i, a i
  let L := ∑ i, min q (a i)
  let n := 2*p+q*L
  ∃ (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    eligible G s w a ∧ ((∀ i, a i=1) → ∀ v, w v=1) ∧
    (∀ (X : Finset (Fin p)) (b : Nat),
      (∃ C, hit G C ∧ (∀ i, s i ∉ C ↔ i ∈ X) ∧ C.sum w ≤ b) ↔
        W+q*L ≤ b+min q (X.sum a)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ e ∈ F, e.1 < e.2) →
      ((works a A F ↔ maskTest a Finset.univ A F ∧ maskTest a ∅ A F ∧
        ∀ b, joined G s w A F b ↔ W+q*L ≤ b) ∧
       ∀ u v : Nat,
         (∀ h (H : Finset (Fin h × Fin h)) (z : Fin p → Fin h) (c : Fin h → Nat),
           eligible H z c a → ∀ b,
             (joined H z c A F b → ideal H z c (b+u)) ∧
             (ideal H z c b → joined H z c A F (b+v))) ↔
         (∀ b, joined G s w A F b → W+q*L ≤ b+u) ∧
         maskRead a ∅ A F (W+v) ∧ maskRead a Finset.univ A F (q+v)) := by
  intro hit p q hq joined ideal test eligible works maskRead maskTest a ha hqW W L n
  obtain ⟨G, s, w, hel, h1, h3⟩ := PEqualNP.Outside.L_lib_1629.build p q a (fun i => min q (a i))
    (fun i => min_le_right _ _) (PEqualNP.Outside.L_lib_1629.minsum q a)
  exact ⟨G, s, w, hel, h1, h3, fun t A F _ => PEqualNP.Outside.L_lib_1629.part4 a (W+q*L)
    (le_trans hqW (Nat.le_add_right _ _)) hqW G s w hel h3 A F⟩
