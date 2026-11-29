import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1679
open Classical

def hit {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def joined (p : Nat) {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

def ideal (p q : Nat) {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨ (∃ C, hit G C ∧ C.sum w + q ≤ b)

def elig (p : Nat) {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = 1

def safeAll (p q : Nat) {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (r : Nat) : Prop :=
  ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h) (c : Fin h → Nat),
    elig p H ports c → ∀ b, joined p H ports c A F b → ideal p q H ports c (b + r)

def mr (p : Nat) {t : Nat} (X : Finset (Fin p)) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (c : Nat) : Prop :=
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧ (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧
    (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ C.card + L.card + I.card ≤ c

theorem sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → Nat) :
    (s ∪ t).sum f ≤ s.sum f + t.sum f := by
  calc (s ∪ t).sum f ≤ (s ∪ t).sum f + (s ∩ t).sum f := Nat.le_add_right _ _
    _ = s.sum f + t.sum f := Finset.sum_union_inter

theorem sum_ports {p n : Nat} (s : Fin p → Fin n) (w : Fin n → Nat) (hs : Function.Injective s)
    (hw : ∀ i, w (s i) = 1) (Z : Finset (Fin p)) : (Z.image s).sum w = Z.card := by
  rw [Finset.sum_image (fun a _ b _ h => hs h)]
  simp [hw]

theorem card_le_sum_ports {p n : Nat} (s : Fin p → Fin n) (w : Fin n → Nat)
    (hs : Function.Injective s) (hw : ∀ i, w (s i) = 1) (C : Finset (Fin n)) :
    (Finset.univ.filter (fun i => s i ∈ C)).card ≤ C.sum w := by
  rw [← sum_ports s w hs hw]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hi
  · intros; exact Nat.zero_le _

theorem mr_mono (p : Nat) {t : Nat} (X : Finset (Fin p)) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) {c c' : Nat} (h : mr p X A F c) (hc : c ≤ c') :
    mr p X A F c' := by
  obtain ⟨C, L, I, h1, h2, h3, h4⟩ := h
  exact ⟨C, L, I, h1, h2, h3, by omega⟩

def hostX (p : Nat) (X : Finset (Fin p)) : Finset (Fin (p + p) × Fin (p + p)) :=
  (Finset.univ.filter (fun i => i ∉ X)).image (fun i => (Fin.castAdd p i, Fin.natAdd p i))

theorem safe_imp (p q : Nat) {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (r : Nat) (hs : safeAll p q A F r) (X : Finset (Fin p)) (hX : X.card ≤ q) (c : Nat)
    (hc : mr p X A F c) : p ≤ c + r := by
  have hel : elig p (hostX p X) (Fin.castAdd p) (fun _ => 1) := by
    refine ⟨?_, Fin.castAdd_injective p p, fun _ => rfl⟩
    intro e he
    simp only [hostX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨i, _, rfl⟩ := he
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    have := i.isLt
    omega
  obtain ⟨C, L, I, h1, h2, h3, h4⟩ := hc
  have hj : joined p (hostX p X) (Fin.castAdd p) (fun _ => 1) A F c := by
    refine ⟨(C ∪ L).image (Fin.castAdd p), I, ?_, h1, ?_, ?_⟩
    · intro e he
      simp only [hostX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he
      obtain ⟨i, hi, rfl⟩ := he
      left
      simp only [Finset.mem_image, Finset.mem_union]
      exact ⟨i, h2 i hi, rfl⟩
    · intro e he
      rcases h3 e he with h | h
      · left; simp only [Finset.mem_image, Finset.mem_union]; exact ⟨e.1, Or.inl h, rfl⟩
      · right; exact h
    · have : ((C ∪ L).image (Fin.castAdd p)).sum (fun _ => 1) ≤ C.card + L.card := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
        exact (Finset.card_image_le).trans (Finset.card_union_le _ _)
      omega
  rcases hs _ _ _ _ hel c hj with ⟨C', _, hall, hsum⟩ | ⟨C', hhit, hsum⟩
  · have : p ≤ C'.sum (fun _ => 1) := by
      have h := card_le_sum_ports (Fin.castAdd p) (fun _ => 1) (Fin.castAdd_injective p p)
        (fun _ => rfl) C'
      have hf : Finset.univ.filter (fun i => Fin.castAdd p i ∈ C') = Finset.univ :=
        Finset.filter_true_of_mem (fun i _ => hall i)
      rw [hf] at h
      simpa using h
    omega
  ·
    have hinj : ((Finset.univ.filter (fun i => i ∉ X)).card) ≤ C'.card := by
      apply Finset.card_le_card_of_injOn
        (fun i => if Fin.castAdd p i ∈ C' then Fin.castAdd p i else Fin.natAdd p i)
      · intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        have := hhit (Fin.castAdd p i, Fin.natAdd p i) (by
          simp only [hostX, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨i, hi, rfl⟩)
        simp only [Finset.mem_coe]
        split_ifs with h
        · exact h
        · rcases this with h' | h'
          · exact absurd h' h
          · exact h'
      · intro i _ j _ hij
        simp only at hij
        split_ifs at hij with h1 h2 h2
        · exact Fin.castAdd_injective p p hij
        · exfalso
          have := congrArg Fin.val hij
          simp at this; omega
        · exfalso
          have := congrArg Fin.val hij
          simp at this; omega
        · exact Fin.natAdd_injective p p hij
    have hcomp : (Finset.univ.filter (fun i => i ∉ X)).card = p - X.card := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
      simp
    have hXp : X.card ≤ p := by
      calc X.card ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_le_univ X
        _ = p := by simp
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    omega

theorem imp_safe (p q : Nat) (hqp : q ≤ p) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (r : Nat)
    (hX : ∀ X : Finset (Fin p), X.card = q → ∀ c, mr p X A F c → p ≤ c + r) :
    safeAll p q A F r := by
  intro h H ports w hel b hj
  obtain ⟨_, hinj, hw⟩ := hel
  obtain ⟨C, I, hC, hI, hA, hb⟩ := hj
  set Z := Finset.univ.filter (fun i => ports i ∉ C) with hZ
  set Y := Finset.univ.filter (fun i => ports i ∈ C) with hY
  have hYZ : Y.card + Z.card = p := by
    rw [hY, hZ, Finset.card_filter_add_card_filter_not]; simp
  have hYs : Y.card ≤ C.sum w := card_le_sum_ports ports w hinj hw C
  have hAY : ∀ e ∈ A, e.1 ∈ Y ∨ e.2 ∈ I := by
    intro e he
    rcases hA e he with h | h
    · left; simp [hY, h]
    · right; exact h
  by_cases hz : Z.card ≤ q
  · obtain ⟨X, hZX, _, hXc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ Z) hz
      (by simpa using hqp)
    have hm : mr p X A F (Y.card + I.card) := by
      refine ⟨Y, ∅, I, hI, ?_, hAY, by simp⟩
      intro i hi
      left
      have : i ∉ Z := fun h => hi (hZX h)
      simpa [hY, hZ] using this
    have := hX X hXc _ hm
    left
    refine ⟨C ∪ Z.image ports, ?_, ?_, ?_⟩
    · intro e he
      rcases hC e he with h | h
      · left; exact Finset.mem_union_left _ h
      · right; exact Finset.mem_union_left _ h
    · intro i
      by_cases hi : ports i ∈ C
      · exact Finset.mem_union_left _ hi
      · apply Finset.mem_union_right
        exact Finset.mem_image_of_mem _ (by simp [hZ, hi])
    · have h1 := sum_union_le C (Z.image ports) w
      rw [sum_ports ports w hinj hw] at h1
      omega
  · push Not at hz
    obtain ⟨X, _, hXZ, hXc⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset Z)
      (Nat.zero_le q) hz.le
    have hm : mr p X A F (Y.card + (Z \ X).card + I.card) := by
      refine ⟨Y, Z \ X, I, hI, ?_, hAY, le_refl _⟩
      intro i hi
      by_cases hc : ports i ∈ C
      · left; simp [hY, hc]
      · right
        simp only [Finset.mem_sdiff]
        exact ⟨by simp [hZ, hc], hi⟩
    have := hX X hXc _ hm
    have hsd : (Z \ X).card = Z.card - q := by rw [Finset.card_sdiff_of_subset hXZ, hXc]
    right
    exact ⟨C, hC, by omega⟩

theorem safe_iff (p q : Nat) (hqp : q ≤ p) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (r : Nat) :
    safeAll p q A F r ↔ ∀ X : Finset (Fin p), X.card ≤ q → ∀ c, mr p X A F c → p ≤ c + r :=
  ⟨fun h X hX c hc => safe_imp p q A F r h X hX c hc,
   fun h => imp_safe p q hqp A F r (fun X hX c hc => h X hX.le c hc)⟩

def A0 (p q : Nat) : Finset (Fin p × Fin q) := Finset.univ

def AQ (p q : Nat) (Q : Finset (Fin p)) : Finset (Fin p × Fin q) :=
  Finset.univ.filter (fun e => e.1 ∉ Q ∨ 0 < e.2.val)

theorem hit_empty {t : Nat} (I : Finset (Fin t)) : hit (∅ : Finset (Fin t × Fin t)) I := by
  intro e he; simp at he

theorem safe_A0 (p q : Nat) (hqp : q ≤ p) : safeAll p q (A0 p q) ∅ 0 := by
  apply imp_safe p q hqp
  intro X hX c hc
  obtain ⟨C, L, I, _, h2, h3, h4⟩ := hc
  by_cases hI : ∃ x, x ∉ I
  · obtain ⟨x, hx⟩ := hI
    have : C = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      rcases h3 (i, x) (by simp [A0]) with h | h
      · exact h
      · exact absurd h hx
    subst this
    simp at h4; omega
  · push Not at hI
    have hIu : I = Finset.univ := Finset.eq_univ_of_forall hI
    have hIc : I.card = q := by simp [hIu]
    have hsub : Finset.univ \ X ⊆ C ∪ L := by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
      exact Finset.mem_union.mpr (h2 i hi)
    have h5 := Finset.card_le_card hsub
    have h6 := Finset.card_union_le C L
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X)] at h5
    simp at h5
    omega

theorem notsafe_AQ (p q : Nat) (hq : 0 < q) (hqp : q ≤ p) (Q : Finset (Fin p))
    (hQ : Q.card = q) : ¬ safeAll p q (AQ p q Q) ∅ 0 := by
  intro hs
  have hm : mr p Q (AQ p q Q) ∅ (p - 1) := by
    refine ⟨Finset.univ \ Q, ∅, Finset.univ.erase ⟨0, hq⟩, hit_empty _, ?_, ?_, ?_⟩
    · intro i hi; left; simp [hi]
    · intro e he
      simp only [AQ, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with h | h
      · left; simp [h]
      · right
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h'
        rw [h'] at h
        simp at h
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q)]
      simp [Finset.card_erase_of_mem, hQ]
      omega
  have := safe_imp p q _ _ 0 hs Q hQ.le _ hm
  omega

theorem joined_mono_A {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A A' : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (hA : A' ⊆ A) (b : Nat) (h : joined p G s w A F b) : joined p G s w A' F b := by
  obtain ⟨C, I, h1, h2, h3, h4⟩ := h
  exact ⟨C, I, h1, h2, fun e he => h3 e (hA he), h4⟩

theorem AQ_sub (p q : Nat) (Q : Finset (Fin p)) : AQ p q Q ⊆ A0 p q := by
  intro e _; simp [A0]

def miss {p n : Nat} (s : Fin p → Fin n) (C : Finset (Fin n)) : Finset (Fin p) :=
  Finset.univ.filter (fun i => s i ∉ C)

theorem detect {p q n : Nat} (hq : 0 < q) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (hs : Function.Injective s) (hw : ∀ i, w (s i) = 1)
    (Q : Finset (Fin p)) (hQ : Q.card = q) (b : Nat)
    (hb : joined p G s w (AQ p q Q) ∅ b) (hnb : ¬ joined p G s w (A0 p q) ∅ b) :
    ∃ C, hit G C ∧ (∀ C', hit G C' → C.sum w ≤ C'.sum w) ∧ miss s C = Q ∧
      (∀ C', hit G C' → C'.sum w ≤ C.sum w → q ≤ (miss s C').card) := by
  obtain ⟨C, I, hC, _, hA, hcost⟩ := hb
  have hx0 : ∃ x, x ∉ I := by
    by_contra hcon
    push Not at hcon
    exact hnb ⟨C, I, hC, hit_empty _, fun e _ => Or.inr (hcon e.2), hcost⟩
  obtain ⟨x0, hx0⟩ := hx0
  have hZQ : miss s C ⊆ Q := by
    intro i hi
    simp only [miss, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiQ
    rcases hA (i, x0) (by simp [AQ, hiQ]) with h | h
    · exact hi h
    · exact hx0 h
  have hZne : (miss s C).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    apply hnb
    refine ⟨C, I, hC, hit_empty _, ?_, hcost⟩
    intro e _
    left
    by_contra h
    have : e.1 ∈ miss s C := by simp [miss, h]
    rw [hcon] at this; simp at this
  obtain ⟨i0, hi0⟩ := hZne
  have hIq : q - 1 ≤ I.card := by
    have hsub : Finset.univ.erase (⟨0, hq⟩ : Fin q) ⊆ I := by
      intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      have hi0' : s i0 ∉ C := by simpa [miss] using hi0
      have hpos : 0 < x.val := by
        rcases Nat.eq_zero_or_pos x.val with h | h
        · exact absurd (Fin.ext h) hx
        · exact h
      rcases hA (i0, x) (by simp [AQ, hpos]) with h | h
      · exact absurd h hi0'
      · exact h
    have := Finset.card_le_card hsub
    simp [Finset.card_erase_of_mem] at this
    omega
  have hmin : ∀ C', hit G C' → C.sum w ≤ C'.sum w := by
    intro C' hC'
    by_contra hlt
    push Not at hlt
    apply hnb
    refine ⟨C', Finset.univ, hC', hit_empty _, fun e _ => Or.inr (Finset.mem_univ _), ?_⟩
    simp
    omega
  have hmiss : ∀ C', hit G C' → C'.sum w ≤ C.sum w → q ≤ (miss s C').card := by
    intro C' hC' hle
    by_contra hlt
    push Not at hlt
    apply hnb
    refine ⟨C' ∪ (miss s C').image s, ∅, ?_, hit_empty _, ?_, ?_⟩
    · intro e he
      rcases hC' e he with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr (Finset.mem_union_left _ h)
    · intro e _
      left
      by_cases h : s e.1 ∈ C'
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp [miss, h]))
    · have h1 := sum_union_le C' ((miss s C').image s) w
      rw [sum_ports s w hs hw] at h1
      simp
      omega
  refine ⟨C, hC, hmin, ?_, hmiss⟩
  apply Finset.eq_of_subset_of_card_le hZQ
  rw [hQ]
  exact hmiss C hC le_rfl

def opM {p : Nat} (T X Y : Finset (Fin p)) : Finset (Fin p) := (X ∩ Y) ∪ ((X ∪ Y) \ T)
def opJ {p : Nat} (T X Y : Finset (Fin p)) : Finset (Fin p) := (X ∩ Y) ∪ ((X ∪ Y) ∩ T)

def ple {p : Nat} (T X Y : Finset (Fin p)) : Prop := X ∩ T ⊆ Y ∩ T ∧ Y \ T ⊆ X \ T

def pat {p : Nat} (f : Fin p → Fin p) (anchor X : Finset (Fin p)) : Prop :=
  ∀ i, if f i = i then (i ∈ X ↔ i ∈ anchor) else (i ∈ X ↔ f i ∉ X)

theorem opM_le_left {p : Nat} (T X Y : Finset (Fin p)) : ple T (opM T X Y) X := by
  constructor
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto

theorem opM_le_right {p : Nat} (T X Y : Finset (Fin p)) : ple T (opM T X Y) Y := by
  constructor
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto
  · intro i hi; simp only [opM, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hi ⊢; tauto

theorem ple_refl {p : Nat} (T X : Finset (Fin p)) : ple T X X := ⟨le_rfl, le_rfl⟩

theorem ple_eq {p : Nat} (T X Y : Finset (Fin p)) (h : ple T X Y) (hc : X.card = Y.card)
    (hm : (X ∩ T).card = (Y ∩ T).card) : X = Y := by
  have h1 : X ∩ T = Y ∩ T := Finset.eq_of_subset_of_card_le h.1 (by omega)
  have hX := Finset.card_inter_add_card_sdiff X T
  have hY := Finset.card_inter_add_card_sdiff Y T
  have h2 : Y \ T = X \ T := Finset.eq_of_subset_of_card_le h.2 (by omega)
  ext i
  by_cases hi : i ∈ T
  · have := congrArg (fun S => i ∈ S) h1
    simp [hi] at this; exact this
  · have := congrArg (fun S => i ∈ S) h2
    simp [hi] at this; exact this.symm

theorem ple_lt {p : Nat} (T X Y : Finset (Fin p)) (h : ple T X Y) (hc : X.card = Y.card)
    (hne : X ≠ Y) : (X ∩ T).card < (Y ∩ T).card := by
  have := Finset.card_le_card h.1
  rcases Nat.lt_or_eq_of_le this with h' | h'
  · exact h'
  · exact absurd (ple_eq T X Y h hc h') hne

theorem exists_least {p q : Nat} (T : Finset (Fin p)) (S : Finset (Finset (Fin p)))
    (hne : S.Nonempty) (hcard : ∀ X ∈ S, X.card = q)
    (hM : ∀ X ∈ S, ∀ Y ∈ S, opM T X Y ∈ S) : ∃ m ∈ S, ∀ Y ∈ S, ple T m Y := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S (fun X => (X ∩ T).card) hne
  refine ⟨m, hm, fun Y hY => ?_⟩
  have h1 := hM m hm Y hY
  have h2 : opM T m Y = m := by
    apply ple_eq T _ _ (opM_le_left T m Y) (by rw [hcard _ h1, hcard _ hm])
    have := hmin _ h1
    have := Finset.card_le_card (opM_le_left T m Y).1
    omega
  rw [← h2]; exact opM_le_right T m Y

theorem prop3 {a b c d e : Prop} (h1 : a ↔ (c ↔ d)) (h2 : b ↔ (c ↔ e)) (h3 : d ↔ ¬ e) :
    (a ↔ ¬ b) := by tauto

theorem prop_iff_not {a b : Prop} (ha : a) (hb : ¬ b) : (a ↔ ¬ b) := by tauto

theorem prop_iff_not' {a b : Prop} (ha : ¬ a) (hb : b) : (a ↔ ¬ b) := by tauto

theorem pair_lemma {p q : Nat} (T : Finset (Fin p)) (S : Finset (Finset (Fin p)))
    (hne : S.Nonempty) (hcard : ∀ X ∈ S, X.card = q)
    (hM : ∀ X ∈ S, ∀ Y ∈ S, opM T X Y ∈ S) :
    ∃ (f : Fin p → Fin p) (anchor : Finset (Fin p)), anchor.card = q ∧ (∀ i, f (f i) = i) ∧
      (∀ i, f i ≠ i → (i ∈ T ↔ f i ∉ T) ∧ (i ∈ anchor ↔ f i ∉ anchor)) ∧
      ∀ X ∈ S, pat f anchor X := by

  let sig : Fin p → Finset (Finset (Fin p)) := fun i => S.filter (fun X => (i ∈ X ↔ i ∈ T))
  let vary : Fin p → Prop := fun i => ∃ X ∈ S, ∃ Y ∈ S, i ∈ X ∧ i ∉ Y
  have hsigM : ∀ i, ∀ X ∈ sig i, ∀ Y ∈ sig i, opM T X Y ∈ sig i := by
    intro i X hX Y hY
    simp only [sig, Finset.mem_filter] at hX hY ⊢
    refine ⟨hM X hX.1 Y hY.1, ?_⟩
    simp only [opM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hsigU : ∀ i, ∀ X ∈ sig i, ∀ Y ∈ S, ple T X Y → Y ∈ sig i := by
    intro i X hX Y hY hle
    simp only [sig, Finset.mem_filter] at hX ⊢
    refine ⟨hY, ?_⟩
    by_cases hi : i ∈ T
    · have : i ∈ X := hX.2.mpr hi
      have : i ∈ Y ∩ T := hle.1 (Finset.mem_inter.mpr ⟨this, hi⟩)
      simp only [Finset.mem_inter] at this
      exact ⟨fun _ => hi, fun _ => this.1⟩
    · have : i ∉ X := fun h => hi (hX.2.mp h)
      have : i ∉ Y := fun h => this (Finset.mem_sdiff.mp (hle.2 (Finset.mem_sdiff.mpr ⟨h, hi⟩))).1
      tauto
  have hsigne : ∀ i, vary i → (sig i).Nonempty := by
    intro i ⟨X, hX, Y, hY, hiX, hiY⟩
    by_cases hi : i ∈ T
    · exact ⟨X, by simp [sig, hX, hiX, hi]⟩
    · exact ⟨Y, by simp [sig, hY, hiY, hi]⟩
  have hsigcard : ∀ i, ∀ X ∈ sig i, X.card = q := fun i X hX =>
    hcard X (Finset.mem_filter.mp hX).1

  have hleast : ∀ i, vary i → ∃ m ∈ sig i, ∀ Y ∈ sig i, ple T m Y := fun i hi =>
    exists_least T (sig i) (hsigne i hi) (hsigcard i) (hsigM i)
  let mm : Fin p → Finset (Fin p) := fun i =>
    if h : vary i then Classical.choose (hleast i h) else ∅
  have hmm_mem : ∀ i, vary i → mm i ∈ sig i := by
    intro i hi
    simp only [mm, dif_pos hi]
    exact (Classical.choose_spec (hleast i hi)).1
  have hmm_le : ∀ i, vary i → ∀ Y ∈ sig i, ple T (mm i) Y := by
    intro i hi
    simp only [mm, dif_pos hi]
    exact (Classical.choose_spec (hleast i hi)).2
  have hsig_iff : ∀ i, vary i → ∀ Y ∈ S, (Y ∈ sig i ↔ ple T (mm i) Y) := by
    intro i hi Y hY
    exact ⟨fun h => hmm_le i hi Y h, fun h => hsigU i _ (hmm_mem i hi) Y hY h⟩
  have hmmS : ∀ i, vary i → mm i ∈ S := fun i hi => (Finset.mem_filter.mp (hmm_mem i hi)).1

  have hmemsig : ∀ i, vary i → ∀ Y ∈ S, (i ∈ Y ↔ (ple T (mm i) Y ↔ i ∈ T)) := by
    intro i hi Y hY
    rw [← hsig_iff i hi Y hY]
    simp only [sig, Finset.mem_filter, hY, true_and]
    tauto

  obtain ⟨bot, hbot, hbotle⟩ := exists_least T S hne hcard hM

  let V : Finset (Fin p) := Finset.univ.filter vary
  let eps : Fin p → ℤ := fun i => if i ∈ T then 1 else -1
  let Phi : Finset (Fin p) → ℤ := fun X => ∑ i ∈ V, if ple T (mm i) X then eps i else 0
  have hcardX : ∀ X ∈ S, (X.card : ℤ) =
      ((Finset.univ.filter (fun i => ¬ vary i ∧ i ∈ bot)).card : ℤ) +
      ((V.filter (fun i => i ∉ T)).card : ℤ) + Phi X := by
    intro X hX
    have h1 : (X.card : ℤ) = ∑ i : Fin p, (if i ∈ X then (1 : ℤ) else 0) := by
      rw [Finset.sum_boole]; simp
    have h2 : ∀ i, (if i ∈ X then (1 : ℤ) else 0) =
        (if ¬ vary i ∧ i ∈ bot then 1 else 0) + (if vary i ∧ i ∉ T then 1 else 0) +
        (if vary i then (if ple T (mm i) X then eps i else 0) else 0) := by
      intro i
      by_cases hv : vary i
      · have := hmemsig i hv X hX
        by_cases hT : i ∈ T <;> by_cases hp : ple T (mm i) X <;> simp_all [eps]
      · have hconst : i ∈ X ↔ i ∈ bot := by
          constructor
          · intro h; by_contra h'; exact hv ⟨X, hX, bot, hbot, h, h'⟩
          · intro h; by_contra h'; exact hv ⟨bot, hbot, X, hX, h, h'⟩
        simp [hv, hconst]
    rw [h1, Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_boole]
      · rw [Finset.sum_boole]
        simp only [V, Finset.filter_filter]
    · simp only [Phi, V, Finset.sum_filter]
  have hPhi_const : ∀ X ∈ S, Phi X = Phi bot := by
    intro X hX
    have := hcardX X hX
    have h2 := hcardX bot hbot
    rw [hcard X hX] at this
    rw [hcard bot hbot] at h2
    linarith
  have hPhi_bot : Phi bot = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hv : vary i := (Finset.mem_filter.mp hi).2
    split_ifs with hp
    · exfalso
      have hall : ∀ Y ∈ S, Y ∈ sig i := fun Y hY =>
        hsigU i bot ((hsig_iff i hv bot hbot).mpr hp) Y hY (hbotle Y hY)
      obtain ⟨X, hX, Y, hY, hiX, hiY⟩ := hv
      have h1 := (Finset.mem_filter.mp (hall X hX)).2
      have h2 := (Finset.mem_filter.mp (hall Y hY)).2
      tauto
    · rfl

  let delta : Finset (Fin p) → ℤ := fun m => ∑ i ∈ V.filter (fun i => mm i = m), eps i
  have hPhi_fib : ∀ X, Phi X = ∑ m ∈ S.filter (fun m => ple T m X), delta m := by
    intro X
    have hmaps : ∀ i ∈ V.filter (fun i => ple T (mm i) X), mm i ∈ S.filter (fun m => ple T m X) := by
      intro i hi
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter]
      exact ⟨hmmS i hi.1, hi.2⟩
    calc Phi X = ∑ i ∈ V.filter (fun i => ple T (mm i) X), eps i := by
          simp only [Phi]; exact (Finset.sum_filter _ _).symm
      _ = ∑ m ∈ S.filter (fun m => ple T m X),
            ∑ i ∈ (V.filter (fun i => ple T (mm i) X)).filter (fun i => mm i = m), eps i :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro m hm
          have hm' := (Finset.mem_filter.mp hm).2
          simp only [delta]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hm'⟩, h3⟩
  have hdelta : ∀ m ∈ S, delta m = 0 := by
    intro m hm
    induction hk : (m ∩ T).card using Nat.strong_induction_on generalizing m with
    | _ k ih =>
      have h0 : Phi m = 0 := by rw [hPhi_const m hm, hPhi_bot]
      rw [hPhi_fib m] at h0
      have hmem : m ∈ S.filter (fun m' => ple T m' m) := Finset.mem_filter.mpr ⟨hm, ple_refl T m⟩
      rw [← Finset.add_sum_erase _ _ hmem] at h0
      have hz : ∑ x ∈ (S.filter (fun m' => ple T m' m)).erase m, delta x = 0 := by
        apply Finset.sum_eq_zero
        intro m' hm'
        simp only [Finset.mem_erase, Finset.mem_filter] at hm'
        exact ih _ (hk ▸ ple_lt T m' m hm'.2.2 (by rw [hcard _ hm'.2.1, hcard _ hm]) hm'.1)
          m' hm'.2.1 rfl
      linarith

  let P : Finset (Fin p) := V.filter (fun i => i ∈ T)
  let N : Finset (Fin p) := V.filter (fun i => i ∉ T)
  have hfib : ∀ m : Finset (Fin p), (P.filter (fun i => mm i = m)).card =
      (N.filter (fun i => mm i = m)).card := by
    intro m
    by_cases hm : m ∈ S
    · have h := hdelta m hm
      simp only [delta, eps] at h
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at h
      simp only [nsmul_eq_mul, mul_one, mul_neg] at h
      have e1 : ((V.filter (fun i => mm i = m)).filter (fun i => i ∈ T)) =
          P.filter (fun i => mm i = m) := by
        ext i; simp only [P, Finset.mem_filter]; tauto
      have e2 : ((V.filter (fun i => mm i = m)).filter (fun i => ¬ i ∈ T)) =
          N.filter (fun i => mm i = m) := by
        ext i; simp only [N, Finset.mem_filter]; tauto
      rw [e1, e2] at h
      omega
    · have e : ∀ R : Finset (Fin p), R ⊆ V → R.filter (fun i => mm i = m) = ∅ := by
        intro R hR
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi heq
        have : vary i := (Finset.mem_filter.mp (hR hi)).2
        exact hm (heq ▸ hmmS i this)
      rw [e P (Finset.filter_subset _ _), e N (Finset.filter_subset _ _)]

  let gP : {i // i ∈ P} → Finset (Fin p) := fun x => mm x.val
  let gN : {i // i ∈ N} → Finset (Fin p) := fun x => mm x.val
  have hcardfib : ∀ m, Fintype.card {x : {i // i ∈ P} // gP x = m} =
      Fintype.card {x : {i // i ∈ N} // gN x = m} := by
    intro m
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter (fun x : {i // i ∈ P} => gP x = m)).card =
        (P.filter (fun i => mm i = m)).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext i
      simp [gP, and_comm]
    have h2 : (Finset.univ.filter (fun x : {i // i ∈ N} => gN x = m)).card =
        (N.filter (fun i => mm i = m)).card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      congr 1
      ext i
      simp [gN, and_comm]
    rw [h1, h2, hfib m]
  let E : {i // i ∈ P} ≃ {i // i ∈ N} :=
    (Equiv.sigmaFiberEquiv gP).symm.trans
      ((Equiv.sigmaCongrRight (fun m => Fintype.equivOfCardEq (hcardfib m))).trans
        (Equiv.sigmaFiberEquiv gN))
  have hE : ∀ x, mm (E x).val = mm x.val := by
    intro x
    simp only [E, Equiv.trans_apply, Equiv.sigmaFiberEquiv_symm_apply_fst]
    exact ((Fintype.equivOfCardEq (hcardfib (gP x))) ⟨x, rfl⟩).property
  have hE' : ∀ y, mm (E.symm y).val = mm y.val := by
    intro y
    have := hE (E.symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  have hPN : ∀ i, i ∈ P → i ∉ N := by
    intro i hi hn
    exact (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hi).2
  have hNP : ∀ i, i ∈ N → i ∉ P := fun i hn hi => hPN i hi hn
  let f : Fin p → Fin p := fun i =>
    if h : i ∈ P then (E ⟨i, h⟩).val else if h' : i ∈ N then (E.symm ⟨i, h'⟩).val else i
  have hfP : ∀ i (h : i ∈ P), f i = (E ⟨i, h⟩).val := by
    intro i h; simp only [f, dif_pos h]
  have hfN : ∀ i (h : i ∈ N), f i = (E.symm ⟨i, h⟩).val := by
    intro i h; simp only [f, dif_neg (hNP i h), dif_pos h]
  have hPv : ∀ i, i ∈ P → vary i ∧ i ∈ T := by
    intro i hi; simp only [P, V, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  have hNv : ∀ i, i ∈ N → vary i ∧ i ∉ T := by
    intro i hi; simp only [N, V, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
  have hvPN : ∀ i, vary i → i ∈ P ∨ i ∈ N := by
    intro i hv
    by_cases hT : i ∈ T
    · left; simp [P, V, hv, hT]
    · right; simp [N, V, hv, hT]
  have hpair : ∀ i, i ∈ P ∨ i ∈ N →
      vary i ∧ vary (f i) ∧ mm (f i) = mm i ∧ (i ∈ T ↔ f i ∉ T) ∧ f (f i) = i := by
    intro i hi
    rcases hi with hi | hi
    · rw [hfP i hi]
      have h1 := (E ⟨i, hi⟩).property
      refine ⟨(hPv i hi).1, (hNv _ h1).1, hE _, ?_, ?_⟩
      · exact prop_iff_not (hPv i hi).2 (hNv _ h1).2
      · rw [hfN _ h1]; simp
    · rw [hfN i hi]
      have h1 := (E.symm ⟨i, hi⟩).property
      refine ⟨(hNv i hi).1, (hPv _ h1).1, hE' _, ?_, ?_⟩
      · exact prop_iff_not' (hNv i hi).2 (hPv _ h1).2
      · rw [hfP _ h1]; simp
  have hfix : ∀ i, ¬ (i ∈ P ∨ i ∈ N) → f i = i := by
    intro i hi
    push Not at hi
    simp only [f, dif_neg hi.1, dif_neg hi.2]
  have hswap : ∀ i, i ∈ P ∨ i ∈ N → ∀ Y ∈ S, (i ∈ Y ↔ f i ∉ Y) := by
    intro i hi Y hY
    obtain ⟨hv, hv', hm, hT, _⟩ := hpair i hi
    have h1 := hmemsig i hv Y hY
    have h2 := hmemsig (f i) hv' Y hY
    rw [hm] at h2
    exact prop3 h1 h2 hT
  have hne_fix : ∀ i, i ∈ P ∨ i ∈ N → f i ≠ i := by
    intro i hi heq
    have := (hpair i hi).2.2.2.1
    rw [heq] at this
    by_cases h : i ∈ T
    · exact this.mp h h
    · exact h (this.mpr h)
  have hnv : ∀ i, ¬ (i ∈ P ∨ i ∈ N) → ∀ Y ∈ S, (i ∈ Y ↔ i ∈ bot) := by
    intro i hi Y hY
    have hv : ¬ vary i := fun h => hi (hvPN i h)
    constructor
    · intro h; by_contra h'; exact hv ⟨Y, hY, bot, hbot, h, h'⟩
    · intro h; by_contra h'; exact hv ⟨bot, hbot, Y, hY, h, h'⟩
  refine ⟨f, bot, hcard bot hbot, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ P ∨ i ∈ N
    · exact (hpair i hi).2.2.2.2
    · rw [hfix i hi, hfix i hi]
  · intro i hi
    have hi' : i ∈ P ∨ i ∈ N := by
      by_contra h; exact hi (hfix i h)
    exact ⟨(hpair i hi').2.2.2.1, hswap i hi' bot hbot⟩
  · intro X hX i
    by_cases hi : i ∈ P ∨ i ∈ N
    · rw [if_neg (hne_fix i hi)]
      exact hswap i hi X hX
    · rw [if_pos (hfix i hi)]
      exact hnv i hi X hX

def isMin {n : Nat} (G : Finset (Fin n × Fin n)) (w : Fin n → Nat) (C : Finset (Fin n)) : Prop :=
  hit G C ∧ ∀ C', hit G C' → C.sum w ≤ C'.sum w

theorem opMJ_union {p : Nat} (T X Y : Finset (Fin p)) : opM T X Y ∪ opJ T X Y = X ∪ Y := by
  ext i; simp only [opM, opJ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem opMJ_inter {p : Nat} (T X Y : Finset (Fin p)) : opM T X Y ∩ opJ T X Y = X ∩ Y := by
  ext i; simp only [opM, opJ, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem opMJ_card {p : Nat} (T X Y : Finset (Fin p)) :
    (opM T X Y).card + (opJ T X Y).card = X.card + Y.card := by
  rw [← Finset.card_union_add_card_inter, ← Finset.card_union_add_card_inter X, opMJ_union,
    opMJ_inter]

theorem lattice_step {p q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (D S : Finset (Fin n))
    (hDS : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S))
    (hglob : ∀ C, isMin G w C → q ≤ (miss s C).card)
    (C C' : Finset (Fin n)) (hC : isMin G w C) (hC' : isMin G w C') (hD : C ∩ D = C' ∩ D)
    (hX : (miss s C).card = q) (hY : (miss s C').card = q) :
    isMin G w ((C ∩ C') ∪ ((C ∪ C') ∩ S)) ∧ ((C ∩ C') ∪ ((C ∪ C') ∩ S)) ∩ D = C ∩ D ∧
      miss s ((C ∩ C') ∪ ((C ∪ C') ∩ S)) =
        opM (Finset.univ.filter (fun i => s i ∈ S)) (miss s C) (miss s C') ∧
      (opM (Finset.univ.filter (fun i => s i ∈ S)) (miss s C) (miss s C')).card = q := by
  set J := (C ∩ C') ∪ ((C ∪ C') ∩ S) with hJ
  set M := (C ∩ C') ∪ ((C ∪ C') \ S) with hM
  set T := Finset.univ.filter (fun i => s i ∈ S) with hT
  have hDmem : ∀ x ∈ D, (x ∈ C ↔ x ∈ C') := by
    intro x hx
    constructor
    · intro h
      have : x ∈ C ∩ D := Finset.mem_inter.mpr ⟨h, hx⟩
      rw [hD] at this; exact (Finset.mem_inter.mp this).1
    · intro h
      have : x ∈ C' ∩ D := Finset.mem_inter.mpr ⟨h, hx⟩
      rw [← hD] at this; exact (Finset.mem_inter.mp this).1
  have hitJM : hit G J ∧ hit G M := by
    constructor
    all_goals
      intro e he
      have h1 := hC.1 e he
      have h2 := hC'.1 e he
      simp only [hJ, hM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases ha : e.1 ∈ D
      · have := hDmem _ ha
        tauto
      · by_cases hb : e.2 ∈ D
        · have := hDmem _ hb
          tauto
        · have := hDS e he ha hb
          tauto
  have hunion : J ∪ M = C ∪ C' := by
    ext x; simp only [hJ, hM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hinter : J ∩ M = C ∩ C' := by
    ext x; simp only [hJ, hM, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hw : J.sum w + M.sum w = C.sum w + C'.sum w := by
    rw [← Finset.sum_union_inter, hunion, hinter, Finset.sum_union_inter]
  have hJmin : J.sum w = C.sum w := by
    have := hC.2 J hitJM.1
    have := hC.2 M hitJM.2
    have := hC'.2 C hC.1
    have := hC.2 C' hC'.1
    omega
  have hMmin : M.sum w = C.sum w := by
    have := hC.2 J hitJM.1
    have := hC.2 M hitJM.2
    have := hC'.2 C hC.1
    have := hC.2 C' hC'.1
    omega
  have hJisMin : isMin G w J := ⟨hitJM.1, fun C'' h => hJmin ▸ hC.2 C'' h⟩
  have hMisMin : isMin G w M := ⟨hitJM.2, fun C'' h => hMmin ▸ hC.2 C'' h⟩
  have hmissJ : miss s J = opM T (miss s C) (miss s C') := by
    ext i
    simp only [miss, opM, hJ, hT, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hmissM : miss s M = opJ T (miss s C) (miss s C') := by
    ext i
    simp only [miss, opJ, hM, hT, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hcardsum : (opM T (miss s C) (miss s C')).card + (opJ T (miss s C) (miss s C')).card =
      (miss s C).card + (miss s C').card := by
    exact opMJ_card _ _ _
  have g1 := hglob J hJisMin
  have g2 := hglob M hMisMin
  rw [hmissJ] at g1
  rw [hmissM] at g2
  refine ⟨hJisMin, ?_, hmissJ, by omega⟩
  ext x
  simp only [hJ, Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1.1, h2⟩
    · have := hDmem x h2
      tauto
  · rintro ⟨h1, h2⟩
    have := hDmem x h2
    exact ⟨Or.inl ⟨h1, this.mp h1⟩, h2⟩

noncomputable def Fam {p q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (D U : Finset (Fin n)) : Finset (Finset (Fin p)) :=
  Finset.univ.filter (fun X => X.card = q ∧ (∀ C, isMin G w C → q ≤ (miss s C).card) ∧
    ∃ C, isMin G w C ∧ C ∩ D = U ∧ miss s C = X)

theorem host_group {p q n : Nat} (d : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (hs : Function.Injective s) (hw : ∀ i, w (s i) = 1) (D S : Finset (Fin n))
    (hDc : D.card ≤ d)
    (hDS : ∀ edge ∈ G, edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) :
    ∃ (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
      (anchor : Fin (2^d) → Finset (Fin p)),
      (∀ v, (anchor v).card = q) ∧ (∀ v i, f v (f v i) = i) ∧
      (∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v)) ∧
      ∀ Q : Finset (Fin p), Q.card = q →
        (∃ b, joined p G s w (AQ p q Q) ∅ b ∧ ¬ joined p G s w (A0 p q) ∅ b) →
        ∃ v, pat (f v) (anchor v) Q := by
  set T := Finset.univ.filter (fun i => s i ∈ S) with hT
  let Ul := D.powerset.toList
  let U : Fin (2^d) → Finset (Fin n) := fun v =>
    if h : v.val < Ul.length then Ul.get ⟨v.val, h⟩ else ∅
  obtain ⟨X0, _, _, hX0⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset
    (Finset.univ : Finset (Fin p))) (Nat.zero_le q) (by simpa using hqp)
  have hex : ∀ v : Fin (2^d), ∃ (f : Fin p → Fin p) (anchor : Finset (Fin p)),
      anchor.card = q ∧ (∀ i, f (f i) = i) ∧
      (∀ i, f i ≠ i → (i ∈ T ↔ f i ∉ T) ∧ (i ∈ anchor ↔ f i ∉ anchor)) ∧
      ∀ X ∈ Fam (q := q) G s w D (U v), pat f anchor X := by
    intro v
    by_cases hne : (Fam (q := q) G s w D (U v)).Nonempty
    · apply pair_lemma T _ hne
      · intro X hX
        exact (Finset.mem_filter.mp hX).2.1
      · intro X hX Y hY
        simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and] at hX hY ⊢
        obtain ⟨hXc, hglob, C, hC, hCD, hCX⟩ := hX
        obtain ⟨hYc, _, C', hC', hCD', hCY⟩ := hY
        subst hCX hCY
        have := lattice_step G s w D S hDS hglob C C' hC hC' (hCD.trans hCD'.symm) hXc hYc
        obtain ⟨h1, h2, h3, h4⟩ := this
        exact ⟨h4, hglob, _, h1, h2.trans hCD, h3⟩
    · refine ⟨id, X0, hX0, fun i => rfl, fun i h => absurd rfl h, ?_⟩
      intro X hX
      exact absurd ⟨X, hX⟩ hne
  choose f anchor h1 h2 h3 h4 using hex
  refine ⟨T, f, anchor, h1, h2, h3, ?_⟩
  intro Q hQ ⟨b, hb, hnb⟩
  obtain ⟨C, hC, hCmin, hCQ, hglob⟩ := detect hq G s w hs hw Q hQ b hb hnb
  have hCD : C ∩ D ∈ Ul := by
    rw [Finset.mem_toList, Finset.mem_powerset]
    exact Finset.inter_subset_right
  obtain ⟨idx, hidx⟩ := List.get_of_mem hCD
  have hlen : Ul.length = 2 ^ D.card := by
    simp only [Ul, Finset.length_toList, Finset.card_powerset]
  have hv : idx.val < 2 ^ d := by
    have : idx.val < 2 ^ D.card := lt_of_lt_of_eq idx.isLt hlen
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hDc)
  refine ⟨⟨idx.val, hv⟩, h4 _ Q ?_⟩
  simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hQ, fun C' hC' => hglob C' hC'.1 (hC'.2 C hC), C, ⟨hC, hCmin⟩, ?_, hCQ⟩
  simp only [U, dif_pos idx.isLt]
  exact hidx.symm

def hist (m : Nat) (o : Fin m → Option Nat) (j : Fin m) : List (Option Nat) :=
  ((List.finRange m).take j.val).map o

def noisyP (m e high low z : Nat) (v : Fin m → Nat) (o : Fin m → Option Nat) : Prop :=
  (Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ high ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ low

def groupedP (p q d e high k : Nat) : Prop :=
  ∃ (shore : Fin k → Finset (Fin p)) (f : Fin k → Fin (2^d) → Fin p → Fin p)
    (anchor : Fin k → Fin (2^d) → Finset (Fin p)),
    (∀ j v, (anchor j v).card = q) ∧
    (∀ j v i, f j v (f j v i) = i) ∧
    (∀ j v i, f j v i ≠ i →
      (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
    ∀ X : Finset (Fin p), X.card = q →
      min e high + 1 ≤ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X)).card

def build (ans : Nat → List (Option Nat) → Option Nat) : Nat → List (Option Nat)
  | 0 => []
  | j + 1 => build ans j ++ [ans j (build ans j)]

def seqA (ans : Nat → List (Option Nat) → Option Nat) (j : Nat) : Option Nat :=
  ans j (build ans j)

theorem build_eq (ans : Nat → List (Option Nat) → Option Nat) (j : Nat) :
    build ans j = List.ofFn (fun i : Fin j => seqA ans i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.ofFn_succ_last]
    show build ans j ++ [seqA ans j] = _
    rw [ih]
    rfl

theorem hist_seq (m : Nat) (ans : Nat → List (Option Nat) → Option Nat) (j : Fin m) :
    hist m (fun i => seqA ans i.val) j = build ans j.val := by
  rw [build_eq]
  apply List.ext_getElem
  · simp [hist]
  · intro i h1 h2
    simp [hist]

noncomputable def val (p : Nat) {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) : Nat :=
  Nat.find (⟨Finset.univ.sum w + Finset.univ.card, Finset.univ, Finset.univ,
    fun e _ => Or.inl (Finset.mem_univ _), fun e _ => Or.inl (Finset.mem_univ _),
    fun e _ => Or.inl (Finset.mem_univ _), le_refl _⟩ :
    ∃ b, joined p G s w A F b)

theorem joined_mono_b {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) {b b' : Nat}
    (h : joined p G s w A F b) (hb : b ≤ b') : joined p G s w A F b' := by
  obtain ⟨C, I, h1, h2, h3, h4⟩ := h
  exact ⟨C, I, h1, h2, h3, by omega⟩

theorem joined_iff_val {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    joined p G s w A F b ↔ val p G s w A F ≤ b := by
  constructor
  · intro h; exact Nat.find_min' _ h
  · intro h; exact joined_mono_b G s w A F (Nat.find_spec _) h

theorem val_mono_A {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A A' : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (hA : A' ⊆ A) : val p G s w A' F ≤ val p G s w A F := by
  rw [← joined_iff_val]
  exact joined_mono_A G s w A A' F hA _ ((joined_iff_val G s w A F _).mpr le_rfl)

theorem lower (p q m d e high low z : Nat) (hq : 0 < q) (hqp : q ≤ p)
    (n : List (Option Nat) → Nat) (G : (h : List (Option Nat)) → Finset (Fin (n h) × Fin (n h)))
    (s : (h : List (Option Nat)) → Fin p → Fin (n h)) (w : (h : List (Option Nat)) → Fin (n h) → Nat)
    (dec : (Fin m → Option Nat) → Nat)
    (hel : ∀ h, elig p (G h) (s h) (w h))
    (hDS : ∀ h, ∃ D S : Finset (Fin (n h)), D.card ≤ d ∧ ∀ edge ∈ G h,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S))
    (hdec : ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) →
      ∀ (o : Fin m → Option Nat) (v : Fin m → Nat),
        (∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j)) A F b ↔ v j ≤ b) →
        noisyP m e high low z v o → ∀ r : Nat, (dec o ≤ r ↔ safeAll p q A F r)) :
    ∃ k, k + min e low + z ≤ m ∧ groupedP p q d e high k := by
  set L := min e low with hL
  set Hh := min e high with hHh
  set k := m - z - L with hk
  let v0 : List (Option Nat) → Nat := fun h => val p (G h) (s h) (w h) (A0 p q) ∅
  let vQ : Finset (Fin p) → List (Option Nat) → Nat := fun Q h =>
    val p (G h) (s h) (w h) (AQ p q Q) ∅
  let ans0 : Nat → List (Option Nat) → Option Nat := fun j h =>
    if j < z then none else some (v0 h)
  let ansQ : Finset (Fin p) → Nat → List (Option Nat) → Option Nat := fun Q j h =>
    if j < z then none else if j < m - L then some (v0 h) else some (vQ Q h)
  have hbuild : ∀ Q j, j ≤ m - L → build (ansQ Q) j = build ans0 j := by
    intro Q j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [build]
      rw [ih (by omega)]
      simp only [ansQ, ans0, if_pos (show j < m - L by omega)]

  let mid : Fin k → List (Option Nat) := fun j' => build ans0 (z + j'.val)
  have hgrp : ∀ j' : Fin k, ∃ (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
      (anchor : Fin (2^d) → Finset (Fin p)),
      (∀ v, (anchor v).card = q) ∧ (∀ v i, f v (f v i) = i) ∧
      (∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore) ∧ (i ∈ anchor v ↔ f v i ∉ anchor v)) ∧
      ∀ Q : Finset (Fin p), Q.card = q →
        (∃ b, joined p (G (mid j')) (s (mid j')) (w (mid j')) (AQ p q Q) ∅ b ∧
          ¬ joined p (G (mid j')) (s (mid j')) (w (mid j')) (A0 p q) ∅ b) →
        ∃ v, pat (f v) (anchor v) Q := by
    intro j'
    obtain ⟨D, S, hDc, hds⟩ := hDS (mid j')
    exact host_group d hq hqp _ _ _ (hel _).2.1 (hel _).2.2 D S hDc hds
  choose shore f anchor g1 g2 g3 g4 using hgrp

  have hclaim : ∀ Q : Finset (Fin p), Q.card = q →
      Hh + 1 ≤ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) Q)).card := by
    intro Q hQ
    by_contra hlt
    push Not at hlt
    let o : Fin m → Option Nat := fun i => seqA (ansQ Q) i.val
    have hho : ∀ j : Fin m, hist m o j = build (ansQ Q) j.val := hist_seq m (ansQ Q)
    have ho : ∀ j : Fin m, o j = ansQ Q j.val (hist m o j) := by
      intro j; rw [hho]; rfl
    let V0 : Fin m → Nat := fun j => v0 (hist m o j)
    let VQ : Fin m → Nat := fun j => vQ Q (hist m o j)
    have hle : ∀ j, VQ j ≤ V0 j := fun j => val_mono_A _ _ _ _ _ _ (AQ_sub p q Q)
    have hF : ∀ edge ∈ (∅ : Finset (Fin q × Fin q)), edge.1 < edge.2 := by simp
    have hex0 : ∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j)) (A0 p q) ∅ b ↔
        V0 j ≤ b := fun j b => joined_iff_val _ _ _ _ _ b
    have hexQ : ∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j))
        (AQ p q Q) ∅ b ↔ VQ j ≤ b := fun j b => joined_iff_val _ _ _ _ _ b
    have hoz : ∀ j : Fin m, j.val < z → o j = none := by
      intro j h; rw [ho]; simp only [ansQ, if_pos h]
    have hom : ∀ j : Fin m, z ≤ j.val → j.val < m - L → o j = some (V0 j) := by
      intro j h1 h2; rw [ho]; simp only [ansQ, if_neg (not_lt.mpr h1), if_pos h2]; rfl
    have hol : ∀ j : Fin m, z ≤ j.val → m - L ≤ j.val → o j = some (VQ j) := by
      intro j h1 h2; rw [ho]; simp only [ansQ, if_neg (not_lt.mpr h1), if_neg (not_lt.mpr h2)]; rfl
    have hcases : ∀ j : Fin m, (j.val < z ∧ o j = none) ∨
        (z ≤ j.val ∧ j.val < m - L ∧ o j = some (V0 j)) ∨
        (z ≤ j.val ∧ m - L ≤ j.val ∧ o j = some (VQ j)) := by
      intro j
      by_cases h1 : j.val < z
      · exact Or.inl ⟨h1, hoz j h1⟩
      · push Not at h1
        by_cases h2 : j.val < m - L
        · exact Or.inr (Or.inl ⟨h1, h2, hom j h1 h2⟩)
        · push Not at h2
          exact Or.inr (Or.inr ⟨h1, h2, hol j h1 h2⟩)
    have hnone : (Finset.univ.filter (fun j : Fin m => o j = none)).card ≤ z := by
      have hsub : Finset.univ.filter (fun j : Fin m => o j = none) ⊆
          Finset.univ.filter (fun j : Fin m => j.val < z) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hcases j with h | h | h
        · exact h.1
        · rw [h.2.2] at hj; cases hj
        · rw [h.2.2] at hj; cases hj
      refine (Finset.card_le_card hsub).trans ?_
      have : (Finset.univ.filter (fun j : Fin m => j.val < z)).card ≤ (Finset.range z).card := by
        apply Finset.card_le_card_of_injOn (fun j => j.val)
        · intro j hj; simp at hj ⊢; exact hj
        · intro a _ b _ h; exact Fin.ext h
      simpa using this
    have hlast : (Finset.univ.filter (fun j : Fin m => m - L ≤ j.val)).card ≤ L := by
      have : (Finset.univ.filter (fun j : Fin m => m - L ≤ j.val)).card ≤
          (Finset.Ico (m - L) m).card := by
        apply Finset.card_le_card_of_injOn (fun j => j.val)
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Ico]
          rw [Finset.mem_coe, Finset.mem_filter] at hj
          exact ⟨hj.2, j.isLt⟩
        · intro a _ b _ h; exact Fin.ext h
      rw [Nat.card_Ico] at this; omega

    have hn0 : noisyP m e high low z V0 o := by
      refine ⟨hnone, ?_, ?_, ?_⟩
      · refine le_trans ?_ (hlast.trans (min_le_left _ _))
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rcases hcases j with h | h | h
        · exact absurd h.2 hj.1
        · exact absurd h.2.2 hj.2
        · exact h.2.1
      · apply le_trans _ (Nat.zero_le _)
        apply le_of_eq
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨b, hb, hlt'⟩
        rcases hcases j with h | h | h
        · rw [h.2] at hb; cases hb
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (lt_irrefl _)
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (not_lt.mpr (hle j))
      · refine le_trans ?_ (hlast.trans (min_le_right _ _))
        apply Finset.card_le_card
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨b, hb, hlt'⟩ := hj
        rcases hcases j with h | h | h
        · rw [h.2] at hb; cases hb
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (lt_irrefl _)
        · exact h.2.1

    have hwrongQ : Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (VQ j)) ⊆
        (Finset.univ.filter (fun j' : Fin k => ∃ v, pat (f j' v) (anchor j' v) Q)).image
          (fun j' : Fin k => (⟨z + j'.val, by omega⟩ : Fin m)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hcases j with h | ⟨hz, hm', hoj⟩ | h
      · exact absurd h.2 hj.1
      · have hne : V0 j ≠ VQ j := fun h => hj.2 (by rw [hoj, h])
        have hjk : j.val - z < k := by omega
        let j' : Fin k := ⟨j.val - z, hjk⟩
        have hmid : mid j' = hist m o j := by
          rw [hho]
          simp only [mid, j']
          rw [hbuild Q _ hm'.le]
          congr 1; omega
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨j', ?_, ?_⟩
        · apply g4 j' Q hQ
          refine ⟨VQ j, ?_, ?_⟩
          · rw [hmid]; exact (hexQ j _).mpr le_rfl
          · rw [hmid, hex0 j]
            have := hle j
            omega
        · apply Fin.ext; simp only [j']; omega
      · exact absurd h.2.2 hj.2
    have hnQ : noisyP m e high low z VQ o := by
      have hw : (Finset.univ.filter (fun j : Fin m => o j ≠ none ∧ o j ≠ some (VQ j))).card ≤ Hh :=
        (Finset.card_le_card hwrongQ).trans (Finset.card_image_le.trans (by omega))
      refine ⟨hnone, hw.trans (min_le_left _ _), ?_, ?_⟩
      · refine le_trans (Finset.card_le_card ?_) (hw.trans (min_le_right _ _))
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        obtain ⟨b, hb, hlt'⟩ := hj
        rw [hb]
        refine ⟨by simp, ?_⟩
        intro h
        simp only [Option.some.injEq] at h
        omega
      · apply le_trans _ (Nat.zero_le _)
        apply le_of_eq
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _ ⟨b, hb, hlt'⟩
        rcases hcases j with h | h | h
        · rw [h.2] at hb; cases hb
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (not_lt.mpr (hle j))
        · rw [h.2.2] at hb; cases hb; exact absurd hlt' (lt_irrefl _)
    have r0 := (hdec q (A0 p q) ∅ hF o V0 hex0 hn0 0).mpr (safe_A0 p q hqp)
    have rQ := (hdec q (AQ p q Q) ∅ hF o VQ hexQ hnQ 0).mp r0
    exact notsafe_AQ p q hq hqp Q hQ rQ
  obtain ⟨X0, _, _, hX0⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset
    (Finset.univ : Finset (Fin p))) (Nat.zero_le q) (by simpa using hqp)
  have hkpos : 0 < k := by
    have := hclaim X0 hX0
    have h2 := Finset.card_le_univ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X0))
    simp at h2
    omega
  refine ⟨k, by omega, shore, f, anchor, g1, g2, g3, hclaim⟩

abbrev Vt (p d : Nat) := Fin p ⊕ (Fin d × Fin 3) ⊕ (Fin (2^d) × Fin p × Fin 2)

def port {p d : Nat} (i : Fin p) : Vt p d := Sum.inl i
def sel {p d : Nat} (k : Fin d) (c : Fin 3) : Vt p d := Sum.inr (Sum.inl (k, c))
def gad {p d : Nat} (v : Fin (2^d)) (i : Fin p) (c : Fin 2) : Vt p d := Sum.inr (Sum.inr (v, i, c))

def pl {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (v : Fin (2^d))
    (i : Fin p) : Prop := f v i ≠ i ∧ i ∈ shore

def gS {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (v : Fin (2^d))
    (i : Fin p) (c : Fin 2) : Prop := c = 1 ∨ (¬ pl shore f v i ∧ i ∉ shore)

noncomputable def bitsOf {d : Nat} (v : Fin (2^d)) : Fin d → Fin 2 := finFunctionFinEquiv.symm v

noncomputable def sw {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) (i : Fin p) (c : Fin 2) (k : Fin d) : Vt p d :=
  if bitsOf v k = 1 then sel k 0 else sel k (if gS shore f v i c then 1 else 2)

def adj {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p)) (a b : Vt p d) : Prop :=
  (∃ v i, pl shore f v i ∧ a = port i ∧ b = gad v i 0) ∨
  (∃ v i, pl shore f v i ∧ a = gad v i 0 ∧ b = gad v i 1) ∨
  (∃ v i, pl shore f v i ∧ a = gad v i 1 ∧ b = port (f v i)) ∨
  (∃ v i, f v i = i ∧ i ∉ anchor v ∧ a = port i ∧ b = gad v i 0) ∨
  (∃ k c, c ≠ 0 ∧ a = sel k 0 ∧ b = sel k c) ∨
  (∃ v i c k, a = gad v i c ∧ b = sw shore f v i c k)

noncomputable def wt {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (W : Nat) : Vt p d → Nat
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl (_, c)) => if c = 0 then 2 * W else W
  | Sum.inr (Sum.inr (v, i, c)) => if c = 0 then 1 else if pl shore f v i then 1 else 0

def hitA {α : Type*} (R : α → α → Prop) (C : Finset α) : Prop := ∀ a b, R a b → a ∈ C ∨ b ∈ C

def joinedA (p : Nat) {α : Type*} {t : Nat} (R : α → α → Prop) (s : Fin p → α) (w : α → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ (C : Finset α) (I : Finset (Fin t)), hitA R C ∧ hit F I ∧
    (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

noncomputable def off {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) : Nat :=
  ∑ i : Fin p, (1 + if pl shore f v i then 1 else 0)

noncomputable def Wb (p d : Nat) : Nat := 2^d * (2 * p) + 1

noncomputable def Kc {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) : Nat :=
  2 * Wb p d * d + (∑ v : Fin (2^d), off shore f v) - p

theorem off_le {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) : off shore f v ≤ 2 * p := by
  unfold off
  calc ∑ i : Fin p, (1 + if pl shore f v i then 1 else 0) ≤ ∑ _i : Fin p, 2 := by
        apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
    _ = 2 * p := by simp [mul_comm]

theorem off_ge {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (v : Fin (2^d)) : off shore f v = p + ∑ i : Fin p, (if pl shore f v i then 1 else 0) := by
  unfold off
  rw [Finset.sum_add_distrib]
  simp

theorem sum_off_le {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) :
    ∑ v : Fin (2^d), off shore f v ≤ 2^d * (2 * p) := by
  calc ∑ v : Fin (2^d), off shore f v ≤ ∑ _v : Fin (2^d), 2 * p :=
        Finset.sum_le_sum (fun v _ => off_le shore f v)
    _ = 2^d * (2 * p) := by simp

theorem sum_decomp {p d : Nat} (w : Vt p d → Nat) (C : Finset (Vt p d)) :
    C.sum w = (∑ i : Fin p, if port i ∈ C then w (port i) else 0) +
      (∑ k : Fin d, ∑ c : Fin 3, if sel k c ∈ C then w (sel k c) else 0) +
      (∑ v : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
        if gad v i c ∈ C then w (gad v i c) else 0) := by
  have h1 : C.sum w = ∑ a : Vt p d, if a ∈ C then w a else 0 := by
    rw [Finset.sum_ite_mem]; simp
  rw [h1, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, add_assoc]
  congr 1
  congr 1
  apply Finset.sum_congr rfl; intro v _
  rw [Fintype.sum_prod_type]
  rfl

theorem pat_self {p : Nat} (f : Fin p → Fin p) (anchor : Finset (Fin p))
    (h : ∀ i, f i ≠ i → (i ∈ anchor ↔ f i ∉ anchor)) : pat f anchor anchor := by
  intro i
  split_ifs with hi
  · exact Iff.rfl
  · exact h i hi

theorem pat_card {p q : Nat} (f : Fin p → Fin p) (anchor X : Finset (Fin p))
    (hf : ∀ i, f (f i) = i)
    (ha : ∀ i, f i ≠ i → (i ∈ anchor ↔ f i ∉ anchor)) (hq : anchor.card = q)
    (hX : pat f anchor X) : X.card ≤ q := by
  rw [← hq]
  apply Finset.card_le_card_of_injOn (fun i => if i ∈ anchor then i else f i)
  · intro i hi
    simp only [Finset.mem_coe] at hi ⊢
    split_ifs with h
    · exact h
    · have hx := hX i
      by_cases hfi : f i = i
      · rw [if_pos hfi] at hx; exact absurd (hx.mp hi) h
      · exact (not_not.mp (fun h' => h ((ha i hfi).mpr h')))
  · intro i hi j hj hij
    simp only [Finset.mem_coe] at hi hj
    simp only at hij
    split_ifs at hij with h1 h2 h2
    · exact hij
    ·
      exfalso
      have hfj : f j ≠ j := by
        intro h; rw [h] at hij; subst hij; exact h2 h1
      have hx := hX j
      rw [if_neg hfj] at hx
      rw [← hij] at hx
      exact (hx.mp hj) hi
    · exfalso
      have hfi : f i ≠ i := by
        intro h; rw [h] at hij; subst hij; exact h1 h2
      have hx := hX i
      rw [if_neg hfi] at hx
      rw [hij] at hx
      exact (hx.mp hi) hj
    · have := congrArg f hij
      rwa [hf, hf] at this

theorem bitsOf_equiv {d : Nat} (β : Fin d → Fin 2) : bitsOf (finFunctionFinEquiv β) = β := by
  simp [bitsOf]

theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> simp

theorem fin3_cases (c : Fin 3) : c = 0 ∨ c = 1 ∨ c = 2 := by
  rcases c with ⟨c, hc⟩
  interval_cases c <;> simp

theorem sum_split_v {d : Nat} (g : Fin (2^d) → Nat) (v : Fin (2^d)) :
    ∑ w, g w = g v + ∑ w ∈ Finset.univ.erase v, g w :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm

theorem wt_port {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (W : Nat)
    (i : Fin p) : wt shore f W (port i) = 1 := rfl

theorem wt_sel {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (W : Nat)
    (k : Fin d) (c : Fin 3) : wt shore f W (sel k c) = if c = 0 then 2 * W else W := rfl

theorem wt_gad {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) (W : Nat)
    (v : Fin (2^d)) (i : Fin p) (c : Fin 2) :
    wt shore f W (gad v i c) = if c = 0 then 1 else if pl shore f v i then 1 else 0 := rfl

theorem vio_pair (a b g0 g1 : Prop) [Decidable a] [Decidable b] [Decidable g0] [Decidable g1] (e1 : a ∨ g0) (e2 : g0 ∨ g1) (e3 : g1 ∨ b) :
    1 + (if ¬ a ∧ ¬ b then 1 else 0) ≤ (if g0 then 1 else 0) + (if g1 then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases h0 : g0 <;> by_cases h1 : g1 <;> simp_all

theorem vio_pend (a g0 : Prop) [Decidable a] [Decidable g0] (e1 : a ∨ g0) :
    (if ¬ a then 1 else 0) ≤ (if g0 then 1 else 0) := by
  by_cases ha : a <;> by_cases h0 : g0 <;> simp_all

theorem ports_card {p d : Nat} (w : Vt p d → Nat) (hw : ∀ i, w (port i) = 1) (C : Finset (Vt p d)) :
    (∑ i : Fin p, if port i ∈ C then w (port i) else 0) =
      (Finset.univ.filter (fun i => port i ∈ C)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : port i ∈ C <;> simp [h, hw]

set_option maxHeartbeats 4000000 in
theorem sum_off_ge {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) :
    p ≤ ∑ v : Fin (2^d), off shore f v := by
  have := sum_split_v (off shore f) ⟨0, pow_pos (by norm_num) d⟩
  rw [off_ge] at this
  omega

theorem Kc_add {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) :
    Kc shore f + p = 2 * Wb p d * d + ∑ v : Fin (2^d), off shore f v := by
  have := sum_off_ge shore f
  unfold Kc
  omega

set_option maxHeartbeats 4000000 in
theorem gadget_up {p d t : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat)
    (v : Fin (2^d)) (X : Finset (Fin p)) (c : Nat) (hX : pat (f v) (anchor v) X)
    (hm : mr p X A F c) (hb : Kc shore f + c ≤ b) :
    joinedA p (adj shore f anchor) port (wt shore f (Wb p d)) A F b := by
  obtain ⟨C0, L0, I0, hI0, hXc, hA0, hc0⟩ := hm
  set Y := C0 ∪ L0 with hY
  let memC : Vt p d → Prop := fun a => match a with
    | Sum.inl i => i ∈ Y
    | Sum.inr (Sum.inl (k, c)) => if bitsOf v k = 1 then c = 0 else c ≠ 0
    | Sum.inr (Sum.inr (w', i, c)) => w' ≠ v ∨ (pl shore f v i ∧ (if i ∈ Y then c = 1 else c = 0))
  let Cα : Finset (Vt p d) := Finset.univ.filter memC
  have mport : ∀ i, port i ∈ Cα ↔ i ∈ Y := by intro i; simp [Cα, memC, port]
  have msel : ∀ k c, sel k c ∈ Cα ↔ (if bitsOf v k = 1 then c = 0 else c ≠ 0) := by
    intro k c; simp [Cα, memC, sel]
  have mgad : ∀ w' i c, gad w' i c ∈ Cα ↔
      (w' ≠ v ∨ (pl shore f v i ∧ (if i ∈ Y then c = 1 else c = 0))) := by
    intro w' i c; simp [Cα, memC, gad]
  have hnotX : ∀ i, i ∉ X → i ∈ Y := by
    intro i hi; rcases hXc i hi with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  refine ⟨Cα, I0, ?_, hI0, ?_, ?_⟩
  · intro a b hab
    rcases hab with ⟨v', i, hpl, rfl, rfl⟩ | ⟨v', i, hpl, rfl, rfl⟩ | ⟨v', i, hpl, rfl, rfl⟩ |
      ⟨v', i, hfix, hanc, rfl, rfl⟩ | ⟨k, c, hc, rfl, rfl⟩ | ⟨v', i, c, k, rfl, rfl⟩
    · by_cases hv : v' = v
      · subst hv
        by_cases hiY : i ∈ Y
        · exact Or.inl ((mport i).mpr hiY)
        · right; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
      · right; rw [mgad]; exact Or.inl hv
    · by_cases hv : v' = v
      · subst hv
        by_cases hiY : i ∈ Y
        · right; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
        · left; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
      · left; rw [mgad]; exact Or.inl hv
    · by_cases hv : v' = v
      · subst hv
        by_cases hiY : i ∈ Y
        · left; rw [mgad]; right; exact ⟨hpl, by simp [hiY]⟩
        · right; rw [mport]
          have hiX : i ∈ X := by
            by_contra h; exact hiY (hnotX i h)
          have := hX i
          rw [if_neg hpl.1] at this
          exact hnotX _ (this.mp hiX)
      · left; rw [mgad]; exact Or.inl hv
    · by_cases hv : v' = v
      · subst hv
        left; rw [mport]
        apply hnotX
        have := hX i
        rw [if_pos hfix] at this
        intro h; exact hanc (this.mp h)
      · right; rw [mgad]; exact Or.inl hv
    · by_cases hbit : bitsOf v k = 1
      · left; rw [msel, if_pos hbit]
      · right; rw [msel, if_neg hbit]; exact hc
    · by_cases hv : v' = v
      · subst hv
        right
        unfold sw
        by_cases hbit : bitsOf v' k = 1
        · rw [if_pos hbit, msel, if_pos hbit]
        · rw [if_neg hbit, msel, if_neg hbit]
          split_ifs <;> decide
      · left; rw [mgad]; exact Or.inl hv
  · intro e he
    rcases hA0 e he with h | h
    · left; rw [mport]; exact Finset.mem_union_left _ h
    · right; exact h
  ·
    have hsum := sum_decomp (wt shore f (Wb p d)) Cα
    have hports : (∑ i : Fin p, if port i ∈ Cα then wt shore f (Wb p d) (port i) else 0) =
        Y.card := by
      rw [ports_card _ (wt_port shore f _)]
      congr 1
      ext i; simp [mport]
    have hsel : (∑ k : Fin d, ∑ c : Fin 3, if sel k c ∈ Cα then wt shore f (Wb p d) (sel k c)
        else 0) = 2 * Wb p d * d := by
      have : ∀ k : Fin d, (∑ c : Fin 3, if sel k c ∈ Cα then wt shore f (Wb p d) (sel k c)
          else 0) = 2 * Wb p d := by
        intro k
        rw [Fin.sum_univ_three]
        simp only [msel]
        by_cases hbit : bitsOf v k = 1
        · simp [hbit, sel, wt]
        · simp [hbit, sel, wt]; ring
      rw [Finset.sum_congr rfl (fun k _ => this k)]
      simp [mul_comm]
    have hgad : (∑ w' : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
        if gad w' i c ∈ Cα then wt shore f (Wb p d) (gad w' i c) else 0) + p =
        ∑ w', off shore f w' := by
      rw [sum_split_v _ v, sum_split_v (off shore f) v, off_ge shore f v]
      have hrest : ∀ w' ∈ Finset.univ.erase v, (∑ i : Fin p, ∑ c : Fin 2,
          if gad w' i c ∈ Cα then wt shore f (Wb p d) (gad w' i c) else 0) = off shore f w' := by
        intro w' hw'
        have hne : w' ≠ v := Finset.ne_of_mem_erase hw'
        unfold off
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_two]
        simp only [mgad, hne, ne_eq, not_false_eq_true, true_or, if_true]
        simp [gad, wt]
      have hv : (∑ i : Fin p, ∑ c : Fin 2,
          if gad v i c ∈ Cα then wt shore f (Wb p d) (gad v i c) else 0) =
          ∑ i : Fin p, (if pl shore f v i then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_two]
        simp only [mgad, ne_eq, not_true_eq_false, false_or]
        by_cases hp : pl shore f v i
        · by_cases hiY : i ∈ Y
          · simp [hp, hiY, gad, wt]
          · simp [hp, hiY, gad, wt]
        · simp [hp]
      rw [Finset.sum_congr rfl hrest, hv]
      ring
    have hY : Y.card ≤ C0.card + L0.card := Finset.card_union_le _ _
    have hoffv : p ≤ ∑ w', off shore f w' := by
      rw [sum_split_v (off shore f) v, off_ge shore f v]; omega
    unfold Kc at hb
    omega

set_option maxHeartbeats 4000000 in
theorem gadget_down {p q d t : Nat} (hp : 0 < p) (shore : Finset (Fin p))
    (f : Fin (2^d) → Fin p → Fin p) (anchor : Fin (2^d) → Finset (Fin p))
    (hf : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore))
    (ha : ∀ v i, f v i ≠ i → (i ∈ anchor v ↔ f v i ∉ anchor v))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat)
    (hj : joinedA p (adj shore f anchor) port (wt shore f (Wb p d)) A F b) :
    ∃ v X c, pat (f v) (anchor v) X ∧ mr p X A F c ∧ Kc shore f + c ≤ b := by
  obtain ⟨C, I, hC, hI, hA, hcost⟩ := hj
  set W := Wb p d with hW
  have hsum := sum_decomp (wt shore f W) C
  set Y := Finset.univ.filter (fun i => port i ∈ C) with hY
  have hports : (∑ i : Fin p, if port i ∈ C then wt shore f W (port i) else 0) = Y.card := by
    exact ports_card _ (wt_port shore f _) C
  have hselk : ∀ k : Fin d, 2 * W ≤ ∑ c : Fin 3, if sel k c ∈ C then wt shore f W (sel k c)
      else 0 := by
    intro k
    rw [Fin.sum_univ_three]
    have e1 := hC (sel k 0) (sel k 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 1, by decide, rfl, rfl⟩)))))
    have e2 := hC (sel k 0) (sel k 2) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, 2, by decide, rfl, rfl⟩)))))
    simp only [wt_sel]
    by_cases h0 : sel k 0 ∈ C
    · simp only [h0, if_true]
      split_ifs <;> simp_all <;> omega
    · have h1 : sel k 1 ∈ C := e1.resolve_left h0
      have h2 : sel k 2 ∈ C := e2.resolve_left h0
      simp only [h0, h1, h2, if_true, if_false]
      simp; omega
  have hoffsum := sum_off_le shore f
  have hgad_nonneg : 0 ≤ (∑ w' : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
      if gad w' i c ∈ C then wt shore f W (gad w' i c) else 0) := Nat.zero_le _
  by_cases himp : ∃ k, sel k 0 ∈ C ∧ (sel k 1 ∈ C ∨ sel k 2 ∈ C)
  · obtain ⟨k0, hk0, hk1⟩ := himp
    have hselk0 : 3 * W ≤ ∑ c : Fin 3, if sel k0 c ∈ C then wt shore f W (sel k0 c) else 0 := by
      rw [Fin.sum_univ_three]
      simp only [hk0, if_true, wt_sel]
      rcases hk1 with h | h
      · simp only [h, if_true]; split_ifs <;> simp_all <;> omega
      · simp only [h, if_true]; split_ifs <;> simp_all <;> omega
    have hseltot : 2 * W * d + W ≤ ∑ k : Fin d, ∑ c : Fin 3,
        if sel k c ∈ C then wt shore f W (sel k c) else 0 := by
      calc 2 * W * d + W = ∑ k : Fin d, (2 * W + if k = k0 then W else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [mul_comm]
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro k _
            by_cases hk : k = k0
            · subst hk; simp only [if_true]; omega
            · simp only [hk, if_false]; have := hselk k; omega
    refine ⟨⟨0, pow_pos (by norm_num) d⟩, anchor _, p + I.card,
      pat_self _ _ (ha _), ⟨Finset.univ, ∅, I, hI, fun i _ => Or.inl (Finset.mem_univ i),
        fun e _ => Or.inl (Finset.mem_univ _), by simp⟩, ?_⟩
    unfold Kc
    rw [← hW]
    have : W = 2^d * (2 * p) + 1 := rfl
    have : p ≤ 2^d * (2 * p) := by
      have : 1 ≤ 2^d := Nat.one_le_two_pow
      nlinarith
    omega
  · push Not at himp
    let β : Fin d → Fin 2 := fun k => if sel k 0 ∈ C then 1 else 0
    let v : Fin (2^d) := finFunctionFinEquiv β
    have hbits : bitsOf v = β := bitsOf_equiv β
    have hseltot : 2 * W * d ≤ ∑ k : Fin d, ∑ c : Fin 3,
        if sel k c ∈ C then wt shore f W (sel k c) else 0 := by
      calc 2 * W * d = ∑ _k : Fin d, 2 * W := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun k _ => hselk k)

    have hforced : ∀ w', w' ≠ v → ∀ i c, gad w' i c ∈ C := by
      intro w' hw' i c
      have hk : ∃ k, bitsOf w' k ≠ β k := by
        by_contra h
        push Not at h
        apply hw'
        apply finFunctionFinEquiv.symm.injective
        rw [show finFunctionFinEquiv.symm v = β from hbits]
        exact funext h
      obtain ⟨k, hk⟩ := hk
      have e := hC (gad w' i c) (sw shore f w' i c k)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w', i, c, k, rfl, rfl⟩)))))
      rcases e with e | e
      · exact e
      · exfalso
        unfold sw at e
        by_cases hb1 : bitsOf w' k = 1
        · rw [if_pos hb1] at e
          have : β k = 1 := by simp only [β, e, if_true]
          exact hk (hb1.trans this.symm)
        · rw [if_neg hb1] at e
          have hb0 : β k ≠ 0 := by
            intro h0; apply hk; rw [h0]
            rcases fin2_cases (bitsOf w' k) with h | h
            · exact h
            · exact absurd h hb1
          have hs0 : sel k 0 ∈ C := by
            by_contra hs; exact hb0 (by simp only [β, hs, if_false])
          have := himp k hs0
          split_ifs at e
          · exact this.1 e
          · exact this.2 e
    have hrest : ∀ w' ∈ Finset.univ.erase v, (∑ i : Fin p, ∑ c : Fin 2,
        if gad w' i c ∈ C then wt shore f W (gad w' i c) else 0) = off shore f w' := by
      intro w' hw'
      have hne : w' ≠ v := Finset.ne_of_mem_erase hw'
      unfold off
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp only [hforced w' hne, if_true]
      simp [gad, wt]

    let viol : Fin p → Nat := fun i =>
      if pl shore f v i then (if port i ∉ C ∧ port (f v i) ∉ C then 1 else 0)
      else if f v i = i ∧ i ∉ anchor v then (if port i ∉ C then 1 else 0) else 0
    have hvgad : ∑ i : Fin p, ((if pl shore f v i then 1 else 0) + viol i) ≤
        ∑ i : Fin p, ∑ c : Fin 2, if gad v i c ∈ C then wt shore f W (gad v i c) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Fin.sum_univ_two]
      by_cases hp : pl shore f v i
      · have e1 := hC (port i) (gad v i 0) (Or.inl ⟨v, i, hp, rfl, rfl⟩)
        have e2 := hC (gad v i 0) (gad v i 1) (Or.inr (Or.inl ⟨v, i, hp, rfl, rfl⟩))
        have e3 := hC (gad v i 1) (port (f v i)) (Or.inr (Or.inr (Or.inl ⟨v, i, hp, rfl, rfl⟩)))
        have hw0 : wt shore f W (gad v i 0) = 1 := by rw [wt_gad]; simp
        have hw1 : wt shore f W (gad v i 1) = 1 := by rw [wt_gad]; simp [hp]
        simp only [viol, if_pos hp]
        have := vio_pair _ _ _ _ e1 e2 e3
        split_ifs at this ⊢ <;> simp_all
      · simp only [viol, hp, if_false]
        by_cases hfx : f v i = i ∧ i ∉ anchor v
        · have e1 := hC (port i) (gad v i 0) (Or.inr (Or.inr (Or.inr (Or.inl ⟨v, i, hfx.1, hfx.2, rfl, rfl⟩))))
          have hw0 : wt shore f W (gad v i 0) = 1 := by rw [wt_gad]; simp
          rw [if_pos hfx]
          have := vio_pend _ _ e1
          have h2 : 0 ≤ (if gad v i 1 ∈ C then wt shore f W (gad v i 1) else 0) := Nat.zero_le _
          rw [hw0]
          omega
        · simp only [hfx, if_false]
          omega

    let X : Finset (Fin p) := Finset.univ.filter (fun i =>
      if f v i = i then i ∈ anchor v else if i ∈ shore then (i ∉ Y ∧ f v i ∈ Y)
      else ¬ (f v i ∉ Y ∧ i ∈ Y))
    have hmemX : ∀ i, i ∈ X ↔ (if f v i = i then i ∈ anchor v else if i ∈ shore then
        (i ∉ Y ∧ f v i ∈ Y) else ¬ (f v i ∉ Y ∧ i ∈ Y)) := by
      intro i; simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    have hXpat : pat (f v) (anchor v) X := by
      intro i
      by_cases hfi : f v i = i
      · rw [if_pos hfi, hmemX, if_pos hfi]
      · rw [if_neg hfi]
        have hffi : f v (f v i) = i := hf v i
        have hfne : f v (f v i) ≠ f v i := by rw [hffi]; exact fun h => hfi h.symm
        have hs := hsh v i hfi
        rw [hmemX, hmemX, if_neg hfi, if_neg hfne, hffi]
        by_cases hi : i ∈ shore
        · have : f v i ∉ shore := hs.mp hi
          rw [if_pos hi, if_neg this]
          exact not_not.symm
        · have : f v i ∈ shore := by by_contra h; exact hi (hs.mpr h)
          rw [if_neg hi, if_pos this]
    obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Fin p), Z = (Finset.univ \ X) \ Y := ⟨_, rfl⟩
    have hZviol : Z.card ≤ ∑ i : Fin p, viol i := by
      have hsub : Z ⊆ Finset.univ.filter (fun i => viol i = 1) := by
        intro i hi
        rw [hZ, Finset.mem_sdiff, Finset.mem_sdiff, hmemX] at hi
        have hiY' : port i ∉ C := by
          intro h; exact hi.2 (by simp [Y, h])
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨⟨_, hiX⟩, hiY⟩ := hi
        by_cases hfi : f v i = i
        · rw [if_pos hfi] at hiX
          have hp : ¬ pl shore f v i := fun h => h.1 hfi
          simp only [viol, hp, if_false, hfi, hiX, not_false_eq_true, and_self, if_true, hiY']
        · rw [if_neg hfi] at hiX
          by_cases hs : i ∈ shore
          · rw [if_pos hs] at hiX
            have hp : pl shore f v i := ⟨hfi, hs⟩
            have : port (f v i) ∉ C := by
              intro h; exact hiX ⟨hiY, by simp [Y, h]⟩
            simp only [viol, hp, if_true, hiY', this, not_false_eq_true, and_self]
          · rw [if_neg hs] at hiX
            exfalso
            exact hiX (fun h => hiY h.2)
      refine (Finset.card_le_card hsub).trans ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · omega
      · omega
    have hmr : mr p X A F ((Y ∪ Z).card + I.card) := by
      refine ⟨Y ∪ Z, ∅, I, hI, ?_, ?_, by simp⟩
      · intro i hi
        left
        by_cases hiY : i ∈ Y
        · exact Finset.mem_union_left _ hiY
        · exact Finset.mem_union_right _ (by simp [hZ, hi, hiY])
      · intro e he
        rcases hA e he with h | h
        · left; exact Finset.mem_union_left _ (by simp [Y, h])
        · right; exact h
    refine ⟨v, X, _, hXpat, hmr, ?_⟩
    have hU := Finset.card_union_le Y Z
    have hgsplit : (∑ w' : Fin (2^d), ∑ i : Fin p, ∑ c : Fin 2,
        if gad w' i c ∈ C then wt shore f W (gad w' i c) else 0) =
        (∑ i : Fin p, ∑ c : Fin 2, if gad v i c ∈ C then wt shore f W (gad v i c) else 0) +
        ∑ w' ∈ Finset.univ.erase v, off shore f w' := by
      rw [sum_split_v _ v, Finset.sum_congr rfl hrest]
    have hoffs : (∑ w' : Fin (2^d), off shore f w') =
        off shore f v + ∑ w' ∈ Finset.univ.erase v, off shore f w' := sum_split_v _ v
    rw [off_ge shore f v] at hoffs
    have hsplit2 : ∑ i : Fin p, ((if pl shore f v i then 1 else 0) + viol i) =
        ∑ i : Fin p, (if pl shore f v i then 1 else 0) + ∑ i : Fin p, viol i :=
      Finset.sum_add_distrib
    have hK := Kc_add shore f
    rw [← hW] at hK
    omega

def orient {n : Nat} (x y : Fin n) : Fin n × Fin n := if x < y then (x, y) else (y, x)

theorem orient_mem {n : Nat} (x y : Fin n) (C : Finset (Fin n)) :
    ((orient x y).1 ∈ C ∨ (orient x y).2 ∈ C) ↔ (x ∈ C ∨ y ∈ C) := by
  unfold orient; split_ifs <;> simp [or_comm]

theorem orient_lt {n : Nat} (x y : Fin n) (h : x ≠ y) : (orient x y).1 < (orient x y).2 := by
  unfold orient; split_ifs with h'
  · exact h'
  · simp only; exact lt_of_le_of_ne (not_lt.mp h') (Ne.symm h)

noncomputable def tG {α : Type*} [Fintype α] (R : α → α → Prop) :
    Finset (Fin (Fintype.card α) × Fin (Fintype.card α)) :=
  (Finset.univ.filter (fun ab : α × α => R ab.1 ab.2)).image
    (fun ab => orient (Fintype.equivFin α ab.1) (Fintype.equivFin α ab.2))

theorem mem_tG {α : Type*} [Fintype α] (R : α → α → Prop) (edge) :
    edge ∈ tG R ↔ ∃ a b, R a b ∧ edge = orient (Fintype.equivFin α a) (Fintype.equivFin α b) := by
  simp only [tG, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact ⟨a, b, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩; exact ⟨a, b, h, rfl⟩

theorem transport {p t : Nat} {α : Type*} [Fintype α] (R : α → α → Prop) (sα : Fin p → α)
    (wα : α → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) :
    joined p (tG R) (fun i => Fintype.equivFin α (sα i)) (fun x => wα ((Fintype.equivFin α).symm x))
      A F b ↔ joinedA p R sα wα A F b := by
  set e := Fintype.equivFin α with he
  constructor
  · rintro ⟨C, I, hC, hI, hA, hb⟩
    refine ⟨C.map e.symm.toEmbedding, I, ?_, hI, ?_, ?_⟩
    · intro a b hab
      have := hC _ ((mem_tG R _).mpr ⟨a, b, hab, rfl⟩)
      rw [orient_mem] at this
      simp only [Finset.mem_map_equiv, Equiv.symm_symm]
      exact this
    · intro x hx
      rcases hA x hx with h | h
      · left; simp only [Finset.mem_map_equiv, Equiv.symm_symm]; exact h
      · right; exact h
    · rw [Finset.sum_map]; exact hb
  · rintro ⟨C, I, hC, hI, hA, hb⟩
    refine ⟨C.map e.toEmbedding, I, ?_, hI, ?_, ?_⟩
    · intro edge hedge
      obtain ⟨a, b, hab, rfl⟩ := (mem_tG R _).mp hedge
      rw [orient_mem]
      simp only [Finset.mem_map_equiv, he, Equiv.symm_apply_apply]
      exact hC a b hab
    · intro x hx
      rcases hA x hx with h | h
      · left; simp only [Finset.mem_map_equiv]; simpa using h
      · right; exact h
    · rw [Finset.sum_map]; simpa using hb

theorem transport_elig {p : Nat} {α : Type*} [Fintype α] (R : α → α → Prop) (sα : Fin p → α)
    (wα : α → Nat) (hloop : ∀ a b, R a b → a ≠ b) (hs : Function.Injective sα)
    (hw : ∀ i, wα (sα i) = 1) :
    elig p (tG R) (fun i => Fintype.equivFin α (sα i))
      (fun x => wα ((Fintype.equivFin α).symm x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro edge hedge
    obtain ⟨a, b, hab, rfl⟩ := (mem_tG R _).mp hedge
    apply orient_lt
    intro h
    exact hloop a b hab ((Fintype.equivFin α).injective h)
  · intro i j h
    exact hs ((Fintype.equivFin α).injective h)
  · intro i; simp [hw]

theorem transport_bip {α : Type*} [Fintype α] (R : α → α → Prop) (D S : Finset α)
    (hb : ∀ a b, R a b → a ∉ D → b ∉ D → (a ∈ S ↔ b ∉ S)) :
    ∀ edge ∈ tG R, edge.1 ∉ D.map (Fintype.equivFin α).toEmbedding →
      edge.2 ∉ D.map (Fintype.equivFin α).toEmbedding →
      (edge.1 ∈ S.map (Fintype.equivFin α).toEmbedding ↔
        edge.2 ∉ S.map (Fintype.equivFin α).toEmbedding) := by
  intro edge hedge
  obtain ⟨a, b, hab, rfl⟩ := (mem_tG R _).mp hedge
  simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  unfold orient
  split_ifs
  · simp only [Equiv.symm_apply_apply]
    exact hb a b hab
  · simp only [Equiv.symm_apply_apply]
    intro h1 h2
    have := hb a b hab h2 h1
    tauto

def gSA {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p) : Vt p d → Prop
  | Sum.inl i => i ∈ shore
  | Sum.inr (Sum.inl (_, c)) => c = 2
  | Sum.inr (Sum.inr (v, i, c)) => gS shore f v i c

theorem adj_loop {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p)) (a b : Vt p d) (h : adj shore f anchor a b) : a ≠ b := by
  rcases h with ⟨v, i, _, rfl, rfl⟩ | ⟨v, i, _, rfl, rfl⟩ | ⟨v, i, _, rfl, rfl⟩ |
    ⟨v, i, _, _, rfl, rfl⟩ | ⟨k, c, hc, rfl, rfl⟩ | ⟨v, i, c, k, rfl, rfl⟩
  · simp [port, gad]
  · simp [gad]
  · simp [port, gad]
  · simp [port, gad]
  · simp [sel]; exact fun h => hc h.symm
  · unfold sw; split_ifs <;> simp [sel, gad]

theorem adj_bip {p d : Nat} (shore : Finset (Fin p)) (f : Fin (2^d) → Fin p → Fin p)
    (anchor : Fin (2^d) → Finset (Fin p))
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore)) (a b : Vt p d)
    (h : adj shore f anchor a b)
    (ha : a ∉ Finset.univ.image (fun k : Fin d => (sel k 0 : Vt p d)))
    (hb : b ∉ Finset.univ.image (fun k : Fin d => (sel k 0 : Vt p d))) :
    (a ∈ Finset.univ.filter (gSA shore f) ↔ b ∉ Finset.univ.filter (gSA shore f)) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h with ⟨v, i, hpl, rfl, rfl⟩ | ⟨v, i, hpl, rfl, rfl⟩ | ⟨v, i, hpl, rfl, rfl⟩ |
    ⟨v, i, hfix, _, rfl, rfl⟩ | ⟨k, c, hc, rfl, rfl⟩ | ⟨v, i, c, k, rfl, rfl⟩
  · simp only [gSA, port, gad, gS]
    have := hpl.2
    simp [hpl, this]
  · simp only [gSA, gad, gS]; simp [hpl]
  · simp only [gSA, gad, gS, port]
    have := (hsh v i hpl.1).mp hpl.2
    simp [this]
  · simp only [gSA, gad, gS, port, pl]
    simp [hfix]
  · exfalso; apply ha; simp
  · unfold sw at hb ⊢
    split_ifs at hb ⊢ with h1 h2
    · exfalso; apply hb; simp
    · simp only [gSA, gad, sel]; simp [h2]
    · simp only [gSA, gad, sel]; simp [h2]

theorem card_Vt (p d : Nat) : Fintype.card (Vt p d) ≤ 5*d+4*p+2+(3*p+1)*2^d := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.one_le_two_pow (n := d)]

theorem group_host {p d : Nat} (hp : 0 < p) (shore : Finset (Fin p))
    (f : Fin (2^d) → Fin p → Fin p) (anchor : Fin (2^d) → Finset (Fin p))
    (hf : ∀ v i, f v (f v i) = i)
    (hsh : ∀ v i, f v i ≠ i → (i ∈ shore ↔ f v i ∉ shore))
    (ha : ∀ v i, f v i ≠ i → (i ∈ anchor v ↔ f v i ∉ anchor v)) :
    ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
      elig p G s w ∧ n ≤ 5*d+4*p+2+(3*p+1)*2^d ∧
      (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat),
        joined p G s w A F b ↔ ∃ v X c, pat (f v) (anchor v) X ∧ mr p X A F c ∧
          Kc shore f + c ≤ b := by
  let R := adj shore f anchor
  let wα := wt shore f (Wb p d)
  refine ⟨Fintype.card (Vt p d), tG R, fun i => Fintype.equivFin _ (port i),
    fun x => wα ((Fintype.equivFin _).symm x), ?_, card_Vt p d, ?_, ?_⟩
  · apply transport_elig R port wα (adj_loop shore f anchor)
    · intro i j h; simpa [port] using h
    · intro i; rfl
  · refine ⟨(Finset.univ.image (fun k : Fin d => (sel k 0 : Vt p d))).map
      (Fintype.equivFin _).toEmbedding,
      (Finset.univ.filter (gSA shore f)).map (Fintype.equivFin _).toEmbedding, ?_, ?_⟩
    · rw [Finset.card_map]
      exact Finset.card_image_le.trans (by simp)
    · exact transport_bip R _ _ (adj_bip shore f anchor hsh)
  · intro t A F b
    rw [transport]
    constructor
    · exact gadget_down (q := 0) hp shore f anchor hf hsh ha A F b
    · rintro ⟨v, X, c, h1, h2, h3⟩
      exact gadget_up shore f anchor A F b v X c h1 h2 h3

abbrev St (k : Nat) := (Fin k → Nat) × (Fin k → Nat) × Nat × Nat

noncomputable def am {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (cur : Fin k → Nat) :
    Fin k :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun j => score j (cur j))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)

theorem am_spec {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (cur : Fin k → Nat)
    (j : Fin k) : score j (cur j) ≤ score (am hk score cur) (cur (am hk score cur)) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun j => score j (cur j))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩)).2 j (Finset.mem_univ _)

noncomputable def tgt {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k) : Fin k :=
  if h : st.2.2.1 < k then ⟨st.2.2.1, h⟩ else am hk score st.1

noncomputable def step {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k) :
    Option Nat → St k
  | none => (st.1, st.2.1, st.2.2.1, st.2.2.2 + 1)
  | some b => (Function.update st.1 (tgt hk score st) b,
      Function.update st.2.1 (tgt hk score st) st.2.2.2, st.2.2.1 + 1, st.2.2.2 + 1)

def init (k : Nat) : St k := (fun _ => 0, fun _ => 0, 0, 0)

noncomputable def stOf {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat)
    (h : List (Option Nat)) : St k :=
  h.foldl (step hk score) (init k)

noncomputable def maxsc {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k) : Nat :=
  score (am hk score st.1) (st.1 (am hk score st.1))

def pre (m : Nat) (o : Fin m → Option Nat) (i : Nat) : List (Option Nat) :=
  ((List.finRange m).take i).map o

noncomputable def decA {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m L : Nat)
    (o : Fin m → Option Nat) : Nat :=
  if h : ((Finset.range (m+1)).filter (fun i => k ≤ (stOf hk score (pre m o i)).2.2.1 ∧
      (stOf hk score (pre m o i)).2.2.1 ≤ k + L)).Nonempty then
    ((Finset.range (m+1)).filter (fun i => k ≤ (stOf hk score (pre m o i)).2.2.1 ∧
      (stOf hk score (pre m o i)).2.2.1 ≤ k + L)).inf' h
      (fun i => maxsc hk score (stOf hk score (pre m o i)))
  else 0

def oN (m : Nat) (o : Fin m → Option Nat) (j : Nat) : Option Nat :=
  if h : j < m then o ⟨j, h⟩ else none

theorem pre_succ (m : Nat) (o : Fin m → Option Nat) (i : Nat) (hi : i < m) :
    pre m o (i + 1) = pre m o i ++ [oN m o i] := by
  unfold pre oN
  rw [dif_pos hi, List.take_succ]
  have hl : i < (List.finRange m).length := by simpa using hi
  rw [List.getElem?_eq_getElem hl]
  simp

theorem st_succ {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i < m) :
    stOf hk score (pre m o (i + 1)) = step hk score (stOf hk score (pre m o i)) (oN m o i) := by
  rw [pre_succ m o i hi]
  unfold stOf
  rw [List.foldl_append]
  rfl

theorem ivt (g : Nat → Nat) (h0 : g 0 = 0) (hs : ∀ i, g (i + 1) ≤ g i + 1) (M c : Nat)
    (hM : c ≤ g M) : ∃ i ≤ M, g i = c := by
  induction M with
  | zero => exact ⟨0, le_rfl, by omega⟩
  | succ M ih =>
    by_cases h : c ≤ g M
    · obtain ⟨i, hi, hgi⟩ := ih h
      exact ⟨i, by omega, hgi⟩
    · have := hs M
      exact ⟨M + 1, le_rfl, by omega⟩

noncomputable def sg {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) : St k := stOf hk score (pre m o i)

theorem sg_none {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i < m) (h : oN m o i = none) :
    sg hk score m o (i+1) = ((sg hk score m o i).1, (sg hk score m o i).2.1,
      (sg hk score m o i).2.2.1, (sg hk score m o i).2.2.2 + 1) := by
  unfold sg; rw [st_succ hk score m o i hi, h]; rfl

theorem sg_some {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i < m) (b : Nat) (h : oN m o i = some b) :
    sg hk score m o (i+1) =
      (Function.update (sg hk score m o i).1 (tgt hk score (sg hk score m o i)) b,
       Function.update (sg hk score m o i).2.1 (tgt hk score (sg hk score m o i))
         (sg hk score m o i).2.2.2,
       (sg hk score m o i).2.2.1 + 1, (sg hk score m o i).2.2.2 + 1) := by
  unfold sg; rw [st_succ hk score m o i hi, h]; rfl

theorem sg_big {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : m ≤ i) :
    sg hk score m o i = sg hk score m o m := by
  unfold sg pre
  rw [List.take_of_length_le (by simpa using hi), List.take_of_length_le (by simp)]

theorem sg_zero {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) : sg hk score m o 0 = init k := by
  unfold sg pre stOf; simp

theorem cnt_step {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) :
    (sg hk score m o (i+1)).2.2.1 = (sg hk score m o i).2.2.1 +
      (if i < m ∧ oN m o i ≠ none then 1 else 0) := by
  by_cases hi : i < m
  · cases h : oN m o i with
    | none => rw [sg_none hk score m o i hi h]; simp
    | some b => rw [sg_some hk score m o i hi b h]; simp [hi]
  · rw [sg_big hk score m o (i+1) (by omega), sg_big hk score m o i (by omega)]
    simp [hi]

theorem cnt_mono {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i i' : Nat) (h : i ≤ i') :
    (sg hk score m o i).2.2.1 ≤ (sg hk score m o i').2.2.1 := by
  induction i' with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · have := ih (by omega); rw [cnt_step]; omega
    · subst h'; exact le_rfl

theorem len_eq {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i ≤ m) : (sg hk score m o i).2.2.2 = i := by
  induction i with
  | zero => rw [sg_zero]; rfl
  | succ i ih =>
    cases h : oN m o i with
    | none => rw [sg_none hk score m o i (by omega) h]; simp [ih (by omega)]
    | some b => rw [sg_some hk score m o i (by omega) b h]; simp [ih (by omega)]

theorem cnt_total {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i ≤ m) :
    (sg hk score m o i).2.2.1 = (Finset.univ.filter (fun j : Fin m => j.val < i ∧ o j ≠ none)).card := by
  induction i with
  | zero => rw [sg_zero]; simp [init]
  | succ i ih =>
    rw [cnt_step, ih (by omega)]
    have hi' : i < m := by omega
    have : Finset.univ.filter (fun j : Fin m => j.val < i + 1 ∧ o j ≠ none) =
        Finset.univ.filter (fun j : Fin m => j.val < i ∧ o j ≠ none) ∪
        (if o ⟨i, hi'⟩ ≠ none then {⟨i, hi'⟩} else ∅) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      split_ifs with hh
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h3 | h3
          · exact Or.inl ⟨h3, h2⟩
          · exact Or.inr (Fin.ext h3)
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by simp, hh⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h1) with h3 | h3
          · exact ⟨h3, h2⟩
          · exfalso; apply hh
            have : j = ⟨i, hi'⟩ := Fin.ext h3
            rw [← this]; exact h2
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this, Finset.card_union_of_disjoint]
    · have hoN : oN m o i = o ⟨i, hi'⟩ := by simp [oN, hi']
      rw [hoN]
      split_ifs with h1 h2 h2 <;> simp_all
    · split_ifs
      · rw [Finset.disjoint_singleton_right]
        simp
      · exact Finset.disjoint_empty_right _

theorem inv_pos {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i : Nat) (hi : i ≤ m) :
    ∀ g : Fin k, g.val < (sg hk score m o i).2.2.1 →
      (sg hk score m o i).2.1 g < i ∧
      oN m o ((sg hk score m o i).2.1 g) = some ((sg hk score m o i).1 g) ∧
      tgt hk score (sg hk score m o ((sg hk score m o i).2.1 g)) = g := by
  induction i with
  | zero => intro g hg; rw [sg_zero] at hg; simp [init] at hg
  | succ i ih =>
    intro g hg
    have hi' : i < m := by omega
    cases h : oN m o i with
    | none =>
      rw [sg_none hk score m o i hi' h] at hg ⊢
      simp only at hg ⊢
      obtain ⟨a1, a2, a3⟩ := ih (by omega) g hg
      exact ⟨by omega, a2, a3⟩
    | some b =>
      rw [sg_some hk score m o i hi' b h] at hg ⊢
      simp only at hg ⊢
      by_cases hgt : g = tgt hk score (sg hk score m o i)
      · subst hgt
        simp only [Function.update_self]
        rw [len_eq hk score m o i (by omega)]
        exact ⟨by omega, h, rfl⟩
      · rw [Function.update_of_ne hgt, Function.update_of_ne hgt]
        have hg' : g.val < (sg hk score m o i).2.2.1 := by
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hg) with h3 | h3
          · exact h3
          · exfalso; apply hgt
            unfold tgt
            rw [dif_pos (by omega)]
            exact Fin.ext h3
        obtain ⟨a1, a2, a3⟩ := ih (by omega) g hg'
        exact ⟨by omega, a2, a3⟩

theorem pos_mono {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i i' : Nat) (hii : i ≤ i') (hi' : i' ≤ m) (g : Fin k)
    (hg : g.val < (sg hk score m o i).2.2.1) :
    (sg hk score m o i).2.1 g ≤ (sg hk score m o i').2.1 g := by
  induction i' with
  | zero => have : i = 0 := by omega
            subst this; exact le_rfl
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le hii with h' | h'
    · have hi2 : i' < m := by omega
      have := ih (by omega) (by omega)
      have hg2 : g.val < (sg hk score m o i').2.2.1 :=
        lt_of_lt_of_le hg (cnt_mono hk score m o i i' (by omega))
      have hp := (inv_pos hk score m o i' (by omega) g hg2).1
      cases h : oN m o i' with
      | none => rw [sg_none hk score m o i' hi2 h]; exact this
      | some b =>
        rw [sg_some hk score m o i' hi2 b h]
        simp only
        by_cases hgt : g = tgt hk score (sg hk score m o i')
        · subst hgt; simp only [Function.update_self]
          rw [len_eq hk score m o i' (by omega)]; omega
        · rw [Function.update_of_ne hgt]; exact this
    · subst h'; exact le_rfl

theorem const_run {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (m : Nat)
    (o : Fin m → Option Nat) (i i' : Nat) (hii : i ≤ i') (hi' : i' ≤ m)
    (hn : ∀ j, i ≤ j → j < i' → oN m o j = none) :
    (sg hk score m o i').1 = (sg hk score m o i).1 ∧
      (sg hk score m o i').2.2.1 = (sg hk score m o i).2.2.1 := by
  induction i' with
  | zero => have : i = 0 := by omega
            subst this; exact ⟨rfl, rfl⟩
  | succ i' ih =>
    rcases Nat.lt_or_eq_of_le hii with h' | h'
    · have hi2 : i' < m := by omega
      obtain ⟨a1, a2⟩ := ih (by omega) (by omega) (fun j h1 h2 => hn j h1 (by omega))
      rw [sg_none hk score m o i' hi2 (hn i' (by omega) (by omega))]
      exact ⟨a1, a2⟩
    · subst h'; exact ⟨rfl, rfl⟩

theorem tgt_eq_am {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat) (st : St k)
    (h : k ≤ st.2.2.1) : tgt hk score st = am hk score st.1 := by
  unfold tgt; rw [dif_neg (by omega)]

theorem alg_correct {k : Nat} (hk : 0 < k) (score : Fin k → Nat → Nat)
    (hanti : ∀ j b b', b ≤ b' → score j b' ≤ score j b)
    (m L Hh z : Nat) (hm : k + L + z ≤ m)
    (o : Fin m → Option Nat) (val : Fin k → Nat) (v : Fin m → Nat)
    (hv : ∀ j : Fin m, v j = val (tgt hk score (stOf hk score (pre m o j.val))))
    (Rt : Nat) (h1 : ∀ g, score g (val g) ≤ Rt)
    (h2 : 0 < Rt → ∃ Dg : Finset (Fin k), Hh + 1 ≤ Dg.card ∧ ∀ g ∈ Dg, Rt ≤ score g (val g))
    (hz : (Finset.univ.filter (fun j => o j = none)).card ≤ z)
    (hhigh : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ Hh)
    (hlow : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ L) :
    decA hk score m L o = Rt := by
  have hv' : ∀ j (hj : j < m), v ⟨j, hj⟩ = val (tgt hk score (sg hk score m o j)) :=
    fun j hj => hv ⟨j, hj⟩
  have hoN : ∀ j (hj : j < m), oN m o j = o ⟨j, hj⟩ := fun j hj => by simp [oN, hj]
  have hcntm : k + L ≤ (sg hk score m o m).2.2.1 := by
    rw [cnt_total hk score m o m le_rfl]
    have h1 : (Finset.univ.filter (fun j : Fin m => j.val < m ∧ o j ≠ none)) =
        Finset.univ.filter (fun j => ¬ (o j = none)) := by
      ext j; simp [j.isLt]
    rw [h1]
    have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun j : Fin m => o j = none)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hcs : ∀ i, (sg hk score m o (i+1)).2.2.1 ≤ (sg hk score m o i).2.2.1 + 1 := by
    intro i; rw [cnt_step]; split_ifs <;> omega
  have hc0 : (sg hk score m o 0).2.2.1 = 0 := by rw [sg_zero]; rfl
  let highN : Finset Nat := (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).image
    Fin.val
  let lowN : Finset Nat := (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).image
    Fin.val
  have hhighN : highN.card ≤ Hh := Finset.card_image_le.trans hhigh
  have hlowN : lowN.card ≤ L := Finset.card_image_le.trans hlow

  have hA : ∀ i ≤ m, k ≤ (sg hk score m o i).2.2.1 → Rt ≤ maxsc hk score (sg hk score m o i) := by
    intro i hi hki
    rcases Nat.eq_zero_or_pos Rt with h0 | hpos
    · omega
    obtain ⟨Dg, hDc, hDg⟩ := h2 hpos
    by_contra hlt
    push Not at hlt
    have hall : ∀ g ∈ Dg, (sg hk score m o i).2.1 g ∈ highN := by
      intro g hg
      obtain ⟨a1, a2, a3⟩ := inv_pos hk score m o i hi g (by have := g.isLt; omega)
      have hp : (sg hk score m o i).2.1 g < m := by omega
      simp only [highN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨_, hp⟩, ?_, rfl⟩
      rw [hoN _ hp] at a2
      refine ⟨_, a2, ?_⟩
      rw [hv' _ hp, a3]
      by_contra hle
      push Not at hle
      have e1 := hanti g _ _ hle
      have e2 := am_spec hk score (sg hk score m o i).1 g
      have e3 := hDg g hg
      unfold maxsc at hlt
      omega
    have hcard : Dg.card ≤ highN.card := by
      apply Finset.card_le_card_of_injOn (fun g => (sg hk score m o i).2.1 g)
      · intro g hg; exact hall g hg
      · intro g hg g' hg' heq
        have e1 := (inv_pos hk score m o i hi g (by have := g.isLt; omega)).2.2
        have e2 := (inv_pos hk score m o i hi g' (by have := g'.isLt; omega)).2.2
        simp only at heq
        rw [heq] at e1
        exact e1.symm.trans e2
    omega

  have hB : ∃ i ≤ m, (k ≤ (sg hk score m o i).2.2.1 ∧ (sg hk score m o i).2.2.1 ≤ k + L) ∧
      maxsc hk score (sg hk score m o i) ≤ Rt := by
    by_contra hcon
    push Not at hcon
    have hex : ∀ s : Fin (L+1), ∃ i ≤ m, (sg hk score m o i).2.2.1 = k + s.val :=
      fun s => ivt (fun i => (sg hk score m o i).2.2.1) hc0 hcs m _ (by have := s.isLt; omega)
    choose I hIm hIc using hex
    let g : Fin (L+1) → Fin k := fun s => am hk score (sg hk score m o (I s)).1
    let π : Fin (L+1) → Nat := fun s => (sg hk score m o (I s)).2.1 (g s)
    have hπ : ∀ s, π s < I s ∧ oN m o (π s) = some ((sg hk score m o (I s)).1 (g s)) ∧
        tgt hk score (sg hk score m o (π s)) = g s := by
      intro s
      exact inv_pos hk score m o (I s) (hIm s) (g s) (by have := (g s).isLt; rw [hIc s]; omega)
    have hlowmem : ∀ s, π s ∈ lowN := by
      intro s
      obtain ⟨a1, a2, a3⟩ := hπ s
      have hp : π s < m := by have := hIm s; omega
      simp only [lowN, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨⟨_, hp⟩, ?_, rfl⟩
      rw [hoN _ hp] at a2
      refine ⟨_, a2, ?_⟩
      rw [hv' _ hp, a3]
      have hlt := hcon (I s) (hIm s) ⟨by rw [hIc s]; omega, by rw [hIc s]; omega⟩
      unfold maxsc at hlt
      have e3 := h1 (g s)
      by_contra hle
      push Not at hle
      have e1 := hanti (g s) _ _ hle
      simp only [g] at e1 e3
      omega
    have hI_lt : ∀ s s' : Fin (L+1), s < s' → I s < I s' := by
      intro s s' hss
      by_contra h
      push Not at h
      have := cnt_mono hk score m o (I s') (I s) h
      rw [hIc s, hIc s'] at this
      have : s.val < s'.val := hss
      omega
    have hne : ∀ s s' : Fin (L+1), s < s' → π s ≠ π s' := by
      intro s s' hss heq
      have hlt := hI_lt s s' hss
      by_cases hg : g s = g s'
      ·
        have hexj : ∃ j, I s ≤ j ∧ j < I s' ∧ oN m o j ≠ none := by
          by_contra hnone
          push Not at hnone
          have := (const_run hk score m o (I s) (I s') hlt.le (hIm s')
            (fun j h1 h2 => hnone j h1 h2)).2
          rw [hIc s, hIc s'] at this
          have : s.val < s'.val := hss
          omega
        let τ := Nat.find hexj
        have hτ : I s ≤ τ ∧ τ < I s' ∧ oN m o τ ≠ none := Nat.find_spec hexj
        have hτmin : ∀ j, I s ≤ j → j < τ → oN m o j = none := by
          intro j h1 h2
          by_contra hc
          exact Nat.find_min hexj h2 ⟨h1, by omega, hc⟩
        have hcr := const_run hk score m o (I s) τ hτ.1 (by have := hIm s'; omega) hτmin
        have htg : tgt hk score (sg hk score m o τ) = g s := by
          rw [tgt_eq_am hk score _ (by rw [hcr.2, hIc s]; omega), hcr.1]
        obtain ⟨b, hb⟩ : ∃ b, oN m o τ = some b := Option.ne_none_iff_exists'.mp hτ.2.2
        have hτm : τ < m := by have := hIm s'; omega
        have hpos1 : (sg hk score m o (τ+1)).2.1 (g s) = τ := by
          rw [sg_some hk score m o τ hτm b hb]
          simp only
          rw [← htg, Function.update_self, len_eq hk score m o τ hτm.le]
        have hcnt1 : (g s).val < (sg hk score m o (τ+1)).2.2.1 := by
          have := cnt_mono hk score m o (I s) (τ+1) (by omega)
          have := (g s).isLt
          rw [hIc s] at *
          omega
        have hmono := pos_mono hk score m o (τ+1) (I s') (by omega) (hIm s') (g s) hcnt1
        rw [hpos1] at hmono
        have e1 := (hπ s).1
        have : π s' = (sg hk score m o (I s')).2.1 (g s) := by simp only [π, hg]
        omega
      · apply hg
        have e1 := (hπ s).2.2
        have e2 := (hπ s').2.2
        rw [heq] at e1
        exact e1.symm.trans e2
    have hcard : (Finset.univ : Finset (Fin (L+1))).card ≤ lowN.card := by
      apply Finset.card_le_card_of_injOn π
      · intro s _; exact hlowmem s
      · intro s _ s' _ heq
        by_contra hss
        rcases lt_or_gt_of_ne hss with h | h
        · exact hne s s' h heq
        · exact hne s' s h heq.symm
    simp at hcard
    omega

  obtain ⟨i0, hi0, hi0c⟩ := ivt (fun i => (sg hk score m o i).2.2.1) hc0 hcs m k (by omega)
  have hne : ((Finset.range (m+1)).filter (fun i => k ≤ (stOf hk score (pre m o i)).2.2.1 ∧
      (stOf hk score (pre m o i)).2.2.1 ≤ k + L)).Nonempty := by
    refine ⟨i0, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by change k ≤ (sg hk score m o i0).2.2.1; omega,
      by change (sg hk score m o i0).2.2.1 ≤ k + L; omega⟩
  unfold decA
  rw [dif_pos hne]
  apply le_antisymm
  · obtain ⟨i, hi, hic, hmx⟩ := hB
    refine le_trans (Finset.inf'_le _ ?_) hmx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hic⟩
  · apply Finset.le_inf'
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hA i (by omega) hi.2.1

theorem ideal_mono {p q n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) {b b' : Nat} (h : ideal p q G s w b) (hb : b ≤ b') : ideal p q G s w b' := by
  rcases h with ⟨C, h1, h2, h3⟩ | ⟨C, h1, h3⟩
  · exact Or.inl ⟨C, h1, h2, by omega⟩
  · exact Or.inr ⟨C, h1, by omega⟩

theorem safe_mono (p q : Nat) {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    {r r' : Nat} (h : safeAll p q A F r) (hr : r ≤ r') : safeAll p q A F r' := by
  intro h' H ports c hel b hj
  exact ideal_mono _ _ _ (h h' H ports c hel b hj) (by omega)

theorem safe_exists (p q : Nat) (hqp : q ≤ p) {t : Nat} (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) : ∃ r, safeAll p q A F r :=
  ⟨p, imp_safe p q hqp A F p (fun _ _ c _ => by omega)⟩

theorem upper (p q m d e high low z : Nat) (hq : 0 < q) (hqp : q ≤ p) (k : Nat)
    (hkm : k + min e low + z ≤ m) (hg : groupedP p q d e high k) :
    ∃ (n : List (Option Nat) → Nat) (G : (h : List (Option Nat)) → Finset (Fin (n h) × Fin (n h)))
      (s : (h : List (Option Nat)) → Fin p → Fin (n h)) (w : (h : List (Option Nat)) → Fin (n h) → Nat)
      (dec : (Fin m → Option Nat) → Nat),
      (∀ h, elig p (G h) (s h) (w h)) ∧
      (∀ h, n h ≤ 5*d+4*p+2+(3*p+1)*2^d) ∧
      (∀ h, ∃ D S : Finset (Fin (n h)), D.card ≤ d ∧ ∀ edge ∈ G h,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
        (∀ edge ∈ F, edge.1 < edge.2) →
        ∀ (o : Fin m → Option Nat) (v : Fin m → Nat),
          (∀ j b, joined p (G (hist m o j)) (s (hist m o j)) (w (hist m o j)) A F b ↔ v j ≤ b) →
          noisyP m e high low z v o → ∀ r : Nat, (dec o ≤ r ↔ safeAll p q A F r) := by
  obtain ⟨shore, f, anchor, g1, g2, g3, g4⟩ := hg
  have hp : 0 < p := by omega
  obtain ⟨X0, _, _, hX0⟩ := Finset.exists_subsuperset_card_eq (Finset.empty_subset
    (Finset.univ : Finset (Fin p))) (Nat.zero_le q) (by simpa using hqp)
  have hk : 0 < k := by
    have := g4 X0 hX0
    have h2 := Finset.card_le_univ (Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X0))
    simp at h2
    omega
  have hhost : ∀ j : Fin k, ∃ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
      (w : Fin n → Nat),
      elig p G s w ∧ n ≤ 5*d+4*p+2+(3*p+1)*2^d ∧
      (∃ D S : Finset (Fin n), D.card ≤ d ∧ ∀ edge ∈ G,
        edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
      ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat),
        joined p G s w A F b ↔ ∃ v X c, pat (f j v) (anchor j v) X ∧ mr p X A F c ∧
          Kc (shore j) (f j) + c ≤ b := fun j =>
    group_host hp (shore j) (f j) (anchor j) (g2 j) (fun v i h => (g3 j v i h).1)
      (fun v i h => (g3 j v i h).2)
  choose nG GG sG wG helG hszG hDSG hvalG using hhost
  let K : Fin k → Nat := fun j => Kc (shore j) (f j)
  let score : Fin k → Nat → Nat := fun j b => (p + K j) - b
  have hanti : ∀ j b b', b ≤ b' → score j b' ≤ score j b := by
    intro j b b' h; simp only [score]; omega
  let T : List (Option Nat) → Fin k := fun h => tgt hk score (stOf hk score h)
  refine ⟨fun h => nG (T h), fun h => GG (T h), fun h => sG (T h), fun h => wG (T h),
    decA hk score m (min e low), fun h => helG _, fun h => hszG _, fun h => hDSG _, ?_⟩
  intro t A F _ o v hex hno r
  obtain ⟨hz, he, hh, hl⟩ := hno
  let val : Fin k → Nat := fun j => PEqualNP.Outside.L_lib_1679.val p (GG j) (sG j) (wG j) A F
  have hv : ∀ j : Fin m, v j = val (tgt hk score (stOf hk score (pre m o j.val))) := by
    intro j
    have h1 := hex j
    apply le_antisymm
    · exact (h1 _).mp ((joined_iff_val _ _ _ _ _ _).mpr le_rfl)
    · exact (joined_iff_val _ _ _ _ _ _).mp ((h1 _).mpr le_rfl)
  let Rt := Nat.find (safe_exists p q hqp A F)
  have hRt : safeAll p q A F Rt := Nat.find_spec (safe_exists p q hqp A F)
  have h1 : ∀ g, score g (val g) ≤ Rt := by
    intro g
    have hj : joined p (GG g) (sG g) (wG g) A F (val g) :=
      (joined_iff_val _ _ _ _ _ _).mpr le_rfl
    obtain ⟨v', X, c, hpat, hmr, hKc⟩ := (hvalG g t A F _).mp hj
    have hXc := pat_card (f g v') (anchor g v') X (g2 g v') (fun i h => (g3 g v' i h).2)
      (g1 g v') hpat
    have := safe_imp p q A F Rt hRt X hXc c hmr
    simp only [score, K]
    omega
  have h2 : 0 < Rt → ∃ Dg : Finset (Fin k), min e high + 1 ≤ Dg.card ∧
      ∀ g ∈ Dg, Rt ≤ score g (val g) := by
    intro hpos
    have hns : ¬ safeAll p q A F (Rt - 1) := Nat.find_min (safe_exists p q hqp A F) (by omega)
    have : ¬ ∀ X : Finset (Fin p), X.card = q → ∀ c, mr p X A F c → p ≤ c + (Rt - 1) :=
      fun h => hns (imp_safe p q hqp A F _ h)
    push Not at this
    obtain ⟨X, hXq, c, hmr, hlt⟩ := this
    refine ⟨Finset.univ.filter (fun j => ∃ v, pat (f j v) (anchor j v) X), g4 X hXq, ?_⟩
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨v', hpat⟩ := hg
    have hj := (hvalG g t A F (K g + c)).mpr ⟨v', X, c, hpat, hmr, le_rfl⟩
    have hvl : val g ≤ K g + c := (joined_iff_val _ _ _ _ _ _).mp hj
    show Rt ≤ (p + K g) - val g
    omega
  have hhigh : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ min e high := by
    refine le_min ?_ hh
    refine le_trans (Finset.card_le_card ?_) he
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨b, hb, hlt⟩ := hj
    rw [hb]
    exact ⟨by simp, by intro h; simp only [Option.some.injEq] at h; omega⟩
  have hlow : (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ min e low := by
    refine le_min ?_ hl
    refine le_trans (Finset.card_le_card ?_) he
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    obtain ⟨b, hb, hlt⟩ := hj
    rw [hb]
    exact ⟨by simp, by intro h; simp only [Option.some.injEq] at h; omega⟩
  have hdec := alg_correct hk score hanti m (min e low) (min e high) z hkm o val v hv Rt h1 h2
    hz hhigh hlow
  rw [hdec]
  constructor
  · intro h; exact safe_mono p q A F hRt h
  · intro h; exact Nat.find_min' _ h

theorem mem_filter_any {α : Type*} (s : Finset α) (P : α → Prop) (inst : DecidablePred P) (a : α) :
    a ∈ @Finset.filter α P inst s ↔ a ∈ s ∧ P a := Finset.mem_filter

theorem card_filter_iff {α : Type*} (s : Finset α) (P Q : α → Prop) (i1 : DecidablePred P)
    (i2 : DecidablePred Q) (h : ∀ a, P a ↔ Q a) :
    (@Finset.filter α P i1 s).card = (@Finset.filter α Q i2 s).card := by
  congr 1
  ext a
  rw [mem_filter_any, mem_filter_any, h a]

theorem ite_inst (c A B : Prop) (i1 i2 : Decidable c) :
    (@ite Prop c i1 A B) ↔ (@ite Prop c i2 A B) := by
  rw [Subsingleton.elim i1 i2]

end PEqualNP.Outside.L_lib_1679

theorem PEqualNP.Outside.L_lib_1679 : letI : ∀ a : Prop, Decidable a := Classical.propDecidable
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
q ≤ p →
let safeOn := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ b, joined G s w A F b → ideal G s w (b+r)
∀ (m d e high low z : Nat),
let Hist := List (Option Nat)
let noisy := fun (v : Fin m → Nat) (o : Fin m → Option Nat) =>
  (Finset.univ.filter (fun j => o j = none)).card ≤ z ∧
  (Finset.univ.filter (fun j => o j ≠ none ∧ o j ≠ some (v j))).card ≤ e ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ v j < b)).card ≤ high ∧
  (Finset.univ.filter (fun j => ∃ b, o j = some b ∧ b < v j)).card ≤ low
let physical := fun (bounded : Bool) =>
  ∃ (n : Hist → Nat) (G : (h : Hist) → Finset (Fin (n h) × Fin (n h)))
    (s : (h : Hist) → Fin p → Fin (n h)) (w : (h : Hist) → Fin (n h) → Nat)
    (dec : (Fin m → Option Nat) → Nat),
    (∀ h, eligible (G h) (s h) (w h) (fun _ => 1)) ∧
    (bounded = true → ∀ h, n h ≤ 5*d+4*p+2+(3*p+1)*2^d) ∧
    (∀ h, ∃ D S : Finset (Fin (n h)), D.card ≤ d ∧ ∀ edge ∈ G h,
      edge.1 ∉ D → edge.2 ∉ D → (edge.1 ∈ S ↔ edge.2 ∉ S)) ∧
    ∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ edge ∈ F, edge.1 < edge.2) →
      ∀ (o : Fin m → Option Nat) (v : Fin m → Nat),
        let hist := fun (j : Fin m) => ((List.finRange m).take j.val).map o
        (∀ j b, joined (G (hist j)) (s (hist j)) (w (hist j)) A F b ↔ v j ≤ b) →
        noisy v o → ∀ r : Nat,
          (dec o ≤ r ↔ ∀ (h : Nat) (H : Finset (Fin h × Fin h)) (ports : Fin p → Fin h)
            (c : Fin h → Nat), eligible H ports c (fun _ => 1) → safeOn H ports c A F r)
let grouped := fun (k : Nat) =>
  ∃ (shore : Fin k → Finset (Fin p)) (f : Fin k → Fin (2^d) → Fin p → Fin p)
    (anchor : Fin k → Fin (2^d) → Finset (Fin p)),
    (∀ j v, (anchor j v).card = q) ∧
    (∀ j v i, f j v (f j v i) = i) ∧
    (∀ j v i, f j v i ≠ i →
      (i ∈ shore j ↔ f j v i ∉ shore j) ∧ (i ∈ anchor j v ↔ f j v i ∉ anchor j v)) ∧
    ∀ X : Finset (Fin p), X.card = q →
      min e high + 1 ≤ (Finset.univ.filter (fun j => ∃ v, ∀ i : Fin p,
        if f j v i = i then (i ∈ X ↔ i ∈ anchor j v) else (i ∈ X ↔ f j v i ∉ X))).card
let fitsBudget := ∃ k : Nat, k + min e low + z ≤ m ∧ grouped k
(physical false ↔ fitsBudget) ∧ (fitsBudget → physical true) := by
  intro hit p q hq joined ideal eligible hqp safeOn m d e high low z Hist noisy physical
    grouped fitsBudget
  have hnoisy : ∀ v o, noisy v o ↔ PEqualNP.Outside.L_lib_1679.noisyP m e high low z v o := by
    intro v o
    simp only [noisy, PEqualNP.Outside.L_lib_1679.noisyP]
    convert Iff.rfl
  have hgrouped : ∀ k, grouped k ↔ PEqualNP.Outside.L_lib_1679.groupedP p q d e high k := by
    intro k
    constructor
    · rintro ⟨sh, f, an, a1, a2, a3, a4⟩
      refine ⟨sh, f, an, a1, a2, a3, fun X hX => (a4 X hX).trans (le_of_eq ?_)⟩
      apply PEqualNP.Outside.L_lib_1679.card_filter_iff
      intro j
      exact exists_congr (fun v => forall_congr' (fun i =>
        PEqualNP.Outside.L_lib_1679.ite_inst _ _ _ _ _))
    · rintro ⟨sh, f, an, a1, a2, a3, a4⟩
      refine ⟨sh, f, an, a1, a2, a3, fun X hX => (a4 X hX).trans (le_of_eq ?_)⟩
      apply PEqualNP.Outside.L_lib_1679.card_filter_iff
      intro j
      exact exists_congr (fun v => forall_congr' (fun i =>
        PEqualNP.Outside.L_lib_1679.ite_inst _ _ _ _ _))
  have hup : fitsBudget → physical true := by
    rintro ⟨k, hk1, hk2⟩
    obtain ⟨n, G, s, w, dec, h1, h2, h3, h4⟩ :=
      PEqualNP.Outside.L_lib_1679.upper p q m d e high low z hq hqp k hk1 ((hgrouped k).mp hk2)
    exact ⟨n, G, s, w, dec, h1, fun _ => h2, h3,
      fun t A F hF o v hex hno r => h4 t A F hF o v hex ((hnoisy v o).mp hno) r⟩
  have hlow : physical false → fitsBudget := by
    rintro ⟨n, G, s, w, dec, h1, _, h3, h4⟩
    obtain ⟨k, hk1, hk2⟩ := PEqualNP.Outside.L_lib_1679.lower p q m d e high low z hq hqp n G s w
      dec h1 h3 (fun t A F hF o v hex hno r => h4 t A F hF o v hex ((hnoisy v o).mpr hno) r)
    exact ⟨k, hk1, (hgrouped k).mpr hk2⟩
  have htf : physical true → physical false := by
    rintro ⟨n, G, s, w, dec, h1, _, h3, h4⟩
    exact ⟨n, G, s, w, dec, h1, fun h => absurd h (by simp), h3, h4⟩
  exact ⟨⟨hlow, fun h => htf (hup h)⟩, hup⟩
