import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3267

def step (v : Nat × Nat) : Nat × Nat :=
  (v.1 + 2 * v.2, v.1 + 5 * v.2)

def E (k : Nat) : Nat × Nat :=
  step^[k] (1, 0)

def comb (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.1 + 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1 + 4 * a.2 * b.2)

lemma E_zero : E 0 = (1, 0) := rfl

lemma E_succ (k : Nat) : E (k + 1) = step (E k) :=
  Function.iterate_succ_apply' step k (1, 0)

lemma E_one : E 1 = (1, 1) := rfl

lemma E_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ (E k).1 ∧ 1 ≤ (E k).2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [E_succ, step]
    cases m with
    | zero => simp [E_zero]
    | succ m2 =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      omega

lemma E_lt {k : Nat} (hk : 2 ≤ k) : (E k).1 < (E k).2 := by
  cases k with
  | zero => omega
  | succ m =>
    rw [E_succ, step]
    have hm : 1 ≤ m := by omega
    obtain ⟨_, h2⟩ := E_pos hm
    omega

lemma comb_step (a b : Nat × Nat) : comb (step a) b = step (comb a b) := by
  ext <;> simp only [comb, step] <;> ring

lemma comb_E (a b : Nat) : comb (E a) (E b) = E (a + b) := by
  induction a with
  | zero =>
    simp only [E_zero, comb, Nat.zero_add]
    ext <;> ring
  | succ m ih =>
    rw [E_succ, comb_step, ih, Nat.succ_add, E_succ]

lemma odd_mul_lt {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (E (a + 1)).1 * (E (b + 1)).1 < (E (a + b + 1)).1 := by
  have hcomb : E (a + b + 1) = comb (E a) (E (b + 1)) := by
    rw [comb_E, Nat.add_assoc]
  rw [hcomb]
  simp only [comb]
  have hsucc : (E (a + 1)).1 = (E a).1 + 2 * (E a).2 := by
    rw [E_succ, step]
  rw [hsucc, Nat.add_mul]
  obtain ⟨_, ha2⟩ := E_pos ha
  have hlt : (E (b + 1)).1 < (E (b + 1)).2 := E_lt (by omega)
  have hmul : 2 * (E a).2 * (E (b + 1)).1 < 2 * (E a).2 * (E (b + 1)).2 :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  omega

lemma mul_eq_of_le {a b A B : Nat} (ha : a ≤ A) (hb : b ≤ B) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (heq : a * b = A * B) : a = A ∧ b = B := by
  by_cases ha_lt : a < A
  · have hlt : a * b < A * B := by
      calc a * b ≤ a * B := Nat.mul_le_mul_left a hb
      _ < A * B := Nat.mul_lt_mul_of_pos_right ha_lt (by omega)
    omega
  · have ha_eq : a = A := by omega
    subst ha_eq
    have hb_eq : b = B := Nat.eq_of_mul_eq_mul_left hA heq
    exact ⟨rfl, hb_eq⟩

lemma comb_le_iff {x0 x2 y0 y2 X0 X2 Y0 Y2 : Nat}
    (hx0 : x0 ≤ X0) (hx2 : x2 ≤ X2) (hy0 : y0 ≤ Y0) (hy2 : y2 ≤ Y2)
    (hX0 : 1 ≤ X0) (hX2 : 1 ≤ X2) (hY0 : 1 ≤ Y0) (hY2 : 1 ≤ Y2) :
    (comb (x0, x2) (y0, y2)).1 ≤ (comb (X0, X2) (Y0, Y2)).1 ∧
    (comb (x0, x2) (y0, y2)).2 ≤ (comb (X0, X2) (Y0, Y2)).2 ∧
    (((comb (x0, x2) (y0, y2)).1 = (comb (X0, X2) (Y0, Y2)).1 ∧
      (comb (x0, x2) (y0, y2)).2 = (comb (X0, X2) (Y0, Y2)).2) ↔
      x0 = X0 ∧ x2 = X2 ∧ y0 = Y0 ∧ y2 = Y2) ∧
    ((comb (x0, x2) (y0, y2)).1 = (comb (X0, X2) (Y0, Y2)).1 ↔
      x0 = X0 ∧ x2 = X2 ∧ y0 = Y0 ∧ y2 = Y2) := by
  simp only [comb]
  have h1 : x0 * y0 ≤ X0 * Y0 := Nat.mul_le_mul hx0 hy0
  have h2 : x2 * y2 ≤ X2 * Y2 := Nat.mul_le_mul hx2 hy2
  have h3 : x0 * y2 ≤ X0 * Y2 := Nat.mul_le_mul hx0 hy2
  have h4 : x2 * y0 ≤ X2 * Y0 := Nat.mul_le_mul hx2 hy0
  have ha1 : 2 * x2 * y2 = 2 * (x2 * y2) := Nat.mul_assoc 2 x2 y2
  have ha2 : 2 * X2 * Y2 = 2 * (X2 * Y2) := Nat.mul_assoc 2 X2 Y2
  have ha3 : 4 * x2 * y2 = 4 * (x2 * y2) := Nat.mul_assoc 4 x2 y2
  have ha4 : 4 * X2 * Y2 = 4 * (X2 * Y2) := Nat.mul_assoc 4 X2 Y2
  have hfst : x0 * y0 + 2 * x2 * y2 ≤ X0 * Y0 + 2 * X2 * Y2 := by omega
  have hsnd : x0 * y2 + x2 * y0 + 4 * x2 * y2 ≤ X0 * Y2 + X2 * Y0 + 4 * X2 * Y2 := by omega
  have hiff1 : x0 * y0 + 2 * x2 * y2 = X0 * Y0 + 2 * X2 * Y2 ↔
      x0 = X0 ∧ x2 = X2 ∧ y0 = Y0 ∧ y2 = Y2 := by
    constructor
    · intro heq
      have h00 : x0 * y0 = X0 * Y0 := by omega
      have h22 : x2 * y2 = X2 * Y2 := by omega
      have hx0y0 := mul_eq_of_le hx0 hy0 hX0 hY0 h00
      have hx2y2 := mul_eq_of_le hx2 hy2 hX2 hY2 h22
      exact ⟨hx0y0.1, hx2y2.1, hx0y0.2, hx2y2.2⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      rfl
  refine ⟨hfst, hsnd, ?_, hiff1⟩
  constructor
  · rintro ⟨heq1, _⟩
    exact hiff1.mp heq1
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩

section PermDP

variable {V : Type*} [DecidableEq V]

def isPartial (S : Finset V) (q : Equiv.Perm V) : Prop :=
  (∀ i, q (q i) = i) ∧ (∀ i ∉ S, q i = i)

def stubs (S : Finset V) (q : Equiv.Perm V) : Finset V :=
  S.filter (fun i => q i = i)

def cutCard (T : Finset V) (q : Equiv.Perm V) : Nat :=
  (T.filter (fun i => q i = i ∨ q i ∉ T)).card

def fitsSub (C : Finset (Finset V)) (S : Finset V) (q : Equiv.Perm V) : Prop :=
  isPartial S q ∧ ∀ T ∈ C, T ⊆ S → cutCard T q ≤ 2

noncomputable def F [Fintype V] (C : Finset (Finset V)) (S : Finset V) (k : Nat) :
    Finset (Equiv.Perm V) :=
  @Finset.filter (Equiv.Perm V) (fun q => fitsSub C S q ∧ (stubs S q).card = k)
    (Classical.decPred _) Finset.univ

noncomputable def G [Fintype V] (C : Finset (Finset V)) (S : Finset V) :
    Finset (Equiv.Perm V) :=
  @Finset.filter (Equiv.Perm V) (fun q => fitsSub C S q)
    (Classical.decPred _) Finset.univ

lemma mem_F [Fintype V] {C : Finset (Finset V)} {S : Finset V} {k : Nat} {q : Equiv.Perm V} :
    q ∈ F C S k ↔ fitsSub C S q ∧ (stubs S q).card = k := by
  unfold F
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_G [Fintype V] {C : Finset (Finset V)} {S : Finset V} {q : Equiv.Perm V} :
    q ∈ G C S ↔ fitsSub C S q := by
  unfold G
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [DecidableEq V] in
lemma isPartial_mem {S : Finset V} {q : Equiv.Perm V} (hq : isPartial S q)
    {x : V} (hx : x ∈ S) : q x ∈ S := by
  by_contra hnx
  have h1 := hq.2 (q x) hnx
  rw [hq.1 x] at h1
  exact hnx (h1 ▸ hx)

lemma cutCard_self {S : Finset V} {q : Equiv.Perm V} (hq : isPartial S q) :
    cutCard S q = (stubs S q).card := by
  unfold cutCard stubs
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, h | h⟩
    · exact ⟨hx, h⟩
    · exact absurd (isPartial_mem hq hx) h
  · rintro ⟨hx, h⟩
    exact ⟨hx, Or.inl h⟩

lemma even_card_of_fpf_inv :
    ∀ (m : Nat) (T : Finset V) (q : Equiv.Perm V),
      T.card = m → (∀ x ∈ T, q x ∈ T) → (∀ x ∈ T, q x ≠ x) → (∀ x, q (q x) = x) →
      Even T.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro T q hm hmap hne hinv
    by_cases hT : T = ∅
    · subst hT; exact ⟨0, rfl⟩
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hqx : q x ∈ T := hmap x hx
      have hne_x : q x ≠ x := hne x hx
      let T2 := (T.erase x).erase (q x)
      have hmem_qx : q x ∈ T.erase x := Finset.mem_erase.mpr ⟨hne_x, hqx⟩
      have hcard : T2.card + 2 = T.card := by
        have h1 : T2.card + 1 = (T.erase x).card := Finset.card_erase_add_one hmem_qx
        have h2 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
        omega
      have hlt : T2.card < m := by omega
      have hev : Even T2.card := ih T2.card hlt T2 q rfl
        (fun y hy => by
          simp only [T2, Finset.mem_erase] at hy ⊢
          refine ⟨fun h => ?_, fun h => ?_, hmap y hy.2.2⟩
          · have : y = x := by rw [← hinv y, h, hinv x]
            exact hy.2.1 this
          · have : q (q y) = q x := congrArg q h
            rw [hinv y] at this
            exact hy.1 this)
        (fun y hy => by
          simp only [T2, Finset.mem_erase] at hy
          exact hne y hy.2.2)
        hinv
      rw [← hcard]
      obtain ⟨r, hr⟩ := hev
      exact ⟨r + 1, by omega⟩

lemma stubs_parity {S : Finset V} {q : Equiv.Perm V} (hq : isPartial S q) :
    Even (S.card - (stubs S q).card) := by
  have hsub : stubs S q ⊆ S := Finset.filter_subset _ _
  have hcard : (S \ stubs S q).card = S.card - (stubs S q).card := Finset.card_sdiff_of_subset hsub
  rw [← hcard]
  refine even_card_of_fpf_inv _ (S \ stubs S q) q rfl ?_ ?_ hq.1
  · intro x hx
    simp only [Finset.mem_sdiff, stubs, Finset.mem_filter, not_and] at hx ⊢
    refine ⟨isPartial_mem hq hx.1, fun _ h => ?_⟩
    have : q (q x) = q x := h
    rw [hq.1 x] at this
    exact hx.2 hx.1 this.symm
  · intro x hx
    simp only [Finset.mem_sdiff, stubs, Finset.mem_filter, not_and] at hx
    exact hx.2 hx.1

lemma stubs_card_cases {S : Finset V} {q : Equiv.Perm V} (hq : isPartial S q)
    (hle : (stubs S q).card ≤ 2) :
    (Even S.card → (stubs S q).card = 0 ∨ (stubs S q).card = 2) ∧
    (¬ Even S.card → (stubs S q).card = 1) := by
  have hsub : (stubs S q).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨r, hr⟩ := stubs_parity hq
  constructor
  · rintro ⟨s, hs⟩
    omega
  · intro hne
    have : (stubs S q).card ≠ 0 := by
      intro h0
      rw [h0, Nat.sub_zero] at hr
      exact hne ⟨r, hr⟩
    have : (stubs S q).card ≠ 2 := by
      intro h2
      apply hne
      refine ⟨r + 1, ?_⟩
      omega
    omega

lemma G_eq_even [Fintype V] {C : Finset (Finset V)} {S : Finset V} (hS : S ∈ C)
    (hev : Even S.card) :
    G C S = F C S 0 ∪ F C S 2 ∧ Disjoint (F C S 0) (F C S 2) := by
  constructor
  · ext q
    simp only [Finset.mem_union, mem_G, mem_F]
    constructor
    · intro hq
      have hle : (stubs S q).card ≤ 2 := by
        rw [← cutCard_self hq.1]
        exact hq.2 S hS Finset.Subset.rfl
      rcases (stubs_card_cases hq.1 hle).1 hev with h0 | h2
      · exact Or.inl ⟨hq, h0⟩
      · exact Or.inr ⟨hq, h2⟩
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  · rw [Finset.disjoint_left]
    intro q h0 h2
    rw [mem_F] at h0 h2
    omega

lemma G_eq_odd [Fintype V] {C : Finset (Finset V)} {S : Finset V} (hS : S ∈ C)
    (hodd : ¬ Even S.card) :
    G C S = F C S 1 := by
  ext q
  simp only [mem_G, mem_F]
  constructor
  · intro hq
    have hle : (stubs S q).card ≤ 2 := by
      rw [← cutCard_self hq.1]
      exact hq.2 S hS Finset.Subset.rfl
    exact ⟨hq, (stubs_card_cases hq.1 hle).2 hodd⟩
  · rintro ⟨hq, _⟩
    exact hq

def restrictFun (A : Finset V) (q : Equiv.Perm V) (x : V) : V :=
  if x ∈ A ∧ q x ∈ A then q x else x

lemma restrictFun_invol (A : Finset V) (q : Equiv.Perm V) (hq : ∀ x, q (q x) = x) (x : V) :
    restrictFun A q (restrictFun A q x) = x := by
  unfold restrictFun
  by_cases hx : x ∈ A ∧ q x ∈ A
  · simp only [hx, ↓reduceIte, hq x, and_self]
  · simp only [hx, ↓reduceIte]

noncomputable def restrictPerm (A : Finset V) (q : Equiv.Perm V) : Equiv.Perm V :=
  @dite _ (∀ x, q (q x) = x) (Classical.propDecidable _)
    (fun h => ⟨restrictFun A q, restrictFun A q, restrictFun_invol A q h, restrictFun_invol A q h⟩)
    (fun _ => 1)

lemma restrictPerm_apply {A : Finset V} {q : Equiv.Perm V} (hq : ∀ x, q (q x) = x) (x : V) :
    restrictPerm A q x = if x ∈ A ∧ q x ∈ A then q x else x := by
  have heq : restrictPerm A q =
      ⟨restrictFun A q, restrictFun A q, restrictFun_invol A q hq, restrictFun_invol A q hq⟩ := by
    unfold restrictPerm
    split_ifs
    rfl
  rw [heq]
  rfl

lemma restrictPerm_isPartial {A : Finset V} {q : Equiv.Perm V} (hq : ∀ x, q (q x) = x) :
    isPartial A (restrictPerm A q) := by
  constructor
  · intro x
    rw [restrictPerm_apply hq]
    by_cases hx : x ∈ A ∧ q x ∈ A
    · simp only [hx, ↓reduceIte, restrictPerm_apply hq, hq x, and_self]
    · simp only [hx, ↓reduceIte, restrictPerm_apply hq]
  · intro x hx
    rw [restrictPerm_apply hq]
    simp [hx]

lemma restrictPerm_fitsSub {C : Finset (Finset V)} {S A : Finset V} {q : Equiv.Perm V}
    (hq : fitsSub C S q) (hAS : A ⊆ S) :
    fitsSub C A (restrictPerm A q) := by
  refine ⟨restrictPerm_isPartial hq.1.1, fun T hTC hTA => ?_⟩
  have hTS : T ⊆ S := hTA.trans hAS
  have hle := hq.2 T hTC hTS
  have heq : cutCard T (restrictPerm A q) = cutCard T q := by
    unfold cutCard
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxT, hx⟩
      refine ⟨hxT, ?_⟩
      rw [restrictPerm_apply hq.1.1] at hx
      by_cases hxa : x ∈ A ∧ q x ∈ A
      · simp only [hxa] at hx
        exact hx
      · by_cases hqx : q x = x
        · exact Or.inl hqx
        · right
          intro hqT
          exact hxa ⟨hTA hxT, hTA hqT⟩
    · rintro ⟨hxT, hx⟩
      refine ⟨hxT, ?_⟩
      rw [restrictPerm_apply hq.1.1]
      by_cases hxa : x ∈ A ∧ q x ∈ A
      · simp only [hxa]
        exact hx
      · simp only [hxa, ↓reduceIte, true_or]
  omega

lemma glue_apply {A B : Finset V} {qA qB σ : Equiv.Perm V}
    (hdisj : Disjoint A B) (hqA : isPartial A qA) (hqB : isPartial B qB)
    (hσ_out : ∀ x ∉ stubs A qA ∪ stubs B qB, σ x = x)
    (hσ_A : ∀ x ∈ stubs A qA, σ x = x ∨ σ x ∈ stubs B qB)
    (hσ_B : ∀ y ∈ stubs B qB, σ y = y ∨ σ y ∈ stubs A qA) (x : V) :
    (qA * qB * σ) x =
      if x ∈ stubs A qA ∪ stubs B qB then σ x else if x ∈ A then qA x else qB x := by
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hx : x ∈ stubs A qA ∪ stubs B qB
  · simp only [hx, ↓reduceIte]
    have hσx : σ x ∈ stubs A qA ∪ stubs B qB := by
      rcases Finset.mem_union.mp hx with hxA | hxB
      · rcases hσ_A x hxA with h | h
        · rw [h]; exact Finset.mem_union_left _ hxA
        · exact Finset.mem_union_right _ h
      · rcases hσ_B x hxB with h | h
        · rw [h]; exact Finset.mem_union_right _ hxB
        · exact Finset.mem_union_left _ h
    rcases Finset.mem_union.mp hσx with hA | hB
    · simp only [stubs, Finset.mem_filter] at hA
      have hnotB : σ x ∉ B := Finset.disjoint_left.mp hdisj hA.1
      rw [hqB.2 _ hnotB, hA.2]
    · simp only [stubs, Finset.mem_filter] at hB
      have hnotA : σ x ∉ A := Finset.disjoint_right.mp hdisj hB.1
      rw [hB.2, hqA.2 _ hnotA]
  · simp only [hx, ↓reduceIte, hσ_out x hx]
    by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte]
      have hnotB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      rw [hqB.2 x hnotB]
    · simp only [hxA, ↓reduceIte]
      by_cases hxB : x ∈ B
      · have hqBx : qB x ∈ B := isPartial_mem hqB hxB
        have hnotA : qB x ∉ A := Finset.disjoint_right.mp hdisj hqBx
        rw [hqA.2 _ hnotA]
      · rw [hqB.2 x hxB, hqA.2 x hxA]

lemma glue_spec {C : Finset (Finset V)} {S A B : Finset V} {qA qB σ : Equiv.Perm V}
    (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hqA : fitsSub C A qA) (hqB : fitsSub C B qB)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hσ_out : ∀ x ∉ stubs A qA ∪ stubs B qB, σ x = x)
    (hσ_A : ∀ x ∈ stubs A qA, σ x = x ∨ σ x ∈ stubs B qB)
    (hσ_B : ∀ y ∈ stubs B qB, σ y = y ∨ σ y ∈ stubs A qA) :
    let q := qA * qB * σ
    isPartial S q ∧
    restrictPerm A q = qA ∧
    restrictPerm B q = qB ∧
    stubs S q = (stubs A qA ∪ stubs B qB).filter (fun x => σ x = x) ∧
    (((stubs A qA ∪ stubs B qB).filter (fun x => σ x = x)).card ≤ 2 → fitsSub C S q) := by
  intro q
  have happly : ∀ x, q x =
      if x ∈ stubs A qA ∪ stubs B qB then σ x else if x ∈ A then qA x else qB x :=
    glue_apply hdisj hqA.1 hqB.1 hσ_out hσ_A hσ_B
  have hpart : isPartial S q := by
    constructor
    · intro x
      rw [happly x]
      by_cases hx : x ∈ stubs A qA ∪ stubs B qB
      · simp only [hx, ↓reduceIte]
        have hσx : σ x ∈ stubs A qA ∪ stubs B qB := by
          rcases Finset.mem_union.mp hx with hxA | hxB
          · rcases hσ_A x hxA with h | h
            · rw [h]; exact Finset.mem_union_left _ hxA
            · exact Finset.mem_union_right _ h
          · rcases hσ_B x hxB with h | h
            · rw [h]; exact Finset.mem_union_right _ hxB
            · exact Finset.mem_union_left _ h
        rw [happly (σ x)]
        simp only [hσx, ↓reduceIte, hσ_inv x]
      · simp only [hx, ↓reduceIte]
        by_cases hxA : x ∈ A
        · simp only [hxA, ↓reduceIte]
          have hqAxA : qA x ∈ A := isPartial_mem hqA.1 hxA
          have hqAx_not_stubA : qA x ∉ stubs A qA := by
            intro hmem
            simp only [stubs, Finset.mem_filter] at hmem
            have h1 := hqA.1.1 x
            rw [hmem.2] at h1
            exact hx (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, h1⟩))
          have hqAx_not_B : qA x ∉ B := Finset.disjoint_left.mp hdisj hqAxA
          have hqAx_not_stubB : qA x ∉ stubs B qB :=
            fun hmem => hqAx_not_B (Finset.mem_filter.mp hmem).1
          have hqAx_not_U : qA x ∉ stubs A qA ∪ stubs B qB :=
            Finset.notMem_union.mpr ⟨hqAx_not_stubA, hqAx_not_stubB⟩
          rw [happly (qA x)]
          simp only [hqAx_not_U, ↓reduceIte, hqAxA, hqA.1.1 x]
        · simp only [hxA, ↓reduceIte]
          by_cases hxB : x ∈ B
          · have hqBxB : qB x ∈ B := isPartial_mem hqB.1 hxB
            have hqBx_not_A : qB x ∉ A := Finset.disjoint_right.mp hdisj hqBxB
            have hqBx_not_stubA : qB x ∉ stubs A qA :=
              fun hmem => hqBx_not_A (Finset.mem_filter.mp hmem).1
            have hqBx_not_stubB : qB x ∉ stubs B qB := by
              intro hmem
              simp only [stubs, Finset.mem_filter] at hmem
              have h1 := hqB.1.1 x
              rw [hmem.2] at h1
              exact hx (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB, h1⟩))
            have hqBx_not_U : qB x ∉ stubs A qA ∪ stubs B qB :=
              Finset.notMem_union.mpr ⟨hqBx_not_stubA, hqBx_not_stubB⟩
            rw [happly (qB x)]
            simp only [hqBx_not_U, ↓reduceIte, hqBx_not_A, hqB.1.1 x]
          · rw [hqB.1.2 x hxB, happly x]
            simp only [hx, ↓reduceIte, hxA, hqB.1.2 x hxB]
    · intro x hxS
      rw [← hun, Finset.mem_union, not_or] at hxS
      have hxU : x ∉ stubs A qA ∪ stubs B qB := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h | h
        · exact hxS.1 (Finset.mem_filter.mp h).1
        · exact hxS.2 (Finset.mem_filter.mp h).1
      rw [happly x]
      simp only [hxU, ↓reduceIte, hxS.1, hqB.1.2 x hxS.2]
  have hresA : restrictPerm A q = qA := by
    ext x
    rw [restrictPerm_apply hpart.1]
    by_cases hxA : x ∈ A
    · have hxnotB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
      have hxnot_stubB : x ∉ stubs B qB := fun h => hxnotB (Finset.mem_filter.mp h).1
      by_cases hxstubA : x ∈ stubs A qA
      · have hxU : x ∈ stubs A qA ∪ stubs B qB := Finset.mem_union_left _ hxstubA
        have hqAx : qA x = x := (Finset.mem_filter.mp hxstubA).2
        rw [happly x]
        simp only [hxU, ↓reduceIte]
        rcases hσ_A x hxstubA with h | h
        · simp [h, hqAx]
        · have hB : σ x ∈ B := (Finset.mem_filter.mp h).1
          have hnotA : σ x ∉ A := Finset.disjoint_right.mp hdisj hB
          simp [hnotA, hqAx]
      · have hxnotU : x ∉ stubs A qA ∪ stubs B qB :=
          Finset.notMem_union.mpr ⟨hxstubA, hxnot_stubB⟩
        rw [happly x]
        simp only [hxnotU, ↓reduceIte, hxA]
        have hqAxA : qA x ∈ A := isPartial_mem hqA.1 hxA
        simp [hqAxA]
    · simp [hxA, hqA.1.2 x hxA]
  have hresB : restrictPerm B q = qB := by
    ext x
    rw [restrictPerm_apply hpart.1]
    by_cases hxB : x ∈ B
    · have hxnotA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
      have hxnot_stubA : x ∉ stubs A qA := fun h => hxnotA (Finset.mem_filter.mp h).1
      by_cases hxstubB : x ∈ stubs B qB
      · have hxU : x ∈ stubs A qA ∪ stubs B qB := Finset.mem_union_right _ hxstubB
        have hqBx : qB x = x := (Finset.mem_filter.mp hxstubB).2
        rw [happly x]
        simp only [hxU, ↓reduceIte]
        rcases hσ_B x hxstubB with h | h
        · simp [h, hqBx]
        · have hA : σ x ∈ A := (Finset.mem_filter.mp h).1
          have hnotB : σ x ∉ B := Finset.disjoint_left.mp hdisj hA
          simp [hnotB, hqBx]
      · have hxnotU : x ∉ stubs A qA ∪ stubs B qB :=
          Finset.notMem_union.mpr ⟨hxnot_stubA, hxstubB⟩
        rw [happly x]
        simp only [hxnotU, ↓reduceIte, hxnotA]
        have hqBxB : qB x ∈ B := isPartial_mem hqB.1 hxB
        simp [hxB, hqBxB]
    · simp [hxB, hqB.1.2 x hxB]
  have hstubs : stubs S q = (stubs A qA ∪ stubs B qB).filter (fun x => σ x = x) := by
    ext x
    simp only [stubs, Finset.mem_filter, ← hun, Finset.mem_union]
    constructor
    · rintro ⟨hxAB, hqx⟩
      by_cases hxU : x ∈ stubs A qA ∪ stubs B qB
      · rw [happly x] at hqx
        simp only [hxU, ↓reduceIte] at hqx
        exact ⟨by simpa [stubs] using hxU, hqx⟩
      · exfalso
        rw [happly x] at hqx
        simp only [hxU, ↓reduceIte] at hqx
        rcases hxAB with hxA | hxB
        · simp only [hxA, ↓reduceIte] at hqx
          exact hxU (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hqx⟩))
        · have hxnotA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
          simp only [hxnotA, ↓reduceIte] at hqx
          exact hxU (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxB, hqx⟩))
    · rintro ⟨hxU, hσx⟩
      have hxU2 : x ∈ stubs A qA ∪ stubs B qB := by
        rcases hxU with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr h)
      refine ⟨?_, ?_⟩
      · rcases hxU with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1
      · rw [happly x]
        simp only [hxU2, ↓reduceIte, hσx]
  refine ⟨hpart, hresA, hresB, hstubs, ?_⟩
  intro hcard_le
  refine ⟨hpart, fun T hTC hTS => ?_⟩
  rcases eq_or_ssubset_of_subset hTS with rfl | hTss
  · rw [cutCard_self hpart, hstubs]
    exact hcard_le
  · rcases hsplit T hTC hTss with hTA | hTB
    · have hcut : cutCard T q = cutCard T qA := by
        unfold cutCard
        congr 1
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxT, hx⟩
          refine ⟨hxT, ?_⟩
          have hxA : x ∈ A := hTA hxT
          by_cases hxstubA : x ∈ stubs A qA
          · exact Or.inl (Finset.mem_filter.mp hxstubA).2
          · have hxnotB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
            have hxnot_stubB : x ∉ stubs B qB := fun h => hxnotB (Finset.mem_filter.mp h).1
            have hxnotU : x ∉ stubs A qA ∪ stubs B qB :=
              Finset.notMem_union.mpr ⟨hxstubA, hxnot_stubB⟩
            rw [happly x] at hx
            simp only [hxnotU, ↓reduceIte, hxA] at hx
            exact hx
        · rintro ⟨hxT, hx⟩
          refine ⟨hxT, ?_⟩
          have hxA : x ∈ A := hTA hxT
          by_cases hxstubA : x ∈ stubs A qA
          · have hxU : x ∈ stubs A qA ∪ stubs B qB := Finset.mem_union_left _ hxstubA
            rw [happly x]
            simp only [hxU, ↓reduceIte]
            rcases hσ_A x hxstubA with h | h
            · exact Or.inl h
            · right
              have hB : σ x ∈ B := (Finset.mem_filter.mp h).1
              exact fun hT => Finset.disjoint_left.mp hdisj (hTA hT) hB
          · have hxnotB : x ∉ B := Finset.disjoint_left.mp hdisj hxA
            have hxnot_stubB : x ∉ stubs B qB := fun h => hxnotB (Finset.mem_filter.mp h).1
            have hxnotU : x ∉ stubs A qA ∪ stubs B qB :=
              Finset.notMem_union.mpr ⟨hxstubA, hxnot_stubB⟩
            rw [happly x]
            simp only [hxnotU, ↓reduceIte, hxA]
            exact hx
      rw [hcut]
      exact hqA.2 T hTC hTA
    · have hcut : cutCard T q = cutCard T qB := by
        unfold cutCard
        congr 1
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxT, hx⟩
          refine ⟨hxT, ?_⟩
          have hxB : x ∈ B := hTB hxT
          by_cases hxstubB : x ∈ stubs B qB
          · exact Or.inl (Finset.mem_filter.mp hxstubB).2
          · have hxnotA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
            have hxnot_stubA : x ∉ stubs A qA := fun h => hxnotA (Finset.mem_filter.mp h).1
            have hxnotU : x ∉ stubs A qA ∪ stubs B qB :=
              Finset.notMem_union.mpr ⟨hxnot_stubA, hxstubB⟩
            rw [happly x] at hx
            simp only [hxnotU, ↓reduceIte, hxnotA] at hx
            exact hx
        · rintro ⟨hxT, hx⟩
          refine ⟨hxT, ?_⟩
          have hxB : x ∈ B := hTB hxT
          by_cases hxstubB : x ∈ stubs B qB
          · have hxU : x ∈ stubs A qA ∪ stubs B qB := Finset.mem_union_right _ hxstubB
            rw [happly x]
            simp only [hxU, ↓reduceIte]
            rcases hσ_B x hxstubB with h | h
            · exact Or.inl h
            · right
              have hA : σ x ∈ A := (Finset.mem_filter.mp h).1
              exact fun hT => Finset.disjoint_right.mp hdisj (hTB hT) hA
          · have hxnotA : x ∉ A := Finset.disjoint_right.mp hdisj hxB
            have hxnot_stubA : x ∉ stubs A qA := fun h => hxnotA (Finset.mem_filter.mp h).1
            have hxnotU : x ∉ stubs A qA ∪ stubs B qB :=
              Finset.notMem_union.mpr ⟨hxnot_stubA, hxstubB⟩
            rw [happly x]
            simp only [hxnotU, ↓reduceIte, hxnotA]
            exact hx
      rw [hcut]
      exact hqB.2 T hTC hTB

noncomputable def fiber [Fintype V] (C : Finset (Finset V)) (S : Finset V) (k : Nat)
    (A B : Finset V) (qA qB : Equiv.Perm V) : Finset (Equiv.Perm V) :=
  (F C S k).filter (fun q => restrictPerm A q = qA ∧ restrictPerm B q = qB)

lemma mem_fiber [Fintype V] {C : Finset (Finset V)} {S : Finset V} {k : Nat}
    {A B : Finset V} {qA qB q : Equiv.Perm V} :
    q ∈ fiber C S k A B qA qB ↔
      q ∈ F C S k ∧ restrictPerm A q = qA ∧ restrictPerm B q = qB := by
  unfold fiber
  rw [Finset.mem_filter]

lemma fiber_structure {S A B : Finset V} {q qA qB : Equiv.Perm V}
    (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hq : isPartial S q) (hresA : restrictPerm A q = qA) (hresB : restrictPerm B q = qB) :
    let UA := stubs A qA
    let UB := stubs B qB
    let MA := UA.filter (fun x => q x ≠ x)
    let MB := UB.filter (fun y => q y ≠ y)
    (∀ x ∈ A, x ∉ UA → q x = qA x) ∧
    (∀ y ∈ B, y ∉ UB → q y = qB y) ∧
    (∀ x ∈ UA, q x = x ∨ q x ∈ MB) ∧
    (∀ y ∈ UB, q y = y ∨ q y ∈ MA) ∧
    MA.card = MB.card ∧
    UA.card + UB.card = (stubs S q).card + 2 * MA.card := by
  intro UA UB MA MB
  have hA1 : ∀ x ∈ A, x ∉ UA → q x = qA x := by
    intro x hxA hxU
    have hne : qA x ≠ x := fun h => hxU (Finset.mem_filter.mpr ⟨hxA, h⟩)
    rw [← hresA, restrictPerm_apply hq.1] at hne ⊢
    by_cases hxa : x ∈ A ∧ q x ∈ A
    · simp [hxa]
    · simp [hxa] at hne
  have hB1 : ∀ y ∈ B, y ∉ UB → q y = qB y := by
    intro y hyB hyU
    have hne : qB y ≠ y := fun h => hyU (Finset.mem_filter.mpr ⟨hyB, h⟩)
    rw [← hresB, restrictPerm_apply hq.1] at hne ⊢
    by_cases hyb : y ∈ B ∧ q y ∈ B
    · simp [hyb]
    · simp [hyb] at hne
  have hAB : ∀ x ∈ UA, q x = x ∨ q x ∈ MB := by
    intro x hxU
    have hxA : x ∈ A := (Finset.mem_filter.mp hxU).1
    have hqAx : qA x = x := (Finset.mem_filter.mp hxU).2
    by_cases hqx : q x = x
    · exact Or.inl hqx
    · right
      have hqxs : q x ∈ S := isPartial_mem hq (hun ▸ Finset.mem_union_left _ hxA)
      rw [← hun, Finset.mem_union] at hqxs
      have hqxB : q x ∈ B := by
        rcases hqxs with hqxA | hqxB
        · exfalso
          rw [← hresA, restrictPerm_apply hq.1] at hqAx
          simp [hxA, hqxA] at hqAx
          exact hqx hqAx
        · exact hqxB
      have hq_not_B : q (q x) ∉ B := by
        rw [hq.1 x]
        exact Finset.disjoint_left.mp hdisj hxA
      have hqBqx : qB (q x) = q x := by
        rw [← hresB, restrictPerm_apply hq.1]
        simp [hq_not_B]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqxB, hqBqx⟩, ?_⟩
      rw [hq.1 x]
      intro heq
      exact Finset.disjoint_left.mp hdisj (heq ▸ hxA) hqxB
  have hBA : ∀ y ∈ UB, q y = y ∨ q y ∈ MA := by
    intro y hyU
    have hyB : y ∈ B := (Finset.mem_filter.mp hyU).1
    have hqBy : qB y = y := (Finset.mem_filter.mp hyU).2
    by_cases hqy : q y = y
    · exact Or.inl hqy
    · right
      have hqys : q y ∈ S := isPartial_mem hq (hun ▸ Finset.mem_union_right _ hyB)
      rw [← hun, Finset.mem_union] at hqys
      have hqyA : q y ∈ A := by
        rcases hqys with hqyA | hqyB
        · exact hqyA
        · exfalso
          rw [← hresB, restrictPerm_apply hq.1] at hqBy
          simp [hyB, hqyB] at hqBy
          exact hqy hqBy
      have hq_not_A : q (q y) ∉ A := by
        rw [hq.1 y]
        exact Finset.disjoint_right.mp hdisj hyB
      have hqAqy : qA (q y) = q y := by
        rw [← hresA, restrictPerm_apply hq.1]
        simp [hq_not_A]
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqyA, hqAqy⟩, ?_⟩
      rw [hq.1 y]
      intro heq
      exact Finset.disjoint_right.mp hdisj (heq ▸ hyB) hqyA
  have hcard_eq : MA.card = MB.card := by
    refine Finset.card_bij (fun x _ => q x) ?_ ?_ ?_
    · intro x hx
      simp only [MA, Finset.mem_filter] at hx
      rcases hAB x hx.1 with h | h
      · exact absurd h hx.2
      · exact h
    · intro x₁ _ x₂ _ h
      exact q.injective h
    · intro y hy
      simp only [MB, Finset.mem_filter] at hy
      rcases hBA y hy.1 with h | h
      · exact absurd h hy.2
      · exact ⟨q y, h, hq.1 y⟩
  have hstubs_eq : stubs S q = UA.filter (fun x => q x = x) ∪ UB.filter (fun y => q y = y) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      simp only [stubs, Finset.mem_filter, ← hun, Finset.mem_union] at hx
      rcases hx.1 with hxA | hxB
      · left
        refine ⟨Finset.mem_filter.mpr ⟨hxA, ?_⟩, hx.2⟩
        rw [← hresA, restrictPerm_apply hq.1]
        simp [hxA, hx.2]
      · right
        refine ⟨Finset.mem_filter.mpr ⟨hxB, ?_⟩, hx.2⟩
        rw [← hresB, restrictPerm_apply hq.1]
        simp [hxB, hx.2]
    · rintro (⟨hxUA, hqx⟩ | ⟨hxUB, hqx⟩)
      · have hxA : x ∈ A := (Finset.mem_filter.mp hxUA).1
        exact Finset.mem_filter.mpr ⟨hun ▸ Finset.mem_union_left _ hxA, hqx⟩
      · have hxB : x ∈ B := (Finset.mem_filter.mp hxUB).1
        exact Finset.mem_filter.mpr ⟨hun ▸ Finset.mem_union_right _ hxB, hqx⟩
  have hdisj_fix : Disjoint (UA.filter (fun x => q x = x)) (UB.filter (fun y => q y = y)) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxA : x ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hyB : x ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    exact Finset.disjoint_left.mp hdisj hxA hyB
  have hsplit_filter : ∀ (U : Finset V),
      (U.filter (fun x => q x = x)).card + (U.filter (fun x => q x ≠ x)).card = U.card := by
    intro U
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hsplitA := hsplit_filter UA
  have hsplitB := hsplit_filter UB
  have hsum : (stubs S q).card = (UA.filter (fun x => q x = x)).card + (UB.filter (fun y => q y = y)).card := by
    rw [hstubs_eq, Finset.card_union_of_disjoint hdisj_fix]
  refine ⟨hA1, hB1, hAB, hBA, hcard_eq, ?_⟩
  change (UA.filter (fun x => q x = x)).card + MA.card = UA.card at hsplitA
  change (UB.filter (fun y => q y = y)).card + MB.card = UB.card at hsplitB
  omega

lemma eq_glue {S A B : Finset V} {q qA qB σ : Equiv.Perm V}
    (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hq : isPartial S q) (hqA : isPartial A qA) (hqB : isPartial B qB)
    (hresA : restrictPerm A q = qA) (hresB : restrictPerm B q = qB)
    (hσ_out : ∀ x ∉ stubs A qA ∪ stubs B qB, σ x = x)
    (hσ_A : ∀ x ∈ stubs A qA, σ x = x ∨ σ x ∈ stubs B qB)
    (hσ_B : ∀ y ∈ stubs B qB, σ y = y ∨ σ y ∈ stubs A qA)
    (hq_U : ∀ x ∈ stubs A qA ∪ stubs B qB, q x = σ x) :
    q = qA * qB * σ := by
  obtain ⟨hA1, hB1, _, _, _, _⟩ := fiber_structure hdisj hun hq hresA hresB
  ext x
  rw [glue_apply hdisj hqA hqB hσ_out hσ_A hσ_B]
  by_cases hxU : x ∈ stubs A qA ∪ stubs B qB
  · simp only [hxU, ↓reduceIte]
    exact hq_U x hxU
  · simp only [hxU, ↓reduceIte]
    by_cases hxA : x ∈ A
    · simp only [hxA, ↓reduceIte]
      exact hA1 x hxA (fun h => hxU (Finset.mem_union_left _ h))
    · simp only [hxA, ↓reduceIte]
      by_cases hxB : x ∈ B
      · exact hB1 x hxB (fun h => hxU (Finset.mem_union_right _ h))
      · have hxS : x ∉ S := by rw [← hun, Finset.mem_union]; tauto
        rw [hq.2 x hxS, hqB.2 x hxB]

lemma two_swap_apply {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (_h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h21 : a₂ ≠ b₁) (_h22 : a₂ ≠ b₂)
    (x : V) :
    (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x =
      if x = a₁ then b₁ else if x = b₁ then a₁ else if x = a₂ then b₂ else if x = b₂ then a₂ else x := by
  rw [Equiv.Perm.mul_apply]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma two_swap_invol {a₁ a₂ b₁ b₂ : V}
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂)
    (x : V) :
    (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) ((Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x) = x := by
  rw [two_swap_apply ha hb h11 h12 h21 h22, two_swap_apply ha hb h11 h12 h21 h22]
  by_cases hx1 : x = a₁
  · rw [hx1]; simp only [↓reduceIte, h11.symm]
  · by_cases hx2 : x = b₁
    · rw [hx2]; simp only [h11.symm, ↓reduceIte]
    · by_cases hx3 : x = a₂
      · rw [hx3]; simp only [ha.symm, h21, ↓reduceIte, h12.symm, hb.symm, h22.symm]
      · by_cases hx4 : x = b₂
        · rw [hx4]; simp only [h12.symm, hb.symm, h22.symm, ↓reduceIte, ha.symm, h21]
        · simp only [hx1, hx2, hx3, hx4, ↓reduceIte]

lemma two_swap_mem [Fintype V] {C : Finset (Finset V)} {S A B : Finset V} {qA qB : Equiv.Perm V}
    {a₁ a₂ b₁ b₂ : V}
    (hdisj : Disjoint A B) (hun : A ∪ B = S) (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hqA : fitsSub C A qA) (hqB : fitsSub C B qB)
    (ha_ne : a₁ ≠ a₂) (hb_ne : b₁ ≠ b₂)
    (hUA : stubs A qA = {a₁, a₂}) (hUB : stubs B qB = {b₁, b₂}) :
    let σ := Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂
    (∀ x, σ (σ x) = x) ∧
    (∀ x ∉ stubs A qA ∪ stubs B qB, σ x = x) ∧
    (∀ x ∈ stubs A qA, σ x = x ∨ σ x ∈ stubs B qB) ∧
    (∀ y ∈ stubs B qB, σ y = y ∨ σ y ∈ stubs A qA) ∧
    qA * qB * σ ∈ fiber C S 0 A B qA qB := by
  have ha₁ : a₁ ∈ stubs A qA := hUA ▸ Finset.mem_insert_self a₁ {a₂}
  have ha₂ : a₂ ∈ stubs A qA := hUA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
  have hb₁ : b₁ ∈ stubs B qB := hUB ▸ Finset.mem_insert_self b₁ {b₂}
  have hb₂ : b₂ ∈ stubs B qB := hUB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
  have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
  have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
  have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁).1
  have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp hb₂).1
  have h11 : a₁ ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₁B)
  have h12 : a₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₂B)
  have h21 : a₂ ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj ha₂A (h ▸ hb₁B)
  have h22 : a₂ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha₂A (h ▸ hb₂B)
  have happ : ∀ x, (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x =
      if x = a₁ then b₁ else if x = b₁ then a₁ else if x = a₂ then b₂ else if x = b₂ then a₂ else x :=
    two_swap_apply ha_ne hb_ne h11 h12 h21 h22
  have hinv := two_swap_invol ha_ne hb_ne h11 h12 h21 h22
  have hout : ∀ x ∉ stubs A qA ∪ stubs B qB, (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x = x := by
    intro x hx
    rw [happ]
    have hx1 : x ≠ a₁ := fun h => hx (Finset.mem_union_left _ (h ▸ ha₁))
    have hx2 : x ≠ b₁ := fun h => hx (Finset.mem_union_right _ (h ▸ hb₁))
    have hx3 : x ≠ a₂ := fun h => hx (Finset.mem_union_left _ (h ▸ ha₂))
    have hx4 : x ≠ b₂ := fun h => hx (Finset.mem_union_right _ (h ▸ hb₂))
    simp [hx1, hx2, hx3, hx4]
  have hA : ∀ x ∈ stubs A qA, (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x = x ∨
      (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x ∈ stubs B qB := by
    intro x hx
    right
    rw [hUA, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [happ]
    rcases hx with h | h
    · rw [h]; simp only [↓reduceIte]; exact hb₁
    · rw [h]; simp only [ha_ne.symm, h21, ↓reduceIte]; exact hb₂
  have hB : ∀ y ∈ stubs B qB, (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) y = y ∨
      (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) y ∈ stubs A qA := by
    intro y hy
    right
    rw [hUB, Finset.mem_insert, Finset.mem_singleton] at hy
    rw [happ]
    rcases hy with h | h
    · rw [h]; simp only [h11.symm, ↓reduceIte]; exact ha₁
    · rw [h]; simp only [h12.symm, hb_ne.symm, h22.symm, ↓reduceIte]; exact ha₂
  have hspec := glue_spec hdisj hun hsplit hqA hqB hinv hout hA hB
  dsimp only at hspec
  obtain ⟨_, hresA, hresB, hstubs, hfits⟩ := hspec
  have hfil : (stubs A qA ∪ stubs B qB).filter (fun x => (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂) x = x) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx
    rw [Finset.mem_union, hUA, hUB] at hx
    rw [happ]
    rcases hx with hx | hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    · rcases hx with h | h
      · rw [h]; simp [h11.symm]
      · rw [h]; simp [ha_ne.symm, h21, h22.symm]
    · rcases hx with h | h
      · rw [h]; simp [h11.symm, h11]
      · rw [h]; simp [h12.symm, hb_ne.symm, h22.symm, h22]
  have hcard0 : (stubs S (qA * qB * (Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂))).card = 0 := by
    rw [hstubs, hfil, Finset.card_empty]
  refine ⟨hinv, hout, hA, hB, ?_⟩
  rw [mem_fiber, mem_F]
  exact ⟨⟨hfits (by rw [← hstubs, hcard0]; omega), hcard0⟩, hresA, hresB⟩

lemma fiber_card [Fintype V] {C : Finset (Finset V)} {S A B : Finset V} {i j k : Nat}
    {qA qB : Equiv.Perm V}
    (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hqA : qA ∈ F C A i) (hqB : qB ∈ F C B j)
    (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) :
    (fiber C S k A B qA qB).card =
      if i + j = k then 1
      else if i + j = k + 2 then i * j
      else if i = 2 ∧ j = 2 ∧ k = 0 then 2
      else 0 := by
  rw [mem_F] at hqA hqB
  set UA := stubs A qA
  set UB := stubs B qB
  have hdisjU : Disjoint UA UB := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
  by_cases h0 : i + j = k
  · simp only [h0, ↓reduceIte]
    have hspec := glue_spec hdisj hun hsplit hqA.1 hqB.1 (σ := 1)
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl)
    dsimp only at hspec
    obtain ⟨_, hresA, hresB, hstubs, hfits⟩ := hspec
    have hstub_card : (stubs S (qA * qB * 1)).card = k := by
      rw [hstubs]
      have hfil : (UA ∪ UB).filter (fun x => (1 : Equiv.Perm V) x = x) = UA ∪ UB := by
        ext x; simp
      change ((UA ∪ UB).filter (fun x => (1 : Equiv.Perm V) x = x)).card = k
      rw [hfil, Finset.card_union_of_disjoint hdisjU]
      omega
    have hmem : qA * qB * 1 ∈ fiber C S k A B qA qB := by
      rw [mem_fiber, mem_F]
      refine ⟨⟨hfits (by rw [← hstubs, hstub_card]; exact hk), hstub_card⟩, hresA, hresB⟩
    have heq : fiber C S k A B qA qB = {qA * qB * 1} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        rw [mem_fiber, mem_F] at hq
        obtain ⟨_, _, _, _, hcard_eq, hsum_eq⟩ :=
          fiber_structure hdisj hun hq.1.1.1 hq.2.1 hq.2.2
        change UA.card + UB.card = (stubs S q).card + 2 * (UA.filter (fun x => q x ≠ x)).card at hsum_eq
        change (UA.filter (fun x => q x ≠ x)).card = (UB.filter (fun y => q y ≠ y)).card at hcard_eq
        have hMA0 : (UA.filter (fun x => q x ≠ x)).card = 0 := by omega
        have hMA_empty : UA.filter (fun x => q x ≠ x) = ∅ := Finset.card_eq_zero.mp hMA0
        have hMB_empty : UB.filter (fun y => q y ≠ y) = ∅ := by
          rw [← Finset.card_eq_zero]; omega
        refine eq_glue hdisj hun hq.1.1.1 hqA.1.1 hqB.1.1 hq.2.1 hq.2.2
          (fun _ _ => rfl) (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl) ?_
        intro x hxU
        rw [Equiv.Perm.one_apply]
        rcases Finset.mem_union.mp hxU with hxA | hxB
        · by_contra hne
          have hmem2 : x ∈ UA.filter (fun z => q z ≠ z) := Finset.mem_filter.mpr ⟨hxA, hne⟩
          rw [hMA_empty] at hmem2
          exact Finset.notMem_empty x hmem2
        · by_contra hne
          have hmem2 : x ∈ UB.filter (fun z => q z ≠ z) := Finset.mem_filter.mpr ⟨hxB, hne⟩
          rw [hMB_empty] at hmem2
          exact Finset.notMem_empty x hmem2
      · rintro rfl
        exact hmem
    rw [heq, Finset.card_singleton]
  · simp only [h0, ↓reduceIte]
    by_cases h1 : i + j = k + 2
    · simp only [h1, ↓reduceIte]
      have hswap_ok : ∀ a ∈ UA, ∀ b ∈ UB,
          qA * qB * Equiv.swap a b ∈ fiber C S k A B qA qB := by
        intro a ha b hb
        have haA : a ∈ A := (Finset.mem_filter.mp ha).1
        have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
        have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj haA (h ▸ hbB)
        have hspec := glue_spec hdisj hun hsplit hqA.1 hqB.1 (σ := Equiv.swap a b)
          (fun x => by simp [Equiv.swap_apply_def]; split_ifs <;> simp_all)
          (fun x hx => by
            have hxa : x ≠ a := fun h => hx (Finset.mem_union_left _ (h ▸ ha))
            have hxb : x ≠ b := fun h => hx (Finset.mem_union_right _ (h ▸ hb))
            exact Equiv.swap_apply_of_ne_of_ne hxa hxb)
          (fun x hx => by
            by_cases hxa : x = a
            · right; subst hxa; rw [Equiv.swap_apply_left]; exact hb
            · left
              have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
              have hxb : x ≠ b := fun h => Finset.disjoint_left.mp hdisj hxA (h ▸ hbB)
              exact Equiv.swap_apply_of_ne_of_ne hxa hxb)
          (fun y hy => by
            by_cases hyb : y = b
            · right; subst hyb; rw [Equiv.swap_apply_right]; exact ha
            · left
              have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
              have hya : y ≠ a := fun h => Finset.disjoint_right.mp hdisj hyB (h ▸ haA)
              exact Equiv.swap_apply_of_ne_of_ne hya hyb)
        dsimp only at hspec
        obtain ⟨_, hresA, hresB, hstubs, hfits⟩ := hspec
        have hfil : (UA ∪ UB).filter (fun x => Equiv.swap a b x = x) = (UA ∪ UB) \ {a, b} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
          constructor
          · rintro ⟨hx, heq⟩
            refine ⟨hx, fun h => ?_, fun h => ?_⟩
            · subst h; rw [Equiv.swap_apply_left] at heq; exact hab heq.symm
            · subst h; rw [Equiv.swap_apply_right] at heq; exact hab heq
          · rintro ⟨hx, hxa, hxb⟩
            exact ⟨hx, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩
        have hsub : {a, b} ⊆ UA ∪ UB := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_union_left _ ha
          · exact Finset.mem_union_right _ hb
        have hcard : (stubs S (qA * qB * Equiv.swap a b)).card = k := by
          rw [hstubs]
          change ((UA ∪ UB).filter (fun x => Equiv.swap a b x = x)).card = k
          rw [hfil, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisjU,
            Finset.card_pair hab]
          omega
        rw [mem_fiber, mem_F]
        exact ⟨⟨hfits (by rw [← hstubs, hcard]; exact hk), hcard⟩, hresA, hresB⟩
      have heq : fiber C S k A B qA qB =
          (UA ×ˢ UB).image (fun p => qA * qB * Equiv.swap p.1 p.2) := by
        ext q
        simp only [Finset.mem_image, Finset.mem_product]
        constructor
        · intro hq
          rw [mem_fiber, mem_F] at hq
          obtain ⟨_, _, hAB, _, hcard_eq, hsum_eq⟩ :=
            fiber_structure hdisj hun hq.1.1.1 hq.2.1 hq.2.2
          change UA.card + UB.card = (stubs S q).card + 2 * (UA.filter (fun x => q x ≠ x)).card at hsum_eq
          change (UA.filter (fun x => q x ≠ x)).card = (UB.filter (fun y => q y ≠ y)).card at hcard_eq
          have hMA1 : (UA.filter (fun x => q x ≠ x)).card = 1 := by omega
          have hMB1 : (UB.filter (fun y => q y ≠ y)).card = 1 := by omega
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hMA1
          obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hMB1
          have ha_mem : a ∈ UA.filter (fun x => q x ≠ x) := ha_eq ▸ Finset.mem_singleton_self a
          have hb_mem : b ∈ UB.filter (fun y => q y ≠ y) := hb_eq ▸ Finset.mem_singleton_self b
          have ha : a ∈ UA := (Finset.mem_filter.mp ha_mem).1
          have hb : b ∈ UB := (Finset.mem_filter.mp hb_mem).1
          have hqa_ne : q a ≠ a := (Finset.mem_filter.mp ha_mem).2
          have hqa_mb : q a ∈ UB.filter (fun y => q y ≠ y) := by
            rcases hAB a ha with h | h
            · exact absurd h hqa_ne
            · exact h
          rw [hb_eq, Finset.mem_singleton] at hqa_mb
          have hqb : q b = a := by rw [← hqa_mb, hq.1.1.1.1 a]
          have haA : a ∈ A := (Finset.mem_filter.mp ha).1
          have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
          refine ⟨(a, b), ⟨ha, hb⟩, Eq.symm (eq_glue hdisj hun hq.1.1.1 hqA.1.1 hqB.1.1 hq.2.1 hq.2.2
            (fun z hz => by
              have hza : z ≠ a := fun h => hz (Finset.mem_union_left _ (h ▸ ha))
              have hzb : z ≠ b := fun h => hz (Finset.mem_union_right _ (h ▸ hb))
              exact Equiv.swap_apply_of_ne_of_ne hza hzb)
            (fun z hz => by
              by_cases hza : z = a
              · right; subst hza; rw [Equiv.swap_apply_left]; exact hb
              · left
                have hzA : z ∈ A := (Finset.mem_filter.mp hz).1
                have hzb : z ≠ b := fun h => Finset.disjoint_left.mp hdisj hzA (h ▸ hbB)
                exact Equiv.swap_apply_of_ne_of_ne hza hzb)
            (fun z hz => by
              by_cases hzb : z = b
              · right; subst hzb; rw [Equiv.swap_apply_right]; exact ha
              · left
                have hzB : z ∈ B := (Finset.mem_filter.mp hz).1
                have hza : z ≠ a := fun h => Finset.disjoint_right.mp hdisj hzB (h ▸ haA)
                exact Equiv.swap_apply_of_ne_of_ne hza hzb) ?_)⟩
          intro x hxU
          by_cases hxa : x = a
          · subst hxa; rw [Equiv.swap_apply_left, hqa_mb]
          · by_cases hxb : x = b
            · subst hxb; rw [Equiv.swap_apply_right, hqb]
            · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
              rcases Finset.mem_union.mp hxU with hxA | hxB
              · by_contra hne
                have hmem2 : x ∈ UA.filter (fun z => q z ≠ z) := Finset.mem_filter.mpr ⟨hxA, hne⟩
                rw [ha_eq, Finset.mem_singleton] at hmem2
                exact hxa hmem2
              · by_contra hne
                have hmem2 : x ∈ UB.filter (fun z => q z ≠ z) := Finset.mem_filter.mpr ⟨hxB, hne⟩
                rw [hb_eq, Finset.mem_singleton] at hmem2
                exact hxb hmem2
        · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
          exact hswap_ok a ha b hb
      rw [heq, Finset.card_image_of_injOn, Finset.card_product]
      · simp [UA, UB, hqA.2, hqB.2]
      · intro p₁ hp₁ p₂ hp₂ heq_perm
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
        rcases hp₁ with ⟨ha₁, hb₁⟩
        rcases hp₂ with ⟨ha₂, hb₂⟩
        have hsw : Equiv.swap a₁ b₁ = Equiv.swap a₂ b₂ := mul_left_cancel heq_perm
        have h1 : (Equiv.swap a₁ b₁) a₁ = (Equiv.swap a₂ b₂) a₁ := congrArg (fun f => f a₁) hsw
        rw [Equiv.swap_apply_left] at h1
        have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
        have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
        have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁).1
        have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp hb₂).1
        have ha₁_eq : a₁ = a₂ := by
          by_contra hne
          have ha₁_not_b₂ : a₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₂B)
          rw [Equiv.swap_apply_of_ne_of_ne hne ha₁_not_b₂] at h1
          exact Finset.disjoint_left.mp hdisj (h1 ▸ ha₁A) hb₁B
        subst ha₁_eq
        have hb₁_eq : b₁ = b₂ := by
          rw [Equiv.swap_apply_left] at h1
          exact h1
        subst hb₁_eq
        rfl
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = 2 ∧ j = 2 ∧ k = 0
      · rcases h2 with ⟨rfl, rfl, rfl⟩
        obtain ⟨a₁, a₂, ha_ne, hUA⟩ := Finset.card_eq_two.mp (hqA.2 : UA.card = 2)
        obtain ⟨b₁, b₂, hb_ne, hUB⟩ := Finset.card_eq_two.mp (hqB.2 : UB.card = 2)
        have ha₁ : a₁ ∈ UA := hUA ▸ Finset.mem_insert_self a₁ {a₂}
        have ha₂ : a₂ ∈ UA := hUA ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂)
        have hb₁ : b₁ ∈ UB := hUB ▸ Finset.mem_insert_self b₁ {b₂}
        have hb₂ : b₂ ∈ UB := hUB ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
        have hm₁ := two_swap_mem hdisj hun hsplit hqA.1 hqB.1 ha_ne hb_ne hUA hUB
        have hm₂ := two_swap_mem hdisj hun hsplit hqA.1 hqB.1 ha_ne hb_ne.symm hUA (hUB.trans (Finset.pair_comm b₁ b₂))
        dsimp only at hm₁ hm₂
        obtain ⟨_, hout₁, hA₁, hB₁, hmem₁⟩ := hm₁
        obtain ⟨_, hout₂, hA₂, hB₂, hmem₂⟩ := hm₂
        let σ₁ := Equiv.swap a₁ b₁ * Equiv.swap a₂ b₂
        let σ₂ := Equiv.swap a₁ b₂ * Equiv.swap a₂ b₁
        have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
        have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
        have hb₁B : b₁ ∈ B := (Finset.mem_filter.mp hb₁).1
        have hb₂B : b₂ ∈ B := (Finset.mem_filter.mp hb₂).1
        have h11 : a₁ ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₁B)
        have h12 : a₁ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha₁A (h ▸ hb₂B)
        have h21 : a₂ ≠ b₁ := fun h => Finset.disjoint_left.mp hdisj ha₂A (h ▸ hb₁B)
        have h22 : a₂ ≠ b₂ := fun h => Finset.disjoint_left.mp hdisj ha₂A (h ▸ hb₂B)
        have hne_q : qA * qB * σ₁ ≠ qA * qB * σ₂ := by
          intro h
          have hsw := mul_left_cancel h
          have ha := congrArg (fun f => f a₁) hsw
          change σ₁ a₁ = σ₂ a₁ at ha
          rw [two_swap_apply ha_ne hb_ne h11 h12 h21 h22,
              two_swap_apply ha_ne hb_ne.symm h12 h11 h22 h21] at ha
          simp only [↓reduceIte] at ha
          exact hb_ne ha
        have heq : fiber C S 0 A B qA qB = {qA * qB * σ₁, qA * qB * σ₂} := by
          ext q
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hq
            rw [mem_fiber, mem_F] at hq
            obtain ⟨_, _, hAB, _, hcard_eq, hsum_eq⟩ :=
              fiber_structure hdisj hun hq.1.1.1 hq.2.1 hq.2.2
            change UA.card + UB.card = (stubs S q).card + 2 * (UA.filter (fun x => q x ≠ x)).card at hsum_eq
            change (UA.filter (fun x => q x ≠ x)).card = (UB.filter (fun y => q y ≠ y)).card at hcard_eq
            have hMA2 : (UA.filter (fun x => q x ≠ x)).card = 2 := by omega
            have hMA_eq : UA.filter (fun x => q x ≠ x) = UA :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            have hqa₁ : q a₁ ∈ UB := by
              have ha₁_m : a₁ ∈ UA.filter (fun x => q x ≠ x) := by rw [hMA_eq]; exact ha₁
              rcases hAB a₁ ha₁ with h | h
              · exact absurd h (Finset.mem_filter.mp ha₁_m).2
              · exact (Finset.mem_filter.mp h).1
            have hqa₂ : q a₂ ∈ UB := by
              have ha₂_m : a₂ ∈ UA.filter (fun x => q x ≠ x) := by rw [hMA_eq]; exact ha₂
              rcases hAB a₂ ha₂ with h | h
              · exact absurd h (Finset.mem_filter.mp ha₂_m).2
              · exact (Finset.mem_filter.mp h).1
            rw [hUB, Finset.mem_insert, Finset.mem_singleton] at hqa₁ hqa₂
            rcases hqa₁ with h1 | h1
            · left
              have h2 : q a₂ = b₂ := by
                rcases hqa₂ with h2 | h2
                · exfalso; exact ha_ne (q.injective (h1.trans h2.symm))
                · exact h2
              have hb1 : q b₁ = a₁ := by rw [← h1, hq.1.1.1.1 a₁]
              have hb2 : q b₂ = a₂ := by rw [← h2, hq.1.1.1.1 a₂]
              refine eq_glue hdisj hun hq.1.1.1 hqA.1.1 hqB.1.1 hq.2.1 hq.2.2 hout₁ hA₁ hB₁ ?_
              intro x hxU
              rw [two_swap_apply ha_ne hb_ne h11 h12 h21 h22]
              change x ∈ UA ∪ UB at hxU
              rw [Finset.mem_union, hUA, hUB] at hxU
              rcases hxU with hx | hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              · rcases hx with rfl | rfl
                · simp [h1]
                · simp [h2, ha_ne.symm, h21]
              · rcases hx with rfl | rfl
                · simp [hb1, h11.symm]
                · simp [hb2, h12.symm, hb_ne.symm, h22.symm]
            · right
              have h2 : q a₂ = b₁ := by
                rcases hqa₂ with h2 | h2
                · exact h2
                · exfalso; exact ha_ne (q.injective (h1.trans h2.symm))
              have hb1 : q b₁ = a₂ := by rw [← h2, hq.1.1.1.1 a₂]
              have hb2 : q b₂ = a₁ := by rw [← h1, hq.1.1.1.1 a₁]
              refine eq_glue hdisj hun hq.1.1.1 hqA.1.1 hqB.1.1 hq.2.1 hq.2.2 hout₂ hA₂ hB₂ ?_
              intro x hxU
              rw [two_swap_apply ha_ne hb_ne.symm h12 h11 h22 h21]
              change x ∈ UA ∪ UB at hxU
              rw [Finset.mem_union, hUA, hUB] at hxU
              rcases hxU with hx | hx <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              · rcases hx with rfl | rfl
                · simp [h1]
                · simp [h2, ha_ne.symm, h22]
              · rcases hx with rfl | rfl
                · simp [hb1, h11.symm, hb_ne, h21.symm]
                · simp [hb2, h12.symm]
          · rintro (rfl | rfl)
            · exact hmem₁
            · exact hmem₂
        rw [heq, Finset.card_pair hne_q]
        simp
      · simp only [h2, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rw [mem_fiber, mem_F] at hq
        obtain ⟨_, _, _, _, hcard_eq, hsum_eq⟩ :=
          fiber_structure hdisj hun hq.1.1.1 hq.2.1 hq.2.2
        change UA.card + UB.card = (stubs S q).card + 2 * (UA.filter (fun x => q x ≠ x)).card at hsum_eq
        change (UA.filter (fun x => q x ≠ x)).card = (UB.filter (fun y => q y ≠ y)).card at hcard_eq
        have hleA : (UA.filter (fun x => q x ≠ x)).card ≤ i := by
          rw [← hqA.2]; exact Finset.card_le_card (Finset.filter_subset _ _)
        have hleB : (UB.filter (fun y => q y ≠ y)).card ≤ j := by
          rw [← hqB.2]; exact Finset.card_le_card (Finset.filter_subset _ _)
        omega

lemma dp_sum [Fintype V] {C : Finset (Finset V)} {S A B : Finset V} {k : Nat}
    (_hdisj : Disjoint A B) (hun : A ∪ B = S) :
    (F C S k).card = ∑ qA ∈ G C A, ∑ qB ∈ G C B, (fiber C S k A B qA qB).card := by
  have heq : F C S k = (G C A ×ˢ G C B).biUnion (fun p => fiber C S k A B p.1 p.2) := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_product, mem_G, mem_fiber]
    constructor
    · intro hq
      have hq2 := hq
      rw [mem_F] at hq2
      refine ⟨(restrictPerm A q, restrictPerm B q), ⟨?_, ?_⟩, hq, rfl, rfl⟩
      · exact restrictPerm_fitsSub hq2.1 (hun ▸ Finset.subset_union_left)
      · exact restrictPerm_fitsSub hq2.1 (hun ▸ Finset.subset_union_right)
    · rintro ⟨⟨qA, qB⟩, _, hq, _, _⟩
      exact hq
  have hdisj_fib : ((G C A ×ˢ G C B : Finset (Equiv.Perm V × Equiv.Perm V)) : Set (Equiv.Perm V × Equiv.Perm V)).PairwiseDisjoint
      (fun p => fiber C S k A B p.1 p.2) := by
    rintro ⟨qA1, qB1⟩ _ ⟨qA2, qB2⟩ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [mem_fiber] at h1 h2
    apply hne
    exact Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)
  rw [heq, Finset.card_biUnion hdisj_fib, Finset.sum_product]

lemma sum_const_fiber_even [Fintype V] {C : Finset (Finset V)} {S A B : Finset V} {k : Nat}
    (hA : A ∈ C) (hB : B ∈ C) (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hk : k ≤ 2) (hevA : Even A.card) (hevB : Even B.card) :
    (F C S k).card =
      if k = 0 then (F C A 0).card * (F C B 0).card + 2 * (F C A 2).card * (F C B 2).card
      else if k = 2 then (F C A 0).card * (F C B 2).card + (F C A 2).card * (F C B 0).card +
        4 * (F C A 2).card * (F C B 2).card
      else 0 := by
  rw [dp_sum hdisj hun]
  obtain ⟨hGA, hdisjA⟩ := G_eq_even hA hevA
  obtain ⟨hGB, hdisjB⟩ := G_eq_even hB hevB
  rw [hGA, hGB, Finset.sum_union hdisjA]
  have hterm : ∀ (i j : Nat), i ≤ 2 → j ≤ 2 →
      (∑ qA ∈ F C A i, ∑ qB ∈ F C B j, (fiber C S k A B qA qB).card) =
        (F C A i).card * (F C B j).card *
          (if i + j = k then 1 else if i + j = k + 2 then i * j else if i = 2 ∧ j = 2 ∧ k = 0 then 2 else 0) := by
    intro i j hi hj
    calc ∑ qA ∈ F C A i, ∑ qB ∈ F C B j, (fiber C S k A B qA qB).card
        = ∑ qA ∈ F C A i, ∑ _qB ∈ F C B j,
            (if i + j = k then 1 else if i + j = k + 2 then i * j else if i = 2 ∧ j = 2 ∧ k = 0 then 2 else 0) := by
          refine Finset.sum_congr rfl fun qA hqA => Finset.sum_congr rfl fun qB hqB => ?_
          exact fiber_card hdisj hun hsplit hqA hqB hi hj hk
      _ = _ := by simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  have hsumA0 : ∑ qA ∈ F C A 0, ∑ qB ∈ F C B 0 ∪ F C B 2, (fiber C S k A B qA qB).card =
      (∑ qA ∈ F C A 0, ∑ qB ∈ F C B 0, (fiber C S k A B qA qB).card) +
      (∑ qA ∈ F C A 0, ∑ qB ∈ F C B 2, (fiber C S k A B qA qB).card) := by
    simp only [Finset.sum_union hdisjB, Finset.sum_add_distrib]
  have hsumA2 : ∑ qA ∈ F C A 2, ∑ qB ∈ F C B 0 ∪ F C B 2, (fiber C S k A B qA qB).card =
      (∑ qA ∈ F C A 2, ∑ qB ∈ F C B 0, (fiber C S k A B qA qB).card) +
      (∑ qA ∈ F C A 2, ∑ qB ∈ F C B 2, (fiber C S k A B qA qB).card) := by
    simp only [Finset.sum_union hdisjB, Finset.sum_add_distrib]
  rw [hsumA0, hsumA2, hterm 0 0 (by omega) (by omega), hterm 0 2 (by omega) (by omega),
    hterm 2 0 (by omega) (by omega), hterm 2 2 (by omega) (by omega)]
  rcases Nat.lt_trichotomy k 1 with hk0 | hk1 | hk2
  · have : k = 0 := by omega
    subst this; simp; ring
  · have : k = 1 := hk1
    subst this; simp
  · have : k = 2 := by omega
    subst this; simp; ring

lemma dp_even_even [Fintype V] {C : Finset (Finset V)} {S A B : Finset V}
    (hA : A ∈ C) (hB : B ∈ C) (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hevA : Even A.card) (hevB : Even B.card) :
    ((F C S 0).card, (F C S 2).card) =
      comb ((F C A 0).card, (F C A 2).card) ((F C B 0).card, (F C B 2).card) := by
  ext <;> simp only [comb]
  · rw [sum_const_fiber_even hA hB hdisj hun hsplit (by omega) hevA hevB]; simp
  · rw [sum_const_fiber_even hA hB hdisj hun hsplit (by omega) hevA hevB]; simp

lemma dp_odd_odd [Fintype V] {C : Finset (Finset V)} {S A B : Finset V}
    (hA : A ∈ C) (hB : B ∈ C) (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hoddA : ¬ Even A.card) (hoddB : ¬ Even B.card) :
    (F C S 0).card = (F C A 1).card * (F C B 1).card ∧
    (F C S 2).card = (F C A 1).card * (F C B 1).card := by
  constructor <;> {
    rw [dp_sum hdisj hun, G_eq_odd hA hoddA, G_eq_odd hB hoddB]
    calc ∑ qA ∈ F C A 1, ∑ qB ∈ F C B 1, (fiber C S _ A B qA qB).card
        = ∑ qA ∈ F C A 1, ∑ _qB ∈ F C B 1, 1 := by
          refine Finset.sum_congr rfl fun qA hqA => Finset.sum_congr rfl fun qB hqB => ?_
          rw [fiber_card hdisj hun hsplit hqA hqB (by omega) (by omega) (by omega)]
          simp
      _ = _ := by simp [Finset.sum_const, smul_eq_mul]
  }

lemma dp_even_odd [Fintype V] {C : Finset (Finset V)} {S A B : Finset V}
    (hA : A ∈ C) (hB : B ∈ C) (hdisj : Disjoint A B) (hun : A ∪ B = S)
    (hsplit : ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B)
    (hevA : Even A.card) (hoddB : ¬ Even B.card) :
    (F C S 1).card = ((F C A 0).card + 2 * (F C A 2).card) * (F C B 1).card := by
  rw [dp_sum hdisj hun]
  obtain ⟨hGA, hdisjA⟩ := G_eq_even hA hevA
  rw [hGA, G_eq_odd hB hoddB, Finset.sum_union hdisjA]
  have hterm : ∀ (i : Nat), i ≤ 2 →
      (∑ qA ∈ F C A i, ∑ qB ∈ F C B 1, (fiber C S 1 A B qA qB).card) =
        (F C A i).card * (F C B 1).card * (if i = 0 then 1 else if i = 2 then 2 else 0) := by
    intro i hi
    calc ∑ qA ∈ F C A i, ∑ qB ∈ F C B 1, (fiber C S 1 A B qA qB).card
        = ∑ qA ∈ F C A i, ∑ _qB ∈ F C B 1, (if i = 0 then 1 else if i = 2 then 2 else 0) := by
          refine Finset.sum_congr rfl fun qA hqA => Finset.sum_congr rfl fun qB hqB => ?_
          rw [fiber_card hdisj hun hsplit hqA hqB hi (by omega) (by omega)]
          rcases Nat.lt_trichotomy i 1 with h | h | h
          · have : i = 0 := by omega
            subst this; simp
          · subst h; simp
          · have : i = 2 := by omega
            subst this; simp
      _ = _ := by simp [Finset.sum_const, smul_eq_mul, mul_assoc]
  rw [hterm 0 (by omega), hterm 2 (by omega)]
  simp; ring

lemma dp_singleton [Fintype V] {C : Finset (Finset V)} {S : Finset V}
    (hcard : S.card = 1) :
    (F C S 1).card = 1 := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  have h1 : (1 : Equiv.Perm V) ∈ F C {v} 1 := by
    rw [mem_F]
    refine ⟨⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun T hTC hT => ?_⟩, ?_⟩
    · have hcut : cutCard T (1 : Equiv.Perm V) = T.card := by
        unfold cutCard
        congr 1
        ext x; simp
      rw [hcut]
      have := Finset.card_le_card hT
      simp at this
      omega
    · have hst : stubs {v} (1 : Equiv.Perm V) = {v} := by
        ext x; simp [stubs]
      rw [hst, Finset.card_singleton]
  have heq : F C {v} 1 = {1} := by
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      rw [mem_F] at hq
      ext x
      by_cases hx : x = v
      · subst hx
        rw [Equiv.Perm.one_apply]
        by_contra hne
        have hnot : q x ∉ ({x} : Finset V) := by simp [hne]
        have h2 := hq.1.1.2 (q x) hnot
        rw [hq.1.1.1 x] at h2
        exact hne h2.symm
      · exact hq.1.1.2 x (by simp [hx])
    · rintro rfl; exact h1
  rw [heq, Finset.card_singleton]

end PermDP

section TreeDP

variable {V : Type*} [Fintype V] [DecidableEq V]

def isTree (C : Finset (Finset V)) : Prop :=
  Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
  (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
  ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧ A ∪ B = S

def allEvenOrLeaf (C : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ T ∈ C, T ⊆ S → T.card = 1 ∨ Even T.card

def strictEvenOrLeaf (C : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ T ∈ C, T ⊂ S → T.card = 1 ∨ Even T.card

lemma tree_child_mem {C : Finset (Finset V)} (hC : isTree C)
    {S A B : Finset V} (hA : A ∈ C) (hB : B ∈ C) (hdisj : Disjoint A B) (hun : A ∪ B = S) :
    A.card < S.card ∧ B.card < S.card ∧ ∀ T ∈ C, T ⊂ S → T ⊆ A ∨ T ⊆ B := by
  have hAne : 0 < A.card := Finset.Nonempty.card_pos (hC.2.1 A hA)
  have hBne : 0 < B.card := Finset.Nonempty.card_pos (hC.2.1 B hB)
  have hcard : A.card + B.card = S.card := by
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  refine ⟨by omega, by omega, fun T hT hTss => ?_⟩
  have hTS : T ⊆ S := hTss.1
  rcases hC.2.2.1 T hT A hA with hTA_disj | hTA | hAT
  · right
    intro x hxT
    have hxAB : x ∈ A ∪ B := hun ▸ hTS hxT
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · exact absurd hxA (Finset.disjoint_left.mp hTA_disj hxT)
    · exact hxB
  · exact Or.inl hTA
  · rcases hC.2.2.1 T hT B hB with hTB_disj | hTB | hBT
    · left
      intro x hxT
      have hxAB : x ∈ A ∪ B := hun ▸ hTS hxT
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact hxA
      · exact absurd hxB (Finset.disjoint_left.mp hTB_disj hxT)
    · exfalso
      obtain ⟨a, ha⟩ := hC.2.1 A hA
      exact Finset.disjoint_left.mp hdisj ha (hTB (hAT ha))
    · exfalso
      apply hTss.2
      rw [← hun]
      exact Finset.union_subset hAT hBT

lemma tree_dp (C : Finset (Finset V)) (hC : isTree C) :
    ∀ (m : Nat) (S : Finset V), S ∈ C → S.card = m →
      (Even S.card →
        (F C S 0).card ≤ (E (S.card / 2)).1 ∧
        (F C S 2).card ≤ (E (S.card / 2)).2 ∧
        (((F C S 0).card = (E (S.card / 2)).1 ∧ (F C S 2).card = (E (S.card / 2)).2) ↔
          allEvenOrLeaf C S)) ∧
      (¬ Even S.card →
        (F C S 1).card ≤ (E (S.card / 2 + 1)).1 ∧
        ((F C S 1).card = (E (S.card / 2 + 1)).1 ↔ strictEvenOrLeaf C S)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hS hm
    have hSne : 0 < S.card := Finset.Nonempty.card_pos (hC.2.1 S hS)
    constructor
    · intro hevS
      obtain ⟨k, hk_eq⟩ := hevS
      have hk_div : S.card / 2 = k := by omega
      have hk1 : 1 ≤ k := by omega
      rw [hk_div]
      by_cases hk_one : k = 1
      · subst hk_one
        have hgt1 : 1 < S.card := by omega
        obtain ⟨A, hA, B, hB, hdisj, hun⟩ := hC.2.2.2 S hS hgt1
        obtain ⟨_, _, hsplit⟩ := tree_child_mem hC hA hB hdisj hun
        have hAne : 0 < A.card := Finset.Nonempty.card_pos (hC.2.1 A hA)
        have hBne : 0 < B.card := Finset.Nonempty.card_pos (hC.2.1 B hB)
        have hsum : A.card + B.card = S.card := by rw [← hun, Finset.card_union_of_disjoint hdisj]
        have hAc : A.card = 1 := by omega
        have hBc : B.card = 1 := by omega
        have hoddA : ¬ Even A.card := by rw [hAc]; decide
        have hoddB : ¬ Even B.card := by rw [hBc]; decide
        obtain ⟨h0, h2⟩ := dp_odd_odd hA hB hdisj hun hsplit hoddA hoddB
        rw [dp_singleton hAc, dp_singleton hBc] at h0 h2
        rw [h0, h2, E_one]
        refine ⟨le_rfl, le_rfl, ⟨fun _ => ?_, fun _ => ⟨rfl, rfl⟩⟩⟩
        intro T hT hTS
        rcases eq_or_ssubset_of_subset hTS with rfl | hTss
        · right; exact ⟨1, hk_eq⟩
        · left
          have hTne : 0 < T.card := Finset.Nonempty.card_pos (hC.2.1 T hT)
          rcases hsplit T hT hTss with hTA | hTB
          · have := Finset.card_le_card hTA; omega
          · have := Finset.card_le_card hTB; omega
      · have hk2 : 2 ≤ k := by omega
        have hgt1 : 1 < S.card := by omega
        obtain ⟨A, hA, B, hB, hdisj, hun⟩ := hC.2.2.2 S hS hgt1
        obtain ⟨hAlt, hBlt, hsplit⟩ := tree_child_mem hC hA hB hdisj hun
        have hAne : 0 < A.card := Finset.Nonempty.card_pos (hC.2.1 A hA)
        have hBne : 0 < B.card := Finset.Nonempty.card_pos (hC.2.1 B hB)
        have hsum : A.card + B.card = S.card := by rw [← hun, Finset.card_union_of_disjoint hdisj]
        by_cases hevA : Even A.card
        · have hevB : Even B.card := by
            obtain ⟨a, ha⟩ := hevA
            refine ⟨k - a, by omega⟩
          have ihA := (ih A.card (hm ▸ hAlt) A hA rfl).1 hevA
          have ihB := (ih B.card (hm ▸ hBlt) B hB rfl).1 hevB
          have ha1 : 1 ≤ A.card / 2 := by obtain ⟨a, ha⟩ := hevA; omega
          have hb1 : 1 ≤ B.card / 2 := by obtain ⟨b, hb⟩ := hevB; omega
          have hab : A.card / 2 + B.card / 2 = k := by
            obtain ⟨a, ha⟩ := hevA; obtain ⟨b, hb⟩ := hevB; omega
          have hdp := dp_even_even hA hB hdisj hun hsplit hevA hevB
          have hE : E k = comb (E (A.card / 2)) (E (B.card / 2)) := by
            rw [comb_E, hab]
          obtain ⟨hX0, hX2⟩ := E_pos ha1
          obtain ⟨hY0, hY2⟩ := E_pos hb1
          have hcl := comb_le_iff ihA.1 ihA.2.1 ihB.1 ihB.2.1 hX0 hX2 hY0 hY2
          have hS0 : (F C S 0).card = (comb ((F C A 0).card, (F C A 2).card) ((F C B 0).card, (F C B 2).card)).1 :=
            congrArg Prod.fst hdp
          have hS2 : (F C S 2).card = (comb ((F C A 0).card, (F C A 2).card) ((F C B 0).card, (F C B 2).card)).2 :=
            congrArg Prod.snd hdp
          have hE0 : (E k).1 = (comb (E (A.card / 2)) (E (B.card / 2))).1 := congrArg Prod.fst hE
          have hE2 : (E k).2 = (comb (E (A.card / 2)) (E (B.card / 2))).2 := congrArg Prod.snd hE
          rw [hS0, hS2, hE0, hE2]
          refine ⟨hcl.1, hcl.2.1, ?_⟩
          rw [hcl.2.2.1]
          have hiff : (F C A 0).card = (E (A.card / 2)).1 ∧ (F C A 2).card = (E (A.card / 2)).2 ∧
              (F C B 0).card = (E (B.card / 2)).1 ∧ (F C B 2).card = (E (B.card / 2)).2 ↔
              allEvenOrLeaf C A ∧ allEvenOrLeaf C B := by
            rw [← ihA.2.2, ← ihB.2.2]; tauto
          rw [hiff]
          constructor
          · rintro ⟨hAe, hBe⟩ T hT hTS
            rcases eq_or_ssubset_of_subset hTS with rfl | hTss
            · right; exact ⟨k, hk_eq⟩
            · rcases hsplit T hT hTss with hTA | hTB
              · exact hAe T hT hTA
              · exact hBe T hT hTB
          · intro hSe
            exact ⟨fun T hT hTA => hSe T hT (hTA.trans (hun ▸ Finset.subset_union_left)),
                   fun T hT hTB => hSe T hT (hTB.trans (hun ▸ Finset.subset_union_right))⟩
        · have hoddB : ¬ Even B.card := by
            rintro ⟨b, hb⟩
            apply hevA
            refine ⟨k - b, by omega⟩
          have ihA := (ih A.card (hm ▸ hAlt) A hA rfl).2 hevA
          have ihB := (ih B.card (hm ▸ hBlt) B hB rfl).2 hoddB
          obtain ⟨h0, h2⟩ := dp_odd_odd hA hB hdisj hun hsplit hevA hoddB
          have hab : A.card / 2 + B.card / 2 + 1 = k := by
            rcases Nat.even_or_odd A.card with h | ⟨a, ha⟩
            · exact absurd h hevA
            · rcases Nat.even_or_odd B.card with h | ⟨b, hb⟩
              · exact absurd h hoddB
              · omega
          have hE_lt : (E k).1 < (E k).2 := E_lt hk2
          have hle_prod : (F C A 1).card * (F C B 1).card ≤ (E k).1 := by
            by_cases ha0 : A.card / 2 = 0
            · have ha_val : A.card = 1 := by omega
              have hFa : (F C A 1).card = 1 := dp_singleton ha_val
              have hk_eq2 : B.card / 2 + 1 = k := by omega
              rw [hFa, one_mul, ← hk_eq2]
              exact ihB.1
            · by_cases hb0 : B.card / 2 = 0
              · have hb_val : B.card = 1 := by omega
                have hFb : (F C B 1).card = 1 := dp_singleton hb_val
                have hk_eq2 : A.card / 2 + 1 = k := by omega
                rw [hFb, mul_one, ← hk_eq2]
                exact ihA.1
              · have ha1 : 1 ≤ A.card / 2 := by omega
                have hb1 : 1 ≤ B.card / 2 := by omega
                have hlt := odd_mul_lt ha1 hb1
                rw [hab] at hlt
                have hmul := Nat.mul_le_mul ihA.1 ihB.1
                omega
          have hnot_even_all : ¬ allEvenOrLeaf C S := by
            intro hall
            have hle_or : A.card / 2 ≥ 1 ∨ B.card / 2 ≥ 1 := by omega
            rcases hle_or with ha1 | hb1
            · rcases hall A hA (hun ▸ Finset.subset_union_left) with h1 | hev
              · omega
              · exact hevA hev
            · rcases hall B hB (hun ▸ Finset.subset_union_right) with h1 | hev
              · omega
              · exact hoddB hev
          refine ⟨h0 ▸ hle_prod, h2 ▸ hle_prod.trans hE_lt.le, ?_⟩
          constructor
          · rintro ⟨_, heq2⟩
            omega
          · intro hall
            exact absurd hall hnot_even_all
    · intro hoddS
      by_cases hS1 : S.card = 1
      · have hdiv : S.card / 2 + 1 = 1 := by omega
        rw [hdiv, dp_singleton hS1, E_one]
        refine ⟨le_rfl, ⟨fun _ T hT hTss => ?_, fun _ => rfl⟩⟩
        exfalso
        have hTne : 0 < T.card := Finset.Nonempty.card_pos (hC.2.1 T hT)
        have hTlt : T.card < S.card := Finset.card_lt_card hTss
        omega
      · have hgt1 : 1 < S.card := by omega
        obtain ⟨A, hA, B, hB, hdisj, hun⟩ := hC.2.2.2 S hS hgt1
        obtain ⟨hAlt, hBlt, hsplit⟩ := tree_child_mem hC hA hB hdisj hun
        have hAne : 0 < A.card := Finset.Nonempty.card_pos (hC.2.1 A hA)
        have hBne : 0 < B.card := Finset.Nonempty.card_pos (hC.2.1 B hB)
        have hsum : A.card + B.card = S.card := by rw [← hun, Finset.card_union_of_disjoint hdisj]
        have haux : ∀ (X Y : Finset V), X ∈ C → Y ∈ C → Disjoint X Y → X ∪ Y = S →
            (∀ T ∈ C, T ⊂ S → T ⊆ X ∨ T ⊆ Y) → X.card < S.card → Y.card < S.card →
            Even X.card → ¬ Even Y.card →
            (F C S 1).card ≤ (E (S.card / 2 + 1)).1 ∧
            ((F C S 1).card = (E (S.card / 2 + 1)).1 ↔ strictEvenOrLeaf C S) := by
          intro X Y hX hY hXY hXYun hXYsplit hXlt hYlt hevX hoddY
          have ihX := (ih X.card (hm ▸ hXlt) X hX rfl).1 hevX
          have ihY := (ih Y.card (hm ▸ hYlt) Y hY rfl).2 hoddY
          have hdp := dp_even_odd hX hY hXY hXYun hXYsplit hevX hoddY
          obtain ⟨x, hx⟩ := hevX
          have hx1 : 1 ≤ x := by have := Finset.Nonempty.card_pos (hC.2.1 X hX); omega
          have hx_div : X.card / 2 = x := by omega
          have hxy : x + Y.card / 2 = S.card / 2 := by
            rcases Nat.even_or_odd Y.card with h | ⟨y, hy⟩
            · exact absurd h hoddY
            · have : X.card + Y.card = S.card := by rw [← hXYun, Finset.card_union_of_disjoint hXY]
              omega
          have hsum_le : (F C X 0).card + 2 * (F C X 2).card ≤ (E (x + 1)).1 := by
            rw [E_succ, step, ← hx_div]
            omega
          by_cases hy0 : Y.card / 2 = 0
          · have hy1 : Y.card = 1 := by
              rcases Nat.even_or_odd Y.card with h | ⟨y, hy⟩
              · exact absurd h hoddY
              · omega
            have hFY : (F C Y 1).card = 1 := dp_singleton hy1
            have hx_eq : x + 1 = S.card / 2 + 1 := by omega
            rw [hdp, hFY, mul_one, ← hx_eq]
            refine ⟨hsum_le, ?_⟩
            have heq_iff : (F C X 0).card + 2 * (F C X 2).card = (E (x + 1)).1 ↔
                ((F C X 0).card = (E (X.card / 2)).1 ∧ (F C X 2).card = (E (X.card / 2)).2) := by
              rw [E_succ, step, hx_div]
              have h1 := ihX.1; have h2 := ihX.2.1
              rw [hx_div] at h1 h2
              omega
            rw [heq_iff, ihX.2.2]
            constructor
            · intro hXe T hT hTss
              rcases hXYsplit T hT hTss with hTX | hTY
              · exact hXe T hT hTX
              · left; have := Finset.card_le_card hTY; have := Finset.Nonempty.card_pos (hC.2.1 T hT); omega
            · intro hSe T hT hTX
              have hTlt : T.card < S.card := lt_of_le_of_lt (Finset.card_le_card hTX) hXlt
              have hTss : T ⊂ S := ⟨hTX.trans (hXYun ▸ Finset.subset_union_left), fun hST => by
                have := Finset.card_le_card hST; omega⟩
              exact hSe T hT hTss
          · have hy1 : 1 ≤ Y.card / 2 := by omega
            have hlt := odd_mul_lt hx1 hy1
            rw [show x + Y.card / 2 + 1 = S.card / 2 + 1 by omega] at hlt
            have hmul := Nat.mul_le_mul hsum_le ihY.1
            have hlt_prod : (F C S 1).card < (E (S.card / 2 + 1)).1 := by omega
            have hnot_strict : ¬ strictEvenOrLeaf C S := by
              intro hst
              have hYss : Y ⊂ S := ⟨hXYun ▸ Finset.subset_union_right, fun hSY => by
                have := Finset.card_le_card hSY; omega⟩
              rcases hst Y hY hYss with h1 | hev
              · omega
              · exact hoddY hev
            refine ⟨hlt_prod.le, ?_⟩
            constructor
            · intro heq; omega
            · intro hst; exact absurd hst hnot_strict
        by_cases hevA : Even A.card
        · have hoddB : ¬ Even B.card := by
            rintro ⟨b, hb⟩; apply hoddS; obtain ⟨a, ha⟩ := hevA; exact ⟨a + b, by omega⟩
          exact haux A B hA hB hdisj hun hsplit hAlt hBlt hevA hoddB
        · have hevB : Even B.card := by
            rcases Nat.even_or_odd A.card with h | ⟨a, ha⟩
            · exact absurd h hevA
            · rcases Nat.even_or_odd B.card with h | ⟨b, hb⟩
              · exact h
              · exfalso; apply hoddS; exact ⟨a + b + 1, by omega⟩
          exact haux B A hB hA hdisj.symm (Finset.union_comm A B ▸ hun)
            (fun T hT hTss => (hsplit T hT hTss).symm) hBlt hAlt hevB hevA

lemma card_filter_congr_inst {α : Type*} {s : Finset α} {p q : α → Prop}
    (dp : DecidablePred p) (dq : DecidablePred q) (h : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p dp s).card = (@Finset.filter α q dq s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, hp⟩ => ⟨hx, (h x hx).mp hp⟩, fun ⟨hx, hq⟩ => ⟨hx, (h x hx).mpr hq⟩⟩

lemma count_eq_F0 {n : Nat} (inst : ∀ P : Prop, Decidable P)
    (C : Finset (Finset (Fin (2 * n)))) :
    letI := inst
    (Finset.univ.filter (fun p : Equiv.Perm (Fin (2 * n)) =>
      (∀ i, p (p i) = i ∧ p i ≠ i) ∧ ∀ S ∈ C, (S.filter (fun i => p i ∉ S)).card ≤ 2)).card =
      (@F (Fin (2 * n)) (fun a b => inst (a = b)) (Fin.fintype (2 * n)) C Finset.univ 0).card := by
  unfold F
  refine card_filter_congr_inst _ _ ?_
  intro p _
  constructor
  · rintro ⟨hp, hcuts⟩
    have hpart : isPartial Finset.univ p :=
      ⟨fun i => (hp i).1, fun i hi => absurd (Finset.mem_univ i) hi⟩
    have hstubs : (@stubs (Fin (2 * n)) (fun a b => inst (a = b)) Finset.univ p).card = 0 := by
      rw [Finset.card_eq_zero]
      unfold stubs
      rw [Finset.filter_eq_empty_iff]
      intro i _
      exact (hp i).2
    refine ⟨⟨hpart, fun T hTC _ => ?_⟩, hstubs⟩
    exact le_trans (le_of_eq (card_filter_congr_inst _ _ (fun i _ => by simp [(hp i).2]))) (hcuts T hTC)
  · rintro ⟨hfits, hstubs⟩
    rw [Finset.card_eq_zero] at hstubs
    unfold stubs at hstubs
    rw [Finset.filter_eq_empty_iff] at hstubs
    have hne : ∀ i, p i ≠ i := fun i => hstubs (Finset.mem_univ i)
    refine ⟨fun i => ⟨hfits.1.1 i, hne i⟩, fun S hSC => ?_⟩
    exact le_trans (le_of_eq (card_filter_congr_inst _ _ (fun i _ => by simp [hne i])))
      (hfits.2 S hSC (Finset.subset_univ S))

lemma root_dp {n : Nat} (hn : 0 < n) [DecidableEq (Fin (2 * n))]
    (C : Finset (Finset (Fin (2 * n)))) (hC : isTree C) :
    (F C Finset.univ 0).card ≤ (E n).1 ∧
    ((F C Finset.univ 0).card = (E n).1 ↔ ∀ S ∈ C, 1 < S.card → 1 < 2 * n - S.card → Even S.card) := by
  let U : Finset (Fin (2 * n)) := Finset.univ
  have hUcard : U.card = 2 * n := Fintype.card_fin (2 * n)
  by_cases hn1 : n = 1
  · subst hn1
    have hUev : Even U.card := ⟨1, by omega⟩
    have hdp := (tree_dp C hC 2 U hC.1 hUcard).1 hUev
    have hdiv : U.card / 2 = 1 := by omega
    rw [hdiv] at hdp
    have hall : allEvenOrLeaf C U := by
      intro T hT _
      have hTne := Finset.Nonempty.card_pos (hC.2.1 T hT)
      have hTle : T.card ≤ 2 := by
        calc T.card ≤ U.card := Finset.card_le_univ T
        _ = 2 := hUcard
      rcases Nat.lt_trichotomy T.card 2 with h1 | h2 | h3
      · left; omega
      · right; exact ⟨1, by omega⟩
      · omega
    have heq : (F C U 0).card = (E 1).1 := (hdp.2.2.mpr hall).1
    refine ⟨heq.le, ⟨fun _ S hS h1 h2 => ?_, fun _ => heq⟩⟩
    have hSle : S.card ≤ 2 := by
      calc S.card ≤ U.card := Finset.card_le_univ S
      _ = 2 := hUcard
    omega
  · have hn2 : 2 ≤ n := by omega
    have hgt1 : 1 < U.card := by omega
    obtain ⟨A, hA, B, hB, hdisj, hun⟩ := hC.2.2.2 U hC.1 hgt1
    obtain ⟨_, _, hsplit⟩ := tree_child_mem hC hA hB hdisj hun
    have hAne : 0 < A.card := Finset.Nonempty.card_pos (hC.2.1 A hA)
    have hBne : 0 < B.card := Finset.Nonempty.card_pos (hC.2.1 B hB)
    have hsum : A.card + B.card = 2 * n := by
      calc A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = U.card := by rw [hun]
      _ = 2 * n := hUcard
    by_cases hevA : Even A.card
    · have hevB : Even B.card := by
        obtain ⟨a, ha⟩ := hevA
        refine ⟨n - a, by omega⟩
      have dpA := (tree_dp C hC A.card A hA rfl).1 hevA
      have dpB := (tree_dp C hC B.card B hB rfl).1 hevB
      have ha1 : 1 ≤ A.card / 2 := by obtain ⟨a, ha⟩ := hevA; omega
      have hb1 : 1 ≤ B.card / 2 := by obtain ⟨b, hb⟩ := hevB; omega
      have hab : A.card / 2 + B.card / 2 = n := by
        obtain ⟨a, ha⟩ := hevA; obtain ⟨b, hb⟩ := hevB; omega
      have hdp := dp_even_even hA hB hdisj hun hsplit hevA hevB
      have hE : E n = comb (E (A.card / 2)) (E (B.card / 2)) := by rw [comb_E, hab]
      obtain ⟨hX0, hX2⟩ := E_pos ha1
      obtain ⟨hY0, hY2⟩ := E_pos hb1
      have hcl := comb_le_iff dpA.1 dpA.2.1 dpB.1 dpB.2.1 hX0 hX2 hY0 hY2
      have hU0 : (F C U 0).card = (comb ((F C A 0).card, (F C A 2).card) ((F C B 0).card, (F C B 2).card)).1 :=
        congrArg Prod.fst hdp
      have hE0 : (E n).1 = (comb (E (A.card / 2)) (E (B.card / 2))).1 := congrArg Prod.fst hE
      rw [hU0, hE0]
      refine ⟨hcl.1, ?_⟩
      rw [hcl.2.2.2]
      have hiff : (F C A 0).card = (E (A.card / 2)).1 ∧ (F C A 2).card = (E (A.card / 2)).2 ∧
          (F C B 0).card = (E (B.card / 2)).1 ∧ (F C B 2).card = (E (B.card / 2)).2 ↔
          allEvenOrLeaf C A ∧ allEvenOrLeaf C B := by
        rw [← dpA.2.2, ← dpB.2.2]; tauto
      rw [hiff]
      constructor
      · rintro ⟨hAe, hBe⟩ S hS h1 h2
        have hSss : S ⊂ U := ⟨Finset.subset_univ S, fun hSU => by
          have := Finset.card_le_card hSU; rw [hUcard] at this; omega⟩
        rcases hsplit S hS hSss with hSA | hSB
        · rcases hAe S hS hSA with hS1 | hSev
          · omega
          · exact hSev
        · rcases hBe S hS hSB with hS1 | hSev
          · omega
          · exact hSev
      · intro hcond
        refine ⟨fun S hS hSA => ?_, fun S hS hSB => ?_⟩
        · by_cases hS1 : S.card = 1
          · exact Or.inl hS1
          · have hSne := Finset.Nonempty.card_pos (hC.2.1 S hS)
            have hSle : S.card ≤ A.card := Finset.card_le_card hSA
            exact Or.inr (hcond S hS (by omega) (by omega))
        · by_cases hS1 : S.card = 1
          · exact Or.inl hS1
          · have hSne := Finset.Nonempty.card_pos (hC.2.1 S hS)
            have hSle : S.card ≤ B.card := Finset.card_le_card hSB
            exact Or.inr (hcond S hS (by omega) (by omega))
    · have hoddB : ¬ Even B.card := by
        rintro ⟨b, hb⟩; apply hevA; refine ⟨n - b, by omega⟩
      have dpA := (tree_dp C hC A.card A hA rfl).2 hevA
      have dpB := (tree_dp C hC B.card B hB rfl).2 hoddB
      have hdp := (dp_odd_odd hA hB hdisj hun hsplit hevA hoddB).1
      have hab : A.card / 2 + B.card / 2 + 1 = n := by
        rcases Nat.even_or_odd A.card with h | ⟨a, ha⟩
        · exact absurd h hevA
        · rcases Nat.even_or_odd B.card with h | ⟨b, hb⟩
          · exact absurd h hoddB
          · omega
      have haux : ∀ (X Y : Finset (Fin (2 * n))), X ∈ C → Y ∈ C → Disjoint X Y → X ∪ Y = U →
          (∀ T ∈ C, T ⊂ U → T ⊆ X ∨ T ⊆ Y) → ¬ Even X.card → Y.card = 1 →
          (F C U 0).card ≤ (E n).1 ∧
          ((F C U 0).card = (E n).1 ↔ ∀ S ∈ C, 1 < S.card → 1 < 2 * n - S.card → Even S.card) := by
        intro X Y hX hY hXY hXYun hXYsplit hoddX hY1
        have dpX := (tree_dp C hC X.card X hX rfl).2 hoddX
        have hdpXY := (dp_odd_odd hX hY hXY hXYun hXYsplit hoddX (by rw [hY1]; decide)).1
        have hFY : (F C Y 1).card = 1 := dp_singleton hY1
        have hXcard : X.card = 2 * n - 1 := by
          have := Finset.card_union_of_disjoint hXY
          rw [hXYun, hUcard, hY1] at this
          omega
        have hdiv : X.card / 2 + 1 = n := by omega
        rw [hdiv] at dpX
        rw [hdpXY, hFY, mul_one]
        refine ⟨dpX.1, ?_⟩
        rw [dpX.2]
        constructor
        · intro hst S hS h1 h2
          have hSss : S ⊂ U := ⟨Finset.subset_univ S, fun hSU => by
            have := Finset.card_le_card hSU; rw [hUcard] at this; omega⟩
          rcases hXYsplit S hS hSss with hSX | hSY
          · have hSssX : S ⊂ X := ⟨hSX, fun hXS => by
              have := Finset.card_le_card hXS; omega⟩
            rcases hst S hS hSssX with hS1 | hSev
            · omega
            · exact hSev
          · exfalso
            have := Finset.card_le_card hSY
            omega
        · intro hcond S hS hSX
          by_cases hS1 : S.card = 1
          · exact Or.inl hS1
          · have hSne := Finset.Nonempty.card_pos (hC.2.1 S hS)
            have hSlt : S.card < X.card := Finset.card_lt_card hSX
            exact Or.inr (hcond S hS (by omega) (by omega))
      by_cases ha0 : A.card / 2 = 0
      · have ha1 : A.card = 1 := by omega
        exact haux B A hB hA hdisj.symm (Finset.union_comm A B ▸ hun)
          (fun T hT hTss => (hsplit T hT hTss).symm) hoddB ha1
      · by_cases hb0 : B.card / 2 = 0
        · have hb1 : B.card = 1 := by omega
          exact haux A B hA hB hdisj hun hsplit hevA hb1
        · have ha1 : 1 ≤ A.card / 2 := by omega
          have hb1 : 1 ≤ B.card / 2 := by omega
          have hlt := odd_mul_lt ha1 hb1
          rw [hab] at hlt
          have hmul := Nat.mul_le_mul dpA.1 dpB.1
          have hlt_prod : (F C U 0).card < (E n).1 := by
            rw [hdp]
            exact Nat.lt_of_le_of_lt hmul hlt
          refine ⟨hlt_prod.le, ?_⟩
          constructor
          · intro heq; exact absurd heq (ne_of_lt hlt_prod)
          · intro hcond
            exfalso
            exact hevA (hcond A hA (by omega) (by omega))

section Witness

def sing (n : Nat) (v : Fin (2 * n)) : Finset (Fin (2 * n)) := {v}

def pairSet (n : Nat) (i : Fin n) : Finset (Fin (2 * n)) :=
  {⟨2 * i.1, by omega⟩, ⟨2 * i.1 + 1, by omega⟩}

def prefSet (n : Nat) (k : Fin n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun v => v.1 < 2 * (k.1 + 1))

def witnessTree (n : Nat) : Finset (Finset (Fin (2 * n))) :=
  (Finset.univ.image (sing n)) ∪ (Finset.univ.image (pairSet n)) ∪ (Finset.univ.image (prefSet n))

lemma prefSet_card (n : Nat) (k : Fin n) : (prefSet n k).card = 2 * (k.1 + 1) := by
  have heq : (prefSet n k).card = (Finset.univ : Finset (Fin (2 * (k.1 + 1)))).card := by
    refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro v _; exact Finset.mem_univ _
    · intro v1 _ v2 _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
  rw [heq, Finset.card_univ, Fintype.card_fin]

lemma witness_isTree {n : Nat} (hn : 0 < n) : isTree (witnessTree n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    ext v
    simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  · intro S hS
    simp only [witnessTree, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩
    · exact ⟨v, Finset.mem_singleton_self v⟩
    · exact ⟨⟨2 * i.1, by omega⟩, Finset.mem_insert_self _ _⟩
    · exact ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  · intro S hS T hT
    have hsing : ∀ (v : Fin (2 * n)) (U : Finset (Fin (2 * n))),
        Disjoint (sing n v) U ∨ sing n v ⊆ U ∨ U ⊆ sing n v := by
      intro v U
      by_cases hv : v ∈ U
      · right; left; exact Finset.singleton_subset_iff.mpr hv
      · left; exact Finset.disjoint_singleton_left.mpr hv
    simp only [witnessTree, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS hT
    rcases hS with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩
    · exact hsing v T
    · rcases hT with (⟨v, rfl⟩ | ⟨j, rfl⟩) | ⟨k, rfl⟩
      · rcases hsing v (pairSet n i) with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · by_cases hij : i = j
        · subst hij; exact Or.inr (Or.inl Finset.Subset.rfl)
        · left
          rw [Finset.disjoint_left]
          intro x hx hy
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          rcases hx with rfl | rfl <;> rcases hy with hy | hy <;>
            have := congrArg Fin.val hy <;> simp at this <;> omega
      · by_cases hik : i.1 ≤ k.1
        · right; left
          intro x hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl <;> simp <;> omega
        · left
          rw [Finset.disjoint_left]
          intro x hx hy
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rcases hx with rfl | rfl <;> simp at hy <;> omega
    · rcases hT with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨k2, rfl⟩
      · rcases hsing v (prefSet n k) with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      · by_cases hik : i.1 ≤ k.1
        · right; right
          intro x hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hx with rfl | rfl <;> simp <;> omega
        · left
          rw [Finset.disjoint_left]
          intro x hx hy
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp at hx <;> omega
      · rcases le_total k.1 k2.1 with h | h
        · right; left
          intro x hx
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
        · right; right
          intro x hx
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          omega
  · intro S hS hcard
    simp only [witnessTree, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
    rcases hS with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩
    · simp [sing] at hcard
    · refine ⟨sing n ⟨2 * i.1, by omega⟩, ?_, sing n ⟨2 * i.1 + 1, by omega⟩, ?_, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      · rw [Finset.disjoint_left]
        intro x hx hy
        simp only [sing, Finset.mem_singleton] at hx hy
        subst hx
        have := congrArg Fin.val hy
        simp at this
      · ext x
        simp only [Finset.mem_union, sing, pairSet, Finset.mem_insert, Finset.mem_singleton]
    · by_cases hk0 : k.1 = 0
      · refine ⟨sing n ⟨0, by omega⟩, ?_, sing n ⟨1, by omega⟩, ?_, ?_, ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        · rw [Finset.disjoint_left]
          intro x hx hy
          simp only [sing, Finset.mem_singleton] at hx hy
          subst hx
          have := congrArg Fin.val hy
          simp at this
        · ext x
          simp only [Finset.mem_union, sing, prefSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff]
          omega
      · refine ⟨prefSet n ⟨k.1 - 1, by omega⟩, ?_, pairSet n k, ?_, ?_, ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
        · rw [Finset.disjoint_left]
          intro x hx hy
          simp only [prefSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [pairSet, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp at hx <;> omega
        · ext x
          simp only [Finset.mem_union, prefSet, Finset.mem_filter, Finset.mem_univ, true_and,
            pairSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          omega

lemma witness_even {n : Nat} :
    ∀ S ∈ witnessTree n, 1 < S.card → 1 < 2 * n - S.card → Even S.card := by
  intro S hS h1 _
  simp only [witnessTree, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hS
  rcases hS with (⟨v, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩
  · simp [sing] at h1
  · have hne : (⟨2 * i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [pairSet, Finset.card_pair hne]
    exact ⟨1, rfl⟩
  · rw [prefSet_card n k]
    exact ⟨k.1 + 1, by omega⟩

end Witness

end TreeDP

lemma isTree_congr {V : Type*} [Fintype V] (d₁ d₂ : DecidableEq V) (C : Finset (Finset V)) :
    @isTree V _ d₁ C ↔ @isTree V _ d₂ C := by
  have : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst this
  rfl

theorem main_proof : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let V := Fin (2*n)
  let tree := fun (C : Finset (Finset V)) =>
    Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
    (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
    ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧ A ∪ B = S
  let fits := fun (C : Finset (Finset V)) (p : Equiv.Perm V) =>
    (∀ i, p (p i) = i ∧ p i ≠ i) ∧ ∀ S ∈ C, (S.filter (fun i => p i ∉ S)).card ≤ 2
  let count := fun (C : Finset (Finset V)) =>
    (Finset.univ.filter (fun p : Equiv.Perm V => fits C p)).card
  let step := fun v : Nat × Nat => (v.1 + 2*v.2, v.1 + 5*v.2)
  let bound := ((step^[n]) (1,0)).1
  (∃ C, tree C ∧ count C = bound) ∧
    ∀ C, tree C → count C ≤ bound ∧
      (count C = bound ↔ ∀ S ∈ C, 1 < S.card → 1 < 2*n - S.card → Even S.card)) := by
  intro n hn
  dsimp only
  have hbound : ((fun v : Nat × Nat => (v.1 + 2 * v.2, v.1 + 5 * v.2))^[n] (1, 0)).1 = (E n).1 := rfl
  rw [hbound]
  constructor
  · refine ⟨witnessTree n, ?_, ?_⟩
    · exact (isTree_congr (instDecidableEqFin (2 * n)) (fun a b => Classical.propDecidable (a = b))
          (witnessTree n)).mp (witness_isTree hn)
    · have hw : @isTree (Fin (2 * n)) (Fin.fintype (2 * n)) (fun a b => Classical.propDecidable (a = b))
          (witnessTree n) :=
        (isTree_congr (instDecidableEqFin (2 * n)) (fun a b => Classical.propDecidable (a = b))
          (witnessTree n)).mp (witness_isTree hn)
      rw [count_eq_F0 Classical.propDecidable (witnessTree n)]
      exact ((@root_dp n hn (fun a b => Classical.propDecidable (a = b)) (witnessTree n) hw).2).mpr
        witness_even
  · intro C hC
    have hC' : @isTree (Fin (2 * n)) (Fin.fintype (2 * n)) (fun a b => Classical.propDecidable (a = b)) C :=
      hC
    rw [count_eq_F0 Classical.propDecidable C]
    exact @root_dp n hn (fun a b => Classical.propDecidable (a = b)) C hC'

end PEqualNP.Outside.L_lib_3267

theorem PEqualNP.Outside.L_lib_3267 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 0 < n →
  let V := Fin (2*n)
  let tree := fun (C : Finset (Finset V)) =>
    Finset.univ ∈ C ∧ (∀ S ∈ C, S.Nonempty) ∧
    (∀ S ∈ C, ∀ T ∈ C, Disjoint S T ∨ S ⊆ T ∨ T ⊆ S) ∧
    ∀ S ∈ C, 1 < S.card → ∃ A ∈ C, ∃ B ∈ C, Disjoint A B ∧ A ∪ B = S
  let fits := fun (C : Finset (Finset V)) (p : Equiv.Perm V) =>
    (∀ i, p (p i) = i ∧ p i ≠ i) ∧ ∀ S ∈ C, (S.filter (fun i => p i ∉ S)).card ≤ 2
  let count := fun (C : Finset (Finset V)) =>
    (Finset.univ.filter (fun p : Equiv.Perm V => fits C p)).card
  let step := fun v : Nat × Nat => (v.1 + 2*v.2, v.1 + 5*v.2)
  let bound := ((step^[n]) (1,0)).1
  (∃ C, tree C ∧ count C = bound) ∧
    ∀ C, tree C → count C ≤ bound ∧
      (count C = bound ↔ ∀ S ∈ C, 1 < S.card → 1 < 2*n - S.card → Even S.card)) := by
  exact PEqualNP.Outside.L_lib_3267.main_proof
