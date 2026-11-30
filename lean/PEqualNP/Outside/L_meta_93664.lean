import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93664

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

def pk (n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, d i * 32 ^ i

theorem pk_succ (n : ℕ) (d : ℕ → ℕ) : pk (n + 1) d = 2 ^ (5 * n) * d n + pk n d := by
  unfold pk
  rw [Finset.sum_range_succ, pow_mul]
  norm_num
  ring

theorem pk_lt (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < 32) : pk n d < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ]
    have h1 := ih (fun i hi => hd i (by omega))
    have h2 : d n < 32 := hd n (by omega)
    have h3 : 2 ^ (5 * (n + 1)) = 2 ^ (5 * n) * 32 := by rw [Nat.mul_succ, pow_add]; norm_num
    rw [h3]
    have h4 : 2 ^ (5 * n) * d n + 2 ^ (5 * n) ≤ 2 ^ (5 * n) * 32 := by
      have : d n + 1 ≤ 32 := h2
      calc 2 ^ (5 * n) * d n + 2 ^ (5 * n) = 2 ^ (5 * n) * (d n + 1) := by ring
        _ ≤ 2 ^ (5 * n) * 32 := Nat.mul_le_mul_left _ this
    omega

theorem tb_small (x j : ℕ) (hx : x < 32) (hj : 5 ≤ j) : Nat.testBit x j = false := by
  apply Nat.testBit_eq_false_of_lt
  calc x < 32 := hx
    _ = 2 ^ 5 := by norm_num
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj

theorem tb_pk (n : ℕ) (d : ℕ → ℕ) (hd : ∀ i < n, d i < 32) (j : ℕ) :
    Nat.testBit (pk n d) j = (decide (j < 5 * n) && Nat.testBit (d (j / 5)) (j % 5)) := by
  induction n generalizing j with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk_succ, Nat.testBit_two_pow_mul_add _ (pk_lt n d (fun i hi => hd i (by omega)))]
    by_cases h : j < 5 * n
    · rw [if_pos h, ih (fun i hi => hd i (by omega)) j]
      simp [h, show j < 5 * (n + 1) by omega]
    · rw [if_neg h]
      by_cases h' : j < 5 * (n + 1)
      · have e1 : j / 5 = n := by omega
        have e2 : j % 5 = j - 5 * n := by omega
        simp [h', e1, e2]
      · have e : Nat.testBit (d n) (j - 5 * n) = false := tb_small _ _ (hd n (by omega)) (by omega)
        simp [h', e]

theorem pk_add (n : ℕ) (d e : ℕ → ℕ) : pk n d + pk n e = pk n (fun i => d i + e i) := by
  unfold pk
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pk_sub (n : ℕ) (d e : ℕ → ℕ) (h : ∀ i < n, e i ≤ d i) :
    pk n d - pk n e = pk n (fun i => d i - e i) := by
  have : pk n (fun i => d i - e i) + pk n e = pk n d := by
    rw [pk_add]
    unfold pk
    apply Finset.sum_congr rfl
    intro i hi
    have := h i (Finset.mem_range.mp hi)
    show (d i - e i + e i) * 32 ^ i = d i * 32 ^ i
    rw [Nat.sub_add_cancel this]
  omega

theorem pk_congr (n : ℕ) (d e : ℕ → ℕ) (h : ∀ i < n, d i = e i) : pk n d = pk n e := by
  unfold pk
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

theorem pk_zero (n : ℕ) : pk n (fun _ => 0) = 0 := by simp [pk]

def sprd (n c : ℕ) : Prop := ∀ j, Nat.testBit c j = true → j % 5 = 0 ∧ j < 5 * n

theorem tb_toNat (b : Bool) (r : ℕ) : Nat.testBit b.toNat r = (b && decide (r = 0)) := by
  cases b
  · simp
  · rcases r with _ | r
    · decide
    · simp [Nat.testBit_succ]

theorem sprd_pk (n c : ℕ) (h : sprd n c) : c = pk n (fun i => (Nat.testBit c (5 * i)).toNat) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [tb_pk n _ (fun i _ => by cases Nat.testBit c (5 * i) <;> simp) j, tb_toNat]
  cases hc : Nat.testBit c j
  · by_cases h1 : j < 5 * n
    · by_cases h2 : j % 5 = 0
      · have e : 5 * (j / 5) = j := by omega
        simp [e, hc]
      · simp [h2]
    · simp [h1]
  · obtain ⟨h1, h2⟩ := h j hc
    have e : 5 * (j / 5) = j := by omega
    simp [e, hc, h1, h2]

theorem sprd_lor (n a b : ℕ) (ha : sprd n a) (hb : sprd n b) : sprd n (Nat.lor a b) := by
  intro j hj
  rw [lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
  rcases hj with h | h
  · exact ha j h
  · exact hb j h

theorem sprd_land (n a b : ℕ) (ha : sprd n a) : sprd n (Nat.land a b) := by
  intro j hj
  rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
  exact ha j hj.1

theorem sprd_zero (n : ℕ) : sprd n 0 := by
  intro j hj; simp at hj

theorem tb4 : ∀ y, y < 32 → 16 ≤ y → Nat.testBit y 4 = true := by decide

theorem tb16 : ∀ r, r < 5 → Nat.testBit 16 r = true → r = 4 := by decide

def chk (LIM GD X : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub LIM X) GD) GD

theorem chk_ok (n : ℕ) (κ x : ℕ → ℕ) (hκ : ∀ i < n, κ i ≤ 15) (hx : ∀ i < n, x i ≤ κ i) :
    chk (pk n (fun i => κ i + 16)) (pk n (fun _ => 16)) (pk n x) = true := by
  unfold chk
  rw [Nat.beq_eq]
  have e1 : Nat.sub (pk n (fun i => κ i + 16)) (pk n x) = pk n (fun i => κ i + 16 - x i) :=
    pk_sub n _ _ (fun i hi => by have := hx i hi; omega)
  rw [e1, land_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  have hy : ∀ i < n, κ i + 16 - x i < 32 := fun i hi => by have := hκ i hi; omega
  rw [Nat.testBit_and, tb_pk n _ hy j, tb_pk n _ (fun _ _ => by norm_num) j]
  by_cases h1 : j < 5 * n
  · simp only [h1, decide_true, Bool.true_and]
    cases h2 : Nat.testBit 16 (j % 5)
    · simp
    · have e : j % 5 = 4 := tb16 _ (Nat.mod_lt _ (by norm_num)) h2
      have hi : j / 5 < n := by omega
      rw [e, tb4 _ (hy _ hi) (by have := hx _ hi; omega)]
      simp
  · simp [h1]

abbrev Rec := ℕ × ℕ × ℕ

def cvr (r : Rec) : ℕ := Nat.lor r.2.1 r.2.2

def dt (i : ℕ) (r : Rec) : Bool := Nat.testBit (cvr r) (5 * i)

def kl (a b : Rec) (i : ℕ) : ℕ := (dt i a || dt i b).toNat

def rAnd (a b : Rec) : Rec := (Nat.land a.1 b.1, Nat.lor a.2.1 b.2.1, Nat.land a.2.2 b.2.2)
def rOr (a b : Rec) : Rec := (Nat.lor a.1 b.1, Nat.land a.2.1 b.2.1, Nat.lor a.2.2 b.2.2)
def rAn (M : ℕ) (a b : Rec) : Rec :=
  (Nat.land a.1 (Nat.xor M b.1), Nat.lor a.2.1 b.2.2, Nat.land a.2.2 b.2.1)
def rNa (M : ℕ) (a b : Rec) : Rec :=
  (Nat.land (Nat.xor M a.1) b.1, Nat.lor a.2.2 b.2.1, Nat.land a.2.1 b.2.2)

def ops3 (M : ℕ) (a b : Rec) : List Rec := [rAnd a b, rOr a b, rAn M a b, rNa M a b]

def VR (M n : ℕ) (es : ℕ → ℕ) (r : Rec) : Prop :=
  Nat.land r.1 M = r.1 ∧ sprd n r.2.1 ∧ sprd n r.2.2 ∧
  (∀ i < n, Nat.testBit r.2.1 (5 * i) = true → Nat.land r.1 (es i) = 0) ∧
  (∀ i < n, Nat.testBit r.2.2 (5 * i) = true → Nat.land r.1 (es i) = es i)

theorem land_zero_iff (v E : ℕ) : Nat.land v E = 0 ↔ ∀ j, Nat.testBit E j = true → Nat.testBit v j = false := by
  rw [land_eq]
  constructor
  · intro h j hj
    have := congrArg (fun t => Nat.testBit t j) h
    simp only [Nat.testBit_and, hj, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hE : Nat.testBit E j
    · simp
    · simp [h j hE]

theorem land_self_iff (v E : ℕ) : Nat.land v E = E ↔ ∀ j, Nat.testBit E j = true → Nat.testBit v j = true := by
  rw [land_eq]
  constructor
  · intro h j hj
    have := congrArg (fun t => Nat.testBit t j) h
    simp only [Nat.testBit_and, hj, Bool.and_true] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hE : Nat.testBit E j
    · simp
    · simp [h j hE]

theorem sub_mask (M E : ℕ) (h : Nat.land E M = E) : ∀ j, Nat.testBit E j = true → Nat.testBit M j = true := by
  intro j hj
  have := congrArg (fun t => Nat.testBit t j) h
  simp only [land_eq, Nat.testBit_and, hj, Bool.true_and] at this
  exact this

theorem VR_ops (M n : ℕ) (es : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i)
    (a b : Rec) (ha : VR M n es a) (hb : VR M n es b) : ∀ z ∈ ops3 M a b, VR M n es z := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
  have hm : ∀ v, Nat.land v M = v ↔ ∀ j, Nat.testBit v j = true → Nat.testBit M j = true := by
    intro v
    constructor
    · intro h j hj
      have := congrArg (fun t => Nat.testBit t j) h
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, hj] at this
      simpa using this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro j
      rw [land_eq, Nat.testBit_and]
      cases hv : Nat.testBit v j
      · simp
      · simp [h j hv]
  rw [hm] at ha1 hb1
  intro z hz
  simp only [rAnd, rOr, rAn, rNa, ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · refine ⟨?_, sprd_lor _ _ _ ha2 hb2, sprd_land _ _ _ ha3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ha1 j hj.1
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAnd, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_false_iff]
      rcases h with h | h
      · exact Or.inl ((land_zero_iff _ _).mp (ha4 i hi h) j hj)
      · exact Or.inr ((land_zero_iff _ _).mp (hb4 i hi h) j hj)
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAnd, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(land_self_iff _ _).mp (ha5 i hi h.1) j hj, (land_self_iff _ _).mp (hb5 i hi h.2) j hj⟩
  · refine ⟨?_, sprd_land _ _ _ ha2, sprd_lor _ _ _ ha3 hb3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact ha1 j h
      · exact hb1 j h
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rOr, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_zero_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_false_iff]
      exact ⟨(land_zero_iff _ _).mp (ha4 i hi h.1) j hj, (land_zero_iff _ _).mp (hb4 i hi h.2) j hj⟩
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rOr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_self_iff]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl ((land_self_iff _ _).mp (ha5 i hi h) j hj)
      · exact Or.inr ((land_self_iff _ _).mp (hb5 i hi h) j hj)
  · refine ⟨?_, sprd_lor _ _ _ ha2 hb3, sprd_land _ _ _ ha3, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ha1 j hj.1
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAn, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_false_iff]
      rcases h with h | h
      · exact Or.inl ((land_zero_iff _ _).mp (ha4 i hi h) j hj)
      · right; rw [(land_self_iff _ _).mp (hb5 i hi h) j hj]; rfl
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rAn, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_true]
      refine ⟨(land_self_iff _ _).mp (ha5 i hi h.1) j hj, ?_⟩
      rw [(land_zero_iff _ _).mp (hb4 i hi h.2) j hj]; rfl
  · refine ⟨?_, sprd_lor _ _ _ ha3 hb2, sprd_land _ _ _ ha2, ?_, ?_⟩
    · rw [hm]; intro j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact hb1 j hj.2
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rNa, lor_eq, Nat.testBit_or, Bool.or_eq_true] at h
      rw [land_zero_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_false_iff]
      rcases h with h | h
      · left; rw [(land_self_iff _ _).mp (ha5 i hi h) j hj]; rfl
      · exact Or.inr ((land_zero_iff _ _).mp (hb4 i hi h) j hj)
    · intro i hi h
      simp only [rAnd, rOr, rAn, rNa, rNa, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
      rw [land_self_iff]; intro j hj
      have hMj := sub_mask M _ (hes i hi) j hj
      simp only [rAnd, rOr, rAn, rNa, land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, hMj, Bool.and_eq_true]
      refine ⟨?_, (land_self_iff _ _).mp (hb5 i hi h.2) j hj⟩
      rw [(land_zero_iff _ _).mp (ha4 i hi h.1) j hj]; rfl

theorem dt_both (M : ℕ) (a b z : Rec) (i : ℕ) (hz : z ∈ ops3 M a b)
    (ha : dt i a = true) (hb : dt i b = true) : dt i z = true := by
  simp only [dt, cvr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at ha hb ⊢
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [rAnd, rOr, rAn, rNa, land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or,
      Bool.and_eq_true, Bool.or_eq_true] <;> tauto

theorem dt_sound (M n : ℕ) (es : ℕ → ℕ) (r : Rec) (h : VR M n es r) (i : ℕ) (hi : i < n)
    (hd : dt i r = true) : Nat.land r.1 (es i) = 0 ∨ Nat.land r.1 (es i) = es i := by
  simp only [dt, cvr, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hd
  rcases hd with hd | hd
  · exact Or.inl (h.2.2.2.1 i hi hd)
  · exact Or.inr (h.2.2.2.2 i hi hd)

theorem cvr_pk (M n : ℕ) (es : ℕ → ℕ) (r : Rec) (h : VR M n es r) :
    cvr r = pk n (fun i => (dt i r).toNat) := sprd_pk n _ (sprd_lor _ _ _ h.2.1 h.2.2.1)

theorem kl_pk (M n : ℕ) (es : ℕ → ℕ) (a b : Rec) (ha : VR M n es a) (hb : VR M n es b) :
    Nat.lor (cvr a) (cvr b) = pk n (kl a b) := by
  have hs : sprd n (Nat.lor (cvr a) (cvr b)) :=
    sprd_lor _ _ _ (sprd_lor _ _ _ ha.2.1 ha.2.2.1) (sprd_lor _ _ _ hb.2.1 hb.2.2.1)
  rw [sprd_pk n _ hs]
  apply pk_congr
  intro i _
  simp [kl, dt, lor_eq, Nat.testBit_or]


def fresh (M : ℕ) (z : Rec) (A : Finset Rec) : Prop :=
  z.1 ≠ 0 ∧ z.1 ≠ M ∧ ∀ w ∈ A, w.1 ≠ z.1 ∧ w.1 ≠ Nat.xor M z.1

def fwd (M n : ℕ) (G : Rec → Prop) : ℕ → Finset Rec → (ℕ → ℕ) → Prop
  | 0, A, _ => ∃ r ∈ A, G r
  | k + 1, A, κ => fwd M n G k A κ ∨ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ ∃ z ∈ ops3 M a b, fresh M z A ∧
      (∀ i < n, kl a b i ≤ κ i) ∧ fwd M n G k (insert z A) (fun i => κ i - kl a b i)

def lv (M n : ℕ) (G : Rec → Prop) : ℕ → Finset Rec → (ℕ → ℕ) → Prop
  | 0, S, _ => ∃ g, S = {g} ∧ G g
  | k + 1, S, κ => lv M n G k S κ ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ ops3 M a b, fresh M z S ∧
      (∀ i < n, kl a b i ≤ κ i) ∧ ∃ R : Finset Rec, S = insert a (insert b R) ∧
      lv M n G k (insert z R) (fun i => κ i - kl a b i)

theorem fresh_sub {M : ℕ} {z : Rec} {A B : Finset Rec} (h : fresh M z A) (hs : B ⊆ A) : fresh M z B :=
  ⟨h.1, h.2.1, fun w hw => h.2.2 w (hs hw)⟩

theorem fresh_not_mem {M : ℕ} {z : Rec} {A : Finset Rec} (h : fresh M z A) : z ∉ A :=
  fun hz => (h.2.2 z hz).1 rfl

theorem lv_mono {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ κ' : ℕ → ℕ),
    lv M n G k S κ → (∀ i < n, κ i ≤ κ' i) → lv M n G k S κ' := by
  induction k with
  | zero => intro S κ κ' h _; exact h
  | succ k ih =>
    intro S κ κ' h hle
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl⟩
    · exact Or.inl (ih S κ κ' h hle)
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, fun i hi => (hk i hi).trans (hle i hi), R, hS, ?_⟩
      exact ih _ _ _ hl (fun i hi => Nat.sub_le_sub_right (hle i hi) _)

theorem fwd_lv {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (A : Finset Rec) (κ : ℕ → ℕ),
    fwd M n G k A κ → ∃ S ⊆ A, lv M n G k S κ := by
  induction k with
  | zero =>
    intro A κ h
    obtain ⟨r, hr, hg⟩ := h
    exact ⟨{r}, Finset.singleton_subset_iff.mpr hr, r, rfl, hg⟩
  | succ k ih =>
    intro A κ h
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, h⟩
    · obtain ⟨S, hS, hl⟩ := ih A κ h
      exact ⟨S, hS, Or.inl hl⟩
    · obtain ⟨T, hT, hl⟩ := ih _ _ h
      by_cases hsub : T ⊆ A
      · exact ⟨T, hsub, Or.inl (lv_mono k T _ κ hl (fun i _ => Nat.sub_le _ _))⟩
      · have hzA : z ∉ A := fresh_not_mem hf
        have hzT : z ∈ T := by
          by_contra hn
          apply hsub
          intro u hu
          rcases Finset.mem_insert.mp (hT hu) with e | e
          · exact absurd (e ▸ hu) hn
          · exact e
        have hS : insert a (insert b (T.erase z)) ⊆ A := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact ha
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hb
          obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hT hu)).resolve_left hne
        refine ⟨_, hS, Or.inr ⟨a, Finset.mem_insert_self _ _, b,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hab, z, hz, fresh_sub hf hS, hk,
          T.erase z, rfl, ?_⟩⟩
        rwa [Finset.insert_erase hzT]

theorem lv_card {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ : ℕ → ℕ),
    lv M n G k S κ → S.card ≤ k + 1 := by
  induction k with
  | zero => intro S κ h; obtain ⟨g, rfl, _⟩ := h; simp
  | succ k ih =>
    intro S κ h
    rcases h with h | ⟨a, -, b, -, -, z, -, hf, -, R, rfl, h⟩
    · exact (ih S κ h).trans (Nat.le_succ _)
    · have h1 := ih _ _ h
      have hzR : z ∉ R := fun hm => fresh_not_mem hf
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzR] at h1
      have h2 := Finset.card_insert_le a (insert b R)
      have h3 := Finset.card_insert_le b R
      omega

theorem lv_cut {M n : ℕ} {G : Rec → Prop} (D : Rec → Prop) (hg : ∀ g, G g → D g)
    (hD : ∀ a b z, z ∈ ops3 M a b → D z → D a ∨ D b) (k : ℕ) :
    ∀ (S : Finset Rec) (κ : ℕ → ℕ), lv M n G k S κ → ∃ w ∈ S, D w := by
  induction k with
  | zero => intro S κ h; obtain ⟨g, rfl, hg'⟩ := h; exact ⟨g, by simp, hg g hg'⟩
  | succ k ih =>
    intro S κ h
    rcases h with h | ⟨a, ha, b, hb, -, z, hz, -, -, R, rfl, h⟩
    · exact ih S κ h
    · obtain ⟨w, hw, hDw⟩ := ih _ _ h
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hD a b w hz hDw with h' | h'
        · exact ⟨a, ha, h'⟩
        · exact ⟨b, hb, h'⟩
      · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw), hDw⟩

theorem card_filter_insert_le (p : Rec → Bool) (a : Rec) (X : Finset Rec) :
    ((insert a X).filter (fun w => p w = true)).card ≤ (p a).toNat + (X.filter (fun w => p w = true)).card := by
  rw [Finset.filter_insert]
  cases h : p a
  · simp
  · simp only [if_true, Bool.toNat_true]
    have := Finset.card_insert_le a (X.filter (fun w => p w = true))
    omega

theorem lv_token {M n : ℕ} {G : Rec → Prop} (hG : ∀ g, G g → ∀ i < n, dt i g = false) (k : ℕ) :
    ∀ (S : Finset Rec) (κ : ℕ → ℕ), lv M n G k S κ →
      ∀ i < n, (S.filter (fun w => dt i w = true)).card ≤ κ i := by
  induction k with
  | zero =>
    intro S κ h i hi
    obtain ⟨g, rfl, hg⟩ := h
    have := hG g hg i hi
    simp [Finset.filter_singleton, this]
  | succ k ih =>
    intro S κ h i hi
    rcases h with h | ⟨a, ha, b, hb, -, z, hz, hf, hk, R, rfl, h⟩
    · exact ih S κ h i hi
    · have h1 := ih _ _ h i hi
      have hzR : z ∉ R := fun hm => fresh_not_mem hf
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      have e1 : ((insert z R).filter (fun w => dt i w = true)).card =
          (dt i z).toNat + (R.filter (fun w => dt i w = true)).card := by
        rw [Finset.filter_insert]
        cases h : dt i z
        · simp
        · simp only [if_true, Bool.toNat_true]
          rw [Finset.card_insert_of_notMem (by simp [hzR])]
          omega
      have h2 := card_filter_insert_le (dt i) a (insert b R)
      have h3 := card_filter_insert_le (dt i) b R
      have hk' := hk i hi
      unfold kl at hk' h1
      cases hA : dt i a <;> cases hB : dt i b <;> simp only [hA, hB, Bool.toNat_true, Bool.toNat_false,
        Bool.or_true, Bool.or_false, Bool.false_or] at h1 h2 h3 hk' e1 ⊢
      · omega
      · omega
      · omega
      · have := dt_both M a b z i hz hA hB
        rw [this] at e1
        simp at e1
        omega


def sepN (Q PA v : ℕ) : ℕ := Nat.land (Nat.xor v (Nat.shiftRight v Q)) PA

def coverN (Q PA : ℕ) (l : List Rec) : ℕ := l.foldr (fun w c => Nat.lor (sepN Q PA w.1) c) 0

def cntN (l : List Rec) : ℕ := l.foldr (fun w c => cvr w + c) 0

def finN (Tg Tn : ℕ) : List Rec → Bool
  | [w] => Nat.beq w.1 Tg || Nat.beq w.1 Tn
  | _ => false

def frN (M : ℕ) (z : Rec) (S : List Rec) : Bool :=
  !(Nat.beq z.1 0) && (!(Nat.beq z.1 M) &&
    S.all (fun w => !(Nat.beq w.1 z.1) && !(Nat.beq w.1 (Nat.xor M z.1))))

def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: l => (a, l) :: (picks l).map (fun q => (q.1, a :: q.2))

def duo {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: l => (picks l).map (fun q => (a, q.1, q.2)) ++
      (duo l).map (fun q => (q.1, q.2.1, a :: q.2.2))

def keepN (Q PA LIM GD k n : ℕ) (a b z : Rec) (r : List Rec) (c0 cr ks : ℕ) :
    List (List Rec × ℕ) :=
  cond (Nat.ble (n + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) c0) PA &&
      chk LIM GD (ks + (cvr z + cr)))) [(z :: r, ks)] [] ++
  (cond (Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA a.1) c0)) PA &&
      chk LIM GD (ks + (cvr z + (cvr a + cr))))) [(z :: a :: r, ks)] [] ++
  (cond (Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA b.1) c0)) PA &&
      chk LIM GD (ks + (cvr z + (cvr b + cr))))) [(z :: b :: r, ks)] [] ++
  cond (Nat.ble (n + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
      (Nat.lor (sepN Q PA a.1) (Nat.lor (sepN Q PA b.1) c0))) PA &&
      chk LIM GD (ks + (cvr z + (cvr a + (cvr b + cr)))))) [(z :: a :: b :: r, ks)] []))

def optsN (Q M PA LIM GD k : ℕ) (l : List Rec) (a b : Rec) (r : List Rec) (c0 cr ks : ℕ) :
    List (List Rec × ℕ) :=
  (ops3 M a b).flatMap (fun z => cond (frN M z l) (keepN Q PA LIM GD k r.length a b z r c0 cr ks) [])

def kidsN (Q M PA LIM GD k : ℕ) (l : List Rec) (ks : ℕ) : List (List Rec × ℕ) :=
  (duo l).flatMap (fun q => optsN Q M PA LIM GD k l q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
    (ks + Nat.lor (cvr q.1) (cvr q.2.1)))

def goN (Q M PA Tg Tn LIM GD : ℕ) : ℕ → List Rec → ℕ → Bool
  | 0, l, _ => finN Tg Tn l
  | k + 1, l, ks => finN Tg Tn l || (kidsN Q M PA LIM GD k l ks).any (fun c => goN Q M PA Tg Tn LIM GD k c.1 c.2)

theorem picks_mem {α : Type} {a : α} : ∀ {l : List α}, a ∈ l → ∃ r, (a, r) ∈ picks l ∧ l.Perm (a :: r)
  | [], h => by simp at h
  | x :: l, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨l, by simp [picks], List.Perm.refl _⟩
    · obtain ⟨r, hm, hp⟩ := picks_mem h
      refine ⟨x :: r, ?_, ?_⟩
      · simp only [picks, List.mem_cons, List.mem_map]
        exact Or.inr ⟨(a, r), hm, rfl⟩
      · exact (hp.cons x).trans (List.Perm.swap a x r)

theorem duo_mem {α : Type} {a b : α} (hab : a ≠ b) : ∀ {l : List α}, a ∈ l → b ∈ l →
    ∃ r, ((a, b, r) ∈ duo l ∨ (b, a, r) ∈ duo l) ∧ l.Perm (a :: b :: r)
  | [], h, _ => by simp at h
  | x :: l, ha, hb => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨r, hm, hp⟩ := picks_mem hb'
      refine ⟨r, Or.inl ?_, hp.cons a⟩
      simp only [duo, List.mem_append, List.mem_map]
      exact Or.inl ⟨(b, r), hm, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨r, hm, hp⟩ := picks_mem ha'
        refine ⟨r, Or.inr ?_, (hp.cons b).trans (List.Perm.swap a b r)⟩
        simp only [duo, List.mem_append, List.mem_map]
        exact Or.inl ⟨(a, r), hm, rfl⟩
      · obtain ⟨r, hm, hp⟩ := duo_mem hab ha' hb'
        refine ⟨x :: r, ?_, ?_⟩
        · simp only [duo, List.mem_append, List.mem_map]
          rcases hm with hm | hm
          · exact Or.inl (Or.inr ⟨(a, b, r), hm, rfl⟩)
          · exact Or.inr (Or.inr ⟨(b, a, r), hm, rfl⟩)
        · exact (hp.cons x).trans ((List.Perm.swap a x (b :: r)).trans
            ((List.Perm.swap b x r).cons a))

theorem keep_pick {p q : Rec} {r l : List Rec} {R : Finset Rec} (hp : l.Perm (p :: q :: r))
    (hn : l.Nodup) (hs : l.toFinset = insert p (insert q R)) :
    ∃ κ ∈ [r, p :: r, q :: r, p :: q :: r], κ.Nodup ∧ κ.toFinset = R := by
  have hnd : (p :: q :: r).Nodup := hp.nodup_iff.mp hn
  have hpq : p ≠ q := by
    intro e; subst e; simp at hnd
  have hpr : p ∉ r := by
    intro hm; simp [hm] at hnd
  have hqr : q ∉ r := by
    intro hm; simp [hm] at hnd
  have hr : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  have key : ∀ v, v ∈ r ↔ (v ∈ R ∧ v ≠ p ∧ v ≠ q) := by
    intro v
    have e : v ∈ l.toFinset ↔ v ∈ insert p (insert q R) := by rw [hs]
    simp only [List.mem_toFinset, hp.mem_iff, List.mem_cons, Finset.mem_insert] at e
    constructor
    · intro hv
      refine ⟨?_, fun h => hpr (h ▸ hv), fun h => hqr (h ▸ hv)⟩
      have := e.mp (Or.inr (Or.inr hv))
      rcases this with rfl | rfl | h
      · exact absurd hv hpr
      · exact absurd hv hqr
      · exact h
    · rintro ⟨h1, h2, h3⟩
      rcases e.mpr (Or.inr (Or.inr h1)) with h | h | h
      · exact absurd h h2
      · exact absurd h h3
      · exact h
  by_cases hpR : p ∈ R <;> by_cases hqR : q ∈ R
  · refine ⟨p :: q :: r, by simp, hnd, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e1 : v = p; · exact Or.inl e1
      by_cases e2 : v = q; · exact Or.inr (Or.inl e2)
      exact Or.inr (Or.inr ⟨h, e1, e2⟩)
  · refine ⟨p :: r, by simp, List.nodup_cons.mpr ⟨hpr, hr⟩, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e1 : v = p; · exact Or.inl e1
      have e2 : v ≠ q := fun e => hqR (e ▸ h)
      exact Or.inr ⟨h, e1, e2⟩
  · refine ⟨q :: r, by simp, List.nodup_cons.mpr ⟨hqr, hr⟩, ?_⟩
    ext v; simp only [List.mem_toFinset, List.mem_cons, key]
    constructor
    · rintro (rfl | ⟨h, -⟩) <;> assumption
    · intro h; by_cases e2 : v = q; · exact Or.inl e2
      have e1 : v ≠ p := fun e => hpR (e ▸ h)
      exact Or.inr ⟨h, e1, e2⟩
  · refine ⟨r, by simp, hr, ?_⟩
    ext v; simp only [List.mem_toFinset, key]
    constructor
    · rintro ⟨h, -⟩; exact h
    · intro h
      exact ⟨h, fun e => hpR (e ▸ h), fun e => hqR (e ▸ h)⟩

theorem single_of {g : Rec} {l : List Rec} (hn : l.Nodup) (h : l.toFinset = {g}) : l = [g] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [h, Finset.card_singleton] at hc
  match l, hc with
  | [x], _ =>
    have : x ∈ ({g} : Finset Rec) := by rw [← h]; simp
    rw [Finset.mem_singleton.mp this]

theorem lv_first {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (S : Finset Rec) (κ : ℕ → ℕ),
    lv M n G (k + 1) S κ → (∃ g, S = {g} ∧ G g) ∨ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ z ∈ ops3 M a b,
      fresh M z S ∧ (∀ i < n, kl a b i ≤ κ i) ∧ ∃ R : Finset Rec, S = insert a (insert b R) ∧
      lv M n G k (insert z R) (fun i => κ i - kl a b i) := by
  induction k with
  | zero => intro S κ h; exact h
  | succ k ih =>
    intro S κ h
    rcases h with h | h
    · rcases ih S κ h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, Or.inl hl⟩
    · exact Or.inr h

theorem ops3_comm (M : ℕ) (a b z : Rec) (h : z ∈ ops3 M a b) : z ∈ ops3 M b a := by
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · left; simp only [rAnd, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; left; simp only [rOr, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; right; right; simp only [rAn, rNa, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]
  · right; right; left; simp only [rAn, rNa, land_eq, lor_eq, Nat.land_comm, Nat.lor_comm]

theorem kl_comm (a b : Rec) : kl b a = kl a b := by
  funext i; simp [kl, Bool.or_comm]

theorem sepN_le (Q PA v j : ℕ) (h : Nat.testBit (sepN Q PA v) j = true) : Nat.testBit PA j = true := by
  simp only [sepN, land_eq, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

theorem coverN_bit (Q PA : ℕ) (l : List Rec) (j : ℕ) :
    Nat.testBit (coverN Q PA l) j = true ↔ ∃ w ∈ l, Nat.testBit (sepN Q PA w.1) j = true := by
  induction l with
  | nil => simp [coverN]
  | cons a l ih =>
    change Nat.testBit (Nat.lor (sepN Q PA a.1) (coverN Q PA l)) j = true ↔ _
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

theorem sep_ops (Q M PA : ℕ) (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (a b z : Rec) (hz : z ∈ ops3 M a b) (p : ℕ) (hd : Nat.testBit (sepN Q PA z.1) p = true) :
    Nat.testBit (sepN Q PA a.1) p = true ∨ Nat.testBit (sepN Q PA b.1) p = true := by
  have hp := sepN_le _ _ _ _ hd
  obtain ⟨h1, h2⟩ := hPA p hp
  simp only [sepN, land_eq, xor_eq, shr_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hp,
    Bool.and_true] at hd ⊢
  rw [Nat.add_comm Q p] at hd ⊢
  simp only [ops3, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [rAnd, rOr, rAn, rNa, land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_xor, h1, h2] at hd <;>
    revert hd <;> cases Nat.testBit a.1 p <;> cases Nat.testBit a.1 (p + Q) <;>
    cases Nat.testBit b.1 p <;> cases Nat.testBit b.1 (p + Q) <;> decide

theorem cover_full (Q M n PA : ℕ) {G : Rec → Prop}
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hG : ∀ g, G g → sepN Q PA g.1 = PA) (k : ℕ) (l : List Rec) (κ : ℕ → ℕ)
    (h : lv M n G k l.toFinset κ) : coverN Q PA l = PA := by
  apply Nat.eq_of_testBit_eq
  intro p
  cases hp : Nat.testBit PA p
  · cases hc : Nat.testBit (coverN Q PA l) p
    · rfl
    · obtain ⟨w, -, hw⟩ := (coverN_bit Q PA l p).mp hc
      rw [sepN_le _ _ _ _ hw] at hp; exact absurd hp (by decide)
  · obtain ⟨w, hw, hd⟩ := lv_cut (fun w => Nat.testBit (sepN Q PA w.1) p = true)
      (fun g hg => by rw [hG g hg]; exact hp)
      (fun a b z hz hd => sep_ops Q M PA hPA a b z hz p hd) k _ κ h
    exact (coverN_bit Q PA l p).mpr ⟨w, List.mem_toFinset.mp hw, hd⟩

theorem cntN_pk (M n : ℕ) (es : ℕ → ℕ) (l : List Rec) (hl : ∀ w ∈ l, VR M n es w) :
    cntN l = pk n (fun i => l.countP (dt i)) := by
  induction l with
  | nil => simp [cntN, pk]
  | cons a l ih =>
    change cvr a + cntN l = _
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)), cvr_pk M n es a (hl a (List.mem_cons_self ..)),
      pk_add]
    apply pk_congr
    intro i _
    rw [List.countP_cons]
    rcases Bool.eq_false_or_eq_true (dt i a) with h | h <;> simp [h, Nat.add_comm]

theorem countP_card (l : List Rec) (hn : l.Nodup) (p : Rec → Bool) :
    (l.toFinset.filter (fun w => p w = true)).card = l.countP p := by
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hn.filter _), List.countP_eq_length_filter]

theorem frN_ok (M : ℕ) (z : Rec) (l : List Rec) (h : fresh M z l.toFinset) : frN M z l = true := by
  obtain ⟨h1, h2, h3⟩ := h
  have nb : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := by
    intro x y hxy
    cases e : Nat.beq x y
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) hxy
  have e3 : l.all (fun w => !(Nat.beq w.1 z.1) && !(Nat.beq w.1 (Nat.xor M z.1))) = true := by
    rw [List.all_eq_true]
    intro w hw
    obtain ⟨h4, h5⟩ := h3 w (List.mem_toFinset.mpr hw)
    rw [nb _ _ h4, nb _ _ h5]
    rfl
  unfold frN
  rw [nb _ _ h1, nb _ _ h2, e3]
  rfl

section complete
variable (Q M PA Tg Tn n : ℕ) (es κ0 : ℕ → ℕ)

def GG (r : Rec) : Prop := (r.1 = Tg ∨ r.1 = Tn) ∧ ∀ i < n, dt i r = false

theorem ok_child (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15)
    (k : ℕ) (c : List Rec) (κ d : ℕ → ℕ) (hn : c.Nodup) (hv : ∀ w ∈ c, VR M n es w)
    (hl : lv M n (GG Tg Tn n) k c.toFinset κ) (hd : ∀ i < n, d i + κ i = κ0 i) :
    Nat.ble c.length (k + 1) = true ∧ Nat.beq (coverN Q PA c) PA = true ∧
      chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) (pk n d + cntN c) = true := by
  refine ⟨?_, ?_, ?_⟩
  · have := lv_card k _ κ hl
    rw [List.toFinset_card_of_nodup hn] at this
    exact Nat.ble_eq.mpr this
  · rw [cover_full Q M n PA hPA (fun g hg => by rcases hg.1 with h | h <;> rw [h] <;> assumption) k c κ hl]
    exact Nat.beq_refl _
  · rw [cntN_pk M n es c hv, pk_add]
    apply chk_ok n κ0 _ hκ0
    intro i hi
    have ht := lv_token (fun g hg => hg.2) k _ κ hl i hi
    rw [countP_card c hn] at ht
    have := hd i hi
    omega

theorem go_complete (hes : ∀ i < n, Nat.land (es i) M = es i)
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15) (k : ℕ) :
    ∀ (l : List Rec) (κ d : ℕ → ℕ), l.Nodup → (∀ w ∈ l, VR M n es w) →
      lv M n (GG Tg Tn n) k l.toFinset κ → (∀ i < n, d i + κ i = κ0 i) →
      goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) k l (pk n d) = true := by
  induction k with
  | zero =>
    intro l κ d hn hv hl hd
    obtain ⟨g, hg, hG⟩ := hl
    rw [single_of hn hg]
    rcases hG.1 with h | h <;> simp [goN, finN, h, Nat.beq_refl]
  | succ k ih =>
    intro l κ d hn hv hl hd
    rcases lv_first k _ κ hl with ⟨g, hg, hG⟩ | ⟨a, ha, b, hb, hab, z, hz, hf, hk, R, hS, hl'⟩
    · rw [single_of hn hg]
      rcases hG.1 with h | h <;> simp [goN, finN, h, Nat.beq_refl]
    · obtain ⟨r, hm, hp⟩ := duo_mem hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      have main : ∀ p q : Rec, (p, q, r) ∈ duo l → l.Perm (p :: q :: r) →
          l.toFinset = insert p (insert q R) → z ∈ ops3 M p q → kl p q = kl a b →
          goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) (k + 1) l (pk n d) = true := by
        intro p q hm hp hs hz hkl
        obtain ⟨κl, hκl, hκn, hκs⟩ := keep_pick hp hn hs
        have hzκ : z ∉ κl := by
          intro hm'
          apply fresh_not_mem hf
          rw [hS]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hκs ▸ List.mem_toFinset.mpr hm'))
        have hpl : p ∈ l := hp.mem_iff.mpr (by simp)
        have hql : q ∈ l := hp.mem_iff.mpr (by simp)
        have hrl : ∀ w ∈ r, w ∈ l := fun w hw => hp.mem_iff.mpr (by simp [hw])
        have hvz : VR M n es z := VR_ops M n es hes p q (hv p hpl) (hv q hql) z hz
        have hcn : (z :: κl).Nodup := List.nodup_cons.mpr ⟨hzκ, hκn⟩
        have hcv : ∀ w ∈ z :: κl, VR M n es w := by
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact hvz
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκl
            rcases hκl with h | h | h | h <;> subst κl <;> (try simp only [List.mem_cons] at hw)
            · exact hv w (hrl w hw)
            · rcases hw with rfl | hw
              · exact hv _ hpl
              · exact hv w (hrl w hw)
            · rcases hw with rfl | hw
              · exact hv _ hql
              · exact hv w (hrl w hw)
            · rcases hw with rfl | rfl | hw
              · exact hv _ hpl
              · exact hv _ hql
              · exact hv w (hrl w hw)
        have hcl : lv M n (GG Tg Tn n) k (z :: κl).toFinset (fun i => κ i - kl a b i) := by
          rw [List.toFinset_cons, hκs]; exact hl'
        have hd' : ∀ i < n, (d i + kl a b i) + (κ i - kl a b i) = κ0 i := by
          intro i hi; have := hk i hi; have := hd i hi; omega
        have hks : pk n d + Nat.lor (cvr p) (cvr q) = pk n (fun i => d i + kl a b i) := by
          rw [kl_pk M n es p q (hv p hpl) (hv q hql), hkl, pk_add]
        have hgo := ih (z :: κl) _ _ hcn hcv hcl hd'
        obtain ⟨o1, o2, o3⟩ := ok_child Q M PA Tg Tn n es κ0 hPA hTg hTn hκ0 k (z :: κl) _ _ hcn hcv hcl hd'
        have hfr : frN M z l = true := frN_ok M z l (by rw [hS] at hf ⊢; exact hf)
        have hmem : (z :: κl, pk n (fun i => d i + kl a b i)) ∈
            kidsN Q M PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) k l (pk n d) := by
          refine List.mem_flatMap.mpr ⟨(p, q, r), hm, ?_⟩
          simp only
          rw [hks]
          refine List.mem_flatMap.mpr ⟨z, hz, ?_⟩
          rw [hfr]
          simp only [Bool.cond_true]
          unfold keepN
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hκl
          rcases hκl with h | h | h | h <;> subst κl
          · have e : (Nat.ble (r.length + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (coverN Q PA r)) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + cntN r)))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA p.1) (coverN Q PA r))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr p + cntN r))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA q.1) (coverN Q PA r))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr q + cntN r))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
          · have e : (Nat.ble (r.length + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
                (Nat.lor (sepN Q PA p.1) (Nat.lor (sepN Q PA q.1) (coverN Q PA r)))) PA &&
                chk (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16))
                  (pk n (fun i => d i + kl a b i) + (cvr z + (cvr p + (cvr q + cntN r)))))) = true := by
              simp only [Bool.and_eq_true]; exact ⟨o1, o2, o3⟩
            rw [e]; simp
        simp only [goN, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨_, hmem, hgo⟩
      rcases hm with hm | hm
      · exact main a b hm hp hS hz rfl
      · exact main b a hm (hp.trans (List.Perm.swap b a r))
          (by rw [hS, Finset.insert_comm]) (ops3_comm M a b z hz) (kl_comm a b)

end complete


def pkL : List ℕ → ℕ
  | [] => 0
  | d :: l => d + 32 * pkL l

theorem pk_shift (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = f 0 + 32 * pk n (fun i => f (i + 1)) := by
  unfold pk
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, pow_zero, mul_one]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem pkL_eq (l : List ℕ) : pkL l = pk l.length (fun i => l.getD i 0) := by
  induction l with
  | nil => simp [pkL, pk]
  | cons d l ih => rw [List.length_cons, pk_shift]; simp [pkL, ih]

theorem getD_rep (n x i : ℕ) : (List.replicate n x).getD i 0 = if i < n then x else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp

theorem sprd_of (n c : ℕ) (h : Nat.land c (pkL (List.replicate n 1)) = c) : sprd n c := by
  intro j hj
  have e := congrArg (fun t => Nat.testBit t j) h
  simp only [land_eq, Nat.testBit_and, hj, Bool.true_and] at e
  rw [pkL_eq, List.length_replicate, tb_pk n _ (fun i hi => by rw [getD_rep]; simp [hi])] at e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨h1, h2⟩ := e
  rw [getD_rep, if_pos (by omega)] at h2
  refine ⟨?_, h1⟩
  by_contra hne
  have : Nat.testBit 1 (j % 5) = false := by
    rcases hr : j % 5 with _ | r
    · exact absurd hr hne
    · simp [Nat.testBit_succ]
  rw [this] at h2; exact absurd h2 (by decide)

def vrB (M : ℕ) (EL : List (ℕ × ℕ)) (r : Rec) : Bool :=
  Nat.beq (Nat.land r.1 M) r.1 && (Nat.beq (Nat.land r.2.1 (pkL (List.replicate EL.length 1))) r.2.1 &&
  (Nat.beq (Nat.land r.2.2 (pkL (List.replicate EL.length 1))) r.2.2 &&
  (List.range EL.length).all (fun i => (!(Nat.testBit r.2.1 (5 * i)) ||
      Nat.beq (Nat.land r.1 (EL.getD i (0, 0)).1) 0) &&
    (!(Nat.testBit r.2.2 (5 * i)) || Nat.beq (Nat.land r.1 (EL.getD i (0, 0)).1) (EL.getD i (0, 0)).1))))

theorem vrB_sound (M : ℕ) (EL : List (ℕ × ℕ)) (r : Rec) (h : vrB M EL r = true) :
    VR M EL.length (fun i => (EL.getD i (0, 0)).1) r := by
  simp only [vrB, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, sprd_of _ _ h2, sprd_of _ _ h3, ?_, ?_⟩
  · intro i hi hb
    rcases (h4 i hi).1 with h | h
    · rw [h] at hb; exact absurd hb (by decide)
    · exact h
  · intro i hi hb
    rcases (h4 i hi).2 with h | h
    · rw [h] at hb; exact absurd hb (by decide)
    · exact h

def okS (Q PA LIM GD K : ℕ) (l : List Rec) : Bool :=
  Nat.ble l.length (K + 1) && (Nat.beq (coverN Q PA l) PA && chk LIM GD (0 + cntN l))

def startsN (Q PA LIM GD K : ℕ) (A0 : List Rec) : List (List Rec) :=
  A0.sublists.filter (okS Q PA LIM GD K)

theorem no_fwd (Q M PA Tg Tn n K : ℕ) (es κ0 : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i)
    (hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true)
    (hTg : sepN Q PA Tg = PA) (hTn : sepN Q PA Tn = PA) (hκ0 : ∀ i < n, κ0 i ≤ 15)
    (A0 : List Rec) (hn : A0.Nodup) (hv : ∀ w ∈ A0, VR M n es w)
    (h : (startsN Q PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K A0).all
      (fun l => !goN Q M PA Tg Tn (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K l 0) = true) :
    ¬ fwd M n (GG Tg Tn n) K A0.toFinset κ0 := by
  classical
  intro hf
  obtain ⟨S, hS, hl⟩ := fwd_lv K _ _ hf
  let l := A0.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext w
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hS hw)
  have hnd : l.Nodup := hn.filter _
  have hvl : ∀ w ∈ l, VR M n es w := fun w hw => hv w (List.mem_filter.mp hw).1
  have hl' : lv M n (GG Tg Tn n) K l.toFinset κ0 := hlS ▸ hl
  have hd0 : ∀ i < n, (fun _ => 0) i + κ0 i = κ0 i := fun i _ => by simp
  obtain ⟨o1, o2, o3⟩ := ok_child Q M PA Tg Tn n es κ0 hPA hTg hTn hκ0 K l κ0 (fun _ => 0) hnd hvl hl' hd0
  rw [pk_zero] at o3
  have hmem : l ∈ startsN Q PA (pk n (fun i => κ0 i + 16)) (pk n (fun _ => 16)) K A0 := by
    refine List.mem_filter.mpr ⟨List.mem_sublists.mpr List.filter_sublist, ?_⟩
    simp only [okS, Bool.and_eq_true]
    exact ⟨o1, o2, o3⟩
  have hg := go_complete Q M PA Tg Tn n es κ0 hes hPA hTg hTn hκ0 K l κ0 (fun _ => 0) hnd hvl hl' hd0
  rw [pk_zero] at hg
  have := List.all_eq_true.mp h l hmem
  rw [hg] at this
  exact absurd this (by decide)

open PEqualNP.CircuitLowerBounds

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def rdN (w : List ℕ) (i : ℕ) : ℕ := w.getD i 0

def actN (FU : ℕ) (w : List ℕ) (g : Gate) : ℕ :=
  match g.op with
  | .and => (g.inputs.map (rdN w)).foldr Nat.land FU
  | .or => (g.inputs.map (rdN w)).foldr Nat.lor 0
  | .not => Nat.xor FU ((g.inputs.map (rdN w)).headD 0)
  | _ => 0

def stepN (FU : ℕ) (w : List ℕ) (g : Gate) : List ℕ := w ++ [actN FU w g]

def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | .and, [_, _] => true
  | .or, [_, _] => true
  | _, _ => false

def opv (w : List ℕ) (g : Gate) : ℕ × ℕ := (rdN w (g.inputs.getD 0 0), rdN w (g.inputs.getD 1 0))

def opl (FU : ℕ) : List Gate → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | g :: gs, w => (if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g)

def ncst (X u : ℕ) : Bool := !(Nat.beq (Nat.land u X) 0) && !(Nat.beq (Nat.land u X) X)

def nk (X : ℕ) (p : ℕ × ℕ) : Bool := ncst X p.1 && ncst X p.2

def LB (FU GOAL : ℕ) (cols : List ℕ) (X B : ℕ) : Prop :=
  ∀ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, legal g) → rdN (gs.foldl (stepN FU) cols) o = GOAL →
    B ≤ (opl FU gs cols).countP (nk X)

def hm (M : ℕ) (A : Finset Rec) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ ∃ a ∈ A, x = a.1 ∨ x = Nat.xor M a.1

theorem hm_ins {M : ℕ} {A : Finset Rec} {x : ℕ} (y : Rec) (h : hm M A x) : hm M (insert y A) x := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, Finset.mem_insert_of_mem ha, h⟩)

theorem xx (M a : ℕ) : Nat.xor M (Nat.xor M a) = a := by
  rw [xor_eq, xor_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem hm_not {M : ℕ} {A : Finset Rec} {x : ℕ} (h : hm M A x) : hm M A (Nat.xor M x) := by
  rcases h with rfl | rfl | ⟨a, ha, rfl | rfl⟩
  · right; left; rw [xor_eq, Nat.xor_zero]
  · left; rw [xor_eq, Nat.xor_self]
  · exact Or.inr (Or.inr ⟨a, ha, Or.inr rfl⟩)
  · exact Or.inr (Or.inr ⟨a, ha, Or.inl (xx M a.1)⟩)

theorem tbs {x M : ℕ} (h : Nat.land x M = x) (j : ℕ) : Nat.testBit x j = (Nat.testBit x j && Nat.testBit M j) := by
  conv => lhs; rw [← h]
  rw [land_eq, Nat.testBit_and]

theorem mask_land (u M : ℕ) : Nat.land (Nat.land u M) M = Nat.land u M := by
  rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]

theorem bits_eq {x y : ℕ} (h : ∀ j, Nat.testBit x j = Nat.testBit y j) : x = y := Nat.eq_of_testBit_eq h

theorem ncst_ff (M x : ℕ) (hx : Nat.land x M = x) (h : ncst M x = false) : x = 0 ∨ x = M := by
  unfold ncst at h
  rw [hx] at h
  cases e1 : Nat.beq x 0
  · cases e2 : Nat.beq x M
    · rw [e1, e2] at h; exact absurd h (by decide)
    · exact Or.inr (Nat.eq_of_beq_eq_true e2)
  · exact Or.inl (Nat.eq_of_beq_eq_true e1)

theorem ncst_tt (M x : ℕ) (hx : Nat.land x M = x) (h : ncst M x = true) : x ≠ 0 ∧ x ≠ M := by
  unfold ncst at h
  rw [hx] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  constructor
  · intro e; rw [e] at h; exact absurd h.1 (by decide)
  · intro e; rw [e, Nat.beq_refl] at h; exact absurd h.2 (by decide)

theorem ncst_mask (X M u : ℕ) (h : Nat.land X M = X) : ncst X (Nat.land u M) = ncst X u := by
  unfold ncst
  have : Nat.land (Nat.land u M) X = Nat.land u X := by
    apply bits_eq; intro j
    simp only [land_eq, Nat.testBit_and]
    rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit X j <;> cases Nat.testBit M j <;> rfl
  rw [this]

def pm (M x a : ℕ) : Prop := x = a ∨ x = Nat.xor M a

theorem hm_pm {M : ℕ} {A : Finset Rec} {x : ℕ} (h : hm M A x) (h0 : x ≠ 0) (h1 : x ≠ M) :
    ∃ a ∈ A, pm M x a.1 := by
  rcases h with h | h | ⟨a, ha, h⟩
  · exact absurd h h0
  · exact absurd h h1
  · exact ⟨a, ha, h⟩

theorem bin_val (M : ℕ) (isA : Bool) (x y a b : ℕ) (ha : Nat.land a M = a) (hb : Nat.land b M = b)
    (hx : pm M x a) (hy : pm M y b) :
    ∃ z ∈ [Nat.land a b, Nat.lor a b, Nat.land a (Nat.xor M b), Nat.land (Nat.xor M a) b],
      pm M (cond isA (Nat.land x y) (Nat.lor x y)) z := by
  have key : ∀ j, Nat.testBit a j = (Nat.testBit a j && Nat.testBit M j) := tbs ha
  have keyb : ∀ j, Nat.testBit b j = (Nat.testBit b j && Nat.testBit M j) := tbs hb
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> cases isA <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact ⟨_, by simp, Or.inl rfl⟩
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land (Nat.xor M a) b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land a (Nat.xor M b), by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · exact ⟨_, by simp, Or.inl rfl⟩
  · refine ⟨Nat.land a b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl
  · refine ⟨Nat.lor a b, by simp, Or.inr ?_⟩
    apply bits_eq; intro j
    simp only [land_eq, lor_eq, xor_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    rw [key j, keyb j]; cases Nat.testBit a j <;> cases Nat.testBit b j <;> cases Nat.testBit M j <;> rfl

theorem bin_same (M : ℕ) (isA : Bool) (x y a : ℕ) (ha : Nat.land a M = a) (hx : pm M x a) (hy : pm M y a) :
    cond isA (Nat.land x y) (Nat.lor x y) = 0 ∨ cond isA (Nat.land x y) (Nat.lor x y) = M ∨
      pm M (cond isA (Nat.land x y) (Nat.lor x y)) a := by
  have key : ∀ j, Nat.testBit a j = (Nat.testBit a j && Nat.testBit M j) := tbs ha
  have e1 : Nat.lor a (Nat.xor M a) = M := by
    apply bits_eq; intro j; simp only [lor_eq, xor_eq, Nat.testBit_or, Nat.testBit_xor]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e2 : Nat.lor (Nat.xor M a) a = M := by
    apply bits_eq; intro j; simp only [lor_eq, xor_eq, Nat.testBit_or, Nat.testBit_xor]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e3 : Nat.land a (Nat.xor M a) = 0 := by
    apply bits_eq; intro j; simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  have e4 : Nat.land (Nat.xor M a) a = 0 := by
    apply bits_eq; intro j; simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    rw [key j]; cases Nat.testBit a j <;> cases Nat.testBit M j <;> rfl
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> cases isA
  · exact Or.inr (Or.inr (Or.inl (Nat.or_self a)))
  · exact Or.inr (Or.inr (Or.inl (Nat.and_self a)))
  · exact Or.inr (Or.inl e1)
  · exact Or.inl e3
  · exact Or.inr (Or.inl e2)
  · exact Or.inl e4
  · exact Or.inr (Or.inr (Or.inr (Nat.or_self _)))
  · exact Or.inr (Or.inr (Or.inr (Nat.and_self _)))

theorem bin_const (M : ℕ) (isA : Bool) (x y : ℕ) (hx : Nat.land x M = x) (hy : Nat.land y M = y)
    (h : x = 0 ∨ x = M ∨ y = 0 ∨ y = M) :
    cond isA (Nat.land x y) (Nat.lor x y) = 0 ∨ cond isA (Nat.land x y) (Nat.lor x y) = M ∨
      cond isA (Nat.land x y) (Nat.lor x y) = x ∨ cond isA (Nat.land x y) (Nat.lor x y) = y := by
  have kx := tbs hx
  have ky := tbs hy
  rcases h with h | h | h | h <;> cases isA <;> simp only [Bool.cond_true, Bool.cond_false]
  · right; right; right; rw [h]; exact Nat.zero_or y
  · left; rw [h]; exact Nat.zero_and y
  · right; left; rw [h]; apply bits_eq; intro j; simp only [lor_eq, Nat.testBit_or]; rw [ky j]; cases Nat.testBit y j <;> cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
  · right; right; right; rw [h]; apply bits_eq; intro j; simp only [land_eq, Nat.testBit_and]; rw [ky j]; cases Nat.testBit y j <;> cases Nat.testBit M j <;> rfl
  · right; right; left; rw [h]; exact Nat.or_zero x
  · left; rw [h]; exact Nat.and_zero x
  · right; left; rw [h]; apply bits_eq; intro j; simp only [lor_eq, Nat.testBit_or]; rw [kx j]; cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl
  · right; right; left; rw [h]; apply bits_eq; intro j; simp only [land_eq, Nat.testBit_and]; rw [kx j]; cases Nat.testBit x j <;> cases Nat.testBit M j <;> rfl


theorem fwd_mono_κ {M n : ℕ} {G : Rec → Prop} (k : ℕ) : ∀ (A : Finset Rec) (κ κ' : ℕ → ℕ),
    fwd M n G k A κ → (∀ i < n, κ i ≤ κ' i) → fwd M n G k A κ' := by
  induction k with
  | zero => intro A κ κ' h _; exact h
  | succ k ih =>
    intro A κ κ' h hle
    rcases h with h | ⟨a, ha, b, hb, hab, z, hz, hf, hk, h⟩
    · exact Or.inl (ih A κ κ' h hle)
    · exact Or.inr ⟨a, ha, b, hb, hab, z, hz, hf, fun i hi => (hk i hi).trans (hle i hi),
        ih _ _ _ h (fun i hi => Nat.sub_le_sub_right (hle i hi) _)⟩

theorem fwd_le {M n : ℕ} {G : Rec → Prop} {A : Finset Rec} {κ : ℕ → ℕ} {k : ℕ}
    (h : fwd M n G k A κ) {k' : ℕ} (hk : k ≤ k') : fwd M n G k' A κ := by
  induction hk with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem ncst_of (E x : ℕ) (h : Nat.land x E = 0 ∨ Nat.land x E = E) : ncst E x = false := by
  unfold ncst
  rcases h with h | h <;> rw [h] <;> simp [Nat.beq_refl]

theorem beq_xor0 (E t : ℕ) : Nat.beq (Nat.xor E t) 0 = Nat.beq t E := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; have := congrArg (Nat.xor E) h; rw [xx, xor_eq, Nat.xor_zero] at this; exact this
  · intro h; rw [h, xor_eq, Nat.xor_self]

theorem beq_xorE (E t : ℕ) : Nat.beq (Nat.xor E t) E = Nat.beq t 0 := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  constructor
  · intro h; have := congrArg (Nat.xor E) h; rw [xx, xor_eq, Nat.xor_self] at this; exact this
  · intro h; rw [h, xor_eq, Nat.xor_zero]

theorem ncst_xor (E M a : ℕ) (h : Nat.land E M = E) : ncst E (Nat.xor M a) = ncst E a := by
  have e : Nat.land (Nat.xor M a) E = Nat.xor E (Nat.land a E) := by
    apply bits_eq; intro j
    simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
    rw [tbs h j]; cases Nat.testBit a j <;> cases Nat.testBit E j <;> cases Nat.testBit M j <;> rfl
  unfold ncst
  rw [e, beq_xor0, beq_xorE, Bool.and_comm]

theorem hm_rd {M : ℕ} {A : Finset Rec} {w : List ℕ} (hw : ∀ u ∈ w, hm M A (Nat.land u M)) (i : ℕ) :
    hm M A (Nat.land (rdN w i) M) := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => left; simp [land_eq]
  | some u => exact hw u (List.mem_of_getElem? e)

theorem rd_sub {FU : ℕ} {w : List ℕ} (hw : ∀ u ∈ w, Nat.land u FU = u) (i : ℕ) :
    Nat.land (rdN w i) FU = rdN w i := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD]
  cases e : w[i]? with
  | none => simp [land_eq]
  | some u => exact hw u (List.mem_of_getElem? e)

theorem mFU {M FU u : ℕ} (h : Nat.land M FU = M) : Nat.land (Nat.land u FU) M = Nat.land u M := by
  apply bits_eq; intro j
  simp only [land_eq, Nat.testBit_and]
  rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit FU j <;> cases Nat.testBit M j <;> rfl

theorem land_distr (u v M : ℕ) : Nat.land (Nat.land u v) M = Nat.land (Nat.land u M) (Nat.land v M) := by
  apply bits_eq; intro j
  simp only [land_eq, Nat.testBit_and]
  cases Nat.testBit u j <;> cases Nat.testBit v j <;> cases Nat.testBit M j <;> rfl

theorem lor_distr (u v M : ℕ) : Nat.land (Nat.lor u v) M = Nat.lor (Nat.land u M) (Nat.land v M) := by
  apply bits_eq; intro j
  simp only [land_eq, lor_eq, Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit u j <;> cases Nat.testBit v j <;> cases Nat.testBit M j <;> rfl

theorem xor_distr (u FU M : ℕ) (h : Nat.land M FU = M) :
    Nat.land (Nat.xor FU u) M = Nat.xor M (Nat.land u M) := by
  apply bits_eq; intro j
  simp only [land_eq, xor_eq, Nat.testBit_and, Nat.testBit_xor]
  rw [tbs h j]; cases Nat.testBit u j <;> cases Nat.testBit FU j <;> cases Nat.testBit M j <;> rfl

theorem gate_free (FU M : ℕ) (A : Finset Rec) (hFU : Nat.land M FU = M) (w : List ℕ)
    (hw : ∀ u ∈ w, hm M A (Nat.land u M)) (g : Gate) (hg : legal g) (hb : isBin g = false) :
    hm M A (Nat.land (actN FU w g) M) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, hl⟩ := hg
  simp only at hop hl
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
  · rcases hop with rfl | rfl | rfl
    · right; left; show Nat.land FU M = M; rw [land_eq, Nat.and_comm]; exact hFU
    · left; show Nat.land 0 M = 0; simp [land_eq]
    · right; left; show Nat.land (Nat.xor FU 0) M = M
      rw [xor_eq, Nat.xor_zero, land_eq, Nat.and_comm]; exact hFU
  · rcases hop with rfl | rfl | rfl
    · show hm M A (Nat.land (Nat.land (rdN w i) FU) M)
      rw [mFU hFU]; exact hm_rd hw i
    · show hm M A (Nat.land (Nat.lor (rdN w i) 0) M)
      rw [lor_eq, Nat.or_zero]; exact hm_rd hw i
    · show hm M A (Nat.land (Nat.xor FU (rdN w i)) M)
      rw [xor_distr _ _ _ hFU]; exact hm_not (hm_rd hw i)
  · rcases hop with rfl | rfl | rfl
    · simp [isBin] at hb
    · simp [isBin] at hb
    · show hm M A (Nat.land (Nat.xor FU (rdN w i)) M)
      rw [xor_distr _ _ _ hFU]; exact hm_not (hm_rd hw i)
  · simp at hl

theorem gate_bin (FU M : ℕ) (hFU : Nat.land M FU = M) (w : List ℕ) (g : Gate) (hb : isBin g = true) :
    ∃ isA : Bool, Nat.land (actN FU w g) M =
      cond isA (Nat.land (Nat.land (opv w g).1 M) (Nat.land (opv w g).2 M))
        (Nat.lor (Nat.land (opv w g).1 M) (Nat.land (opv w g).2 M)) := by
  obtain ⟨op, ins⟩ := g
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩ <;> cases op <;> simp [isBin] at hb
  · refine ⟨true, ?_⟩
    show Nat.land (Nat.land (rdN w i) (Nat.land (rdN w j) FU)) M = _
    rw [land_distr, mFU hFU]; rfl
  · refine ⟨false, ?_⟩
    show Nat.land (Nat.lor (rdN w i) (Nat.lor (rdN w j) 0)) M = _
    rw [lor_eq (rdN w j) 0, Nat.or_zero, lor_distr]; rfl

theorem ops3_val (M : ℕ) (a b : Rec) (z' : ℕ)
    (h : z' ∈ [Nat.land a.1 b.1, Nat.lor a.1 b.1, Nat.land a.1 (Nat.xor M b.1), Nat.land (Nat.xor M a.1) b.1]) :
    ∃ z ∈ ops3 M a b, z.1 = z' := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with h | h | h | h
  · exact ⟨rAnd a b, by simp [ops3], h.symm⟩
  · exact ⟨rOr a b, by simp [ops3], h.symm⟩
  · exact ⟨rAn M a b, by simp [ops3], h.symm⟩
  · exact ⟨rNa M a b, by simp [ops3], h.symm⟩

theorem hm_of_pm {M : ℕ} {A : Finset Rec} {x : ℕ} {a : Rec} (ha : a ∈ A) (h : pm M x a.1) : hm M A x :=
  Or.inr (Or.inr ⟨a, ha, h⟩)

theorem hm_stale {M : ℕ} {A : Finset Rec} {x : ℕ} {z : Rec} (hx : pm M x z.1) (hf : ¬ fresh M z A) : hm M A x := by
  unfold fresh at hf
  by_cases h0 : z.1 = 0
  · rcases hx with hx | hx
    · left; rw [hx, h0]
    · right; left; rw [hx, h0, xor_eq, Nat.xor_zero]
  by_cases h1 : z.1 = M
  · rcases hx with hx | hx
    · right; left; rw [hx, h1]
    · left; rw [hx, h1, xor_eq, Nat.xor_self]
  have : ∃ w ∈ A, ¬ (w.1 ≠ z.1 ∧ w.1 ≠ Nat.xor M z.1) := by
    by_contra hn
    push_neg at hn
    exact hf ⟨h0, h1, hn⟩
  obtain ⟨w, hw, hn⟩ := this
  have hn' : w.1 = z.1 ∨ w.1 = Nat.xor M z.1 := by tauto
  right; right; refine ⟨w, hw, ?_⟩
  rcases hx with hx | hx <;> rcases hn' with hn' | hn'
  · left; rw [hx, hn']
  · right; rw [hx, hn', xx]
  · right; rw [hx, hn']
  · left; rw [hx, hn']

theorem kl_le (M n : ℕ) (es : ℕ → ℕ) (hes : ∀ i < n, Nat.land (es i) M = es i) (a b : Rec)
    (ha : VR M n es a) (hb : VR M n es b) (u v : ℕ) (hu : pm M (Nat.land u M) a.1) (hv : pm M (Nat.land v M) b.1)
    (i : ℕ) (hi : i < n) (hk : kl a b i = 1) : nk (es i) (u, v) = false := by
  unfold kl at hk
  have key : ∀ (x : ℕ) (r : Rec), VR M n es r → pm M (Nat.land x M) r.1 → dt i r = true → ncst (es i) x = false := by
    intro x r hr hx hd
    rw [← ncst_mask (es i) M x (hes i hi)]
    have hc := ncst_of _ _ (dt_sound M n es r hr i hi hd)
    rcases hx with hx | hx
    · rw [hx]; exact hc
    · rw [hx, ncst_xor _ _ _ (hes i hi)]; exact hc
  unfold nk
  cases hA : dt i a
  · cases hB : dt i b
    · rw [hA, hB] at hk; exact absurd hk (by decide)
    · simp [key v b hb hv hB]
  · simp [key u a ha hu hA]

theorem simM (FU M n : ℕ) (es : ℕ → ℕ) (Tg Tn GOAL : ℕ) (hFU : Nat.land M FU = M)
    (hes : ∀ i < n, Nat.land (es i) M = es i) (hT : Nat.land GOAL M = Tg) (hTn : Tn = Nat.xor M Tg)
    (hT0 : Tg ≠ 0) (hTM : Tg ≠ M) (hTe : ∀ i < n, ncst (es i) Tg = true ∧ ncst (es i) Tn = true) (o : ℕ) :
    ∀ (gs : List Gate), (∀ g ∈ gs, legal g) → ∀ (w : List ℕ) (A : Finset Rec), (∀ a ∈ A, VR M n es a) →
    (∀ u ∈ w, hm M A (Nat.land u M)) → rdN (gs.foldl (stepN FU) w) o = GOAL →
    fwd M n (GG Tg Tn n) ((opl FU gs w).countP (nk M)) A
      (fun i => (opl FU gs w).countP (fun p => nk M p && !nk (es i) p)) := by
  intro gs
  induction gs with
  | nil =>
    intro _ w A hA hw he
    change rdN w o = GOAL at he
    have h1 := hm_rd hw o
    rw [he, hT] at h1
    obtain ⟨a, ha, hpa⟩ := hm_pm h1 hT0 hTM
    have hv : a.1 = Tg ∨ a.1 = Tn := by
      rcases hpa with h | h
      · exact Or.inl h.symm
      · right; rw [hTn, h, xx]
    refine ⟨a, ha, hv, ?_⟩
    intro i hi
    cases hd : dt i a
    · rfl
    · have hc := ncst_of _ _ (dt_sound M n es a (hA a ha) i hi hd)
      rcases hv with hv | hv <;> rw [hv] at hc
      · rw [(hTe i hi).1] at hc; exact absurd hc (by decide)
      · rw [(hTe i hi).2] at hc; exact absurd hc (by decide)
  | cons g gs ih =>
    intro hgs w A hA hw he
    have hg := hgs g (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
    have hfold : (g :: gs).foldl (stepN FU) w = gs.foldl (stepN FU) (stepN FU w g) := rfl
    rw [hfold] at he
    have hext : ∀ (B : Finset Rec), (∀ u ∈ w, hm M B (Nat.land u M)) → hm M B (Nat.land (actN FU w g) M) →
        ∀ u ∈ stepN FU w g, hm M B (Nat.land u M) := by
      intro B h1 h2 u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact h1 u hu
      · rw [List.mem_singleton.mp hu]; exact h2
    have hopl : opl FU (g :: gs) w = (if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g) := rfl
    rw [hopl]
    cases hb : isBin g
    · simp only [Bool.false_eq_true, ite_false, List.nil_append]
      exact ih' _ A hA (hext A hw (gate_free FU M A hFU w hw g hg hb)) he
    · simp only [if_true, List.singleton_append, List.countP_cons]
      obtain ⟨isA, hy⟩ := gate_bin FU M hFU w g hb
      set u := (opv w g).1
      set v := (opv w g).2
      have hu : hm M A (Nat.land u M) := hm_rd hw _
      have hv : hm M A (Nat.land v M) := hm_rd hw _
      have hsubA : ∀ a ∈ A, Nat.land a.1 M = a.1 := fun a ha => (hA a ha).1
      have hum : Nat.land (Nat.land u M) M = Nat.land u M := mask_land u M
      have hvm : Nat.land (Nat.land v M) M = Nat.land v M := mask_land v M
      have free : hm M A (Nat.land (actN FU w g) M) →
          fwd M n (GG Tg Tn n) ((opl FU gs (stepN FU w g)).countP (nk M) + if nk M (opv w g) = true then 1 else 0) A
            (fun i => (opl FU gs (stepN FU w g)).countP (fun p => nk M p && !nk (es i) p) +
              if (nk M (opv w g) && !nk (es i) (opv w g)) = true then 1 else 0) := by
        intro hy'
        have h := ih' _ A hA (hext A hw hy') he
        exact fwd_le (fwd_mono_κ _ _ _ _ h (fun i _ => Nat.le_add_right _ _)) (Nat.le_add_right _ _)
      cases hnk : nk M (opv w g)
      · rw [hnk] at free
        apply free
        rw [hy]
        have hc : Nat.land u M = 0 ∨ Nat.land u M = M ∨ Nat.land v M = 0 ∨ Nat.land v M = M := by
          unfold nk at hnk
          cases h1 : ncst M u
          · rw [← ncst_mask M M u (by rw [land_eq, Nat.and_self])] at h1
            rcases ncst_ff M _ hum h1 with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rw [h1, Bool.true_and] at hnk
            rw [← ncst_mask M M v (by rw [land_eq, Nat.and_self])] at hnk
            rcases ncst_ff M _ hvm hnk with h | h
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        rcases bin_const M isA _ _ hum hvm hc with h | h | h | h <;> rw [h]
        · left; rfl
        · right; left; rfl
        · exact hu
        · exact hv
      · rw [hnk] at free
        have hnu : ncst M (Nat.land u M) = true := by
          unfold nk at hnk; rw [ncst_mask M M u (by rw [land_eq, Nat.and_self])]
          simp only [Bool.and_eq_true] at hnk; exact hnk.1
        have hnv : ncst M (Nat.land v M) = true := by
          unfold nk at hnk; rw [ncst_mask M M v (by rw [land_eq, Nat.and_self])]
          simp only [Bool.and_eq_true] at hnk; exact hnk.2
        obtain ⟨hu0, hu1⟩ := ncst_tt M _ hum hnu
        obtain ⟨hv0, hv1⟩ := ncst_tt M _ hvm hnv
        obtain ⟨a, ha, hpa⟩ := hm_pm hu hu0 hu1
        obtain ⟨b, hb', hpb⟩ := hm_pm hv hv0 hv1
        by_cases hab : a = b
        · subst hab
          apply free
          rw [hy]
          rcases bin_same M isA _ _ _ (hsubA a ha) hpa hpb with h | h | h
          · left; exact h
          · right; left; exact h
          · exact hm_of_pm ha h
        · obtain ⟨z', hz'm, hz'⟩ := bin_val M isA _ _ _ _ (hsubA a ha) (hsubA b hb') hpa hpb
          obtain ⟨z, hz, hzv⟩ := ops3_val M a b z' hz'm
          rw [← hzv] at hz'
          rw [← hy] at hz'
          by_cases hf : fresh M z A
          · have hVz := VR_ops M n es hes a b (hA a ha) (hA b hb') z hz
            have hA' : ∀ x ∈ insert z A, VR M n es x := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hVz
              · exact hA x hx
            have hw' : ∀ u ∈ stepN FU w g, hm M (insert z A) (Nat.land u M) :=
              hext _ (fun u hu => hm_ins z (hw u hu)) (hm_of_pm (Finset.mem_insert_self z A) hz')
            have h := ih' _ _ hA' hw' he
            simp only [if_true]
            have hkle : ∀ i < n, kl a b i ≤ (if (true && !nk (es i) (opv w g)) = true then 1 else 0) := by
              intro i hi
              have hk01 : kl a b i = 0 ∨ kl a b i = 1 := by unfold kl; cases (dt i a || dt i b) <;> simp
              rcases hk01 with hk | hk
              · rw [hk]; exact Nat.zero_le _
              · have := kl_le M n es hes a b (hA a ha) (hA b hb') u v hpa hpb i hi hk
                have hp : (u, v) = opv w g := rfl
                rw [hp] at this
                rw [hk]; simp [this]
            refine Or.inr ⟨a, ha, b, hb', hab, z, hz, hf, fun i hi => (hkle i hi).trans (Nat.le_add_left _ _), ?_⟩
            refine fwd_mono_κ _ _ _ _ h ?_
            intro i hi
            have := hkle i hi
            dsimp only
            omega
          · apply free
            exact hm_stale hz' hf


def LBall (FU GOAL : ℕ) (cols : List ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | e :: l => LB FU GOAL cols e.1 e.2 ∧ LBall FU GOAL cols l

theorem LBall_get (FU GOAL : ℕ) (cols : List ℕ) : ∀ (EL : List (ℕ × ℕ)), LBall FU GOAL cols EL →
    ∀ i < EL.length, LB FU GOAL cols (EL.getD i (0, 0)).1 (EL.getD i (0, 0)).2
  | [], _, i, hi => by simp at hi
  | e :: l, h, i, hi => by
    rcases i with _ | i
    · exact h.1
    · exact LBall_get FU GOAL cols l h.2 i (by simpa using hi)

theorem LB_zero (FU GOAL : ℕ) (cols : List ℕ) (X : ℕ) : LB FU GOAL cols X 0 :=
  fun _ _ _ _ => Nat.zero_le _

theorem ncst_sub (E M u : ℕ) (hE : Nat.land E M = E) (h : ncst E u = true) : ncst M u = true := by
  cases hm : ncst M u
  · have : Nat.land u M = 0 ∨ Nat.land u M = M := by
      unfold ncst at hm
      cases e1 : Nat.beq (Nat.land u M) 0
      · cases e2 : Nat.beq (Nat.land u M) M
        · rw [e1, e2] at hm; exact absurd hm (by decide)
        · exact Or.inr (Nat.eq_of_beq_eq_true e2)
      · exact Or.inl (Nat.eq_of_beq_eq_true e1)
    have e : Nat.land u E = Nat.land (Nat.land u M) E := by
      apply bits_eq; intro j
      simp only [land_eq, Nat.testBit_and]
      rw [tbs hE j]; cases Nat.testBit u j <;> cases Nat.testBit E j <;> cases Nat.testBit M j <;> rfl
    have : ncst E u = false := by
      apply ncst_of
      rw [e]
      rcases this with h0 | h0 <;> rw [h0]
      · left; simp [land_eq]
      · right; rw [land_eq, Nat.and_comm]; exact hE
    rw [this] at h; exact absurd h (by decide)
  · rfl

theorem LB_inh (FU GOAL : ℕ) (cols : List ℕ) (E M B : ℕ) (hE : Nat.land E M = E)
    (h : LB FU GOAL cols E B) : LB FU GOAL cols M B := by
  intro gs o hg he
  refine (h gs o hg he).trans (List.countP_mono_left ?_)
  intro p _ hp
  unfold nk at hp ⊢
  simp only [Bool.and_eq_true] at hp ⊢
  exact ⟨ncst_sub E M _ hE hp.1, ncst_sub E M _ hE hp.2⟩

theorem countP_split (E M : ℕ) (hE : Nat.land E M = E) (L : List (ℕ × ℕ)) :
    L.countP (fun p => nk M p && !nk E p) + L.countP (nk E) ≤ L.countP (nk M) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.countP_cons]
    have h : nk E p = true → nk M p = true := by
      unfold nk; simp only [Bool.and_eq_true]
      exact fun hp => ⟨ncst_sub E M _ hE hp.1, ncst_sub E M _ hE hp.2⟩
    cases h1 : nk E p <;> cases h2 : nk M p <;> simp only [h1, h2, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and] at h ⊢ <;> simp at h ⊢ <;> omega

def hmB (M : ℕ) (A0 : List Rec) (x : ℕ) : Bool :=
  Nat.beq x 0 || (Nat.beq x M || A0.any (fun a => Nat.beq x a.1 || Nat.beq x (Nat.xor M a.1)))

theorem hmB_sound (M : ℕ) (A0 : List Rec) (x : ℕ) (h : hmB M A0 x = true) : hm M A0.toFinset x := by
  simp only [hmB, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at h
  rcases h with h | h | ⟨a, ha, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨a, List.mem_toFinset.mpr ha, h⟩)

def datOK (FU GOAL : ℕ) (cols : List ℕ) (Q M PA Tg Tn LIM GD K : ℕ) (EL : List (ℕ × ℕ)) (A0 : List Rec) : Bool :=
  Nat.beq (Nat.land M FU) M &&
  (EL.all (fun e => Nat.beq (Nat.land e.1 M) e.1 && (Nat.ble (K - e.2) 15 && (ncst e.1 Tg && ncst e.1 Tn))) &&
  (Nat.beq (Nat.land PA M) PA && (Nat.beq (Nat.land (Nat.shiftLeft PA Q) M) (Nat.shiftLeft PA Q) &&
  (Nat.beq (sepN Q PA Tg) PA && (Nat.beq (sepN Q PA Tn) PA &&
  (Nat.beq (Nat.land GOAL M) Tg && (Nat.beq Tn (Nat.xor M Tg) && (!(Nat.beq Tg 0) && (!(Nat.beq Tg M) &&
  (Nat.beq LIM (pkL (EL.map (fun e => K - e.2 + 16))) && (Nat.beq GD (pkL (EL.map (fun _ => 16))) &&
  (A0.all (vrB M EL) && cols.all (fun u => hmB M A0 (Nat.land u M))))))))))))))

theorem nbeq {x y : ℕ} (h : (!(Nat.beq x y)) = true) : x ≠ y := by
  intro e; rw [e, Nat.beq_refl] at h; exact absurd h (by decide)

theorem getD_mem {α : Type} (l : List α) (d : α) (i : ℕ) (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem entry (FU GOAL : ℕ) (cols : List ℕ) (Q M PA Tg Tn LIM GD K : ℕ) (EL : List (ℕ × ℕ))
    (A0 : List Rec) (hsub : LBall FU GOAL cols EL)
    (hd : datOK FU GOAL cols Q M PA Tg Tn LIM GD K EL A0 = true) (hnd : A0.Nodup)
    (hs : (startsN Q PA LIM GD K A0).all (fun l => !goN Q M PA Tg Tn LIM GD K l 0) = true) :
    LB FU GOAL cols M (K + 1) := by
  intro gs o hg he
  by_contra hlt
  have hle : (opl FU gs cols).countP (nk M) ≤ K := by omega
  simp only [datOK, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at hd
  obtain ⟨hFU, hEL, hPA1, hPA2, hTg, hTn, hT, hTn', hT0, hTM, hLIM, hGD, hA0, hcols⟩ := hd
  set n := EL.length
  set es : ℕ → ℕ := fun i => (EL.getD i (0, 0)).1
  set B : ℕ → ℕ := fun i => (EL.getD i (0, 0)).2
  have hEi : ∀ i < n, Nat.land (es i) M = es i ∧ K - B i ≤ 15 ∧ ncst (es i) Tg = true ∧ ncst (es i) Tn = true := by
    intro i hi
    have := hEL _ (getD_mem EL (0, 0) i hi)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
  have hes : ∀ i < n, Nat.land (es i) M = es i := fun i hi => (hEi i hi).1
  have hPA : ∀ p, Nat.testBit PA p = true → Nat.testBit M p = true ∧ Nat.testBit M (p + Q) = true := by
    intro p hp
    constructor
    · have := congrArg (fun t => Nat.testBit t p) hPA1
      simp only [land_eq, Nat.testBit_and, hp, Bool.true_and] at this; exact this
    · have := congrArg (fun t => Nat.testBit t (p + Q)) hPA2
      simp only [land_eq, Nat.shiftLeft_eq', Nat.testBit_and] at this
      have e : Nat.testBit (Nat.shiftLeft PA Q) (p + Q) = true := by
        rw [Nat.shiftLeft_eq', Nat.testBit_shiftLeft]; simp [hp]
      rw [Nat.shiftLeft_eq'] at e
      rw [e, Bool.true_and] at this; exact this
  have hv : ∀ w ∈ A0, VR M n es w := fun w hw => vrB_sound M EL w (hA0 w hw)
  have hw : ∀ u ∈ cols, hm M A0.toFinset (Nat.land u M) := fun u hu => hmB_sound M A0 _ (hcols u hu)
  have hsim := simM FU M n es Tg Tn GOAL hFU hes hT hTn' (nbeq hT0) (nbeq hTM)
    (fun i hi => ⟨(hEi i hi).2.2.1, (hEi i hi).2.2.2⟩) o gs hg cols A0.toFinset
    (fun a ha => hv a (List.mem_toFinset.mp ha)) hw he
  have hf : fwd M n (GG Tg Tn n) K A0.toFinset (fun i => K - B i) := by
    refine fwd_le (fwd_mono_κ _ _ _ _ hsim ?_) hle
    intro i hi
    have h1 := countP_split (es i) M (hes i hi) (opl FU gs cols)
    have h2 := LBall_get FU GOAL cols EL hsub i hi gs o hg he
    show _ ≤ K - B i
    have h3 : B i ≤ (opl FU gs cols).countP (nk (es i)) := h2
    omega
  have hLIM' : LIM = pk n (fun i => (K - B i) + 16) := by
    rw [hLIM, pkL_eq, List.length_map]
    apply pk_congr
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    simp only [B]
    rw [List.getD_eq_getElem _ _ hi]
  have hGD' : GD = pk n (fun _ => 16) := by
    rw [hGD, pkL_eq, List.length_map]
    apply pk_congr
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  rw [hLIM', hGD'] at hs
  exact no_fwd Q M PA Tg Tn n K es (fun i => K - B i) hes hPA hTg hTn (fun i hi => (hEi i hi).2.1)
    A0 hnd hv hs hf


open PEqualNP.MetaComplexity

def bin (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

theorem isBin_bin (g : Gate) (h : isBin g = true) : bin g = true := by
  obtain ⟨op, ins⟩ := g
  rcases ins with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩ <;> cases op <;> simp [isBin] at h <;> rfl

theorem opl_le (FU : ℕ) (p : ℕ × ℕ → Bool) : ∀ (gs : List Gate) (w : List ℕ),
    (opl FU gs w).countP p ≤ (gs.filter bin).length
  | [], _ => by simp [opl]
  | g :: gs, w => by
    have ih := opl_le FU p gs (stepN FU w g)
    show ((if isBin g = true then [opv w g] else []) ++ opl FU gs (stepN FU w g)).countP p ≤ _
    rw [List.countP_append, List.filter_cons]
    cases hb : isBin g
    · rw [if_neg (by decide), List.countP_nil, Nat.zero_add]
      split
      · simp only [List.length_cons]; omega
      · exact ih
    · rw [if_pos rfl, if_pos (isBin_bin g hb), List.length_cons]
      have : ([opv w g]).countP p ≤ 1 := by
        rw [List.countP_cons, List.countP_nil]; split <;> simp
      omega

def bk (k : ℕ) (z : ℕ) : Bool := Nat.testBit z k

theorem rd_bit (w : List ℕ) (i k : ℕ) : (w.map (bk k)).getD i false = bk k (rdN w i) := by
  unfold rdN
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [bk]

theorem foldr_and_bit (FU : ℕ) (l : List ℕ) (k : ℕ) (hk : Nat.testBit FU k = true) :
    bk k (l.foldr Nat.land FU) = (l.map (bk k)).all id := by
  induction l with
  | nil => exact hk
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.all_cons, ← ih]
    simp [bk, land_eq]

theorem foldr_or_bit (l : List ℕ) (k : ℕ) : bk k (l.foldr Nat.lor 0) = (l.map (bk k)).any id := by
  induction l with
  | nil => simp [bk]
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.any_cons, ← ih]
    simp [bk, lor_eq]

theorem act_bit (FU : ℕ) (w : List ℕ) (g : Gate) (hg : legal g) (k : ℕ) (hk : Nat.testBit FU k = true) :
    g.op.eval (g.inputs.map fun i => (w.map (bk k)).getD i false) = bk k (actN FU w g) := by
  obtain ⟨op, ins⟩ := g
  obtain ⟨hop, -⟩ := hg
  simp only at hop
  simp only [rd_bit]
  rcases hop with rfl | rfl | rfl
  · simp only [GateOp.eval, actN, foldr_and_bit FU _ k hk, List.map_map]; rfl
  · simp only [GateOp.eval, actN, foldr_or_bit, List.map_map]; rfl
  · simp only [GateOp.eval, actN]
    cases ins with
    | nil => simp [bk, xor_eq, Nat.testBit_xor, hk]
    | cons i t => simp [bk, xor_eq, Nat.testBit_xor, hk]

theorem fold_bit (FU : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (k : ℕ) (hk : Nat.testBit FU k = true) :
    ∀ w : List ℕ, gs.foldl (fun v g => v ++ [g.op.eval (g.inputs.map fun i => v.getD i false)])
      (w.map (bk k)) = (gs.foldl (stepN FU) w).map (bk k) := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    simp only [List.foldl_cons]
    rw [← ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (stepN FU w g)]
    congr 1
    simp only [stepN, List.map_append, List.map_cons, List.map_nil]
    rw [act_bit FU w g (hg g (List.mem_cons_self ..)) k hk]

theorem act_sub (FU : ℕ) (w : List ℕ) (hw : ∀ u ∈ w, Nat.land u FU = u) (g : Gate) :
    Nat.land (actN FU w g) FU = actN FU w g := by
  have hs : ∀ x, Nat.land x FU = x ↔ ∀ j, Nat.testBit x j = true → Nat.testBit FU j = true := by
    intro x; constructor
    · intro h j hj; rw [tbs h j] at hj; simp only [Bool.and_eq_true] at hj; exact hj.2
    · intro h; apply bits_eq; intro j; rw [land_eq, Nat.testBit_and]
      cases e : Nat.testBit x j
      · rfl
      · rw [h j e]; rfl
  have hrd : ∀ i, ∀ j, Nat.testBit (rdN w i) j = true → Nat.testBit FU j = true :=
    fun i => (hs _).mp (rd_sub hw i)
  obtain ⟨op, ins⟩ := g
  cases op with
  | and =>
    show Nat.land ((ins.map (rdN w)).foldr Nat.land FU) FU = (ins.map (rdN w)).foldr Nat.land FU
    rw [hs]
    intro j hj
    induction ins with
    | nil => exact hj
    | cons i t ih =>
      simp only [List.map_cons, List.foldr_cons, land_eq, Nat.testBit_and, Bool.and_eq_true] at hj
      exact ih hj.2
  | or =>
    show Nat.land ((ins.map (rdN w)).foldr Nat.lor 0) FU = (ins.map (rdN w)).foldr Nat.lor 0
    rw [hs]
    intro j hj
    induction ins with
    | nil => simp at hj
    | cons i t ih =>
      simp only [List.map_cons, List.foldr_cons, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hrd i j h
      · exact ih h
  | not =>
    show Nat.land (Nat.xor FU ((ins.map (rdN w)).headD 0)) FU = Nat.xor FU ((ins.map (rdN w)).headD 0)
    rw [hs]
    intro j hj
    simp only [xor_eq, Nat.testBit_xor] at hj
    cases e : Nat.testBit FU j
    · rw [e] at hj
      simp only [Bool.false_bne] at hj
      exfalso
      cases ins with
      | nil => simp at hj
      | cons i t => simp only [List.map_cons, List.headD_cons] at hj; rw [hrd i j hj] at e; exact absurd e (by decide)
    · rfl
  | mod m => show Nat.land 0 FU = 0; simp [land_eq]
  | maj => show Nat.land 0 FU = 0; simp [land_eq]

theorem fold_sub (FU : ℕ) (gs : List Gate) : ∀ w : List ℕ, (∀ u ∈ w, Nat.land u FU = u) →
    ∀ u ∈ gs.foldl (stepN FU) w, Nat.land u FU = u := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact act_sub FU w hw g

def pt (cols : List ℕ) (k : ℕ) : Fin 6 → Bool := fun i => Nat.testBit (cols.getD i.val 0) k

theorem lowerN (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 6 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h6 : cols.length = 6)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU m)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    m ≤ (gs.filter bin).length := by
  have hcs' : ∀ u ∈ cols, Nat.land u FU = u := by
    intro u hu
    have := List.all_eq_true.mp hcs u hu
    exact Nat.eq_of_beq_eq_true this
  have hout : rdN (gs.foldl (stepN FU) cols) o = GOAL := by
    apply bits_eq
    intro k
    by_cases hk : k < Q2
    · have hk' : Nat.testBit FU k = true := by rw [hFU]; simp [hk]
      have e1 : List.ofFn (pt cols k) = cols.map (bk k) := by
        apply List.ext_getElem
        · simp [h6]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getElem_map, pt, bk]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h2)]
          rfl
      have e2 := he (pt cols k)
      rw [e1] at e2
      unfold Circuit.eval Circuit.wires at e2
      simp only at e2
      rw [fold_bit FU gs hg k hk' cols, rd_bit] at e2
      rw [← hs k hk]
      exact e2
    · have hk' : Nat.testBit FU k = false := by rw [hFU]; simp [hk]
      have h1 := rd_sub (fold_sub FU gs cols hcs') o
      rw [← h1, ← hG, land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, hk']
      simp
  have := hroot gs o hg hout
  exact this.trans (opl_le FU _ gs cols)

theorem reduceN (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 6 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h6 : cols.length = 6)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU (m - 1))
    (wit : Circuit) (hw1 : Monotone2 wit) (hw2 : wit.size = m)
    (hw3 : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x)
    (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have hg : ∀ g ∈ gs, legal g := by
    intro g hm
    obtain ⟨h1, h2⟩ := fits g hm
    exact ⟨h1, h2⟩
  by_cases hnot : ∃ g ∈ gs, g.op = GateOp.not
  · obtain ⟨g, hmem, hop⟩ := hnot
    have hlt : (gs.filter bin).length < gs.length :=
      (List.length_filter_lt_length_iff_exists (p := bin)).mpr ⟨g, hmem, by simp [bin, hop]⟩
    have hb := lowerN FU GOAL Q2 (m - 1) cols target hFU h6 hs hcs hG hroot gs o hg computes
    refine ⟨wit, hw1, ?_, hw3⟩
    change gs.length ≤ s at size
    omega
  · refine ⟨⟨gs, o⟩, ?_, size, computes⟩
    intro g hmem
    obtain ⟨hop, hl⟩ := hg g hmem
    refine ⟨?_, hl⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨g, hmem, h⟩ hnot


theorem LB_weak (FU GOAL : ℕ) (cols : List ℕ) (X B B' : ℕ) (hb : B ≤ B') (h : LB FU GOAL cols X B') :
    LB FU GOAL cols X B := fun gs o hg he => hb.trans (h gs o hg he)

theorem fu_bits (Q2 : ℕ) : ∀ k, Nat.testBit (2 ^ Q2 - 1) k = decide (k < Q2) :=
  fun k => Nat.testBit_two_pow_sub_one Q2 k

theorem goN_succ_false (Q M PA Tg Tn LIM GD k : ℕ) (l : List Rec) (ks : ℕ) (h1 : finN Tg Tn l = false)
    (h2 : (kidsN Q M PA LIM GD k l ks).all (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    goN Q M PA Tg Tn LIM GD (k + 1) l ks = false := by
  simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h2
  simp only [goN, h1, Bool.false_or]
  rw [List.any_eq_false]
  intro c hc
  simp [h2 c hc]

theorem downN (Q M PA Tg Tn LIM GD k : ℕ) (X : List (List Rec × ℕ))
    (h1 : X.all (fun c => !finN Tg Tn c.1) = true)
    (h2 : (X.flatMap (fun c => kidsN Q M PA LIM GD k c.1 c.2)).all
      (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    X.all (fun c => !goN Q M PA Tg Tn LIM GD (k + 1) c.1 c.2) = true := by
  rw [List.all_eq_true] at h1 ⊢
  intro c hc
  rw [List.all_flatMap, List.all_eq_true] at h2
  have := goN_succ_false Q M PA Tg Tn LIM GD k c.1 c.2 (by simpa using h1 c hc) (h2 c hc)
  simp [this]

theorem all_step {α : Type} (X : List α) (p : α → Bool) (a c : ℕ)
    (h1 : ((X.drop a).take c).all p = true) (h2 : (X.drop (a + c)).all p = true) :
    (X.drop a).all p = true := by
  rw [← List.take_append_drop c (X.drop a), List.all_append, h1, List.drop_drop, h2]
  rfl

theorem starts_of (Q M PA Tg Tn LIM GD K : ℕ) (A0 : List Rec)
    (h : ((startsN Q PA LIM GD K A0).map (fun l => (l, 0))).all
      (fun c => !goN Q M PA Tg Tn LIM GD K c.1 c.2) = true) :
    (startsN Q PA LIM GD K A0).all (fun l => !goN Q M PA Tg Tn LIM GD K l 0) = true := by
  rw [List.all_map] at h
  exact h

theorem seg1 {α : Type} (X : List α) (p : α → Bool) (j : ℕ) (d : α) (h : p (X.getD j d) = true) :
    ((X.drop j).take 1).all p = true := by
  induction X generalizing j with
  | nil => simp
  | cons x X ih =>
    rcases j with _ | j
    · simpa using h
    · exact ih j (by simpa using h)

theorem split1 (Q M PA Tg Tn LIM GD k : ℕ) (X : List (List Rec × ℕ)) (j : ℕ)
    (h1 : finN Tg Tn (X.getD j ([], 0)).1 = false)
    (h2 : (kidsN Q M PA LIM GD k (X.getD j ([], 0)).1 (X.getD j ([], 0)).2).all
      (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    ((X.drop j).take 1).all (fun c => !goN Q M PA Tg Tn LIM GD (k + 1) c.1 c.2) = true := by
  apply seg1 X _ j ([], 0)
  rw [goN_succ_false Q M PA Tg Tn LIM GD k _ _ h1 h2]
  rfl

def keepF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k n : ℕ) (S : List Rec) (a b z : Rec) (r : List Rec) (c0 cr ks : ℕ) : Bool :=
  (Nat.ble (n + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) c0) PA &&
      (chk LIM GD (ks + (cvr z + cr)) && (frN M z S && g (z :: r) ks)))) ||
  ((Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA a.1) c0)) PA &&
      (chk LIM GD (ks + (cvr z + (cvr a + cr))) && (frN M z S && g (z :: a :: r) ks)))) ||
  ((Nat.ble (n + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1) (Nat.lor (sepN Q PA b.1) c0)) PA &&
      (chk LIM GD (ks + (cvr z + (cvr b + cr))) && (frN M z S && g (z :: b :: r) ks)))) ||
  (Nat.ble (n + 1 + 1 + 1) (k + 1) && (Nat.beq (Nat.lor (sepN Q PA z.1)
      (Nat.lor (sepN Q PA a.1) (Nat.lor (sepN Q PA b.1) c0))) PA &&
      (chk LIM GD (ks + (cvr z + (cvr a + (cvr b + cr)))) && (frN M z S && g (z :: a :: b :: r) ks))))))

def pairF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (a b : Rec) (r : List Rec) (c0 cr ks : ℕ) : Bool :=
  keepF g Q M PA LIM GD k r.length S a b (rAnd a b) r c0 cr ks ||
  (keepF g Q M PA LIM GD k r.length S a b (rOr a b) r c0 cr ks ||
  (keepF g Q M PA LIM GD k r.length S a b (rAn M a b) r c0 cr ks ||
   keepF g Q M PA LIM GD k r.length S a b (rNa M a b) r c0 cr ks))

def pairsF (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (ks : ℕ) :
    List (Rec × Rec × List Rec) → Bool
  | [] => false
  | q :: qs => pairF g Q M PA LIM GD k S q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
      (ks + Nat.lor (cvr q.1) (cvr q.2.1)) || pairsF g Q M PA LIM GD k S ks qs

def goF (Q M PA Tg Tn LIM GD : ℕ) : ℕ → List Rec → ℕ → Bool
  | 0, l, _ => finN Tg Tn l
  | k + 1, l, ks => finN Tg Tn l || pairsF (goF Q M PA Tg Tn LIM GD k) Q M PA LIM GD k l ks (duo l)

theorem cond_any {α : Type} (c : Bool) (x : α) (f : α → Bool) : (cond c [x] ([] : List α)).any f = (c && f x) := by
  cases c <;> simp

theorem keepF_eq (g : List Rec → ℕ → Bool) (Q M PA LIM GD k n : ℕ) (S : List Rec) (a b z : Rec) (r : List Rec)
    (c0 cr ks : ℕ) :
    keepF g Q M PA LIM GD k n S a b z r c0 cr ks =
      (cond (frN M z S) (keepN Q PA LIM GD k n a b z r c0 cr ks) []).any (fun c => g c.1 c.2) := by
  cases hf : frN M z S
  · simp [keepF, hf]
  · simp only [Bool.cond_true, keepN, List.any_append, cond_any, keepF, hf, Bool.true_and, Bool.and_assoc]

theorem pairsF_eq (g : List Rec → ℕ → Bool) (Q M PA LIM GD k : ℕ) (S : List Rec) (ks : ℕ) :
    ∀ D : List (Rec × Rec × List Rec), pairsF g Q M PA LIM GD k S ks D =
      (D.flatMap (fun q => optsN Q M PA LIM GD k S q.1 q.2.1 q.2.2 (coverN Q PA q.2.2) (cntN q.2.2)
        (ks + Nat.lor (cvr q.1) (cvr q.2.1)))).any (fun c => g c.1 c.2) := by
  intro D
  induction D with
  | nil => rfl
  | cons q qs ih =>
    rw [List.flatMap_cons, List.any_append, ← ih]
    simp only [pairsF, pairF, optsN, ops3, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.any_append, keepF_eq]

theorem goF_eq (Q M PA Tg Tn LIM GD : ℕ) (k : ℕ) :
    ∀ l ks, goF Q M PA Tg Tn LIM GD k l ks = goN Q M PA Tg Tn LIM GD k l ks := by
  induction k with
  | zero => intro l ks; rfl
  | succ k ih =>
    intro l ks
    have e : goF Q M PA Tg Tn LIM GD k = goN Q M PA Tg Tn LIM GD k := by funext l ks; exact ih l ks
    simp only [goF, goN, e]
    rw [pairsF_eq]
    rfl

theorem allF {X : List (List Rec × ℕ)} (Q M PA Tg Tn LIM GD k : ℕ)
    (h : X.all (fun c => !goF Q M PA Tg Tn LIM GD k c.1 c.2) = true) :
    X.all (fun c => !goN Q M PA Tg Tn LIM GD k c.1 c.2) = true := by
  simpa [goF_eq] using h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def Q : ℕ := 56

def Q2 : ℕ := 112

def FU : ℕ := 2 ^ Q2 - 1

def GOAL : ℕ := 0xffffffffffffff

def M_1 : ℕ := 0x6060806212204070700070000

def M_69 : ℕ := 0x1328000250c00003b8000000c000

def M_101 : ℕ := 0x311898a000000038381800000000

def M_122 : ℕ := 0x4002d0530000000007f0070

def M_137 : ℕ := 0x40200c5c00000000000e7c

def M_153 : ℕ := 0x4002407b000000000000ff0

def M_161 : ℕ := 0x606080621224447270c873183

def M_162 : ℕ := 0x33088862304c14bb80c073380e00

def M_165 : ℕ := 0x36168846a16a043f1f00470070

def M_168 : ℕ := 0xc0707080f212204070700070000

def M_169 : ℕ := 0x313898a070845838381800780070

def M_177 : ℕ := 0x133810e250c84c03b800f000c00c

def M_182 : ℕ := 0x2c008d002d05303c001f007f0070

def M_189 : ℕ := 0x201098e0200c5c0000d8f0000e7c

def M_191 : ℕ := 0x1328000250c000bbb8000378c000

def M_194 : ℕ := 0x1d2d00005ba0003c3f00007f0000

def M_197 : ℕ := 0x2000ed002407b00000ff00000ff0

def M_198 : ℕ := 0x13ed000252f00003ff000000f000

def M_205 : ℕ := 0x220004270cc5c0000000378ce7c

def M_207 : ℕ := 0x311898a0000000bbb8d8f0000000

def M_208 : ℕ := 0x2404007fa57a000000007f0070

def M_210 : ℕ := 0x3d1b9ba80000003c3f1f00000000

def M_213 : ℕ := 0x401ad07b000000003ff0ff0

def M_214 : ℕ := 0x11db12bc00000003ff00fc000000

def M_216 : ℕ := 0x440240fff00000000000fff

def M_217 : ℕ := 0x2240003dbf00000000003fff000

def M_218 : ℕ := 0x2012fbbc0000000000fffc000000

def M_220 : ℕ := 0xffc9e977b95e95bb80c073380e00

def M_221 : ℕ := 0x36168846a16a447f3f8cc7f1ff

def M_222 : ℕ := 0xccc7671d8f33a34447270c873183

def M_223 : ℕ := 0x333898e270cc5cbbb8d8f378ce7c

def M_224 : ℕ := 0x3d3f9fa87fa57a3c3f1f007f0070

def M_226 : ℕ := 0x13ff12fe52f84f03ff00fc00f00f

def M_227 : ℕ := 0xec00ed01ad07b0fc00ff03ff0ff0

def M_228 : ℕ := 0x2012fffc240fff0000fffc000fff

def M_229 : ℕ := 0xdfed0003dbf000ffff0003fff000

def M_230 : ℕ := 0x2240443ffffff00000003ffffff

def M_231 : ℕ := 0xfddbfbbc000000fffffffc000000

def cols : List ℕ := [0x36168846a16a447f3f8cc7f1ff, 0x333898e270cc5cbbb8d8f378ce7c, 0xc2c06057805a85c3c0e0ff80ff8f, 0xec00ed01ad07b0fc00ff03ff0ff0, 0xdfed0003dbf000ffff0003fff000, 0xfddbfbbc000000fffffffc000000]

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def PA_1 : ℕ := 0x60600060000

def Tg_1 : ℕ := 0x4070700070000

def Tn_1 : ℕ := 0x6060806212200000000000000

def LIM_1 : ℕ := 0

def GD_1 : ℕ := 0

def EL_1 : List (ℕ × ℕ) := []

def A_1 : List Rec := [(0x40004012004000700070000, 0, 0), (0x4000002200004070000070000, 0, 0), (0x2020800000004070700000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1 : datOK FU GOAL cols Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 EL_1 A_1 = true := by
  decide +kernel

theorem n_1 : A_1.Nodup := by
  decide +kernel

def X_1 : List (List Rec × ℕ) := (startsN Q PA_1 LIM_1 GD_1 3 A_1).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1_1 : (X_1.drop 1).all (fun c => !goN Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1_0 : ((X_1.drop 0).take 1).all (fun c => !goN Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 c.1 c.2) = true :=
  allF Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 (by decide +kernel)

theorem R_1_0 : (X_1.drop 0).all (fun c => !goN Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 c.1 c.2) = true :=
  all_step X_1 _ 0 1 C_1_0 R_1_1

theorem s_1 : (startsN Q PA_1 LIM_1 GD_1 3 A_1).all (fun l => !goN Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 l 0) = true :=
  starts_of Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 A_1 R_1_0

theorem e1 : LB FU GOAL cols M_1 4 :=
  entry FU GOAL cols Q M_1 PA_1 Tg_1 Tn_1 LIM_1 GD_1 3 EL_1 A_1 trivial d_1 n_1 s_1

def PA_69 : ℕ := 0x328000000c000

def Tg_69 : ℕ := 0x3b8000000c000

def Tn_69 : ℕ := 0x1328000250c00000000000000000

def LIM_69 : ℕ := 0

def GD_69 : ℕ := 0

def EL_69 : List (ℕ × ℕ) := []

def A_69 : List Rec := [(0x2000004080000038000000c000, 0, 0), (0x20000020040000380000000c000, 0, 0), (0x1108000000000003b80000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_69 : datOK FU GOAL cols Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 EL_69 A_69 = true := by
  decide +kernel

theorem n_69 : A_69.Nodup := by
  decide +kernel

def X_69 : List (List Rec × ℕ) := (startsN Q PA_69 LIM_69 GD_69 3 A_69).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_69_1 : (X_69.drop 1).all (fun c => !goN Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_69_0 : ((X_69.drop 0).take 1).all (fun c => !goN Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 c.1 c.2) = true :=
  allF Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 (by decide +kernel)

theorem R_69_0 : (X_69.drop 0).all (fun c => !goN Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 c.1 c.2) = true :=
  all_step X_69 _ 0 1 C_69_0 R_69_1

theorem s_69 : (startsN Q PA_69 LIM_69 GD_69 3 A_69).all (fun l => !goN Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 l 0) = true :=
  starts_of Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 A_69 R_69_0

theorem e69 : LB FU GOAL cols M_69 4 :=
  entry FU GOAL cols Q M_69 PA_69 Tg_69 Tn_69 LIM_69 GD_69 3 EL_69 A_69 trivial d_69 n_69 s_69

def PA_101 : ℕ := 0x30181800000000

def Tg_101 : ℕ := 0x38381800000000

def Tn_101 : ℕ := 0x311898a000000000000000000000

def LIM_101 : ℕ := 0

def GD_101 : ℕ := 0

def EL_101 : List (ℕ × ℕ) := []

def A_101 : List Rec := [(0x10108000000000381800000000, 0, 0), (0x2000880000000038001800000000, 0, 0), (0x1108000000000038380000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_101 : datOK FU GOAL cols Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 EL_101 A_101 = true := by
  decide +kernel

theorem n_101 : A_101.Nodup := by
  decide +kernel

def X_101 : List (List Rec × ℕ) := (startsN Q PA_101 LIM_101 GD_101 3 A_101).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_101_1 : (X_101.drop 1).all (fun c => !goN Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_101_0 : ((X_101.drop 0).take 1).all (fun c => !goN Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 c.1 c.2) = true :=
  allF Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 (by decide +kernel)

theorem R_101_0 : (X_101.drop 0).all (fun c => !goN Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 c.1 c.2) = true :=
  all_step X_101 _ 0 1 C_101_0 R_101_1

theorem s_101 : (startsN Q PA_101 LIM_101 GD_101 3 A_101).all (fun l => !goN Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 l 0) = true :=
  starts_of Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 A_101 R_101_0

theorem e101 : LB FU GOAL cols M_101 4 :=
  entry FU GOAL cols Q M_101 PA_101 Tg_101 Tn_101 LIM_101 GD_101 3 EL_101 A_101 trivial d_101 n_101 s_101

def PA_122 : ℕ := 0x2d0030

def Tg_122 : ℕ := 0x7f0070

def Tn_122 : ℕ := 0x4002d053000000000000000

def LIM_122 : ℕ := 0

def GD_122 : ℕ := 0

def EL_122 : List (ℕ × ℕ) := []

def A_122 : List Rec := [(0x40004012000000000470070, 0, 0), (0x20041000000000780070, 0, 0), (0x90000000000007f0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_122 : datOK FU GOAL cols Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 EL_122 A_122 = true := by
  decide +kernel

theorem n_122 : A_122.Nodup := by
  decide +kernel

def X_122 : List (List Rec × ℕ) := (startsN Q PA_122 LIM_122 GD_122 3 A_122).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_122_1 : (X_122.drop 1).all (fun c => !goN Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_122_0 : ((X_122.drop 0).take 1).all (fun c => !goN Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 c.1 c.2) = true :=
  allF Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 (by decide +kernel)

theorem R_122_0 : (X_122.drop 0).all (fun c => !goN Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 c.1 c.2) = true :=
  all_step X_122 _ 0 1 C_122_0 R_122_1

theorem s_122 : (startsN Q PA_122 LIM_122 GD_122 3 A_122).all (fun l => !goN Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 l 0) = true :=
  starts_of Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 A_122 R_122_0

theorem e122 : LB FU GOAL cols M_122 4 :=
  entry FU GOAL cols Q M_122 PA_122 Tg_122 Tn_122 LIM_122 GD_122 3 EL_122 A_122 trivial d_122 n_122 s_122

def PA_137 : ℕ := 0xc5c

def Tg_137 : ℕ := 0xe7c

def Tn_137 : ℕ := 0x40200c5c00000000000000

def LIM_137 : ℕ := 0

def GD_137 : ℕ := 0

def EL_137 : List (ℕ × ℕ) := []

def A_137 : List Rec := [(0x480000000000007c, 0, 0), (0x4000080400000000000e0c, 0, 0), (0x20041000000000000e70, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_137 : datOK FU GOAL cols Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 EL_137 A_137 = true := by
  decide +kernel

theorem n_137 : A_137.Nodup := by
  decide +kernel

def X_137 : List (List Rec × ℕ) := (startsN Q PA_137 LIM_137 GD_137 3 A_137).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_137_1 : (X_137.drop 1).all (fun c => !goN Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_137_0 : ((X_137.drop 0).take 1).all (fun c => !goN Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 c.1 c.2) = true :=
  allF Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 (by decide +kernel)

theorem R_137_0 : (X_137.drop 0).all (fun c => !goN Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 c.1 c.2) = true :=
  all_step X_137 _ 0 1 C_137_0 R_137_1

theorem s_137 : (startsN Q PA_137 LIM_137 GD_137 3 A_137).all (fun l => !goN Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 l 0) = true :=
  starts_of Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 A_137 R_137_0

theorem e137 : LB FU GOAL cols M_137 4 :=
  entry FU GOAL cols Q M_137 PA_137 Tg_137 Tn_137 LIM_137 GD_137 3 EL_137 A_137 trivial d_137 n_137 s_137

def PA_153 : ℕ := 0x7b0

def Tg_153 : ℕ := 0xff0

def Tn_153 : ℕ := 0x4002407b000000000000000

def LIM_153 : ℕ := 0

def GD_153 : ℕ := 0

def EL_153 : List (ℕ × ℕ) := []

def A_153 : List Rec := [(0x400040120000000000001f0, 0, 0), (0x20041000000000000e70, 0, 0), (0x28000000000000f80, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_153 : datOK FU GOAL cols Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 EL_153 A_153 = true := by
  decide +kernel

theorem n_153 : A_153.Nodup := by
  decide +kernel

def X_153 : List (List Rec × ℕ) := (startsN Q PA_153 LIM_153 GD_153 3 A_153).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_153_1 : (X_153.drop 1).all (fun c => !goN Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_153_0 : ((X_153.drop 0).take 1).all (fun c => !goN Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 c.1 c.2) = true :=
  allF Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 (by decide +kernel)

theorem R_153_0 : (X_153.drop 0).all (fun c => !goN Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 c.1 c.2) = true :=
  all_step X_153 _ 0 1 C_153_0 R_153_1

theorem s_153 : (startsN Q PA_153 LIM_153 GD_153 3 A_153).all (fun l => !goN Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 l 0) = true :=
  starts_of Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 A_153 R_153_0

theorem e153 : LB FU GOAL cols M_153 4 :=
  entry FU GOAL cols Q M_153 PA_153 Tg_153 Tn_153 LIM_153 GD_153 3 EL_153 A_153 trivial d_153 n_153 s_153

def PA_161 : ℕ := 0x60608062102

def Tg_161 : ℕ := 0x4447270c873183

def Tn_161 : ℕ := 0x6060806212200000000000000

def LIM_161 : ℕ := 0x10

def GD_161 : ℕ := 0x10

def EL_161 : List (ℕ × ℕ) := [(M_1, 4)]

def A_161 : List Rec := [(0x4040200c803183, 1, 0), (0x40004012044002700870180, 0, 0), (0x4000002200044470000873000, 0, 0), (0x202080000004447270c000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_161 : datOK FU GOAL cols Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 EL_161 A_161 = true := by
  decide +kernel

theorem n_161 : A_161.Nodup := by
  decide +kernel

def X_161 : List (List Rec × ℕ) := (startsN Q PA_161 LIM_161 GD_161 4 A_161).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_161_0 : (X_161.drop 0).all (fun c => !goN Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 c.1 c.2) = true := by
  decide +kernel

theorem s_161 : (startsN Q PA_161 LIM_161 GD_161 4 A_161).all (fun l => !goN Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 l 0) = true :=
  starts_of Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 A_161 R_161_0

theorem e161 : LB FU GOAL cols M_161 5 :=
  entry FU GOAL cols Q M_161 PA_161 Tg_161 Tn_161 LIM_161 GD_161 4 EL_161 A_161 ⟨e1, trivial⟩ d_161 n_161 s_161

def PA_162 : ℕ := 0x33008062300c00

def Tg_162 : ℕ := 0xbb80c073380e00

def Tn_162 : ℕ := 0x33088862304c1400000000000000

def LIM_162 : ℕ := 0

def GD_162 : ℕ := 0

def EL_162 : List (ℕ × ℕ) := []

def A_162 : List Rec := [(0x20000420048048380c073000e00, 0, 0), (0x20008800200410b800c003380e00, 0, 0), (0x13080002104000bb800003380000, 0, 0), (0x31088820000000bb80c070000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_162 : datOK FU GOAL cols Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 EL_162 A_162 = true := by
  decide +kernel

theorem n_162 : A_162.Nodup := by
  decide +kernel

def X_162 : List (List Rec × ℕ) := (startsN Q PA_162 LIM_162 GD_162 3 A_162).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_162_1 : (X_162.drop 1).all (fun c => !goN Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_162_0 : ((X_162.drop 0).take 1).all (fun c => !goN Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 c.1 c.2) = true :=
  allF Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 (by decide +kernel)

theorem R_162_0 : (X_162.drop 0).all (fun c => !goN Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 c.1 c.2) = true :=
  all_step X_162 _ 0 1 C_162_0 R_162_1

theorem s_162 : (startsN Q PA_162 LIM_162 GD_162 3 A_162).all (fun l => !goN Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 l 0) = true :=
  starts_of Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 A_162 R_162_0

theorem e162 : LB FU GOAL cols M_162 4 :=
  entry FU GOAL cols Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 3 EL_162 A_162 trivial d_162 n_162 s_162

def PA_165 : ℕ := 0x361600460060

def Tg_165 : ℕ := 0x43f1f00470070

def Tn_165 : ℕ := 0x36168846a16a00000000000000

def LIM_165 : ℕ := 0x10

def GD_165 : ℕ := 0x10

def EL_165 : List (ℕ × ℕ) := [(M_1, 4)]

def A_165 : List Rec := [(0x30108040804800381800400070, 1, 0), (0x40004012004001f00470070, 0, 0), (0x24000042a000043f0000470000, 0, 0), (0x121288000000043f1f00000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_165 : datOK FU GOAL cols Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 EL_165 A_165 = true := by
  decide +kernel

theorem n_165 : A_165.Nodup := by
  decide +kernel

def X_165 : List (List Rec × ℕ) := (startsN Q PA_165 LIM_165 GD_165 4 A_165).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_165_0 : (X_165.drop 0).all (fun c => !goN Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 c.1 c.2) = true := by
  decide +kernel

theorem s_165 : (startsN Q PA_165 LIM_165 GD_165 4 A_165).all (fun l => !goN Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 l 0) = true :=
  starts_of Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 A_165 R_165_0

theorem e165 : LB FU GOAL cols M_165 5 :=
  entry FU GOAL cols Q M_165 PA_165 Tg_165 Tn_165 LIM_165 GD_165 4 EL_165 A_165 ⟨e1, trivial⟩ d_165 n_165 s_165

def PA_168 : ℕ := 0x4070700070000

def Tg_168 : ℕ := 0x4070700070000

def Tn_168 : ℕ := 0xc0707080f212200000000000000

def LIM_168 : ℕ := 0x10

def GD_168 : ℕ := 0x10

def EL_168 : List (ℕ × ℕ) := [(M_1, 4)]

def A_168 : List Rec := [(0x6060806212204070700070000, 0, 1), (0xc0005000d012004000700070000, 0, 0), (0xc0500000b200004070000070000, 0, 0), (0xc03030800000004070700000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_168 : datOK FU GOAL cols Q M_168 PA_168 Tg_168 Tn_168 LIM_168 GD_168 4 EL_168 A_168 = true := by
  decide +kernel

theorem n_168 : A_168.Nodup := by
  decide +kernel

def X_168 : List (List Rec × ℕ) := (startsN Q PA_168 LIM_168 GD_168 4 A_168).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_168_0 : (X_168.drop 0).all (fun c => !goN Q M_168 PA_168 Tg_168 Tn_168 LIM_168 GD_168 4 c.1 c.2) = true := by
  decide +kernel

theorem s_168 : (startsN Q PA_168 LIM_168 GD_168 4 A_168).all (fun l => !goN Q M_168 PA_168 Tg_168 Tn_168 LIM_168 GD_168 4 l 0) = true :=
  starts_of Q M_168 PA_168 Tg_168 Tn_168 LIM_168 GD_168 4 A_168 R_168_0

theorem e168 : LB FU GOAL cols M_168 5 :=
  entry FU GOAL cols Q M_168 PA_168 Tg_168 Tn_168 LIM_168 GD_168 4 EL_168 A_168 ⟨e1, trivial⟩ d_168 n_168 s_168

def PA_169 : ℕ := 0x30381800700050

def Tg_169 : ℕ := 0x38381800780070

def Tn_169 : ℕ := 0x313898a070845800000000000000

def LIM_169 : ℕ := 0x10

def GD_169 : ℕ := 0x10

def EL_169 : List (ℕ × ℕ) := [(M_101, 4)]

def A_169 : List Rec := [(0x30108040804800381800400070, 0, 0), (0x2000880020041038001800780070, 0, 0), (0x1128000050800038380000780000, 0, 0), (0x311898a000000038381800000000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_169 : datOK FU GOAL cols Q M_169 PA_169 Tg_169 Tn_169 LIM_169 GD_169 4 EL_169 A_169 = true := by
  decide +kernel

theorem n_169 : A_169.Nodup := by
  decide +kernel

def X_169 : List (List Rec × ℕ) := (startsN Q PA_169 LIM_169 GD_169 4 A_169).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_169_0 : (X_169.drop 0).all (fun c => !goN Q M_169 PA_169 Tg_169 Tn_169 LIM_169 GD_169 4 c.1 c.2) = true := by
  decide +kernel

theorem s_169 : (startsN Q PA_169 LIM_169 GD_169 4 A_169).all (fun l => !goN Q M_169 PA_169 Tg_169 Tn_169 LIM_169 GD_169 4 l 0) = true :=
  starts_of Q M_169 PA_169 Tg_169 Tn_169 LIM_169 GD_169 4 A_169 R_169_0

theorem e169 : LB FU GOAL cols M_169 5 :=
  entry FU GOAL cols Q M_169 PA_169 Tg_169 Tn_169 LIM_169 GD_169 4 EL_169 A_169 ⟨e101, trivial⟩ d_169 n_169 s_169

def PA_177 : ℕ := 0x33800e000c00c

def Tg_177 : ℕ := 0x3b800f000c00c

def Tn_177 : ℕ := 0x133810e250c84c00000000000000

def LIM_177 : ℕ := 0x10

def GD_177 : ℕ := 0x10

def EL_177 : List (ℕ × ℕ) := [(M_69, 4)]

def A_177 : List Rec := [(0x3010804080480038008000c00c, 0, 0), (0x2000042004804038000f000c00c, 0, 0), (0x1328000250c00003b8000000c000, 0, 1), (0x111810a000000003b800f0000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_177 : datOK FU GOAL cols Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 4 EL_177 A_177 = true := by
  decide +kernel

theorem n_177 : A_177.Nodup := by
  decide +kernel

def X_177 : List (List Rec × ℕ) := (startsN Q PA_177 LIM_177 GD_177 4 A_177).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_177_0 : (X_177.drop 0).all (fun c => !goN Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 4 c.1 c.2) = true := by
  decide +kernel

theorem s_177 : (startsN Q PA_177 LIM_177 GD_177 4 A_177).all (fun l => !goN Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 4 l 0) = true :=
  starts_of Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 4 A_177 R_177_0

theorem e177 : LB FU GOAL cols M_177 5 :=
  entry FU GOAL cols Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 4 EL_177 A_177 ⟨e69, trivial⟩ d_177 n_177 s_177

def PA_182 : ℕ := 0x2c000d002d0030

def Tg_182 : ℕ := 0x3c001f007f0070

def Tn_182 : ℕ := 0x2c008d002d053000000000000000

def LIM_182 : ℕ := 0x10

def GD_182 : ℕ := 0x10

def EL_182 : List (ℕ × ℕ) := [(M_122, 4)]

def A_182 : List Rec := [(0x40004012004001f00470070, 0, 0), (0x2000880020041038001800780070, 0, 0), (0xc0000000900003c0000007f0000, 0, 0), (0x2c0089000000003c001f00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_182 : datOK FU GOAL cols Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 EL_182 A_182 = true := by
  decide +kernel

theorem n_182 : A_182.Nodup := by
  decide +kernel

def X_182 : List (List Rec × ℕ) := (startsN Q PA_182 LIM_182 GD_182 4 A_182).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_182_0 : (X_182.drop 0).all (fun c => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 c.1 c.2) = true := by
  decide +kernel

theorem s_182 : (startsN Q PA_182 LIM_182 GD_182 4 A_182).all (fun l => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 l 0) = true :=
  starts_of Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 A_182 R_182_0

theorem e182 : LB FU GOAL cols M_182 5 :=
  entry FU GOAL cols Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 4 EL_182 A_182 ⟨e122, trivial⟩ d_182 n_182 s_182

def PA_189 : ℕ := 0x98e0000c5c

def Tg_189 : ℕ := 0xd8f0000e7c

def Tn_189 : ℕ := 0x201098e0200c5c00000000000000

def LIM_189 : ℕ := 0x10

def GD_189 : ℕ := 0x10

def EL_189 : List (ℕ × ℕ) := [(M_137, 4)]

def A_189 : List Rec := [(0x1010800000480000188000007c, 0, 0), (0x400008040000c0f0000e0c, 0, 0), (0x200088002004100000d800000e70, 0, 0), (0x201098a00000000000d8f0000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_189 : datOK FU GOAL cols Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 4 EL_189 A_189 = true := by
  decide +kernel

theorem n_189 : A_189.Nodup := by
  decide +kernel

def X_189 : List (List Rec × ℕ) := (startsN Q PA_189 LIM_189 GD_189 4 A_189).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_189_0 : (X_189.drop 0).all (fun c => !goN Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 4 c.1 c.2) = true := by
  decide +kernel

theorem s_189 : (startsN Q PA_189 LIM_189 GD_189 4 A_189).all (fun l => !goN Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 4 l 0) = true :=
  starts_of Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 4 A_189 R_189_0

theorem e189 : LB FU GOAL cols M_189 5 :=
  entry FU GOAL cols Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 4 EL_189 A_189 ⟨e137, trivial⟩ d_189 n_189 s_189

def PA_191 : ℕ := 0x1328000250c000

def Tg_191 : ℕ := 0xbbb8000378c000

def Tn_191 : ℕ := 0x1328000250c00000000000000000

def LIM_191 : ℕ := 0x10

def GD_191 : ℕ := 0x10

def EL_191 : List (ℕ × ℕ) := [(M_69, 4)]

def A_191 : List Rec := [(0x2000004080000038000040c000, 0, 0), (0x20000020040008380000300c000, 0, 0), (0xb8000003780000, 1, 0), (0x11080000000000bbb80000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_191 : datOK FU GOAL cols Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 4 EL_191 A_191 = true := by
  decide +kernel

theorem n_191 : A_191.Nodup := by
  decide +kernel

def X_191 : List (List Rec × ℕ) := (startsN Q PA_191 LIM_191 GD_191 4 A_191).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_191_0 : (X_191.drop 0).all (fun c => !goN Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 4 c.1 c.2) = true := by
  decide +kernel

theorem s_191 : (startsN Q PA_191 LIM_191 GD_191 4 A_191).all (fun l => !goN Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 4 l 0) = true :=
  starts_of Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 4 A_191 R_191_0

theorem e191 : LB FU GOAL cols M_191 5 :=
  entry FU GOAL cols Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 4 EL_191 A_191 ⟨e69, trivial⟩ d_191 n_191 s_191

def PA_194 : ℕ := 0x1c2d00005b0000

def Tg_194 : ℕ := 0x3c3f00007f0000

def Tn_194 : ℕ := 0x1d2d00005ba00000000000000000

def LIM_194 : ℕ := 0

def GD_194 : ℕ := 0

def EL_194 : List (ℕ × ℕ) := []

def A_194 : List Rec := [(0x24000042a000043f0000470000, 0, 0), (0x1128000050800038380000780000, 0, 0), (0xc0000000900003c0000007f0000, 0, 0), (0x1d0900000000003c3f0000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_194 : datOK FU GOAL cols Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 EL_194 A_194 = true := by
  decide +kernel

theorem n_194 : A_194.Nodup := by
  decide +kernel

def X_194 : List (List Rec × ℕ) := (startsN Q PA_194 LIM_194 GD_194 3 A_194).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_194_1 : (X_194.drop 1).all (fun c => !goN Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_194_0 : ((X_194.drop 0).take 1).all (fun c => !goN Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 c.1 c.2) = true :=
  allF Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 (by decide +kernel)

theorem R_194_0 : (X_194.drop 0).all (fun c => !goN Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 c.1 c.2) = true :=
  all_step X_194 _ 0 1 C_194_0 R_194_1

theorem s_194 : (startsN Q PA_194 LIM_194 GD_194 3 A_194).all (fun l => !goN Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 l 0) = true :=
  starts_of Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 A_194 R_194_0

theorem e194 : LB FU GOAL cols M_194 4 :=
  entry FU GOAL cols Q M_194 PA_194 Tg_194 Tn_194 LIM_194 GD_194 3 EL_194 A_194 trivial d_194 n_194 s_194

def PA_197 : ℕ := 0xed000007b0

def Tg_197 : ℕ := 0xff00000ff0

def Tn_197 : ℕ := 0x2000ed002407b000000000000000

def LIM_197 : ℕ := 0x10

def GD_197 : ℕ := 0x10

def EL_197 : List (ℕ × ℕ) := [(M_153, 4)]

def A_197 : List Rec := [(0x40004012000003f000001f0, 0, 0), (0x200088002004100000d800000e70, 0, 0), (0x60000002800000e000000f80, 0, 0), (0x2000e9000000000000ff00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_197 : datOK FU GOAL cols Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 EL_197 A_197 = true := by
  decide +kernel

theorem n_197 : A_197.Nodup := by
  decide +kernel

def X_197 : List (List Rec × ℕ) := (startsN Q PA_197 LIM_197 GD_197 4 A_197).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_197_0 : (X_197.drop 0).all (fun c => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 c.1 c.2) = true := by
  decide +kernel

theorem s_197 : (startsN Q PA_197 LIM_197 GD_197 4 A_197).all (fun l => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 l 0) = true :=
  starts_of Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 A_197 R_197_0

theorem e197 : LB FU GOAL cols M_197 5 :=
  entry FU GOAL cols Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 4 EL_197 A_197 ⟨e153, trivial⟩ d_197 n_197 s_197

def PA_198 : ℕ := 0x3ed000000f000

def Tg_198 : ℕ := 0x3ff000000f000

def Tn_198 : ℕ := 0x13ed000252f00000000000000000

def LIM_198 : ℕ := 0x10

def GD_198 : ℕ := 0x10

def EL_198 : List (ℕ × ℕ) := [(M_69, 4)]

def A_198 : List Rec := [(0x24000042a000007f000000f000, 0, 0), (0x1328000250c00003b8000000c000, 0, 1), (0x2c0000200500003c0000000f000, 0, 0), (0x11c9000000000003ff0000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_198 : datOK FU GOAL cols Q M_198 PA_198 Tg_198 Tn_198 LIM_198 GD_198 4 EL_198 A_198 = true := by
  decide +kernel

theorem n_198 : A_198.Nodup := by
  decide +kernel

def X_198 : List (List Rec × ℕ) := (startsN Q PA_198 LIM_198 GD_198 4 A_198).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_198_0 : (X_198.drop 0).all (fun c => !goN Q M_198 PA_198 Tg_198 Tn_198 LIM_198 GD_198 4 c.1 c.2) = true := by
  decide +kernel

theorem s_198 : (startsN Q PA_198 LIM_198 GD_198 4 A_198).all (fun l => !goN Q M_198 PA_198 Tg_198 Tn_198 LIM_198 GD_198 4 l 0) = true :=
  starts_of Q M_198 PA_198 Tg_198 Tn_198 LIM_198 GD_198 4 A_198 R_198_0

theorem e198 : LB FU GOAL cols M_198 5 :=
  entry FU GOAL cols Q M_198 PA_198 Tg_198 Tn_198 LIM_198 GD_198 4 EL_198 A_198 ⟨e69, trivial⟩ d_198 n_198 s_198

def PA_205 : ℕ := 0x270cc5c

def Tg_205 : ℕ := 0x378ce7c

def Tn_205 : ℕ := 0x220004270cc5c00000000000000

def LIM_205 : ℕ := 0x10

def GD_205 : ℕ := 0x10

def EL_205 : List (ℕ × ℕ) := [(M_137, 4)]

def A_205 : List Rec := [(0x2000004080480000000040c07c, 0, 0), (0x20000420048040000000300ce0c, 0, 0), (0x20041000000003780e70, 0, 0), (0x220000250c0000000000378c000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_205 : datOK FU GOAL cols Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 EL_205 A_205 = true := by
  decide +kernel

theorem n_205 : A_205.Nodup := by
  decide +kernel

def X_205 : List (List Rec × ℕ) := (startsN Q PA_205 LIM_205 GD_205 4 A_205).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_205_0 : (X_205.drop 0).all (fun c => !goN Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 c.1 c.2) = true := by
  decide +kernel

theorem s_205 : (startsN Q PA_205 LIM_205 GD_205 4 A_205).all (fun l => !goN Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 l 0) = true :=
  starts_of Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 A_205 R_205_0

theorem e205 : LB FU GOAL cols M_205 5 :=
  entry FU GOAL cols Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 EL_205 A_205 ⟨e137, trivial⟩ d_205 n_205 s_205

def PA_207 : ℕ := 0x311898a0000000

def Tg_207 : ℕ := 0xbbb8d8f0000000

def Tn_207 : ℕ := 0x311898a000000000000000000000

def LIM_207 : ℕ := 0x10

def GD_207 : ℕ := 0x10

def EL_207 : List (ℕ × ℕ) := [(M_101, 4)]

def A_207 : List Rec := [(0x10108000000000381880000000, 0, 0), (0x8380c0f0000000, 1, 0), (0x20008800000000b800d800000000, 0, 0), (0x11080000000000bbb80000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_207 : datOK FU GOAL cols Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 EL_207 A_207 = true := by
  decide +kernel

theorem n_207 : A_207.Nodup := by
  decide +kernel

def X_207 : List (List Rec × ℕ) := (startsN Q PA_207 LIM_207 GD_207 4 A_207).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_207_0 : (X_207.drop 0).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 c.1 c.2) = true := by
  decide +kernel

theorem s_207 : (startsN Q PA_207 LIM_207 GD_207 4 A_207).all (fun l => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 l 0) = true :=
  starts_of Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 A_207 R_207_0

theorem e207 : LB FU GOAL cols M_207 5 :=
  entry FU GOAL cols Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 EL_207 A_207 ⟨e101, trivial⟩ d_207 n_207 s_207

def PA_208 : ℕ := 0x7f0070

def Tg_208 : ℕ := 0x7f0070

def Tn_208 : ℕ := 0x2404007fa57a00000000000000

def LIM_208 : ℕ := 0x10

def GD_208 : ℕ := 0x10

def EL_208 : List (ℕ × ℕ) := [(M_122, 4)]

def A_208 : List Rec := [(0x24040046a16a00000000470070, 0, 0), (0x20000070845800000000780070, 0, 0), (0x4002d0530000000007f0070, 0, 1), (0x2400005ba000000000007f0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_208 : datOK FU GOAL cols Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 4 EL_208 A_208 = true := by
  decide +kernel

theorem n_208 : A_208.Nodup := by
  decide +kernel

def X_208 : List (List Rec × ℕ) := (startsN Q PA_208 LIM_208 GD_208 4 A_208).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_208_0 : (X_208.drop 0).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 4 c.1 c.2) = true := by
  decide +kernel

theorem s_208 : (startsN Q PA_208 LIM_208 GD_208 4 A_208).all (fun l => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 4 l 0) = true :=
  starts_of Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 4 A_208 R_208_0

theorem e208 : LB FU GOAL cols M_208 5 :=
  entry FU GOAL cols Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 4 EL_208 A_208 ⟨e122, trivial⟩ d_208 n_208 s_208

def PA_210 : ℕ := 0x3c1b1b00000000

def Tg_210 : ℕ := 0x3c3f1f00000000

def Tn_210 : ℕ := 0x3d1b9ba800000000000000000000

def LIM_210 : ℕ := 0x10

def GD_210 : ℕ := 0x10

def EL_210 : List (ℕ × ℕ) := [(M_101, 4)]

def A_210 : List Rec := [(0x121288000000043f1f00000000, 0, 0), (0x311898a000000038381800000000, 0, 1), (0x2c0089000000003c001f00000000, 0, 0), (0x1d0900000000003c3f0000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_210 : datOK FU GOAL cols Q M_210 PA_210 Tg_210 Tn_210 LIM_210 GD_210 4 EL_210 A_210 = true := by
  decide +kernel

theorem n_210 : A_210.Nodup := by
  decide +kernel

def X_210 : List (List Rec × ℕ) := (startsN Q PA_210 LIM_210 GD_210 4 A_210).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_210_0 : (X_210.drop 0).all (fun c => !goN Q M_210 PA_210 Tg_210 Tn_210 LIM_210 GD_210 4 c.1 c.2) = true := by
  decide +kernel

theorem s_210 : (startsN Q PA_210 LIM_210 GD_210 4 A_210).all (fun l => !goN Q M_210 PA_210 Tg_210 Tn_210 LIM_210 GD_210 4 l 0) = true :=
  starts_of Q M_210 PA_210 Tg_210 Tn_210 LIM_210 GD_210 4 A_210 R_210_0

theorem e210 : LB FU GOAL cols M_210 5 :=
  entry FU GOAL cols Q M_210 PA_210 Tg_210 Tn_210 LIM_210 GD_210 4 EL_210 A_210 ⟨e101, trivial⟩ d_210 n_210 s_210

def PA_213 : ℕ := 0x1ad07b0

def Tg_213 : ℕ := 0x3ff0ff0

def Tn_213 : ℕ := 0x401ad07b000000000000000

def LIM_213 : ℕ := 0x10

def GD_213 : ℕ := 0x10

def EL_213 : List (ℕ × ℕ) := [(M_122, 4)]

def A_213 : List Rec := [(0x40004012000000000c701f0, 0, 0), (0x20041000000003780e70, 0, 0), (0x180028000000003800f80, 1, 0), (0x189000000000003ff0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_213 : datOK FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 EL_213 A_213 = true := by
  decide +kernel

theorem n_213 : A_213.Nodup := by
  decide +kernel

def X_213 : List (List Rec × ℕ) := (startsN Q PA_213 LIM_213 GD_213 4 A_213).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_213_0 : (X_213.drop 0).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 c.1 c.2) = true := by
  decide +kernel

theorem s_213 : (startsN Q PA_213 LIM_213 GD_213 4 A_213).all (fun l => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 l 0) = true :=
  starts_of Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 A_213 R_213_0

theorem e213 : LB FU GOAL cols M_213 5 :=
  entry FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 EL_213 A_213 ⟨e122, trivial⟩ d_213 n_213 s_213

def PA_214 : ℕ := 0x1db00bc000000

def Tg_214 : ℕ := 0x3ff00fc000000

def Tn_214 : ℕ := 0x11db12bc00000000000000000000

def LIM_214 : ℕ := 0

def GD_214 : ℕ := 0

def EL_214 : List (ℕ × ℕ) := []

def A_214 : List Rec := [(0x121288000000007f008c000000, 0, 0), (0x111810a000000003b800f0000000, 0, 0), (0xc0001400000003c000fc000000, 0, 0), (0x11c9000000000003ff0000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_214 : datOK FU GOAL cols Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 EL_214 A_214 = true := by
  decide +kernel

theorem n_214 : A_214.Nodup := by
  decide +kernel

def X_214 : List (List Rec × ℕ) := (startsN Q PA_214 LIM_214 GD_214 3 A_214).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_214_1 : (X_214.drop 1).all (fun c => !goN Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_214_0 : ((X_214.drop 0).take 1).all (fun c => !goN Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 c.1 c.2) = true :=
  allF Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 (by decide +kernel)

theorem R_214_0 : (X_214.drop 0).all (fun c => !goN Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 c.1 c.2) = true :=
  all_step X_214 _ 0 1 C_214_0 R_214_1

theorem s_214 : (startsN Q PA_214 LIM_214 GD_214 3 A_214).all (fun l => !goN Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 l 0) = true :=
  starts_of Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 A_214 R_214_0

theorem e214 : LB FU GOAL cols M_214 4 :=
  entry FU GOAL cols Q M_214 PA_214 Tg_214 Tn_214 LIM_214 GD_214 3 EL_214 A_214 trivial d_214 n_214 s_214

def PA_216 : ℕ := 0xfff

def Tg_216 : ℕ := 0xfff

def Tn_216 : ℕ := 0x440240fff00000000000000

def LIM_216 : ℕ := 0x10

def GD_216 : ℕ := 0x10

def EL_216 : List (ℕ × ℕ) := [(M_137, 4)]

def A_216 : List Rec := [(0x40004016a000000000001ff, 0, 0), (0x40200c5c00000000000e7c, 0, 1), (0x40000a8500000000000f8f, 0, 0), (0x4002407b000000000000ff0, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_216 : datOK FU GOAL cols Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 4 EL_216 A_216 = true := by
  decide +kernel

theorem n_216 : A_216.Nodup := by
  decide +kernel

def X_216 : List (List Rec × ℕ) := (startsN Q PA_216 LIM_216 GD_216 4 A_216).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_216_0 : (X_216.drop 0).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 4 c.1 c.2) = true := by
  decide +kernel

theorem s_216 : (startsN Q PA_216 LIM_216 GD_216 4 A_216).all (fun l => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 4 l 0) = true :=
  starts_of Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 4 A_216 R_216_0

theorem e216 : LB FU GOAL cols M_216 5 :=
  entry FU GOAL cols Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 4 EL_216 A_216 ⟨e137, trivial⟩ d_216 n_216 s_216

def PA_217 : ℕ := 0x3dbf000

def Tg_217 : ℕ := 0x3fff000

def Tn_217 : ℕ := 0x2240003dbf00000000000000000

def LIM_217 : ℕ := 0

def GD_217 : ℕ := 0

def EL_217 : List (ℕ × ℕ) := []

def A_217 : List Rec := [(0x24000042a00000000000c7f000, 0, 0), (0x220000250c0000000000378c000, 0, 0), (0x20000038050000000000380f000, 0, 0), (0x189000000000003ff0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_217 : datOK FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 EL_217 A_217 = true := by
  decide +kernel

theorem n_217 : A_217.Nodup := by
  decide +kernel

def X_217 : List (List Rec × ℕ) := (startsN Q PA_217 LIM_217 GD_217 3 A_217).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_217_1 : (X_217.drop 1).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_217_0 : ((X_217.drop 0).take 1).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 c.1 c.2) = true :=
  allF Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 (by decide +kernel)

theorem R_217_0 : (X_217.drop 0).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 c.1 c.2) = true :=
  all_step X_217 _ 0 1 C_217_0 R_217_1

theorem s_217 : (startsN Q PA_217 LIM_217 GD_217 3 A_217).all (fun l => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 l 0) = true :=
  starts_of Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 A_217 R_217_0

theorem e217 : LB FU GOAL cols M_217 4 :=
  entry FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 3 EL_217 A_217 trivial d_217 n_217 s_217

def PA_218 : ℕ := 0xfbbc000000

def Tg_218 : ℕ := 0xfffc000000

def Tn_218 : ℕ := 0x2012fbbc00000000000000000000

def LIM_218 : ℕ := 0

def GD_218 : ℕ := 0

def EL_218 : List (ℕ × ℕ) := []

def A_218 : List Rec := [(0x12128800000000003f8c000000, 0, 0), (0x201098a00000000000d8f0000000, 0, 0), (0x60140000000000e0fc000000, 0, 0), (0x2000e9000000000000ff00000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_218 : datOK FU GOAL cols Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 EL_218 A_218 = true := by
  decide +kernel

theorem n_218 : A_218.Nodup := by
  decide +kernel

def X_218 : List (List Rec × ℕ) := (startsN Q PA_218 LIM_218 GD_218 3 A_218).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_218_1 : (X_218.drop 1).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_218_0 : ((X_218.drop 0).take 1).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 c.1 c.2) = true :=
  allF Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 (by decide +kernel)

theorem R_218_0 : (X_218.drop 0).all (fun c => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 c.1 c.2) = true :=
  all_step X_218 _ 0 1 C_218_0 R_218_1

theorem s_218 : (startsN Q PA_218 LIM_218 GD_218 3 A_218).all (fun l => !goN Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 l 0) = true :=
  starts_of Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 A_218 R_218_0

theorem e218 : LB FU GOAL cols M_218 4 :=
  entry FU GOAL cols Q M_218 PA_218 Tg_218 Tn_218 LIM_218 GD_218 3 EL_218 A_218 trivial d_218 n_218 s_218

def PA_220 : ℕ := 0xbb80c073380e00

def Tg_220 : ℕ := 0xbb80c073380e00

def Tn_220 : ℕ := 0xffc9e977b95e9500000000000000

def LIM_220 : ℕ := 0x10

def GD_220 : ℕ := 0x10

def EL_220 : List (ℕ × ℕ) := [(M_162, 4)]

def A_220 : List Rec := [(0x33088862304c14bb80c073380e00, 0, 1), (0xc2c06057805a858380c073000e00, 0, 0), (0xec00e901a90690b800c003380e00, 0, 0), (0xdfc90003995000bb800003380000, 0, 0), (0xfdc9e934000000bb80c070000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_220 : datOK FU GOAL cols Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 4 EL_220 A_220 = true := by
  decide +kernel

theorem n_220 : A_220.Nodup := by
  decide +kernel

def X_220 : List (List Rec × ℕ) := (startsN Q PA_220 LIM_220 GD_220 4 A_220).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_220_0 : (X_220.drop 0).all (fun c => !goN Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 4 c.1 c.2) = true := by
  decide +kernel

theorem s_220 : (startsN Q PA_220 LIM_220 GD_220 4 A_220).all (fun l => !goN Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 4 l 0) = true :=
  starts_of Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 4 A_220 R_220_0

theorem e220 : LB FU GOAL cols M_220 5 :=
  entry FU GOAL cols Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 4 EL_220 A_220 ⟨e162, trivial⟩ d_220 n_220 s_220

def PA_221 : ℕ := 0x36168846a16a

def Tg_221 : ℕ := 0x447f3f8cc7f1ff

def Tn_221 : ℕ := 0x36168846a16a00000000000000

def LIM_221 : ℕ := 0x10

def GD_221 : ℕ := 0x10

def EL_221 : List (ℕ × ℕ) := [(M_165, 5)]

def A_221 : List Rec := [(0x3010804080480038188040c07c, 0, 0), (0x4040208c80f18f, 1, 0), (0x40004012044003f00c701f0, 0, 0), (0x24000042a000447f0000c7f000, 0, 0), (0x121288000000447f3f8c000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_221 : datOK FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 5 EL_221 A_221 = true := by
  decide +kernel

theorem n_221 : A_221.Nodup := by
  decide +kernel

def X_221 : List (List Rec × ℕ) := (startsN Q PA_221 LIM_221 GD_221 5 A_221).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0 : (X_221.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 5 c.1 c.2) = true := by
  decide +kernel

theorem s_221 : (startsN Q PA_221 LIM_221 GD_221 5 A_221).all (fun l => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 5 l 0) = true :=
  starts_of Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 5 A_221 R_221_0

theorem e221 : LB FU GOAL cols M_221 6 :=
  entry FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 5 EL_221 A_221 ⟨e165, trivial⟩ d_221 n_221 s_221

def PA_222 : ℕ := 0x4447270c873183

def Tg_222 : ℕ := 0x4447270c873183

def Tn_222 : ℕ := 0xccc7671d8f33a300000000000000

def LIM_222 : ℕ := 0x10

def GD_222 : ℕ := 0x10

def EL_222 : List (ℕ × ℕ) := [(M_168, 5)]

def A_222 : List Rec := [(0x606080621224447270c873183, 0, 0), (0xc0c060158012814040200c803183, 1, 0), (0xcc0065018d03a044002700870180, 0, 0), (0xccc500018b300044470000873000, 0, 0), (0xccc3631c0000004447270c000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_222 : datOK FU GOAL cols Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 EL_222 A_222 = true := by
  decide +kernel

theorem n_222 : A_222.Nodup := by
  decide +kernel

def X_222 : List (List Rec × ℕ) := (startsN Q PA_222 LIM_222 GD_222 5 A_222).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_222_0 : (X_222.drop 0).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true := by
  decide +kernel

theorem s_222 : (startsN Q PA_222 LIM_222 GD_222 5 A_222).all (fun l => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 l 0) = true :=
  starts_of Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 A_222 R_222_0

theorem e222 : LB FU GOAL cols M_222 6 :=
  entry FU GOAL cols Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 EL_222 A_222 ⟨e168, trivial⟩ d_222 n_222 s_222

def PA_223 : ℕ := 0x333898e270cc5c

def Tg_223 : ℕ := 0xbbb8d8f378ce7c

def Tn_223 : ℕ := 0x333898e270cc5c00000000000000

def LIM_223 : ℕ := 0x2739ce5294a52

def GD_223 : ℕ := 0x2108421084210

def EL_223 : List (ℕ × ℕ) := [(M_207, 5), (M_205, 5), (M_191, 5), (M_189, 5), (M_177, 5), (M_169, 5), (M_162, 4), (M_69, 4), (M_101, 4), (M_137, 4)]

def A_223 : List Rec := [(0x3010804080480038188040c07c, 0x40000000, 0), (0x20000420048048380c0f300ce0c, 0x10002000000, 0), (0x20008800200410b800d803780e70, 0x800100000, 0), (0x1328000250c000bbb8000378c000, 0x200000008000, 0x800000400), (0x311898a0000000bbb8d8f0000000, 0x200000000020, 0x10000000001)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_223 : datOK FU GOAL cols Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 EL_223 A_223 = true := by
  decide +kernel

theorem n_223 : A_223.Nodup := by
  decide +kernel

def X_223 : List (List Rec × ℕ) := (startsN Q PA_223 LIM_223 GD_223 7 A_223).map (fun l => (l, 0))

def X_223_0 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223.getD 0 ([], 0)).1 (X_223.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_2 : (X_223_0.drop 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_1 : ((X_223_0.drop 4).take 5).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_1 : (X_223_0.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0 _ 4 5 C_223_0_1 R_223_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0 : ((X_223_0.drop 0).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0 : (X_223_0.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0 _ 0 4 C_223_0_0 R_223_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_1 : (X_223.drop 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0 : finN Tg_223 Tn_223 (X_223.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0 : ((X_223.drop 0).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223 0 F_223_0 R_223_0_0

theorem R_223_0 : (X_223.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223 _ 0 1 C_223_0 R_223_1

theorem s_223 : (startsN Q PA_223 LIM_223 GD_223 7 A_223).all (fun l => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 l 0) = true :=
  starts_of Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 A_223 R_223_0

theorem e223 : LB FU GOAL cols M_223 8 :=
  entry FU GOAL cols Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 EL_223 A_223 ⟨e207, e205, e191, e189, e177, e169, e162, e69, e101, e137, trivial⟩ d_223 n_223 s_223

def PA_224 : ℕ := 0x3c3f1f007f0070

def Tg_224 : ℕ := 0x3c3f1f007f0070

def Tn_224 : ℕ := 0x3d3f9fa87fa57a00000000000000

def LIM_224 : ℕ := 0x2739ce5294a52

def GD_224 : ℕ := 0x2108421084210

def EL_224 : List (ℕ × ℕ) := [(M_210, 5), (M_208, 5), (M_182, 5), (M_165, 5), (M_169, 5), (M_168, 5), (M_1, 4), (M_101, 4), (M_122, 4), (M_194, 4)]

def A_224 : List Rec := [(0x36168846a16a043f1f00470070, 0, 0x40008000), (0x313898a070845838381800780070, 0x42000000, 0x800100000), (0x2c008d002d05303c001f007f0070, 0, 0x10000000400), (0x1d2d00005ba0003c3f00007f0000, 0, 0x200000000000), (0x3d1b9ba80000003c3f1f00000000, 0x10000000020, 0x800000001)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_224 : datOK FU GOAL cols Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 EL_224 A_224 = true := by
  decide +kernel

theorem n_224 : A_224.Nodup := by
  decide +kernel

def X_224 : List (List Rec × ℕ) := (startsN Q PA_224 LIM_224 GD_224 7 A_224).map (fun l => (l, 0))

def X_224_0 : List (List Rec × ℕ) := kidsN Q M_224 PA_224 LIM_224 GD_224 6 (X_224.getD 0 ([], 0)).1 (X_224.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_224_0_2 : (X_224_0.drop 9).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_224_0_1 : ((X_224_0.drop 6).take 3).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 c.1 c.2) = true :=
  allF Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 (by decide +kernel)

theorem R_224_0_1 : (X_224_0.drop 6).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 c.1 c.2) = true :=
  all_step X_224_0 _ 6 3 C_224_0_1 R_224_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_224_0_0 : ((X_224_0.drop 0).take 6).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 c.1 c.2) = true :=
  allF Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 (by decide +kernel)

theorem R_224_0_0 : (X_224_0.drop 0).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 c.1 c.2) = true :=
  all_step X_224_0 _ 0 6 C_224_0_0 R_224_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_224_1 : (X_224.drop 1).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_224_0 : finN Tg_224 Tn_224 (X_224.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_224_0 : ((X_224.drop 0).take 1).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 c.1 c.2) = true :=
  split1 Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 6 X_224 0 F_224_0 R_224_0_0

theorem R_224_0 : (X_224.drop 0).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 c.1 c.2) = true :=
  all_step X_224 _ 0 1 C_224_0 R_224_1

theorem s_224 : (startsN Q PA_224 LIM_224 GD_224 7 A_224).all (fun l => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 l 0) = true :=
  starts_of Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 A_224 R_224_0

theorem e224 : LB FU GOAL cols M_224 8 :=
  entry FU GOAL cols Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 7 EL_224 A_224 ⟨e210, e208, e182, e165, e169, e168, e1, e101, e122, e194, trivial⟩ d_224 n_224 s_224

def PA_226 : ℕ := 0x3ff00fc00f00f

def Tg_226 : ℕ := 0x3ff00fc00f00f

def Tn_226 : ℕ := 0x13ff12fe52f84f00000000000000

def LIM_226 : ℕ := 0x10

def GD_226 : ℕ := 0x10

def EL_226 : List (ℕ × ℕ) := [(M_198, 5)]

def A_226 : List Rec := [(0x36128842a04a007f008c00f00f, 0, 0), (0x133810e250c84c03b800f000c00c, 0, 0), (0x2c0005600580503c000fc00f00f, 0, 0), (0x13ed000252f00003ff000000f000, 0, 1), (0x11db12bc00000003ff00fc000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_226 : datOK FU GOAL cols Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 5 EL_226 A_226 = true := by
  decide +kernel

theorem n_226 : A_226.Nodup := by
  decide +kernel

def X_226 : List (List Rec × ℕ) := (startsN Q PA_226 LIM_226 GD_226 5 A_226).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_226_0 : (X_226.drop 0).all (fun c => !goN Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 5 c.1 c.2) = true := by
  decide +kernel

theorem s_226 : (startsN Q PA_226 LIM_226 GD_226 5 A_226).all (fun l => !goN Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 5 l 0) = true :=
  starts_of Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 5 A_226 R_226_0

theorem e226 : LB FU GOAL cols M_226 6 :=
  entry FU GOAL cols Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 5 EL_226 A_226 ⟨e198, trivial⟩ d_226 n_226 s_226

def PA_227 : ℕ := 0xec00ed01ad07b0

def Tg_227 : ℕ := 0xfc00ff03ff0ff0

def Tn_227 : ℕ := 0xec00ed01ad07b000000000000000

def LIM_227 : ℕ := 0x10

def GD_227 : ℕ := 0x10

def EL_227 : List (ℕ × ℕ) := [(M_213, 5)]

def A_227 : List Rec := [(0x40004012044003f00c701f0, 0, 0), (0x20008800200410b800d803780e70, 0, 0), (0xc0006001800280c000e003800f80, 0, 0), (0xcc000001890000fc000003ff0000, 0, 0), (0xec00e900000000fc00ff00000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_227 : datOK FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 5 EL_227 A_227 = true := by
  decide +kernel

theorem n_227 : A_227.Nodup := by
  decide +kernel

def X_227 : List (List Rec × ℕ) := (startsN Q PA_227 LIM_227 GD_227 5 A_227).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_227_0 : (X_227.drop 0).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 5 c.1 c.2) = true := by
  decide +kernel

theorem s_227 : (startsN Q PA_227 LIM_227 GD_227 5 A_227).all (fun l => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 5 l 0) = true :=
  starts_of Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 5 A_227 R_227_0

theorem e227 : LB FU GOAL cols M_227 6 :=
  entry FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 5 EL_227 A_227 ⟨e213, trivial⟩ d_227 n_227 s_227

def PA_228 : ℕ := 0xfffc000fff

def Tg_228 : ℕ := 0xfffc000fff

def Tn_228 : ℕ := 0x2012fffc240fff00000000000000

def LIM_228 : ℕ := 0x2739ca52

def GD_228 : ℕ := 0x21084210

def EL_228 : List (ℕ × ℕ) := [(M_216, 5), (M_197, 5), (M_189, 5), (M_218, 4), (M_137, 4), (M_153, 4)]

def A_228 : List Rec := [(0x12168804016a00003f8c0001ff, 0, 0), (0x201098e0200c5c0000d8f0000e7c, 0, 0x100400), (0x6054000a850000e0fc000f8f, 0, 0), (0x2000ed002407b00000ff00000ff0, 0, 0x2000020), (0x2012fbbc0000000000fffc000000, 0x2100001, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_228 : datOK FU GOAL cols Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 EL_228 A_228 = true := by
  decide +kernel

theorem n_228 : A_228.Nodup := by
  decide +kernel

def X_228 : List (List Rec × ℕ) := (startsN Q PA_228 LIM_228 GD_228 7 A_228).map (fun l => (l, 0))

def X_228_0 : List (List Rec × ℕ) := kidsN Q M_228 PA_228 LIM_228 GD_228 6 (X_228.getD 0 ([], 0)).1 (X_228.getD 0 ([], 0)).2

def X_228_0_2 : List (List Rec × ℕ) := kidsN Q M_228 PA_228 LIM_228 GD_228 5 (X_228_0.getD 2 ([], 0)).1 (X_228_0.getD 2 ([], 0)).2

def X_228_0_3 : List (List Rec × ℕ) := kidsN Q M_228 PA_228 LIM_228 GD_228 5 (X_228_0.getD 3 ([], 0)).1 (X_228_0.getD 3 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_228_0_3_2 : (X_228_0_3.drop 27).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_3_1 : ((X_228_0_3.drop 20).take 7).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 (by decide +kernel)

theorem R_228_0_3_1 : (X_228_0_3.drop 20).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  all_step X_228_0_3 _ 20 7 C_228_0_3_1 R_228_0_3_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_3_0 : ((X_228_0_3.drop 0).take 20).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 (by decide +kernel)

theorem R_228_0_3_0 : (X_228_0_3.drop 0).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  all_step X_228_0_3 _ 0 20 C_228_0_3_0 R_228_0_3_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_228_0_2_2 : (X_228_0_2.drop 31).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_2_1 : ((X_228_0_2.drop 22).take 9).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 (by decide +kernel)

theorem R_228_0_2_1 : (X_228_0_2.drop 22).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  all_step X_228_0_2 _ 22 9 C_228_0_2_1 R_228_0_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_2_0 : ((X_228_0_2.drop 0).take 22).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 (by decide +kernel)

theorem R_228_0_2_0 : (X_228_0_2.drop 0).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true :=
  all_step X_228_0_2 _ 0 22 C_228_0_2_0 R_228_0_2_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_228_0_13 : (X_228_0.drop 17).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_12 : ((X_228_0.drop 14).take 3).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_12 : (X_228_0.drop 14).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 14 3 C_228_0_12 R_228_0_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_11 : ((X_228_0.drop 13).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_11 : (X_228_0.drop 13).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 13 1 C_228_0_11 R_228_0_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_10 : ((X_228_0.drop 12).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_10 : (X_228_0.drop 12).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 12 1 C_228_0_10 R_228_0_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_9 : ((X_228_0.drop 11).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_9 : (X_228_0.drop 11).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 11 1 C_228_0_9 R_228_0_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_8 : ((X_228_0.drop 10).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_8 : (X_228_0.drop 10).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 10 1 C_228_0_8 R_228_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_7 : ((X_228_0.drop 7).take 3).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_7 : (X_228_0.drop 7).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 7 3 C_228_0_7 R_228_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_6 : ((X_228_0.drop 6).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_6 : (X_228_0.drop 6).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 6 1 C_228_0_6 R_228_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_5 : ((X_228_0.drop 5).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_5 : (X_228_0.drop 5).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 5 1 C_228_0_5 R_228_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_4 : ((X_228_0.drop 4).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_4 : (X_228_0.drop 4).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 4 1 C_228_0_4 R_228_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_228_0_3 : finN Tg_228 Tn_228 (X_228_0.getD 3 ([], 0)).1 = false := by
  decide +kernel

theorem C_228_0_3 : ((X_228_0.drop 3).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  split1 Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 X_228_0 3 F_228_0_3 R_228_0_3_0

theorem R_228_0_3 : (X_228_0.drop 3).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 3 1 C_228_0_3 R_228_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_228_0_2 : finN Tg_228 Tn_228 (X_228_0.getD 2 ([], 0)).1 = false := by
  decide +kernel

theorem C_228_0_2 : ((X_228_0.drop 2).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  split1 Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 X_228_0 2 F_228_0_2 R_228_0_2_0

theorem R_228_0_2 : (X_228_0.drop 2).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 2 1 C_228_0_2 R_228_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_1 : ((X_228_0.drop 1).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_1 : (X_228_0.drop 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 1 1 C_228_0_1 R_228_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_228_0_0 : ((X_228_0.drop 0).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  allF Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 (by decide +kernel)

theorem R_228_0_0 : (X_228_0.drop 0).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 c.1 c.2) = true :=
  all_step X_228_0 _ 0 1 C_228_0_0 R_228_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_228_1 : (X_228.drop 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_228_0 : finN Tg_228 Tn_228 (X_228.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_228_0 : ((X_228.drop 0).take 1).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 c.1 c.2) = true :=
  split1 Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 6 X_228 0 F_228_0 R_228_0_0

theorem R_228_0 : (X_228.drop 0).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 c.1 c.2) = true :=
  all_step X_228 _ 0 1 C_228_0 R_228_1

theorem s_228 : (startsN Q PA_228 LIM_228 GD_228 7 A_228).all (fun l => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 l 0) = true :=
  starts_of Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 A_228 R_228_0

theorem e228 : LB FU GOAL cols M_228 8 :=
  entry FU GOAL cols Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 7 EL_228 A_228 ⟨e216, e197, e189, e218, e137, e153, trivial⟩ d_228 n_228 s_228

def PA_229 : ℕ := 0xdfed0003dbf000

def Tg_229 : ℕ := 0xffff0003fff000

def Tn_229 : ℕ := 0xdfed0003dbf00000000000000000

def LIM_229 : ℕ := 0x94a31

def GD_229 : ℕ := 0x84210

def EL_229 : List (ℕ × ℕ) := [(M_198, 5), (M_191, 5), (M_217, 4), (M_194, 4)]

def A_229 : List Rec := [(0x24000042a000447f0000c7f000, 0, 0), (0x1328000250c000bbb8000378c000, 0, 0x20), (0xc2c00003805000c3c0000380f000, 0x8000, 0), (0xcc000001890000fc000003ff0000, 1, 0), (0xddc90000000000ffff0000000000, 0x400, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_229 : datOK FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 EL_229 A_229 = true := by
  decide +kernel

theorem n_229 : A_229.Nodup := by
  decide +kernel

def X_229 : List (List Rec × ℕ) := (startsN Q PA_229 LIM_229 GD_229 6 A_229).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_229_1 : (X_229.drop 1).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_229_0 : ((X_229.drop 0).take 1).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  allF Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 (by decide +kernel)

theorem R_229_0 : (X_229.drop 0).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  all_step X_229 _ 0 1 C_229_0 R_229_1

theorem s_229 : (startsN Q PA_229 LIM_229 GD_229 6 A_229).all (fun l => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 l 0) = true :=
  starts_of Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 A_229 R_229_0

theorem e229 : LB FU GOAL cols M_229 7 :=
  entry FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 EL_229 A_229 ⟨e198, e191, e217, e194, trivial⟩ d_229 n_229 s_229

def PA_230 : ℕ := 0x3ffffff

def Tg_230 : ℕ := 0x3ffffff

def Tn_230 : ℕ := 0x2240443ffffff00000000000000

def LIM_230 : ℕ := 0x8c631

def GD_230 : ℕ := 0x84210

def EL_230 : List (ℕ × ℕ) := [(M_216, 5), (M_213, 5), (M_208, 5), (M_205, 5)]

def A_230 : List Rec := [(0x24040046a16a00000000c7f1ff, 0, 0), (0x220004270cc5c0000000378ce7c, 0, 0x8000), (0x2000043805a850000000380ff8f, 0x400, 0), (0x401ad07b000000003ff0ff0, 0, 0x20), (0x2240003dbf00000000003fff000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_230 : datOK FU GOAL cols Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 EL_230 A_230 = true := by
  decide +kernel

theorem n_230 : A_230.Nodup := by
  decide +kernel

def X_230 : List (List Rec × ℕ) := (startsN Q PA_230 LIM_230 GD_230 6 A_230).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_1 : (X_230.drop 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0 : ((X_230.drop 0).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0 : (X_230.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230 _ 0 1 C_230_0 R_230_1

theorem s_230 : (startsN Q PA_230 LIM_230 GD_230 6 A_230).all (fun l => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 l 0) = true :=
  starts_of Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 A_230 R_230_0

theorem e230 : LB FU GOAL cols M_230 7 :=
  entry FU GOAL cols Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 EL_230 A_230 ⟨e216, e213, e208, e205, trivial⟩ d_230 n_230 s_230

def PA_231 : ℕ := 0xfddbfbbc000000

def Tg_231 : ℕ := 0xfffffffc000000

def Tn_231 : ℕ := 0xfddbfbbc00000000000000000000

def LIM_231 : ℕ := 0x94a31

def GD_231 : ℕ := 0x84210

def EL_231 : List (ℕ × ℕ) := [(M_210, 5), (M_207, 5), (M_218, 4), (M_214, 4)]

def A_231 : List Rec := [(0x121288000000447f3f8c000000, 0, 0), (0x311898a0000000bbb8d8f0000000, 0, 0x20), (0xc0c06014000000c3c0e0fc000000, 1, 0), (0xec00e900000000fc00ff00000000, 0x8000, 0), (0xddc90000000000ffff0000000000, 0x400, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_231 : datOK FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 EL_231 A_231 = true := by
  decide +kernel

theorem n_231 : A_231.Nodup := by
  decide +kernel

def X_231 : List (List Rec × ℕ) := (startsN Q PA_231 LIM_231 GD_231 6 A_231).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_1 : (X_231.drop 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0 : ((X_231.drop 0).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0 : (X_231.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231 _ 0 1 C_231_0 R_231_1

theorem s_231 : (startsN Q PA_231 LIM_231 GD_231 6 A_231).all (fun l => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 l 0) = true :=
  starts_of Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 A_231 R_231_0

theorem e231 : LB FU GOAL cols M_231 7 :=
  entry FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 EL_231 A_231 ⟨e210, e207, e218, e214, trivial⟩ d_231 n_231 s_231

def PA_top : ℕ := 0xffffffffffffff

def Tg_top : ℕ := 0xffffffffffffff

def Tn_top : ℕ := 0xffffffffffffff00000000000000

def LIM_top : ℕ := 0xa52739ce5294631

def GD_top : ℕ := 0x842108421084210

def EL_top : List (ℕ × ℕ) := [(M_228, 8), (M_223, 8), (M_224, 8), (M_231, 7), (M_230, 7), (M_229, 7), (M_221, 6), (M_222, 6), (M_226, 6), (M_227, 6), (M_161, 5), (M_220, 5)]

def A_top : List Rec := [(0x36168846a16a447f3f8cc7f1ff, 0x80000000000000, 0x4000040000000), (0x333898e270cc5cbbb8d8f378ce7c, 0x4000800000000, 0x20), (0xc2c06057805a85c3c0e0ff80ff8f, 0x400, 0), (0xec00ed01ad07b0fc00ff03ff0ff0, 0x10000000000, 0x200000000000), (0xdfed0003dbf000ffff0003fff000, 1, 0x2000000), (0xfddbfbbc000000fffffffc000000, 0x100000, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 EL_top A_top = true := by
  decide +kernel

theorem n_top : A_top.Nodup := by
  decide +kernel

def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 9 A_top).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_1 : (X_top.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0 : ((X_top.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top _ 0 1 C_top_0 R_top_1

theorem s_top : (startsN Q PA_top LIM_top GD_top 9 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 A_top R_top_0

theorem etop : LB FU GOAL cols FU 10 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 EL_top A_top ⟨e228, e223, e224, e231, e230, e229, e221, e222, e226, e227, e161, e220, trivial⟩ d_top n_top s_top

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 12]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [10, 14]⟩, ⟨.and, [13, 15]⟩], 16⟩

theorem wit_mono : Monotone2 wit := by
  simp [Monotone2, wit]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = target x := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem samp : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k := by
  decide +kernel

theorem solve (s : ℕ) (h : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x :=
  reduceN FU GOAL Q2 11 cols target (fu_bits Q2) rfl samp (by decide +kernel) (by decide +kernel) etop wit wit_mono rfl wit_ok s h

end PEqualNP.Outside.L_meta_93664

theorem PEqualNP.Outside.L_meta_93664 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4003522720) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93664.solve
