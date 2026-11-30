import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93005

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

def Q : ℕ := 60

def Q2 : ℕ := 120

def FU : ℕ := 2 ^ Q2 - 1

def GOAL : ℕ := 0xfffffffffffffff

def M_81 : ℕ := 0x4003321920000000003b81c0

def M_89 : ℕ := 0x803160b4000000000387038

def M_97 : ℕ := 0x8180542c000000001c07038

def M_98 : ℕ := 0x40c02834200000000e0381c0

def M_105 : ℕ := 0x48013612600000000007f007

def M_106 : ℕ := 0xb48064800000001fc00e00

def M_114 : ℕ := 0xa6802d000000000e3801c0

def M_122 : ℕ := 0x3680498000000001f80038

def M_129 : ℕ := 0x4802241b60000000000001ff

def M_137 : ℕ := 0x2081004c2d000000000000e3f

def M_138 : ℕ := 0x659a00000000000e3b8000

def M_145 : ℕ := 0x2408020b43000000000000fc7

def M_146 : ℕ := 0x2d93000000000001f87000

def M_153 : ℕ := 0x92006d8000000000000ff8

def M_200 : ℕ := 0x400201fcc9e4900000001fc00e00

def M_201 : ℕ := 0x4803361b60000000003ff1ff

def M_204 : ℕ := 0x40e7ba3d200000000e3b81c0

def M_205 : ℕ := 0x4002091845c2d000000011c47e3f

def M_208 : ℕ := 0x83f974bc000000001f87038

def M_209 : ℕ := 0x400241c068b4300000001e078fc7

def M_212 : ℕ := 0x400249497f92700000000007f007

def M_213 : ℕ := 0xb6806d800000001ff80ff8

def M_216 : ℕ := 0x2489224fff000000000000fff

def M_217 : ℕ := 0x4000016ddb00000000001ffff000

def M_230 : ℕ := 0x400249fffffff00000001fffffff

def cols : List ℕ := [0x30a286c03361b6038f3c7e03ff1ff, 0x1861870b1845c2d1c73cf8f1c47e3f, 0xc05452d1c068b43e07cf3f1e078fc7, 0xb680fc00b6806d8ff80fc01ff80ff8, 0x6dff00016ddb000ffff0001ffff000, 0xffbffdb60000000fffffffe0000000]

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276676840 * 2 ^ 32 + 4272482432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def PA_81 : ℕ := 0x330180

def Tg_81 : ℕ := 0x3b81c0

def Tn_81 : ℕ := 0x400332192000000000000000

def LIM_81 : ℕ := 0

def GD_81 : ℕ := 0

def EL_81 : List (ℕ × ℕ) := []

def A_81 : List Rec := [(0x4000201020000000000381c0, 0, 0), (0x2000900000000003801c0, 0, 0), (0x1120000000000003b8000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_81 : datOK FU GOAL cols Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 EL_81 A_81 = true := by
  decide +kernel

theorem n_81 : A_81.Nodup := by
  decide +kernel

def X_81 : List (List Rec × ℕ) := (startsN Q PA_81 LIM_81 GD_81 3 A_81).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_81_1 : (X_81.drop 1).all (fun c => !goN Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_81_0 : ((X_81.drop 0).take 1).all (fun c => !goN Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 c.1 c.2) = true :=
  allF Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 (by decide +kernel)

theorem R_81_0 : (X_81.drop 0).all (fun c => !goN Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 c.1 c.2) = true :=
  all_step X_81 _ 0 1 C_81_0 R_81_1

theorem s_81 : (startsN Q PA_81 LIM_81 GD_81 3 A_81).all (fun l => !goN Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 l 0) = true :=
  starts_of Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 A_81 R_81_0

theorem e81 : LB FU GOAL cols M_81 4 :=
  entry FU GOAL cols Q M_81 PA_81 Tg_81 Tn_81 LIM_81 GD_81 3 EL_81 A_81 trivial d_81 n_81 s_81

def PA_89 : ℕ := 0x306030

def Tg_89 : ℕ := 0x387038

def Tn_89 : ℕ := 0x803160b4000000000000000

def LIM_89 : ℕ := 0

def GD_89 : ℕ := 0

def EL_89 : List (ℕ × ℕ) := []

def A_89 : List Rec := [(0x80004024000000000007038, 0, 0), (0x200090000000000380038, 0, 0), (0x112000000000000387000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_89 : datOK FU GOAL cols Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 EL_89 A_89 = true := by
  decide +kernel

theorem n_89 : A_89.Nodup := by
  decide +kernel

def X_89 : List (List Rec × ℕ) := (startsN Q PA_89 LIM_89 GD_89 3 A_89).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_89_1 : (X_89.drop 1).all (fun c => !goN Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_89_0 : ((X_89.drop 0).take 1).all (fun c => !goN Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 c.1 c.2) = true :=
  allF Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 (by decide +kernel)

theorem R_89_0 : (X_89.drop 0).all (fun c => !goN Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 c.1 c.2) = true :=
  all_step X_89 _ 0 1 C_89_0 R_89_1

theorem s_89 : (startsN Q PA_89 LIM_89 GD_89 3 A_89).all (fun l => !goN Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 l 0) = true :=
  starts_of Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 A_89 R_89_0

theorem e89 : LB FU GOAL cols M_89 4 :=
  entry FU GOAL cols Q M_89 PA_89 Tg_89 Tn_89 LIM_89 GD_89 3 EL_89 A_89 trivial d_89 n_89 s_89

def PA_97 : ℕ := 0x1805028

def Tg_97 : ℕ := 0x1c07038

def Tn_97 : ℕ := 0x8180542c000000000000000

def LIM_97 : ℕ := 0

def GD_97 : ℕ := 0

def EL_97 : List (ℕ × ℕ) := []

def A_97 : List Rec := [(0x80004024000000000007038, 0, 0), (0x1000408000000001c00038, 0, 0), (0x801000000000001c07000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_97 : datOK FU GOAL cols Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 EL_97 A_97 = true := by
  decide +kernel

theorem n_97 : A_97.Nodup := by
  decide +kernel

def X_97 : List (List Rec × ℕ) := (startsN Q PA_97 LIM_97 GD_97 3 A_97).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_97_1 : (X_97.drop 1).all (fun c => !goN Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_97_0 : ((X_97.drop 0).take 1).all (fun c => !goN Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 c.1 c.2) = true :=
  allF Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 (by decide +kernel)

theorem R_97_0 : (X_97.drop 0).all (fun c => !goN Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 c.1 c.2) = true :=
  all_step X_97 _ 0 1 C_97_0 R_97_1

theorem s_97 : (startsN Q PA_97 LIM_97 GD_97 3 A_97).all (fun l => !goN Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 l 0) = true :=
  starts_of Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 A_97 R_97_0

theorem e97 : LB FU GOAL cols M_97 4 :=
  entry FU GOAL cols Q M_97 PA_97 Tg_97 Tn_97 LIM_97 GD_97 3 EL_97 A_97 trivial d_97 n_97 s_97

def PA_98 : ℕ := 0xc028140

def Tg_98 : ℕ := 0xe0381c0

def Tn_98 : ℕ := 0x40c028342000000000000000

def LIM_98 : ℕ := 0

def GD_98 : ℕ := 0

def EL_98 : List (ℕ × ℕ) := []

def A_98 : List Rec := [(0x4000201020000000000381c0, 0, 0), (0x800024000000000e0001c0, 0, 0), (0x400800000000000e038000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_98 : datOK FU GOAL cols Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 EL_98 A_98 = true := by
  decide +kernel

theorem n_98 : A_98.Nodup := by
  decide +kernel

def X_98 : List (List Rec × ℕ) := (startsN Q PA_98 LIM_98 GD_98 3 A_98).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_98_1 : (X_98.drop 1).all (fun c => !goN Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_98_0 : ((X_98.drop 0).take 1).all (fun c => !goN Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 c.1 c.2) = true :=
  allF Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 (by decide +kernel)

theorem R_98_0 : (X_98.drop 0).all (fun c => !goN Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 c.1 c.2) = true :=
  all_step X_98 _ 0 1 C_98_0 R_98_1

theorem s_98 : (startsN Q PA_98 LIM_98 GD_98 3 A_98).all (fun l => !goN Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 l 0) = true :=
  starts_of Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 A_98 R_98_0

theorem e98 : LB FU GOAL cols M_98 4 :=
  entry FU GOAL cols Q M_98 PA_98 Tg_98 Tn_98 LIM_98 GD_98 3 EL_98 A_98 trivial d_98 n_98 s_98

def PA_105 : ℕ := 0x36006

def Tg_105 : ℕ := 0x7f007

def Tn_105 : ℕ := 0x480136126000000000000000

def LIM_105 : ℕ := 0

def GD_105 : ℕ := 0

def EL_105 : List (ℕ × ℕ) := []

def A_105 : List Rec := [(0x80004024000000000047007, 0, 0), (0x400020102000000000078007, 0, 0), (0x11200000000000007f000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_105 : datOK FU GOAL cols Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 EL_105 A_105 = true := by
  decide +kernel

theorem n_105 : A_105.Nodup := by
  decide +kernel

def X_105 : List (List Rec × ℕ) := (startsN Q PA_105 LIM_105 GD_105 3 A_105).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_105_1 : (X_105.drop 1).all (fun c => !goN Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_105_0 : ((X_105.drop 0).take 1).all (fun c => !goN Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 c.1 c.2) = true :=
  allF Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 (by decide +kernel)

theorem R_105_0 : (X_105.drop 0).all (fun c => !goN Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 c.1 c.2) = true :=
  all_step X_105 _ 0 1 C_105_0 R_105_1

theorem s_105 : (startsN Q PA_105 LIM_105 GD_105 3 A_105).all (fun l => !goN Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 l 0) = true :=
  starts_of Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 A_105 R_105_0

theorem e105 : LB FU GOAL cols M_105 4 :=
  entry FU GOAL cols Q M_105 PA_105 Tg_105 Tn_105 LIM_105 GD_105 3 EL_105 A_105 trivial d_105 n_105 s_105

def PA_106 : ℕ := 0xb400600

def Tg_106 : ℕ := 0x1fc00e00

def Tn_106 : ℕ := 0xb480648000000000000000

def LIM_106 : ℕ := 0

def GD_106 : ℕ := 0

def EL_106 : List (ℕ × ℕ) := []

def A_106 : List Rec := [(0x1000408000000011c00e00, 0, 0), (0x800024000000001e000e00, 0, 0), (0x248000000000001fc00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_106 : datOK FU GOAL cols Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 EL_106 A_106 = true := by
  decide +kernel

theorem n_106 : A_106.Nodup := by
  decide +kernel

def X_106 : List (List Rec × ℕ) := (startsN Q PA_106 LIM_106 GD_106 3 A_106).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_106_1 : (X_106.drop 1).all (fun c => !goN Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_106_0 : ((X_106.drop 0).take 1).all (fun c => !goN Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 c.1 c.2) = true :=
  allF Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 (by decide +kernel)

theorem R_106_0 : (X_106.drop 0).all (fun c => !goN Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 c.1 c.2) = true :=
  all_step X_106 _ 0 1 C_106_0 R_106_1

theorem s_106 : (startsN Q PA_106 LIM_106 GD_106 3 A_106).all (fun l => !goN Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 l 0) = true :=
  starts_of Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 A_106 R_106_0

theorem e106 : LB FU GOAL cols M_106 4 :=
  entry FU GOAL cols Q M_106 PA_106 Tg_106 Tn_106 LIM_106 GD_106 3 EL_106 A_106 trivial d_106 n_106 s_106

def PA_114 : ℕ := 0xa2800c0

def Tg_114 : ℕ := 0xe3801c0

def Tn_114 : ℕ := 0xa6802d0000000000000000

def LIM_114 : ℕ := 0

def GD_114 : ℕ := 0

def EL_114 : List (ℕ × ℕ) := []

def A_114 : List Rec := [(0x2000900000000003801c0, 0, 0), (0x800024000000000e0001c0, 0, 0), (0x248000000000000e380000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_114 : datOK FU GOAL cols Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 EL_114 A_114 = true := by
  decide +kernel

theorem n_114 : A_114.Nodup := by
  decide +kernel

def X_114 : List (List Rec × ℕ) := (startsN Q PA_114 LIM_114 GD_114 3 A_114).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_114_1 : (X_114.drop 1).all (fun c => !goN Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_114_0 : ((X_114.drop 0).take 1).all (fun c => !goN Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 c.1 c.2) = true :=
  allF Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 (by decide +kernel)

theorem R_114_0 : (X_114.drop 0).all (fun c => !goN Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 c.1 c.2) = true :=
  all_step X_114 _ 0 1 C_114_0 R_114_1

theorem s_114 : (startsN Q PA_114 LIM_114 GD_114 3 A_114).all (fun l => !goN Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 l 0) = true :=
  starts_of Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 A_114 R_114_0

theorem e114 : LB FU GOAL cols M_114 4 :=
  entry FU GOAL cols Q M_114 PA_114 Tg_114 Tn_114 LIM_114 GD_114 3 EL_114 A_114 trivial d_114 n_114 s_114

def PA_122 : ℕ := 0x1680018

def Tg_122 : ℕ := 0x1f80038

def Tn_122 : ℕ := 0x3680498000000000000000

def LIM_122 : ℕ := 0

def GD_122 : ℕ := 0

def EL_122 : List (ℕ × ℕ) := []

def A_122 : List Rec := [(0x200090000000000380038, 0, 0), (0x1000408000000001c00038, 0, 0), (0x2480000000000001f80000, 0, 0)]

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

def PA_129 : ℕ := 0x1b6

def Tg_129 : ℕ := 0x1ff

def Tn_129 : ℕ := 0x4802241b6000000000000000

def LIM_129 : ℕ := 0

def GD_129 : ℕ := 0

def EL_129 : List (ℕ × ℕ) := []

def A_129 : List Rec := [(0x8000402400000000000003f, 0, 0), (0x4000201020000000000001c7, 0, 0), (0x2000900000000000001f8, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_129 : datOK FU GOAL cols Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 EL_129 A_129 = true := by
  decide +kernel

theorem n_129 : A_129.Nodup := by
  decide +kernel

def X_129 : List (List Rec × ℕ) := (startsN Q PA_129 LIM_129 GD_129 3 A_129).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_129_1 : (X_129.drop 1).all (fun c => !goN Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_129_0 : ((X_129.drop 0).take 1).all (fun c => !goN Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 c.1 c.2) = true :=
  allF Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 (by decide +kernel)

theorem R_129_0 : (X_129.drop 0).all (fun c => !goN Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 c.1 c.2) = true :=
  all_step X_129 _ 0 1 C_129_0 R_129_1

theorem s_129 : (startsN Q PA_129 LIM_129 GD_129 3 A_129).all (fun l => !goN Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 l 0) = true :=
  starts_of Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 A_129 R_129_0

theorem e129 : LB FU GOAL cols M_129 4 :=
  entry FU GOAL cols Q M_129 PA_129 Tg_129 Tn_129 LIM_129 GD_129 3 EL_129 A_129 trivial d_129 n_129 s_129

def PA_137 : ℕ := 0xc2d

def Tg_137 : ℕ := 0xe3f

def Tn_137 : ℕ := 0x2081004c2d000000000000000

def LIM_137 : ℕ := 0

def GD_137 : ℕ := 0

def EL_137 : List (ℕ × ℕ) := []

def A_137 : List Rec := [(0x8000402400000000000003f, 0, 0), (0x2000000801000000000000e07, 0, 0), (0x1000408000000000000e38, 0, 0)]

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

def PA_138 : ℕ := 0x6198000

def Tg_138 : ℕ := 0xe3b8000

def Tn_138 : ℕ := 0x659a000000000000000000

def LIM_138 : ℕ := 0

def GD_138 : ℕ := 0

def EL_138 : List (ℕ × ℕ) := []

def A_138 : List Rec := [(0x1120000000000003b8000, 0, 0), (0x400800000000000e038000, 0, 0), (0x248000000000000e380000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_138 : datOK FU GOAL cols Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 EL_138 A_138 = true := by
  decide +kernel

theorem n_138 : A_138.Nodup := by
  decide +kernel

def X_138 : List (List Rec × ℕ) := (startsN Q PA_138 LIM_138 GD_138 3 A_138).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_138_1 : (X_138.drop 1).all (fun c => !goN Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_138_0 : ((X_138.drop 0).take 1).all (fun c => !goN Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 c.1 c.2) = true :=
  allF Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 (by decide +kernel)

theorem R_138_0 : (X_138.drop 0).all (fun c => !goN Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 c.1 c.2) = true :=
  all_step X_138 _ 0 1 C_138_0 R_138_1

theorem s_138 : (startsN Q PA_138 LIM_138 GD_138 3 A_138).all (fun l => !goN Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 l 0) = true :=
  starts_of Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 A_138 R_138_0

theorem e138 : LB FU GOAL cols M_138 4 :=
  entry FU GOAL cols Q M_138 PA_138 Tg_138 Tn_138 LIM_138 GD_138 3 EL_138 A_138 trivial d_138 n_138 s_138

def PA_145 : ℕ := 0xb43

def Tg_145 : ℕ := 0xfc7

def Tn_145 : ℕ := 0x2408020b43000000000000000

def LIM_145 : ℕ := 0

def GD_145 : ℕ := 0

def EL_145 : List (ℕ × ℕ) := []

def A_145 : List Rec := [(0x4000201020000000000001c7, 0, 0), (0x2000000801000000000000e07, 0, 0), (0x8000240000000000000fc0, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_145 : datOK FU GOAL cols Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 EL_145 A_145 = true := by
  decide +kernel

theorem n_145 : A_145.Nodup := by
  decide +kernel

def X_145 : List (List Rec × ℕ) := (startsN Q PA_145 LIM_145 GD_145 3 A_145).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_145_1 : (X_145.drop 1).all (fun c => !goN Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_145_0 : ((X_145.drop 0).take 1).all (fun c => !goN Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 c.1 c.2) = true :=
  allF Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 (by decide +kernel)

theorem R_145_0 : (X_145.drop 0).all (fun c => !goN Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 c.1 c.2) = true :=
  all_step X_145 _ 0 1 C_145_0 R_145_1

theorem s_145 : (startsN Q PA_145 LIM_145 GD_145 3 A_145).all (fun l => !goN Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 l 0) = true :=
  starts_of Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 A_145 R_145_0

theorem e145 : LB FU GOAL cols M_145 4 :=
  entry FU GOAL cols Q M_145 PA_145 Tg_145 Tn_145 LIM_145 GD_145 3 EL_145 A_145 trivial d_145 n_145 s_145

def PA_146 : ℕ := 0xd83000

def Tg_146 : ℕ := 0x1f87000

def Tn_146 : ℕ := 0x2d93000000000000000000

def LIM_146 : ℕ := 0

def GD_146 : ℕ := 0

def EL_146 : List (ℕ × ℕ) := []

def A_146 : List Rec := [(0x112000000000000387000, 0, 0), (0x801000000000001c07000, 0, 0), (0x2480000000000001f80000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_146 : datOK FU GOAL cols Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 EL_146 A_146 = true := by
  decide +kernel

theorem n_146 : A_146.Nodup := by
  decide +kernel

def X_146 : List (List Rec × ℕ) := (startsN Q PA_146 LIM_146 GD_146 3 A_146).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_146_1 : (X_146.drop 1).all (fun c => !goN Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_146_0 : ((X_146.drop 0).take 1).all (fun c => !goN Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 c.1 c.2) = true :=
  allF Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 (by decide +kernel)

theorem R_146_0 : (X_146.drop 0).all (fun c => !goN Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 c.1 c.2) = true :=
  all_step X_146 _ 0 1 C_146_0 R_146_1

theorem s_146 : (startsN Q PA_146 LIM_146 GD_146 3 A_146).all (fun l => !goN Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 l 0) = true :=
  starts_of Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 A_146 R_146_0

theorem e146 : LB FU GOAL cols M_146 4 :=
  entry FU GOAL cols Q M_146 PA_146 Tg_146 Tn_146 LIM_146 GD_146 3 EL_146 A_146 trivial d_146 n_146 s_146

def PA_153 : ℕ := 0x6d8

def Tg_153 : ℕ := 0xff8

def Tn_153 : ℕ := 0x92006d8000000000000000

def LIM_153 : ℕ := 0

def GD_153 : ℕ := 0

def EL_153 : List (ℕ × ℕ) := []

def A_153 : List Rec := [(0x2000900000000000001f8, 0, 0), (0x1000408000000000000e38, 0, 0), (0x8000240000000000000fc0, 0, 0)]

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

def PA_200 : ℕ := 0x1fc00e00

def Tg_200 : ℕ := 0x1fc00e00

def Tn_200 : ℕ := 0x400201fcc9e49000000000000000

def LIM_200 : ℕ := 0x10

def GD_200 : ℕ := 0x10

def EL_200 : List (ℕ × ℕ) := [(M_106, 4)]

def A_200 : List Rec := [(0x4002011841c09000000011c00e00, 0, 0), (0x400201c048a4100000001e000e00, 0, 0), (0xb48064800000001fc00e00, 0, 1), (0x4000016cc900000000001fc00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_200 : datOK FU GOAL cols Q M_200 PA_200 Tg_200 Tn_200 LIM_200 GD_200 4 EL_200 A_200 = true := by
  decide +kernel

theorem n_200 : A_200.Nodup := by
  decide +kernel

def X_200 : List (List Rec × ℕ) := (startsN Q PA_200 LIM_200 GD_200 4 A_200).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_200_0 : (X_200.drop 0).all (fun c => !goN Q M_200 PA_200 Tg_200 Tn_200 LIM_200 GD_200 4 c.1 c.2) = true := by
  decide +kernel

theorem s_200 : (startsN Q PA_200 LIM_200 GD_200 4 A_200).all (fun l => !goN Q M_200 PA_200 Tg_200 Tn_200 LIM_200 GD_200 4 l 0) = true :=
  starts_of Q M_200 PA_200 Tg_200 Tn_200 LIM_200 GD_200 4 A_200 R_200_0

theorem e200 : LB FU GOAL cols M_200 5 :=
  entry FU GOAL cols Q M_200 PA_200 Tg_200 Tn_200 LIM_200 GD_200 4 EL_200 A_200 ⟨e106, trivial⟩ d_200 n_200 s_200

def PA_201 : ℕ := 0x3361b6

def Tg_201 : ℕ := 0x3ff1ff

def Tn_201 : ℕ := 0x4803361b6000000000000000

def LIM_201 : ℕ := 0x94a52

def GD_201 : ℕ := 0x84210

def EL_201 : List (ℕ × ℕ) := [(M_81, 4), (M_89, 4), (M_105, 4), (M_129, 4)]

def A_201 : List Rec := [(0x8000402400000000004703f, 1, 0), (0x4000201020000000000781c7, 0x20, 0), (0x2000900000000003801f8, 0x400, 0), (0x1120000000000003ff000, 0x8000, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_201 : datOK FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 EL_201 A_201 = true := by
  decide +kernel

theorem n_201 : A_201.Nodup := by
  decide +kernel

def X_201 : List (List Rec × ℕ) := (startsN Q PA_201 LIM_201 GD_201 6 A_201).map (fun l => (l, 0))

def X_201_0 : List (List Rec × ℕ) := kidsN Q M_201 PA_201 LIM_201 GD_201 5 (X_201.getD 0 ([], 0)).1 (X_201.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_201_0_3 : (X_201_0.drop 6).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_201_0_2 : ((X_201_0.drop 4).take 2).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true :=
  allF Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 (by decide +kernel)

theorem R_201_0_2 : (X_201_0.drop 4).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true :=
  all_step X_201_0 _ 4 2 C_201_0_2 R_201_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_201_0_1 : ((X_201_0.drop 2).take 2).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true :=
  allF Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 (by decide +kernel)

theorem R_201_0_1 : (X_201_0.drop 2).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true :=
  all_step X_201_0 _ 2 2 C_201_0_1 R_201_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_201_0_0 : ((X_201_0.drop 0).take 2).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true :=
  allF Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 (by decide +kernel)

theorem R_201_0_0 : (X_201_0.drop 0).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 c.1 c.2) = true :=
  all_step X_201_0 _ 0 2 C_201_0_0 R_201_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_201_1 : (X_201.drop 1).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_201_0 : finN Tg_201 Tn_201 (X_201.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_201_0 : ((X_201.drop 0).take 1).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 c.1 c.2) = true :=
  split1 Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 5 X_201 0 F_201_0 R_201_0_0

theorem R_201_0 : (X_201.drop 0).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 c.1 c.2) = true :=
  all_step X_201 _ 0 1 C_201_0 R_201_1

theorem s_201 : (startsN Q PA_201 LIM_201 GD_201 6 A_201).all (fun l => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 l 0) = true :=
  starts_of Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 A_201 R_201_0

theorem e201 : LB FU GOAL cols M_201 7 :=
  entry FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 6 EL_201 A_201 ⟨e81, e89, e105, e129, trivial⟩ d_201 n_201 s_201

def PA_204 : ℕ := 0xe3b81c0

def Tg_204 : ℕ := 0xe3b81c0

def Tn_204 : ℕ := 0x40e7ba3d2000000000000000

def LIM_204 : ℕ := 0x94a52

def GD_204 : ℕ := 0x84210

def EL_204 : List (ℕ × ℕ) := [(M_81, 4), (M_98, 4), (M_114, 4), (M_138, 4)]

def A_204 : List Rec := [(0x4003321920000000003b81c0, 0, 1), (0x40c02834200000000e0381c0, 0, 0x20), (0xa6802d000000000e3801c0, 0, 0x400), (0x659a00000000000e3b8000, 0, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_204 : datOK FU GOAL cols Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 EL_204 A_204 = true := by
  decide +kernel

theorem n_204 : A_204.Nodup := by
  decide +kernel

def X_204 : List (List Rec × ℕ) := (startsN Q PA_204 LIM_204 GD_204 6 A_204).map (fun l => (l, 0))

def X_204_0 : List (List Rec × ℕ) := kidsN Q M_204 PA_204 LIM_204 GD_204 5 (X_204.getD 0 ([], 0)).1 (X_204.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_204_0_3 : (X_204_0.drop 6).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_204_0_2 : ((X_204_0.drop 4).take 2).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true :=
  allF Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 (by decide +kernel)

theorem R_204_0_2 : (X_204_0.drop 4).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true :=
  all_step X_204_0 _ 4 2 C_204_0_2 R_204_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_204_0_1 : ((X_204_0.drop 2).take 2).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true :=
  allF Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 (by decide +kernel)

theorem R_204_0_1 : (X_204_0.drop 2).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true :=
  all_step X_204_0 _ 2 2 C_204_0_1 R_204_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_204_0_0 : ((X_204_0.drop 0).take 2).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true :=
  allF Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 (by decide +kernel)

theorem R_204_0_0 : (X_204_0.drop 0).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 c.1 c.2) = true :=
  all_step X_204_0 _ 0 2 C_204_0_0 R_204_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_204_1 : (X_204.drop 1).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_204_0 : finN Tg_204 Tn_204 (X_204.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_204_0 : ((X_204.drop 0).take 1).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 c.1 c.2) = true :=
  split1 Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 5 X_204 0 F_204_0 R_204_0_0

theorem R_204_0 : (X_204.drop 0).all (fun c => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 c.1 c.2) = true :=
  all_step X_204 _ 0 1 C_204_0 R_204_1

theorem s_204 : (startsN Q PA_204 LIM_204 GD_204 6 A_204).all (fun l => !goN Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 l 0) = true :=
  starts_of Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 A_204 R_204_0

theorem e204 : LB FU GOAL cols M_204 7 :=
  entry FU GOAL cols Q M_204 PA_204 Tg_204 Tn_204 LIM_204 GD_204 6 EL_204 A_204 ⟨e81, e98, e114, e138, trivial⟩ d_204 n_204 s_204

def PA_205 : ℕ := 0x11845c2d

def Tg_205 : ℕ := 0x11c47e3f

def Tn_205 : ℕ := 0x4002091845c2d000000000000000

def LIM_205 : ℕ := 0x10

def GD_205 : ℕ := 0x10

def EL_205 : List (ℕ × ℕ) := [(M_97, 4)]

def A_205 : List Rec := [(0x8000402400000000004703f, 0, 0), (0x4002010040801000000010040e07, 1, 0), (0x1000408000000011c00e38, 0, 0), (0x4000010841000000000011c47000, 0, 0)]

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
  entry FU GOAL cols Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 EL_205 A_205 ⟨e97, trivial⟩ d_205 n_205 s_205

def PA_208 : ℕ := 0x1f87038

def Tg_208 : ℕ := 0x1f87038

def Tn_208 : ℕ := 0x83f974bc000000000000000

def LIM_208 : ℕ := 0x94a52

def GD_208 : ℕ := 0x84210

def EL_208 : List (ℕ × ℕ) := [(M_89, 4), (M_97, 4), (M_122, 4), (M_146, 4)]

def A_208 : List Rec := [(0x803160b4000000000387038, 0, 1), (0x8180542c000000001c07038, 0, 0x20), (0x3680498000000001f80038, 0, 0x400), (0x2d93000000000001f87000, 0, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_208 : datOK FU GOAL cols Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 EL_208 A_208 = true := by
  decide +kernel

theorem n_208 : A_208.Nodup := by
  decide +kernel

def X_208 : List (List Rec × ℕ) := (startsN Q PA_208 LIM_208 GD_208 6 A_208).map (fun l => (l, 0))

def X_208_0 : List (List Rec × ℕ) := kidsN Q M_208 PA_208 LIM_208 GD_208 5 (X_208.getD 0 ([], 0)).1 (X_208.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_208_0_3 : (X_208_0.drop 6).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_208_0_2 : ((X_208_0.drop 4).take 2).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true :=
  allF Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 (by decide +kernel)

theorem R_208_0_2 : (X_208_0.drop 4).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true :=
  all_step X_208_0 _ 4 2 C_208_0_2 R_208_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_208_0_1 : ((X_208_0.drop 2).take 2).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true :=
  allF Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 (by decide +kernel)

theorem R_208_0_1 : (X_208_0.drop 2).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true :=
  all_step X_208_0 _ 2 2 C_208_0_1 R_208_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_208_0_0 : ((X_208_0.drop 0).take 2).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true :=
  allF Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 (by decide +kernel)

theorem R_208_0_0 : (X_208_0.drop 0).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 c.1 c.2) = true :=
  all_step X_208_0 _ 0 2 C_208_0_0 R_208_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_208_1 : (X_208.drop 1).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_208_0 : finN Tg_208 Tn_208 (X_208.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_208_0 : ((X_208.drop 0).take 1).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 c.1 c.2) = true :=
  split1 Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 5 X_208 0 F_208_0 R_208_0_0

theorem R_208_0 : (X_208.drop 0).all (fun c => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 c.1 c.2) = true :=
  all_step X_208 _ 0 1 C_208_0 R_208_1

theorem s_208 : (startsN Q PA_208 LIM_208 GD_208 6 A_208).all (fun l => !goN Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 l 0) = true :=
  starts_of Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 A_208 R_208_0

theorem e208 : LB FU GOAL cols M_208 7 :=
  entry FU GOAL cols Q M_208 PA_208 Tg_208 Tn_208 LIM_208 GD_208 6 EL_208 A_208 ⟨e89, e97, e122, e146, trivial⟩ d_208 n_208 s_208

def PA_209 : ℕ := 0x1c068b43

def Tg_209 : ℕ := 0x1e078fc7

def Tn_209 : ℕ := 0x400241c068b43000000000000000

def LIM_209 : ℕ := 0x10

def GD_209 : ℕ := 0x10

def EL_209 : List (ℕ × ℕ) := [(M_98, 4)]

def A_209 : List Rec := [(0x4000201020000000000781c7, 0, 0), (0x4002010040801000000010040e07, 1, 0), (0x800024000000001e000fc0, 0, 0), (0x400001404800000000001e078000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_209 : datOK FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 EL_209 A_209 = true := by
  decide +kernel

theorem n_209 : A_209.Nodup := by
  decide +kernel

def X_209 : List (List Rec × ℕ) := (startsN Q PA_209 LIM_209 GD_209 4 A_209).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_209_0 : (X_209.drop 0).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 c.1 c.2) = true := by
  decide +kernel

theorem s_209 : (startsN Q PA_209 LIM_209 GD_209 4 A_209).all (fun l => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 l 0) = true :=
  starts_of Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 A_209 R_209_0

theorem e209 : LB FU GOAL cols M_209 5 :=
  entry FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 4 EL_209 A_209 ⟨e98, trivial⟩ d_209 n_209 s_209

def PA_212 : ℕ := 0x7f007

def Tg_212 : ℕ := 0x7f007

def Tn_212 : ℕ := 0x400249497f927000000000000000

def LIM_212 : ℕ := 0x10

def GD_212 : ℕ := 0x10

def EL_212 : List (ℕ × ℕ) := [(M_105, 4)]

def A_212 : List Rec := [(0x48013612600000000007f007, 0, 1), (0x4002090845825000000000047007, 0, 0), (0x4002414068903000000000078007, 0, 0), (0x400001495b00000000000007f000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_212 : datOK FU GOAL cols Q M_212 PA_212 Tg_212 Tn_212 LIM_212 GD_212 4 EL_212 A_212 = true := by
  decide +kernel

theorem n_212 : A_212.Nodup := by
  decide +kernel

def X_212 : List (List Rec × ℕ) := (startsN Q PA_212 LIM_212 GD_212 4 A_212).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_212_0 : (X_212.drop 0).all (fun c => !goN Q M_212 PA_212 Tg_212 Tn_212 LIM_212 GD_212 4 c.1 c.2) = true := by
  decide +kernel

theorem s_212 : (startsN Q PA_212 LIM_212 GD_212 4 A_212).all (fun l => !goN Q M_212 PA_212 Tg_212 Tn_212 LIM_212 GD_212 4 l 0) = true :=
  starts_of Q M_212 PA_212 Tg_212 Tn_212 LIM_212 GD_212 4 A_212 R_212_0

theorem e212 : LB FU GOAL cols M_212 5 :=
  entry FU GOAL cols Q M_212 PA_212 Tg_212 Tn_212 LIM_212 GD_212 4 EL_212 A_212 ⟨e105, trivial⟩ d_212 n_212 s_212

def PA_213 : ℕ := 0xb6806d8

def Tg_213 : ℕ := 0x1ff80ff8

def Tn_213 : ℕ := 0xb6806d8000000000000000

def LIM_213 : ℕ := 0x94a52

def GD_213 : ℕ := 0x84210

def EL_213 : List (ℕ × ℕ) := [(M_106, 4), (M_114, 4), (M_122, 4), (M_153, 4)]

def A_213 : List Rec := [(0x2000900000000003801f8, 1, 0), (0x1000408000000011c00e38, 0x20, 0), (0x800024000000001e000fc0, 0x400, 0), (0x248000000000001ff80000, 0x8000, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_213 : datOK FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 EL_213 A_213 = true := by
  decide +kernel

theorem n_213 : A_213.Nodup := by
  decide +kernel

def X_213 : List (List Rec × ℕ) := (startsN Q PA_213 LIM_213 GD_213 6 A_213).map (fun l => (l, 0))

def X_213_0 : List (List Rec × ℕ) := kidsN Q M_213 PA_213 LIM_213 GD_213 5 (X_213.getD 0 ([], 0)).1 (X_213.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_213_0_3 : (X_213_0.drop 6).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_213_0_2 : ((X_213_0.drop 4).take 2).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true :=
  allF Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 (by decide +kernel)

theorem R_213_0_2 : (X_213_0.drop 4).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true :=
  all_step X_213_0 _ 4 2 C_213_0_2 R_213_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_213_0_1 : ((X_213_0.drop 2).take 2).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true :=
  allF Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 (by decide +kernel)

theorem R_213_0_1 : (X_213_0.drop 2).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true :=
  all_step X_213_0 _ 2 2 C_213_0_1 R_213_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_213_0_0 : ((X_213_0.drop 0).take 2).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true :=
  allF Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 (by decide +kernel)

theorem R_213_0_0 : (X_213_0.drop 0).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 c.1 c.2) = true :=
  all_step X_213_0 _ 0 2 C_213_0_0 R_213_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_213_1 : (X_213.drop 1).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_213_0 : finN Tg_213 Tn_213 (X_213.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_213_0 : ((X_213.drop 0).take 1).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 c.1 c.2) = true :=
  split1 Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 5 X_213 0 F_213_0 R_213_0_0

theorem R_213_0 : (X_213.drop 0).all (fun c => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 c.1 c.2) = true :=
  all_step X_213 _ 0 1 C_213_0 R_213_1

theorem s_213 : (startsN Q PA_213 LIM_213 GD_213 6 A_213).all (fun l => !goN Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 l 0) = true :=
  starts_of Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 A_213 R_213_0

theorem e213 : LB FU GOAL cols M_213 7 :=
  entry FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 6 EL_213 A_213 ⟨e106, e114, e122, e153, trivial⟩ d_213 n_213 s_213

def PA_216 : ℕ := 0xfff

def Tg_216 : ℕ := 0xfff

def Tn_216 : ℕ := 0x2489224fff000000000000000

def LIM_216 : ℕ := 0x94a52

def GD_216 : ℕ := 0x84210

def EL_216 : List (ℕ × ℕ) := [(M_129, 4), (M_137, 4), (M_145, 4), (M_153, 4)]

def A_216 : List Rec := [(0x4802241b60000000000001ff, 0, 1), (0x2081004c2d000000000000e3f, 0, 0x20), (0x2408020b43000000000000fc7, 0, 0x400), (0x92006d8000000000000ff8, 0, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_216 : datOK FU GOAL cols Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 EL_216 A_216 = true := by
  decide +kernel

theorem n_216 : A_216.Nodup := by
  decide +kernel

def X_216 : List (List Rec × ℕ) := (startsN Q PA_216 LIM_216 GD_216 6 A_216).map (fun l => (l, 0))

def X_216_0 : List (List Rec × ℕ) := kidsN Q M_216 PA_216 LIM_216 GD_216 5 (X_216.getD 0 ([], 0)).1 (X_216.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_216_0_3 : (X_216_0.drop 6).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_216_0_2 : ((X_216_0.drop 4).take 2).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true :=
  allF Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 (by decide +kernel)

theorem R_216_0_2 : (X_216_0.drop 4).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true :=
  all_step X_216_0 _ 4 2 C_216_0_2 R_216_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_216_0_1 : ((X_216_0.drop 2).take 2).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true :=
  allF Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 (by decide +kernel)

theorem R_216_0_1 : (X_216_0.drop 2).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true :=
  all_step X_216_0 _ 2 2 C_216_0_1 R_216_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_216_0_0 : ((X_216_0.drop 0).take 2).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true :=
  allF Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 (by decide +kernel)

theorem R_216_0_0 : (X_216_0.drop 0).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 c.1 c.2) = true :=
  all_step X_216_0 _ 0 2 C_216_0_0 R_216_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_216_1 : (X_216.drop 1).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_216_0 : finN Tg_216 Tn_216 (X_216.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_216_0 : ((X_216.drop 0).take 1).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 c.1 c.2) = true :=
  split1 Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 5 X_216 0 F_216_0 R_216_0_0

theorem R_216_0 : (X_216.drop 0).all (fun c => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 c.1 c.2) = true :=
  all_step X_216 _ 0 1 C_216_0 R_216_1

theorem s_216 : (startsN Q PA_216 LIM_216 GD_216 6 A_216).all (fun l => !goN Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 l 0) = true :=
  starts_of Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 A_216 R_216_0

theorem e216 : LB FU GOAL cols M_216 7 :=
  entry FU GOAL cols Q M_216 PA_216 Tg_216 Tn_216 LIM_216 GD_216 6 EL_216 A_216 ⟨e129, e137, e145, e153, trivial⟩ d_216 n_216 s_216

def PA_217 : ℕ := 0x16ddb000

def Tg_217 : ℕ := 0x1ffff000

def Tn_217 : ℕ := 0x4000016ddb000000000000000000

def LIM_217 : ℕ := 0x10

def GD_217 : ℕ := 0x10

def EL_217 : List (ℕ × ℕ) := [(M_138, 4)]

def A_217 : List Rec := [(0x1120000000000003ff000, 0, 0), (0x4000010841000000000011c47000, 1, 0), (0x400001404800000000001e078000, 0, 0), (0x248000000000001ff80000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_217 : datOK FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 4 EL_217 A_217 = true := by
  decide +kernel

theorem n_217 : A_217.Nodup := by
  decide +kernel

def X_217 : List (List Rec × ℕ) := (startsN Q PA_217 LIM_217 GD_217 4 A_217).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_217_0 : (X_217.drop 0).all (fun c => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 4 c.1 c.2) = true := by
  decide +kernel

theorem s_217 : (startsN Q PA_217 LIM_217 GD_217 4 A_217).all (fun l => !goN Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 4 l 0) = true :=
  starts_of Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 4 A_217 R_217_0

theorem e217 : LB FU GOAL cols M_217 5 :=
  entry FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 4 EL_217 A_217 ⟨e138, trivial⟩ d_217 n_217 s_217

def PA_230 : ℕ := 0x1fffffff

def Tg_230 : ℕ := 0x1fffffff

def Tn_230 : ℕ := 0x400249fffffff000000000000000

def LIM_230 : ℕ := 0xad6b5ad6b5ad6b5ad694a529294a52

def GD_230 : ℕ := 0x842108421084210842108421084210

def EL_230 : List (ℕ × ℕ) := [(M_216, 7), (M_213, 7), (M_201, 7), (M_204, 7), (M_208, 7), (M_217, 5), (M_200, 5), (M_205, 5), (M_209, 5), (M_212, 5), (M_129, 4), (M_153, 4), (M_146, 4), (M_145, 4), (M_138, 4), (M_137, 4), (M_122, 4), (M_105, 4), (M_81, 4), (M_89, 4), (M_97, 4), (M_98, 4), (M_114, 4), (M_106, 4)]

def A_230 : List Rec := [(0x4803361b60000000003ff1ff, 0x80000000000000000000040000000, 0x842000000004000000000400), (0x4002091845c2d000000011c47e3f, 0x4200040000400000000000008000, 0x10000008000000000800000000), (0x400241c068b4300000001e078fc7, 0x10800100001000000000100000, 0x200000000020000010000000000), (0xb6806d800000001ff80ff8, 0x2000000000200000000000, 0x84000000100000080000000000020), (0x4000016ddb00000000001ffff000, 0x8020084000000000001, 0x401000000002000000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_230 : datOK FU GOAL cols Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 EL_230 A_230 = true := by
  decide +kernel

theorem n_230 : A_230.Nodup := by
  decide +kernel

def X_230 : List (List Rec × ℕ) := (startsN Q PA_230 LIM_230 GD_230 9 A_230).map (fun l => (l, 0))

def X_230_0 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 8 (X_230.getD 0 ([], 0)).1 (X_230.getD 0 ([], 0)).2

def X_230_0_2 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 7 (X_230_0.getD 2 ([], 0)).1 (X_230_0.getD 2 ([], 0)).2

def X_230_0_2_11 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 6 (X_230_0_2.getD 11 ([], 0)).1 (X_230_0_2.getD 11 ([], 0)).2

def X_230_0_2_12 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 6 (X_230_0_2.getD 12 ([], 0)).1 (X_230_0_2.getD 12 ([], 0)).2

def X_230_0_2_13 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 6 (X_230_0_2.getD 13 ([], 0)).1 (X_230_0_2.getD 13 ([], 0)).2

def X_230_0_4 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 7 (X_230_0.getD 4 ([], 0)).1 (X_230_0.getD 4 ([], 0)).2

def X_230_0_4_12 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 6 (X_230_0_4.getD 12 ([], 0)).1 (X_230_0_4.getD 12 ([], 0)).2

def X_230_0_6 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 7 (X_230_0.getD 6 ([], 0)).1 (X_230_0.getD 6 ([], 0)).2

def X_230_0_6_13 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 6 (X_230_0_6.getD 13 ([], 0)).1 (X_230_0_6.getD 13 ([], 0)).2

def X_230_0_8 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 7 (X_230_0.getD 8 ([], 0)).1 (X_230_0.getD 8 ([], 0)).2

def X_230_0_8_13 : List (List Rec × ℕ) := kidsN Q M_230 PA_230 LIM_230 GD_230 6 (X_230_0_8.getD 13 ([], 0)).1 (X_230_0_8.getD 13 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_8_13_2 : (X_230_0_8_13.drop 26).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8_13_1 : ((X_230_0_8_13.drop 22).take 4).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_8_13_1 : (X_230_0_8_13.drop 22).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_8_13 _ 22 4 C_230_0_8_13_1 R_230_0_8_13_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8_13_0 : ((X_230_0_8_13.drop 0).take 22).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_8_13_0 : (X_230_0_8_13.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_8_13 _ 0 22 C_230_0_8_13_0 R_230_0_8_13_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_8_5 : (X_230_0_8.drop 15).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8_4 : ((X_230_0_8.drop 14).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_8_4 : (X_230_0_8.drop 14).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_8 _ 14 1 C_230_0_8_4 R_230_0_8_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_8_3 : finN Tg_230 Tn_230 (X_230_0_8.getD 13 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_8_3 : ((X_230_0_8.drop 13).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 X_230_0_8 13 F_230_0_8_3 R_230_0_8_13_0

theorem R_230_0_8_3 : (X_230_0_8.drop 13).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_8 _ 13 1 C_230_0_8_3 R_230_0_8_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8_2 : ((X_230_0_8.drop 10).take 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_8_2 : (X_230_0_8.drop 10).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_8 _ 10 3 C_230_0_8_2 R_230_0_8_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8_1 : ((X_230_0_8.drop 5).take 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_8_1 : (X_230_0_8.drop 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_8 _ 5 5 C_230_0_8_1 R_230_0_8_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8_0 : ((X_230_0_8.drop 0).take 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_8_0 : (X_230_0_8.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_8 _ 0 5 C_230_0_8_0 R_230_0_8_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_6_13_2 : (X_230_0_6_13.drop 26).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6_13_1 : ((X_230_0_6_13.drop 22).take 4).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_6_13_1 : (X_230_0_6_13.drop 22).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_6_13 _ 22 4 C_230_0_6_13_1 R_230_0_6_13_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6_13_0 : ((X_230_0_6_13.drop 0).take 22).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_6_13_0 : (X_230_0_6_13.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_6_13 _ 0 22 C_230_0_6_13_0 R_230_0_6_13_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_6_5 : (X_230_0_6.drop 15).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6_4 : ((X_230_0_6.drop 14).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_6_4 : (X_230_0_6.drop 14).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_6 _ 14 1 C_230_0_6_4 R_230_0_6_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_6_3 : finN Tg_230 Tn_230 (X_230_0_6.getD 13 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_6_3 : ((X_230_0_6.drop 13).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 X_230_0_6 13 F_230_0_6_3 R_230_0_6_13_0

theorem R_230_0_6_3 : (X_230_0_6.drop 13).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_6 _ 13 1 C_230_0_6_3 R_230_0_6_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6_2 : ((X_230_0_6.drop 10).take 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_6_2 : (X_230_0_6.drop 10).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_6 _ 10 3 C_230_0_6_2 R_230_0_6_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6_1 : ((X_230_0_6.drop 5).take 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_6_1 : (X_230_0_6.drop 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_6 _ 5 5 C_230_0_6_1 R_230_0_6_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6_0 : ((X_230_0_6.drop 0).take 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_6_0 : (X_230_0_6.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_6 _ 0 5 C_230_0_6_0 R_230_0_6_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_4_12_2 : (X_230_0_4_12.drop 26).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4_12_1 : ((X_230_0_4_12.drop 22).take 4).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_4_12_1 : (X_230_0_4_12.drop 22).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_4_12 _ 22 4 C_230_0_4_12_1 R_230_0_4_12_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4_12_0 : ((X_230_0_4_12.drop 0).take 22).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_4_12_0 : (X_230_0_4_12.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_4_12 _ 0 22 C_230_0_4_12_0 R_230_0_4_12_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_4_5 : (X_230_0_4.drop 15).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4_4 : ((X_230_0_4.drop 13).take 2).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_4_4 : (X_230_0_4.drop 13).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_4 _ 13 2 C_230_0_4_4 R_230_0_4_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_4_3 : finN Tg_230 Tn_230 (X_230_0_4.getD 12 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_4_3 : ((X_230_0_4.drop 12).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 X_230_0_4 12 F_230_0_4_3 R_230_0_4_12_0

theorem R_230_0_4_3 : (X_230_0_4.drop 12).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_4 _ 12 1 C_230_0_4_3 R_230_0_4_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4_2 : ((X_230_0_4.drop 10).take 2).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_4_2 : (X_230_0_4.drop 10).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_4 _ 10 2 C_230_0_4_2 R_230_0_4_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4_1 : ((X_230_0_4.drop 5).take 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_4_1 : (X_230_0_4.drop 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_4 _ 5 5 C_230_0_4_1 R_230_0_4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4_0 : ((X_230_0_4.drop 0).take 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_4_0 : (X_230_0_4.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_4 _ 0 5 C_230_0_4_0 R_230_0_4_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_2_13_2 : (X_230_0_2_13.drop 26).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_13_1 : ((X_230_0_2_13.drop 20).take 6).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_2_13_1 : (X_230_0_2_13.drop 20).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_2_13 _ 20 6 C_230_0_2_13_1 R_230_0_2_13_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_13_0 : ((X_230_0_2_13.drop 0).take 20).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_2_13_0 : (X_230_0_2_13.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_2_13 _ 0 20 C_230_0_2_13_0 R_230_0_2_13_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_2_12_2 : (X_230_0_2_12.drop 26).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_12_1 : ((X_230_0_2_12.drop 20).take 6).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_2_12_1 : (X_230_0_2_12.drop 20).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_2_12 _ 20 6 C_230_0_2_12_1 R_230_0_2_12_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_12_0 : ((X_230_0_2_12.drop 0).take 20).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_2_12_0 : (X_230_0_2_12.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_2_12 _ 0 20 C_230_0_2_12_0 R_230_0_2_12_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_2_11_2 : (X_230_0_2_11.drop 26).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_11_1 : ((X_230_0_2_11.drop 20).take 6).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_2_11_1 : (X_230_0_2_11.drop 20).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_2_11 _ 20 6 C_230_0_2_11_1 R_230_0_2_11_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_11_0 : ((X_230_0_2_11.drop 0).take 20).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 (by decide +kernel)

theorem R_230_0_2_11_0 : (X_230_0_2_11.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 c.1 c.2) = true :=
  all_step X_230_0_2_11 _ 0 20 C_230_0_2_11_0 R_230_0_2_11_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_2_7 : (X_230_0_2.drop 14).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_2_6 : finN Tg_230 Tn_230 (X_230_0_2.getD 13 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_2_6 : ((X_230_0_2.drop 13).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 X_230_0_2 13 F_230_0_2_6 R_230_0_2_13_0

theorem R_230_0_2_6 : (X_230_0_2.drop 13).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 13 1 C_230_0_2_6 R_230_0_2_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_2_5 : finN Tg_230 Tn_230 (X_230_0_2.getD 12 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_2_5 : ((X_230_0_2.drop 12).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 X_230_0_2 12 F_230_0_2_5 R_230_0_2_12_0

theorem R_230_0_2_5 : (X_230_0_2.drop 12).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 12 1 C_230_0_2_5 R_230_0_2_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_2_4 : finN Tg_230 Tn_230 (X_230_0_2.getD 11 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_2_4 : ((X_230_0_2.drop 11).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 X_230_0_2 11 F_230_0_2_4 R_230_0_2_11_0

theorem R_230_0_2_4 : (X_230_0_2.drop 11).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 11 1 C_230_0_2_4 R_230_0_2_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_3 : ((X_230_0_2.drop 9).take 2).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_2_3 : (X_230_0_2.drop 9).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 9 2 C_230_0_2_3 R_230_0_2_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_2 : ((X_230_0_2.drop 6).take 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_2_2 : (X_230_0_2.drop 6).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 6 3 C_230_0_2_2 R_230_0_2_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_1 : ((X_230_0_2.drop 3).take 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_2_1 : (X_230_0_2.drop 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 3 3 C_230_0_2_1 R_230_0_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2_0 : ((X_230_0_2.drop 0).take 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 (by decide +kernel)

theorem R_230_0_2_0 : (X_230_0_2.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 c.1 c.2) = true :=
  all_step X_230_0_2 _ 0 3 C_230_0_2_0 R_230_0_2_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_0_9 : (X_230_0.drop 10).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_8 : ((X_230_0.drop 9).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 (by decide +kernel)

theorem R_230_0_8 : (X_230_0.drop 9).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 9 1 C_230_0_8 R_230_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_7 : finN Tg_230 Tn_230 (X_230_0.getD 8 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_7 : ((X_230_0.drop 8).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 X_230_0 8 F_230_0_7 R_230_0_8_0

theorem R_230_0_7 : (X_230_0.drop 8).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 8 1 C_230_0_7 R_230_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_6 : ((X_230_0.drop 7).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 (by decide +kernel)

theorem R_230_0_6 : (X_230_0.drop 7).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 7 1 C_230_0_6 R_230_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_5 : finN Tg_230 Tn_230 (X_230_0.getD 6 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_5 : ((X_230_0.drop 6).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 X_230_0 6 F_230_0_5 R_230_0_6_0

theorem R_230_0_5 : (X_230_0.drop 6).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 6 1 C_230_0_5 R_230_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_4 : ((X_230_0.drop 5).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 (by decide +kernel)

theorem R_230_0_4 : (X_230_0.drop 5).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 5 1 C_230_0_4 R_230_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_3 : finN Tg_230 Tn_230 (X_230_0.getD 4 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_3 : ((X_230_0.drop 4).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 X_230_0 4 F_230_0_3 R_230_0_4_0

theorem R_230_0_3 : (X_230_0.drop 4).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 4 1 C_230_0_3 R_230_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_2 : ((X_230_0.drop 3).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 (by decide +kernel)

theorem R_230_0_2 : (X_230_0.drop 3).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 3 1 C_230_0_2 R_230_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0_1 : finN Tg_230 Tn_230 (X_230_0.getD 2 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0_1 : ((X_230_0.drop 2).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 7 X_230_0 2 F_230_0_1 R_230_0_2_0

theorem R_230_0_1 : (X_230_0.drop 2).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 2 1 C_230_0_1 R_230_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_230_0_0 : ((X_230_0.drop 0).take 2).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  allF Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 (by decide +kernel)

theorem R_230_0_0 : (X_230_0.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 c.1 c.2) = true :=
  all_step X_230_0 _ 0 2 C_230_0_0 R_230_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_230_1 : (X_230.drop 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_230_0 : finN Tg_230 Tn_230 (X_230.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_230_0 : ((X_230.drop 0).take 1).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 c.1 c.2) = true :=
  split1 Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 8 X_230 0 F_230_0 R_230_0_0

theorem R_230_0 : (X_230.drop 0).all (fun c => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 c.1 c.2) = true :=
  all_step X_230 _ 0 1 C_230_0 R_230_1

theorem s_230 : (startsN Q PA_230 LIM_230 GD_230 9 A_230).all (fun l => !goN Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 l 0) = true :=
  starts_of Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 A_230 R_230_0

theorem e230 : LB FU GOAL cols M_230 10 :=
  entry FU GOAL cols Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 9 EL_230 A_230 ⟨e216, e213, e201, e204, e208, e217, e200, e205, e209, e212, e129, e153, e146, e145, e138, e137, e122, e105, e81, e89, e97, e98, e114, e106, trivial⟩ d_230 n_230 s_230

def PA_top : ℕ := 0xfffffffffffffff

def Tg_top : ℕ := 0xfffffffffffffff

def Tn_top : ℕ := 0xfffffffffffffff000000000000000

def LIM_top : ℕ := 0x10

def GD_top : ℕ := 0x10

def EL_top : List (ℕ × ℕ) := [(M_230, 10)]

def A_top : List Rec := [(0x30a286c03361b6038f3c7e03ff1ff, 0, 0), (0x1861870b1845c2d1c73cf8f1c47e3f, 0, 0), (0xc05452d1c068b43e07cf3f1e078fc7, 0, 0), (0xb680fc00b6806d8ff80fc01ff80ff8, 0, 0), (0x6dff00016ddb000ffff0001ffff000, 0, 0), (0xffbffdb60000000fffffffe0000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel

theorem n_top : A_top.Nodup := by
  decide +kernel

def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true := by
  decide +kernel

theorem s_top : (startsN Q PA_top LIM_top GD_top 10 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 A_top R_top_0

theorem etop : LB FU GOAL cols FU 11 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e230, trivial⟩ d_top n_top s_top

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [2, 11]⟩, ⟨.and, [7, 13]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩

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
  reduceN FU GOAL Q2 12 cols target (fu_bits Q2) rfl samp (by decide +kernel) (by decide +kernel) etop wit wit_mono rfl wit_ok s h

end PEqualNP.Outside.L_meta_93005

theorem PEqualNP.Outside.L_meta_93005 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276676840 * 2 ^ 32 + 4272482432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276676840 * 2 ^ 32 + 4272482432) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93005.solve
