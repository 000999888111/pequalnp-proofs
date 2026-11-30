import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93527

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

def Q : ℕ := 58

def Q2 : ℕ := 116

def FU : ℕ := 2 ^ Q2 - 1

def GOAL : ℕ := 0x3ffffffffffffff

def M_54 : ℕ := 0xa07000007002403c0c00000c00000

def M_82 : ℕ := 0x8003018c0000000010e0738

def M_83 : ℕ := 0x811040c0c300000000003038c0

def M_110 : ℕ := 0x5b00ea000000003f8030000000000

def M_134 : ℕ := 0x37d500000000003fb000000000000

def M_162 : ℕ := 0xc8488c203018c03b0303810e0738

def M_163 : ℕ := 0x811040c0c300003064183038c0

def M_166 : ℕ := 0xe05060a850014a7c3030381000738

def M_170 : ℕ := 0xe07060387002437c0c08060c00007

def M_174 : ℕ := 0xdb00ea005290067f80300010e0038

def M_177 : ℕ := 0x48c01c6050da8003300798003f00

def M_178 : ℕ := 0xd300660050d002fc4009800c1c007

def M_181 : ℕ := 0x207001b8200b69003c007e0003f00

def M_182 : ℕ := 0x1b009e000ad01483c0078003fc000

def M_186 : ℕ := 0xb7d500005190c03fb0000010e0700

def M_189 : ℕ := 0x80099c60a093c0000367980000f8

def M_190 : ℕ := 0xb373000070b2403c4cc0000c1c000

def M_194 : ℕ := 0x178f000005b48003c3c00003fc000

def M_195 : ℕ := 0xa07000007002403c3c00001c03f00

def M_197 : ℕ := 0x4800fe000a4016c0003f8000000ff

def M_200 : ℕ := 0x800000805391ce4000000010e0738

def M_201 : ℕ := 0x2a15152c6e31800000000f1f8c7

def M_202 : ℕ := 0x7fd5ea6a8000003fb030380000000

def M_205 : ℕ := 0x811840f0dbc0000000013e3ff8

def M_209 : ℕ := 0x80200190700b6b400000001c03fff

def M_215 : ℕ := 0x5b00ea000000003fc03f800000000

def M_217 : ℕ := 0x802a000075b6c0000000001ffff00

def M_219 : ℕ := 0x37d500000000003fffc0000000000

def M_220 : ℕ := 0xffd5eaead391ce7fb0303810e0738

def M_221 : ℕ := 0x2a15152c6e31804fcfc7ef1f8c7

def M_222 : ℕ := 0xf3736639f0f243fc4cc9866c1c007

def M_223 : ℕ := 0xc8c99c60f0dbc03b3367993e3ff8

def M_224 : ℕ := 0x1f8f9e478ff49483c3c781e3fc000

def M_225 : ℕ := 0xe07061b8700b6b7c3c387e1c03fff

def M_226 : ℕ := 0x24ff01ffa52fe9003fc07fe003f00

def M_227 : ℕ := 0xdb00fe005ad016ffc03f801ffc0ff

def M_228 : ℕ := 0x4800ffff8a493fc0003fffe0000ff

def M_229 : ℕ := 0xb7ff000075b6c03fffc0001ffff00

def M_230 : ℕ := 0x802a15957fffffc00000001ffffff

def M_231 : ℕ := 0x7fd5ea6a8000003fffffffe000000

def cols : List ℕ := [0x2a15152c6e31804fcfc7ef1f8c7, 0xc8c99c60f0dbc03b3367993e3ff8, 0xe07061b8700b6b7c3c387e1c03fff, 0xdb00fe005ad016ffc03f801ffc0ff, 0xb7ff000075b6c03fffc0001ffff00, 0x7fd5ea6a8000003fffffffe000000]

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4276808426 * 2 ^ 32 + 4005617664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def PA_54 : ℕ := 0x280c00000c00000

def Tg_54 : ℕ := 0x3c0c00000c00000

def Tn_54 : ℕ := 0xa0700000700240000000000000000

def LIM_54 : ℕ := 0

def GD_54 : ℕ := 0

def EL_54 : List (ℕ × ℕ) := []

def A_54 : List Rec := [(0x200000200200000c00000c00000, 0, 0), (0x800000005000003c0000000c00000, 0, 0), (0x205000000000003c0c00000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_54 : datOK FU GOAL cols Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 EL_54 A_54 = true := by
  decide +kernel

theorem n_54 : A_54.Nodup := by
  decide +kernel

def X_54 : List (List Rec × ℕ) := (startsN Q PA_54 LIM_54 GD_54 3 A_54).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_54_1 : (X_54.drop 1).all (fun c => !goN Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_54_0 : ((X_54.drop 0).take 1).all (fun c => !goN Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 c.1 c.2) = true :=
  allF Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 (by decide +kernel)

theorem R_54_0 : (X_54.drop 0).all (fun c => !goN Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 c.1 c.2) = true :=
  all_step X_54 _ 0 1 C_54_0 R_54_1

theorem s_54 : (startsN Q PA_54 LIM_54 GD_54 3 A_54).all (fun l => !goN Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 l 0) = true :=
  starts_of Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 A_54 R_54_0

theorem e54 : LB FU GOAL cols M_54 4 :=
  entry FU GOAL cols Q M_54 PA_54 Tg_54 Tn_54 LIM_54 GD_54 3 EL_54 A_54 trivial d_54 n_54 s_54

def PA_82 : ℕ := 0xc0630

def Tg_82 : ℕ := 0x10e0738

def Tn_82 : ℕ := 0x8003018c000000000000000

def LIM_82 : ℕ := 0

def GD_82 : ℕ := 0

def EL_82 : List (ℕ × ℕ) := []

def A_82 : List Rec := [(0x80000108000000001000738, 0, 0), (0x200040000000010e0038, 0, 0), (0x100800000000010e0700, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_82 : datOK FU GOAL cols Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 EL_82 A_82 = true := by
  decide +kernel

theorem n_82 : A_82.Nodup := by
  decide +kernel

def X_82 : List (List Rec × ℕ) := (startsN Q PA_82 LIM_82 GD_82 3 A_82).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_82_1 : (X_82.drop 1).all (fun c => !goN Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_82_0 : ((X_82.drop 0).take 1).all (fun c => !goN Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 c.1 c.2) = true :=
  allF Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 (by decide +kernel)

theorem R_82_0 : (X_82.drop 0).all (fun c => !goN Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 c.1 c.2) = true :=
  all_step X_82 _ 0 1 C_82_0 R_82_1

theorem s_82 : (startsN Q PA_82 LIM_82 GD_82 3 A_82).all (fun l => !goN Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 l 0) = true :=
  starts_of Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 A_82 R_82_0

theorem e82 : LB FU GOAL cols M_82 4 :=
  entry FU GOAL cols Q M_82 PA_82 Tg_82 Tn_82 LIM_82 GD_82 3 EL_82 A_82 trivial d_82 n_82 s_82

def PA_83 : ℕ := 0x3030c0

def Tg_83 : ℕ := 0x3038c0

def Tn_83 : ℕ := 0x811040c0c30000000000000000

def LIM_83 : ℕ := 0

def GD_83 : ℕ := 0

def EL_83 : List (ℕ × ℕ) := []

def A_83 : List Rec := [(0x1000008200000000000038c0, 0, 0), (0x10000800100000000003000c0, 0, 0), (0x80000040400000000000303800, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_83 : datOK FU GOAL cols Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 EL_83 A_83 = true := by
  decide +kernel

theorem n_83 : A_83.Nodup := by
  decide +kernel

def X_83 : List (List Rec × ℕ) := (startsN Q PA_83 LIM_83 GD_83 3 A_83).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_83_1 : (X_83.drop 1).all (fun c => !goN Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_83_0 : ((X_83.drop 0).take 1).all (fun c => !goN Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 c.1 c.2) = true :=
  allF Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 (by decide +kernel)

theorem R_83_0 : (X_83.drop 0).all (fun c => !goN Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 c.1 c.2) = true :=
  all_step X_83 _ 0 1 C_83_0 R_83_1

theorem s_83 : (startsN Q PA_83 LIM_83 GD_83 3 A_83).all (fun l => !goN Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 l 0) = true :=
  starts_of Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 A_83 R_83_0

theorem e83 : LB FU GOAL cols M_83 4 :=
  entry FU GOAL cols Q M_83 PA_83 Tg_83 Tn_83 LIM_83 GD_83 3 EL_83 A_83 trivial d_83 n_83 s_83

def PA_110 : ℕ := 0x168030000000000

def Tg_110 : ℕ := 0x3f8030000000000

def Tn_110 : ℕ := 0x5b00ea00000000000000000000000

def LIM_110 : ℕ := 0

def GD_110 : ℕ := 0

def EL_110 : List (ℕ × ℕ) := []

def A_110 : List Rec := [(0x8008800000000038030000000000, 0, 0), (0x400060000000003c0030000000000, 0, 0), (0x130000000000003f8000000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_110 : datOK FU GOAL cols Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 EL_110 A_110 = true := by
  decide +kernel

theorem n_110 : A_110.Nodup := by
  decide +kernel

def X_110 : List (List Rec × ℕ) := (startsN Q PA_110 LIM_110 GD_110 3 A_110).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_110_1 : (X_110.drop 1).all (fun c => !goN Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_110_0 : ((X_110.drop 0).take 1).all (fun c => !goN Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 c.1 c.2) = true :=
  allF Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 (by decide +kernel)

theorem R_110_0 : (X_110.drop 0).all (fun c => !goN Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 c.1 c.2) = true :=
  all_step X_110 _ 0 1 C_110_0 R_110_1

theorem s_110 : (startsN Q PA_110 LIM_110 GD_110 3 A_110).all (fun l => !goN Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 l 0) = true :=
  starts_of Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 A_110 R_110_0

theorem e110 : LB FU GOAL cols M_110 4 :=
  entry FU GOAL cols Q M_110 PA_110 Tg_110 Tn_110 LIM_110 GD_110 3 EL_110 A_110 trivial d_110 n_110 s_110

def PA_134 : ℕ := 0xdb000000000000

def Tg_134 : ℕ := 0x3fb000000000000

def Tn_134 : ℕ := 0x37d50000000000000000000000000

def LIM_134 : ℕ := 0

def GD_134 : ℕ := 0

def EL_134 : List (ℕ × ℕ) := []

def A_134 : List Rec := [(0x484000000000003b000000000000, 0, 0), (0x205000000000003c3000000000000, 0, 0), (0x130000000000003f8000000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_134 : datOK FU GOAL cols Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 EL_134 A_134 = true := by
  decide +kernel

theorem n_134 : A_134.Nodup := by
  decide +kernel

def X_134 : List (List Rec × ℕ) := (startsN Q PA_134 LIM_134 GD_134 3 A_134).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_134_1 : (X_134.drop 1).all (fun c => !goN Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_134_0 : ((X_134.drop 0).take 1).all (fun c => !goN Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 c.1 c.2) = true :=
  allF Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 (by decide +kernel)

theorem R_134_0 : (X_134.drop 0).all (fun c => !goN Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 c.1 c.2) = true :=
  all_step X_134 _ 0 1 C_134_0 R_134_1

theorem s_134 : (startsN Q PA_134 LIM_134 GD_134 3 A_134).all (fun l => !goN Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 l 0) = true :=
  starts_of Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 A_134 R_134_0

theorem e134 : LB FU GOAL cols M_134 4 :=
  entry FU GOAL cols Q M_134 PA_134 Tg_134 Tn_134 LIM_134 GD_134 3 EL_134 A_134 trivial d_134 n_134 s_134

def PA_162 : ℕ := 0x320203000c0630

def Tg_162 : ℕ := 0x3b0303810e0738

def Tn_162 : ℕ := 0xc8488c203018c000000000000000

def LIM_162 : ℕ := 0x10

def GD_162 : ℕ := 0x10

def EL_162 : List (ℕ × ℕ) := [(M_82, 4)]

def A_162 : List Rec := [(0x80000108003030381000738, 0, 0), (0x80088000200040380300010e0038, 0, 0), (0x484000001008003b0000010e0700, 0, 0), (0xc84884200000003b030380000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_162 : datOK FU GOAL cols Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 4 EL_162 A_162 = true := by
  decide +kernel

theorem n_162 : A_162.Nodup := by
  decide +kernel

def X_162 : List (List Rec × ℕ) := (startsN Q PA_162 LIM_162 GD_162 4 A_162).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_162_0 : (X_162.drop 0).all (fun c => !goN Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 4 c.1 c.2) = true := by
  decide +kernel

theorem s_162 : (startsN Q PA_162 LIM_162 GD_162 4 A_162).all (fun l => !goN Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 4 l 0) = true :=
  starts_of Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 4 A_162 R_162_0

theorem e162 : LB FU GOAL cols M_162 5 :=
  entry FU GOAL cols Q M_162 PA_162 Tg_162 Tn_162 LIM_162 GD_162 4 EL_162 A_162 ⟨e82, trivial⟩ d_162 n_162 s_162

def PA_163 : ℕ := 0x2044103030c0

def Tg_163 : ℕ := 0x3064183038c0

def Tn_163 : ℕ := 0x811040c0c30000000000000000

def LIM_163 : ℕ := 0x10

def GD_163 : ℕ := 0x10

def EL_163 : List (ℕ × ℕ) := [(M_83, 4)]

def A_163 : List Rec := [(0x1000008200000004000038c0, 0, 0), (0x10000800100000060003000c0, 0, 0), (0x80000040400000300000303800, 0, 0), (0x306418000000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_163 : datOK FU GOAL cols Q M_163 PA_163 Tg_163 Tn_163 LIM_163 GD_163 4 EL_163 A_163 = true := by
  decide +kernel

theorem n_163 : A_163.Nodup := by
  decide +kernel

def X_163 : List (List Rec × ℕ) := (startsN Q PA_163 LIM_163 GD_163 4 A_163).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_163_0 : (X_163.drop 0).all (fun c => !goN Q M_163 PA_163 Tg_163 Tn_163 LIM_163 GD_163 4 c.1 c.2) = true := by
  decide +kernel

theorem s_163 : (startsN Q PA_163 LIM_163 GD_163 4 A_163).all (fun l => !goN Q M_163 PA_163 Tg_163 Tn_163 LIM_163 GD_163 4 l 0) = true :=
  starts_of Q M_163 PA_163 Tg_163 Tn_163 LIM_163 GD_163 4 A_163 R_163_0

theorem e163 : LB FU GOAL cols M_163 5 :=
  entry FU GOAL cols Q M_163 PA_163 Tg_163 Tn_163 LIM_163 GD_163 4 EL_163 A_163 ⟨e83, trivial⟩ d_163 n_163 s_163

def PA_166 : ℕ := 0x381010281000528

def Tg_166 : ℕ := 0x3c3030381000738

def Tn_166 : ℕ := 0xe05060a850014a400000000000000

def LIM_166 : ℕ := 0

def GD_166 : ℕ := 0

def EL_166 : List (ℕ × ℕ) := []

def A_166 : List Rec := [(0x80000108003030381000738, 0, 0), (0xc00060005000027c0030001000038, 0, 0), (0xa05000005000403c3000001000700, 0, 0), (0x605060280000003c3030380000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_166 : datOK FU GOAL cols Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 EL_166 A_166 = true := by
  decide +kernel

theorem n_166 : A_166.Nodup := by
  decide +kernel

def X_166 : List (List Rec × ℕ) := (startsN Q PA_166 LIM_166 GD_166 5 A_166).map (fun l => (l, 0))

def X_166_0 : List (List Rec × ℕ) := kidsN Q M_166 PA_166 LIM_166 GD_166 4 (X_166.getD 0 ([], 0)).1 (X_166.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_166_0_2 : (X_166_0.drop 24).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_166_0_1 : ((X_166_0.drop 22).take 2).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 c.1 c.2) = true :=
  allF Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 (by decide +kernel)

theorem R_166_0_1 : (X_166_0.drop 22).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 c.1 c.2) = true :=
  all_step X_166_0 _ 22 2 C_166_0_1 R_166_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_166_0_0 : ((X_166_0.drop 0).take 22).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 c.1 c.2) = true :=
  allF Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 (by decide +kernel)

theorem R_166_0_0 : (X_166_0.drop 0).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 c.1 c.2) = true :=
  all_step X_166_0 _ 0 22 C_166_0_0 R_166_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_166_1 : (X_166.drop 1).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_166_0 : finN Tg_166 Tn_166 (X_166.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_166_0 : ((X_166.drop 0).take 1).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 c.1 c.2) = true :=
  split1 Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 4 X_166 0 F_166_0 R_166_0_0

theorem R_166_0 : (X_166.drop 0).all (fun c => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 c.1 c.2) = true :=
  all_step X_166 _ 0 1 C_166_0 R_166_1

theorem s_166 : (startsN Q PA_166 LIM_166 GD_166 5 A_166).all (fun l => !goN Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 l 0) = true :=
  starts_of Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 A_166 R_166_0

theorem e166 : LB FU GOAL cols M_166 6 :=
  entry FU GOAL cols Q M_166 PA_166 Tg_166 Tn_166 LIM_166 GD_166 5 EL_166 A_166 trivial d_166 n_166 s_166

def PA_170 : ℕ := 0x380c08060c00005

def Tg_170 : ℕ := 0x3c0c08060c00007

def Tn_170 : ℕ := 0xe0706038700243400000000000000

def LIM_170 : ℕ := 0x10

def GD_170 : ℕ := 0x10

def EL_170 : List (ℕ × ℕ) := [(M_54, 4)]

def A_170 : List Rec := [(0x200010200201000c08060c00007, 0, 0), (0xc00060005000027c0008000c00007, 0, 0), (0xa07000007002403c0c00000c00000, 0, 1), (0x605060280000003c0c08060000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_170 : datOK FU GOAL cols Q M_170 PA_170 Tg_170 Tn_170 LIM_170 GD_170 4 EL_170 A_170 = true := by
  decide +kernel

theorem n_170 : A_170.Nodup := by
  decide +kernel

def X_170 : List (List Rec × ℕ) := (startsN Q PA_170 LIM_170 GD_170 4 A_170).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_170_0 : (X_170.drop 0).all (fun c => !goN Q M_170 PA_170 Tg_170 Tn_170 LIM_170 GD_170 4 c.1 c.2) = true := by
  decide +kernel

theorem s_170 : (startsN Q PA_170 LIM_170 GD_170 4 A_170).all (fun l => !goN Q M_170 PA_170 Tg_170 Tn_170 LIM_170 GD_170 4 l 0) = true :=
  starts_of Q M_170 PA_170 Tg_170 Tn_170 LIM_170 GD_170 4 A_170 R_170_0

theorem e170 : LB FU GOAL cols M_170 5 :=
  entry FU GOAL cols Q M_170 PA_170 Tg_170 Tn_170 LIM_170 GD_170 4 EL_170 A_170 ⟨e54, trivial⟩ d_170 n_170 s_170

def PA_174 : ℕ := 0x3680300010a0018

def Tg_174 : ℕ := 0x3f80300010e0038

def Tn_174 : ℕ := 0xdb00ea00529006400000000000000

def LIM_174 : ℕ := 0x10

def GD_174 : ℕ := 0x10

def EL_174 : List (ℕ × ℕ) := [(M_110, 4)]

def A_174 : List Rec := [(0x80088000200040380300010e0038, 0, 0), (0xc00060005000027c0030001000038, 0, 0), (0x930000005090003f80000010e0000, 0, 0), (0x5b00ea000000003f8030000000000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_174 : datOK FU GOAL cols Q M_174 PA_174 Tg_174 Tn_174 LIM_174 GD_174 4 EL_174 A_174 = true := by
  decide +kernel

theorem n_174 : A_174.Nodup := by
  decide +kernel

def X_174 : List (List Rec × ℕ) := (startsN Q PA_174 LIM_174 GD_174 4 A_174).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_174_0 : (X_174.drop 0).all (fun c => !goN Q M_174 PA_174 Tg_174 Tn_174 LIM_174 GD_174 4 c.1 c.2) = true := by
  decide +kernel

theorem s_174 : (startsN Q PA_174 LIM_174 GD_174 4 A_174).all (fun l => !goN Q M_174 PA_174 Tg_174 Tn_174 LIM_174 GD_174 4 l 0) = true :=
  starts_of Q M_174 PA_174 Tg_174 Tn_174 LIM_174 GD_174 4 A_174 R_174_0

theorem e174 : LB FU GOAL cols M_174 5 :=
  entry FU GOAL cols Q M_174 PA_174 Tg_174 Tn_174 LIM_174 GD_174 4 EL_174 A_174 ⟨e110, trivial⟩ d_174 n_174 s_174

def PA_177 : ℕ := 0x2300718003600

def Tg_177 : ℕ := 0x3300798003f00

def Tn_177 : ℕ := 0x48c01c6050da8000000000000000

def LIM_177 : ℕ := 0

def GD_177 : ℕ := 0

def EL_177 : List (ℕ × ℕ) := []

def A_177 : List Rec := [(0x80104040c20000300418003800, 0, 0), (0x180000928003000780003f00, 0, 0), (0x48c0000050480003300000003f00, 0, 0), (0x4840042000000003300798000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_177 : datOK FU GOAL cols Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 EL_177 A_177 = true := by
  decide +kernel

theorem n_177 : A_177.Nodup := by
  decide +kernel

def X_177 : List (List Rec × ℕ) := (startsN Q PA_177 LIM_177 GD_177 3 A_177).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_177_1 : (X_177.drop 1).all (fun c => !goN Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_177_0 : ((X_177.drop 0).take 1).all (fun c => !goN Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 c.1 c.2) = true :=
  allF Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 (by decide +kernel)

theorem R_177_0 : (X_177.drop 0).all (fun c => !goN Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 c.1 c.2) = true :=
  all_step X_177 _ 0 1 C_177_0 R_177_1

theorem s_177 : (startsN Q PA_177 LIM_177 GD_177 3 A_177).all (fun l => !goN Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 l 0) = true :=
  starts_of Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 A_177 R_177_0

theorem e177 : LB FU GOAL cols M_177 4 :=
  entry FU GOAL cols Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 3 EL_177 A_177 trivial d_177 n_177 s_177

def PA_178 : ℕ := 0x344009800414003

def Tg_178 : ℕ := 0x3c4009800c1c007

def Tn_178 : ℕ := 0xd300660050d002c00000000000000

def LIM_178 : ℕ := 0

def GD_178 : ℕ := 0

def EL_178 : List (ℕ × ℕ) := []

def A_178 : List Rec := [(0x400004000804009800c1c007, 0, 0), (0xc00060005000027c0008000c00007, 0, 0), (0x930000005090003c4000000c1c000, 0, 0), (0x530062000000003c4009800000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_178 : datOK FU GOAL cols Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 EL_178 A_178 = true := by
  decide +kernel

theorem n_178 : A_178.Nodup := by
  decide +kernel

def X_178 : List (List Rec × ℕ) := (startsN Q PA_178 LIM_178 GD_178 5 A_178).map (fun l => (l, 0))

def X_178_0 : List (List Rec × ℕ) := kidsN Q M_178 PA_178 LIM_178 GD_178 4 (X_178.getD 0 ([], 0)).1 (X_178.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_178_0_2 : (X_178_0.drop 24).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_178_0_1 : ((X_178_0.drop 22).take 2).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 c.1 c.2) = true :=
  allF Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 (by decide +kernel)

theorem R_178_0_1 : (X_178_0.drop 22).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 c.1 c.2) = true :=
  all_step X_178_0 _ 22 2 C_178_0_1 R_178_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_178_0_0 : ((X_178_0.drop 0).take 22).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 c.1 c.2) = true :=
  allF Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 (by decide +kernel)

theorem R_178_0_0 : (X_178_0.drop 0).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 c.1 c.2) = true :=
  all_step X_178_0 _ 0 22 C_178_0_0 R_178_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_178_1 : (X_178.drop 1).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_178_0 : finN Tg_178 Tn_178 (X_178.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_178_0 : ((X_178.drop 0).take 1).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 c.1 c.2) = true :=
  split1 Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 4 X_178 0 F_178_0 R_178_0_0

theorem R_178_0 : (X_178.drop 0).all (fun c => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 c.1 c.2) = true :=
  all_step X_178 _ 0 1 C_178_0 R_178_1

theorem s_178 : (startsN Q PA_178 LIM_178 GD_178 5 A_178).all (fun l => !goN Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 l 0) = true :=
  starts_of Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 A_178 R_178_0

theorem e178 : LB FU GOAL cols M_178 6 :=
  entry FU GOAL cols Q M_178 PA_178 Tg_178 Tn_178 LIM_178 GD_178 5 EL_178 A_178 trivial d_178 n_178 s_178

def PA_181 : ℕ := 0x1c006e0002d00

def Tg_181 : ℕ := 0x3c007e0003f00

def Tn_181 : ℕ := 0x207001b8200b69000000000000000

def LIM_181 : ℕ := 0

def GD_181 : ℕ := 0

def EL_181 : List (ℕ × ℕ) := []

def A_181 : List Rec := [(0x200110200a21000c00460003800, 0, 0), (0x180000928003000780003f00, 0, 0), (0x20700000200240003c00000003f00, 0, 0), (0x20500028000000003c007e0000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_181 : datOK FU GOAL cols Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 EL_181 A_181 = true := by
  decide +kernel

theorem n_181 : A_181.Nodup := by
  decide +kernel

def X_181 : List (List Rec × ℕ) := (startsN Q PA_181 LIM_181 GD_181 3 A_181).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_181_1 : (X_181.drop 1).all (fun c => !goN Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_181_0 : ((X_181.drop 0).take 1).all (fun c => !goN Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 c.1 c.2) = true :=
  allF Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 (by decide +kernel)

theorem R_181_0 : (X_181.drop 0).all (fun c => !goN Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 c.1 c.2) = true :=
  all_step X_181 _ 0 1 C_181_0 R_181_1

theorem s_181 : (startsN Q PA_181 LIM_181 GD_181 3 A_181).all (fun l => !goN Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 l 0) = true :=
  starts_of Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 A_181 R_181_0

theorem e181 : LB FU GOAL cols M_181 4 :=
  entry FU GOAL cols Q M_181 PA_181 Tg_181 Tn_181 LIM_181 GD_181 3 EL_181 A_181 trivial d_181 n_181 s_181

def PA_182 : ℕ := 0x2c0078002b4000

def Tg_182 : ℕ := 0x3c0078003fc000

def Tn_182 : ℕ := 0x1b009e000ad014800000000000000

def LIM_182 : ℕ := 0

def GD_182 : ℕ := 0

def EL_182 : List (ℕ × ℕ) := []

def A_182 : List Rec := [(0x140008401080400780031c000, 0, 0), (0x80098000a00140380060003e0000, 0, 0), (0x1300000000900003c0000003fc000, 0, 0), (0x1b008a0000000003c007800000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_182 : datOK FU GOAL cols Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 EL_182 A_182 = true := by
  decide +kernel

theorem n_182 : A_182.Nodup := by
  decide +kernel

def X_182 : List (List Rec × ℕ) := (startsN Q PA_182 LIM_182 GD_182 3 A_182).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_182_1 : (X_182.drop 1).all (fun c => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_182_0 : ((X_182.drop 0).take 1).all (fun c => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 c.1 c.2) = true :=
  allF Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 (by decide +kernel)

theorem R_182_0 : (X_182.drop 0).all (fun c => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 c.1 c.2) = true :=
  all_step X_182 _ 0 1 C_182_0 R_182_1

theorem s_182 : (startsN Q PA_182 LIM_182 GD_182 3 A_182).all (fun l => !goN Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 l 0) = true :=
  starts_of Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 A_182 R_182_0

theorem e182 : LB FU GOAL cols M_182 4 :=
  entry FU GOAL cols Q M_182 PA_182 Tg_182 Tn_182 LIM_182 GD_182 3 EL_182 A_182 trivial d_182 n_182 s_182

def PA_186 : ℕ := 0x2db000001060300

def Tg_186 : ℕ := 0x3fb0000010e0700

def Tn_186 : ℕ := 0xb7d500005190c0000000000000000

def LIM_186 : ℕ := 0x10

def GD_186 : ℕ := 0x10

def EL_186 : List (ℕ × ℕ) := [(M_134, 4)]

def A_186 : List Rec := [(0x484000001008003b0000010e0700, 0, 0), (0xa05000005000403c3000001000700, 0, 0), (0x930000005090003f80000010e0000, 0, 0), (0x37d500000000003fb000000000000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_186 : datOK FU GOAL cols Q M_186 PA_186 Tg_186 Tn_186 LIM_186 GD_186 4 EL_186 A_186 = true := by
  decide +kernel

theorem n_186 : A_186.Nodup := by
  decide +kernel

def X_186 : List (List Rec × ℕ) := (startsN Q PA_186 LIM_186 GD_186 4 A_186).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_186_0 : (X_186.drop 0).all (fun c => !goN Q M_186 PA_186 Tg_186 Tn_186 LIM_186 GD_186 4 c.1 c.2) = true := by
  decide +kernel

theorem s_186 : (startsN Q PA_186 LIM_186 GD_186 4 A_186).all (fun l => !goN Q M_186 PA_186 Tg_186 Tn_186 LIM_186 GD_186 4 l 0) = true :=
  starts_of Q M_186 PA_186 Tg_186 Tn_186 LIM_186 GD_186 4 A_186 R_186_0

theorem e186 : LB FU GOAL cols M_186 5 :=
  entry FU GOAL cols Q M_186 PA_186 Tg_186 Tn_186 LIM_186 GD_186 4 EL_186 A_186 ⟨e134, trivial⟩ d_186 n_186 s_186

def PA_189 : ℕ := 0x267180000f0

def Tg_189 : ℕ := 0x367980000f8

def Tn_189 : ℕ := 0x80099c60a093c000000000000000

def LIM_189 : ℕ := 0

def GD_189 : ℕ := 0

def EL_189 : List (ℕ × ℕ) := []

def A_189 : List Rec := [(0x11040808300000064180000c0, 0, 0), (0x1800009280000307800000f8, 0, 0), (0x80098000a00140000360000000f8, 0, 0), (0x8008842000000000036798000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_189 : datOK FU GOAL cols Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 EL_189 A_189 = true := by
  decide +kernel

theorem n_189 : A_189.Nodup := by
  decide +kernel

def X_189 : List (List Rec × ℕ) := (startsN Q PA_189 LIM_189 GD_189 3 A_189).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_189_1 : (X_189.drop 1).all (fun c => !goN Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_189_0 : ((X_189.drop 0).take 1).all (fun c => !goN Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 c.1 c.2) = true :=
  allF Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 (by decide +kernel)

theorem R_189_0 : (X_189.drop 0).all (fun c => !goN Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 c.1 c.2) = true :=
  all_step X_189 _ 0 1 C_189_0 R_189_1

theorem s_189 : (startsN Q PA_189 LIM_189 GD_189 3 A_189).all (fun l => !goN Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 l 0) = true :=
  starts_of Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 A_189 R_189_0

theorem e189 : LB FU GOAL cols M_189 4 :=
  entry FU GOAL cols Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 3 EL_189 A_189 trivial d_189 n_189 s_189

def PA_190 : ℕ := 0x2c4cc0000c0c000

def Tg_190 : ℕ := 0x3c4cc0000c1c000

def Tn_190 : ℕ := 0xb373000070b240000000000000000

def LIM_190 : ℕ := 0x10

def GD_190 : ℕ := 0x10

def EL_190 : List (ℕ × ℕ) := [(M_54, 4)]

def A_190 : List Rec := [(0x220000202200004cc0000c1c000, 0, 0), (0xa07000007002403c0c00000c00000, 0, 1), (0x930000005090003c4000000c1c000, 0, 0), (0x335100000000003c4cc0000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_190 : datOK FU GOAL cols Q M_190 PA_190 Tg_190 Tn_190 LIM_190 GD_190 4 EL_190 A_190 = true := by
  decide +kernel

theorem n_190 : A_190.Nodup := by
  decide +kernel

def X_190 : List (List Rec × ℕ) := (startsN Q PA_190 LIM_190 GD_190 4 A_190).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_190_0 : (X_190.drop 0).all (fun c => !goN Q M_190 PA_190 Tg_190 Tn_190 LIM_190 GD_190 4 c.1 c.2) = true := by
  decide +kernel

theorem s_190 : (startsN Q PA_190 LIM_190 GD_190 4 A_190).all (fun l => !goN Q M_190 PA_190 Tg_190 Tn_190 LIM_190 GD_190 4 l 0) = true :=
  starts_of Q M_190 PA_190 Tg_190 Tn_190 LIM_190 GD_190 4 A_190 R_190_0

theorem e190 : LB FU GOAL cols M_190 5 :=
  entry FU GOAL cols Q M_190 PA_190 Tg_190 Tn_190 LIM_190 GD_190 4 EL_190 A_190 ⟨e54, trivial⟩ d_190 n_190 s_190

def PA_194 : ℕ := 0x1c3c000016c000

def Tg_194 : ℕ := 0x3c3c00003fc000

def Tn_194 : ℕ := 0x178f000005b480000000000000000

def LIM_194 : ℕ := 0

def GD_194 : ℕ := 0

def EL_194 : List (ℕ × ℕ) := []

def A_194 : List Rec := [(0xa00000424000043c000031c000, 0, 0), (0x48c00000504800383000003e0000, 0, 0), (0x1300000000900003c0000003fc000, 0, 0), (0x1785000000000003c3c0000000000, 0, 0)]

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

def PA_195 : ℕ := 0x281c00001c00900

def Tg_195 : ℕ := 0x3c3c00001c03f00

def Tn_195 : ℕ := 0xa0700000700240000000000000000

def LIM_195 : ℕ := 0x10

def GD_195 : ℕ := 0x10

def EL_195 : List (ℕ × ℕ) := [(M_54, 4)]

def A_195 : List Rec := [(0x200000200200000c00000c03800, 0, 0), (0x3000001003f00, 1, 0), (0x800000005000003c0000001c00000, 0, 0), (0x205000000000003c3c00000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_195 : datOK FU GOAL cols Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 EL_195 A_195 = true := by
  decide +kernel

theorem n_195 : A_195.Nodup := by
  decide +kernel

def X_195 : List (List Rec × ℕ) := (startsN Q PA_195 LIM_195 GD_195 4 A_195).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_195_0 : (X_195.drop 0).all (fun c => !goN Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 c.1 c.2) = true := by
  decide +kernel

theorem s_195 : (startsN Q PA_195 LIM_195 GD_195 4 A_195).all (fun l => !goN Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 l 0) = true :=
  starts_of Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 A_195 R_195_0

theorem e195 : LB FU GOAL cols M_195 5 :=
  entry FU GOAL cols Q M_195 PA_195 Tg_195 Tn_195 LIM_195 GD_195 4 EL_195 A_195 ⟨e54, trivial⟩ d_195 n_195 s_195

def PA_197 : ℕ := 0x3f80000005b

def Tg_197 : ℕ := 0x3f8000000ff

def Tn_197 : ℕ := 0x4800fe000a4016c00000000000000

def LIM_197 : ℕ := 0

def GD_197 : ℕ := 0

def EL_197 : List (ℕ × ℕ) := []

def A_197 : List Rec := [(0x140008401080000f8000000c7, 0, 0), (0x80098000a00140000360000000f8, 0, 0), (0x400060000000024000380000000ff, 0, 0), (0x4800ea0000000000003f800000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_197 : datOK FU GOAL cols Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 EL_197 A_197 = true := by
  decide +kernel

theorem n_197 : A_197.Nodup := by
  decide +kernel

def X_197 : List (List Rec × ℕ) := (startsN Q PA_197 LIM_197 GD_197 3 A_197).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_197_1 : (X_197.drop 1).all (fun c => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_197_0 : ((X_197.drop 0).take 1).all (fun c => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 c.1 c.2) = true :=
  allF Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 (by decide +kernel)

theorem R_197_0 : (X_197.drop 0).all (fun c => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 c.1 c.2) = true :=
  all_step X_197 _ 0 1 C_197_0 R_197_1

theorem s_197 : (startsN Q PA_197 LIM_197 GD_197 3 A_197).all (fun l => !goN Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 l 0) = true :=
  starts_of Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 A_197 R_197_0

theorem e197 : LB FU GOAL cols M_197 4 :=
  entry FU GOAL cols Q M_197 PA_197 Tg_197 Tn_197 LIM_197 GD_197 3 EL_197 A_197 trivial d_197 n_197 s_197

def PA_200 : ℕ := 0x10e0738

def Tg_200 : ℕ := 0x10e0738

def Tn_200 : ℕ := 0x800000805391ce400000000000000

def LIM_200 : ℕ := 0x10

def GD_200 : ℕ := 0x10

def EL_200 : List (ℕ × ℕ) := [(M_82, 4)]

def A_200 : List Rec := [(0x8003018c0000000010e0738, 0, 1), (0x8000008050014a400000001000738, 0, 0), (0x800000005290064000000010e0038, 0, 0), (0x800000005190c00000000010e0700, 0, 0)]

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
  entry FU GOAL cols Q M_200 PA_200 Tg_200 Tn_200 LIM_200 GD_200 4 EL_200 A_200 ⟨e82, trivial⟩ d_200 n_200 s_200

def PA_201 : ℕ := 0xb1b8c6

def Tg_201 : ℕ := 0xf1f8c7

def Tn_201 : ℕ := 0x2a15152c6e31800000000000000

def LIM_201 : ℕ := 0x10

def GD_201 : ℕ := 0x10

def EL_201 : List (ℕ × ℕ) := [(M_83, 4)]

def A_201 : List Rec := [(0x811040c0c300000000003038c0, 0, 1), (0x200110200a21000000000c038c7, 0, 0), (0x1400084010800000000f1c0c7, 0, 0), (0x2a0000242600000000000f1f800, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_201 : datOK FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 EL_201 A_201 = true := by
  decide +kernel

theorem n_201 : A_201.Nodup := by
  decide +kernel

def X_201 : List (List Rec × ℕ) := (startsN Q PA_201 LIM_201 GD_201 4 A_201).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_201_0 : (X_201.drop 0).all (fun c => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 c.1 c.2) = true := by
  decide +kernel

theorem s_201 : (startsN Q PA_201 LIM_201 GD_201 4 A_201).all (fun l => !goN Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 l 0) = true :=
  starts_of Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 A_201 R_201_0

theorem e201 : LB FU GOAL cols M_201 5 :=
  entry FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 EL_201 A_201 ⟨e83, trivial⟩ d_201 n_201 s_201

def PA_202 : ℕ := 0x1fb030180000000

def Tg_202 : ℕ := 0x3fb030380000000

def Tn_202 : ℕ := 0x7fd5ea6a800000000000000000000

def LIM_202 : ℕ := 0x10

def GD_202 : ℕ := 0x10

def EL_202 : List (ℕ × ℕ) := [(M_110, 4)]

def A_202 : List Rec := [(0xc84884200000003b030380000000, 0, 0), (0x605060280000003c3030380000000, 0, 0), (0x5b00ea000000003f8030000000000, 0, 1), (0x37d500000000003fb000000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_202 : datOK FU GOAL cols Q M_202 PA_202 Tg_202 Tn_202 LIM_202 GD_202 4 EL_202 A_202 = true := by
  decide +kernel

theorem n_202 : A_202.Nodup := by
  decide +kernel

def X_202 : List (List Rec × ℕ) := (startsN Q PA_202 LIM_202 GD_202 4 A_202).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_202_0 : (X_202.drop 0).all (fun c => !goN Q M_202 PA_202 Tg_202 Tn_202 LIM_202 GD_202 4 c.1 c.2) = true := by
  decide +kernel

theorem s_202 : (startsN Q PA_202 LIM_202 GD_202 4 A_202).all (fun l => !goN Q M_202 PA_202 Tg_202 Tn_202 LIM_202 GD_202 4 l 0) = true :=
  starts_of Q M_202 PA_202 Tg_202 Tn_202 LIM_202 GD_202 4 A_202 R_202_0

theorem e202 : LB FU GOAL cols M_202 5 :=
  entry FU GOAL cols Q M_202 PA_202 Tg_202 Tn_202 LIM_202 GD_202 4 EL_202 A_202 ⟨e110, trivial⟩ d_202 n_202 s_202

theorem e205 : LB FU GOAL cols M_205 4 :=
  LB_weak FU GOAL cols _ 4 4 (by decide) (LB_inh FU GOAL cols M_82 M_205 4 (by decide +kernel) e82)

def PA_209 : ℕ := 0x1c02dad

def Tg_209 : ℕ := 0x1c03fff

def Tn_209 : ℕ := 0x80200190700b6b400000000000000

def LIM_209 : ℕ := 0

def GD_209 : ℕ := 0

def EL_209 : List (ℕ × ℕ) := []

def A_209 : List Rec := [(0x200110200a21000000000c038c7, 0, 0), (0x180000928000000001003ff8, 0, 0), (0x80000000500002400000001c000ff, 0, 0), (0x80200000700240000000001c03f00, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_209 : datOK FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 EL_209 A_209 = true := by
  decide +kernel

theorem n_209 : A_209.Nodup := by
  decide +kernel

def X_209 : List (List Rec × ℕ) := (startsN Q PA_209 LIM_209 GD_209 3 A_209).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_209_1 : (X_209.drop 1).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_209_0 : ((X_209.drop 0).take 1).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 c.1 c.2) = true :=
  allF Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 (by decide +kernel)

theorem R_209_0 : (X_209.drop 0).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 c.1 c.2) = true :=
  all_step X_209 _ 0 1 C_209_0 R_209_1

theorem s_209 : (startsN Q PA_209 LIM_209 GD_209 3 A_209).all (fun l => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 l 0) = true :=
  starts_of Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 A_209 R_209_0

theorem e209 : LB FU GOAL cols M_209 4 :=
  entry FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 3 EL_209 A_209 trivial d_209 n_209 s_209

def PA_215 : ℕ := 0x16c03a800000000

def Tg_215 : ℕ := 0x3fc03f800000000

def Tn_215 : ℕ := 0x5b00ea00000000000000000000000

def LIM_215 : ℕ := 0x10

def GD_215 : ℕ := 0x10

def EL_215 : List (ℕ × ℕ) := [(M_110, 4)]

def A_215 : List Rec := [(0x400f800000000, 1, 0), (0x8008800000000038036000000000, 0, 0), (0x400060000000003c0038000000000, 0, 0), (0x130000000000003fc000000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_215 : datOK FU GOAL cols Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 EL_215 A_215 = true := by
  decide +kernel

theorem n_215 : A_215.Nodup := by
  decide +kernel

def X_215 : List (List Rec × ℕ) := (startsN Q PA_215 LIM_215 GD_215 4 A_215).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_215_0 : (X_215.drop 0).all (fun c => !goN Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 c.1 c.2) = true := by
  decide +kernel

theorem s_215 : (startsN Q PA_215 LIM_215 GD_215 4 A_215).all (fun l => !goN Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 l 0) = true :=
  starts_of Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 A_215 R_215_0

theorem e215 : LB FU GOAL cols M_215 5 :=
  entry FU GOAL cols Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 EL_215 A_215 ⟨e110, trivial⟩ d_215 n_215 s_215

def PA_217 : ℕ := 0x1d6db00

def Tg_217 : ℕ := 0x1ffff00

def Tn_217 : ℕ := 0x802a000075b6c0000000000000000

def LIM_217 : ℕ := 0

def GD_217 : ℕ := 0

def EL_217 : List (ℕ × ℕ) := []

def A_217 : List Rec := [(0x2a0000242600000000000f1f800, 0, 0), (0x800000504800000000013e3f00, 0, 0), (0x80200000700240000000001c03f00, 0, 0), (0x80000000509000000000001ffc000, 0, 0)]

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

def PA_219 : ℕ := 0xdf540000000000

def Tg_219 : ℕ := 0x3fffc0000000000

def Tn_219 : ℕ := 0x37d50000000000000000000000000

def LIM_219 : ℕ := 0x10

def GD_219 : ℕ := 0x10

def EL_219 : List (ℕ × ℕ) := [(M_134, 4)]

def A_219 : List Rec := [(0x4fc0000000000, 1, 0), (0x484000000000003b300000000000, 0, 0), (0x205000000000003c3c00000000000, 0, 0), (0x130000000000003fc000000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_219 : datOK FU GOAL cols Q M_219 PA_219 Tg_219 Tn_219 LIM_219 GD_219 4 EL_219 A_219 = true := by
  decide +kernel

theorem n_219 : A_219.Nodup := by
  decide +kernel

def X_219 : List (List Rec × ℕ) := (startsN Q PA_219 LIM_219 GD_219 4 A_219).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_219_0 : (X_219.drop 0).all (fun c => !goN Q M_219 PA_219 Tg_219 Tn_219 LIM_219 GD_219 4 c.1 c.2) = true := by
  decide +kernel

theorem s_219 : (startsN Q PA_219 LIM_219 GD_219 4 A_219).all (fun l => !goN Q M_219 PA_219 Tg_219 Tn_219 LIM_219 GD_219 4 l 0) = true :=
  starts_of Q M_219 PA_219 Tg_219 Tn_219 LIM_219 GD_219 4 A_219 R_219_0

theorem e219 : LB FU GOAL cols M_219 5 :=
  entry FU GOAL cols Q M_219 PA_219 Tg_219 Tn_219 LIM_219 GD_219 4 EL_219 A_219 ⟨e134, trivial⟩ d_219 n_219 s_219

def PA_220 : ℕ := 0x3fb0303810e0738

def Tg_220 : ℕ := 0x3fb0303810e0738

def Tn_220 : ℕ := 0xffd5eaead391ce400000000000000

def LIM_220 : ℕ := 0x139ce5294a51

def GD_220 : ℕ := 0x108421084210

def EL_220 : List (ℕ × ℕ) := [(M_166, 6), (M_202, 5), (M_200, 5), (M_186, 5), (M_174, 5), (M_162, 5), (M_82, 4), (M_110, 4), (M_134, 4)]

def A_220 : List Rec := [(0xc8488c203018c03b0303810e0738, 0, 0x42000000), (0xe05060a850014a7c3030381000738, 0, 1), (0xdb00ea005290067f80300010e0038, 0, 0x800100000), (0xb7d500005190c03fb0000010e0700, 0, 0x10000008000), (0x7fd5ea6a8000003fb030380000000, 0x40000400, 0x10800000020)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_220 : datOK FU GOAL cols Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 EL_220 A_220 = true := by
  decide +kernel

theorem n_220 : A_220.Nodup := by
  decide +kernel

def X_220 : List (List Rec × ℕ) := (startsN Q PA_220 LIM_220 GD_220 7 A_220).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_220_1 : (X_220.drop 1).all (fun c => !goN Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_220_0 : ((X_220.drop 0).take 1).all (fun c => !goN Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 c.1 c.2) = true :=
  allF Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 (by decide +kernel)

theorem R_220_0 : (X_220.drop 0).all (fun c => !goN Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 c.1 c.2) = true :=
  all_step X_220 _ 0 1 C_220_0 R_220_1

theorem s_220 : (startsN Q PA_220 LIM_220 GD_220 7 A_220).all (fun l => !goN Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 l 0) = true :=
  starts_of Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 A_220 R_220_0

theorem e220 : LB FU GOAL cols M_220 8 :=
  entry FU GOAL cols Q M_220 PA_220 Tg_220 Tn_220 LIM_220 GD_220 7 EL_220 A_220 ⟨e166, e202, e200, e186, e174, e162, e82, e110, e134, trivial⟩ d_220 n_220 s_220

def PA_221 : ℕ := 0xa85454b1b8c6

def Tg_221 : ℕ := 0x4fcfc7ef1f8c7

def Tn_221 : ℕ := 0x2a15152c6e31800000000000000

def LIM_221 : ℕ := 0x10

def GD_221 : ℕ := 0x10

def EL_221 : List (ℕ × ℕ) := [(M_201, 5)]

def A_221 : List Rec := [(0x811040c0c300003064183038c0, 0, 0), (0x200110200a21000c08460c038c7, 0, 0), (0x140008401080400f800f1c0c7, 0, 0), (0x2a0000242600004fc0000f1f800, 0, 0), (0x4fcfc7e000000, 1, 0)]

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
  entry FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 5 EL_221 A_221 ⟨e201, trivial⟩ d_221 n_221 s_221

def PA_222 : ℕ := 0x3c4cc9866c1c007

def Tg_222 : ℕ := 0x3c4cc9866c1c007

def Tn_222 : ℕ := 0xf3736639f0f243c00000000000000

def LIM_222 : ℕ := 0x9ca51

def GD_222 : ℕ := 0x84210

def EL_222 : List (ℕ × ℕ) := [(M_178, 6), (M_190, 5), (M_170, 5), (M_54, 4)]

def A_222 : List Rec := [(0x220411206201804cc9866c1c007, 0, 0), (0xe07060387002437c0c08060c00007, 0, 0x8400), (0xd300660050d002fc4009800c1c007, 0, 1), (0xb373000070b2403c4cc0000c1c000, 0, 0x8020), (0x735162288000003c4cc9866000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_222 : datOK FU GOAL cols Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 EL_222 A_222 = true := by
  decide +kernel

theorem n_222 : A_222.Nodup := by
  decide +kernel

def X_222 : List (List Rec × ℕ) := (startsN Q PA_222 LIM_222 GD_222 7 A_222).map (fun l => (l, 0))

def X_222_0 : List (List Rec × ℕ) := kidsN Q M_222 PA_222 LIM_222 GD_222 6 (X_222.getD 0 ([], 0)).1 (X_222.getD 0 ([], 0)).2

def X_222_0_4 : List (List Rec × ℕ) := kidsN Q M_222 PA_222 LIM_222 GD_222 5 (X_222_0.getD 4 ([], 0)).1 (X_222_0.getD 4 ([], 0)).2

def X_222_0_5 : List (List Rec × ℕ) := kidsN Q M_222 PA_222 LIM_222 GD_222 5 (X_222_0.getD 5 ([], 0)).1 (X_222_0.getD 5 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_222_0_5_3 : (X_222_0_5.drop 23).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_5_2 : ((X_222_0_5.drop 18).take 5).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 (by decide +kernel)

theorem R_222_0_5_2 : (X_222_0_5.drop 18).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  all_step X_222_0_5 _ 18 5 C_222_0_5_2 R_222_0_5_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_5_1 : ((X_222_0_5.drop 11).take 7).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 (by decide +kernel)

theorem R_222_0_5_1 : (X_222_0_5.drop 11).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  all_step X_222_0_5 _ 11 7 C_222_0_5_1 R_222_0_5_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_5_0 : ((X_222_0_5.drop 0).take 11).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 (by decide +kernel)

theorem R_222_0_5_0 : (X_222_0_5.drop 0).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  all_step X_222_0_5 _ 0 11 C_222_0_5_0 R_222_0_5_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_222_0_4_3 : (X_222_0_4.drop 27).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_4_2 : ((X_222_0_4.drop 26).take 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 (by decide +kernel)

theorem R_222_0_4_2 : (X_222_0_4.drop 26).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  all_step X_222_0_4 _ 26 1 C_222_0_4_2 R_222_0_4_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_4_1 : ((X_222_0_4.drop 18).take 8).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 (by decide +kernel)

theorem R_222_0_4_1 : (X_222_0_4.drop 18).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  all_step X_222_0_4 _ 18 8 C_222_0_4_1 R_222_0_4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_4_0 : ((X_222_0_4.drop 0).take 18).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 (by decide +kernel)

theorem R_222_0_4_0 : (X_222_0_4.drop 0).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 c.1 c.2) = true :=
  all_step X_222_0_4 _ 0 18 C_222_0_4_0 R_222_0_4_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_222_0_8 : (X_222_0.drop 12).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_7 : ((X_222_0.drop 10).take 2).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 (by decide +kernel)

theorem R_222_0_7 : (X_222_0.drop 10).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 10 2 C_222_0_7 R_222_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_6 : ((X_222_0.drop 8).take 2).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 (by decide +kernel)

theorem R_222_0_6 : (X_222_0.drop 8).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 8 2 C_222_0_6 R_222_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_5 : ((X_222_0.drop 7).take 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 (by decide +kernel)

theorem R_222_0_5 : (X_222_0.drop 7).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 7 1 C_222_0_5 R_222_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_4 : ((X_222_0.drop 6).take 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 (by decide +kernel)

theorem R_222_0_4 : (X_222_0.drop 6).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 6 1 C_222_0_4 R_222_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_222_0_3 : finN Tg_222 Tn_222 (X_222_0.getD 5 ([], 0)).1 = false := by
  decide +kernel

theorem C_222_0_3 : ((X_222_0.drop 5).take 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  split1 Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 X_222_0 5 F_222_0_3 R_222_0_5_0

theorem R_222_0_3 : (X_222_0.drop 5).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 5 1 C_222_0_3 R_222_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_222_0_2 : finN Tg_222 Tn_222 (X_222_0.getD 4 ([], 0)).1 = false := by
  decide +kernel

theorem C_222_0_2 : ((X_222_0.drop 4).take 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  split1 Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 5 X_222_0 4 F_222_0_2 R_222_0_4_0

theorem R_222_0_2 : (X_222_0.drop 4).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 4 1 C_222_0_2 R_222_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_1 : ((X_222_0.drop 2).take 2).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 (by decide +kernel)

theorem R_222_0_1 : (X_222_0.drop 2).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 2 2 C_222_0_1 R_222_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_222_0_0 : ((X_222_0.drop 0).take 2).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  allF Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 (by decide +kernel)

theorem R_222_0_0 : (X_222_0.drop 0).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 c.1 c.2) = true :=
  all_step X_222_0 _ 0 2 C_222_0_0 R_222_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_222_1 : (X_222.drop 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_222_0 : finN Tg_222 Tn_222 (X_222.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_222_0 : ((X_222.drop 0).take 1).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 c.1 c.2) = true :=
  split1 Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 6 X_222 0 F_222_0 R_222_0_0

theorem R_222_0 : (X_222.drop 0).all (fun c => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 c.1 c.2) = true :=
  all_step X_222 _ 0 1 C_222_0 R_222_1

theorem s_222 : (startsN Q PA_222 LIM_222 GD_222 7 A_222).all (fun l => !goN Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 l 0) = true :=
  starts_of Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 A_222 R_222_0

theorem e222 : LB FU GOAL cols M_222 8 :=
  entry FU GOAL cols Q M_222 PA_222 Tg_222 Tn_222 LIM_222 GD_222 7 EL_222 A_222 ⟨e178, e190, e170, e54, trivial⟩ d_222 n_222 s_222

def PA_223 : ℕ := 0x323267183c36f0

def Tg_223 : ℕ := 0x3b3367993e3ff8

def Tn_223 : ℕ := 0xc8c99c60f0dbc000000000000000

def LIM_223 : ℕ := 0x25294a31

def GD_223 : ℕ := 0x21084210

def EL_223 : List (ℕ × ℕ) := [(M_163, 5), (M_162, 5), (M_205, 4), (M_189, 4), (M_177, 4), (M_83, 4)]

def A_223 : List Rec := [(0x811040c0c300003064183038c0, 0x20, 0x2000001), (0x180000928003030781003ff8, 0, 0), (0x80098000a00140380360013e00f8, 0x100000, 0), (0x48c000005048003b3000013e3f00, 0x8000, 0), (0xc84884200000003b336798000000, 0x2000400, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_223 : datOK FU GOAL cols Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 EL_223 A_223 = true := by
  decide +kernel

theorem n_223 : A_223.Nodup := by
  decide +kernel

def X_223 : List (List Rec × ℕ) := (startsN Q PA_223 LIM_223 GD_223 6 A_223).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_1 : (X_223.drop 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0 : ((X_223.drop 0).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0 : (X_223.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223 _ 0 1 C_223_0 R_223_1

theorem s_223 : (startsN Q PA_223 LIM_223 GD_223 6 A_223).all (fun l => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 l 0) = true :=
  starts_of Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 A_223 R_223_0

theorem e223 : LB FU GOAL cols M_223 7 :=
  entry FU GOAL cols Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 EL_223 A_223 ⟨e163, e162, e205, e189, e177, e83, trivial⟩ d_223 n_223 s_223

def PA_224 : ℕ := 0x3c3c781e3fc000

def Tg_224 : ℕ := 0x3c3c781e3fc000

def Tn_224 : ℕ := 0x1f8f9e478ff494800000000000000

def LIM_224 : ℕ := 0x10

def GD_224 : ℕ := 0x10

def EL_224 : List (ℕ × ℕ) := [(M_194, 4)]

def A_224 : List Rec := [(0xa14050c64108043c781e31c000, 0, 0), (0xc8c98460f04940383060183e0000, 0, 0), (0x1b009e000ad01483c0078003fc000, 0, 0), (0x178f000005b48003c3c00003fc000, 0, 1), (0x1f858a4280000003c3c781e000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_224 : datOK FU GOAL cols Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 4 EL_224 A_224 = true := by
  decide +kernel

theorem n_224 : A_224.Nodup := by
  decide +kernel

def X_224 : List (List Rec × ℕ) := (startsN Q PA_224 LIM_224 GD_224 4 A_224).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_224_0 : (X_224.drop 0).all (fun c => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 4 c.1 c.2) = true := by
  decide +kernel

theorem s_224 : (startsN Q PA_224 LIM_224 GD_224 4 A_224).all (fun l => !goN Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 4 l 0) = true :=
  starts_of Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 4 A_224 R_224_0

theorem e224 : LB FU GOAL cols M_224 5 :=
  entry FU GOAL cols Q M_224 PA_224 Tg_224 Tn_224 LIM_224 GD_224 4 EL_224 A_224 ⟨e194, trivial⟩ d_224 n_224 s_224

def PA_225 : ℕ := 0x381c186e1c02dad

def Tg_225 : ℕ := 0x3c3c387e1c03fff

def Tn_225 : ℕ := 0xe07061b8700b6b400000000000000

def LIM_225 : ℕ := 0x10

def GD_225 : ℕ := 0x10

def EL_225 : List (ℕ × ℕ) := [(M_166, 6)]

def A_225 : List Rec := [(0x200110200a21000c08460c038c7, 1, 0), (0x180000928003030781003ff8, 0, 0), (0xc00060005000027c0038001c000ff, 0, 0), (0xa07000007002403c3c00001c03f00, 0, 0), (0x605060280000003c3c387e0000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_225 : datOK FU GOAL cols Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 6 EL_225 A_225 = true := by
  decide +kernel

theorem n_225 : A_225.Nodup := by
  decide +kernel

def X_225 : List (List Rec × ℕ) := (startsN Q PA_225 LIM_225 GD_225 6 A_225).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_225_0 : (X_225.drop 0).all (fun c => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 6 c.1 c.2) = true := by
  decide +kernel

theorem s_225 : (startsN Q PA_225 LIM_225 GD_225 6 A_225).all (fun l => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 6 l 0) = true :=
  starts_of Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 6 A_225 R_225_0

theorem e225 : LB FU GOAL cols M_225 7 :=
  entry FU GOAL cols Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 6 EL_225 A_225 ⟨e166, trivial⟩ d_225 n_225 s_225

def PA_226 : ℕ := 0x3fc07fe003f00

def Tg_226 : ℕ := 0x3fc07fe003f00

def Tn_226 : ℕ := 0x24ff01ffa52fe9000000000000000

def LIM_226 : ℕ := 0x10

def GD_226 : ℕ := 0x10

def EL_226 : List (ℕ × ℕ) := [(M_181, 4)]

def A_226 : List Rec := [(0x2a0115242e21000fc047e003800, 0, 0), (0x48c01c6050da8003300798003f00, 0, 0), (0x207001b8200b69003c007e0003f00, 0, 1), (0x24ff00002526c0003fc0000003f00, 0, 0), (0x24d5006a800000003fc07fe000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_226 : datOK FU GOAL cols Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 4 EL_226 A_226 = true := by
  decide +kernel

theorem n_226 : A_226.Nodup := by
  decide +kernel

def X_226 : List (List Rec × ℕ) := (startsN Q PA_226 LIM_226 GD_226 4 A_226).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_226_0 : (X_226.drop 0).all (fun c => !goN Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 4 c.1 c.2) = true := by
  decide +kernel

theorem s_226 : (startsN Q PA_226 LIM_226 GD_226 4 A_226).all (fun l => !goN Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 4 l 0) = true :=
  starts_of Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 4 A_226 R_226_0

theorem e226 : LB FU GOAL cols M_226 5 :=
  entry FU GOAL cols Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 4 EL_226 A_226 ⟨e181, trivial⟩ d_226 n_226 s_226

def PA_227 : ℕ := 0x36c03f8016b405b

def Tg_227 : ℕ := 0x3fc03f801ffc0ff

def Tn_227 : ℕ := 0xdb00fe005ad016c00000000000000

def LIM_227 : ℕ := 0x10

def GD_227 : ℕ := 0x10

def EL_227 : List (ℕ × ℕ) := [(M_178, 6)]

def A_227 : List Rec := [(0x140008401080400f800f1c0c7, 0, 0), (0x80098000a00140380360013e00f8, 1, 0), (0xc00060005000027c0038001c000ff, 0, 0), (0x930000005090003fc000001ffc000, 0, 0), (0x5b00ea000000003fc03f800000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_227 : datOK FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 EL_227 A_227 = true := by
  decide +kernel

theorem n_227 : A_227.Nodup := by
  decide +kernel

def X_227 : List (List Rec × ℕ) := (startsN Q PA_227 LIM_227 GD_227 6 A_227).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_227_0 : (X_227.drop 0).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 c.1 c.2) = true := by
  decide +kernel

theorem s_227 : (startsN Q PA_227 LIM_227 GD_227 6 A_227).all (fun l => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 l 0) = true :=
  starts_of Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 A_227 R_227_0

theorem e227 : LB FU GOAL cols M_227 7 :=
  entry FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 EL_227 A_227 ⟨e178, trivial⟩ d_227 n_227 s_227

def PA_228 : ℕ := 0x3fffe0000ff

def Tg_228 : ℕ := 0x3fffe0000ff

def Tn_228 : ℕ := 0x4800ffff8a493fc00000000000000

def LIM_228 : ℕ := 0x10

def GD_228 : ℕ := 0x10

def EL_228 : List (ℕ × ℕ) := [(M_197, 4)]

def A_228 : List Rec := [(0x151508483180000fc7e0000c7, 0, 0), (0x80099c60a093c0000367980000f8, 0, 0), (0x400061b800092b4000387e00000ff, 0, 0), (0x4800fe000a4016c0003f8000000ff, 0, 1), (0x4800ea6a80000000003fffe000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_228 : datOK FU GOAL cols Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 4 EL_228 A_228 = true := by
  decide +kernel

theorem n_228 : A_228.Nodup := by
  decide +kernel

def X_228 : List (List Rec × ℕ) := (startsN Q PA_228 LIM_228 GD_228 4 A_228).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_228_0 : (X_228.drop 0).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 4 c.1 c.2) = true := by
  decide +kernel

theorem s_228 : (startsN Q PA_228 LIM_228 GD_228 4 A_228).all (fun l => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 4 l 0) = true :=
  starts_of Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 4 A_228 R_228_0

theorem e228 : LB FU GOAL cols M_228 5 :=
  entry FU GOAL cols Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 4 EL_228 A_228 ⟨e197, trivial⟩ d_228 n_228 s_228

def PA_229 : ℕ := 0x2dffc0001d6db00

def Tg_229 : ℕ := 0x3fffc0001ffff00

def Tn_229 : ℕ := 0xb7ff000075b6c0000000000000000

def LIM_229 : ℕ := 0x9ce7394a52

def GD_229 : ℕ := 0x8421084210

def EL_229 : List (ℕ × ℕ) := [(M_219, 5), (M_195, 5), (M_190, 5), (M_186, 5), (M_134, 4), (M_217, 4), (M_194, 4), (M_54, 4)]

def A_229 : List Rec := [(0x2a0000242600004fc0000f1f800, 0x108000, 0), (0x48c000005048003b3000013e3f00, 0x800000400, 0), (0xa07000007002403c3c00001c03f00, 0x40000000, 0x800000020), (0x930000005090003fc000001ffc000, 0, 0), (0x37d500000000003fffc0000000000, 0x2000000, 0x100001)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_229 : datOK FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 EL_229 A_229 = true := by
  decide +kernel

theorem n_229 : A_229.Nodup := by
  decide +kernel

def X_229 : List (List Rec × ℕ) := (startsN Q PA_229 LIM_229 GD_229 7 A_229).map (fun l => (l, 0))

def X_229_0 : List (List Rec × ℕ) := kidsN Q M_229 PA_229 LIM_229 GD_229 6 (X_229.getD 0 ([], 0)).1 (X_229.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_229_0_3 : (X_229_0.drop 12).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_229_0_2 : ((X_229_0.drop 5).take 7).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  allF Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 (by decide +kernel)

theorem R_229_0_2 : (X_229_0.drop 5).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  all_step X_229_0 _ 5 7 C_229_0_2 R_229_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_229_0_1 : ((X_229_0.drop 3).take 2).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  allF Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 (by decide +kernel)

theorem R_229_0_1 : (X_229_0.drop 3).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  all_step X_229_0 _ 3 2 C_229_0_1 R_229_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_229_0_0 : ((X_229_0.drop 0).take 3).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  allF Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 (by decide +kernel)

theorem R_229_0_0 : (X_229_0.drop 0).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 c.1 c.2) = true :=
  all_step X_229_0 _ 0 3 C_229_0_0 R_229_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_229_1 : (X_229.drop 1).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_229_0 : finN Tg_229 Tn_229 (X_229.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_229_0 : ((X_229.drop 0).take 1).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 c.1 c.2) = true :=
  split1 Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 X_229 0 F_229_0 R_229_0_0

theorem R_229_0 : (X_229.drop 0).all (fun c => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 c.1 c.2) = true :=
  all_step X_229 _ 0 1 C_229_0 R_229_1

theorem s_229 : (startsN Q PA_229 LIM_229 GD_229 7 A_229).all (fun l => !goN Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 l 0) = true :=
  starts_of Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 A_229 R_229_0

theorem e229 : LB FU GOAL cols M_229 8 :=
  entry FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 7 EL_229 A_229 ⟨e219, e195, e190, e186, e134, e217, e194, e54, trivial⟩ d_229 n_229 s_229

def PA_230 : ℕ := 0x1ffffff

def Tg_230 : ℕ := 0x1ffffff

def Tn_230 : ℕ := 0x802a15957fffffc00000000000000

def LIM_230 : ℕ := 0x1294a31

def GD_230 : ℕ := 0x1084210

def EL_230 : List (ℕ × ℕ) := [(M_201, 5), (M_200, 5), (M_82, 4), (M_217, 4), (M_209, 4)]

def A_230 : List Rec := [(0x2a15152c6e31800000000f1f8c7, 0x420, 1), (0x811840f0dbc0000000013e3ff8, 0, 0x400), (0x80200190700b6b400000001c03fff, 0, 0x100000), (0x800014005ad016c00000001ffc0ff, 0, 0), (0x802a000075b6c0000000001ffff00, 0, 0x8000)]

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
  entry FU GOAL cols Q M_230 PA_230 Tg_230 Tn_230 LIM_230 GD_230 6 EL_230 A_230 ⟨e201, e200, e82, e217, e209, trivial⟩ d_230 n_230 s_230

def PA_231 : ℕ := 0x1ff57a9aa000000

def Tg_231 : ℕ := 0x3fffffffe000000

def Tn_231 : ℕ := 0x7fd5ea6a800000000000000000000

def LIM_231 : ℕ := 0x10

def GD_231 : ℕ := 0x10

def EL_231 : List (ℕ × ℕ) := [(M_219, 5)]

def A_231 : List Rec := [(0x4fcfc7e000000, 0, 0), (0xc84884200000003b336798000000, 0, 0), (0x605060280000003c3c387e0000000, 0, 0), (0x5b00ea000000003fc03f800000000, 0, 0), (0x37d500000000003fffc0000000000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_231 : datOK FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 EL_231 A_231 = true := by
  decide +kernel

theorem n_231 : A_231.Nodup := by
  decide +kernel

def X_231 : List (List Rec × ℕ) := (startsN Q PA_231 LIM_231 GD_231 5 A_231).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0 : (X_231.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

theorem s_231 : (startsN Q PA_231 LIM_231 GD_231 5 A_231).all (fun l => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 l 0) = true :=
  starts_of Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 A_231 R_231_0

theorem e231 : LB FU GOAL cols M_231 6 :=
  entry FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 EL_231 A_231 ⟨e219, trivial⟩ d_231 n_231 s_231

def PA_top : ℕ := 0x3ffffffffffffff

def Tg_top : ℕ := 0x3ffffffffffffff

def Tn_top : ℕ := 0xffffffffffffffc00000000000000

def LIM_top : ℕ := 0x5ad6b5ad6b5ad6b5ab5ad6b5ad6b5ad6b5ad294a4e739ca52

def GD_top : ℕ := 0x4210842108421084210842108421084210842108421084210

def EL_top : List (ℕ × ℕ) := [(M_220, 8), (M_229, 8), (M_222, 8), (M_230, 7), (M_227, 7), (M_225, 7), (M_223, 7), (M_166, 6), (M_221, 6), (M_178, 6), (M_231, 6), (M_190, 5), (M_186, 5), (M_174, 5), (M_195, 5), (M_170, 5), (M_200, 5), (M_201, 5), (M_202, 5), (M_163, 5), (M_228, 5), (M_226, 5), (M_224, 5), (M_219, 5), (M_215, 5), (M_162, 5), (M_197, 4), (M_182, 4), (M_181, 4), (M_54, 4), (M_177, 4), (M_189, 4), (M_194, 4), (M_110, 4), (M_217, 4), (M_134, 4), (M_209, 4), (M_82, 4), (M_83, 4)]

def A_top : List Rec := [(0x2a15152c6e31804fcfc7ef1f8c7, 0x20080200000000020000000040100021000000800000001, 0x400000000000000000000000802000000000010000000000), (0xc8c99c60f0dbc03b3367993e3ff8, 0x2000000000000000008000080200000000400, 0x420000000840000020000000800000000000000040000000), (0xe07061b8700b6b7c3c387e1c03fff, 0x10000008000004000000000000000000000000000, 0x1000000002100000000000000008400000000802000000), (0xdb00fe005ad016ffc03f801ffc0ff, 0x40100000000200000000000000000000000000, 0x200000008401000000000000020000200000100000), (0xb7ff000075b6c03fffc0001ffff00, 0x800000400000010000000000000000000000000, 0x84010002000000080000000000401080000000000020), (0x7fd5ea6a8000003fffffffe000000, 0x421004000000000000000000002100000000000000008000, 0x80200000000001080000040000000004000000000000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel

theorem n_top : A_top.Nodup := by
  decide +kernel

def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))

def X_top_0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 9 (X_top.getD 0 ([], 0)).1 (X_top.getD 0 ([], 0)).2

def X_top_0_0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 0 ([], 0)).1 (X_top_0.getD 0 ([], 0)).2

def X_top_0_0_0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_0.getD 0 ([], 0)).1 (X_top_0_0.getD 0 ([], 0)).2

def X_top_0_1 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 1 ([], 0)).1 (X_top_0.getD 1 ([], 0)).2

def X_top_0_4 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 4 ([], 0)).1 (X_top_0.getD 4 ([], 0)).2

def X_top_0_5 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 5 ([], 0)).1 (X_top_0.getD 5 ([], 0)).2

def X_top_0_6 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 6 ([], 0)).1 (X_top_0.getD 6 ([], 0)).2

def X_top_0_8 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 8 ([], 0)).1 (X_top_0.getD 8 ([], 0)).2

def X_top_0_13 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 13 ([], 0)).1 (X_top_0.getD 13 ([], 0)).2

def X_top_0_14 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 14 ([], 0)).1 (X_top_0.getD 14 ([], 0)).2

def X_top_0_15 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 15 ([], 0)).1 (X_top_0.getD 15 ([], 0)).2

def X_top_0_15_0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_15.getD 0 ([], 0)).1 (X_top_0_15.getD 0 ([], 0)).2

def X_top_0_15_3 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_15.getD 3 ([], 0)).1 (X_top_0_15.getD 3 ([], 0)).2

def X_top_0_15_32 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_15.getD 32 ([], 0)).1 (X_top_0_15.getD 32 ([], 0)).2

def X_top_0_15_45 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_15.getD 45 ([], 0)).1 (X_top_0_15.getD 45 ([], 0)).2

def X_top_0_17 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 17 ([], 0)).1 (X_top_0.getD 17 ([], 0)).2

def X_top_0_18 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 18 ([], 0)).1 (X_top_0.getD 18 ([], 0)).2

def X_top_0_19 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 19 ([], 0)).1 (X_top_0.getD 19 ([], 0)).2

def X_top_0_20 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 20 ([], 0)).1 (X_top_0.getD 20 ([], 0)).2

def X_top_0_21 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 21 ([], 0)).1 (X_top_0.getD 21 ([], 0)).2

def X_top_0_21_10 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_21.getD 10 ([], 0)).1 (X_top_0_21.getD 10 ([], 0)).2

def X_top_0_23 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 23 ([], 0)).1 (X_top_0.getD 23 ([], 0)).2

def X_top_0_25 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 25 ([], 0)).1 (X_top_0.getD 25 ([], 0)).2

def X_top_0_25_0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 0 ([], 0)).1 (X_top_0_25.getD 0 ([], 0)).2

def X_top_0_25_3 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 3 ([], 0)).1 (X_top_0_25.getD 3 ([], 0)).2

def X_top_0_25_15 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 15 ([], 0)).1 (X_top_0_25.getD 15 ([], 0)).2

def X_top_0_25_18 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 18 ([], 0)).1 (X_top_0_25.getD 18 ([], 0)).2

def X_top_0_25_27 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 27 ([], 0)).1 (X_top_0_25.getD 27 ([], 0)).2

def X_top_0_25_29 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 29 ([], 0)).1 (X_top_0_25.getD 29 ([], 0)).2

def X_top_0_25_38 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 38 ([], 0)).1 (X_top_0_25.getD 38 ([], 0)).2

def X_top_0_25_48 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_25.getD 48 ([], 0)).1 (X_top_0_25.getD 48 ([], 0)).2

def X_top_0_27 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 27 ([], 0)).1 (X_top_0.getD 27 ([], 0)).2

def X_top_0_28 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 28 ([], 0)).1 (X_top_0.getD 28 ([], 0)).2

def X_top_0_29 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 29 ([], 0)).1 (X_top_0.getD 29 ([], 0)).2

def X_top_0_31 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 31 ([], 0)).1 (X_top_0.getD 31 ([], 0)).2

def X_top_0_32 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_0.getD 32 ([], 0)).1 (X_top_0.getD 32 ([], 0)).2

def X_top_0_32_19 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_32.getD 19 ([], 0)).1 (X_top_0_32.getD 19 ([], 0)).2

def X_top_0_32_26 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 7 (X_top_0_32.getD 26 ([], 0)).1 (X_top_0_32.getD 26 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_32_26_1 : (X_top_0_32_26.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_26_0 : ((X_top_0_32_26.drop 0).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_32_26_0 : (X_top_0_32_26.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_32_26 _ 0 12 C_top_0_32_26_0 R_top_0_32_26_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_32_19_2 : (X_top_0_32_19.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_19_1 : ((X_top_0_32_19.drop 8).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_32_19_1 : (X_top_0_32_19.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_32_19 _ 8 2 C_top_0_32_19_1 R_top_0_32_19_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_19_0 : ((X_top_0_32_19.drop 0).take 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_32_19_0 : (X_top_0_32_19.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_32_19 _ 0 8 C_top_0_32_19_0 R_top_0_32_19_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_32_7 : (X_top_0_32.drop 28).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_6 : ((X_top_0_32.drop 27).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_32_6 : (X_top_0_32.drop 27).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 27 1 C_top_0_32_6 R_top_0_32_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_32_5 : finN Tg_top Tn_top (X_top_0_32.getD 26 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_32_5 : ((X_top_0_32.drop 26).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_32 26 F_top_0_32_5 R_top_0_32_26_0

theorem R_top_0_32_5 : (X_top_0_32.drop 26).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 26 1 C_top_0_32_5 R_top_0_32_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_4 : ((X_top_0_32.drop 20).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_32_4 : (X_top_0_32.drop 20).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 20 6 C_top_0_32_4 R_top_0_32_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_32_3 : finN Tg_top Tn_top (X_top_0_32.getD 19 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_32_3 : ((X_top_0_32.drop 19).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_32 19 F_top_0_32_3 R_top_0_32_19_0

theorem R_top_0_32_3 : (X_top_0_32.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 19 1 C_top_0_32_3 R_top_0_32_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_2 : ((X_top_0_32.drop 15).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_32_2 : (X_top_0_32.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 15 4 C_top_0_32_2 R_top_0_32_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_1 : ((X_top_0_32.drop 12).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_32_1 : (X_top_0_32.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 12 3 C_top_0_32_1 R_top_0_32_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_32_0 : ((X_top_0_32.drop 0).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_32_0 : (X_top_0_32.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_32 _ 0 12 C_top_0_32_0 R_top_0_32_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_31_2 : (X_top_0_31.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_31_1 : ((X_top_0_31.drop 6).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_31_1 : (X_top_0_31.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_31 _ 6 4 C_top_0_31_1 R_top_0_31_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_31_0 : ((X_top_0_31.drop 0).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_31_0 : (X_top_0_31.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_31 _ 0 6 C_top_0_31_0 R_top_0_31_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_29_4 : (X_top_0_29.drop 33).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_29_3 : ((X_top_0_29.drop 31).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_29_3 : (X_top_0_29.drop 31).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_29 _ 31 2 C_top_0_29_3 R_top_0_29_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_29_2 : ((X_top_0_29.drop 19).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_29_2 : (X_top_0_29.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_29 _ 19 12 C_top_0_29_2 R_top_0_29_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_29_1 : ((X_top_0_29.drop 13).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_29_1 : (X_top_0_29.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_29 _ 13 6 C_top_0_29_1 R_top_0_29_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_29_0 : ((X_top_0_29.drop 0).take 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_29_0 : (X_top_0_29.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_29 _ 0 13 C_top_0_29_0 R_top_0_29_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_28_2 : (X_top_0_28.drop 14).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_28_1 : ((X_top_0_28.drop 9).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_28_1 : (X_top_0_28.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_28 _ 9 5 C_top_0_28_1 R_top_0_28_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_28_0 : ((X_top_0_28.drop 0).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_28_0 : (X_top_0_28.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_28 _ 0 9 C_top_0_28_0 R_top_0_28_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_27_2 : (X_top_0_27.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_27_1 : ((X_top_0_27.drop 10).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_27_1 : (X_top_0_27.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_27 _ 10 2 C_top_0_27_1 R_top_0_27_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_27_0 : ((X_top_0_27.drop 0).take 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_27_0 : (X_top_0_27.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_27 _ 0 10 C_top_0_27_0 R_top_0_27_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_48_2 : (X_top_0_25_48.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_48_1 : ((X_top_0_25_48.drop 15).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_48_1 : (X_top_0_25_48.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_48 _ 15 4 C_top_0_25_48_1 R_top_0_25_48_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_48_0 : ((X_top_0_25_48.drop 0).take 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_48_0 : (X_top_0_25_48.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_48 _ 0 15 C_top_0_25_48_0 R_top_0_25_48_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_38_2 : (X_top_0_25_38.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_38_1 : ((X_top_0_25_38.drop 8).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_38_1 : (X_top_0_25_38.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_38 _ 8 2 C_top_0_25_38_1 R_top_0_25_38_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_38_0 : ((X_top_0_25_38.drop 0).take 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_38_0 : (X_top_0_25_38.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_38 _ 0 8 C_top_0_25_38_0 R_top_0_25_38_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_29_2 : (X_top_0_25_29.drop 24).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_29_1 : ((X_top_0_25_29.drop 15).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_29_1 : (X_top_0_25_29.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_29 _ 15 9 C_top_0_25_29_1 R_top_0_25_29_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_29_0 : ((X_top_0_25_29.drop 0).take 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_29_0 : (X_top_0_25_29.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_29 _ 0 15 C_top_0_25_29_0 R_top_0_25_29_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_27_2 : (X_top_0_25_27.drop 22).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_27_1 : ((X_top_0_25_27.drop 13).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_27_1 : (X_top_0_25_27.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_27 _ 13 9 C_top_0_25_27_1 R_top_0_25_27_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_27_0 : ((X_top_0_25_27.drop 0).take 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_27_0 : (X_top_0_25_27.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_27 _ 0 13 C_top_0_25_27_0 R_top_0_25_27_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_18_1 : (X_top_0_25_18.drop 25).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_18_0 : ((X_top_0_25_18.drop 0).take 25).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_18_0 : (X_top_0_25_18.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_18 _ 0 25 C_top_0_25_18_0 R_top_0_25_18_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_15_2 : (X_top_0_25_15.drop 16).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_15_1 : ((X_top_0_25_15.drop 11).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_15_1 : (X_top_0_25_15.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_15 _ 11 5 C_top_0_25_15_1 R_top_0_25_15_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_15_0 : ((X_top_0_25_15.drop 0).take 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_15_0 : (X_top_0_25_15.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_15 _ 0 11 C_top_0_25_15_0 R_top_0_25_15_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_3_4 : (X_top_0_25_3.drop 28).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_3_3 : ((X_top_0_25_3.drop 26).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_3_3 : (X_top_0_25_3.drop 26).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_3 _ 26 2 C_top_0_25_3_3 R_top_0_25_3_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_3_2 : ((X_top_0_25_3.drop 14).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_3_2 : (X_top_0_25_3.drop 14).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_3 _ 14 12 C_top_0_25_3_2 R_top_0_25_3_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_3_1 : ((X_top_0_25_3.drop 7).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_3_1 : (X_top_0_25_3.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_3 _ 7 7 C_top_0_25_3_1 R_top_0_25_3_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_3_0 : ((X_top_0_25_3.drop 0).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_3_0 : (X_top_0_25_3.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_3 _ 0 7 C_top_0_25_3_0 R_top_0_25_3_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_0_2 : (X_top_0_25_0.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_0_1 : ((X_top_0_25_0.drop 13).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_0_1 : (X_top_0_25_0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_0 _ 13 6 C_top_0_25_0_1 R_top_0_25_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_0_0 : ((X_top_0_25_0.drop 0).take 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_25_0_0 : (X_top_0_25_0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_25_0 _ 0 13 C_top_0_25_0_0 R_top_0_25_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_25_28 : (X_top_0_25.drop 52).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_27 : ((X_top_0_25.drop 51).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_27 : (X_top_0_25.drop 51).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 51 1 C_top_0_25_27 R_top_0_25_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_26 : ((X_top_0_25.drop 49).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_26 : (X_top_0_25.drop 49).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 49 2 C_top_0_25_26 R_top_0_25_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_25 : finN Tg_top Tn_top (X_top_0_25.getD 48 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_25 : ((X_top_0_25.drop 48).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 48 F_top_0_25_25 R_top_0_25_48_0

theorem R_top_0_25_25 : (X_top_0_25.drop 48).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 48 1 C_top_0_25_25 R_top_0_25_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_24 : ((X_top_0_25.drop 43).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_24 : (X_top_0_25.drop 43).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 43 5 C_top_0_25_24 R_top_0_25_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_23 : ((X_top_0_25.drop 41).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_23 : (X_top_0_25.drop 41).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 41 2 C_top_0_25_23 R_top_0_25_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_22 : ((X_top_0_25.drop 39).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_22 : (X_top_0_25.drop 39).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 39 2 C_top_0_25_22 R_top_0_25_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_21 : finN Tg_top Tn_top (X_top_0_25.getD 38 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_21 : ((X_top_0_25.drop 38).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 38 F_top_0_25_21 R_top_0_25_38_0

theorem R_top_0_25_21 : (X_top_0_25.drop 38).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 38 1 C_top_0_25_21 R_top_0_25_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_20 : ((X_top_0_25.drop 37).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_20 : (X_top_0_25.drop 37).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 37 1 C_top_0_25_20 R_top_0_25_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_19 : ((X_top_0_25.drop 34).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_19 : (X_top_0_25.drop 34).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 34 3 C_top_0_25_19 R_top_0_25_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_18 : ((X_top_0_25.drop 30).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_18 : (X_top_0_25.drop 30).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 30 4 C_top_0_25_18 R_top_0_25_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_17 : finN Tg_top Tn_top (X_top_0_25.getD 29 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_17 : ((X_top_0_25.drop 29).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 29 F_top_0_25_17 R_top_0_25_29_0

theorem R_top_0_25_17 : (X_top_0_25.drop 29).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 29 1 C_top_0_25_17 R_top_0_25_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_16 : ((X_top_0_25.drop 28).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_16 : (X_top_0_25.drop 28).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 28 1 C_top_0_25_16 R_top_0_25_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_15 : finN Tg_top Tn_top (X_top_0_25.getD 27 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_15 : ((X_top_0_25.drop 27).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 27 F_top_0_25_15 R_top_0_25_27_0

theorem R_top_0_25_15 : (X_top_0_25.drop 27).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 27 1 C_top_0_25_15 R_top_0_25_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_14 : ((X_top_0_25.drop 25).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_14 : (X_top_0_25.drop 25).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 25 2 C_top_0_25_14 R_top_0_25_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_13 : ((X_top_0_25.drop 23).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_13 : (X_top_0_25.drop 23).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 23 2 C_top_0_25_13 R_top_0_25_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_12 : ((X_top_0_25.drop 20).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_12 : (X_top_0_25.drop 20).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 20 3 C_top_0_25_12 R_top_0_25_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_11 : ((X_top_0_25.drop 19).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_11 : (X_top_0_25.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 19 1 C_top_0_25_11 R_top_0_25_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_10 : finN Tg_top Tn_top (X_top_0_25.getD 18 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_10 : ((X_top_0_25.drop 18).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 18 F_top_0_25_10 R_top_0_25_18_0

theorem R_top_0_25_10 : (X_top_0_25.drop 18).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 18 1 C_top_0_25_10 R_top_0_25_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_9 : ((X_top_0_25.drop 16).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_9 : (X_top_0_25.drop 16).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 16 2 C_top_0_25_9 R_top_0_25_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_8 : finN Tg_top Tn_top (X_top_0_25.getD 15 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_8 : ((X_top_0_25.drop 15).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 15 F_top_0_25_8 R_top_0_25_15_0

theorem R_top_0_25_8 : (X_top_0_25.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 15 1 C_top_0_25_8 R_top_0_25_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_7 : ((X_top_0_25.drop 13).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_7 : (X_top_0_25.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 13 2 C_top_0_25_7 R_top_0_25_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_6 : ((X_top_0_25.drop 11).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_6 : (X_top_0_25.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 11 2 C_top_0_25_6 R_top_0_25_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_5 : ((X_top_0_25.drop 7).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_5 : (X_top_0_25.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 7 4 C_top_0_25_5 R_top_0_25_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_4 : ((X_top_0_25.drop 5).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_4 : (X_top_0_25.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 5 2 C_top_0_25_4 R_top_0_25_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_3 : ((X_top_0_25.drop 4).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_3 : (X_top_0_25.drop 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 4 1 C_top_0_25_3 R_top_0_25_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_2 : finN Tg_top Tn_top (X_top_0_25.getD 3 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_2 : ((X_top_0_25.drop 3).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 3 F_top_0_25_2 R_top_0_25_3_0

theorem R_top_0_25_2 : (X_top_0_25.drop 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 3 1 C_top_0_25_2 R_top_0_25_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25_1 : ((X_top_0_25.drop 1).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_25_1 : (X_top_0_25.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 1 2 C_top_0_25_1 R_top_0_25_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_25_0 : finN Tg_top Tn_top (X_top_0_25.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_25_0 : ((X_top_0_25.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_25 0 F_top_0_25_0 R_top_0_25_0_0

theorem R_top_0_25_0 : (X_top_0_25.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_25 _ 0 1 C_top_0_25_0 R_top_0_25_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_23_4 : (X_top_0_23.drop 26).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_23_3 : ((X_top_0_23.drop 25).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_23_3 : (X_top_0_23.drop 25).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_23 _ 25 1 C_top_0_23_3 R_top_0_23_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_23_2 : ((X_top_0_23.drop 16).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_23_2 : (X_top_0_23.drop 16).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_23 _ 16 9 C_top_0_23_2 R_top_0_23_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_23_1 : ((X_top_0_23.drop 7).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_23_1 : (X_top_0_23.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_23 _ 7 9 C_top_0_23_1 R_top_0_23_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_23_0 : ((X_top_0_23.drop 0).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_23_0 : (X_top_0_23.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_23 _ 0 7 C_top_0_23_0 R_top_0_23_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_21_10_2 : (X_top_0_21_10.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21_10_1 : ((X_top_0_21_10.drop 14).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_21_10_1 : (X_top_0_21_10.drop 14).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_21_10 _ 14 5 C_top_0_21_10_1 R_top_0_21_10_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21_10_0 : ((X_top_0_21_10.drop 0).take 14).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_21_10_0 : (X_top_0_21_10.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_21_10 _ 0 14 C_top_0_21_10_0 R_top_0_21_10_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_21_5 : (X_top_0_21.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21_4 : ((X_top_0_21.drop 11).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_21_4 : (X_top_0_21.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_21 _ 11 1 C_top_0_21_4 R_top_0_21_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_21_3 : finN Tg_top Tn_top (X_top_0_21.getD 10 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_21_3 : ((X_top_0_21.drop 10).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_21 10 F_top_0_21_3 R_top_0_21_10_0

theorem R_top_0_21_3 : (X_top_0_21.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_21 _ 10 1 C_top_0_21_3 R_top_0_21_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21_2 : ((X_top_0_21.drop 6).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_21_2 : (X_top_0_21.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_21 _ 6 4 C_top_0_21_2 R_top_0_21_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21_1 : ((X_top_0_21.drop 5).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_21_1 : (X_top_0_21.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_21 _ 5 1 C_top_0_21_1 R_top_0_21_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21_0 : ((X_top_0_21.drop 0).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_21_0 : (X_top_0_21.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_21 _ 0 5 C_top_0_21_0 R_top_0_21_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_20_2 : (X_top_0_20.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_20_1 : ((X_top_0_20.drop 9).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_20_1 : (X_top_0_20.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_20 _ 9 4 C_top_0_20_1 R_top_0_20_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_20_0 : ((X_top_0_20.drop 0).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_20_0 : (X_top_0_20.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_20 _ 0 9 C_top_0_20_0 R_top_0_20_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_19_9 : (X_top_0_19.drop 38).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_8 : ((X_top_0_19.drop 36).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_8 : (X_top_0_19.drop 36).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 36 2 C_top_0_19_8 R_top_0_19_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_7 : ((X_top_0_19.drop 29).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_7 : (X_top_0_19.drop 29).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 29 7 C_top_0_19_7 R_top_0_19_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_6 : ((X_top_0_19.drop 27).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_6 : (X_top_0_19.drop 27).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 27 2 C_top_0_19_6 R_top_0_19_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_5 : ((X_top_0_19.drop 24).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_5 : (X_top_0_19.drop 24).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 24 3 C_top_0_19_5 R_top_0_19_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_4 : ((X_top_0_19.drop 20).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_4 : (X_top_0_19.drop 20).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 20 4 C_top_0_19_4 R_top_0_19_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_3 : ((X_top_0_19.drop 9).take 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_3 : (X_top_0_19.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 9 11 C_top_0_19_3 R_top_0_19_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_2 : ((X_top_0_19.drop 6).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_2 : (X_top_0_19.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 6 3 C_top_0_19_2 R_top_0_19_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_1 : ((X_top_0_19.drop 2).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_1 : (X_top_0_19.drop 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 2 4 C_top_0_19_1 R_top_0_19_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_19_0 : ((X_top_0_19.drop 0).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_19_0 : (X_top_0_19.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_19 _ 0 2 C_top_0_19_0 R_top_0_19_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_18_2 : (X_top_0_18.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_18_1 : ((X_top_0_18.drop 9).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_18_1 : (X_top_0_18.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_18 _ 9 4 C_top_0_18_1 R_top_0_18_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_18_0 : ((X_top_0_18.drop 0).take 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_18_0 : (X_top_0_18.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_18 _ 0 9 C_top_0_18_0 R_top_0_18_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_17_2 : (X_top_0_17.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_17_1 : ((X_top_0_17.drop 10).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_17_1 : (X_top_0_17.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_17 _ 10 1 C_top_0_17_1 R_top_0_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_17_0 : ((X_top_0_17.drop 0).take 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_17_0 : (X_top_0_17.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_17 _ 0 10 C_top_0_17_0 R_top_0_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_15_45_1 : (X_top_0_15_45.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_45_0 : ((X_top_0_15_45.drop 0).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_45_0 : (X_top_0_15_45.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_45 _ 0 12 C_top_0_15_45_0 R_top_0_15_45_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_15_32_2 : (X_top_0_15_32.drop 24).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_32_1 : ((X_top_0_15_32.drop 12).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_32_1 : (X_top_0_15_32.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_32 _ 12 12 C_top_0_15_32_1 R_top_0_15_32_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_32_0 : ((X_top_0_15_32.drop 0).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_32_0 : (X_top_0_15_32.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_32 _ 0 12 C_top_0_15_32_0 R_top_0_15_32_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_15_3_2 : (X_top_0_15_3.drop 18).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_3_1 : ((X_top_0_15_3.drop 15).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_3_1 : (X_top_0_15_3.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_3 _ 15 3 C_top_0_15_3_1 R_top_0_15_3_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_3_0 : ((X_top_0_15_3.drop 0).take 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_3_0 : (X_top_0_15_3.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_3 _ 0 15 C_top_0_15_3_0 R_top_0_15_3_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_15_0_2 : (X_top_0_15_0.drop 18).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_0_1 : ((X_top_0_15_0.drop 13).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_0_1 : (X_top_0_15_0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_0 _ 13 5 C_top_0_15_0_1 R_top_0_15_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_0_0 : ((X_top_0_15_0.drop 0).take 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_15_0_0 : (X_top_0_15_0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_15_0 _ 0 13 C_top_0_15_0_0 R_top_0_15_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_15_23 : (X_top_0_15.drop 46).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_15_22 : finN Tg_top Tn_top (X_top_0_15.getD 45 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_15_22 : ((X_top_0_15.drop 45).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_15 45 F_top_0_15_22 R_top_0_15_45_0

theorem R_top_0_15_22 : (X_top_0_15.drop 45).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 45 1 C_top_0_15_22 R_top_0_15_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_21 : ((X_top_0_15.drop 44).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_21 : (X_top_0_15.drop 44).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 44 1 C_top_0_15_21 R_top_0_15_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_20 : ((X_top_0_15.drop 42).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_20 : (X_top_0_15.drop 42).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 42 2 C_top_0_15_20 R_top_0_15_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_19 : ((X_top_0_15.drop 39).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_19 : (X_top_0_15.drop 39).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 39 3 C_top_0_15_19 R_top_0_15_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_18 : ((X_top_0_15.drop 38).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_18 : (X_top_0_15.drop 38).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 38 1 C_top_0_15_18 R_top_0_15_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_17 : ((X_top_0_15.drop 37).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_17 : (X_top_0_15.drop 37).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 37 1 C_top_0_15_17 R_top_0_15_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_16 : ((X_top_0_15.drop 33).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_16 : (X_top_0_15.drop 33).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 33 4 C_top_0_15_16 R_top_0_15_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_15_15 : finN Tg_top Tn_top (X_top_0_15.getD 32 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_15_15 : ((X_top_0_15.drop 32).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_15 32 F_top_0_15_15 R_top_0_15_32_0

theorem R_top_0_15_15 : (X_top_0_15.drop 32).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 32 1 C_top_0_15_15 R_top_0_15_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_14 : ((X_top_0_15.drop 29).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_14 : (X_top_0_15.drop 29).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 29 3 C_top_0_15_14 R_top_0_15_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_13 : ((X_top_0_15.drop 26).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_13 : (X_top_0_15.drop 26).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 26 3 C_top_0_15_13 R_top_0_15_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_12 : ((X_top_0_15.drop 25).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_12 : (X_top_0_15.drop 25).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 25 1 C_top_0_15_12 R_top_0_15_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_11 : ((X_top_0_15.drop 24).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_11 : (X_top_0_15.drop 24).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 24 1 C_top_0_15_11 R_top_0_15_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_10 : ((X_top_0_15.drop 20).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_10 : (X_top_0_15.drop 20).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 20 4 C_top_0_15_10 R_top_0_15_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_9 : ((X_top_0_15.drop 17).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_9 : (X_top_0_15.drop 17).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 17 3 C_top_0_15_9 R_top_0_15_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_8 : ((X_top_0_15.drop 16).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_8 : (X_top_0_15.drop 16).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 16 1 C_top_0_15_8 R_top_0_15_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_7 : ((X_top_0_15.drop 15).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_7 : (X_top_0_15.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 15 1 C_top_0_15_7 R_top_0_15_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_6 : ((X_top_0_15.drop 13).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_6 : (X_top_0_15.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 13 2 C_top_0_15_6 R_top_0_15_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_5 : ((X_top_0_15.drop 9).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_5 : (X_top_0_15.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 9 4 C_top_0_15_5 R_top_0_15_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_4 : ((X_top_0_15.drop 7).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_4 : (X_top_0_15.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 7 2 C_top_0_15_4 R_top_0_15_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_3 : ((X_top_0_15.drop 4).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_3 : (X_top_0_15.drop 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 4 3 C_top_0_15_3 R_top_0_15_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_15_2 : finN Tg_top Tn_top (X_top_0_15.getD 3 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_15_2 : ((X_top_0_15.drop 3).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_15 3 F_top_0_15_2 R_top_0_15_3_0

theorem R_top_0_15_2 : (X_top_0_15.drop 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 3 1 C_top_0_15_2 R_top_0_15_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15_1 : ((X_top_0_15.drop 1).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_15_1 : (X_top_0_15.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 1 2 C_top_0_15_1 R_top_0_15_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_15_0 : finN Tg_top Tn_top (X_top_0_15.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_15_0 : ((X_top_0_15.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_15 0 F_top_0_15_0 R_top_0_15_0_0

theorem R_top_0_15_0 : (X_top_0_15.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_15 _ 0 1 C_top_0_15_0 R_top_0_15_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_14_3 : (X_top_0_14.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_14_2 : ((X_top_0_14.drop 5).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_14_2 : (X_top_0_14.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_14 _ 5 5 C_top_0_14_2 R_top_0_14_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_14_1 : ((X_top_0_14.drop 3).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_14_1 : (X_top_0_14.drop 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_14 _ 3 2 C_top_0_14_1 R_top_0_14_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_14_0 : ((X_top_0_14.drop 0).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_14_0 : (X_top_0_14.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_14 _ 0 3 C_top_0_14_0 R_top_0_14_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_13_2 : (X_top_0_13.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_13_1 : ((X_top_0_13.drop 5).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_13_1 : (X_top_0_13.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_13 _ 5 6 C_top_0_13_1 R_top_0_13_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_13_0 : ((X_top_0_13.drop 0).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_13_0 : (X_top_0_13.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_13 _ 0 5 C_top_0_13_0 R_top_0_13_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_8_2 : (X_top_0_8.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_8_1 : ((X_top_0_8.drop 6).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_8_1 : (X_top_0_8.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_8 _ 6 1 C_top_0_8_1 R_top_0_8_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_8_0 : ((X_top_0_8.drop 0).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_8_0 : (X_top_0_8.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_8 _ 0 6 C_top_0_8_0 R_top_0_8_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_6_4 : (X_top_0_6.drop 16).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_6_3 : ((X_top_0_6.drop 15).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_6_3 : (X_top_0_6.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_6 _ 15 1 C_top_0_6_3 R_top_0_6_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_6_2 : ((X_top_0_6.drop 14).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_6_2 : (X_top_0_6.drop 14).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_6 _ 14 1 C_top_0_6_2 R_top_0_6_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_6_1 : ((X_top_0_6.drop 6).take 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_6_1 : (X_top_0_6.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_6 _ 6 8 C_top_0_6_1 R_top_0_6_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_6_0 : ((X_top_0_6.drop 0).take 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_6_0 : (X_top_0_6.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_6 _ 0 6 C_top_0_6_0 R_top_0_6_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_5_3 : (X_top_0_5.drop 17).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_5_2 : ((X_top_0_5.drop 15).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_5_2 : (X_top_0_5.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_5 _ 15 2 C_top_0_5_2 R_top_0_5_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_5_1 : ((X_top_0_5.drop 8).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_5_1 : (X_top_0_5.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_5 _ 8 7 C_top_0_5_1 R_top_0_5_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_5_0 : ((X_top_0_5.drop 0).take 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_5_0 : (X_top_0_5.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_5 _ 0 8 C_top_0_5_0 R_top_0_5_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_4_2 : (X_top_0_4.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_4_1 : ((X_top_0_4.drop 12).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_4_1 : (X_top_0_4.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_4 _ 12 7 C_top_0_4_1 R_top_0_4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_4_0 : ((X_top_0_4.drop 0).take 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_4_0 : (X_top_0_4.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_4 _ 0 12 C_top_0_4_0 R_top_0_4_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_1_2 : (X_top_0_1.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_1_1 : ((X_top_0_1.drop 5).take 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_1_1 : (X_top_0_1.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_1 _ 5 10 C_top_0_1_1 R_top_0_1_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_1_0 : ((X_top_0_1.drop 0).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_1_0 : (X_top_0_1.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_1 _ 0 5 C_top_0_1_0 R_top_0_1_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_0_0_2 : (X_top_0_0_0.drop 21).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_0_0_1 : ((X_top_0_0_0.drop 13).take 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_0_0_1 : (X_top_0_0_0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_0_0 _ 13 8 C_top_0_0_0_1 R_top_0_0_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_0_0_0 : ((X_top_0_0_0.drop 0).take 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 (by decide +kernel)

theorem R_top_0_0_0_0 : (X_top_0_0_0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 c.1 c.2) = true :=
  all_step X_top_0_0_0 _ 0 13 C_top_0_0_0_0 R_top_0_0_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_0_4 : (X_top_0_0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_0_3 : ((X_top_0_0.drop 8).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_0_3 : (X_top_0_0.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_0 _ 8 5 C_top_0_0_3 R_top_0_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_0_2 : ((X_top_0_0.drop 3).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_0_2 : (X_top_0_0.drop 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_0 _ 3 5 C_top_0_0_2 R_top_0_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_0_1 : ((X_top_0_0.drop 1).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)

theorem R_top_0_0_1 : (X_top_0_0.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_0 _ 1 2 C_top_0_0_1 R_top_0_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_0_0 : finN Tg_top Tn_top (X_top_0_0.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_0_0 : ((X_top_0_0.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 7 X_top_0_0 0 F_top_0_0_0 R_top_0_0_0_0

theorem R_top_0_0_0 : (X_top_0_0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_0_0 _ 0 1 C_top_0_0_0 R_top_0_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_32 : (X_top_0.drop 33).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_31 : finN Tg_top Tn_top (X_top_0.getD 32 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_31 : ((X_top_0.drop 32).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 32 F_top_0_31 R_top_0_32_0

theorem R_top_0_31 : (X_top_0.drop 32).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 32 1 C_top_0_31 R_top_0_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_30 : finN Tg_top Tn_top (X_top_0.getD 31 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_30 : ((X_top_0.drop 31).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 31 F_top_0_30 R_top_0_31_0

theorem R_top_0_30 : (X_top_0.drop 31).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 31 1 C_top_0_30 R_top_0_31

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_29 : ((X_top_0.drop 30).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_29 : (X_top_0.drop 30).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 30 1 C_top_0_29 R_top_0_30

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_28 : finN Tg_top Tn_top (X_top_0.getD 29 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_28 : ((X_top_0.drop 29).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 29 F_top_0_28 R_top_0_29_0

theorem R_top_0_28 : (X_top_0.drop 29).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 29 1 C_top_0_28 R_top_0_29

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_27 : finN Tg_top Tn_top (X_top_0.getD 28 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_27 : ((X_top_0.drop 28).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 28 F_top_0_27 R_top_0_28_0

theorem R_top_0_27 : (X_top_0.drop 28).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 28 1 C_top_0_27 R_top_0_28

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_26 : finN Tg_top Tn_top (X_top_0.getD 27 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_26 : ((X_top_0.drop 27).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 27 F_top_0_26 R_top_0_27_0

theorem R_top_0_26 : (X_top_0.drop 27).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 27 1 C_top_0_26 R_top_0_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_25 : ((X_top_0.drop 26).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_25 : (X_top_0.drop 26).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 26 1 C_top_0_25 R_top_0_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_24 : finN Tg_top Tn_top (X_top_0.getD 25 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_24 : ((X_top_0.drop 25).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 25 F_top_0_24 R_top_0_25_0

theorem R_top_0_24 : (X_top_0.drop 25).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 25 1 C_top_0_24 R_top_0_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_23 : ((X_top_0.drop 24).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_23 : (X_top_0.drop 24).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 24 1 C_top_0_23 R_top_0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_22 : finN Tg_top Tn_top (X_top_0.getD 23 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_22 : ((X_top_0.drop 23).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 23 F_top_0_22 R_top_0_23_0

theorem R_top_0_22 : (X_top_0.drop 23).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 23 1 C_top_0_22 R_top_0_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_21 : ((X_top_0.drop 22).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_21 : (X_top_0.drop 22).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 22 1 C_top_0_21 R_top_0_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_20 : finN Tg_top Tn_top (X_top_0.getD 21 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_20 : ((X_top_0.drop 21).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 21 F_top_0_20 R_top_0_21_0

theorem R_top_0_20 : (X_top_0.drop 21).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 21 1 C_top_0_20 R_top_0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_19 : finN Tg_top Tn_top (X_top_0.getD 20 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_19 : ((X_top_0.drop 20).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 20 F_top_0_19 R_top_0_20_0

theorem R_top_0_19 : (X_top_0.drop 20).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 20 1 C_top_0_19 R_top_0_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_18 : finN Tg_top Tn_top (X_top_0.getD 19 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_18 : ((X_top_0.drop 19).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 19 F_top_0_18 R_top_0_19_0

theorem R_top_0_18 : (X_top_0.drop 19).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 19 1 C_top_0_18 R_top_0_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_17 : finN Tg_top Tn_top (X_top_0.getD 18 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_17 : ((X_top_0.drop 18).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 18 F_top_0_17 R_top_0_18_0

theorem R_top_0_17 : (X_top_0.drop 18).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 18 1 C_top_0_17 R_top_0_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_16 : finN Tg_top Tn_top (X_top_0.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_16 : ((X_top_0.drop 17).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 17 F_top_0_16 R_top_0_17_0

theorem R_top_0_16 : (X_top_0.drop 17).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 17 1 C_top_0_16 R_top_0_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_15 : ((X_top_0.drop 16).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_15 : (X_top_0.drop 16).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 16 1 C_top_0_15 R_top_0_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_14 : finN Tg_top Tn_top (X_top_0.getD 15 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_14 : ((X_top_0.drop 15).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 15 F_top_0_14 R_top_0_15_0

theorem R_top_0_14 : (X_top_0.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 15 1 C_top_0_14 R_top_0_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_13 : finN Tg_top Tn_top (X_top_0.getD 14 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_13 : ((X_top_0.drop 14).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 14 F_top_0_13 R_top_0_14_0

theorem R_top_0_13 : (X_top_0.drop 14).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 14 1 C_top_0_13 R_top_0_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_12 : finN Tg_top Tn_top (X_top_0.getD 13 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_12 : ((X_top_0.drop 13).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 13 F_top_0_12 R_top_0_13_0

theorem R_top_0_12 : (X_top_0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 13 1 C_top_0_12 R_top_0_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_11 : ((X_top_0.drop 11).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_11 : (X_top_0.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 11 2 C_top_0_11 R_top_0_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_10 : ((X_top_0.drop 10).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_10 : (X_top_0.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 10 1 C_top_0_10 R_top_0_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_9 : ((X_top_0.drop 9).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_9 : (X_top_0.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 9 1 C_top_0_9 R_top_0_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_8 : finN Tg_top Tn_top (X_top_0.getD 8 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_8 : ((X_top_0.drop 8).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 8 F_top_0_8 R_top_0_8_0

theorem R_top_0_8 : (X_top_0.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 8 1 C_top_0_8 R_top_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_7 : ((X_top_0.drop 7).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_7 : (X_top_0.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 7 1 C_top_0_7 R_top_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_6 : finN Tg_top Tn_top (X_top_0.getD 6 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_6 : ((X_top_0.drop 6).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 6 F_top_0_6 R_top_0_6_0

theorem R_top_0_6 : (X_top_0.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 6 1 C_top_0_6 R_top_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_5 : finN Tg_top Tn_top (X_top_0.getD 5 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_5 : ((X_top_0.drop 5).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 5 F_top_0_5 R_top_0_5_0

theorem R_top_0_5 : (X_top_0.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 5 1 C_top_0_5 R_top_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_4 : finN Tg_top Tn_top (X_top_0.getD 4 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_4 : ((X_top_0.drop 4).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 4 F_top_0_4 R_top_0_4_0

theorem R_top_0_4 : (X_top_0.drop 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 4 1 C_top_0_4 R_top_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_3 : ((X_top_0.drop 3).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_3 : (X_top_0.drop 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 3 1 C_top_0_3 R_top_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_2 : ((X_top_0.drop 2).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_2 : (X_top_0.drop 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 2 1 C_top_0_2 R_top_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_1 : finN Tg_top Tn_top (X_top_0.getD 1 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_1 : ((X_top_0.drop 1).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 1 F_top_0_1 R_top_0_1_0

theorem R_top_0_1 : (X_top_0.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 1 1 C_top_0_1 R_top_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0_0 : finN Tg_top Tn_top (X_top_0.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0_0 : ((X_top_0.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_0 0 F_top_0_0 R_top_0_0_0

theorem R_top_0_0 : (X_top_0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 0 1 C_top_0_0 R_top_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_1 : (X_top.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0 : finN Tg_top Tn_top (X_top.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_top_0 : ((X_top.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 X_top 0 F_top_0 R_top_0_0

theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  all_step X_top _ 0 1 C_top_0 R_top_1

theorem s_top : (startsN Q PA_top LIM_top GD_top 10 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 A_top R_top_0

theorem etop : LB FU GOAL cols FU 11 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e220, e229, e222, e230, e227, e225, e223, e166, e221, e178, e231, e190, e186, e174, e195, e170, e200, e201, e202, e163, e228, e226, e224, e219, e215, e162, e197, e182, e181, e54, e177, e189, e194, e110, e217, e134, e209, e82, e83, trivial⟩ d_top n_top s_top

def wit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [12, 9]⟩, ⟨.and, [15, 4]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_93527

theorem PEqualNP.Outside.L_meta_93527 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4276808426 * 2 ^ 32 + 4005617664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4276808426 * 2 ^ 32 + 4005617664) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93527.solve
