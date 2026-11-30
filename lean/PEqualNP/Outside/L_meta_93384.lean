import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93384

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

def Q : ℕ := 44

def Q2 : ℕ := 88

def FU : ℕ := 2 ^ Q2 - 1

def GOAL : ℕ := 0xfffffffffff

def M_11 : ℕ := 0x609800c8001f81e00f0

def M_35 : ℕ := 0x2198008c00007fe000f

def M_91 : ℕ := 0x100caa00000010fff

def M_99 : ℕ := 0x10c0990000001f0ff

def M_123 : ℕ := 0x99030000001ff0f

def M_127 : ℕ := 0x99006000000ff006000000

def M_147 : ℕ := 0x55300000001fff0

def M_151 : ℕ := 0x55180000000ff180000000

def M_159 : ℕ := 0x33600000000ffe00000000

def M_163 : ℕ := 0x8619900cc00fffff00ff

def M_167 : ℕ := 0xc104140caa0f1861f0fff

def M_171 : ℕ := 0xc008212c099f01861ff0ff

def M_173 : ℕ := 0x41709c04e8001f81e00f0

def M_175 : ℕ := 0xac05410a060fe07e10f0f

def M_177 : ℕ := 0x400e89a40d8001f81e00f0

def M_179 : ℕ := 0xa0a0321a005f0e07e1f00f

def M_183 : ℕ := 0x99006009903ff00601ff0f

def M_185 : ℕ := 0x8025dc088e00007fe000f

def M_187 : ℕ := 0x6d500106600fff8010ff0

def M_189 : ℕ := 0x80023ba808d00007fe000f

def M_191 : ℕ := 0x60ac8016050f0ff801f0f0

def M_195 : ℕ := 0x55180005530ff18001fff0

def M_199 : ℕ := 0x33e00013300ffe0001ff00

def M_201 : ℕ := 0x841110eee00000010fff

def M_203 : ℕ := 0xe534cc00000fffffe0000

def M_205 : ℕ := 0x84111e0dd0000001f0ff

def M_207 : ℕ := 0xe02aaaa0000f0ffffe0000

def M_209 : ℕ := 0x10ddbb0000001ffff

def M_211 : ℕ := 0xdd186060000ff1861e0000

def M_213 : ℕ := 0x80101bb070000001ff0f

def M_215 : ℕ := 0xbb606600000ffe07e00000

def M_217 : ℕ := 0x8400177700000001fff0

def M_219 : ℕ := 0x77798000000ffff8000000

def M_221 : ℕ := 0xed75dd0eee0ffffff0fff

def M_223 : ℕ := 0xe0aebbbe0ddf0ffffff0ff

def M_225 : ℕ := 0xdd18616ddbbff1861fffff

def M_226 : ℕ := 0x441f89e44f8001f81e00f0

def M_227 : ℕ := 0xbbe0761bb07ffe07e1ff0f

def M_228 : ℕ := 0x88027fe888f00007fe000f

def M_229 : ℕ := 0x77fd8017770ffff801fff0

def M_231 : ℕ := 0xff7beee0000ffffffe0000

def cols : List ℕ := [0xed75dd0eee0ffffff0fff, 0xe0aebbbe0ddf0ffffff0ff, 0xdd18616ddbbff1861fffff, 0xbbe0761bb07ffe07e1ff0f, 0x77fd8017770ffff801fff0, 0xff7beee0000ffffffe0000]

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3901261952 * 2 ^ 32 + 3766517760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def PA_11 : ℕ := 0x601800c0

def Tg_11 : ℕ := 0x1f81e00f0

def Tn_11 : ℕ := 0x609800c800000000000

def LIM_11 : ℕ := 0

def GD_11 : ℕ := 0

def EL_11 : List (ℕ × ℕ) := []

def A_11 : List Rec := [(0x100088001801e00f0, 0, 0), (0x40000040001f80000f0, 0, 0), (0x20880000001f81e0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_11 : datOK FU GOAL cols Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 EL_11 A_11 = true := by
  decide +kernel

theorem n_11 : A_11.Nodup := by
  decide +kernel

def X_11 : List (List Rec × ℕ) := (startsN Q PA_11 LIM_11 GD_11 3 A_11).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_11_1 : (X_11.drop 1).all (fun c => !goN Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_11_0 : ((X_11.drop 0).take 1).all (fun c => !goN Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 c.1 c.2) = true :=
  allF Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 (by decide +kernel)

theorem R_11_0 : (X_11.drop 0).all (fun c => !goN Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 c.1 c.2) = true :=
  all_step X_11 _ 0 1 C_11_0 R_11_1

theorem s_11 : (startsN Q PA_11 LIM_11 GD_11 3 A_11).all (fun l => !goN Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 l 0) = true :=
  starts_of Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 A_11 R_11_0

theorem e11 : LB FU GOAL cols M_11 4 :=
  entry FU GOAL cols Q M_11 PA_11 Tg_11 Tn_11 LIM_11 GD_11 3 EL_11 A_11 trivial d_11 n_11 s_11

def PA_35 : ℕ := 0x198000c

def Tg_35 : ℕ := 0x7fe000f

def Tn_35 : ℕ := 0x2198008c00000000000

def LIM_35 : ℕ := 0

def GD_35 : ℕ := 0

def EL_35 : List (ℕ × ℕ) := []

def A_35 : List Rec := [(0x100088000061e000f, 0, 0), (0x100000400007e0000f, 0, 0), (0x2088000000007fe0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_35 : datOK FU GOAL cols Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 EL_35 A_35 = true := by
  decide +kernel

theorem n_35 : A_35.Nodup := by
  decide +kernel

def X_35 : List (List Rec × ℕ) := (startsN Q PA_35 LIM_35 GD_35 3 A_35).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_35_1 : (X_35.drop 1).all (fun c => !goN Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_35_0 : ((X_35.drop 0).take 1).all (fun c => !goN Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 c.1 c.2) = true :=
  allF Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 (by decide +kernel)

theorem R_35_0 : (X_35.drop 0).all (fun c => !goN Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 c.1 c.2) = true :=
  all_step X_35 _ 0 1 C_35_0 R_35_1

theorem s_35 : (startsN Q PA_35 LIM_35 GD_35 3 A_35).all (fun l => !goN Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 l 0) = true :=
  starts_of Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 A_35 R_35_0

theorem e35 : LB FU GOAL cols M_35 4 :=
  entry FU GOAL cols Q M_35 PA_35 Tg_35 Tn_35 LIM_35 GD_35 3 EL_35 A_35 trivial d_35 n_35 s_35

def PA_91 : ℕ := 0xcaa

def Tg_91 : ℕ := 0x10fff

def Tn_91 : ℕ := 0x100caa00000000000

def LIM_91 : ℕ := 0

def GD_91 : ℕ := 0

def EL_91 : List (ℕ × ℕ) := []

def A_91 : List Rec := [(0x100088000000100ff, 0, 0), (0x80200000010f0f, 0, 0), (0x42000000010ff0, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_91 : datOK FU GOAL cols Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 EL_91 A_91 = true := by
  decide +kernel

theorem n_91 : A_91.Nodup := by
  decide +kernel

def X_91 : List (List Rec × ℕ) := (startsN Q PA_91 LIM_91 GD_91 3 A_91).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_91_1 : (X_91.drop 1).all (fun c => !goN Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_91_0 : ((X_91.drop 0).take 1).all (fun c => !goN Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 c.1 c.2) = true :=
  allF Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 (by decide +kernel)

theorem R_91_0 : (X_91.drop 0).all (fun c => !goN Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 c.1 c.2) = true :=
  all_step X_91 _ 0 1 C_91_0 R_91_1

theorem s_91 : (startsN Q PA_91 LIM_91 GD_91 3 A_91).all (fun l => !goN Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 l 0) = true :=
  starts_of Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 A_91 R_91_0

theorem e91 : LB FU GOAL cols M_91 4 :=
  entry FU GOAL cols Q M_91 PA_91 Tg_91 Tn_91 LIM_91 GD_91 3 EL_91 A_91 trivial d_91 n_91 s_91

def PA_99 : ℕ := 0xc099

def Tg_99 : ℕ := 0x1f0ff

def Tn_99 : ℕ := 0x10c09900000000000

def LIM_99 : ℕ := 0

def GD_99 : ℕ := 0

def EL_99 : List (ℕ × ℕ) := []

def A_99 : List Rec := [(0x100088000000100ff, 0, 0), (0x80010000001f00f, 0, 0), (0x40100000001f0f0, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_99 : datOK FU GOAL cols Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 EL_99 A_99 = true := by
  decide +kernel

theorem n_99 : A_99.Nodup := by
  decide +kernel

def X_99 : List (List Rec × ℕ) := (startsN Q PA_99 LIM_99 GD_99 3 A_99).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_99_1 : (X_99.drop 1).all (fun c => !goN Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_99_0 : ((X_99.drop 0).take 1).all (fun c => !goN Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 c.1 c.2) = true :=
  allF Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 (by decide +kernel)

theorem R_99_0 : (X_99.drop 0).all (fun c => !goN Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 c.1 c.2) = true :=
  all_step X_99 _ 0 1 C_99_0 R_99_1

theorem s_99 : (startsN Q PA_99 LIM_99 GD_99 3 A_99).all (fun l => !goN Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 l 0) = true :=
  starts_of Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 A_99 R_99_0

theorem e99 : LB FU GOAL cols M_99 4 :=
  entry FU GOAL cols Q M_99 PA_99 Tg_99 Tn_99 LIM_99 GD_99 3 EL_99 A_99 trivial d_99 n_99 s_99

def PA_123 : ℕ := 0x9903

def Tg_123 : ℕ := 0x1ff0f

def Tn_123 : ℕ := 0x990300000000000

def LIM_123 : ℕ := 0

def GD_123 : ℕ := 0

def EL_123 : List (ℕ × ℕ) := []

def A_123 : List Rec := [(0x80200000010f0f, 0, 0), (0x80010000001f00f, 0, 0), (0x11000000001ff00, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_123 : datOK FU GOAL cols Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 EL_123 A_123 = true := by
  decide +kernel

theorem n_123 : A_123.Nodup := by
  decide +kernel

def X_123 : List (List Rec × ℕ) := (startsN Q PA_123 LIM_123 GD_123 3 A_123).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_123_1 : (X_123.drop 1).all (fun c => !goN Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_123_0 : ((X_123.drop 0).take 1).all (fun c => !goN Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 c.1 c.2) = true :=
  allF Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 (by decide +kernel)

theorem R_123_0 : (X_123.drop 0).all (fun c => !goN Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 c.1 c.2) = true :=
  all_step X_123 _ 0 1 C_123_0 R_123_1

theorem s_123 : (startsN Q PA_123 LIM_123 GD_123 3 A_123).all (fun l => !goN Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 l 0) = true :=
  starts_of Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 A_123 R_123_0

theorem e123 : LB FU GOAL cols M_123 4 :=
  entry FU GOAL cols Q M_123 PA_123 Tg_123 Tn_123 LIM_123 GD_123 3 EL_123 A_123 trivial d_123 n_123 s_123

def PA_127 : ℕ := 0x99006000000

def Tg_127 : ℕ := 0xff006000000

def Tn_127 : ℕ := 0x9900600000000000000000

def LIM_127 : ℕ := 0

def GD_127 : ℕ := 0

def EL_127 : List (ℕ × ℕ) := []

def A_127 : List Rec := [(0x80040000000f006000000, 0, 0), (0x80002000000f0006000000, 0, 0), (0x11000000000ff000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_127 : datOK FU GOAL cols Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 EL_127 A_127 = true := by
  decide +kernel

theorem n_127 : A_127.Nodup := by
  decide +kernel

def X_127 : List (List Rec × ℕ) := (startsN Q PA_127 LIM_127 GD_127 3 A_127).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_127_1 : (X_127.drop 1).all (fun c => !goN Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_127_0 : ((X_127.drop 0).take 1).all (fun c => !goN Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 c.1 c.2) = true :=
  allF Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 (by decide +kernel)

theorem R_127_0 : (X_127.drop 0).all (fun c => !goN Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 c.1 c.2) = true :=
  all_step X_127 _ 0 1 C_127_0 R_127_1

theorem s_127 : (startsN Q PA_127 LIM_127 GD_127 3 A_127).all (fun l => !goN Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 l 0) = true :=
  starts_of Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 A_127 R_127_0

theorem e127 : LB FU GOAL cols M_127 4 :=
  entry FU GOAL cols Q M_127 PA_127 Tg_127 Tn_127 LIM_127 GD_127 3 EL_127 A_127 trivial d_127 n_127 s_127

def PA_147 : ℕ := 0x5530

def Tg_147 : ℕ := 0x1fff0

def Tn_147 : ℕ := 0x553000000000000

def LIM_147 : ℕ := 0

def GD_147 : ℕ := 0

def EL_147 : List (ℕ × ℕ) := []

def A_147 : List Rec := [(0x42000000010ff0, 0, 0), (0x40100000001f0f0, 0, 0), (0x11000000001ff00, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_147 : datOK FU GOAL cols Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 EL_147 A_147 = true := by
  decide +kernel

theorem n_147 : A_147.Nodup := by
  decide +kernel

def X_147 : List (List Rec × ℕ) := (startsN Q PA_147 LIM_147 GD_147 3 A_147).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_147_1 : (X_147.drop 1).all (fun c => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_147_0 : ((X_147.drop 0).take 1).all (fun c => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 c.1 c.2) = true :=
  allF Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 (by decide +kernel)

theorem R_147_0 : (X_147.drop 0).all (fun c => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 c.1 c.2) = true :=
  all_step X_147 _ 0 1 C_147_0 R_147_1

theorem s_147 : (startsN Q PA_147 LIM_147 GD_147 3 A_147).all (fun l => !goN Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 l 0) = true :=
  starts_of Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 A_147 R_147_0

theorem e147 : LB FU GOAL cols M_147 4 :=
  entry FU GOAL cols Q M_147 PA_147 Tg_147 Tn_147 LIM_147 GD_147 3 EL_147 A_147 trivial d_147 n_147 s_147

def PA_151 : ℕ := 0x55180000000

def Tg_151 : ℕ := 0xff180000000

def Tn_151 : ℕ := 0x5518000000000000000000

def LIM_151 : ℕ := 0

def GD_151 : ℕ := 0

def EL_151 : List (ℕ × ℕ) := []

def A_151 : List Rec := [(0x41000000000f180000000, 0, 0), (0x40080000000f0180000000, 0, 0), (0x11000000000ff000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_151 : datOK FU GOAL cols Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 EL_151 A_151 = true := by
  decide +kernel

theorem n_151 : A_151.Nodup := by
  decide +kernel

def X_151 : List (List Rec × ℕ) := (startsN Q PA_151 LIM_151 GD_151 3 A_151).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_151_1 : (X_151.drop 1).all (fun c => !goN Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_151_0 : ((X_151.drop 0).take 1).all (fun c => !goN Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 c.1 c.2) = true :=
  allF Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 (by decide +kernel)

theorem R_151_0 : (X_151.drop 0).all (fun c => !goN Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 c.1 c.2) = true :=
  all_step X_151 _ 0 1 C_151_0 R_151_1

theorem s_151 : (startsN Q PA_151 LIM_151 GD_151 3 A_151).all (fun l => !goN Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 l 0) = true :=
  starts_of Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 A_151 R_151_0

theorem e151 : LB FU GOAL cols M_151 4 :=
  entry FU GOAL cols Q M_151 PA_151 Tg_151 Tn_151 LIM_151 GD_151 3 EL_151 A_151 trivial d_151 n_151 s_151

def PA_159 : ℕ := 0x33600000000

def Tg_159 : ℕ := 0xffe00000000

def Tn_159 : ℕ := 0x3360000000000000000000

def LIM_159 : ℕ := 0

def GD_159 : ℕ := 0

def EL_159 : List (ℕ × ℕ) := []

def A_159 : List Rec := [(0x24000000000fe00000000, 0, 0), (0x20200000000f0e00000000, 0, 0), (0x11000000000ff000000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_159 : datOK FU GOAL cols Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 EL_159 A_159 = true := by
  decide +kernel

theorem n_159 : A_159.Nodup := by
  decide +kernel

def X_159 : List (List Rec × ℕ) := (startsN Q PA_159 LIM_159 GD_159 3 A_159).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_159_1 : (X_159.drop 1).all (fun c => !goN Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_159_0 : ((X_159.drop 0).take 1).all (fun c => !goN Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 c.1 c.2) = true :=
  allF Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 (by decide +kernel)

theorem R_159_0 : (X_159.drop 0).all (fun c => !goN Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 c.1 c.2) = true :=
  all_step X_159 _ 0 1 C_159_0 R_159_1

theorem s_159 : (startsN Q PA_159 LIM_159 GD_159 3 A_159).all (fun l => !goN Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 l 0) = true :=
  starts_of Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 A_159 R_159_0

theorem e159 : LB FU GOAL cols M_159 4 :=
  entry FU GOAL cols Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 EL_159 A_159 trivial d_159 n_159 s_159

def PA_163 : ℕ := 0x8619900cc

def Tg_163 : ℕ := 0xfffff00ff

def Tn_163 : ℕ := 0x8619900cc00000000000

def LIM_163 : ℕ := 0x10

def GD_163 : ℕ := 0x10

def EL_163 : List (ℕ × ℕ) := [(M_11, 4)]

def A_163 : List Rec := [(0x100088001861f00ff, 0, 0), (0x80101000400e07e1000f, 1, 0), (0x84001004000ff80100f0, 0, 0), (0x2088000000ffffe0000, 0, 0)]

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
  entry FU GOAL cols Q M_163 PA_163 Tg_163 Tn_163 LIM_163 GD_163 4 EL_163 A_163 ⟨e11, trivial⟩ d_163 n_163 s_163

def PA_167 : ℕ := 0xc104140caa

def Tg_167 : ℕ := 0xf1861f0fff

def Tn_167 : ℕ := 0xc104140caa00000000000

def LIM_167 : ℕ := 0x10

def GD_167 : ℕ := 0x10

def EL_167 : List (ℕ × ℕ) := [(M_91, 4)]

def A_167 : List Rec := [(0x100088001861f00ff, 0, 0), (0x80040008020f006010f0f, 0, 0), (0x41000004200f180010ff0, 0, 0), (0xc1040400000f1861e0000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_167 : datOK FU GOAL cols Q M_167 PA_167 Tg_167 Tn_167 LIM_167 GD_167 4 EL_167 A_167 = true := by
  decide +kernel

theorem n_167 : A_167.Nodup := by
  decide +kernel

def X_167 : List (List Rec × ℕ) := (startsN Q PA_167 LIM_167 GD_167 4 A_167).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_167_0 : (X_167.drop 0).all (fun c => !goN Q M_167 PA_167 Tg_167 Tn_167 LIM_167 GD_167 4 c.1 c.2) = true := by
  decide +kernel

theorem s_167 : (startsN Q PA_167 LIM_167 GD_167 4 A_167).all (fun l => !goN Q M_167 PA_167 Tg_167 Tn_167 LIM_167 GD_167 4 l 0) = true :=
  starts_of Q M_167 PA_167 Tg_167 Tn_167 LIM_167 GD_167 4 A_167 R_167_0

theorem e167 : LB FU GOAL cols M_167 5 :=
  entry FU GOAL cols Q M_167 PA_167 Tg_167 Tn_167 LIM_167 GD_167 4 EL_167 A_167 ⟨e91, trivial⟩ d_167 n_167 s_167

def PA_171 : ℕ := 0xc008212c099

def Tg_171 : ℕ := 0xf01861ff0ff

def Tn_171 : ℕ := 0xc008212c09900000000000

def LIM_171 : ℕ := 0x10

def GD_171 : ℕ := 0x10

def EL_171 : List (ℕ × ℕ) := [(M_99, 4)]

def A_171 : List Rec := [(0x100088001861f00ff, 0, 0), (0x80002008001f000601f00f, 0, 0), (0x40080004010f018001f0f0, 0, 0), (0xc0082020000f01861e0000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_171 : datOK FU GOAL cols Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 EL_171 A_171 = true := by
  decide +kernel

theorem n_171 : A_171.Nodup := by
  decide +kernel

def X_171 : List (List Rec × ℕ) := (startsN Q PA_171 LIM_171 GD_171 4 A_171).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_171_0 : (X_171.drop 0).all (fun c => !goN Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 c.1 c.2) = true := by
  decide +kernel

theorem s_171 : (startsN Q PA_171 LIM_171 GD_171 4 A_171).all (fun l => !goN Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 l 0) = true :=
  starts_of Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 A_171 R_171_0

theorem e171 : LB FU GOAL cols M_171 5 :=
  entry FU GOAL cols Q M_171 PA_171 Tg_171 Tn_171 LIM_171 GD_171 4 EL_171 A_171 ⟨e99, trivial⟩ d_171 n_171 s_171

def PA_173 : ℕ := 0x1701c00e0

def Tg_173 : ℕ := 0x1f81e00f0

def Tn_173 : ℕ := 0x41709c04e800000000000

def LIM_173 : ℕ := 0x10

def GD_173 : ℕ := 0x10

def EL_173 : List (ℕ × ℕ) := [(M_11, 4)]

def A_173 : List Rec := [(0x609800c8001f81e00f0, 0, 1), (0x41001404a8001801e00f0, 0, 0), (0x4150000460001f80000f0, 0, 0), (0x41308c0000001f81e0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_173 : datOK FU GOAL cols Q M_173 PA_173 Tg_173 Tn_173 LIM_173 GD_173 4 EL_173 A_173 = true := by
  decide +kernel

theorem n_173 : A_173.Nodup := by
  decide +kernel

def X_173 : List (List Rec × ℕ) := (startsN Q PA_173 LIM_173 GD_173 4 A_173).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_173_0 : (X_173.drop 0).all (fun c => !goN Q M_173 PA_173 Tg_173 Tn_173 LIM_173 GD_173 4 c.1 c.2) = true := by
  decide +kernel

theorem s_173 : (startsN Q PA_173 LIM_173 GD_173 4 A_173).all (fun l => !goN Q M_173 PA_173 Tg_173 Tn_173 LIM_173 GD_173 4 l 0) = true :=
  starts_of Q M_173 PA_173 Tg_173 Tn_173 LIM_173 GD_173 4 A_173 R_173_0

theorem e173 : LB FU GOAL cols M_173 5 :=
  entry FU GOAL cols Q M_173 PA_173 Tg_173 Tn_173 LIM_173 GD_173 4 EL_173 A_173 ⟨e11, trivial⟩ d_173 n_173 s_173

def PA_175 : ℕ := 0xac05410a06

def Tg_175 : ℕ := 0xfe07e10f0f

def Tn_175 : ℕ := 0xac05410a0600000000000

def LIM_175 : ℕ := 0

def GD_175 : ℕ := 0

def EL_175 : List (ℕ × ℕ) := []

def A_175 : List Rec := [(0x80101000400e07e1000f, 0, 0), (0x80040008020f006010f0f, 0, 0), (0x2c000102000fe00010f00, 0, 0), (0xa4044000000fe07e00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_175 : datOK FU GOAL cols Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 EL_175 A_175 = true := by
  decide +kernel

theorem n_175 : A_175.Nodup := by
  decide +kernel

def X_175 : List (List Rec × ℕ) := (startsN Q PA_175 LIM_175 GD_175 3 A_175).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_175_1 : (X_175.drop 1).all (fun c => !goN Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_175_0 : ((X_175.drop 0).take 1).all (fun c => !goN Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 c.1 c.2) = true :=
  allF Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 (by decide +kernel)

theorem R_175_0 : (X_175.drop 0).all (fun c => !goN Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 c.1 c.2) = true :=
  all_step X_175 _ 0 1 C_175_0 R_175_1

theorem s_175 : (startsN Q PA_175 LIM_175 GD_175 3 A_175).all (fun l => !goN Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 l 0) = true :=
  starts_of Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 A_175 R_175_0

theorem e175 : LB FU GOAL cols M_175 4 :=
  entry FU GOAL cols Q M_175 PA_175 Tg_175 Tn_175 LIM_175 GD_175 3 EL_175 A_175 trivial d_175 n_175 s_175

def PA_177 : ℕ := 0xe81a00d0

def Tg_177 : ℕ := 0x1f81e00f0

def Tn_177 : ℕ := 0x400e89a40d800000000000

def LIM_177 : ℕ := 0x10

def GD_177 : ℕ := 0x10

def EL_177 : List (ℕ × ℕ) := [(M_11, 4)]

def A_177 : List Rec := [(0x609800c8001f81e00f0, 0, 1), (0x40080124098001801e00f0, 0, 0), (0x400c8004050001f80000f0, 0, 0), (0x400a88a0000001f81e0000, 0, 0)]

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
  entry FU GOAL cols Q M_177 PA_177 Tg_177 Tn_177 LIM_177 GD_177 4 EL_177 A_177 ⟨e11, trivial⟩ d_177 n_177 s_177

def PA_179 : ℕ := 0xa0a0321a005

def Tg_179 : ℕ := 0xf0e07e1f00f

def Tn_179 : ℕ := 0xa0a0321a00500000000000

def LIM_179 : ℕ := 0

def GD_179 : ℕ := 0

def EL_179 : List (ℕ × ℕ) := []

def A_179 : List Rec := [(0x80101000400e07e1000f, 0, 0), (0x80002008001f000601f00f, 0, 0), (0x20a00012000f0e0001f000, 0, 0), (0xa0202200000f0e07e00000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_179 : datOK FU GOAL cols Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 EL_179 A_179 = true := by
  decide +kernel

theorem n_179 : A_179.Nodup := by
  decide +kernel

def X_179 : List (List Rec × ℕ) := (startsN Q PA_179 LIM_179 GD_179 3 A_179).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_179_1 : (X_179.drop 1).all (fun c => !goN Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_179_0 : ((X_179.drop 0).take 1).all (fun c => !goN Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 c.1 c.2) = true :=
  allF Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 (by decide +kernel)

theorem R_179_0 : (X_179.drop 0).all (fun c => !goN Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 c.1 c.2) = true :=
  all_step X_179 _ 0 1 C_179_0 R_179_1

theorem s_179 : (startsN Q PA_179 LIM_179 GD_179 3 A_179).all (fun l => !goN Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 l 0) = true :=
  starts_of Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 A_179 R_179_0

theorem e179 : LB FU GOAL cols M_179 4 :=
  entry FU GOAL cols Q M_179 PA_179 Tg_179 Tn_179 LIM_179 GD_179 3 EL_179 A_179 trivial d_179 n_179 s_179

theorem e183 : LB FU GOAL cols M_183 4 :=
  LB_weak FU GOAL cols _ 4 4 (by decide) (LB_inh FU GOAL cols M_123 M_183 4 (by decide +kernel) e123)

def PA_185 : ℕ := 0x5dc000e

def Tg_185 : ℕ := 0x7fe000f

def Tn_185 : ℕ := 0x8025dc088e00000000000

def LIM_185 : ℕ := 0x10

def GD_185 : ℕ := 0x10

def EL_185 : List (ℕ × ℕ) := [(M_35, 4)]

def A_185 : List Rec := [(0x2198008c00007fe000f, 0, 1), (0x800414088a000061e000f, 0, 0), (0x800540080600007e0000f, 0, 0), (0x8024cc000000007fe0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_185 : datOK FU GOAL cols Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 EL_185 A_185 = true := by
  decide +kernel

theorem n_185 : A_185.Nodup := by
  decide +kernel

def X_185 : List (List Rec × ℕ) := (startsN Q PA_185 LIM_185 GD_185 4 A_185).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_185_0 : (X_185.drop 0).all (fun c => !goN Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 c.1 c.2) = true := by
  decide +kernel

theorem s_185 : (startsN Q PA_185 LIM_185 GD_185 4 A_185).all (fun l => !goN Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 l 0) = true :=
  starts_of Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 A_185 R_185_0

theorem e185 : LB FU GOAL cols M_185 5 :=
  entry FU GOAL cols Q M_185 PA_185 Tg_185 Tn_185 LIM_185 GD_185 4 EL_185 A_185 ⟨e35, trivial⟩ d_185 n_185 s_185

def PA_187 : ℕ := 0x6d50010660

def Tg_187 : ℕ := 0xfff8010ff0

def Tn_187 : ℕ := 0x6d5001066000000000000

def LIM_187 : ℕ := 0

def GD_187 : ℕ := 0

def EL_187 : List (ℕ × ℕ) := []

def A_187 : List Rec := [(0x84001004000ff80100f0, 0, 0), (0x41000004200f180010ff0, 0, 0), (0x2c000102000fe00010f00, 0, 0), (0x65100000000fff8000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_187 : datOK FU GOAL cols Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 EL_187 A_187 = true := by
  decide +kernel

theorem n_187 : A_187.Nodup := by
  decide +kernel

def X_187 : List (List Rec × ℕ) := (startsN Q PA_187 LIM_187 GD_187 3 A_187).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_187_1 : (X_187.drop 1).all (fun c => !goN Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_187_0 : ((X_187.drop 0).take 1).all (fun c => !goN Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 c.1 c.2) = true :=
  allF Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 (by decide +kernel)

theorem R_187_0 : (X_187.drop 0).all (fun c => !goN Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 c.1 c.2) = true :=
  all_step X_187 _ 0 1 C_187_0 R_187_1

theorem s_187 : (startsN Q PA_187 LIM_187 GD_187 3 A_187).all (fun l => !goN Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 l 0) = true :=
  starts_of Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 A_187 R_187_0

theorem e187 : LB FU GOAL cols M_187 4 :=
  entry FU GOAL cols Q M_187 PA_187 Tg_187 Tn_187 LIM_187 GD_187 3 EL_187 A_187 trivial d_187 n_187 s_187

def PA_189 : ℕ := 0x3ba000d

def Tg_189 : ℕ := 0x7fe000f

def Tn_189 : ℕ := 0x80023ba808d00000000000

def LIM_189 : ℕ := 0x10

def GD_189 : ℕ := 0x10

def EL_189 : List (ℕ × ℕ) := [(M_35, 4)]

def A_189 : List Rec := [(0x2198008c00007fe000f, 0, 1), (0x80002128089000061e000f, 0, 0), (0x8000320800500007e0000f, 0, 0), (0x80022aa000000007fe0000, 0, 0)]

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
  entry FU GOAL cols Q M_189 PA_189 Tg_189 Tn_189 LIM_189 GD_189 4 EL_189 A_189 ⟨e35, trivial⟩ d_189 n_189 s_189

def PA_191 : ℕ := 0x60ac8016050

def Tg_191 : ℕ := 0xf0ff801f0f0

def Tn_191 : ℕ := 0x60ac801605000000000000

def LIM_191 : ℕ := 0

def GD_191 : ℕ := 0

def EL_191 : List (ℕ × ℕ) := []

def A_191 : List Rec := [(0x84001004000ff80100f0, 0, 0), (0x40080004010f018001f0f0, 0, 0), (0x20a00012000f0e0001f000, 0, 0), (0x60288000000f0ff8000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_191 : datOK FU GOAL cols Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 EL_191 A_191 = true := by
  decide +kernel

theorem n_191 : A_191.Nodup := by
  decide +kernel

def X_191 : List (List Rec × ℕ) := (startsN Q PA_191 LIM_191 GD_191 3 A_191).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_191_1 : (X_191.drop 1).all (fun c => !goN Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_191_0 : ((X_191.drop 0).take 1).all (fun c => !goN Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 c.1 c.2) = true :=
  allF Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 (by decide +kernel)

theorem R_191_0 : (X_191.drop 0).all (fun c => !goN Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 c.1 c.2) = true :=
  all_step X_191 _ 0 1 C_191_0 R_191_1

theorem s_191 : (startsN Q PA_191 LIM_191 GD_191 3 A_191).all (fun l => !goN Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 l 0) = true :=
  starts_of Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 A_191 R_191_0

theorem e191 : LB FU GOAL cols M_191 4 :=
  entry FU GOAL cols Q M_191 PA_191 Tg_191 Tn_191 LIM_191 GD_191 3 EL_191 A_191 trivial d_191 n_191 s_191

theorem e195 : LB FU GOAL cols M_195 4 :=
  LB_weak FU GOAL cols _ 4 4 (by decide) (LB_inh FU GOAL cols M_147 M_195 4 (by decide +kernel) e147)

def PA_199 : ℕ := 0x33e00013300

def Tg_199 : ℕ := 0xffe0001ff00

def Tn_199 : ℕ := 0x33e0001330000000000000

def LIM_199 : ℕ := 0x10

def GD_199 : ℕ := 0x10

def EL_199 : List (ℕ × ℕ) := [(M_159, 4)]

def A_199 : List Rec := [(0x2c000102000fe00010f00, 0, 0), (0x20a00012000f0e0001f000, 0, 0), (0x11000001100ff00001ff00, 0, 0), (0x33600000000ffe00000000, 0, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_199 : datOK FU GOAL cols Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 EL_199 A_199 = true := by
  decide +kernel

theorem n_199 : A_199.Nodup := by
  decide +kernel

def X_199 : List (List Rec × ℕ) := (startsN Q PA_199 LIM_199 GD_199 4 A_199).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_199_0 : (X_199.drop 0).all (fun c => !goN Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 c.1 c.2) = true := by
  decide +kernel

theorem s_199 : (startsN Q PA_199 LIM_199 GD_199 4 A_199).all (fun l => !goN Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 l 0) = true :=
  starts_of Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 A_199 R_199_0

theorem e199 : LB FU GOAL cols M_199 5 :=
  entry FU GOAL cols Q M_199 PA_199 Tg_199 Tn_199 LIM_199 GD_199 4 EL_199 A_199 ⟨e159, trivial⟩ d_199 n_199 s_199

def PA_201 : ℕ := 0x10eee

def Tg_201 : ℕ := 0x10fff

def Tn_201 : ℕ := 0x841110eee00000000000

def LIM_201 : ℕ := 0x10

def GD_201 : ℕ := 0x10

def EL_201 : List (ℕ × ℕ) := [(M_91, 4)]

def A_201 : List Rec := [(0x8411100cc000000100ff, 0, 0), (0x100caa00000010fff, 0, 1), (0x801010a0600000010f0f, 0, 0), (0x84001066000000010ff0, 0, 0)]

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
  entry FU GOAL cols Q M_201 PA_201 Tg_201 Tn_201 LIM_201 GD_201 4 EL_201 A_201 ⟨e91, trivial⟩ d_201 n_201 s_201

def PA_203 : ℕ := 0xe534cc0000

def Tg_203 : ℕ := 0xfffffe0000

def Tn_203 : ℕ := 0xe534cc000000000000000

def LIM_203 : ℕ := 0

def GD_203 : ℕ := 0

def EL_203 : List (ℕ × ℕ) := []

def A_203 : List Rec := [(0x2088000000ffffe0000, 0, 0), (0xc1040400000f1861e0000, 0, 0), (0xa4044000000fe07e00000, 0, 0), (0x65100000000fff8000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_203 : datOK FU GOAL cols Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 EL_203 A_203 = true := by
  decide +kernel

theorem n_203 : A_203.Nodup := by
  decide +kernel

def X_203 : List (List Rec × ℕ) := (startsN Q PA_203 LIM_203 GD_203 5 A_203).map (fun l => (l, 0))

def X_203_0 : List (List Rec × ℕ) := kidsN Q M_203 PA_203 LIM_203 GD_203 4 (X_203.getD 0 ([], 0)).1 (X_203.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_203_0_2 : (X_203_0.drop 24).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_203_0_1 : ((X_203_0.drop 22).take 2).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 c.1 c.2) = true :=
  allF Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 (by decide +kernel)

theorem R_203_0_1 : (X_203_0.drop 22).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 c.1 c.2) = true :=
  all_step X_203_0 _ 22 2 C_203_0_1 R_203_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_203_0_0 : ((X_203_0.drop 0).take 22).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 c.1 c.2) = true :=
  allF Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 (by decide +kernel)

theorem R_203_0_0 : (X_203_0.drop 0).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 c.1 c.2) = true :=
  all_step X_203_0 _ 0 22 C_203_0_0 R_203_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_203_1 : (X_203.drop 1).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_203_0 : finN Tg_203 Tn_203 (X_203.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_203_0 : ((X_203.drop 0).take 1).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 c.1 c.2) = true :=
  split1 Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 4 X_203 0 F_203_0 R_203_0_0

theorem R_203_0 : (X_203.drop 0).all (fun c => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 c.1 c.2) = true :=
  all_step X_203 _ 0 1 C_203_0 R_203_1

theorem s_203 : (startsN Q PA_203 LIM_203 GD_203 5 A_203).all (fun l => !goN Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 l 0) = true :=
  starts_of Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 A_203 R_203_0

theorem e203 : LB FU GOAL cols M_203 6 :=
  entry FU GOAL cols Q M_203 PA_203 Tg_203 Tn_203 LIM_203 GD_203 5 EL_203 A_203 trivial d_203 n_203 s_203

def PA_205 : ℕ := 0x1e0dd

def Tg_205 : ℕ := 0x1f0ff

def Tn_205 : ℕ := 0x84111e0dd00000000000

def LIM_205 : ℕ := 0x10

def GD_205 : ℕ := 0x10

def EL_205 : List (ℕ × ℕ) := [(M_99, 4)]

def A_205 : List Rec := [(0x8411100cc000000100ff, 0, 0), (0x10c0990000001f0ff, 0, 1), (0x80101a0050000001f00f, 0, 0), (0x8400160500000001f0f0, 0, 0)]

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
  entry FU GOAL cols Q M_205 PA_205 Tg_205 Tn_205 LIM_205 GD_205 4 EL_205 A_205 ⟨e99, trivial⟩ d_205 n_205 s_205

def PA_207 : ℕ := 0xe02aaaa0000

def Tg_207 : ℕ := 0xf0ffffe0000

def Tn_207 : ℕ := 0xe02aaaa000000000000000

def LIM_207 : ℕ := 0

def GD_207 : ℕ := 0

def EL_207 : List (ℕ × ℕ) := []

def A_207 : List Rec := [(0x2088000000ffffe0000, 0, 0), (0xc0082020000f01861e0000, 0, 0), (0xa0202200000f0e07e00000, 0, 0), (0x60288000000f0ff8000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_207 : datOK FU GOAL cols Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 EL_207 A_207 = true := by
  decide +kernel

theorem n_207 : A_207.Nodup := by
  decide +kernel

def X_207 : List (List Rec × ℕ) := (startsN Q PA_207 LIM_207 GD_207 5 A_207).map (fun l => (l, 0))

def X_207_0 : List (List Rec × ℕ) := kidsN Q M_207 PA_207 LIM_207 GD_207 4 (X_207.getD 0 ([], 0)).1 (X_207.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_207_0_2 : (X_207_0.drop 24).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_207_0_1 : ((X_207_0.drop 22).take 2).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 c.1 c.2) = true :=
  allF Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 (by decide +kernel)

theorem R_207_0_1 : (X_207_0.drop 22).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 c.1 c.2) = true :=
  all_step X_207_0 _ 22 2 C_207_0_1 R_207_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_207_0_0 : ((X_207_0.drop 0).take 22).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 c.1 c.2) = true :=
  allF Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 (by decide +kernel)

theorem R_207_0_0 : (X_207_0.drop 0).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 c.1 c.2) = true :=
  all_step X_207_0 _ 0 22 C_207_0_0 R_207_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_207_1 : (X_207.drop 1).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_207_0 : finN Tg_207 Tn_207 (X_207.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_207_0 : ((X_207.drop 0).take 1).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 c.1 c.2) = true :=
  split1 Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 4 X_207 0 F_207_0 R_207_0_0

theorem R_207_0 : (X_207.drop 0).all (fun c => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 c.1 c.2) = true :=
  all_step X_207 _ 0 1 C_207_0 R_207_1

theorem s_207 : (startsN Q PA_207 LIM_207 GD_207 5 A_207).all (fun l => !goN Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 l 0) = true :=
  starts_of Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 A_207 R_207_0

theorem e207 : LB FU GOAL cols M_207 6 :=
  entry FU GOAL cols Q M_207 PA_207 Tg_207 Tn_207 LIM_207 GD_207 5 EL_207 A_207 trivial d_207 n_207 s_207

def PA_209 : ℕ := 0xddbb

def Tg_209 : ℕ := 0x1ffff

def Tn_209 : ℕ := 0x10ddbb00000000000

def LIM_209 : ℕ := 0x94a52

def GD_209 : ℕ := 0x84210

def EL_209 : List (ℕ × ℕ) := [(M_91, 4), (M_99, 4), (M_123, 4), (M_147, 4)]

def A_209 : List Rec := [(0x100caa00000010fff, 0, 1), (0x10c0990000001f0ff, 0, 0x20), (0x99030000001ff0f, 0, 0x400), (0x55300000001fff0, 0, 0x8000)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_209 : datOK FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 EL_209 A_209 = true := by
  decide +kernel

theorem n_209 : A_209.Nodup := by
  decide +kernel

def X_209 : List (List Rec × ℕ) := (startsN Q PA_209 LIM_209 GD_209 6 A_209).map (fun l => (l, 0))

def X_209_0 : List (List Rec × ℕ) := kidsN Q M_209 PA_209 LIM_209 GD_209 5 (X_209.getD 0 ([], 0)).1 (X_209.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_209_0_3 : (X_209_0.drop 6).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_209_0_2 : ((X_209_0.drop 4).take 2).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true :=
  allF Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 (by decide +kernel)

theorem R_209_0_2 : (X_209_0.drop 4).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true :=
  all_step X_209_0 _ 4 2 C_209_0_2 R_209_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_209_0_1 : ((X_209_0.drop 2).take 2).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true :=
  allF Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 (by decide +kernel)

theorem R_209_0_1 : (X_209_0.drop 2).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true :=
  all_step X_209_0 _ 2 2 C_209_0_1 R_209_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_209_0_0 : ((X_209_0.drop 0).take 2).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true :=
  allF Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 (by decide +kernel)

theorem R_209_0_0 : (X_209_0.drop 0).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 c.1 c.2) = true :=
  all_step X_209_0 _ 0 2 C_209_0_0 R_209_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_209_1 : (X_209.drop 1).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_209_0 : finN Tg_209 Tn_209 (X_209.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_209_0 : ((X_209.drop 0).take 1).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 c.1 c.2) = true :=
  split1 Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 5 X_209 0 F_209_0 R_209_0_0

theorem R_209_0 : (X_209.drop 0).all (fun c => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 c.1 c.2) = true :=
  all_step X_209 _ 0 1 C_209_0 R_209_1

theorem s_209 : (startsN Q PA_209 LIM_209 GD_209 6 A_209).all (fun l => !goN Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 l 0) = true :=
  starts_of Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 A_209 R_209_0

theorem e209 : LB FU GOAL cols M_209 7 :=
  entry FU GOAL cols Q M_209 PA_209 Tg_209 Tn_209 LIM_209 GD_209 6 EL_209 A_209 ⟨e91, e99, e123, e147, trivial⟩ d_209 n_209 s_209

def PA_211 : ℕ := 0xdd186060000

def Tg_211 : ℕ := 0xff1861e0000

def Tn_211 : ℕ := 0xdd18606000000000000000

def LIM_211 : ℕ := 0x10

def GD_211 : ℕ := 0x10

def EL_211 : List (ℕ × ℕ) := [(M_127, 4)]

def A_211 : List Rec := [(0xc1040400000f1861e0000, 0, 0), (0xc0082020000f01861e0000, 0, 0), (0x99006000000ff006000000, 0, 1), (0x55180000000ff180000000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_211 : datOK FU GOAL cols Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 EL_211 A_211 = true := by
  decide +kernel

theorem n_211 : A_211.Nodup := by
  decide +kernel

def X_211 : List (List Rec × ℕ) := (startsN Q PA_211 LIM_211 GD_211 4 A_211).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_211_0 : (X_211.drop 0).all (fun c => !goN Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 c.1 c.2) = true := by
  decide +kernel

theorem s_211 : (startsN Q PA_211 LIM_211 GD_211 4 A_211).all (fun l => !goN Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 l 0) = true :=
  starts_of Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 A_211 R_211_0

theorem e211 : LB FU GOAL cols M_211 5 :=
  entry FU GOAL cols Q M_211 PA_211 Tg_211 Tn_211 LIM_211 GD_211 4 EL_211 A_211 ⟨e127, trivial⟩ d_211 n_211 s_211

def PA_213 : ℕ := 0x1bb07

def Tg_213 : ℕ := 0x1ff0f

def Tn_213 : ℕ := 0x80101bb0700000000000

def LIM_213 : ℕ := 0x10

def GD_213 : ℕ := 0x10

def EL_213 : List (ℕ × ℕ) := [(M_123, 4)]

def A_213 : List Rec := [(0x801010a0600000010f0f, 0, 0), (0x80101a0050000001f00f, 0, 0), (0x99030000001ff0f, 0, 1), (0x8000133000000001ff00, 0, 0)]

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
  entry FU GOAL cols Q M_213 PA_213 Tg_213 Tn_213 LIM_213 GD_213 4 EL_213 A_213 ⟨e123, trivial⟩ d_213 n_213 s_213

def PA_215 : ℕ := 0xbb606600000

def Tg_215 : ℕ := 0xffe07e00000

def Tn_215 : ℕ := 0xbb60660000000000000000

def LIM_215 : ℕ := 0x10

def GD_215 : ℕ := 0x10

def EL_215 : List (ℕ × ℕ) := [(M_127, 4)]

def A_215 : List Rec := [(0xa4044000000fe07e00000, 0, 0), (0xa0202200000f0e07e00000, 0, 0), (0x99006000000ff006000000, 0, 1), (0x33600000000ffe00000000, 0, 0)]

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
  entry FU GOAL cols Q M_215 PA_215 Tg_215 Tn_215 LIM_215 GD_215 4 EL_215 A_215 ⟨e127, trivial⟩ d_215 n_215 s_215

def PA_217 : ℕ := 0x17770

def Tg_217 : ℕ := 0x1fff0

def Tn_217 : ℕ := 0x84001777000000000000

def LIM_217 : ℕ := 0x10

def GD_217 : ℕ := 0x10

def EL_217 : List (ℕ × ℕ) := [(M_147, 4)]

def A_217 : List Rec := [(0x84001066000000010ff0, 0, 0), (0x8400160500000001f0f0, 0, 0), (0x55300000001fff0, 0, 1), (0x8000133000000001ff00, 0, 0)]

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
  entry FU GOAL cols Q M_217 PA_217 Tg_217 Tn_217 LIM_217 GD_217 4 EL_217 A_217 ⟨e147, trivial⟩ d_217 n_217 s_217

def PA_219 : ℕ := 0x77798000000

def Tg_219 : ℕ := 0xffff8000000

def Tn_219 : ℕ := 0x7779800000000000000000

def LIM_219 : ℕ := 0x10

def GD_219 : ℕ := 0x10

def EL_219 : List (ℕ × ℕ) := [(M_151, 4)]

def A_219 : List Rec := [(0x65100000000fff8000000, 0, 0), (0x60288000000f0ff8000000, 0, 0), (0x55180000000ff180000000, 0, 1), (0x33600000000ffe00000000, 0, 0)]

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
  entry FU GOAL cols Q M_219 PA_219 Tg_219 Tn_219 LIM_219 GD_219 4 EL_219 A_219 ⟨e151, trivial⟩ d_219 n_219 s_219

def PA_221 : ℕ := 0xed75dd0eee

def Tg_221 : ℕ := 0xffffff0fff

def Tn_221 : ℕ := 0xed75dd0eee00000000000

def LIM_221 : ℕ := 0x5294a52739ce72

def GD_221 : ℕ := 0x42108421084210

def EL_221 : List (ℕ × ℕ) := [(M_203, 6), (M_201, 5), (M_163, 5), (M_185, 5), (M_167, 5), (M_173, 5), (M_91, 4), (M_35, 4), (M_175, 4), (M_187, 4), (M_11, 4)]

def A_221 : List Rec := [(0x8619900cc00fffff00ff, 0, 0x4000800000400), (0xc104140caa0f1861f0fff, 0, 0x40100000), (0xac05410a060fe07e10f0f, 0x4000002000000, 0x10000000000), (0x6d500106600fff8010ff0, 0x800008000, 0x200000000000), (0xe534cc00000fffffe0000, 0x40000020, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_221 : datOK FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 EL_221 A_221 = true := by
  decide +kernel

theorem n_221 : A_221.Nodup := by
  decide +kernel

def X_221 : List (List Rec × ℕ) := (startsN Q PA_221 LIM_221 GD_221 8 A_221).map (fun l => (l, 0))

def X_221_0 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 7 (X_221.getD 0 ([], 0)).1 (X_221.getD 0 ([], 0)).2

def X_221_0_0 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 0 ([], 0)).1 (X_221_0.getD 0 ([], 0)).2

def X_221_0_4 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 4 ([], 0)).1 (X_221_0.getD 4 ([], 0)).2

def X_221_0_8 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 8 ([], 0)).1 (X_221_0.getD 8 ([], 0)).2

def X_221_0_12 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 12 ([], 0)).1 (X_221_0.getD 12 ([], 0)).2

def X_221_0_14 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 14 ([], 0)).1 (X_221_0.getD 14 ([], 0)).2

def X_221_0_16 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 16 ([], 0)).1 (X_221_0.getD 16 ([], 0)).2

def X_221_0_18 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 18 ([], 0)).1 (X_221_0.getD 18 ([], 0)).2

def X_221_0_20 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 20 ([], 0)).1 (X_221_0.getD 20 ([], 0)).2

def X_221_0_22 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 22 ([], 0)).1 (X_221_0.getD 22 ([], 0)).2

def X_221_0_24 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 24 ([], 0)).1 (X_221_0.getD 24 ([], 0)).2

def X_221_0_25 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 25 ([], 0)).1 (X_221_0.getD 25 ([], 0)).2

def X_221_0_26 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 26 ([], 0)).1 (X_221_0.getD 26 ([], 0)).2

def X_221_0_27 : List (List Rec × ℕ) := kidsN Q M_221 PA_221 LIM_221 GD_221 6 (X_221_0.getD 27 ([], 0)).1 (X_221_0.getD 27 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_27_9 : (X_221_0_27.drop 28).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_8 : ((X_221_0_27.drop 25).take 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_8 : (X_221_0_27.drop 25).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 25 3 C_221_0_27_8 R_221_0_27_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_7 : ((X_221_0_27.drop 23).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_7 : (X_221_0_27.drop 23).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 23 2 C_221_0_27_7 R_221_0_27_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_6 : ((X_221_0_27.drop 21).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_6 : (X_221_0_27.drop 21).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 21 2 C_221_0_27_6 R_221_0_27_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_5 : ((X_221_0_27.drop 18).take 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_5 : (X_221_0_27.drop 18).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 18 3 C_221_0_27_5 R_221_0_27_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_4 : ((X_221_0_27.drop 16).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_4 : (X_221_0_27.drop 16).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 16 2 C_221_0_27_4 R_221_0_27_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_3 : ((X_221_0_27.drop 10).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_3 : (X_221_0_27.drop 10).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 10 6 C_221_0_27_3 R_221_0_27_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_2 : ((X_221_0_27.drop 6).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_2 : (X_221_0_27.drop 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 6 4 C_221_0_27_2 R_221_0_27_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_1 : ((X_221_0_27.drop 4).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_1 : (X_221_0_27.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 4 2 C_221_0_27_1 R_221_0_27_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_27_0 : ((X_221_0_27.drop 0).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_27_0 : (X_221_0_27.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_27 _ 0 4 C_221_0_27_0 R_221_0_27_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_26_2 : (X_221_0_26.drop 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_26_1 : ((X_221_0_26.drop 4).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_26_1 : (X_221_0_26.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_26 _ 4 2 C_221_0_26_1 R_221_0_26_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_26_0 : ((X_221_0_26.drop 0).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_26_0 : (X_221_0_26.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_26 _ 0 4 C_221_0_26_0 R_221_0_26_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_25_2 : (X_221_0_25.drop 18).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_25_1 : ((X_221_0_25.drop 12).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_25_1 : (X_221_0_25.drop 12).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_25 _ 12 6 C_221_0_25_1 R_221_0_25_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_25_0 : ((X_221_0_25.drop 0).take 12).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_25_0 : (X_221_0_25.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_25 _ 0 12 C_221_0_25_0 R_221_0_25_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_24_3 : (X_221_0_24.drop 18).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_24_2 : ((X_221_0_24.drop 11).take 7).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_24_2 : (X_221_0_24.drop 11).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_24 _ 11 7 C_221_0_24_2 R_221_0_24_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_24_1 : ((X_221_0_24.drop 4).take 7).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_24_1 : (X_221_0_24.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_24 _ 4 7 C_221_0_24_1 R_221_0_24_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_24_0 : ((X_221_0_24.drop 0).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_24_0 : (X_221_0_24.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_24 _ 0 4 C_221_0_24_0 R_221_0_24_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_22_6 : (X_221_0_22.drop 26).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_22_5 : ((X_221_0_22.drop 22).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_22_5 : (X_221_0_22.drop 22).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_22 _ 22 4 C_221_0_22_5 R_221_0_22_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_22_4 : ((X_221_0_22.drop 16).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_22_4 : (X_221_0_22.drop 16).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_22 _ 16 6 C_221_0_22_4 R_221_0_22_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_22_3 : ((X_221_0_22.drop 9).take 7).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_22_3 : (X_221_0_22.drop 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_22 _ 9 7 C_221_0_22_3 R_221_0_22_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_22_2 : ((X_221_0_22.drop 3).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_22_2 : (X_221_0_22.drop 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_22 _ 3 6 C_221_0_22_2 R_221_0_22_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_22_1 : ((X_221_0_22.drop 1).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_22_1 : (X_221_0_22.drop 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_22 _ 1 2 C_221_0_22_1 R_221_0_22_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_22_0 : ((X_221_0_22.drop 0).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_22_0 : (X_221_0_22.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_22 _ 0 1 C_221_0_22_0 R_221_0_22_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_20_2 : (X_221_0_20.drop 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_20_1 : ((X_221_0_20.drop 8).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_20_1 : (X_221_0_20.drop 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_20 _ 8 1 C_221_0_20_1 R_221_0_20_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_20_0 : ((X_221_0_20.drop 0).take 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_20_0 : (X_221_0_20.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_20 _ 0 8 C_221_0_20_0 R_221_0_20_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_18_6 : (X_221_0_18.drop 26).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_18_5 : ((X_221_0_18.drop 22).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_18_5 : (X_221_0_18.drop 22).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_18 _ 22 4 C_221_0_18_5 R_221_0_18_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_18_4 : ((X_221_0_18.drop 16).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_18_4 : (X_221_0_18.drop 16).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_18 _ 16 6 C_221_0_18_4 R_221_0_18_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_18_3 : ((X_221_0_18.drop 9).take 7).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_18_3 : (X_221_0_18.drop 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_18 _ 9 7 C_221_0_18_3 R_221_0_18_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_18_2 : ((X_221_0_18.drop 3).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_18_2 : (X_221_0_18.drop 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_18 _ 3 6 C_221_0_18_2 R_221_0_18_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_18_1 : ((X_221_0_18.drop 1).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_18_1 : (X_221_0_18.drop 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_18 _ 1 2 C_221_0_18_1 R_221_0_18_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_18_0 : ((X_221_0_18.drop 0).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_18_0 : (X_221_0_18.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_18 _ 0 1 C_221_0_18_0 R_221_0_18_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_16_2 : (X_221_0_16.drop 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_16_1 : ((X_221_0_16.drop 8).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_16_1 : (X_221_0_16.drop 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_16 _ 8 1 C_221_0_16_1 R_221_0_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_16_0 : ((X_221_0_16.drop 0).take 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_16_0 : (X_221_0_16.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_16 _ 0 8 C_221_0_16_0 R_221_0_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_14_2 : (X_221_0_14.drop 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_14_1 : ((X_221_0_14.drop 6).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_14_1 : (X_221_0_14.drop 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_14 _ 6 2 C_221_0_14_1 R_221_0_14_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_14_0 : ((X_221_0_14.drop 0).take 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_14_0 : (X_221_0_14.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_14 _ 0 6 C_221_0_14_0 R_221_0_14_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_12_3 : (X_221_0_12.drop 11).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_12_2 : ((X_221_0_12.drop 10).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_12_2 : (X_221_0_12.drop 10).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_12 _ 10 1 C_221_0_12_2 R_221_0_12_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_12_1 : ((X_221_0_12.drop 8).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_12_1 : (X_221_0_12.drop 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_12 _ 8 2 C_221_0_12_1 R_221_0_12_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_12_0 : ((X_221_0_12.drop 0).take 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_12_0 : (X_221_0_12.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_12 _ 0 8 C_221_0_12_0 R_221_0_12_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_8_2 : (X_221_0_8.drop 13).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_8_1 : ((X_221_0_8.drop 4).take 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_8_1 : (X_221_0_8.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_8 _ 4 9 C_221_0_8_1 R_221_0_8_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_8_0 : ((X_221_0_8.drop 0).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_8_0 : (X_221_0_8.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_8 _ 0 4 C_221_0_8_0 R_221_0_8_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_4_2 : (X_221_0_4.drop 13).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_4_1 : ((X_221_0_4.drop 4).take 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_4_1 : (X_221_0_4.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_4 _ 4 9 C_221_0_4_1 R_221_0_4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_4_0 : ((X_221_0_4.drop 0).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_4_0 : (X_221_0_4.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_4 _ 0 4 C_221_0_4_0 R_221_0_4_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_0_7 : (X_221_0_0.drop 21).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_6 : ((X_221_0_0.drop 20).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_6 : (X_221_0_0.drop 20).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 20 1 C_221_0_0_6 R_221_0_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_5 : ((X_221_0_0.drop 17).take 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_5 : (X_221_0_0.drop 17).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 17 3 C_221_0_0_5 R_221_0_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_4 : ((X_221_0_0.drop 12).take 5).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_4 : (X_221_0_0.drop 12).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 12 5 C_221_0_0_4 R_221_0_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_3 : ((X_221_0_0.drop 8).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_3 : (X_221_0_0.drop 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 8 4 C_221_0_0_3 R_221_0_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_2 : ((X_221_0_0.drop 4).take 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_2 : (X_221_0_0.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 4 4 C_221_0_0_2 R_221_0_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_1 : ((X_221_0_0.drop 3).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_1 : (X_221_0_0.drop 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 3 1 C_221_0_0_1 R_221_0_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_0_0 : ((X_221_0_0.drop 0).take 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 (by decide +kernel)

theorem R_221_0_0_0 : (X_221_0_0.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 c.1 c.2) = true :=
  all_step X_221_0_0 _ 0 3 C_221_0_0_0 R_221_0_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_0_27 : (X_221_0.drop 34).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_26 : ((X_221_0.drop 31).take 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_26 : (X_221_0.drop 31).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 31 3 C_221_0_26 R_221_0_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_25 : ((X_221_0.drop 29).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_25 : (X_221_0.drop 29).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 29 2 C_221_0_25 R_221_0_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_24 : ((X_221_0.drop 28).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_24 : (X_221_0.drop 28).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 28 1 C_221_0_24 R_221_0_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_23 : finN Tg_221 Tn_221 (X_221_0.getD 27 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_23 : ((X_221_0.drop 27).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 27 F_221_0_23 R_221_0_27_0

theorem R_221_0_23 : (X_221_0.drop 27).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 27 1 C_221_0_23 R_221_0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_22 : finN Tg_221 Tn_221 (X_221_0.getD 26 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_22 : ((X_221_0.drop 26).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 26 F_221_0_22 R_221_0_26_0

theorem R_221_0_22 : (X_221_0.drop 26).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 26 1 C_221_0_22 R_221_0_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_21 : finN Tg_221 Tn_221 (X_221_0.getD 25 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_21 : ((X_221_0.drop 25).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 25 F_221_0_21 R_221_0_25_0

theorem R_221_0_21 : (X_221_0.drop 25).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 25 1 C_221_0_21 R_221_0_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_20 : finN Tg_221 Tn_221 (X_221_0.getD 24 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_20 : ((X_221_0.drop 24).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 24 F_221_0_20 R_221_0_24_0

theorem R_221_0_20 : (X_221_0.drop 24).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 24 1 C_221_0_20 R_221_0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_19 : ((X_221_0.drop 23).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_19 : (X_221_0.drop 23).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 23 1 C_221_0_19 R_221_0_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_18 : finN Tg_221 Tn_221 (X_221_0.getD 22 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_18 : ((X_221_0.drop 22).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 22 F_221_0_18 R_221_0_22_0

theorem R_221_0_18 : (X_221_0.drop 22).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 22 1 C_221_0_18 R_221_0_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_17 : ((X_221_0.drop 21).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_17 : (X_221_0.drop 21).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 21 1 C_221_0_17 R_221_0_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_16 : finN Tg_221 Tn_221 (X_221_0.getD 20 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_16 : ((X_221_0.drop 20).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 20 F_221_0_16 R_221_0_20_0

theorem R_221_0_16 : (X_221_0.drop 20).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 20 1 C_221_0_16 R_221_0_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_15 : ((X_221_0.drop 19).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_15 : (X_221_0.drop 19).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 19 1 C_221_0_15 R_221_0_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_14 : finN Tg_221 Tn_221 (X_221_0.getD 18 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_14 : ((X_221_0.drop 18).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 18 F_221_0_14 R_221_0_18_0

theorem R_221_0_14 : (X_221_0.drop 18).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 18 1 C_221_0_14 R_221_0_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_13 : ((X_221_0.drop 17).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_13 : (X_221_0.drop 17).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 17 1 C_221_0_13 R_221_0_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_12 : finN Tg_221 Tn_221 (X_221_0.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_12 : ((X_221_0.drop 16).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 16 F_221_0_12 R_221_0_16_0

theorem R_221_0_12 : (X_221_0.drop 16).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 16 1 C_221_0_12 R_221_0_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_11 : ((X_221_0.drop 15).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_11 : (X_221_0.drop 15).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 15 1 C_221_0_11 R_221_0_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_10 : finN Tg_221 Tn_221 (X_221_0.getD 14 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_10 : ((X_221_0.drop 14).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 14 F_221_0_10 R_221_0_14_0

theorem R_221_0_10 : (X_221_0.drop 14).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 14 1 C_221_0_10 R_221_0_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_9 : ((X_221_0.drop 13).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_9 : (X_221_0.drop 13).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 13 1 C_221_0_9 R_221_0_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_8 : finN Tg_221 Tn_221 (X_221_0.getD 12 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_8 : ((X_221_0.drop 12).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 12 F_221_0_8 R_221_0_12_0

theorem R_221_0_8 : (X_221_0.drop 12).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 12 1 C_221_0_8 R_221_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_7 : ((X_221_0.drop 10).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_7 : (X_221_0.drop 10).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 10 2 C_221_0_7 R_221_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_6 : ((X_221_0.drop 9).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_6 : (X_221_0.drop 9).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 9 1 C_221_0_6 R_221_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_5 : finN Tg_221 Tn_221 (X_221_0.getD 8 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_5 : ((X_221_0.drop 8).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 8 F_221_0_5 R_221_0_8_0

theorem R_221_0_5 : (X_221_0.drop 8).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 8 1 C_221_0_5 R_221_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_4 : ((X_221_0.drop 6).take 2).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_4 : (X_221_0.drop 6).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 6 2 C_221_0_4 R_221_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_3 : ((X_221_0.drop 5).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_3 : (X_221_0.drop 5).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 5 1 C_221_0_3 R_221_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_2 : finN Tg_221 Tn_221 (X_221_0.getD 4 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_2 : ((X_221_0.drop 4).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 4 F_221_0_2 R_221_0_4_0

theorem R_221_0_2 : (X_221_0.drop 4).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 4 1 C_221_0_2 R_221_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_221_0_1 : ((X_221_0.drop 1).take 3).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  allF Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 (by decide +kernel)

theorem R_221_0_1 : (X_221_0.drop 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 1 3 C_221_0_1 R_221_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0_0 : finN Tg_221 Tn_221 (X_221_0.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0_0 : ((X_221_0.drop 0).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 6 X_221_0 0 F_221_0_0 R_221_0_0_0

theorem R_221_0_0 : (X_221_0.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 c.1 c.2) = true :=
  all_step X_221_0 _ 0 1 C_221_0_0 R_221_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_221_1 : (X_221.drop 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_221_0 : finN Tg_221 Tn_221 (X_221.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_221_0 : ((X_221.drop 0).take 1).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 c.1 c.2) = true :=
  split1 Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 7 X_221 0 F_221_0 R_221_0_0

theorem R_221_0 : (X_221.drop 0).all (fun c => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 c.1 c.2) = true :=
  all_step X_221 _ 0 1 C_221_0 R_221_1

theorem s_221 : (startsN Q PA_221 LIM_221 GD_221 8 A_221).all (fun l => !goN Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 l 0) = true :=
  starts_of Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 A_221 R_221_0

theorem e221 : LB FU GOAL cols M_221 9 :=
  entry FU GOAL cols Q M_221 PA_221 Tg_221 Tn_221 LIM_221 GD_221 8 EL_221 A_221 ⟨e203, e201, e163, e185, e167, e173, e91, e35, e175, e187, e11, trivial⟩ d_221 n_221 s_221

def PA_223 : ℕ := 0xe0aebbbe0dd

def Tg_223 : ℕ := 0xf0ffffff0ff

def Tn_223 : ℕ := 0xe0aebbbe0dd00000000000

def LIM_223 : ℕ := 0x5294a52739ce72

def GD_223 : ℕ := 0x42108421084210

def EL_223 : List (ℕ × ℕ) := [(M_207, 6), (M_205, 5), (M_163, 5), (M_189, 5), (M_171, 5), (M_177, 5), (M_99, 4), (M_35, 4), (M_179, 4), (M_191, 4), (M_11, 4)]

def A_223 : List Rec := [(0x8619900cc00fffff00ff, 0, 0x4000800000400), (0xc008212c099f01861ff0ff, 0, 0x40100000), (0xa0a0321a005f0e07e1f00f, 0x4000002000000, 0x10000000000), (0x60ac8016050f0ff801f0f0, 0x800008000, 0x200000000000), (0xe02aaaa0000f0ffffe0000, 0x40000020, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_223 : datOK FU GOAL cols Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 EL_223 A_223 = true := by
  decide +kernel

theorem n_223 : A_223.Nodup := by
  decide +kernel

def X_223 : List (List Rec × ℕ) := (startsN Q PA_223 LIM_223 GD_223 8 A_223).map (fun l => (l, 0))

def X_223_0 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 7 (X_223.getD 0 ([], 0)).1 (X_223.getD 0 ([], 0)).2

def X_223_0_0 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 0 ([], 0)).1 (X_223_0.getD 0 ([], 0)).2

def X_223_0_4 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 4 ([], 0)).1 (X_223_0.getD 4 ([], 0)).2

def X_223_0_8 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 8 ([], 0)).1 (X_223_0.getD 8 ([], 0)).2

def X_223_0_12 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 12 ([], 0)).1 (X_223_0.getD 12 ([], 0)).2

def X_223_0_14 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 14 ([], 0)).1 (X_223_0.getD 14 ([], 0)).2

def X_223_0_16 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 16 ([], 0)).1 (X_223_0.getD 16 ([], 0)).2

def X_223_0_18 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 18 ([], 0)).1 (X_223_0.getD 18 ([], 0)).2

def X_223_0_20 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 20 ([], 0)).1 (X_223_0.getD 20 ([], 0)).2

def X_223_0_22 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 22 ([], 0)).1 (X_223_0.getD 22 ([], 0)).2

def X_223_0_24 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 24 ([], 0)).1 (X_223_0.getD 24 ([], 0)).2

def X_223_0_25 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 25 ([], 0)).1 (X_223_0.getD 25 ([], 0)).2

def X_223_0_26 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 26 ([], 0)).1 (X_223_0.getD 26 ([], 0)).2

def X_223_0_27 : List (List Rec × ℕ) := kidsN Q M_223 PA_223 LIM_223 GD_223 6 (X_223_0.getD 27 ([], 0)).1 (X_223_0.getD 27 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_27_9 : (X_223_0_27.drop 28).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_8 : ((X_223_0_27.drop 25).take 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_8 : (X_223_0_27.drop 25).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 25 3 C_223_0_27_8 R_223_0_27_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_7 : ((X_223_0_27.drop 23).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_7 : (X_223_0_27.drop 23).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 23 2 C_223_0_27_7 R_223_0_27_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_6 : ((X_223_0_27.drop 21).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_6 : (X_223_0_27.drop 21).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 21 2 C_223_0_27_6 R_223_0_27_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_5 : ((X_223_0_27.drop 18).take 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_5 : (X_223_0_27.drop 18).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 18 3 C_223_0_27_5 R_223_0_27_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_4 : ((X_223_0_27.drop 16).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_4 : (X_223_0_27.drop 16).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 16 2 C_223_0_27_4 R_223_0_27_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_3 : ((X_223_0_27.drop 10).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_3 : (X_223_0_27.drop 10).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 10 6 C_223_0_27_3 R_223_0_27_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_2 : ((X_223_0_27.drop 6).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_2 : (X_223_0_27.drop 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 6 4 C_223_0_27_2 R_223_0_27_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_1 : ((X_223_0_27.drop 4).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_1 : (X_223_0_27.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 4 2 C_223_0_27_1 R_223_0_27_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_27_0 : ((X_223_0_27.drop 0).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_27_0 : (X_223_0_27.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_27 _ 0 4 C_223_0_27_0 R_223_0_27_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_26_2 : (X_223_0_26.drop 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_26_1 : ((X_223_0_26.drop 4).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_26_1 : (X_223_0_26.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_26 _ 4 2 C_223_0_26_1 R_223_0_26_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_26_0 : ((X_223_0_26.drop 0).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_26_0 : (X_223_0_26.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_26 _ 0 4 C_223_0_26_0 R_223_0_26_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_25_2 : (X_223_0_25.drop 18).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_25_1 : ((X_223_0_25.drop 12).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_25_1 : (X_223_0_25.drop 12).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_25 _ 12 6 C_223_0_25_1 R_223_0_25_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_25_0 : ((X_223_0_25.drop 0).take 12).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_25_0 : (X_223_0_25.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_25 _ 0 12 C_223_0_25_0 R_223_0_25_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_24_3 : (X_223_0_24.drop 18).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_24_2 : ((X_223_0_24.drop 11).take 7).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_24_2 : (X_223_0_24.drop 11).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_24 _ 11 7 C_223_0_24_2 R_223_0_24_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_24_1 : ((X_223_0_24.drop 4).take 7).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_24_1 : (X_223_0_24.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_24 _ 4 7 C_223_0_24_1 R_223_0_24_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_24_0 : ((X_223_0_24.drop 0).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_24_0 : (X_223_0_24.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_24 _ 0 4 C_223_0_24_0 R_223_0_24_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_22_6 : (X_223_0_22.drop 26).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_22_5 : ((X_223_0_22.drop 22).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_22_5 : (X_223_0_22.drop 22).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_22 _ 22 4 C_223_0_22_5 R_223_0_22_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_22_4 : ((X_223_0_22.drop 16).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_22_4 : (X_223_0_22.drop 16).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_22 _ 16 6 C_223_0_22_4 R_223_0_22_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_22_3 : ((X_223_0_22.drop 9).take 7).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_22_3 : (X_223_0_22.drop 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_22 _ 9 7 C_223_0_22_3 R_223_0_22_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_22_2 : ((X_223_0_22.drop 3).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_22_2 : (X_223_0_22.drop 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_22 _ 3 6 C_223_0_22_2 R_223_0_22_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_22_1 : ((X_223_0_22.drop 1).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_22_1 : (X_223_0_22.drop 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_22 _ 1 2 C_223_0_22_1 R_223_0_22_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_22_0 : ((X_223_0_22.drop 0).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_22_0 : (X_223_0_22.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_22 _ 0 1 C_223_0_22_0 R_223_0_22_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_20_2 : (X_223_0_20.drop 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_20_1 : ((X_223_0_20.drop 8).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_20_1 : (X_223_0_20.drop 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_20 _ 8 1 C_223_0_20_1 R_223_0_20_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_20_0 : ((X_223_0_20.drop 0).take 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_20_0 : (X_223_0_20.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_20 _ 0 8 C_223_0_20_0 R_223_0_20_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_18_6 : (X_223_0_18.drop 26).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_18_5 : ((X_223_0_18.drop 22).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_18_5 : (X_223_0_18.drop 22).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_18 _ 22 4 C_223_0_18_5 R_223_0_18_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_18_4 : ((X_223_0_18.drop 16).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_18_4 : (X_223_0_18.drop 16).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_18 _ 16 6 C_223_0_18_4 R_223_0_18_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_18_3 : ((X_223_0_18.drop 9).take 7).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_18_3 : (X_223_0_18.drop 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_18 _ 9 7 C_223_0_18_3 R_223_0_18_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_18_2 : ((X_223_0_18.drop 3).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_18_2 : (X_223_0_18.drop 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_18 _ 3 6 C_223_0_18_2 R_223_0_18_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_18_1 : ((X_223_0_18.drop 1).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_18_1 : (X_223_0_18.drop 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_18 _ 1 2 C_223_0_18_1 R_223_0_18_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_18_0 : ((X_223_0_18.drop 0).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_18_0 : (X_223_0_18.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_18 _ 0 1 C_223_0_18_0 R_223_0_18_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_16_2 : (X_223_0_16.drop 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_16_1 : ((X_223_0_16.drop 8).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_16_1 : (X_223_0_16.drop 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_16 _ 8 1 C_223_0_16_1 R_223_0_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_16_0 : ((X_223_0_16.drop 0).take 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_16_0 : (X_223_0_16.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_16 _ 0 8 C_223_0_16_0 R_223_0_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_14_2 : (X_223_0_14.drop 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_14_1 : ((X_223_0_14.drop 6).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_14_1 : (X_223_0_14.drop 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_14 _ 6 2 C_223_0_14_1 R_223_0_14_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_14_0 : ((X_223_0_14.drop 0).take 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_14_0 : (X_223_0_14.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_14 _ 0 6 C_223_0_14_0 R_223_0_14_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_12_3 : (X_223_0_12.drop 11).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_12_2 : ((X_223_0_12.drop 10).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_12_2 : (X_223_0_12.drop 10).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_12 _ 10 1 C_223_0_12_2 R_223_0_12_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_12_1 : ((X_223_0_12.drop 8).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_12_1 : (X_223_0_12.drop 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_12 _ 8 2 C_223_0_12_1 R_223_0_12_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_12_0 : ((X_223_0_12.drop 0).take 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_12_0 : (X_223_0_12.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_12 _ 0 8 C_223_0_12_0 R_223_0_12_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_8_2 : (X_223_0_8.drop 13).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_8_1 : ((X_223_0_8.drop 4).take 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_8_1 : (X_223_0_8.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_8 _ 4 9 C_223_0_8_1 R_223_0_8_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_8_0 : ((X_223_0_8.drop 0).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_8_0 : (X_223_0_8.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_8 _ 0 4 C_223_0_8_0 R_223_0_8_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_4_2 : (X_223_0_4.drop 13).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_4_1 : ((X_223_0_4.drop 4).take 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_4_1 : (X_223_0_4.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_4 _ 4 9 C_223_0_4_1 R_223_0_4_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_4_0 : ((X_223_0_4.drop 0).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_4_0 : (X_223_0_4.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_4 _ 0 4 C_223_0_4_0 R_223_0_4_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_0_7 : (X_223_0_0.drop 21).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_6 : ((X_223_0_0.drop 20).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_6 : (X_223_0_0.drop 20).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 20 1 C_223_0_0_6 R_223_0_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_5 : ((X_223_0_0.drop 17).take 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_5 : (X_223_0_0.drop 17).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 17 3 C_223_0_0_5 R_223_0_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_4 : ((X_223_0_0.drop 12).take 5).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_4 : (X_223_0_0.drop 12).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 12 5 C_223_0_0_4 R_223_0_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_3 : ((X_223_0_0.drop 8).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_3 : (X_223_0_0.drop 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 8 4 C_223_0_0_3 R_223_0_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_2 : ((X_223_0_0.drop 4).take 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_2 : (X_223_0_0.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 4 4 C_223_0_0_2 R_223_0_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_1 : ((X_223_0_0.drop 3).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_1 : (X_223_0_0.drop 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 3 1 C_223_0_0_1 R_223_0_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_0_0 : ((X_223_0_0.drop 0).take 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 (by decide +kernel)

theorem R_223_0_0_0 : (X_223_0_0.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 c.1 c.2) = true :=
  all_step X_223_0_0 _ 0 3 C_223_0_0_0 R_223_0_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_0_27 : (X_223_0.drop 34).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_26 : ((X_223_0.drop 31).take 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_26 : (X_223_0.drop 31).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 31 3 C_223_0_26 R_223_0_27

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_25 : ((X_223_0.drop 29).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_25 : (X_223_0.drop 29).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 29 2 C_223_0_25 R_223_0_26

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_24 : ((X_223_0.drop 28).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_24 : (X_223_0.drop 28).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 28 1 C_223_0_24 R_223_0_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_23 : finN Tg_223 Tn_223 (X_223_0.getD 27 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_23 : ((X_223_0.drop 27).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 27 F_223_0_23 R_223_0_27_0

theorem R_223_0_23 : (X_223_0.drop 27).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 27 1 C_223_0_23 R_223_0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_22 : finN Tg_223 Tn_223 (X_223_0.getD 26 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_22 : ((X_223_0.drop 26).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 26 F_223_0_22 R_223_0_26_0

theorem R_223_0_22 : (X_223_0.drop 26).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 26 1 C_223_0_22 R_223_0_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_21 : finN Tg_223 Tn_223 (X_223_0.getD 25 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_21 : ((X_223_0.drop 25).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 25 F_223_0_21 R_223_0_25_0

theorem R_223_0_21 : (X_223_0.drop 25).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 25 1 C_223_0_21 R_223_0_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_20 : finN Tg_223 Tn_223 (X_223_0.getD 24 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_20 : ((X_223_0.drop 24).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 24 F_223_0_20 R_223_0_24_0

theorem R_223_0_20 : (X_223_0.drop 24).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 24 1 C_223_0_20 R_223_0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_19 : ((X_223_0.drop 23).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_19 : (X_223_0.drop 23).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 23 1 C_223_0_19 R_223_0_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_18 : finN Tg_223 Tn_223 (X_223_0.getD 22 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_18 : ((X_223_0.drop 22).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 22 F_223_0_18 R_223_0_22_0

theorem R_223_0_18 : (X_223_0.drop 22).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 22 1 C_223_0_18 R_223_0_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_17 : ((X_223_0.drop 21).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_17 : (X_223_0.drop 21).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 21 1 C_223_0_17 R_223_0_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_16 : finN Tg_223 Tn_223 (X_223_0.getD 20 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_16 : ((X_223_0.drop 20).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 20 F_223_0_16 R_223_0_20_0

theorem R_223_0_16 : (X_223_0.drop 20).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 20 1 C_223_0_16 R_223_0_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_15 : ((X_223_0.drop 19).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_15 : (X_223_0.drop 19).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 19 1 C_223_0_15 R_223_0_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_14 : finN Tg_223 Tn_223 (X_223_0.getD 18 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_14 : ((X_223_0.drop 18).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 18 F_223_0_14 R_223_0_18_0

theorem R_223_0_14 : (X_223_0.drop 18).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 18 1 C_223_0_14 R_223_0_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_13 : ((X_223_0.drop 17).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_13 : (X_223_0.drop 17).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 17 1 C_223_0_13 R_223_0_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_12 : finN Tg_223 Tn_223 (X_223_0.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_12 : ((X_223_0.drop 16).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 16 F_223_0_12 R_223_0_16_0

theorem R_223_0_12 : (X_223_0.drop 16).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 16 1 C_223_0_12 R_223_0_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_11 : ((X_223_0.drop 15).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_11 : (X_223_0.drop 15).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 15 1 C_223_0_11 R_223_0_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_10 : finN Tg_223 Tn_223 (X_223_0.getD 14 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_10 : ((X_223_0.drop 14).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 14 F_223_0_10 R_223_0_14_0

theorem R_223_0_10 : (X_223_0.drop 14).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 14 1 C_223_0_10 R_223_0_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_9 : ((X_223_0.drop 13).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_9 : (X_223_0.drop 13).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 13 1 C_223_0_9 R_223_0_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_8 : finN Tg_223 Tn_223 (X_223_0.getD 12 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_8 : ((X_223_0.drop 12).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 12 F_223_0_8 R_223_0_12_0

theorem R_223_0_8 : (X_223_0.drop 12).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 12 1 C_223_0_8 R_223_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_7 : ((X_223_0.drop 10).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_7 : (X_223_0.drop 10).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 10 2 C_223_0_7 R_223_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_6 : ((X_223_0.drop 9).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_6 : (X_223_0.drop 9).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 9 1 C_223_0_6 R_223_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_5 : finN Tg_223 Tn_223 (X_223_0.getD 8 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_5 : ((X_223_0.drop 8).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 8 F_223_0_5 R_223_0_8_0

theorem R_223_0_5 : (X_223_0.drop 8).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 8 1 C_223_0_5 R_223_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_4 : ((X_223_0.drop 6).take 2).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_4 : (X_223_0.drop 6).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 6 2 C_223_0_4 R_223_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_3 : ((X_223_0.drop 5).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_3 : (X_223_0.drop 5).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 5 1 C_223_0_3 R_223_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_2 : finN Tg_223 Tn_223 (X_223_0.getD 4 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_2 : ((X_223_0.drop 4).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 4 F_223_0_2 R_223_0_4_0

theorem R_223_0_2 : (X_223_0.drop 4).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 4 1 C_223_0_2 R_223_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_223_0_1 : ((X_223_0.drop 1).take 3).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  allF Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 (by decide +kernel)

theorem R_223_0_1 : (X_223_0.drop 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 1 3 C_223_0_1 R_223_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0_0 : finN Tg_223 Tn_223 (X_223_0.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0_0 : ((X_223_0.drop 0).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 6 X_223_0 0 F_223_0_0 R_223_0_0_0

theorem R_223_0_0 : (X_223_0.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 c.1 c.2) = true :=
  all_step X_223_0 _ 0 1 C_223_0_0 R_223_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_223_1 : (X_223.drop 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_223_0 : finN Tg_223 Tn_223 (X_223.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_223_0 : ((X_223.drop 0).take 1).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 c.1 c.2) = true :=
  split1 Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 7 X_223 0 F_223_0 R_223_0_0

theorem R_223_0 : (X_223.drop 0).all (fun c => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 c.1 c.2) = true :=
  all_step X_223 _ 0 1 C_223_0 R_223_1

theorem s_223 : (startsN Q PA_223 LIM_223 GD_223 8 A_223).all (fun l => !goN Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 l 0) = true :=
  starts_of Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 A_223 R_223_0

theorem e223 : LB FU GOAL cols M_223 9 :=
  entry FU GOAL cols Q M_223 PA_223 Tg_223 Tn_223 LIM_223 GD_223 8 EL_223 A_223 ⟨e207, e205, e163, e189, e171, e177, e99, e35, e179, e191, e11, trivial⟩ d_223 n_223 s_223

def PA_225 : ℕ := 0xdd18616ddbb

def Tg_225 : ℕ := 0xff1861fffff

def Tn_225 : ℕ := 0xdd18616ddbb00000000000

def LIM_225 : ℕ := 0x10

def GD_225 : ℕ := 0x10

def EL_225 : List (ℕ × ℕ) := [(M_209, 7)]

def A_225 : List Rec := [(0xc104140caa0f1861f0fff, 0, 0), (0xc008212c099f01861ff0ff, 0, 0), (0x99006009903ff00601ff0f, 0, 0), (0x55180005530ff18001fff0, 0, 0), (0xdd186060000ff1861e0000, 1, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_225 : datOK FU GOAL cols Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 EL_225 A_225 = true := by
  decide +kernel

theorem n_225 : A_225.Nodup := by
  decide +kernel

def X_225 : List (List Rec × ℕ) := (startsN Q PA_225 LIM_225 GD_225 7 A_225).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_225_0 : (X_225.drop 0).all (fun c => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 c.1 c.2) = true := by
  decide +kernel

theorem s_225 : (startsN Q PA_225 LIM_225 GD_225 7 A_225).all (fun l => !goN Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 l 0) = true :=
  starts_of Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 A_225 R_225_0

theorem e225 : LB FU GOAL cols M_225 8 :=
  entry FU GOAL cols Q M_225 PA_225 Tg_225 Tn_225 LIM_225 GD_225 7 EL_225 A_225 ⟨e209, trivial⟩ d_225 n_225 s_225

def PA_226 : ℕ := 0x1f81e00f0

def Tg_226 : ℕ := 0x1f81e00f0

def Tn_226 : ℕ := 0x441f89e44f800000000000

def LIM_226 : ℕ := 0x10

def GD_226 : ℕ := 0x10

def EL_226 : List (ℕ × ℕ) := [(M_177, 5)]

def A_226 : List Rec := [(0x41709c04e8001f81e00f0, 0, 0), (0x400e89a40d8001f81e00f0, 0, 1), (0x441801644b8001801e00f0, 0, 0), (0x441d8004470001f80000f0, 0, 0), (0x441b88e0000001f81e0000, 0, 0)]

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
  entry FU GOAL cols Q M_226 PA_226 Tg_226 Tn_226 LIM_226 GD_226 5 EL_226 A_226 ⟨e177, trivial⟩ d_226 n_226 s_226

def PA_227 : ℕ := 0xbbe0761bb07

def Tg_227 : ℕ := 0xffe07e1ff0f

def Tn_227 : ℕ := 0xbbe0761bb0700000000000

def LIM_227 : ℕ := 0x4a5294631

def GD_227 : ℕ := 0x421084210

def EL_227 : List (ℕ × ℕ) := [(M_215, 5), (M_213, 5), (M_199, 5), (M_183, 4), (M_179, 4), (M_175, 4), (M_127, 4)]

def A_227 : List Rec := [(0xac05410a060fe07e10f0f, 0, 0x2000000), (0xa0a0321a005f0e07e1f00f, 0, 0x100000), (0x99006009903ff00601ff0f, 0, 0x40008000), (0x33e00013300ffe0001ff00, 0, 0x400), (0xbb606600000ffe07e00000, 0x20, 0x40000001)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_227 : datOK FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 EL_227 A_227 = true := by
  decide +kernel

theorem n_227 : A_227.Nodup := by
  decide +kernel

def X_227 : List (List Rec × ℕ) := (startsN Q PA_227 LIM_227 GD_227 6 A_227).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_227_1 : (X_227.drop 1).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_227_0 : ((X_227.drop 0).take 1).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 c.1 c.2) = true :=
  allF Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 (by decide +kernel)

theorem R_227_0 : (X_227.drop 0).all (fun c => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 c.1 c.2) = true :=
  all_step X_227 _ 0 1 C_227_0 R_227_1

theorem s_227 : (startsN Q PA_227 LIM_227 GD_227 6 A_227).all (fun l => !goN Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 l 0) = true :=
  starts_of Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 A_227 R_227_0

theorem e227 : LB FU GOAL cols M_227 7 :=
  entry FU GOAL cols Q M_227 PA_227 Tg_227 Tn_227 LIM_227 GD_227 6 EL_227 A_227 ⟨e215, e213, e199, e183, e179, e175, e127, trivial⟩ d_227 n_227 s_227

def PA_228 : ℕ := 0x7fe000f

def Tg_228 : ℕ := 0x7fe000f

def Tn_228 : ℕ := 0x88027fe888f00000000000

def LIM_228 : ℕ := 0x10

def GD_228 : ℕ := 0x10

def EL_228 : List (ℕ × ℕ) := [(M_189, 5)]

def A_228 : List Rec := [(0x8025dc088e00007fe000f, 0, 0), (0x80023ba808d00007fe000f, 0, 1), (0x8800616888b000061e000f, 0, 0), (0x8800760880700007e0000f, 0, 0), (0x88026ee000000007fe0000, 0, 0)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_228 : datOK FU GOAL cols Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 EL_228 A_228 = true := by
  decide +kernel

theorem n_228 : A_228.Nodup := by
  decide +kernel

def X_228 : List (List Rec × ℕ) := (startsN Q PA_228 LIM_228 GD_228 5 A_228).map (fun l => (l, 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_228_0 : (X_228.drop 0).all (fun c => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 c.1 c.2) = true := by
  decide +kernel

theorem s_228 : (startsN Q PA_228 LIM_228 GD_228 5 A_228).all (fun l => !goN Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 l 0) = true :=
  starts_of Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 A_228 R_228_0

theorem e228 : LB FU GOAL cols M_228 6 :=
  entry FU GOAL cols Q M_228 PA_228 Tg_228 Tn_228 LIM_228 GD_228 5 EL_228 A_228 ⟨e189, trivial⟩ d_228 n_228 s_228

def PA_229 : ℕ := 0x77fd8017770

def Tg_229 : ℕ := 0xffff801fff0

def Tn_229 : ℕ := 0x77fd801777000000000000

def LIM_229 : ℕ := 0x4a5294631

def GD_229 : ℕ := 0x421084210

def EL_229 : List (ℕ × ℕ) := [(M_219, 5), (M_217, 5), (M_199, 5), (M_195, 4), (M_191, 4), (M_187, 4), (M_151, 4)]

def A_229 : List Rec := [(0x6d500106600fff8010ff0, 0, 0x2000000), (0x60ac8016050f0ff801f0f0, 0, 0x100000), (0x55180005530ff18001fff0, 0, 0x40008000), (0x33e00013300ffe0001ff00, 0, 0x400), (0x77798000000ffff8000000, 0x20, 0x40000001)]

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
  entry FU GOAL cols Q M_229 PA_229 Tg_229 Tn_229 LIM_229 GD_229 6 EL_229 A_229 ⟨e219, e217, e199, e195, e191, e187, e151, trivial⟩ d_229 n_229 s_229

def PA_231 : ℕ := 0xff7beee0000

def Tg_231 : ℕ := 0xffffffe0000

def Tn_231 : ℕ := 0xff7beee000000000000000

def LIM_231 : ℕ := 0xa52939ce52

def GD_231 : ℕ := 0x8421084210

def EL_231 : List (ℕ × ℕ) := [(M_207, 6), (M_203, 6), (M_219, 5), (M_215, 5), (M_211, 5), (M_127, 4), (M_151, 4), (M_159, 4)]

def A_231 : List Rec := [(0xe534cc00000fffffe0000, 0, 0x20), (0xe02aaaa0000f0ffffe0000, 0, 1), (0xdd186060000ff1861e0000, 0, 0x42100000), (0xbb606600000ffe07e00000, 0, 0x802008000), (0x77798000000ffff8000000, 0, 0x840000400)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_231 : datOK FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 EL_231 A_231 = true := by
  decide +kernel

theorem n_231 : A_231.Nodup := by
  decide +kernel

def X_231 : List (List Rec × ℕ) := (startsN Q PA_231 LIM_231 GD_231 8 A_231).map (fun l => (l, 0))

def X_231_0 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 7 (X_231.getD 0 ([], 0)).1 (X_231.getD 0 ([], 0)).2

def X_231_0_0 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 0 ([], 0)).1 (X_231_0.getD 0 ([], 0)).2

def X_231_0_0_26 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_0.getD 26 ([], 0)).1 (X_231_0_0.getD 26 ([], 0)).2

def X_231_0_0_27 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_0.getD 27 ([], 0)).1 (X_231_0_0.getD 27 ([], 0)).2

def X_231_0_0_28 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_0.getD 28 ([], 0)).1 (X_231_0_0.getD 28 ([], 0)).2

def X_231_0_0_29 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_0.getD 29 ([], 0)).1 (X_231_0_0.getD 29 ([], 0)).2

def X_231_0_0_30 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_0.getD 30 ([], 0)).1 (X_231_0_0.getD 30 ([], 0)).2

def X_231_0_0_31 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_0.getD 31 ([], 0)).1 (X_231_0_0.getD 31 ([], 0)).2

def X_231_0_1 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 1 ([], 0)).1 (X_231_0.getD 1 ([], 0)).2

def X_231_0_1_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_1.getD 16 ([], 0)).1 (X_231_0_1.getD 16 ([], 0)).2

def X_231_0_1_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_1.getD 17 ([], 0)).1 (X_231_0_1.getD 17 ([], 0)).2

def X_231_0_3 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 3 ([], 0)).1 (X_231_0.getD 3 ([], 0)).2

def X_231_0_3_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_3.getD 16 ([], 0)).1 (X_231_0_3.getD 16 ([], 0)).2

def X_231_0_3_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_3.getD 17 ([], 0)).1 (X_231_0_3.getD 17 ([], 0)).2

def X_231_0_5 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 5 ([], 0)).1 (X_231_0.getD 5 ([], 0)).2

def X_231_0_5_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_5.getD 16 ([], 0)).1 (X_231_0_5.getD 16 ([], 0)).2

def X_231_0_5_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_5.getD 17 ([], 0)).1 (X_231_0_5.getD 17 ([], 0)).2

def X_231_0_7 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 7 ([], 0)).1 (X_231_0.getD 7 ([], 0)).2

def X_231_0_7_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_7.getD 16 ([], 0)).1 (X_231_0_7.getD 16 ([], 0)).2

def X_231_0_7_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_7.getD 17 ([], 0)).1 (X_231_0_7.getD 17 ([], 0)).2

def X_231_0_9 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 9 ([], 0)).1 (X_231_0.getD 9 ([], 0)).2

def X_231_0_9_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_9.getD 16 ([], 0)).1 (X_231_0_9.getD 16 ([], 0)).2

def X_231_0_9_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_9.getD 17 ([], 0)).1 (X_231_0_9.getD 17 ([], 0)).2

def X_231_0_11 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 11 ([], 0)).1 (X_231_0.getD 11 ([], 0)).2

def X_231_0_11_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_11.getD 16 ([], 0)).1 (X_231_0_11.getD 16 ([], 0)).2

def X_231_0_11_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 5 (X_231_0_11.getD 17 ([], 0)).1 (X_231_0_11.getD 17 ([], 0)).2

def X_231_0_13 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 13 ([], 0)).1 (X_231_0.getD 13 ([], 0)).2

def X_231_0_15 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 15 ([], 0)).1 (X_231_0.getD 15 ([], 0)).2

def X_231_0_16 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 16 ([], 0)).1 (X_231_0.getD 16 ([], 0)).2

def X_231_0_17 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 17 ([], 0)).1 (X_231_0.getD 17 ([], 0)).2

def X_231_0_19 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 19 ([], 0)).1 (X_231_0.getD 19 ([], 0)).2

def X_231_0_20 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 20 ([], 0)).1 (X_231_0.getD 20 ([], 0)).2

def X_231_0_21 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 21 ([], 0)).1 (X_231_0.getD 21 ([], 0)).2

def X_231_0_23 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 23 ([], 0)).1 (X_231_0.getD 23 ([], 0)).2

def X_231_0_24 : List (List Rec × ℕ) := kidsN Q M_231 PA_231 LIM_231 GD_231 6 (X_231_0.getD 24 ([], 0)).1 (X_231_0.getD 24 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_24_2 : (X_231_0_24.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_24_1 : ((X_231_0_24.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_24_1 : (X_231_0_24.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_24 _ 7 1 C_231_0_24_1 R_231_0_24_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_24_0 : ((X_231_0_24.drop 0).take 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_24_0 : (X_231_0_24.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_24 _ 0 7 C_231_0_24_0 R_231_0_24_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_23_2 : (X_231_0_23.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_23_1 : ((X_231_0_23.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_23_1 : (X_231_0_23.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_23 _ 7 1 C_231_0_23_1 R_231_0_23_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_23_0 : ((X_231_0_23.drop 0).take 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_23_0 : (X_231_0_23.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_23 _ 0 7 C_231_0_23_0 R_231_0_23_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_21_4 : (X_231_0_21.drop 11).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_21_3 : ((X_231_0_21.drop 8).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_21_3 : (X_231_0_21.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_21 _ 8 3 C_231_0_21_3 R_231_0_21_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_21_2 : ((X_231_0_21.drop 5).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_21_2 : (X_231_0_21.drop 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_21 _ 5 3 C_231_0_21_2 R_231_0_21_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_21_1 : ((X_231_0_21.drop 2).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_21_1 : (X_231_0_21.drop 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_21 _ 2 3 C_231_0_21_1 R_231_0_21_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_21_0 : ((X_231_0_21.drop 0).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_21_0 : (X_231_0_21.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_21 _ 0 2 C_231_0_21_0 R_231_0_21_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_20_2 : (X_231_0_20.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_20_1 : ((X_231_0_20.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_20_1 : (X_231_0_20.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_20 _ 7 1 C_231_0_20_1 R_231_0_20_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_20_0 : ((X_231_0_20.drop 0).take 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_20_0 : (X_231_0_20.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_20 _ 0 7 C_231_0_20_0 R_231_0_20_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_19_2 : (X_231_0_19.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_19_1 : ((X_231_0_19.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_19_1 : (X_231_0_19.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_19 _ 7 1 C_231_0_19_1 R_231_0_19_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_19_0 : ((X_231_0_19.drop 0).take 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_19_0 : (X_231_0_19.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_19 _ 0 7 C_231_0_19_0 R_231_0_19_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_17_4 : (X_231_0_17.drop 11).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_17_3 : ((X_231_0_17.drop 8).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_17_3 : (X_231_0_17.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_17 _ 8 3 C_231_0_17_3 R_231_0_17_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_17_2 : ((X_231_0_17.drop 5).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_17_2 : (X_231_0_17.drop 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_17 _ 5 3 C_231_0_17_2 R_231_0_17_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_17_1 : ((X_231_0_17.drop 2).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_17_1 : (X_231_0_17.drop 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_17 _ 2 3 C_231_0_17_1 R_231_0_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_17_0 : ((X_231_0_17.drop 0).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_17_0 : (X_231_0_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_17 _ 0 2 C_231_0_17_0 R_231_0_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_16_2 : (X_231_0_16.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_16_1 : ((X_231_0_16.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_16_1 : (X_231_0_16.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_16 _ 7 1 C_231_0_16_1 R_231_0_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_16_0 : ((X_231_0_16.drop 0).take 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_16_0 : (X_231_0_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_16 _ 0 7 C_231_0_16_0 R_231_0_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_15_2 : (X_231_0_15.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_15_1 : ((X_231_0_15.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_15_1 : (X_231_0_15.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_15 _ 7 1 C_231_0_15_1 R_231_0_15_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_15_0 : ((X_231_0_15.drop 0).take 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_15_0 : (X_231_0_15.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_15 _ 0 7 C_231_0_15_0 R_231_0_15_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_13_4 : (X_231_0_13.drop 11).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_13_3 : ((X_231_0_13.drop 8).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_13_3 : (X_231_0_13.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_13 _ 8 3 C_231_0_13_3 R_231_0_13_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_13_2 : ((X_231_0_13.drop 5).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_13_2 : (X_231_0_13.drop 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_13 _ 5 3 C_231_0_13_2 R_231_0_13_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_13_1 : ((X_231_0_13.drop 2).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_13_1 : (X_231_0_13.drop 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_13 _ 2 3 C_231_0_13_1 R_231_0_13_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_13_0 : ((X_231_0_13.drop 0).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_13_0 : (X_231_0_13.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_13 _ 0 2 C_231_0_13_0 R_231_0_13_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_11_17_2 : (X_231_0_11_17.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_17_1 : ((X_231_0_11_17.drop 13).take 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_11_17_1 : (X_231_0_11_17.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_11_17 _ 13 5 C_231_0_11_17_1 R_231_0_11_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_17_0 : ((X_231_0_11_17.drop 0).take 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_11_17_0 : (X_231_0_11_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_11_17 _ 0 13 C_231_0_11_17_0 R_231_0_11_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_11_16_2 : (X_231_0_11_16.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_16_1 : ((X_231_0_11_16.drop 12).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_11_16_1 : (X_231_0_11_16.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_11_16 _ 12 12 C_231_0_11_16_1 R_231_0_11_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_16_0 : ((X_231_0_11_16.drop 0).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_11_16_0 : (X_231_0_11_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_11_16 _ 0 12 C_231_0_11_16_0 R_231_0_11_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_11_10 : (X_231_0_11.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_9 : ((X_231_0_11.drop 25).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_9 : (X_231_0_11.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 25 2 C_231_0_11_9 R_231_0_11_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_8 : ((X_231_0_11.drop 22).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_8 : (X_231_0_11.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 22 3 C_231_0_11_8 R_231_0_11_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_7 : ((X_231_0_11.drop 18).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_7 : (X_231_0_11.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 18 4 C_231_0_11_7 R_231_0_11_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_11_6 : finN Tg_231 Tn_231 (X_231_0_11.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_11_6 : ((X_231_0_11.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_11 17 F_231_0_11_6 R_231_0_11_17_0

theorem R_231_0_11_6 : (X_231_0_11.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 17 1 C_231_0_11_6 R_231_0_11_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_11_5 : finN Tg_231 Tn_231 (X_231_0_11.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_11_5 : ((X_231_0_11.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_11 16 F_231_0_11_5 R_231_0_11_16_0

theorem R_231_0_11_5 : (X_231_0_11.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 16 1 C_231_0_11_5 R_231_0_11_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_4 : ((X_231_0_11.drop 12).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_4 : (X_231_0_11.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 12 4 C_231_0_11_4 R_231_0_11_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_3 : ((X_231_0_11.drop 8).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_3 : (X_231_0_11.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 8 4 C_231_0_11_3 R_231_0_11_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_2 : ((X_231_0_11.drop 6).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_2 : (X_231_0_11.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 6 2 C_231_0_11_2 R_231_0_11_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_1 : ((X_231_0_11.drop 3).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_1 : (X_231_0_11.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 3 3 C_231_0_11_1 R_231_0_11_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_11_0 : ((X_231_0_11.drop 0).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_11_0 : (X_231_0_11.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_11 _ 0 3 C_231_0_11_0 R_231_0_11_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_9_17_2 : (X_231_0_9_17.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_17_1 : ((X_231_0_9_17.drop 13).take 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_9_17_1 : (X_231_0_9_17.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_9_17 _ 13 5 C_231_0_9_17_1 R_231_0_9_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_17_0 : ((X_231_0_9_17.drop 0).take 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_9_17_0 : (X_231_0_9_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_9_17 _ 0 13 C_231_0_9_17_0 R_231_0_9_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_9_16_2 : (X_231_0_9_16.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_16_1 : ((X_231_0_9_16.drop 12).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_9_16_1 : (X_231_0_9_16.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_9_16 _ 12 12 C_231_0_9_16_1 R_231_0_9_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_16_0 : ((X_231_0_9_16.drop 0).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_9_16_0 : (X_231_0_9_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_9_16 _ 0 12 C_231_0_9_16_0 R_231_0_9_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_9_10 : (X_231_0_9.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_9 : ((X_231_0_9.drop 25).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_9 : (X_231_0_9.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 25 2 C_231_0_9_9 R_231_0_9_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_8 : ((X_231_0_9.drop 22).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_8 : (X_231_0_9.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 22 3 C_231_0_9_8 R_231_0_9_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_7 : ((X_231_0_9.drop 18).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_7 : (X_231_0_9.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 18 4 C_231_0_9_7 R_231_0_9_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_9_6 : finN Tg_231 Tn_231 (X_231_0_9.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_9_6 : ((X_231_0_9.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_9 17 F_231_0_9_6 R_231_0_9_17_0

theorem R_231_0_9_6 : (X_231_0_9.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 17 1 C_231_0_9_6 R_231_0_9_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_9_5 : finN Tg_231 Tn_231 (X_231_0_9.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_9_5 : ((X_231_0_9.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_9 16 F_231_0_9_5 R_231_0_9_16_0

theorem R_231_0_9_5 : (X_231_0_9.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 16 1 C_231_0_9_5 R_231_0_9_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_4 : ((X_231_0_9.drop 12).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_4 : (X_231_0_9.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 12 4 C_231_0_9_4 R_231_0_9_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_3 : ((X_231_0_9.drop 8).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_3 : (X_231_0_9.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 8 4 C_231_0_9_3 R_231_0_9_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_2 : ((X_231_0_9.drop 6).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_2 : (X_231_0_9.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 6 2 C_231_0_9_2 R_231_0_9_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_1 : ((X_231_0_9.drop 3).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_1 : (X_231_0_9.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 3 3 C_231_0_9_1 R_231_0_9_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_9_0 : ((X_231_0_9.drop 0).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_9_0 : (X_231_0_9.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_9 _ 0 3 C_231_0_9_0 R_231_0_9_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_7_17_2 : (X_231_0_7_17.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_17_1 : ((X_231_0_7_17.drop 13).take 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_7_17_1 : (X_231_0_7_17.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_7_17 _ 13 5 C_231_0_7_17_1 R_231_0_7_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_17_0 : ((X_231_0_7_17.drop 0).take 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_7_17_0 : (X_231_0_7_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_7_17 _ 0 13 C_231_0_7_17_0 R_231_0_7_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_7_16_2 : (X_231_0_7_16.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_16_1 : ((X_231_0_7_16.drop 12).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_7_16_1 : (X_231_0_7_16.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_7_16 _ 12 12 C_231_0_7_16_1 R_231_0_7_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_16_0 : ((X_231_0_7_16.drop 0).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_7_16_0 : (X_231_0_7_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_7_16 _ 0 12 C_231_0_7_16_0 R_231_0_7_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_7_10 : (X_231_0_7.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_9 : ((X_231_0_7.drop 25).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_9 : (X_231_0_7.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 25 2 C_231_0_7_9 R_231_0_7_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_8 : ((X_231_0_7.drop 22).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_8 : (X_231_0_7.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 22 3 C_231_0_7_8 R_231_0_7_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_7 : ((X_231_0_7.drop 18).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_7 : (X_231_0_7.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 18 4 C_231_0_7_7 R_231_0_7_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_7_6 : finN Tg_231 Tn_231 (X_231_0_7.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_7_6 : ((X_231_0_7.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_7 17 F_231_0_7_6 R_231_0_7_17_0

theorem R_231_0_7_6 : (X_231_0_7.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 17 1 C_231_0_7_6 R_231_0_7_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_7_5 : finN Tg_231 Tn_231 (X_231_0_7.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_7_5 : ((X_231_0_7.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_7 16 F_231_0_7_5 R_231_0_7_16_0

theorem R_231_0_7_5 : (X_231_0_7.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 16 1 C_231_0_7_5 R_231_0_7_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_4 : ((X_231_0_7.drop 12).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_4 : (X_231_0_7.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 12 4 C_231_0_7_4 R_231_0_7_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_3 : ((X_231_0_7.drop 8).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_3 : (X_231_0_7.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 8 4 C_231_0_7_3 R_231_0_7_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_2 : ((X_231_0_7.drop 6).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_2 : (X_231_0_7.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 6 2 C_231_0_7_2 R_231_0_7_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_1 : ((X_231_0_7.drop 3).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_1 : (X_231_0_7.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 3 3 C_231_0_7_1 R_231_0_7_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_7_0 : ((X_231_0_7.drop 0).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_7_0 : (X_231_0_7.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_7 _ 0 3 C_231_0_7_0 R_231_0_7_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_5_17_2 : (X_231_0_5_17.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_17_1 : ((X_231_0_5_17.drop 13).take 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_5_17_1 : (X_231_0_5_17.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_5_17 _ 13 5 C_231_0_5_17_1 R_231_0_5_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_17_0 : ((X_231_0_5_17.drop 0).take 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_5_17_0 : (X_231_0_5_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_5_17 _ 0 13 C_231_0_5_17_0 R_231_0_5_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_5_16_2 : (X_231_0_5_16.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_16_1 : ((X_231_0_5_16.drop 12).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_5_16_1 : (X_231_0_5_16.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_5_16 _ 12 12 C_231_0_5_16_1 R_231_0_5_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_16_0 : ((X_231_0_5_16.drop 0).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_5_16_0 : (X_231_0_5_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_5_16 _ 0 12 C_231_0_5_16_0 R_231_0_5_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_5_10 : (X_231_0_5.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_9 : ((X_231_0_5.drop 25).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_9 : (X_231_0_5.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 25 2 C_231_0_5_9 R_231_0_5_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_8 : ((X_231_0_5.drop 22).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_8 : (X_231_0_5.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 22 3 C_231_0_5_8 R_231_0_5_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_7 : ((X_231_0_5.drop 18).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_7 : (X_231_0_5.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 18 4 C_231_0_5_7 R_231_0_5_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_5_6 : finN Tg_231 Tn_231 (X_231_0_5.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_5_6 : ((X_231_0_5.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_5 17 F_231_0_5_6 R_231_0_5_17_0

theorem R_231_0_5_6 : (X_231_0_5.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 17 1 C_231_0_5_6 R_231_0_5_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_5_5 : finN Tg_231 Tn_231 (X_231_0_5.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_5_5 : ((X_231_0_5.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_5 16 F_231_0_5_5 R_231_0_5_16_0

theorem R_231_0_5_5 : (X_231_0_5.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 16 1 C_231_0_5_5 R_231_0_5_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_4 : ((X_231_0_5.drop 12).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_4 : (X_231_0_5.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 12 4 C_231_0_5_4 R_231_0_5_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_3 : ((X_231_0_5.drop 8).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_3 : (X_231_0_5.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 8 4 C_231_0_5_3 R_231_0_5_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_2 : ((X_231_0_5.drop 6).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_2 : (X_231_0_5.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 6 2 C_231_0_5_2 R_231_0_5_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_1 : ((X_231_0_5.drop 3).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_1 : (X_231_0_5.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 3 3 C_231_0_5_1 R_231_0_5_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_5_0 : ((X_231_0_5.drop 0).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_5_0 : (X_231_0_5.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_5 _ 0 3 C_231_0_5_0 R_231_0_5_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_3_17_2 : (X_231_0_3_17.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_17_1 : ((X_231_0_3_17.drop 13).take 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_3_17_1 : (X_231_0_3_17.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_3_17 _ 13 5 C_231_0_3_17_1 R_231_0_3_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_17_0 : ((X_231_0_3_17.drop 0).take 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_3_17_0 : (X_231_0_3_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_3_17 _ 0 13 C_231_0_3_17_0 R_231_0_3_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_3_16_2 : (X_231_0_3_16.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_16_1 : ((X_231_0_3_16.drop 12).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_3_16_1 : (X_231_0_3_16.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_3_16 _ 12 12 C_231_0_3_16_1 R_231_0_3_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_16_0 : ((X_231_0_3_16.drop 0).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_3_16_0 : (X_231_0_3_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_3_16 _ 0 12 C_231_0_3_16_0 R_231_0_3_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_3_10 : (X_231_0_3.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_9 : ((X_231_0_3.drop 25).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_9 : (X_231_0_3.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 25 2 C_231_0_3_9 R_231_0_3_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_8 : ((X_231_0_3.drop 22).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_8 : (X_231_0_3.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 22 3 C_231_0_3_8 R_231_0_3_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_7 : ((X_231_0_3.drop 18).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_7 : (X_231_0_3.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 18 4 C_231_0_3_7 R_231_0_3_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_3_6 : finN Tg_231 Tn_231 (X_231_0_3.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_3_6 : ((X_231_0_3.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_3 17 F_231_0_3_6 R_231_0_3_17_0

theorem R_231_0_3_6 : (X_231_0_3.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 17 1 C_231_0_3_6 R_231_0_3_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_3_5 : finN Tg_231 Tn_231 (X_231_0_3.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_3_5 : ((X_231_0_3.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_3 16 F_231_0_3_5 R_231_0_3_16_0

theorem R_231_0_3_5 : (X_231_0_3.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 16 1 C_231_0_3_5 R_231_0_3_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_4 : ((X_231_0_3.drop 12).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_4 : (X_231_0_3.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 12 4 C_231_0_3_4 R_231_0_3_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_3 : ((X_231_0_3.drop 8).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_3 : (X_231_0_3.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 8 4 C_231_0_3_3 R_231_0_3_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_2 : ((X_231_0_3.drop 6).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_2 : (X_231_0_3.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 6 2 C_231_0_3_2 R_231_0_3_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_1 : ((X_231_0_3.drop 3).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_1 : (X_231_0_3.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 3 3 C_231_0_3_1 R_231_0_3_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_3_0 : ((X_231_0_3.drop 0).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_3_0 : (X_231_0_3.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_3 _ 0 3 C_231_0_3_0 R_231_0_3_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_1_17_2 : (X_231_0_1_17.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_17_1 : ((X_231_0_1_17.drop 13).take 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_1_17_1 : (X_231_0_1_17.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_1_17 _ 13 5 C_231_0_1_17_1 R_231_0_1_17_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_17_0 : ((X_231_0_1_17.drop 0).take 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_1_17_0 : (X_231_0_1_17.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_1_17 _ 0 13 C_231_0_1_17_0 R_231_0_1_17_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_1_16_2 : (X_231_0_1_16.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_16_1 : ((X_231_0_1_16.drop 12).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_1_16_1 : (X_231_0_1_16.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_1_16 _ 12 12 C_231_0_1_16_1 R_231_0_1_16_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_16_0 : ((X_231_0_1_16.drop 0).take 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_1_16_0 : (X_231_0_1_16.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_1_16 _ 0 12 C_231_0_1_16_0 R_231_0_1_16_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_1_10 : (X_231_0_1.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_9 : ((X_231_0_1.drop 25).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_9 : (X_231_0_1.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 25 2 C_231_0_1_9 R_231_0_1_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_8 : ((X_231_0_1.drop 22).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_8 : (X_231_0_1.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 22 3 C_231_0_1_8 R_231_0_1_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_7 : ((X_231_0_1.drop 18).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_7 : (X_231_0_1.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 18 4 C_231_0_1_7 R_231_0_1_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_1_6 : finN Tg_231 Tn_231 (X_231_0_1.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_1_6 : ((X_231_0_1.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_1 17 F_231_0_1_6 R_231_0_1_17_0

theorem R_231_0_1_6 : (X_231_0_1.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 17 1 C_231_0_1_6 R_231_0_1_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_1_5 : finN Tg_231 Tn_231 (X_231_0_1.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_1_5 : ((X_231_0_1.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_1 16 F_231_0_1_5 R_231_0_1_16_0

theorem R_231_0_1_5 : (X_231_0_1.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 16 1 C_231_0_1_5 R_231_0_1_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_4 : ((X_231_0_1.drop 12).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_4 : (X_231_0_1.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 12 4 C_231_0_1_4 R_231_0_1_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_3 : ((X_231_0_1.drop 8).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_3 : (X_231_0_1.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 8 4 C_231_0_1_3 R_231_0_1_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_2 : ((X_231_0_1.drop 6).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_2 : (X_231_0_1.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 6 2 C_231_0_1_2 R_231_0_1_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_1 : ((X_231_0_1.drop 3).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_1 : (X_231_0_1.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 3 3 C_231_0_1_1 R_231_0_1_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_1_0 : ((X_231_0_1.drop 0).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_1_0 : (X_231_0_1.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_1 _ 0 3 C_231_0_1_0 R_231_0_1_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_31_2 : (X_231_0_0_31.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_31_1 : ((X_231_0_0_31.drop 15).take 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_31_1 : (X_231_0_0_31.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_31 _ 15 9 C_231_0_0_31_1 R_231_0_0_31_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_31_0 : ((X_231_0_0_31.drop 0).take 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_31_0 : (X_231_0_0_31.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_31 _ 0 15 C_231_0_0_31_0 R_231_0_0_31_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_30_2 : (X_231_0_0_30.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_30_1 : ((X_231_0_0_30.drop 15).take 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_30_1 : (X_231_0_0_30.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_30 _ 15 9 C_231_0_0_30_1 R_231_0_0_30_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_30_0 : ((X_231_0_0_30.drop 0).take 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_30_0 : (X_231_0_0_30.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_30 _ 0 15 C_231_0_0_30_0 R_231_0_0_30_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_29_2 : (X_231_0_0_29.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_29_1 : ((X_231_0_0_29.drop 15).take 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_29_1 : (X_231_0_0_29.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_29 _ 15 9 C_231_0_0_29_1 R_231_0_0_29_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_29_0 : ((X_231_0_0_29.drop 0).take 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_29_0 : (X_231_0_0_29.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_29 _ 0 15 C_231_0_0_29_0 R_231_0_0_29_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_28_2 : (X_231_0_0_28.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_28_1 : ((X_231_0_0_28.drop 15).take 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_28_1 : (X_231_0_0_28.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_28 _ 15 9 C_231_0_0_28_1 R_231_0_0_28_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_28_0 : ((X_231_0_0_28.drop 0).take 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_28_0 : (X_231_0_0_28.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_28 _ 0 15 C_231_0_0_28_0 R_231_0_0_28_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_27_2 : (X_231_0_0_27.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_27_1 : ((X_231_0_0_27.drop 15).take 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_27_1 : (X_231_0_0_27.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_27 _ 15 9 C_231_0_0_27_1 R_231_0_0_27_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_27_0 : ((X_231_0_0_27.drop 0).take 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_27_0 : (X_231_0_0_27.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_27 _ 0 15 C_231_0_0_27_0 R_231_0_0_27_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_26_2 : (X_231_0_0_26.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_26_1 : ((X_231_0_0_26.drop 15).take 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_26_1 : (X_231_0_0_26.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_26 _ 15 9 C_231_0_0_26_1 R_231_0_0_26_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_26_0 : ((X_231_0_0_26.drop 0).take 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 (by decide +kernel)

theorem R_231_0_0_26_0 : (X_231_0_0_26.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 c.1 c.2) = true :=
  all_step X_231_0_0_26 _ 0 15 C_231_0_0_26_0 R_231_0_0_26_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_0_23 : (X_231_0_0.drop 44).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_22 : ((X_231_0_0.drop 42).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_22 : (X_231_0_0.drop 42).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 42 2 C_231_0_0_22 R_231_0_0_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_21 : ((X_231_0_0.drop 40).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_21 : (X_231_0_0.drop 40).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 40 2 C_231_0_0_21 R_231_0_0_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_20 : ((X_231_0_0.drop 38).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_20 : (X_231_0_0.drop 38).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 38 2 C_231_0_0_20 R_231_0_0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_19 : ((X_231_0_0.drop 36).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_19 : (X_231_0_0.drop 36).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 36 2 C_231_0_0_19 R_231_0_0_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_18 : ((X_231_0_0.drop 34).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_18 : (X_231_0_0.drop 34).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 34 2 C_231_0_0_18 R_231_0_0_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_17 : ((X_231_0_0.drop 32).take 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_17 : (X_231_0_0.drop 32).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 32 2 C_231_0_0_17 R_231_0_0_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0_16 : finN Tg_231 Tn_231 (X_231_0_0.getD 31 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0_16 : ((X_231_0_0.drop 31).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_0 31 F_231_0_0_16 R_231_0_0_31_0

theorem R_231_0_0_16 : (X_231_0_0.drop 31).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 31 1 C_231_0_0_16 R_231_0_0_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0_15 : finN Tg_231 Tn_231 (X_231_0_0.getD 30 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0_15 : ((X_231_0_0.drop 30).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_0 30 F_231_0_0_15 R_231_0_0_30_0

theorem R_231_0_0_15 : (X_231_0_0.drop 30).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 30 1 C_231_0_0_15 R_231_0_0_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0_14 : finN Tg_231 Tn_231 (X_231_0_0.getD 29 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0_14 : ((X_231_0_0.drop 29).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_0 29 F_231_0_0_14 R_231_0_0_29_0

theorem R_231_0_0_14 : (X_231_0_0.drop 29).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 29 1 C_231_0_0_14 R_231_0_0_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0_13 : finN Tg_231 Tn_231 (X_231_0_0.getD 28 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0_13 : ((X_231_0_0.drop 28).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_0 28 F_231_0_0_13 R_231_0_0_28_0

theorem R_231_0_0_13 : (X_231_0_0.drop 28).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 28 1 C_231_0_0_13 R_231_0_0_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0_12 : finN Tg_231 Tn_231 (X_231_0_0.getD 27 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0_12 : ((X_231_0_0.drop 27).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_0 27 F_231_0_0_12 R_231_0_0_27_0

theorem R_231_0_0_12 : (X_231_0_0.drop 27).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 27 1 C_231_0_0_12 R_231_0_0_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0_11 : finN Tg_231 Tn_231 (X_231_0_0.getD 26 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0_11 : ((X_231_0_0.drop 26).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 5 X_231_0_0 26 F_231_0_0_11 R_231_0_0_26_0

theorem R_231_0_0_11 : (X_231_0_0.drop 26).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 26 1 C_231_0_0_11 R_231_0_0_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_10 : ((X_231_0_0.drop 25).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_10 : (X_231_0_0.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 25 1 C_231_0_0_10 R_231_0_0_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_9 : ((X_231_0_0.drop 21).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_9 : (X_231_0_0.drop 21).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 21 4 C_231_0_0_9 R_231_0_0_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_8 : ((X_231_0_0.drop 18).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_8 : (X_231_0_0.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 18 3 C_231_0_0_8 R_231_0_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_7 : ((X_231_0_0.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_7 : (X_231_0_0.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 17 1 C_231_0_0_7 R_231_0_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_6 : ((X_231_0_0.drop 13).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_6 : (X_231_0_0.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 13 4 C_231_0_0_6 R_231_0_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_5 : ((X_231_0_0.drop 10).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_5 : (X_231_0_0.drop 10).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 10 3 C_231_0_0_5 R_231_0_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_4 : ((X_231_0_0.drop 9).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_4 : (X_231_0_0.drop 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 9 1 C_231_0_0_4 R_231_0_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_3 : ((X_231_0_0.drop 5).take 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_3 : (X_231_0_0.drop 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 5 4 C_231_0_0_3 R_231_0_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_2 : ((X_231_0_0.drop 2).take 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_2 : (X_231_0_0.drop 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 2 3 C_231_0_0_2 R_231_0_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_1 : ((X_231_0_0.drop 1).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_1 : (X_231_0_0.drop 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 1 1 C_231_0_0_1 R_231_0_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_0_0 : ((X_231_0_0.drop 0).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 (by decide +kernel)

theorem R_231_0_0_0 : (X_231_0_0.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 c.1 c.2) = true :=
  all_step X_231_0_0 _ 0 1 C_231_0_0_0 R_231_0_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_0_25 : (X_231_0.drop 25).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_24 : finN Tg_231 Tn_231 (X_231_0.getD 24 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_24 : ((X_231_0.drop 24).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 24 F_231_0_24 R_231_0_24_0

theorem R_231_0_24 : (X_231_0.drop 24).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 24 1 C_231_0_24 R_231_0_25

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_23 : finN Tg_231 Tn_231 (X_231_0.getD 23 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_23 : ((X_231_0.drop 23).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 23 F_231_0_23 R_231_0_23_0

theorem R_231_0_23 : (X_231_0.drop 23).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 23 1 C_231_0_23 R_231_0_24

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_22 : ((X_231_0.drop 22).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_22 : (X_231_0.drop 22).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 22 1 C_231_0_22 R_231_0_23

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_21 : finN Tg_231 Tn_231 (X_231_0.getD 21 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_21 : ((X_231_0.drop 21).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 21 F_231_0_21 R_231_0_21_0

theorem R_231_0_21 : (X_231_0.drop 21).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 21 1 C_231_0_21 R_231_0_22

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_20 : finN Tg_231 Tn_231 (X_231_0.getD 20 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_20 : ((X_231_0.drop 20).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 20 F_231_0_20 R_231_0_20_0

theorem R_231_0_20 : (X_231_0.drop 20).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 20 1 C_231_0_20 R_231_0_21

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_19 : finN Tg_231 Tn_231 (X_231_0.getD 19 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_19 : ((X_231_0.drop 19).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 19 F_231_0_19 R_231_0_19_0

theorem R_231_0_19 : (X_231_0.drop 19).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 19 1 C_231_0_19 R_231_0_20

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_18 : ((X_231_0.drop 18).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_18 : (X_231_0.drop 18).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 18 1 C_231_0_18 R_231_0_19

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_17 : finN Tg_231 Tn_231 (X_231_0.getD 17 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_17 : ((X_231_0.drop 17).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 17 F_231_0_17 R_231_0_17_0

theorem R_231_0_17 : (X_231_0.drop 17).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 17 1 C_231_0_17 R_231_0_18

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_16 : finN Tg_231 Tn_231 (X_231_0.getD 16 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_16 : ((X_231_0.drop 16).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 16 F_231_0_16 R_231_0_16_0

theorem R_231_0_16 : (X_231_0.drop 16).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 16 1 C_231_0_16 R_231_0_17

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_15 : finN Tg_231 Tn_231 (X_231_0.getD 15 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_15 : ((X_231_0.drop 15).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 15 F_231_0_15 R_231_0_15_0

theorem R_231_0_15 : (X_231_0.drop 15).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 15 1 C_231_0_15 R_231_0_16

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_14 : ((X_231_0.drop 14).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_14 : (X_231_0.drop 14).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 14 1 C_231_0_14 R_231_0_15

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_13 : finN Tg_231 Tn_231 (X_231_0.getD 13 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_13 : ((X_231_0.drop 13).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 13 F_231_0_13 R_231_0_13_0

theorem R_231_0_13 : (X_231_0.drop 13).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 13 1 C_231_0_13 R_231_0_14

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_12 : ((X_231_0.drop 12).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_12 : (X_231_0.drop 12).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 12 1 C_231_0_12 R_231_0_13

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_11 : finN Tg_231 Tn_231 (X_231_0.getD 11 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_11 : ((X_231_0.drop 11).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 11 F_231_0_11 R_231_0_11_0

theorem R_231_0_11 : (X_231_0.drop 11).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 11 1 C_231_0_11 R_231_0_12

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_10 : ((X_231_0.drop 10).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_10 : (X_231_0.drop 10).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 10 1 C_231_0_10 R_231_0_11

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_9 : finN Tg_231 Tn_231 (X_231_0.getD 9 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_9 : ((X_231_0.drop 9).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 9 F_231_0_9 R_231_0_9_0

theorem R_231_0_9 : (X_231_0.drop 9).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 9 1 C_231_0_9 R_231_0_10

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_8 : ((X_231_0.drop 8).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_8 : (X_231_0.drop 8).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 8 1 C_231_0_8 R_231_0_9

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_7 : finN Tg_231 Tn_231 (X_231_0.getD 7 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_7 : ((X_231_0.drop 7).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 7 F_231_0_7 R_231_0_7_0

theorem R_231_0_7 : (X_231_0.drop 7).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 7 1 C_231_0_7 R_231_0_8

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_6 : ((X_231_0.drop 6).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_6 : (X_231_0.drop 6).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 6 1 C_231_0_6 R_231_0_7

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_5 : finN Tg_231 Tn_231 (X_231_0.getD 5 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_5 : ((X_231_0.drop 5).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 5 F_231_0_5 R_231_0_5_0

theorem R_231_0_5 : (X_231_0.drop 5).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 5 1 C_231_0_5 R_231_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_4 : ((X_231_0.drop 4).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_4 : (X_231_0.drop 4).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 4 1 C_231_0_4 R_231_0_5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_3 : finN Tg_231 Tn_231 (X_231_0.getD 3 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_3 : ((X_231_0.drop 3).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 3 F_231_0_3 R_231_0_3_0

theorem R_231_0_3 : (X_231_0.drop 3).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 3 1 C_231_0_3 R_231_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_231_0_2 : ((X_231_0.drop 2).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  allF Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 (by decide +kernel)

theorem R_231_0_2 : (X_231_0.drop 2).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 2 1 C_231_0_2 R_231_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_1 : finN Tg_231 Tn_231 (X_231_0.getD 1 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_1 : ((X_231_0.drop 1).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 1 F_231_0_1 R_231_0_1_0

theorem R_231_0_1 : (X_231_0.drop 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 1 1 C_231_0_1 R_231_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0_0 : finN Tg_231 Tn_231 (X_231_0.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0_0 : ((X_231_0.drop 0).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 6 X_231_0 0 F_231_0_0 R_231_0_0_0

theorem R_231_0_0 : (X_231_0.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 c.1 c.2) = true :=
  all_step X_231_0 _ 0 1 C_231_0_0 R_231_0_1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_231_1 : (X_231.drop 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_231_0 : finN Tg_231 Tn_231 (X_231.getD 0 ([], 0)).1 = false := by
  decide +kernel

theorem C_231_0 : ((X_231.drop 0).take 1).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 c.1 c.2) = true :=
  split1 Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 7 X_231 0 F_231_0 R_231_0_0

theorem R_231_0 : (X_231.drop 0).all (fun c => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 c.1 c.2) = true :=
  all_step X_231 _ 0 1 C_231_0 R_231_1

theorem s_231 : (startsN Q PA_231 LIM_231 GD_231 8 A_231).all (fun l => !goN Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 l 0) = true :=
  starts_of Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 A_231 R_231_0

theorem e231 : LB FU GOAL cols M_231 9 :=
  entry FU GOAL cols Q M_231 PA_231 Tg_231 Tn_231 LIM_231 GD_231 8 EL_231 A_231 ⟨e207, e203, e219, e215, e211, e127, e151, e159, trivial⟩ d_231 n_231 s_231

def PA_top : ℕ := 0xfffffffffff

def Tg_top : ℕ := 0xfffffffffff

def Tn_top : ℕ := 0xfffffffffff00000000000

def LIM_top : ℕ := 0xb5ab4a4e7394631

def GD_top : ℕ := 0x842108421084210

def EL_top : List (ℕ × ℕ) := [(M_231, 9), (M_221, 9), (M_223, 9), (M_225, 8), (M_227, 7), (M_209, 7), (M_229, 7), (M_228, 6), (M_226, 6), (M_199, 5), (M_147, 4), (M_123, 4)]

def A_top : List Rec := [(0xed75dd0eee0ffffff0fff, 0, 0x20), (0xe0aebbbe0ddf0ffffff0ff, 0, 0x400), (0xdd18616ddbbff1861fffff, 0, 0x84000002008000), (0xbbe0761bb07ffe07e1ff0f, 0x10000000000, 0x80200000100000), (0x77fd8017770ffff801fff0, 0x800000000, 0x4200040000000), (0xff7beee0000ffffffe0000, 0x84000002000000, 1)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel

theorem n_top : A_top.Nodup := by
  decide +kernel

def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))

def X_top_0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 9 (X_top.getD 0 ([], 0)).1 (X_top.getD 0 ([], 0)).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_0_3 : (X_top_0.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_2 : ((X_top_0.drop 7).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_2 : (X_top_0.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 7 1 C_top_0_2 R_top_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_1 : ((X_top_0.drop 4).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_1 : (X_top_0.drop 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 4 3 C_top_0_1 R_top_0_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_0_0 : ((X_top_0.drop 0).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)

theorem R_top_0_0 : (X_top_0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_0 _ 0 4 C_top_0_0 R_top_0_1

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
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e231, e221, e223, e225, e227, e209, e229, e228, e226, e199, e147, e123, trivial⟩ d_top n_top s_top

def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [11, 4]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [16, 14]⟩], 17⟩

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

end PEqualNP.Outside.L_meta_93384

theorem PEqualNP.Outside.L_meta_93384 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3901261952 * 2 ^ 32 + 3766517760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3901261952 * 2 ^ 32 + 3766517760) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93384.solve
