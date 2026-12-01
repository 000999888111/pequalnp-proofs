import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_97344__k12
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
def pt (cols : List ℕ) (k : ℕ) : Fin 7 → Bool := fun i => Nat.testBit (cols.getD i.val 0) k
theorem lowerN (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 7 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h7 : cols.length = 7)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU m)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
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
        · simp [h7]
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
theorem lowerVal7_mono (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 7 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h7 : cols.length = 7)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU m)
    (s : ℕ) (h : HasCircuitSize 7 target s) : m ≤ s := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have hg : ∀ g ∈ gs, legal g := by
    intro g hm
    obtain ⟨h1, h2⟩ := fits g hm
    exact ⟨h1, h2⟩
  have hb := lowerN FU GOAL Q2 m cols target hFU h7 hs hcs hG hroot gs o hg computes
  have hle : (gs.filter bin).length ≤ gs.length := List.length_filter_le bin gs
  change gs.length ≤ s at size
  omega
theorem lowerVal7_nonmono (FU GOAL Q2 m : ℕ) (cols : List ℕ) (target : (Fin 7 → Bool) → Bool)
    (hFU : ∀ k, Nat.testBit FU k = decide (k < Q2)) (h7 : cols.length = 7)
    (hs : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k)
    (hcs : cols.all (fun u => Nat.beq (Nat.land u FU) u) = true) (hG : Nat.land GOAL FU = GOAL)
    (hroot : LB FU GOAL cols FU (m - 1))
    (hmust : ∀ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, legal g) →
      (∀ x : Fin 7 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) → ∃ g ∈ gs, g.op = GateOp.not)
    (s : ℕ) (h : HasCircuitSize 7 target s) : m ≤ s := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have hg : ∀ g ∈ gs, legal g := by
    intro g hm
    obtain ⟨h1, h2⟩ := fits g hm
    exact ⟨h1, h2⟩
  obtain ⟨g, hmem, hop⟩ := hmust gs o hg computes
  have hlt : (gs.filter bin).length < gs.length :=
    (List.length_filter_lt_length_iff_exists (p := bin)).mpr ⟨g, hmem, by simp [bin, hop]⟩
  have hb := lowerN FU GOAL Q2 (m - 1) cols target hFU h7 hs hcs hG hroot gs o hg computes
  change gs.length ≤ s at size
  omega
def Below (x y : List Bool) : Prop := List.Forall₂ (fun a b => a = true → b = true) x y

theorem readBelow {x y : List Bool} (h : Below x y) (i : Nat) :
    x.getD i false = true → y.getD i false = true := by
  unfold Below at h
  induction h generalizing i with
  | nil => simp
  | cons hh ht ih => cases i with
    | zero => exact hh
    | succ i => exact ih i

def gateResult (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

theorem gateBelow {x y : List Bool} (h : Below x y) (g : Gate)
    (op : g.op = .and ∨ g.op = .or) : gateResult x g = true → gateResult y g = true := by
  unfold gateResult
  rcases op with op | op
  · rw [op]
    intro hx
    apply List.all_eq_true.mpr
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact readBelow h i (List.all_eq_true.mp hx _ (List.mem_map.mpr ⟨i, hi, rfl⟩))
  · rw [op]
    intro hx
    obtain ⟨b, hb, ht⟩ := List.any_eq_true.mp hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨i, hi, rfl⟩, readBelow h i ht⟩

theorem belowPush {x y : List Bool} {a b : Bool} (h : Below x y)
    (hv : a = true → b = true) : Below (x ++ [a]) (y ++ [b]) := by
  unfold Below at h ⊢
  induction h with
  | nil => exact .cons hv .nil
  | cons hh ht ih => exact .cons hh ih

theorem wiresBelow (gs : List Gate) (fit : ∀ g ∈ gs, g.op = .and ∨ g.op = .or)
    (x y : List Bool) (h : Below x y) :
    Below (gs.foldl (fun w g => w ++ [gateResult w g]) x)
      (gs.foldl (fun w g => w ++ [gateResult w g]) y) := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun k hk => fit k (List.mem_cons_of_mem _ hk)) _ _
      (belowPush h (gateBelow h g (fit g List.mem_cons_self)))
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
def Q : ℕ := 96
def Q2 : ℕ := 192
def FU : ℕ := 2 ^ Q2 - 1
def GOAL : ℕ := 0xffffffffffffffffffffffff
def M_1277 : ℕ := 0x214801000028010008100040214801000428010000000000
def M_872 : ℕ := 0x208400000000002000000104228000000000000000
def M_953 : ℕ := 0x210801208408000000002040210905228428010000000000
def M_1115 : ℕ := 0x800000020000020400000000c42000000000000000000000
def M_1410 : ℕ := 0x804000200420000000000000410900000420000000000000
def M_1352 : ℕ := 0x28000020400002000402100028000000000000000
def M_1439 : ℕ := 0xa14801228428030408102040e56905228428010000000000
def M_1392 : ℕ := 0x42414800010000000000000080458800010000000000000
def M_1419 : ℕ := 0x488108410800000000000000108000410800000000000000
def M_1284 : ℕ := 0x80000000800000000000000188450410810000000000000
def M_960 : ℕ := 0x10c410010000000000000100048c10810000000000000
def M_1203 : ℕ := 0x4ca410800800000000000000088410000000000000000000
def M_1446 : ℕ := 0x4ca51cc10810000000000000188458c10810000000000000
def M_1455 : ℕ := 0xcce51ce10c30000000000000dded5de10c30000000000000
def M_1454 : ℕ := 0xad4445600c300000000000008d4445600c30000000000000
def M_1428 : ℕ := 0xc8c108610c20000000000000518900410c20000000000000
def M_1430 : ℕ := 0xd9cb08618e28020008002040518900410c20000000000000
def M_888 : ℕ := 0x10c61041000000000000000010ca00000000000000000
def M_863 : ℕ := 0x308618400000000002000000100000000000000000000
def M_890 : ℕ := 0x30c61841000000000200000032ca28000000000000000
def M_969 : ℕ := 0x10c61041000000000000011094de10c30000000000000
def M_1457 : ℕ := 0xfdef7de38e38830408102040fdef7de38e38810000000000
def M_717 : ℕ := 0x200410050c1260f021000000200104140c1362e0090
def M_719 : ℕ := 0x210514550f377af03bc00000200104140d3372e01b8
def M_557 : ℕ := 0x20010410060502801ac00000200104140c1122c01b8
def M_566 : ℕ := 0x20830c10460d028d1af0000020830c144e1da3cd9ff
def M_726 : ℕ := 0x100200610078c1a60f1e100010020471417cc9b62f5e91
def M_242 : ℕ := 0x2081833e7cf9f000000000002081a37efffff
def M_701 : ℕ := 0x21002187002686093afdc0c0210021870024a201aadf844
def M_485 : ℕ := 0x210821c71c574e3c40810200210821c71c576e5c8100000
def M_728 : ℕ := 0x210821c71c77cfbf7efdfbf0210821c71c77effffffffff
def M_2024 : ℕ := 0x394843083ae98560d838d1ef39cc53493ef9c5e1da3cd9ff
def M_2168 : ℕ := 0xa358812ea4aa2f0c8850fc43e779853ee5ae3f2cc8d1fe47
def M_1943 : ℕ := 0xcef4b29e79e5f7e7cc181020cef4921c71c576e5c8100000
def M_2159 : ℕ := 0xdbdb0a79fe2a6a609baffc4c539902597c224a201aadf844
def M_159 : ℕ := 0x80022070e10000000000000080824030600
def M_1619 : ℕ := 0x30c618412081823c72e1000032ca28002081a25c32600
def M_2132 : ℕ := 0x2424f58601d5959f645003b3ac66fda683ddb5dfe55207bb
def M_2180 : ℕ := 0x50ab3893d20dd3274db7206c72bbba9bf28fdb376df7a16e
def cols : List ℕ := [0x330ae11e92cf873e59f0e1ef2202a01a828e833649d0a16e, 0xaf54c76c2df22cd8b248df938d4445640d7024c892085e91, 0x5ca77ed15b55d0f377af03bc18867ac11a51c0d3372e01b8, 0xdbdb0a79fe2a6a609baffc4c539902597c224a201aadf844, 0xc6b7bcf7c5167a9f27c72e10c633acb6c1063a1e25c32600, 0xcef4b29e79e5f7e7cc181020cef4921c71c576e5c8100000, 0xfdef7de38e38830408102040fdef7de38e38810000000000]
def target (x : Fin 7 → Bool) : Bool :=
  (1355541015811045328344264832435312503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def PA_1277 : ℕ := 0x214801000028010000000000
def Tg_1277 : ℕ := 0x214801000428010000000000
def Tn_1277 : ℕ := 0x214801000028010008100040000000000000000000000000
def LIM_1277 : ℕ := 0
def GD_1277 : ℕ := 0
def EL_1277 : List (ℕ × ℕ) := []
def A_1277 : List Rec := [(0x210801000008010008100040200000000008010000000000, 0, 0), (0x214001000020000000000000014001000420000000000000, 0, 0), (0x14800000028000008000040010800000420000000000000, 0, 0), (0x4000000020010008100000004000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1277 : datOK FU GOAL cols Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 4 EL_1277 A_1277 = true := by
  decide +kernel
theorem n_1277 : A_1277.Nodup := by
  decide +kernel
def X_1277 : List (List Rec × ℕ) := (startsN Q PA_1277 LIM_1277 GD_1277 4 A_1277).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1277_0 : (X_1277.drop 0).all (fun c => !goN Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 4 c.1 c.2) = true :=
  allF Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 4 (by decide +kernel)
theorem s_1277 : (startsN Q PA_1277 LIM_1277 GD_1277 4 A_1277).all (fun l => !goN Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 4 l 0) = true :=
  starts_of Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 4 A_1277 R_1277_0
theorem e1277 : LB FU GOAL cols M_1277 5 :=
  entry FU GOAL cols Q M_1277 PA_1277 Tg_1277 Tn_1277 LIM_1277 GD_1277 4 EL_1277 A_1277 trivial d_1277 n_1277 s_1277
def PA_872 : ℕ := 0x208000000000000000
def Tg_872 : ℕ := 0x104228000000000000000
def Tn_872 : ℕ := 0x208400000000002000000000000000000000000000
def LIM_872 : ℕ := 0
def GD_872 : ℕ := 0
def EL_872 : List (ℕ × ℕ) := []
def A_872 : List Rec := [(0x8000000000002000000000028000000000000000, 0, 0), (0x200400000000000000000004200000000000000000, 0, 0), (0x208400000000002000000100000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_872 : datOK FU GOAL cols Q M_872 PA_872 Tg_872 Tn_872 LIM_872 GD_872 1 EL_872 A_872 = true := by
  decide +kernel
theorem n_872 : A_872.Nodup := by
  decide +kernel
def X_872 : List (List Rec × ℕ) := (startsN Q PA_872 LIM_872 GD_872 1 A_872).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_872_0 : (X_872.drop 0).all (fun c => !goN Q M_872 PA_872 Tg_872 Tn_872 LIM_872 GD_872 1 c.1 c.2) = true :=
  allF Q M_872 PA_872 Tg_872 Tn_872 LIM_872 GD_872 1 (by decide +kernel)
theorem s_872 : (startsN Q PA_872 LIM_872 GD_872 1 A_872).all (fun l => !goN Q M_872 PA_872 Tg_872 Tn_872 LIM_872 GD_872 1 l 0) = true :=
  starts_of Q M_872 PA_872 Tg_872 Tn_872 LIM_872 GD_872 1 A_872 R_872_0
theorem e872 : LB FU GOAL cols M_872 2 :=
  entry FU GOAL cols Q M_872 PA_872 Tg_872 Tn_872 LIM_872 GD_872 1 EL_872 A_872 trivial d_872 n_872 s_872
def PA_953 : ℕ := 0x210801208408000000000000
def Tg_953 : ℕ := 0x210905228428010000000000
def Tn_953 : ℕ := 0x210801208408000000002040000000000000000000000000
def LIM_953 : ℕ := 0x12
def GD_953 : ℕ := 0x10
def EL_953 : List (ℕ × ℕ) := [(M_872, 2)]
def A_953 : List Rec := [(0x210801008008000000002040200000028008010000000000, 0, 0), (0x210001200400000000000000010005200420000000000000, 0, 0), (0x10800208408000000002040010900000420000000000000, 0, 0), (0x208400000000002000000104228000000000000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_953 : datOK FU GOAL cols Q M_953 PA_953 Tg_953 Tn_953 LIM_953 GD_953 4 EL_953 A_953 = true := by
  decide +kernel
theorem n_953 : A_953.Nodup := by
  decide +kernel
def X_953 : List (List Rec × ℕ) := (startsN Q PA_953 LIM_953 GD_953 4 A_953).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_953_0 : (X_953.drop 0).all (fun c => !goN Q M_953 PA_953 Tg_953 Tn_953 LIM_953 GD_953 4 c.1 c.2) = true :=
  allF Q M_953 PA_953 Tg_953 Tn_953 LIM_953 GD_953 4 (by decide +kernel)
theorem s_953 : (startsN Q PA_953 LIM_953 GD_953 4 A_953).all (fun l => !goN Q M_953 PA_953 Tg_953 Tn_953 LIM_953 GD_953 4 l 0) = true :=
  starts_of Q M_953 PA_953 Tg_953 Tn_953 LIM_953 GD_953 4 A_953 R_953_0
theorem e953 : LB FU GOAL cols M_953 5 :=
  entry FU GOAL cols Q M_953 PA_953 Tg_953 Tn_953 LIM_953 GD_953 4 EL_953 A_953 ⟨e872, trivial⟩ d_953 n_953 s_953
def PA_1115 : ℕ := 0x800000000000000000000000
def Tg_1115 : ℕ := 0xc42000000000000000000000
def Tn_1115 : ℕ := 0x800000020000020400000000000000000000000000000000
def LIM_1115 : ℕ := 0
def GD_1115 : ℕ := 0
def EL_1115 : List (ℕ × ℕ) := []
def A_1115 : List Rec := [(0x20000020400000000000000000000000000000000, 0, 0), (0x800000000000000000000000840000000000000000000000, 0, 0), (0x800000000000020000000000400000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1115 : datOK FU GOAL cols Q M_1115 PA_1115 Tg_1115 Tn_1115 LIM_1115 GD_1115 1 EL_1115 A_1115 = true := by
  decide +kernel
theorem n_1115 : A_1115.Nodup := by
  decide +kernel
def X_1115 : List (List Rec × ℕ) := (startsN Q PA_1115 LIM_1115 GD_1115 1 A_1115).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1115_0 : (X_1115.drop 0).all (fun c => !goN Q M_1115 PA_1115 Tg_1115 Tn_1115 LIM_1115 GD_1115 1 c.1 c.2) = true :=
  allF Q M_1115 PA_1115 Tg_1115 Tn_1115 LIM_1115 GD_1115 1 (by decide +kernel)
theorem s_1115 : (startsN Q PA_1115 LIM_1115 GD_1115 1 A_1115).all (fun l => !goN Q M_1115 PA_1115 Tg_1115 Tn_1115 LIM_1115 GD_1115 1 l 0) = true :=
  starts_of Q M_1115 PA_1115 Tg_1115 Tn_1115 LIM_1115 GD_1115 1 A_1115 R_1115_0
theorem e1115 : LB FU GOAL cols M_1115 2 :=
  entry FU GOAL cols Q M_1115 PA_1115 Tg_1115 Tn_1115 LIM_1115 GD_1115 1 EL_1115 A_1115 trivial d_1115 n_1115 s_1115
def PA_1410 : ℕ := 0x420000000000000
def Tg_1410 : ℕ := 0x410900000420000000000000
def Tn_1410 : ℕ := 0x804000200420000000000000000000000000000000000000
def LIM_1410 : ℕ := 0
def GD_1410 : ℕ := 0
def EL_1410 : List (ℕ × ℕ) := []
def A_1410 : List Rec := [(0x804000200420000000000000010000000420000000000000, 0, 0), (0x800000200400000000000000400100000000000000000000, 0, 0), (0x804000000020000000000000400000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1410 : datOK FU GOAL cols Q M_1410 PA_1410 Tg_1410 Tn_1410 LIM_1410 GD_1410 1 EL_1410 A_1410 = true := by
  decide +kernel
theorem n_1410 : A_1410.Nodup := by
  decide +kernel
def X_1410 : List (List Rec × ℕ) := (startsN Q PA_1410 LIM_1410 GD_1410 1 A_1410).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1410_0 : (X_1410.drop 0).all (fun c => !goN Q M_1410 PA_1410 Tg_1410 Tn_1410 LIM_1410 GD_1410 1 c.1 c.2) = true :=
  allF Q M_1410 PA_1410 Tg_1410 Tn_1410 LIM_1410 GD_1410 1 (by decide +kernel)
theorem s_1410 : (startsN Q PA_1410 LIM_1410 GD_1410 1 A_1410).all (fun l => !goN Q M_1410 PA_1410 Tg_1410 Tn_1410 LIM_1410 GD_1410 1 l 0) = true :=
  starts_of Q M_1410 PA_1410 Tg_1410 Tn_1410 LIM_1410 GD_1410 1 A_1410 R_1410_0
theorem e1410 : LB FU GOAL cols M_1410 2 :=
  entry FU GOAL cols Q M_1410 PA_1410 Tg_1410 Tn_1410 LIM_1410 GD_1410 1 EL_1410 A_1410 trivial d_1410 n_1410 s_1410
def PA_1352 : ℕ := 0x28000000000000000
def Tg_1352 : ℕ := 0x402100028000000000000000
def Tn_1352 : ℕ := 0x28000020400002000000000000000000000000000
def LIM_1352 : ℕ := 0
def GD_1352 : ℕ := 0
def EL_1352 : List (ℕ × ℕ) := []
def A_1352 : List Rec := [(0x28000020400002000000000028000000000000000, 0, 0), (0x8000020000002000400100000000000000000000, 0, 0), (0x20000020400000000402000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1352 : datOK FU GOAL cols Q M_1352 PA_1352 Tg_1352 Tn_1352 LIM_1352 GD_1352 1 EL_1352 A_1352 = true := by
  decide +kernel
theorem n_1352 : A_1352.Nodup := by
  decide +kernel
def X_1352 : List (List Rec × ℕ) := (startsN Q PA_1352 LIM_1352 GD_1352 1 A_1352).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1352_0 : (X_1352.drop 0).all (fun c => !goN Q M_1352 PA_1352 Tg_1352 Tn_1352 LIM_1352 GD_1352 1 c.1 c.2) = true :=
  allF Q M_1352 PA_1352 Tg_1352 Tn_1352 LIM_1352 GD_1352 1 (by decide +kernel)
theorem s_1352 : (startsN Q PA_1352 LIM_1352 GD_1352 1 A_1352).all (fun l => !goN Q M_1352 PA_1352 Tg_1352 Tn_1352 LIM_1352 GD_1352 1 l 0) = true :=
  starts_of Q M_1352 PA_1352 Tg_1352 Tn_1352 LIM_1352 GD_1352 1 A_1352 R_1352_0
theorem e1352 : LB FU GOAL cols M_1352 2 :=
  entry FU GOAL cols Q M_1352 PA_1352 Tg_1352 Tn_1352 LIM_1352 GD_1352 1 EL_1352 A_1352 trivial d_1352 n_1352 s_1352
def PA_1439 : ℕ := 0xa14801228428010000000000
def Tg_1439 : ℕ := 0xe56905228428010000000000
def Tn_1439 : ℕ := 0xa14801228428030408102040000000000000000000000000
def LIM_1439 : ℕ := 0x14a5231
def GD_1439 : ℕ := 0x1084210
def EL_1439 : List (ℕ × ℕ) := [(M_1277, 5), (M_953, 5), (M_1115, 2), (M_1410, 2), (M_1352, 2)]
def A_1439 : List Rec := [(0x210801028008030408102040200000028008010000000000, 0x8000, 0), (0xa14001200420000000000000854005200420000000000000, 0x100000, 0), (0x814800208428020008002040410900000420000000000000, 0, 0x8000), (0x800000228400020400002000c42104228000000000000000, 0x1, 0x100400), (0x804000020020030408100000c46000000000000000000000, 0x20, 0x400)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1439 : datOK FU GOAL cols Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 EL_1439 A_1439 = true := by
  decide +kernel
theorem n_1439 : A_1439.Nodup := by
  decide +kernel
def X_1439 : List (List Rec × ℕ) := (startsN Q PA_1439 LIM_1439 GD_1439 6 A_1439).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1439_1 : (X_1439.drop 1).all (fun c => !goN Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1439_0 : ((X_1439.drop 0).take 1).all (fun c => !goN Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 c.1 c.2) = true :=
  allF Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 (by decide +kernel)
theorem R_1439_0 : (X_1439.drop 0).all (fun c => !goN Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 c.1 c.2) = true :=
  all_step X_1439 _ 0 1 C_1439_0 R_1439_1
theorem s_1439 : (startsN Q PA_1439 LIM_1439 GD_1439 6 A_1439).all (fun l => !goN Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 l 0) = true :=
  starts_of Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 A_1439 R_1439_0
theorem e1439 : LB FU GOAL cols M_1439 7 :=
  entry FU GOAL cols Q M_1439 PA_1439 Tg_1439 Tn_1439 LIM_1439 GD_1439 6 EL_1439 A_1439 ⟨e1277, e953, e1115, e1410, e1352, trivial⟩ d_1439 n_1439 s_1439
def PA_1392 : ℕ := 0x410800010000000000000
def Tg_1392 : ℕ := 0x80458800010000000000000
def Tn_1392 : ℕ := 0x42414800010000000000000000000000000000000000000
def LIM_1392 : ℕ := 0
def GD_1392 : ℕ := 0
def EL_1392 : List (ℕ × ℕ) := []
def A_1392 : List Rec := [(0x40404000010000000000000080440000010000000000000, 0, 0), (0x42414800010000000000000000008800000000000000000, 0, 0), (0x42410800000000000000000080410000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1392 : datOK FU GOAL cols Q M_1392 PA_1392 Tg_1392 Tn_1392 LIM_1392 GD_1392 1 EL_1392 A_1392 = true := by
  decide +kernel
theorem n_1392 : A_1392.Nodup := by
  decide +kernel
def X_1392 : List (List Rec × ℕ) := (startsN Q PA_1392 LIM_1392 GD_1392 1 A_1392).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1392_0 : (X_1392.drop 0).all (fun c => !goN Q M_1392 PA_1392 Tg_1392 Tn_1392 LIM_1392 GD_1392 1 c.1 c.2) = true :=
  allF Q M_1392 PA_1392 Tg_1392 Tn_1392 LIM_1392 GD_1392 1 (by decide +kernel)
theorem s_1392 : (startsN Q PA_1392 LIM_1392 GD_1392 1 A_1392).all (fun l => !goN Q M_1392 PA_1392 Tg_1392 Tn_1392 LIM_1392 GD_1392 1 l 0) = true :=
  starts_of Q M_1392 PA_1392 Tg_1392 Tn_1392 LIM_1392 GD_1392 1 A_1392 R_1392_0
theorem e1392 : LB FU GOAL cols M_1392 2 :=
  entry FU GOAL cols Q M_1392 PA_1392 Tg_1392 Tn_1392 LIM_1392 GD_1392 1 EL_1392 A_1392 trivial d_1392 n_1392 s_1392
def PA_1419 : ℕ := 0x8000410800000000000000
def Tg_1419 : ℕ := 0x108000410800000000000000
def Tn_1419 : ℕ := 0x488108410800000000000000000000000000000000000000
def LIM_1419 : ℕ := 0
def GD_1419 : ℕ := 0
def EL_1419 : List (ℕ × ℕ) := []
def A_1419 : List Rec := [(0x80000400800000000000000000000400800000000000000, 0, 0), (0x408108410000000000000000000000000000000000000000, 0, 0), (0x488000000800000000000000008000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1419 : datOK FU GOAL cols Q M_1419 PA_1419 Tg_1419 Tn_1419 LIM_1419 GD_1419 1 EL_1419 A_1419 = true := by
  decide +kernel
theorem n_1419 : A_1419.Nodup := by
  decide +kernel
def X_1419 : List (List Rec × ℕ) := (startsN Q PA_1419 LIM_1419 GD_1419 1 A_1419).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1419_0 : (X_1419.drop 0).all (fun c => !goN Q M_1419 PA_1419 Tg_1419 Tn_1419 LIM_1419 GD_1419 1 c.1 c.2) = true :=
  allF Q M_1419 PA_1419 Tg_1419 Tn_1419 LIM_1419 GD_1419 1 (by decide +kernel)
theorem s_1419 : (startsN Q PA_1419 LIM_1419 GD_1419 1 A_1419).all (fun l => !goN Q M_1419 PA_1419 Tg_1419 Tn_1419 LIM_1419 GD_1419 1 l 0) = true :=
  starts_of Q M_1419 PA_1419 Tg_1419 Tn_1419 LIM_1419 GD_1419 1 A_1419 R_1419_0
theorem e1419 : LB FU GOAL cols M_1419 2 :=
  entry FU GOAL cols Q M_1419 PA_1419 Tg_1419 Tn_1419 LIM_1419 GD_1419 1 EL_1419 A_1419 trivial d_1419 n_1419 s_1419
def PA_1284 : ℕ := 0x80000000800000000000000
def Tg_1284 : ℕ := 0x188450410810000000000000
def Tn_1284 : ℕ := 0x80000000800000000000000000000000000000000000000
def LIM_1284 : ℕ := 0
def GD_1284 : ℕ := 0
def EL_1284 : List (ℕ × ℕ) := []
def A_1284 : List Rec := [(0x80000000800000000000000080440400810000000000000, 0, 0), (0x80000000800000000000000108000410800000000000000, 0, 0), (0x80000000800000000000000088410000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1284 : datOK FU GOAL cols Q M_1284 PA_1284 Tg_1284 Tn_1284 LIM_1284 GD_1284 1 EL_1284 A_1284 = true := by
  decide +kernel
theorem n_1284 : A_1284.Nodup := by
  decide +kernel
def X_1284 : List (List Rec × ℕ) := (startsN Q PA_1284 LIM_1284 GD_1284 1 A_1284).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1284_0 : (X_1284.drop 0).all (fun c => !goN Q M_1284 PA_1284 Tg_1284 Tn_1284 LIM_1284 GD_1284 1 c.1 c.2) = true :=
  allF Q M_1284 PA_1284 Tg_1284 Tn_1284 LIM_1284 GD_1284 1 (by decide +kernel)
theorem s_1284 : (startsN Q PA_1284 LIM_1284 GD_1284 1 A_1284).all (fun l => !goN Q M_1284 PA_1284 Tg_1284 Tn_1284 LIM_1284 GD_1284 1 l 0) = true :=
  starts_of Q M_1284 PA_1284 Tg_1284 Tn_1284 LIM_1284 GD_1284 1 A_1284 R_1284_0
theorem e1284 : LB FU GOAL cols M_1284 2 :=
  entry FU GOAL cols Q M_1284 PA_1284 Tg_1284 Tn_1284 LIM_1284 GD_1284 1 EL_1284 A_1284 trivial d_1284 n_1284 s_1284
def PA_960 : ℕ := 0x8410010000000000000
def Tg_960 : ℕ := 0x100048c10810000000000000
def Tn_960 : ℕ := 0x10c410010000000000000000000000000000000000000
def LIM_960 : ℕ := 0
def GD_960 : ℕ := 0
def EL_960 : List (ℕ × ℕ) := []
def A_960 : List Rec := [(0x4400010000000000000000040400810000000000000, 0, 0), (0x108410000000000000000100000410800000000000000, 0, 0), (0x10c410010000000000000000008800000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_960 : datOK FU GOAL cols Q M_960 PA_960 Tg_960 Tn_960 LIM_960 GD_960 1 EL_960 A_960 = true := by
  decide +kernel
theorem n_960 : A_960.Nodup := by
  decide +kernel
def X_960 : List (List Rec × ℕ) := (startsN Q PA_960 LIM_960 GD_960 1 A_960).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_960_0 : (X_960.drop 0).all (fun c => !goN Q M_960 PA_960 Tg_960 Tn_960 LIM_960 GD_960 1 c.1 c.2) = true :=
  allF Q M_960 PA_960 Tg_960 Tn_960 LIM_960 GD_960 1 (by decide +kernel)
theorem s_960 : (startsN Q PA_960 LIM_960 GD_960 1 A_960).all (fun l => !goN Q M_960 PA_960 Tg_960 Tn_960 LIM_960 GD_960 1 l 0) = true :=
  starts_of Q M_960 PA_960 Tg_960 Tn_960 LIM_960 GD_960 1 A_960 R_960_0
theorem e960 : LB FU GOAL cols M_960 2 :=
  entry FU GOAL cols Q M_960 PA_960 Tg_960 Tn_960 LIM_960 GD_960 1 EL_960 A_960 trivial d_960 n_960 s_960
def PA_1203 : ℕ := 0x88410000000000000000000
def Tg_1203 : ℕ := 0x88410000000000000000000
def Tn_1203 : ℕ := 0x4ca410800800000000000000000000000000000000000000
def LIM_1203 : ℕ := 0
def GD_1203 : ℕ := 0
def EL_1203 : List (ℕ × ℕ) := []
def A_1203 : List Rec := [(0xc0400000800000000000000080400000000000000000000, 0, 0), (0x488000000800000000000000008000000000000000000000, 0, 0), (0x44a410800000000000000000000000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1203 : datOK FU GOAL cols Q M_1203 PA_1203 Tg_1203 Tn_1203 LIM_1203 GD_1203 1 EL_1203 A_1203 = true := by
  decide +kernel
theorem n_1203 : A_1203.Nodup := by
  decide +kernel
def X_1203 : List (List Rec × ℕ) := (startsN Q PA_1203 LIM_1203 GD_1203 1 A_1203).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1203_0 : (X_1203.drop 0).all (fun c => !goN Q M_1203 PA_1203 Tg_1203 Tn_1203 LIM_1203 GD_1203 1 c.1 c.2) = true :=
  allF Q M_1203 PA_1203 Tg_1203 Tn_1203 LIM_1203 GD_1203 1 (by decide +kernel)
theorem s_1203 : (startsN Q PA_1203 LIM_1203 GD_1203 1 A_1203).all (fun l => !goN Q M_1203 PA_1203 Tg_1203 Tn_1203 LIM_1203 GD_1203 1 l 0) = true :=
  starts_of Q M_1203 PA_1203 Tg_1203 Tn_1203 LIM_1203 GD_1203 1 A_1203 R_1203_0
theorem e1203 : LB FU GOAL cols M_1203 2 :=
  entry FU GOAL cols Q M_1203 PA_1203 Tg_1203 Tn_1203 LIM_1203 GD_1203 1 EL_1203 A_1203 trivial d_1203 n_1203 s_1203
def PA_1446 : ℕ := 0x88418c10810000000000000
def Tg_1446 : ℕ := 0x188458c10810000000000000
def Tn_1446 : ℕ := 0x4ca51cc10810000000000000000000000000000000000000
def LIM_1446 : ℕ := 0x139ce73
def GD_1446 : ℕ := 0x1084210
def EL_1446 : List (ℕ × ℕ) := [(M_1392, 2), (M_1419, 2), (M_1284, 2), (M_960, 2), (M_1203, 2)]
def A_1446 : List Rec := [(0xc0404400810000000000000080440400810000000000000, 0, 0), (0x488108410800000000000000108000410800000000000000, 0x1, 0x20), (0x44a51cc10010000000000000000008800000000000000000, 0x400, 0), (0x4ca410800800000000000000088410000000000000000000, 0x8000, 0x100000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1446 : datOK FU GOAL cols Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 EL_1446 A_1446 = true := by
  decide +kernel
theorem n_1446 : A_1446.Nodup := by
  decide +kernel
def X_1446 : List (List Rec × ℕ) := (startsN Q PA_1446 LIM_1446 GD_1446 5 A_1446).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1446_2 : (X_1446.drop 2).all (fun c => !goN Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1446_1 : ((X_1446.drop 1).take 1).all (fun c => !goN Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 c.1 c.2) = true :=
  allF Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 (by decide +kernel)
theorem R_1446_1 : (X_1446.drop 1).all (fun c => !goN Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 c.1 c.2) = true :=
  all_step X_1446 _ 1 1 C_1446_1 R_1446_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1446_0 : ((X_1446.drop 0).take 1).all (fun c => !goN Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 c.1 c.2) = true :=
  allF Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 (by decide +kernel)
theorem R_1446_0 : (X_1446.drop 0).all (fun c => !goN Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 c.1 c.2) = true :=
  all_step X_1446 _ 0 1 C_1446_0 R_1446_1
theorem s_1446 : (startsN Q PA_1446 LIM_1446 GD_1446 5 A_1446).all (fun l => !goN Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 l 0) = true :=
  starts_of Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 A_1446 R_1446_0
theorem e1446 : LB FU GOAL cols M_1446 6 :=
  entry FU GOAL cols Q M_1446 PA_1446 Tg_1446 Tn_1446 LIM_1446 GD_1446 5 EL_1446 A_1446 ⟨e1392, e1419, e1284, e960, e1203, trivial⟩ d_1446 n_1446 s_1446
def PA_1455 : ℕ := 0xcce51ce10c30000000000000
def Tg_1455 : ℕ := 0xdded5de10c30000000000000
def Tn_1455 : ℕ := 0xcce51ce10c30000000000000000000000000000000000000
def LIM_1455 : ℕ := 0x10
def GD_1455 : ℕ := 0x10
def EL_1455 : List (ℕ × ℕ) := [(M_1446, 6)]
def A_1455 : List Rec := [(0x8c4404600c300000000000008d4445600c30000000000000, 0, 0), (0x4ca51cc10810000000000000188458c10810000000000000, 0, 0x1), (0xc8c108610c20000000000000518900410c20000000000000, 0, 0), (0xc4a51ce10410000000000000c4210ca00000000000000000, 0, 0), (0xcce410800820000000000000cce410000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1455 : datOK FU GOAL cols Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 6 EL_1455 A_1455 = true := by
  decide +kernel
theorem n_1455 : A_1455.Nodup := by
  decide +kernel
def X_1455 : List (List Rec × ℕ) := (startsN Q PA_1455 LIM_1455 GD_1455 6 A_1455).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1455_0 : (X_1455.drop 0).all (fun c => !goN Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 6 c.1 c.2) = true := by
  decide +kernel
theorem s_1455 : (startsN Q PA_1455 LIM_1455 GD_1455 6 A_1455).all (fun l => !goN Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 6 l 0) = true :=
  starts_of Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 6 A_1455 R_1455_0
theorem e1455 : LB FU GOAL cols M_1455 7 :=
  entry FU GOAL cols Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 6 EL_1455 A_1455 ⟨e1446, trivial⟩ d_1455 n_1455 s_1455
def PA_1454 : ℕ := 0x8d4445600c30000000000000
def Tg_1454 : ℕ := 0x8d4445600c30000000000000
def Tn_1454 : ℕ := 0xad4445600c30000000000000000000000000000000000000
def LIM_1454 : ℕ := 0
def GD_1454 : ℕ := 0
def EL_1454 : List (ℕ × ℕ) := []
def A_1454 : List Rec := [(0x210041000000000000000000000000000000000000000000, 0, 0), (0xc0444400810000000000000080440400810000000000000, 0, 0), (0x894000600c20000000000000010000400c20000000000000, 0, 0), (0x840404600410000000000000840004200000000000000000, 0, 0), (0x8c44000008200000000000008c4400000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1454 : datOK FU GOAL cols Q M_1454 PA_1454 Tg_1454 Tn_1454 LIM_1454 GD_1454 4 EL_1454 A_1454 = true := by
  decide +kernel
theorem n_1454 : A_1454.Nodup := by
  decide +kernel
def X_1454 : List (List Rec × ℕ) := (startsN Q PA_1454 LIM_1454 GD_1454 4 A_1454).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1454_0 : (X_1454.drop 0).all (fun c => !goN Q M_1454 PA_1454 Tg_1454 Tn_1454 LIM_1454 GD_1454 4 c.1 c.2) = true :=
  allF Q M_1454 PA_1454 Tg_1454 Tn_1454 LIM_1454 GD_1454 4 (by decide +kernel)
theorem s_1454 : (startsN Q PA_1454 LIM_1454 GD_1454 4 A_1454).all (fun l => !goN Q M_1454 PA_1454 Tg_1454 Tn_1454 LIM_1454 GD_1454 4 l 0) = true :=
  starts_of Q M_1454 PA_1454 Tg_1454 Tn_1454 LIM_1454 GD_1454 4 A_1454 R_1454_0
theorem e1454 : LB FU GOAL cols M_1454 5 :=
  entry FU GOAL cols Q M_1454 PA_1454 Tg_1454 Tn_1454 LIM_1454 GD_1454 4 EL_1454 A_1454 trivial d_1454 n_1454 s_1454
def PA_1428 : ℕ := 0x408100410c20000000000000
def Tg_1428 : ℕ := 0x518900410c20000000000000
def Tn_1428 : ℕ := 0xc8c108610c20000000000000000000000000000000000000
def LIM_1428 : ℕ := 0
def GD_1428 : ℕ := 0
def EL_1428 : List (ℕ × ℕ) := []
def A_1428 : List Rec := [(0x884000600c20000000000000010000400c20000000000000, 0, 0), (0x488108410800000000000000108000410800000000000000, 0, 0), (0xc08108610400000000000000400100000000000000000000, 0, 0), (0xc8c000000820000000000000408000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1428 : datOK FU GOAL cols Q M_1428 PA_1428 Tg_1428 Tn_1428 LIM_1428 GD_1428 3 EL_1428 A_1428 = true := by
  decide +kernel
theorem n_1428 : A_1428.Nodup := by
  decide +kernel
def X_1428 : List (List Rec × ℕ) := (startsN Q PA_1428 LIM_1428 GD_1428 3 A_1428).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1428_0 : (X_1428.drop 0).all (fun c => !goN Q M_1428 PA_1428 Tg_1428 Tn_1428 LIM_1428 GD_1428 3 c.1 c.2) = true :=
  allF Q M_1428 PA_1428 Tg_1428 Tn_1428 LIM_1428 GD_1428 3 (by decide +kernel)
theorem s_1428 : (startsN Q PA_1428 LIM_1428 GD_1428 3 A_1428).all (fun l => !goN Q M_1428 PA_1428 Tg_1428 Tn_1428 LIM_1428 GD_1428 3 l 0) = true :=
  starts_of Q M_1428 PA_1428 Tg_1428 Tn_1428 LIM_1428 GD_1428 3 A_1428 R_1428_0
theorem e1428 : LB FU GOAL cols M_1428 4 :=
  entry FU GOAL cols Q M_1428 PA_1428 Tg_1428 Tn_1428 LIM_1428 GD_1428 3 EL_1428 A_1428 trivial d_1428 n_1428 s_1428
def PA_1430 : ℕ := 0x518900410c20000000000000
def Tg_1430 : ℕ := 0x518900410c20000000000000
def Tn_1430 : ℕ := 0xd9cb08618e28020008002040000000000000000000000000
def LIM_1430 : ℕ := 0x10
def GD_1430 : ℕ := 0x10
def EL_1430 : List (ℕ × ℕ) := [(M_1428, 4)]
def A_1430 : List Rec := [(0x110a00008208020008002040000000000000000000000000, 0x1, 0), (0x894000600c20000000000000010000400c20000000000000, 0, 0), (0x588308410a00000000000000108000410800000000000000, 0, 0), (0xc08308618400020000002000400100000000000000000000, 0, 0), (0xc8c000000820020008000000408000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1430 : datOK FU GOAL cols Q M_1430 PA_1430 Tg_1430 Tn_1430 LIM_1430 GD_1430 4 EL_1430 A_1430 = true := by
  decide +kernel
theorem n_1430 : A_1430.Nodup := by
  decide +kernel
def X_1430 : List (List Rec × ℕ) := (startsN Q PA_1430 LIM_1430 GD_1430 4 A_1430).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1430_0 : (X_1430.drop 0).all (fun c => !goN Q M_1430 PA_1430 Tg_1430 Tn_1430 LIM_1430 GD_1430 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1430 : (startsN Q PA_1430 LIM_1430 GD_1430 4 A_1430).all (fun l => !goN Q M_1430 PA_1430 Tg_1430 Tn_1430 LIM_1430 GD_1430 4 l 0) = true :=
  starts_of Q M_1430 PA_1430 Tg_1430 Tn_1430 LIM_1430 GD_1430 4 A_1430 R_1430_0
theorem e1430 : LB FU GOAL cols M_1430 5 :=
  entry FU GOAL cols Q M_1430 PA_1430 Tg_1430 Tn_1430 LIM_1430 GD_1430 4 EL_1430 A_1430 ⟨e1428, trivial⟩ d_1430 n_1430 s_1430
def PA_888 : ℕ := 0x10c200000000000000000
def Tg_888 : ℕ := 0x10ca00000000000000000
def Tn_888 : ℕ := 0x10c610410000000000000000000000000000000000000
def LIM_888 : ℕ := 0
def GD_888 : ℕ := 0
def EL_888 : List (ℕ × ℕ) := []
def A_888 : List Rec := [(0x4600410000000000000000004200000000000000000, 0, 0), (0x10c410010000000000000000008800000000000000000, 0, 0), (0x108610400000000000000000100000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_888 : datOK FU GOAL cols Q M_888 PA_888 Tg_888 Tn_888 LIM_888 GD_888 3 EL_888 A_888 = true := by
  decide +kernel
theorem n_888 : A_888.Nodup := by
  decide +kernel
def X_888 : List (List Rec × ℕ) := (startsN Q PA_888 LIM_888 GD_888 3 A_888).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_888_0 : (X_888.drop 0).all (fun c => !goN Q M_888 PA_888 Tg_888 Tn_888 LIM_888 GD_888 3 c.1 c.2) = true :=
  allF Q M_888 PA_888 Tg_888 Tn_888 LIM_888 GD_888 3 (by decide +kernel)
theorem s_888 : (startsN Q PA_888 LIM_888 GD_888 3 A_888).all (fun l => !goN Q M_888 PA_888 Tg_888 Tn_888 LIM_888 GD_888 3 l 0) = true :=
  starts_of Q M_888 PA_888 Tg_888 Tn_888 LIM_888 GD_888 3 A_888 R_888_0
theorem e888 : LB FU GOAL cols M_888 4 :=
  entry FU GOAL cols Q M_888 PA_888 Tg_888 Tn_888 LIM_888 GD_888 3 EL_888 A_888 trivial d_888 n_888 s_888
def PA_863 : ℕ := 0x100000000000000000000
def Tg_863 : ℕ := 0x100000000000000000000
def Tn_863 : ℕ := 0x308618400000000002000000000000000000000000000
def LIM_863 : ℕ := 0
def GD_863 : ℕ := 0
def EL_863 : List (ℕ × ℕ) := []
def A_863 : List Rec := [(0x200008000000000002000000000000000000000000000, 0, 0), (0x600400000000000000000000000000000000000000, 0, 0), (0x308410000000000000000000000000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_863 : datOK FU GOAL cols Q M_863 PA_863 Tg_863 Tn_863 LIM_863 GD_863 1 EL_863 A_863 = true := by
  decide +kernel
theorem n_863 : A_863.Nodup := by
  decide +kernel
def X_863 : List (List Rec × ℕ) := (startsN Q PA_863 LIM_863 GD_863 1 A_863).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_863_0 : (X_863.drop 0).all (fun c => !goN Q M_863 PA_863 Tg_863 Tn_863 LIM_863 GD_863 1 c.1 c.2) = true :=
  allF Q M_863 PA_863 Tg_863 Tn_863 LIM_863 GD_863 1 (by decide +kernel)
theorem s_863 : (startsN Q PA_863 LIM_863 GD_863 1 A_863).all (fun l => !goN Q M_863 PA_863 Tg_863 Tn_863 LIM_863 GD_863 1 l 0) = true :=
  starts_of Q M_863 PA_863 Tg_863 Tn_863 LIM_863 GD_863 1 A_863 R_863_0
theorem e863 : LB FU GOAL cols M_863 2 :=
  entry FU GOAL cols Q M_863 PA_863 Tg_863 Tn_863 LIM_863 GD_863 1 EL_863 A_863 trivial d_863 n_863 s_863
def PA_890 : ℕ := 0x30c208000000000000000
def Tg_890 : ℕ := 0x32ca28000000000000000
def Tn_890 : ℕ := 0x30c618410000000002000000000000000000000000000
def LIM_890 : ℕ := 0x4a50
def GD_890 : ℕ := 0x4210
def EL_890 : List (ℕ × ℕ) := [(M_888, 4), (M_872, 2), (M_863, 2)]
def A_890 : List Rec := [(0x200008000000000002000000220028000000000000000, 0x1, 0), (0x4600410000000000000000004200000000000000000, 0, 0), (0x30c410010000000000000000228800000000000000000, 0x20, 0), (0x308618400000000002000000100000000000000000000, 0, 0x400)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_890 : datOK FU GOAL cols Q M_890 PA_890 Tg_890 Tn_890 LIM_890 GD_890 4 EL_890 A_890 = true := by
  decide +kernel
theorem n_890 : A_890.Nodup := by
  decide +kernel
def X_890 : List (List Rec × ℕ) := (startsN Q PA_890 LIM_890 GD_890 4 A_890).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_890_0 : (X_890.drop 0).all (fun c => !goN Q M_890 PA_890 Tg_890 Tn_890 LIM_890 GD_890 4 c.1 c.2) = true :=
  allF Q M_890 PA_890 Tg_890 Tn_890 LIM_890 GD_890 4 (by decide +kernel)
theorem s_890 : (startsN Q PA_890 LIM_890 GD_890 4 A_890).all (fun l => !goN Q M_890 PA_890 Tg_890 Tn_890 LIM_890 GD_890 4 l 0) = true :=
  starts_of Q M_890 PA_890 Tg_890 Tn_890 LIM_890 GD_890 4 A_890 R_890_0
theorem e890 : LB FU GOAL cols M_890 5 :=
  entry FU GOAL cols Q M_890 PA_890 Tg_890 Tn_890 LIM_890 GD_890 4 EL_890 A_890 ⟨e888, e872, e863, trivial⟩ d_890 n_890 s_890
def PA_969 : ℕ := 0x10c610410000000000000
def Tg_969 : ℕ := 0x11094de10c30000000000000
def Tn_969 : ℕ := 0x10c610410000000000000000000000000000000000000
def LIM_969 : ℕ := 0x10
def GD_969 : ℕ := 0x10
def EL_969 : List (ℕ × ℕ) := [(M_888, 4)]
def A_969 : List Rec := [(0x4600410000000000000010045600c30000000000000, 0, 0), (0x10c410010000000000000100048c10810000000000000, 0, 0), (0x108610400000000000000110900410c20000000000000, 0, 0), (0x10c61041000000000000000010ca00000000000000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_969 : datOK FU GOAL cols Q M_969 PA_969 Tg_969 Tn_969 LIM_969 GD_969 4 EL_969 A_969 = true := by
  decide +kernel
theorem n_969 : A_969.Nodup := by
  decide +kernel
def X_969 : List (List Rec × ℕ) := (startsN Q PA_969 LIM_969 GD_969 4 A_969).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_969_0 : (X_969.drop 0).all (fun c => !goN Q M_969 PA_969 Tg_969 Tn_969 LIM_969 GD_969 4 c.1 c.2) = true := by
  decide +kernel
theorem s_969 : (startsN Q PA_969 LIM_969 GD_969 4 A_969).all (fun l => !goN Q M_969 PA_969 Tg_969 Tn_969 LIM_969 GD_969 4 l 0) = true :=
  starts_of Q M_969 PA_969 Tg_969 Tn_969 LIM_969 GD_969 4 A_969 R_969_0
theorem e969 : LB FU GOAL cols M_969 5 :=
  entry FU GOAL cols Q M_969 PA_969 Tg_969 Tn_969 LIM_969 GD_969 4 EL_969 A_969 ⟨e888, trivial⟩ d_969 n_969 s_969
def PA_1457 : ℕ := 0xfdef7de38e38810000000000
def Tg_1457 : ℕ := 0xfdef7de38e38810000000000
def Tn_1457 : ℕ := 0xfdef7de38e38830408102040000000000000000000000000
def LIM_1457 : ℕ := 0x2739ce31
def GD_1457 : ℕ := 0x21084210
def EL_1457 : List (ℕ × ℕ) := [(M_1439, 7), (M_1455, 7), (M_1454, 5), (M_1430, 5), (M_890, 5), (M_969, 5)]
def A_1457 : List Rec := [(0x310a61028208830408102040200220028208810000000000, 0x2000020, 0), (0xad4445600c300000000000008d4445600c30000000000000, 0, 0x400), (0x5ca77cc10a10800000000000188678c10a10800000000000, 0x1, 0), (0xd9cb08618e28020008002040518900410c20000000000000, 0, 0x8000), (0xc4a73ce38410020400002000c4232ca28000000000000000, 0, 0x100000), (0xcce430820820830408100000cce410000000000000000000, 0x2100000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1457 : datOK FU GOAL cols Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 EL_1457 A_1457 = true := by
  decide +kernel
theorem n_1457 : A_1457.Nodup := by
  decide +kernel
def X_1457 : List (List Rec × ℕ) := (startsN Q PA_1457 LIM_1457 GD_1457 8 A_1457).map (fun l => (l, 0))
def X_1457_s0 : List (List Rec × ℕ) := kidsN Q M_1457 PA_1457 LIM_1457 GD_1457 7 (X_1457.getD 0 ([], 0)).1 (X_1457.getD 0 ([], 0)).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1457_s0_6 : (X_1457_s0.drop 19).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_5 : ((X_1457_s0.drop 15).take 4).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_5 : (X_1457_s0.drop 15).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 15 4 C_1457_s0_5 R_1457_s0_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_4 : ((X_1457_s0.drop 14).take 1).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_4 : (X_1457_s0.drop 14).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 14 1 C_1457_s0_4 R_1457_s0_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_3 : ((X_1457_s0.drop 9).take 5).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_3 : (X_1457_s0.drop 9).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 9 5 C_1457_s0_3 R_1457_s0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_2 : ((X_1457_s0.drop 4).take 5).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_2 : (X_1457_s0.drop 4).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 4 5 C_1457_s0_2 R_1457_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_1 : ((X_1457_s0.drop 2).take 2).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_1 : (X_1457_s0.drop 2).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 2 2 C_1457_s0_1 R_1457_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_0 : ((X_1457_s0.drop 0).take 2).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_0 : (X_1457_s0.drop 0).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 0 2 C_1457_s0_0 R_1457_s0_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1457_1 : (X_1457.drop 1).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_1457_0 : finN Tg_1457 Tn_1457 (X_1457.getD 0 ([], 0)).1 = false := by
  decide +kernel
theorem C_1457_0 : ((X_1457.drop 0).take 1).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 c.1 c.2) = true :=
  split1 Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 X_1457 0 F_1457_0 R_1457_s0_0
theorem R_1457_0 : (X_1457.drop 0).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 c.1 c.2) = true :=
  all_step X_1457 _ 0 1 C_1457_0 R_1457_1
theorem s_1457 : (startsN Q PA_1457 LIM_1457 GD_1457 8 A_1457).all (fun l => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 l 0) = true :=
  starts_of Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 A_1457 R_1457_0
theorem e1457 : LB FU GOAL cols M_1457 9 :=
  entry FU GOAL cols Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 EL_1457 A_1457 ⟨e1439, e1455, e1454, e1430, e890, e969, trivial⟩ d_1457 n_1457 s_1457
def PA_717 : ℕ := 0x200000040c1260e0010
def Tg_717 : ℕ := 0x200104140c1362e0090
def Tn_717 : ℕ := 0x200410050c1260f0210000000000000000000000000
def LIM_717 : ℕ := 0
def GD_717 : ℕ := 0
def EL_717 : List (ℕ × ℕ) := []
def A_717 : List Rec := [(0x200010000c02208021000000000004000c012080090, 0, 0), (0x20040004040020f00000000020010004000122c0000, 0, 0), (0x4100508126070210000000000000000024020000, 0, 0), (0x200410050c10408000000000200104140c100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_717 : datOK FU GOAL cols Q M_717 PA_717 Tg_717 Tn_717 LIM_717 GD_717 5 EL_717 A_717 = true := by
  decide +kernel
theorem n_717 : A_717.Nodup := by
  decide +kernel
def X_717 : List (List Rec × ℕ) := (startsN Q PA_717 LIM_717 GD_717 5 A_717).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_717_0 : (X_717.drop 0).all (fun c => !goN Q M_717 PA_717 Tg_717 Tn_717 LIM_717 GD_717 5 c.1 c.2) = true :=
  allF Q M_717 PA_717 Tg_717 Tn_717 LIM_717 GD_717 5 (by decide +kernel)
theorem s_717 : (startsN Q PA_717 LIM_717 GD_717 5 A_717).all (fun l => !goN Q M_717 PA_717 Tg_717 Tn_717 LIM_717 GD_717 5 l 0) = true :=
  starts_of Q M_717 PA_717 Tg_717 Tn_717 LIM_717 GD_717 5 A_717 R_717_0
theorem e717 : LB FU GOAL cols M_717 6 :=
  entry FU GOAL cols Q M_717 PA_717 Tg_717 Tn_717 LIM_717 GD_717 5 EL_717 A_717 trivial d_717 n_717 s_717
def PA_719 : ℕ := 0x200104140d3372e01b8
def Tg_719 : ℕ := 0x200104140d3372e01b8
def Tn_719 : ℕ := 0x210514550f377af03bc000000000000000000000000
def LIM_719 : ℕ := 0x10
def GD_719 : ℕ := 0x10
def EL_719 : List (ℕ × ℕ) := [(M_717, 6)]
def A_719 : List Rec := [(0x101045003251a001ac000000000000001201000128, 0x1, 0), (0x200014000d03208039000000000004000c012080090, 0, 0), (0x2105000406013af000c0000020010004000122c0000, 0, 0), (0x104104509327870210000000000000001225020000, 0, 0), (0x210514550e34408002000000200104140c100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_719 : datOK FU GOAL cols Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 6 EL_719 A_719 = true := by
  decide +kernel
theorem n_719 : A_719.Nodup := by
  decide +kernel
def X_719 : List (List Rec × ℕ) := (startsN Q PA_719 LIM_719 GD_719 6 A_719).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_719_0 : (X_719.drop 0).all (fun c => !goN Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 6 c.1 c.2) = true := by
  decide +kernel
theorem s_719 : (startsN Q PA_719 LIM_719 GD_719 6 A_719).all (fun l => !goN Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 6 l 0) = true :=
  starts_of Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 6 A_719 R_719_0
theorem e719 : LB FU GOAL cols M_719 7 :=
  entry FU GOAL cols Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 6 EL_719 A_719 ⟨e717, trivial⟩ d_719 n_719 s_719
def PA_557 : ℕ := 0x20010410040102801a8
def Tg_557 : ℕ := 0x200104140c1122c01b8
def Tn_557 : ℕ := 0x20010410060502801ac000000000000000000000000
def LIM_557 : ℕ := 0
def GD_557 : ℕ := 0
def EL_557 : List (ℕ × ℕ) := []
def A_557 : List Rec := [(0x10410020502001ac000000000000000000000128, 0, 0), (0x200004000401008018000000000004000c012080090, 0, 0), (0x200100000601028000c0000020010004000122c0000, 0, 0), (0x200104100604008002000000200104140c100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_557 : datOK FU GOAL cols Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 5 EL_557 A_557 = true := by
  decide +kernel
theorem n_557 : A_557.Nodup := by
  decide +kernel
def X_557 : List (List Rec × ℕ) := (startsN Q PA_557 LIM_557 GD_557 5 A_557).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_557_0 : (X_557.drop 0).all (fun c => !goN Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 5 c.1 c.2) = true :=
  allF Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 5 (by decide +kernel)
theorem s_557 : (startsN Q PA_557 LIM_557 GD_557 5 A_557).all (fun l => !goN Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 5 l 0) = true :=
  starts_of Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 5 A_557 R_557_0
theorem e557 : LB FU GOAL cols M_557 6 :=
  entry FU GOAL cols Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 5 EL_557 A_557 trivial d_557 n_557 s_557
def PA_566 : ℕ := 0x20830c10460d028d1af
def Tg_566 : ℕ := 0x20830c144e1da3cd9ff
def Tn_566 : ℕ := 0x20830c10460d028d1af000000000000000000000000
def LIM_566 : ℕ := 0x10
def GD_566 : ℕ := 0x10
def EL_566 : List (ℕ × ℕ) := [(M_557, 6)]
def A_566 : List Rec := [(0x810c104205020c1af00000008008000204810816e, 0, 0), (0x20820c004409008d18300000000004004c092085891, 0, 0), (0x20010410060502801ac00000200104140c1122c01b8, 0, 0x1), (0x208300000609028d00c00000208300040201a2cd844, 0, 0), (0x20830c10460c00810200000020830c144e1c8100000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_566 : datOK FU GOAL cols Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 6 EL_566 A_566 = true := by
  decide +kernel
theorem n_566 : A_566.Nodup := by
  decide +kernel
def X_566 : List (List Rec × ℕ) := (startsN Q PA_566 LIM_566 GD_566 6 A_566).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_566_0 : (X_566.drop 0).all (fun c => !goN Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 6 c.1 c.2) = true := by
  decide +kernel
theorem s_566 : (startsN Q PA_566 LIM_566 GD_566 6 A_566).all (fun l => !goN Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 6 l 0) = true :=
  starts_of Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 6 A_566 R_566_0
theorem e566 : LB FU GOAL cols M_566 7 :=
  entry FU GOAL cols Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 6 EL_566 A_566 ⟨e557, trivial⟩ d_566 n_566 s_566
def PA_726 : ℕ := 0x100200610078c1a60f1e10
def Tg_726 : ℕ := 0x10020471417cc9b62f5e91
def Tn_726 : ℕ := 0x100200610078c1a60f1e10000000000000000000000000
def LIM_726 : ℕ := 0x10
def GD_726 : ℕ := 0x10
def EL_726 : List (ℕ × ℕ) := [(M_717, 6)]
def A_726 : List Rec := [(0x100200210028c0a2081e1000000004014024c892085e91, 0, 0), (0x200410050c1260f021000000200104140c1362e0090, 0, 0x1), (0x10020060006840820f1c000010020070004800122d5800, 0, 0), (0x1000004100788126070e10001000044100380824030600, 0, 0), (0x100200610070c18408100000100204714174c180000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_726 : datOK FU GOAL cols Q M_726 PA_726 Tg_726 Tn_726 LIM_726 GD_726 6 EL_726 A_726 = true := by
  decide +kernel
theorem n_726 : A_726.Nodup := by
  decide +kernel
def X_726 : List (List Rec × ℕ) := (startsN Q PA_726 LIM_726 GD_726 6 A_726).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_726_0 : (X_726.drop 0).all (fun c => !goN Q M_726 PA_726 Tg_726 Tn_726 LIM_726 GD_726 6 c.1 c.2) = true := by
  decide +kernel
theorem s_726 : (startsN Q PA_726 LIM_726 GD_726 6 A_726).all (fun l => !goN Q M_726 PA_726 Tg_726 Tn_726 LIM_726 GD_726 6 l 0) = true :=
  starts_of Q M_726 PA_726 Tg_726 Tn_726 LIM_726 GD_726 6 A_726 R_726_0
theorem e726 : LB FU GOAL cols M_726 7 :=
  entry FU GOAL cols Q M_726 PA_726 Tg_726 Tn_726 LIM_726 GD_726 6 EL_726 A_726 ⟨e717, trivial⟩ d_726 n_726 s_726
def PA_242 : ℕ := 0x2081833e7cf9f
def Tg_242 : ℕ := 0x2081a37efffff
def Tn_242 : ℕ := 0x2081833e7cf9f000000000000000000000000
def LIM_242 : ℕ := 0
def GD_242 : ℕ := 0
def EL_242 : List (ℕ × ℕ) := []
def A_242 : List Rec := [(0x2001811e0c18f000000000002001201c0a16e, 0, 0), (0x208183240cf93000000000000000812085e91, 0, 0), (0x1033a7039c0000000000000012372e01b8, 0, 0), (0x2080013a7cc0c000000000002080012adf844, 0, 0), (0x2081823c70e10000000000002081a25c32600, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_242 : datOK FU GOAL cols Q M_242 PA_242 Tg_242 Tn_242 LIM_242 GD_242 5 EL_242 A_242 = true := by
  decide +kernel
theorem n_242 : A_242.Nodup := by
  decide +kernel
def X_242 : List (List Rec × ℕ) := (startsN Q PA_242 LIM_242 GD_242 5 A_242).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_242_0 : (X_242.drop 0).all (fun c => !goN Q M_242 PA_242 Tg_242 Tn_242 LIM_242 GD_242 5 c.1 c.2) = true :=
  allF Q M_242 PA_242 Tg_242 Tn_242 LIM_242 GD_242 5 (by decide +kernel)
theorem s_242 : (startsN Q PA_242 LIM_242 GD_242 5 A_242).all (fun l => !goN Q M_242 PA_242 Tg_242 Tn_242 LIM_242 GD_242 5 l 0) = true :=
  starts_of Q M_242 PA_242 Tg_242 Tn_242 LIM_242 GD_242 5 A_242 R_242_0
theorem e242 : LB FU GOAL cols M_242 6 :=
  entry FU GOAL cols Q M_242 PA_242 Tg_242 Tn_242 LIM_242 GD_242 5 EL_242 A_242 trivial d_242 n_242 s_242
def PA_701 : ℕ := 0x21002187002482012add804
def Tg_701 : ℕ := 0x210021870024a201aadf844
def Tn_701 : ℕ := 0x21002187002686093afdc0c000000000000000000000000
def LIM_701 : ℕ := 0
def GD_701 : ℕ := 0
def EL_701 : List (ℕ × ℕ) := []
def A_701 : List Rec := [(0x20000181002002011a0c00c02000018000202200880a044, 0, 0), (0x2100208200228409208dc00000000000000000012085800, 0, 0), (0x2105000406013af000c0000020010004000122c0000, 0, 0), (0x21000104002680003870c000210001040020a0000812000, 0, 0), (0x21002187000606080081000021002187000422008000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_701 : datOK FU GOAL cols Q M_701 PA_701 Tg_701 Tn_701 LIM_701 GD_701 4 EL_701 A_701 = true := by
  decide +kernel
theorem n_701 : A_701.Nodup := by
  decide +kernel
def X_701 : List (List Rec × ℕ) := (startsN Q PA_701 LIM_701 GD_701 4 A_701).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_701_0 : (X_701.drop 0).all (fun c => !goN Q M_701 PA_701 Tg_701 Tn_701 LIM_701 GD_701 4 c.1 c.2) = true :=
  allF Q M_701 PA_701 Tg_701 Tn_701 LIM_701 GD_701 4 (by decide +kernel)
theorem s_701 : (startsN Q PA_701 LIM_701 GD_701 4 A_701).all (fun l => !goN Q M_701 PA_701 Tg_701 Tn_701 LIM_701 GD_701 4 l 0) = true :=
  starts_of Q M_701 PA_701 Tg_701 Tn_701 LIM_701 GD_701 4 A_701 R_701_0
theorem e701 : LB FU GOAL cols M_701 5 :=
  entry FU GOAL cols Q M_701 PA_701 Tg_701 Tn_701 LIM_701 GD_701 4 EL_701 A_701 trivial d_701 n_701 s_701
def PA_485 : ℕ := 0x210821c71c574e1c0000000
def Tg_485 : ℕ := 0x210821c71c576e5c8100000
def Tn_485 : ℕ := 0x210821c71c574e3c4081020000000000000000000000000
def LIM_485 : ℕ := 0
def GD_485 : ℕ := 0
def EL_485 : List (ℕ × ℕ) := []
def A_485 : List Rec := [(0x200801c10c5042240000020020080180084022448100000, 0, 0), (0x210820c21c024c08008100000000004014024c080000000, 0, 0), (0x210514550e34408002000000200104140c100000000, 0, 0), (0x21002187000606080081000021002187000422008000000, 0, 0), (0x21080144104708304000000021080144104320400000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_485 : datOK FU GOAL cols Q M_485 PA_485 Tg_485 Tn_485 LIM_485 GD_485 4 EL_485 A_485 = true := by
  decide +kernel
theorem n_485 : A_485.Nodup := by
  decide +kernel
def X_485 : List (List Rec × ℕ) := (startsN Q PA_485 LIM_485 GD_485 4 A_485).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_485_0 : (X_485.drop 0).all (fun c => !goN Q M_485 PA_485 Tg_485 Tn_485 LIM_485 GD_485 4 c.1 c.2) = true :=
  allF Q M_485 PA_485 Tg_485 Tn_485 LIM_485 GD_485 4 (by decide +kernel)
theorem s_485 : (startsN Q PA_485 LIM_485 GD_485 4 A_485).all (fun l => !goN Q M_485 PA_485 Tg_485 Tn_485 LIM_485 GD_485 4 l 0) = true :=
  starts_of Q M_485 PA_485 Tg_485 Tn_485 LIM_485 GD_485 4 A_485 R_485_0
theorem e485 : LB FU GOAL cols M_485 5 :=
  entry FU GOAL cols Q M_485 PA_485 Tg_485 Tn_485 LIM_485 GD_485 4 EL_485 A_485 trivial d_485 n_485 s_485
def PA_728 : ℕ := 0x210821c71c77cfbf7efdfbf
def Tg_728 : ℕ := 0x210821c71c77effffffffff
def Tn_728 : ℕ := 0x210821c71c77cfbf7efdfbf000000000000000000000000
def LIM_728 : ℕ := 0x27394631
def GD_728 : ℕ := 0x21084210
def EL_728 : List (ℕ × ℕ) := [(M_719, 7), (M_566, 7), (M_726, 7), (M_242, 6), (M_701, 5), (M_485, 5)]
def A_728 : List Rec := [(0x200801c10c7043a51e0c1af020080180086023649d0a16e, 0x400, 0), (0x210820c21c22cd8b248df9300000004014024c892085e91, 0, 0), (0x210514550f377af03bc00000200104140d3372e01b8, 0, 0x1), (0x21002187002686093afdc0c0210021870024a201aadf844, 0, 0x100000), (0x21080144106789b27c70e100210801441063a1e25c32600, 0x20, 0), (0x210821c71c574e3c40810200210821c71c576e5c8100000, 0x8000, 0x2000000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_728 : datOK FU GOAL cols Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 8 EL_728 A_728 = true := by
  decide +kernel
theorem n_728 : A_728.Nodup := by
  decide +kernel
def X_728 : List (List Rec × ℕ) := (startsN Q PA_728 LIM_728 GD_728 8 A_728).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_728_0 : (X_728.drop 0).all (fun c => !goN Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 8 c.1 c.2) = true :=
  allF Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 8 (by decide +kernel)
theorem s_728 : (startsN Q PA_728 LIM_728 GD_728 8 A_728).all (fun l => !goN Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 8 l 0) = true :=
  starts_of Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 8 A_728 R_728_0
theorem e728 : LB FU GOAL cols M_728 9 :=
  entry FU GOAL cols Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 8 EL_728 A_728 ⟨e719, e566, e726, e242, e701, e485, trivial⟩ d_728 n_728 s_728
def PA_2024 : ℕ := 0x394843083ae98560d838d1ef
def Tg_2024 : ℕ := 0x39cc53493ef9c5e1da3cd9ff
def Tn_2024 : ℕ := 0x394843083ae98560d838d1ef000000000000000000000000
def LIM_2024 : ℕ := 0x10
def GD_2024 : ℕ := 0x10
def EL_2024 : List (ℕ × ℕ) := [(M_566, 7)]
def A_2024 : List Rec := [(0x3108410812c985205830c1ef20000008028881204810816e, 0, 0), (0x2940430828e004409008d183094441400c7004c092085891, 0, 0), (0x180042001a418060502801ac188452411a51c0c1122c01b8, 0, 0), (0x194802083a2800609828d04c118802493c2040201a2cd844, 0, 0), (0x840020838e18560c818102008c4120830c144e1c8100000, 0, 0), (0x394841000a2881000810004039cc51410e38810000000000, 0x1, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2024 : datOK FU GOAL cols Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 7 EL_2024 A_2024 = true := by
  decide +kernel
theorem n_2024 : A_2024.Nodup := by
  decide +kernel
def X_2024 : List (List Rec × ℕ) := (startsN Q PA_2024 LIM_2024 GD_2024 7 A_2024).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2024_0 : (X_2024.drop 0).all (fun c => !goN Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2024 : (startsN Q PA_2024 LIM_2024 GD_2024 7 A_2024).all (fun l => !goN Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 7 l 0) = true :=
  starts_of Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 7 A_2024 R_2024_0
theorem e2024 : LB FU GOAL cols M_2024 8 :=
  entry FU GOAL cols Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 7 EL_2024 A_2024 ⟨e566, trivial⟩ d_2024 n_2024 s_2024
def PA_2168 : ℕ := 0xa358812ea4aa2f0c8850fc43
def Tg_2168 : ℕ := 0xe779853ee5ae3f2cc8d1fe47
def Tn_2168 : ℕ := 0xa358812ea4aa2f0c8850fc43000000000000000000000000
def LIM_2168 : ℕ := 0x10
def GD_2168 : ℕ := 0x10
def EL_2168 : List (ℕ × ℕ) := [(M_1439, 7)]
def A_2168 : List Rec := [(0x2308810e808a070c0850e0432200801a808e032448d0a046, 0, 0), (0xa350812c24a22c088040dc03854005240520240880005e01, 0, 0), (0x83580028a42a2a008800fc404319001864220a200881f844, 0, 0), (0x8210802684022a0c00402c00c6318436c1063a0c00c12600, 0, 0), (0x8250800e20a0270488101000c670801c61843624c8100000, 0, 0), (0xa14801228428030408102040e56905228428010000000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2168 : datOK FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 EL_2168 A_2168 = true := by
  decide +kernel
theorem n_2168 : A_2168.Nodup := by
  decide +kernel
def X_2168 : List (List Rec × ℕ) := (startsN Q PA_2168 LIM_2168 GD_2168 7 A_2168).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2168_0 : (X_2168.drop 0).all (fun c => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2168 : (startsN Q PA_2168 LIM_2168 GD_2168 7 A_2168).all (fun l => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 l 0) = true :=
  starts_of Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 A_2168 R_2168_0
theorem e2168 : LB FU GOAL cols M_2168 8 :=
  entry FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 7 EL_2168 A_2168 ⟨e1439, trivial⟩ d_2168 n_2168 s_2168
def PA_1943 : ℕ := 0xcef4921c71c576e5c8100000
def Tg_1943 : ℕ := 0xcef4921c71c576e5c8100000
def Tn_1943 : ℕ := 0xcef4b29e79e5f7e7cc181020000000000000000000000000
def LIM_1943 : ℕ := 0x11
def GD_1943 : ℕ := 0x10
def EL_1943 : List (ℕ × ℕ) := [(M_485, 5)]
def A_1943 : List Rec := [(0x200a01e10c5872648100020020080180084022448100000, 0, 0), (0x8e54820c29e024c0800810008c440004014024c080000000, 0, 0), (0x4ca432905945d0e34408002008841200104140c100000000, 0, 0), (0xcad002187820626088081000429002187000422008000000, 0, 0), (0xc6b4b0964104728704000000c63080144104320400000000, 0, 0), (0xcce430820820830408100000cce410000000000000000000, 0x1, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1943 : datOK FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 EL_1943 A_1943 = true := by
  decide +kernel
theorem n_1943 : A_1943.Nodup := by
  decide +kernel
def X_1943 : List (List Rec × ℕ) := (startsN Q PA_1943 LIM_1943 GD_1943 6 A_1943).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1943_0 : (X_1943.drop 0).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 c.1 c.2) = true :=
  allF Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 (by decide +kernel)
theorem s_1943 : (startsN Q PA_1943 LIM_1943 GD_1943 6 A_1943).all (fun l => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 l 0) = true :=
  starts_of Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 A_1943 R_1943_0
theorem e1943 : LB FU GOAL cols M_1943 7 :=
  entry FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 6 EL_1943 A_1943 ⟨e485, trivial⟩ d_1943 n_1943 s_1943
def PA_2159 : ℕ := 0x539902597c224a201aadf844
def Tg_2159 : ℕ := 0x539902597c224a201aadf844
def Tn_2159 : ℕ := 0xdbdb0a79fe2a6a609baffc4c000000000000000000000000
def LIM_2159 : ℕ := 0x231
def GD_2159 : ℕ := 0x210
def EL_2159 : List (ℕ × ℕ) := [(M_1430, 5), (M_701, 5)]
def A_2159 : List Rec := [(0x130a0018920a022019a0e04c02000018000202200880a044, 0, 0), (0x8b5002682c2228409208dc00010000400c20000012085800, 0, 0), (0x58830a515a00406013af000c1080024118004000122c0000, 0, 0), (0xc2930871c4026a0003872c004211001040020a0000812000, 0, 0), (0xcad002187820626088081000429002187000422008000000, 0, 0), (0xd9cb08618e28020008002040518900410c20000000000000, 0x20, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2159 : datOK FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 6 EL_2159 A_2159 = true := by
  decide +kernel
theorem n_2159 : A_2159.Nodup := by
  decide +kernel
def X_2159 : List (List Rec × ℕ) := (startsN Q PA_2159 LIM_2159 GD_2159 6 A_2159).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2159_0 : (X_2159.drop 0).all (fun c => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 6 c.1 c.2) = true :=
  allF Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 6 (by decide +kernel)
theorem s_2159 : (startsN Q PA_2159 LIM_2159 GD_2159 6 A_2159).all (fun l => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 6 l 0) = true :=
  starts_of Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 6 A_2159 R_2159_0
theorem e2159 : LB FU GOAL cols M_2159 7 :=
  entry FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 6 EL_2159 A_2159 ⟨e1430, e701, trivial⟩ d_2159 n_2159 s_2159
def PA_159 : ℕ := 0x80020030600
def Tg_159 : ℕ := 0x80824030600
def Tn_159 : ℕ := 0x80022070e10000000000000000000000000
def LIM_159 : ℕ := 0
def GD_159 : ℕ := 0
def EL_159 : List (ℕ × ℕ) := []
def A_159 : List Rec := [(0x80022000e10000000000000000800000600, 0, 0), (0x22070210000000000000000024020000, 0, 0), (0x80002070c00000000000000080000010000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_159 : datOK FU GOAL cols Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 EL_159 A_159 = true := by
  decide +kernel
theorem n_159 : A_159.Nodup := by
  decide +kernel
def X_159 : List (List Rec × ℕ) := (startsN Q PA_159 LIM_159 GD_159 3 A_159).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_159_0 : (X_159.drop 0).all (fun c => !goN Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 c.1 c.2) = true :=
  allF Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 (by decide +kernel)
theorem s_159 : (startsN Q PA_159 LIM_159 GD_159 3 A_159).all (fun l => !goN Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 l 0) = true :=
  starts_of Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 A_159 R_159_0
theorem e159 : LB FU GOAL cols M_159 4 :=
  entry FU GOAL cols Q M_159 PA_159 Tg_159 Tn_159 LIM_159 GD_159 3 EL_159 A_159 trivial d_159 n_159 s_159
def PA_1619 : ℕ := 0x30c208002081821c32600
def Tg_1619 : ℕ := 0x32ca28002081a25c32600
def Tn_1619 : ℕ := 0x30c618412081823c72e10000000000000000000000000
def LIM_1619 : ℕ := 0x251
def GD_1619 : ℕ := 0x210
def EL_1619 : List (ℕ × ℕ) := [(M_890, 5), (M_159, 4)]
def A_1619 : List Rec := [(0x200008002001801c02000000220028002001201c02000, 0x20, 0), (0x4600412081822400e10000004200000000800000600, 0, 0), (0x30c410010001023870210000228800000001225020000, 0, 0), (0x308618402080003872c00000100000002080000812000, 0, 0), (0x30c61841000000000200000032ca28000000000000000, 0x20, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1619 : datOK FU GOAL cols Q M_1619 PA_1619 Tg_1619 Tn_1619 LIM_1619 GD_1619 6 EL_1619 A_1619 = true := by
  decide +kernel
theorem n_1619 : A_1619.Nodup := by
  decide +kernel
def X_1619 : List (List Rec × ℕ) := (startsN Q PA_1619 LIM_1619 GD_1619 6 A_1619).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1619_0 : (X_1619.drop 0).all (fun c => !goN Q M_1619 PA_1619 Tg_1619 Tn_1619 LIM_1619 GD_1619 6 c.1 c.2) = true :=
  allF Q M_1619 PA_1619 Tg_1619 Tn_1619 LIM_1619 GD_1619 6 (by decide +kernel)
theorem s_1619 : (startsN Q PA_1619 LIM_1619 GD_1619 6 A_1619).all (fun l => !goN Q M_1619 PA_1619 Tg_1619 Tn_1619 LIM_1619 GD_1619 6 l 0) = true :=
  starts_of Q M_1619 PA_1619 Tg_1619 Tn_1619 LIM_1619 GD_1619 6 A_1619 R_1619_0
theorem e1619 : LB FU GOAL cols M_1619 7 :=
  entry FU GOAL cols Q M_1619 PA_1619 Tg_1619 Tn_1619 LIM_1619 GD_1619 6 EL_1619 A_1619 ⟨e890, e159, trivial⟩ d_1619 n_1619 s_1619
def PA_2132 : ℕ := 0x2424f58601d5959f645003b3
def Tg_2132 : ℕ := 0xac66fda683ddb5dfe55207bb
def Tn_2132 : ℕ := 0x2424f58601d5959f645003b3000000000000000000000000
def LIM_2132 : ℕ := 0
def GD_2132 : ℕ := 0
def EL_2132 : List (ℕ × ℕ) := []
def A_2132 : List Rec := [(0x2000e10600c5851e405001a32002a002828c81164150012a, 0, 0), (0x2404c50401d00498204003938c444524015024c880000691, 0, 0), (0x424748001559093640003b008067880025180d3250201b8, 0, 0), (0x424b4860114109f244002108422aca68104301e25420600, 0, 0), (0x424b08601c59587441000208c64900401c534c5c0100000, 0, 0), (0x242475820010810400100000ac667da28218810000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2132 : datOK FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 5 EL_2132 A_2132 = true := by
  decide +kernel
theorem n_2132 : A_2132.Nodup := by
  decide +kernel
def X_2132 : List (List Rec × ℕ) := (startsN Q PA_2132 LIM_2132 GD_2132 5 A_2132).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2132_0 : (X_2132.drop 0).all (fun c => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 5 c.1 c.2) = true :=
  allF Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 5 (by decide +kernel)
theorem s_2132 : (startsN Q PA_2132 LIM_2132 GD_2132 5 A_2132).all (fun l => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 5 l 0) = true :=
  starts_of Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 5 A_2132 R_2132_0
theorem e2132 : LB FU GOAL cols M_2132 6 :=
  entry FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 5 EL_2132 A_2132 trivial d_2132 n_2132 s_2132
def PA_2180 : ℕ := 0x50ab3893d20dd3274db7206c
def Tg_2180 : ℕ := 0x72bbba9bf28fdb376df7a16e
def Tn_2180 : ℕ := 0x50ab3893d20dd3274db7206c000000000000000000000000
def LIM_2180 : ℕ := 0
def GD_2180 : ℕ := 0
def EL_2180 : List (ℕ × ℕ) := []
def A_2180 : List Rec := [(0x100a2012920d832649b0206c2202a01a828e833649d0a16e, 0, 0), (0x50a338915205d02345a7002c10823a811201c01325260128, 0, 0), (0x508b0811d208422009a7204c5299021970024a2008a5a044, 0, 0), (0x40a33893c0045207058720004233a892c0061a1625c32000, 0, 0), (0x40a030925005d3274c10002042b092187085522548100000, 0, 0), (0x50ab3883820883040810204070ab38838208810000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2180 : datOK FU GOAL cols Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 5 EL_2180 A_2180 = true := by
  decide +kernel
theorem n_2180 : A_2180.Nodup := by
  decide +kernel
def X_2180 : List (List Rec × ℕ) := (startsN Q PA_2180 LIM_2180 GD_2180 5 A_2180).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2180_0 : (X_2180.drop 0).all (fun c => !goN Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 5 c.1 c.2) = true :=
  allF Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 5 (by decide +kernel)
theorem s_2180 : (startsN Q PA_2180 LIM_2180 GD_2180 5 A_2180).all (fun l => !goN Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 5 l 0) = true :=
  starts_of Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 5 A_2180 R_2180_0
theorem e2180 : LB FU GOAL cols M_2180 6 :=
  entry FU GOAL cols Q M_2180 PA_2180 Tg_2180 Tn_2180 LIM_2180 GD_2180 5 EL_2180 A_2180 trivial d_2180 n_2180 s_2180
def PA_top : ℕ := 0xffffffffffffffffffffffff
def Tg_top : ℕ := 0xffffffffffffffffffffffff
def Tn_top : ℕ := 0xffffffffffffffffffffffff000000000000000000000000
def LIM_top : ℕ := 0x52939ce7394a31
def GD_top : ℕ := 0x42108421084210
def EL_top : List (ℕ × ℕ) := [(M_1457, 9), (M_728, 9), (M_2024, 8), (M_2168, 8), (M_1943, 7), (M_2159, 7), (M_1455, 7), (M_719, 7), (M_1619, 7), (M_2132, 6), (M_2180, 6)]
def A_top : List Rec := [(0x330ae11e92cf873e59f0e1ef2202a01a828e833649d0a16e, 0x40000000, 0), (0xaf54c76c2df22cd8b248df938d4445640d7024c892085e91, 0x4000000000000, 0), (0x5ca77ed15b55d0f377af03bc18867ac11a51c0d3372e01b8, 0x8000, 0x800000000), (0xdbdb0a79fe2a6a609baffc4c539902597c224a201aadf844, 0x200000000000, 0x2000000), (0xc6b7bcf7c5167a9f27c72e10c633acb6c1063a1e25c32600, 0x400, 0x10000000000), (0xcef4b29e79e5f7e7cc181020cef4921c71c576e5c8100000, 0x10000000000, 0x100000), (0xfdef7de38e38830408102040fdef7de38e38810000000000, 0x800000020, 0x40000001)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel
theorem n_top : A_top.Nodup := by
  decide +kernel
def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))
def X_top_s0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 9 (X_top.getD 0 ([], 0)).1 (X_top.getD 0 ([], 0)).2
def X_top_s0_s10 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 8 (X_top_s0.getD 10 ([], 0)).1 (X_top_s0.getD 10 ([], 0)).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_s0_s10_2 : (X_top_s0_s10.drop 27).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_s10_1 : ((X_top_s0_s10.drop 17).take 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)
theorem R_top_s0_s10_1 : (X_top_s0_s10.drop 17).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_s0_s10 _ 17 10 C_top_s0_s10_1 R_top_s0_s10_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_s10_0 : ((X_top_s0_s10.drop 0).take 17).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 (by decide +kernel)
theorem R_top_s0_s10_0 : (X_top_s0_s10.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 c.1 c.2) = true :=
  all_step X_top_s0_s10 _ 0 17 C_top_s0_s10_0 R_top_s0_s10_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_s0_8 : (X_top_s0.drop 15).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_7 : ((X_top_s0.drop 11).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_7 : (X_top_s0.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 11 4 C_top_s0_7 R_top_s0_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_s0_6 : finN Tg_top Tn_top (X_top_s0.getD 10 ([], 0)).1 = false := by
  decide +kernel
theorem C_top_s0_6 : ((X_top_s0.drop 10).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 8 X_top_s0 10 F_top_s0_6 R_top_s0_s10_0
theorem R_top_s0_6 : (X_top_s0.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 10 1 C_top_s0_6 R_top_s0_7
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_5 : ((X_top_s0.drop 9).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_5 : (X_top_s0.drop 9).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 9 1 C_top_s0_5 R_top_s0_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_4 : ((X_top_s0.drop 8).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_4 : (X_top_s0.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 8 1 C_top_s0_4 R_top_s0_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_3 : ((X_top_s0.drop 7).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_3 : (X_top_s0.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 7 1 C_top_s0_3 R_top_s0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_2 : ((X_top_s0.drop 4).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_2 : (X_top_s0.drop 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 4 3 C_top_s0_2 R_top_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_1 : ((X_top_s0.drop 2).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_1 : (X_top_s0.drop 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 2 2 C_top_s0_1 R_top_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_0 : ((X_top_s0.drop 0).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_0 : (X_top_s0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 0 2 C_top_s0_0 R_top_s0_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_1 : (X_top.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_top_0 : finN Tg_top Tn_top (X_top.getD 0 ([], 0)).1 = false := by
  decide +kernel
theorem C_top_0 : ((X_top.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  split1 Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 X_top 0 F_top_0 R_top_s0_0
theorem R_top_0 : (X_top.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 c.1 c.2) = true :=
  all_step X_top _ 0 1 C_top_0 R_top_1
theorem s_top : (startsN Q PA_top LIM_top GD_top 10 A_top).all (fun l => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 l 0) = true :=
  starts_of Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 A_top R_top_0
theorem etop : LB FU GOAL cols FU 11 :=
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e1457, e728, e2024, e2168, e1943, e2159, e1455, e719, e1619, e2132, e2180, trivial⟩ d_top n_top s_top
theorem mustNegate (gs : List Gate) (o : Nat) (fit : ∀ g ∈ gs, legal g)
    (eval : ∀ x : Fin 7 → Bool, (Circuit.mk gs o).eval (List.ofFn x) = target x) :
    ∃ g ∈ gs, g.op = .not := by
  by_contra absent
  have nn (g : Gate) (hg : g ∈ gs) : g.op = .and ∨ g.op = .or :=
    (fit g hg).1.imp_right (fun h => h.resolve_right fun e => absent ⟨g,hg,e⟩)
  let x : Fin 7 → Bool := fun _ => false
  let y : Fin 7 → Bool := fun _ => true
  have input : Below (List.ofFn x) (List.ofFn y) := by
    change List.Forall₂ (fun a b : Bool => a = true → b = true)
      [false, false, false, false, false, false, false] [true, true, true, true, true, true, true]
    repeat' apply List.Forall₂.cons
    all_goals first | exact List.Forall₂.nil | simp
  have hx : target x = true := by decide +kernel
  have hy : target y = false := by decide +kernel
  have outr := readBelow (wiresBelow gs nn (List.ofFn x) (List.ofFn y) input) o
  change (Circuit.mk gs o).eval (List.ofFn x) = true →
    (Circuit.mk gs o).eval (List.ofFn y) = true at outr
  rw [eval x, eval y, hx, hy] at outr
  exact Bool.false_ne_true (outr rfl)
def wit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [11, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [13, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 10]⟩, ⟨.not, [17]⟩], 18⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper : HasCircuitSize 7 target 12 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem samp : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k := by
  decide +kernel
theorem lower (s : ℕ) (h : HasCircuitSize 7 target s) : 12 ≤ s :=
  lowerVal7_nonmono FU GOAL Q2 12 cols target (fu_bits Q2) rfl samp (by decide +kernel) (by decide +kernel) etop mustNegate s h
end PEqualNP.Outside.V_meta_97344__k12
theorem PEqualNP.Outside.V_meta_97344__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355541015811045328344264832435312503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1355541015811045328344264832435312503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_97344__k12.upper, PEqualNP.Outside.V_meta_97344__k12.lower⟩
