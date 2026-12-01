import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_110891__k11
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
def M_2143 : ℕ := 0x2002000100100002040200002082008100500002c400
def M_2089 : ℕ := 0x10800000008000100002800010800100008100100002c400
def M_1927 : ℕ := 0x10002180000000000200840210802182000000400002c400
def M_1441 : ℕ := 0x8001820081000002000000108021820081005000000000
def M_2170 : ℕ := 0x10802182008100100202840210802182008100500002c400
def M_2176 : ℕ := 0x58802382c18340102a02842a58802382c18340502e02c42f
def M_2177 : ℕ := 0x7ea127baed9b74106aab8e3b7ea127baed9b74516ebbcf3f
def M_1996 : ℕ := 0x62420301016010000426000022c2020000600000002f
def M_1915 : ℕ := 0x60400000006004004406000062c2020000602c02c42f
def M_2158 : ℕ := 0x62420301417035025426000062c28381c1f03d02d42f
def M_1909 : ℕ := 0x6000000000600000440200006082000000400002c400
def M_1916 : ℕ := 0x80016c44000000618411451780016eee22200061acb3cf3f
def M_1997 : ℕ := 0x16e662331116590410437000126ee222000618000002f
def M_2147 : ℕ := 0x10220011044002081002100010220891044002cb1002f
def M_2142 : ℕ := 0x4002000100040000810000004082008100140000b10
def M_2159 : ℕ := 0x80016e6623315575f5d75d7780016eeeabb9ddf7fdf7df7f
def M_2088 : ℕ := 0x42000000008000040000a00042000100008100040000b10
def M_1926 : ℕ := 0x40004180000000000080210042004182000000100000b10
def M_1440 : ℕ := 0x2000182008100000080000042004182008100140000000
def M_2169 : ℕ := 0x42004182008100040080a10042004182008100140000b10
def M_2175 : ℕ := 0x262104382c18340040a90a11262104382c18340140b90b10
def M_2184 : ℕ := 0xa6671c3c3c3c3c0fc0fd0bd1a6671c3c3c3c3c0fc0fd0bd0
def M_2092 : ℕ := 0x48000000800040002800000048000000810040002c000000
def M_2174 : ℕ := 0x6a010220cd12640028a100296a010220cd1264002eb9002f
def M_2183 : ℕ := 0x6b4b0264cf76ef0c2db5002d6b4b0264cf76ef2cafbd20af
def M_2179 : ℕ := 0x1090e183008100f01202f4021090e183008100d01002d400
def M_2024 : ℕ := 0x16fff7777336d924924bf000126ee66662269820820af
def M_1934 : ℕ := 0x74012598440000000a29861b7ea127ba640220412ebbcf3f
def M_1455 : ℕ := 0x22218383838380f80480080a6671c3c3c3c3c0fc04c00c0
def cols : List ℕ := [0x5998e3c3c3c3c3f03f02f42e5998e3c3c3c3c3f03f02f42f, 0x6b4b0264cf76ef0c2db5002d6b4b0264cf76ef2cafbd20af, 0x7ea127baed9b74106aab8e3b7ea127baed9b74516ebbcf3f, 0x80016e6623315575f5d75d7780016eeeabb9ddf7fdf7df7f, 0xfffe90008888cc926db6db40fffed9119999dd967df7df50, 0xf5556ddd544400618e39e79fffffffff76662269aebbefbf, 0xaaadbbbbbbbbbef92482080ffffffffffffffffd34c30c0]
def target (x : Fin 7 → Bool) : Bool :=
  (340282302032763879288354736557139165184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def PA_2143 : ℕ := 0x20020001001000020400
def Tg_2143 : ℕ := 0x2082008100500002c400
def Tn_2143 : ℕ := 0x20020001001000020402000000000000000000000000
def LIM_2143 : ℕ := 0
def GD_2143 : ℕ := 0
def EL_2143 : List (ℕ × ℕ) := []
def A_2143 : List Rec := [(0x100002000000000000008100100002c400, 0, 0), (0x2000000000000000040200002082000000400002c400, 0, 0), (0x20001000000000000000020820081005000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2143 : datOK FU GOAL cols Q M_2143 PA_2143 Tg_2143 Tn_2143 LIM_2143 GD_2143 3 EL_2143 A_2143 = true := by
  decide +kernel
theorem n_2143 : A_2143.Nodup := by
  decide +kernel
def X_2143 : List (List Rec × ℕ) := (startsN Q PA_2143 LIM_2143 GD_2143 3 A_2143).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2143_0 : (X_2143.drop 0).all (fun c => !goN Q M_2143 PA_2143 Tg_2143 Tn_2143 LIM_2143 GD_2143 3 c.1 c.2) = true :=
  allF Q M_2143 PA_2143 Tg_2143 Tn_2143 LIM_2143 GD_2143 3 (by decide +kernel)
theorem s_2143 : (startsN Q PA_2143 LIM_2143 GD_2143 3 A_2143).all (fun l => !goN Q M_2143 PA_2143 Tg_2143 Tn_2143 LIM_2143 GD_2143 3 l 0) = true :=
  starts_of Q M_2143 PA_2143 Tg_2143 Tn_2143 LIM_2143 GD_2143 3 A_2143 R_2143_0
theorem e2143 : LB FU GOAL cols M_2143 4 :=
  entry FU GOAL cols Q M_2143 PA_2143 Tg_2143 Tn_2143 LIM_2143 GD_2143 3 EL_2143 A_2143 trivial d_2143 n_2143 s_2143
def PA_2089 : ℕ := 0x108000000080001000028000
def Tg_2089 : ℕ := 0x10800100008100100002c400
def Tn_2089 : ℕ := 0x108000000080001000028000000000000000000000000000
def LIM_2089 : ℕ := 0
def GD_2089 : ℕ := 0
def EL_2089 : List (ℕ × ℕ) := []
def A_2089 : List Rec := [(0x100002000000000000008100100002c400, 0, 0), (0x10000000000000000000800010800100000000000002c400, 0, 0), (0x8000000080000000000000108001000081001000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2089 : datOK FU GOAL cols Q M_2089 PA_2089 Tg_2089 Tn_2089 LIM_2089 GD_2089 3 EL_2089 A_2089 = true := by
  decide +kernel
theorem n_2089 : A_2089.Nodup := by
  decide +kernel
def X_2089 : List (List Rec × ℕ) := (startsN Q PA_2089 LIM_2089 GD_2089 3 A_2089).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2089_0 : (X_2089.drop 0).all (fun c => !goN Q M_2089 PA_2089 Tg_2089 Tn_2089 LIM_2089 GD_2089 3 c.1 c.2) = true :=
  allF Q M_2089 PA_2089 Tg_2089 Tn_2089 LIM_2089 GD_2089 3 (by decide +kernel)
theorem s_2089 : (startsN Q PA_2089 LIM_2089 GD_2089 3 A_2089).all (fun l => !goN Q M_2089 PA_2089 Tg_2089 Tn_2089 LIM_2089 GD_2089 3 l 0) = true :=
  starts_of Q M_2089 PA_2089 Tg_2089 Tn_2089 LIM_2089 GD_2089 3 A_2089 R_2089_0
theorem e2089 : LB FU GOAL cols M_2089 4 :=
  entry FU GOAL cols Q M_2089 PA_2089 Tg_2089 Tn_2089 LIM_2089 GD_2089 3 EL_2089 A_2089 trivial d_2089 n_2089 s_2089
def PA_1927 : ℕ := 0x100021800000000000008400
def Tg_1927 : ℕ := 0x10802182000000400002c400
def Tn_1927 : ℕ := 0x100021800000000002008402000000000000000000000000
def LIM_1927 : ℕ := 0
def GD_1927 : ℕ := 0
def EL_1927 : List (ℕ × ℕ) := []
def A_1927 : List Rec := [(0x2000000000000000040200002082000000400002c400, 0, 0), (0x10000000000000000000800010800100000000000002c400, 0, 0), (0x1800000000002000000108021820000004000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1927 : datOK FU GOAL cols Q M_1927 PA_1927 Tg_1927 Tn_1927 LIM_1927 GD_1927 3 EL_1927 A_1927 = true := by
  decide +kernel
theorem n_1927 : A_1927.Nodup := by
  decide +kernel
def X_1927 : List (List Rec × ℕ) := (startsN Q PA_1927 LIM_1927 GD_1927 3 A_1927).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1927_0 : (X_1927.drop 0).all (fun c => !goN Q M_1927 PA_1927 Tg_1927 Tn_1927 LIM_1927 GD_1927 3 c.1 c.2) = true :=
  allF Q M_1927 PA_1927 Tg_1927 Tn_1927 LIM_1927 GD_1927 3 (by decide +kernel)
theorem s_1927 : (startsN Q PA_1927 LIM_1927 GD_1927 3 A_1927).all (fun l => !goN Q M_1927 PA_1927 Tg_1927 Tn_1927 LIM_1927 GD_1927 3 l 0) = true :=
  starts_of Q M_1927 PA_1927 Tg_1927 Tn_1927 LIM_1927 GD_1927 3 A_1927 R_1927_0
theorem e1927 : LB FU GOAL cols M_1927 4 :=
  entry FU GOAL cols Q M_1927 PA_1927 Tg_1927 Tn_1927 LIM_1927 GD_1927 3 EL_1927 A_1927 trivial d_1927 n_1927 s_1927
def PA_1441 : ℕ := 0x8001820081000000000000
def Tg_1441 : ℕ := 0x108021820081005000000000
def Tn_1441 : ℕ := 0x8001820081000002000000000000000000000000000000
def LIM_1441 : ℕ := 0
def GD_1441 : ℕ := 0
def EL_1441 : List (ℕ × ℕ) := []
def A_1441 : List Rec := [(0x20001000000000000000020820081005000000000, 0, 0), (0x8000000080000000000000108001000081001000000000, 0, 0), (0x1800000000002000000108021820000004000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1441 : datOK FU GOAL cols Q M_1441 PA_1441 Tg_1441 Tn_1441 LIM_1441 GD_1441 3 EL_1441 A_1441 = true := by
  decide +kernel
theorem n_1441 : A_1441.Nodup := by
  decide +kernel
def X_1441 : List (List Rec × ℕ) := (startsN Q PA_1441 LIM_1441 GD_1441 3 A_1441).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1441_0 : (X_1441.drop 0).all (fun c => !goN Q M_1441 PA_1441 Tg_1441 Tn_1441 LIM_1441 GD_1441 3 c.1 c.2) = true :=
  allF Q M_1441 PA_1441 Tg_1441 Tn_1441 LIM_1441 GD_1441 3 (by decide +kernel)
theorem s_1441 : (startsN Q PA_1441 LIM_1441 GD_1441 3 A_1441).all (fun l => !goN Q M_1441 PA_1441 Tg_1441 Tn_1441 LIM_1441 GD_1441 3 l 0) = true :=
  starts_of Q M_1441 PA_1441 Tg_1441 Tn_1441 LIM_1441 GD_1441 3 A_1441 R_1441_0
theorem e1441 : LB FU GOAL cols M_1441 4 :=
  entry FU GOAL cols Q M_1441 PA_1441 Tg_1441 Tn_1441 LIM_1441 GD_1441 3 EL_1441 A_1441 trivial d_1441 n_1441 s_1441
def PA_2170 : ℕ := 0x108021820081001000028400
def Tg_2170 : ℕ := 0x10802182008100500002c400
def Tn_2170 : ℕ := 0x108021820081001002028402000000000000000000000000
def LIM_2170 : ℕ := 0x94a52
def GD_2170 : ℕ := 0x84210
def EL_2170 : List (ℕ × ℕ) := [(M_2143, 4), (M_2089, 4), (M_1927, 4), (M_1441, 4)]
def A_2170 : List Rec := [(0x2002000100100002040200002082008100500002c400, 0, 0x1), (0x10800000008000100002800010800100008100100002c400, 0, 0x20), (0x10002180000000000200840210802182000000400002c400, 0, 0x400), (0x8001820081000002000000108021820081005000000000, 0, 0x8000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2170 : datOK FU GOAL cols Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 6 EL_2170 A_2170 = true := by
  decide +kernel
theorem n_2170 : A_2170.Nodup := by
  decide +kernel
def X_2170 : List (List Rec × ℕ) := (startsN Q PA_2170 LIM_2170 GD_2170 6 A_2170).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2170_0 : (X_2170.drop 0).all (fun c => !goN Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 6 c.1 c.2) = true :=
  allF Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 6 (by decide +kernel)
theorem s_2170 : (startsN Q PA_2170 LIM_2170 GD_2170 6 A_2170).all (fun l => !goN Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 6 l 0) = true :=
  starts_of Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 6 A_2170 R_2170_0
theorem e2170 : LB FU GOAL cols M_2170 7 :=
  entry FU GOAL cols Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 6 EL_2170 A_2170 ⟨e2143, e2089, e1927, e1441, trivial⟩ d_2170 n_2170 s_2170
def PA_2176 : ℕ := 0x58802382c18340102a02842a
def Tg_2176 : ℕ := 0x58802382c18340502e02c42f
def Tn_2176 : ℕ := 0x58802382c18340102a02842a000000000000000000000000
def LIM_2176 : ℕ := 0x10
def GD_2176 : ℕ := 0x10
def EL_2176 : List (ℕ × ℕ) := [(M_2170, 7)]
def A_2176 : List Rec := [(0x48000200c10240002800002848000200c10240002e00002f, 0x1, 0), (0x2202010140102002042200002282818140502c02c42f, 0, 0), (0x58800000808040102802800058800100818140102c02c400, 0, 0), (0x50002180400000000a00840a58802382400200402e02c42f, 0, 0), (0x8800382818300000200000058802382c183405002000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2176 : datOK FU GOAL cols Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 7 EL_2176 A_2176 = true := by
  decide +kernel
theorem n_2176 : A_2176.Nodup := by
  decide +kernel
def X_2176 : List (List Rec × ℕ) := (startsN Q PA_2176 LIM_2176 GD_2176 7 A_2176).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2176_0 : (X_2176.drop 0).all (fun c => !goN Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2176 : (startsN Q PA_2176 LIM_2176 GD_2176 7 A_2176).all (fun l => !goN Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 7 l 0) = true :=
  starts_of Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 7 A_2176 R_2176_0
theorem e2176 : LB FU GOAL cols M_2176 8 :=
  entry FU GOAL cols Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 7 EL_2176 A_2176 ⟨e2170, trivial⟩ d_2176 n_2176 s_2176
def PA_2177 : ℕ := 0x7ea127baed9b74106aab8e3b
def Tg_2177 : ℕ := 0x7ea127baed9b74516ebbcf3f
def Tn_2177 : ℕ := 0x7ea127baed9b74106aab8e3b000000000000000000000000
def LIM_2177 : ℕ := 0x10
def GD_2177 : ℕ := 0x10
def EL_2177 : List (ℕ × ℕ) := [(M_2176, 8)]
def A_2177 : List Rec := [(0x58802382c18340102a02842a58802382c18340502e02c42f, 0, 0x1), (0x6a010220cd12640028a100296a010220cd1264002eb9002f, 0, 0), (0x126222111541060830c33000126aaa99954516cb3cf3f, 0, 0), (0x7ea000008888441068a28a007ea00110899954106cb3cf10, 0, 0), (0x74012598440000000a29861b7ea127ba640220412ebbcf3f, 0, 0), (0xaa003baa99b3000020800007ea127baed9b745142080000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2177 : datOK FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 EL_2177 A_2177 = true := by
  decide +kernel
theorem n_2177 : A_2177.Nodup := by
  decide +kernel
def X_2177 : List (List Rec × ℕ) := (startsN Q PA_2177 LIM_2177 GD_2177 8 A_2177).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2177_0 : (X_2177.drop 0).all (fun c => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 c.1 c.2) = true := by
  decide +kernel
theorem s_2177 : (startsN Q PA_2177 LIM_2177 GD_2177 8 A_2177).all (fun l => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 l 0) = true :=
  starts_of Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 A_2177 R_2177_0
theorem e2177 : LB FU GOAL cols M_2177 9 :=
  entry FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 EL_2177 A_2177 ⟨e2176, trivial⟩ d_2177 n_2177 s_2177
def PA_1996 : ℕ := 0x22420200006000000026
def Tg_1996 : ℕ := 0x22c2020000600000002f
def Tn_1996 : ℕ := 0x62420301016010000426000000000000000000000000
def LIM_1996 : ℕ := 0
def GD_1996 : ℕ := 0
def EL_1996 : List (ℕ × ℕ) := []
def A_1996 : List Rec := [(0x240030001000000002400000240020000200000002f, 0, 0), (0x2202010100000000042200002282000000400000002f, 0, 0), (0x60400000006000000406000022c2020000600000002f, 0, 0), (0x42020301016010000000000022c20200006000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1996 : datOK FU GOAL cols Q M_1996 PA_1996 Tg_1996 Tn_1996 LIM_1996 GD_1996 4 EL_1996 A_1996 = true := by
  decide +kernel
theorem n_1996 : A_1996.Nodup := by
  decide +kernel
def X_1996 : List (List Rec × ℕ) := (startsN Q PA_1996 LIM_1996 GD_1996 4 A_1996).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1996_0 : (X_1996.drop 0).all (fun c => !goN Q M_1996 PA_1996 Tg_1996 Tn_1996 LIM_1996 GD_1996 4 c.1 c.2) = true :=
  allF Q M_1996 PA_1996 Tg_1996 Tn_1996 LIM_1996 GD_1996 4 (by decide +kernel)
theorem s_1996 : (startsN Q PA_1996 LIM_1996 GD_1996 4 A_1996).all (fun l => !goN Q M_1996 PA_1996 Tg_1996 Tn_1996 LIM_1996 GD_1996 4 l 0) = true :=
  starts_of Q M_1996 PA_1996 Tg_1996 Tn_1996 LIM_1996 GD_1996 4 A_1996 R_1996_0
theorem e1996 : LB FU GOAL cols M_1996 5 :=
  entry FU GOAL cols Q M_1996 PA_1996 Tg_1996 Tn_1996 LIM_1996 GD_1996 4 EL_1996 A_1996 trivial d_1996 n_1996 s_1996
def PA_1915 : ℕ := 0x60400000006004004406
def Tg_1915 : ℕ := 0x62c2020000602c02c42f
def Tn_1915 : ℕ := 0x60400000006004004406000000000000000000000000
def LIM_1915 : ℕ := 0
def GD_1915 : ℕ := 0
def EL_1915 : List (ℕ × ℕ) := []
def A_1915 : List Rec := [(0x40000000000400000400000240020000202c00002f, 0, 0), (0x2000000000000000040200002282000000402c02c42f, 0, 0), (0x400400000004000000000002c02c400, 0, 0), (0x40000000006000000000000062c20200006000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1915 : datOK FU GOAL cols Q M_1915 PA_1915 Tg_1915 Tn_1915 LIM_1915 GD_1915 4 EL_1915 A_1915 = true := by
  decide +kernel
theorem n_1915 : A_1915.Nodup := by
  decide +kernel
def X_1915 : List (List Rec × ℕ) := (startsN Q PA_1915 LIM_1915 GD_1915 4 A_1915).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1915_0 : (X_1915.drop 0).all (fun c => !goN Q M_1915 PA_1915 Tg_1915 Tn_1915 LIM_1915 GD_1915 4 c.1 c.2) = true :=
  allF Q M_1915 PA_1915 Tg_1915 Tn_1915 LIM_1915 GD_1915 4 (by decide +kernel)
theorem s_1915 : (startsN Q PA_1915 LIM_1915 GD_1915 4 A_1915).all (fun l => !goN Q M_1915 PA_1915 Tg_1915 Tn_1915 LIM_1915 GD_1915 4 l 0) = true :=
  starts_of Q M_1915 PA_1915 Tg_1915 Tn_1915 LIM_1915 GD_1915 4 A_1915 R_1915_0
theorem e1915 : LB FU GOAL cols M_1915 5 :=
  entry FU GOAL cols Q M_1915 PA_1915 Tg_1915 Tn_1915 LIM_1915 GD_1915 4 EL_1915 A_1915 trivial d_1915 n_1915 s_1915
def PA_2158 : ℕ := 0x62420301417035025426
def Tg_2158 : ℕ := 0x62c28381c1f03d02d42f
def Tn_2158 : ℕ := 0x62420301417035025426000000000000000000000000
def LIM_2158 : ℕ := 0x231
def GD_2158 : ℕ := 0x210
def EL_2158 : List (ℕ × ℕ) := [(M_1996, 5), (M_1915, 5)]
def A_2158 : List Rec := [(0x2400300410025000024000002408300c1202d00002f, 0, 0), (0x2202010140102002042200002282818140502c02c42f, 0, 0), (0x401025025000000040008181c1903d02d400, 0x1, 0), (0x60400000006004004406000062c2020000602c02c42f, 0, 0x20), (0x42020301016010000000000062c28381c1f011001000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2158 : datOK FU GOAL cols Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 6 EL_2158 A_2158 = true := by
  decide +kernel
theorem n_2158 : A_2158.Nodup := by
  decide +kernel
def X_2158 : List (List Rec × ℕ) := (startsN Q PA_2158 LIM_2158 GD_2158 6 A_2158).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2158_0 : (X_2158.drop 0).all (fun c => !goN Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 6 c.1 c.2) = true :=
  allF Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 6 (by decide +kernel)
theorem s_2158 : (startsN Q PA_2158 LIM_2158 GD_2158 6 A_2158).all (fun l => !goN Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 6 l 0) = true :=
  starts_of Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 6 A_2158 R_2158_0
theorem e2158 : LB FU GOAL cols M_2158 7 :=
  entry FU GOAL cols Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 6 EL_2158 A_2158 ⟨e1996, e1915, trivial⟩ d_2158 n_2158 s_2158
def PA_1909 : ℕ := 0x60000000004000004400
def Tg_1909 : ℕ := 0x6082000000400002c400
def Tn_1909 : ℕ := 0x60000000006000004402000000000000000000000000
def LIM_1909 : ℕ := 0
def GD_1909 : ℕ := 0
def EL_1909 : List (ℕ × ℕ) := []
def A_1909 : List Rec := [(0x2000000000000000040200002082000000400002c400, 0, 0), (0x400000004000000000000002c400, 0, 0), (0x40000000006000000000000060820000004000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1909 : datOK FU GOAL cols Q M_1909 PA_1909 Tg_1909 Tn_1909 LIM_1909 GD_1909 3 EL_1909 A_1909 = true := by
  decide +kernel
theorem n_1909 : A_1909.Nodup := by
  decide +kernel
def X_1909 : List (List Rec × ℕ) := (startsN Q PA_1909 LIM_1909 GD_1909 3 A_1909).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1909_0 : (X_1909.drop 0).all (fun c => !goN Q M_1909 PA_1909 Tg_1909 Tn_1909 LIM_1909 GD_1909 3 c.1 c.2) = true :=
  allF Q M_1909 PA_1909 Tg_1909 Tn_1909 LIM_1909 GD_1909 3 (by decide +kernel)
theorem s_1909 : (startsN Q PA_1909 LIM_1909 GD_1909 3 A_1909).all (fun l => !goN Q M_1909 PA_1909 Tg_1909 Tn_1909 LIM_1909 GD_1909 3 l 0) = true :=
  starts_of Q M_1909 PA_1909 Tg_1909 Tn_1909 LIM_1909 GD_1909 3 A_1909 R_1909_0
theorem e1909 : LB FU GOAL cols M_1909 4 :=
  entry FU GOAL cols Q M_1909 PA_1909 Tg_1909 Tn_1909 LIM_1909 GD_1909 3 EL_1909 A_1909 trivial d_1909 n_1909 s_1909
def PA_1916 : ℕ := 0x80016c440000006184114517
def Tg_1916 : ℕ := 0x80016eee22200061acb3cf3f
def Tn_1916 : ℕ := 0x80016c440000006184114517000000000000000000000000
def LIM_1916 : ℕ := 0x12
def GD_1916 : ℕ := 0x10
def EL_1916 : List (ℕ × ℕ) := [(M_1909, 4)]
def A_1916 : List Rec := [(0x60400000006004004406000062c2020000602c02c42f, 0, 0x1), (0x1004400000000041100050001026402200020acb1002f, 0x1, 0), (0x124000000000000010413000126aa200000412cb3cf3f, 0, 0), (0x80000000000000000410410080004800000000002cb3cf10, 0, 0), (0x4800000000618000000080016eee2220006180000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1916 : datOK FU GOAL cols Q M_1916 PA_1916 Tg_1916 Tn_1916 LIM_1916 GD_1916 6 EL_1916 A_1916 = true := by
  decide +kernel
theorem n_1916 : A_1916.Nodup := by
  decide +kernel
def X_1916 : List (List Rec × ℕ) := (startsN Q PA_1916 LIM_1916 GD_1916 6 A_1916).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1916_0 : (X_1916.drop 0).all (fun c => !goN Q M_1916 PA_1916 Tg_1916 Tn_1916 LIM_1916 GD_1916 6 c.1 c.2) = true :=
  allF Q M_1916 PA_1916 Tg_1916 Tn_1916 LIM_1916 GD_1916 6 (by decide +kernel)
theorem s_1916 : (startsN Q PA_1916 LIM_1916 GD_1916 6 A_1916).all (fun l => !goN Q M_1916 PA_1916 Tg_1916 Tn_1916 LIM_1916 GD_1916 6 l 0) = true :=
  starts_of Q M_1916 PA_1916 Tg_1916 Tn_1916 LIM_1916 GD_1916 6 A_1916 R_1916_0
theorem e1916 : LB FU GOAL cols M_1916 7 :=
  entry FU GOAL cols Q M_1916 PA_1916 Tg_1916 Tn_1916 LIM_1916 GD_1916 6 EL_1916 A_1916 ⟨e1909, trivial⟩ d_1916 n_1916 s_1916
def PA_1997 : ℕ := 0x126662220006180000027
def Tg_1997 : ℕ := 0x126ee222000618000002f
def Tn_1997 : ℕ := 0x16e662331116590410437000000000000000000000000
def LIM_1997 : ℕ := 0x10
def GD_1997 : ℕ := 0x10
def EL_1997 : List (ℕ × ℕ) := [(M_1996, 5)]
def A_1997 : List Rec := [(0x62420301016010000426000022c2020000600000002f, 0, 0x1), (0x10264033001040001002500010264022000208000002f, 0, 0), (0x126222111100000010433000126aa200000410000002f, 0, 0), (0x16c440000006180010417000126ee222000618000002f, 0, 0), (0x4a222331116590400000000126ee2220006180000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1997 : datOK FU GOAL cols Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 5 EL_1997 A_1997 = true := by
  decide +kernel
theorem n_1997 : A_1997.Nodup := by
  decide +kernel
def X_1997 : List (List Rec × ℕ) := (startsN Q PA_1997 LIM_1997 GD_1997 5 A_1997).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1997_0 : (X_1997.drop 0).all (fun c => !goN Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1997 : (startsN Q PA_1997 LIM_1997 GD_1997 5 A_1997).all (fun l => !goN Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 5 l 0) = true :=
  starts_of Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 5 A_1997 R_1997_0
theorem e1997 : LB FU GOAL cols M_1997 6 :=
  entry FU GOAL cols Q M_1997 PA_1997 Tg_1997 Tn_1997 LIM_1997 GD_1997 5 EL_1997 A_1997 ⟨e1996, trivial⟩ d_1997 n_1997 s_1997
def PA_2147 : ℕ := 0x102200110440020810021
def Tg_2147 : ℕ := 0x10220891044002cb1002f
def Tn_2147 : ℕ := 0x102200110440020810021000000000000000000000000
def LIM_2147 : ℕ := 0
def GD_2147 : ℕ := 0
def EL_2147 : List (ℕ × ℕ) := []
def A_2147 : List Rec := [(0x200010040002000002000000200810040002c00002f, 0, 0), (0x44002080000000000000891044002cb10000, 0, 0), (0x10000000000000001000100010220000000002cb1002f, 0, 0), (0x2200110000000000000000102208910440000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2147 : datOK FU GOAL cols Q M_2147 PA_2147 Tg_2147 Tn_2147 LIM_2147 GD_2147 4 EL_2147 A_2147 = true := by
  decide +kernel
theorem n_2147 : A_2147.Nodup := by
  decide +kernel
def X_2147 : List (List Rec × ℕ) := (startsN Q PA_2147 LIM_2147 GD_2147 4 A_2147).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2147_0 : (X_2147.drop 0).all (fun c => !goN Q M_2147 PA_2147 Tg_2147 Tn_2147 LIM_2147 GD_2147 4 c.1 c.2) = true :=
  allF Q M_2147 PA_2147 Tg_2147 Tn_2147 LIM_2147 GD_2147 4 (by decide +kernel)
theorem s_2147 : (startsN Q PA_2147 LIM_2147 GD_2147 4 A_2147).all (fun l => !goN Q M_2147 PA_2147 Tg_2147 Tn_2147 LIM_2147 GD_2147 4 l 0) = true :=
  starts_of Q M_2147 PA_2147 Tg_2147 Tn_2147 LIM_2147 GD_2147 4 A_2147 R_2147_0
theorem e2147 : LB FU GOAL cols M_2147 5 :=
  entry FU GOAL cols Q M_2147 PA_2147 Tg_2147 Tn_2147 LIM_2147 GD_2147 4 EL_2147 A_2147 trivial d_2147 n_2147 s_2147
def PA_2142 : ℕ := 0x4002000100040000810
def Tg_2142 : ℕ := 0x4082008100140000b10
def Tn_2142 : ℕ := 0x4002000100040000810000000000000000000000000
def LIM_2142 : ℕ := 0
def GD_2142 : ℕ := 0
def EL_2142 : List (ℕ × ℕ) := []
def A_2142 : List Rec := [(0x40000800000000000008100040000b10, 0, 0), (0x4000000000000000010000004082000000100000b10, 0, 0), (0x2000100000000000000004082008100140000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2142 : datOK FU GOAL cols Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 EL_2142 A_2142 = true := by
  decide +kernel
theorem n_2142 : A_2142.Nodup := by
  decide +kernel
def X_2142 : List (List Rec × ℕ) := (startsN Q PA_2142 LIM_2142 GD_2142 3 A_2142).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2142_0 : (X_2142.drop 0).all (fun c => !goN Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 c.1 c.2) = true :=
  allF Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 (by decide +kernel)
theorem s_2142 : (startsN Q PA_2142 LIM_2142 GD_2142 3 A_2142).all (fun l => !goN Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 l 0) = true :=
  starts_of Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 A_2142 R_2142_0
theorem e2142 : LB FU GOAL cols M_2142 4 :=
  entry FU GOAL cols Q M_2142 PA_2142 Tg_2142 Tn_2142 LIM_2142 GD_2142 3 EL_2142 A_2142 trivial d_2142 n_2142 s_2142
def PA_2159 : ℕ := 0x80016e6623315575f5d75d77
def Tg_2159 : ℕ := 0x80016eeeabb9ddf7fdf7df7f
def Tn_2159 : ℕ := 0x80016e6623315575f5d75d77000000000000000000000000
def LIM_2159 : ℕ := 0x149ca31
def GD_2159 : ℕ := 0x1084210
def EL_2159 : List (ℕ × ℕ) := [(M_2158, 7), (M_1916, 7), (M_1997, 6), (M_2147, 5), (M_2142, 4)]
def A_2159 : List Rec := [(0x62420301417035025426000062c28381c1f03d02d42f, 0x100000, 0x1), (0x102640330450425950025000102648b30cd24adb5002f, 0x100000, 0x8000), (0x126222111541060830c33000126aaa99954516cb3cf3f, 0, 0x108000), (0x800000000000441065965940800048008999dd967df7df50, 0x400, 0), (0x80016c44000000618411451780016eee22200061acb3cf3f, 0, 0x20), (0x4a22233111659040000080016eeeabb9ddf7d1441040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2159 : datOK FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 EL_2159 A_2159 = true := by
  decide +kernel
theorem n_2159 : A_2159.Nodup := by
  decide +kernel
def X_2159 : List (List Rec × ℕ) := (startsN Q PA_2159 LIM_2159 GD_2159 8 A_2159).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2159_0 : (X_2159.drop 0).all (fun c => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 c.1 c.2) = true :=
  allF Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 (by decide +kernel)
theorem s_2159 : (startsN Q PA_2159 LIM_2159 GD_2159 8 A_2159).all (fun l => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 l 0) = true :=
  starts_of Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 A_2159 R_2159_0
theorem e2159 : LB FU GOAL cols M_2159 9 :=
  entry FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 8 EL_2159 A_2159 ⟨e2158, e1916, e1997, e2147, e2142, trivial⟩ d_2159 n_2159 s_2159
def PA_2088 : ℕ := 0x42000000008000040000a00
def Tg_2088 : ℕ := 0x42000100008100040000b10
def Tn_2088 : ℕ := 0x42000000008000040000a00000000000000000000000000
def LIM_2088 : ℕ := 0
def GD_2088 : ℕ := 0
def EL_2088 : List (ℕ × ℕ) := []
def A_2088 : List Rec := [(0x40000800000000000008100040000b10, 0, 0), (0x40000000000000000000200042000100000000000000b10, 0, 0), (0x2000000008000000000000042000100008100040000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2088 : datOK FU GOAL cols Q M_2088 PA_2088 Tg_2088 Tn_2088 LIM_2088 GD_2088 3 EL_2088 A_2088 = true := by
  decide +kernel
theorem n_2088 : A_2088.Nodup := by
  decide +kernel
def X_2088 : List (List Rec × ℕ) := (startsN Q PA_2088 LIM_2088 GD_2088 3 A_2088).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2088_0 : (X_2088.drop 0).all (fun c => !goN Q M_2088 PA_2088 Tg_2088 Tn_2088 LIM_2088 GD_2088 3 c.1 c.2) = true :=
  allF Q M_2088 PA_2088 Tg_2088 Tn_2088 LIM_2088 GD_2088 3 (by decide +kernel)
theorem s_2088 : (startsN Q PA_2088 LIM_2088 GD_2088 3 A_2088).all (fun l => !goN Q M_2088 PA_2088 Tg_2088 Tn_2088 LIM_2088 GD_2088 3 l 0) = true :=
  starts_of Q M_2088 PA_2088 Tg_2088 Tn_2088 LIM_2088 GD_2088 3 A_2088 R_2088_0
theorem e2088 : LB FU GOAL cols M_2088 4 :=
  entry FU GOAL cols Q M_2088 PA_2088 Tg_2088 Tn_2088 LIM_2088 GD_2088 3 EL_2088 A_2088 trivial d_2088 n_2088 s_2088
def PA_1926 : ℕ := 0x40004180000000000000210
def Tg_1926 : ℕ := 0x42004182000000100000b10
def Tn_1926 : ℕ := 0x40004180000000000080210000000000000000000000000
def LIM_1926 : ℕ := 0
def GD_1926 : ℕ := 0
def EL_1926 : List (ℕ × ℕ) := []
def A_1926 : List Rec := [(0x4000000000000000010000004082000000100000b10, 0, 0), (0x40000000000000000000200042000100000000000000b10, 0, 0), (0x180000000000080000042004182000000100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1926 : datOK FU GOAL cols Q M_1926 PA_1926 Tg_1926 Tn_1926 LIM_1926 GD_1926 3 EL_1926 A_1926 = true := by
  decide +kernel
theorem n_1926 : A_1926.Nodup := by
  decide +kernel
def X_1926 : List (List Rec × ℕ) := (startsN Q PA_1926 LIM_1926 GD_1926 3 A_1926).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1926_0 : (X_1926.drop 0).all (fun c => !goN Q M_1926 PA_1926 Tg_1926 Tn_1926 LIM_1926 GD_1926 3 c.1 c.2) = true :=
  allF Q M_1926 PA_1926 Tg_1926 Tn_1926 LIM_1926 GD_1926 3 (by decide +kernel)
theorem s_1926 : (startsN Q PA_1926 LIM_1926 GD_1926 3 A_1926).all (fun l => !goN Q M_1926 PA_1926 Tg_1926 Tn_1926 LIM_1926 GD_1926 3 l 0) = true :=
  starts_of Q M_1926 PA_1926 Tg_1926 Tn_1926 LIM_1926 GD_1926 3 A_1926 R_1926_0
theorem e1926 : LB FU GOAL cols M_1926 4 :=
  entry FU GOAL cols Q M_1926 PA_1926 Tg_1926 Tn_1926 LIM_1926 GD_1926 3 EL_1926 A_1926 trivial d_1926 n_1926 s_1926
def PA_1440 : ℕ := 0x2000182008100000000000
def Tg_1440 : ℕ := 0x42004182008100140000000
def Tn_1440 : ℕ := 0x2000182008100000080000000000000000000000000000
def LIM_1440 : ℕ := 0
def GD_1440 : ℕ := 0
def EL_1440 : List (ℕ × ℕ) := []
def A_1440 : List Rec := [(0x2000100000000000000004082008100140000000, 0, 0), (0x2000000008000000000000042000100008100040000000, 0, 0), (0x180000000000080000042004182000000100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1440 : datOK FU GOAL cols Q M_1440 PA_1440 Tg_1440 Tn_1440 LIM_1440 GD_1440 3 EL_1440 A_1440 = true := by
  decide +kernel
theorem n_1440 : A_1440.Nodup := by
  decide +kernel
def X_1440 : List (List Rec × ℕ) := (startsN Q PA_1440 LIM_1440 GD_1440 3 A_1440).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1440_0 : (X_1440.drop 0).all (fun c => !goN Q M_1440 PA_1440 Tg_1440 Tn_1440 LIM_1440 GD_1440 3 c.1 c.2) = true :=
  allF Q M_1440 PA_1440 Tg_1440 Tn_1440 LIM_1440 GD_1440 3 (by decide +kernel)
theorem s_1440 : (startsN Q PA_1440 LIM_1440 GD_1440 3 A_1440).all (fun l => !goN Q M_1440 PA_1440 Tg_1440 Tn_1440 LIM_1440 GD_1440 3 l 0) = true :=
  starts_of Q M_1440 PA_1440 Tg_1440 Tn_1440 LIM_1440 GD_1440 3 A_1440 R_1440_0
theorem e1440 : LB FU GOAL cols M_1440 4 :=
  entry FU GOAL cols Q M_1440 PA_1440 Tg_1440 Tn_1440 LIM_1440 GD_1440 3 EL_1440 A_1440 trivial d_1440 n_1440 s_1440
def PA_2169 : ℕ := 0x42004182008100040000a10
def Tg_2169 : ℕ := 0x42004182008100140000b10
def Tn_2169 : ℕ := 0x42004182008100040080a10000000000000000000000000
def LIM_2169 : ℕ := 0x94a52
def GD_2169 : ℕ := 0x84210
def EL_2169 : List (ℕ × ℕ) := [(M_2142, 4), (M_2088, 4), (M_1926, 4), (M_1440, 4)]
def A_2169 : List Rec := [(0x4002000100040000810000004082008100140000b10, 0, 0x1), (0x42000000008000040000a00042000100008100040000b10, 0, 0x20), (0x40004180000000000080210042004182000000100000b10, 0, 0x400), (0x2000182008100000080000042004182008100140000000, 0, 0x8000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2169 : datOK FU GOAL cols Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 6 EL_2169 A_2169 = true := by
  decide +kernel
theorem n_2169 : A_2169.Nodup := by
  decide +kernel
def X_2169 : List (List Rec × ℕ) := (startsN Q PA_2169 LIM_2169 GD_2169 6 A_2169).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2169_0 : (X_2169.drop 0).all (fun c => !goN Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 6 c.1 c.2) = true :=
  allF Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 6 (by decide +kernel)
theorem s_2169 : (startsN Q PA_2169 LIM_2169 GD_2169 6 A_2169).all (fun l => !goN Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 6 l 0) = true :=
  starts_of Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 6 A_2169 R_2169_0
theorem e2169 : LB FU GOAL cols M_2169 7 :=
  entry FU GOAL cols Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 6 EL_2169 A_2169 ⟨e2142, e2088, e1926, e1440, trivial⟩ d_2169 n_2169 s_2169
def PA_2175 : ℕ := 0x262104382c18340040a90a10
def Tg_2175 : ℕ := 0x262104382c18340140b90b10
def Tn_2175 : ℕ := 0x262104382c18340040a90a11000000000000000000000000
def LIM_2175 : ℕ := 0x10
def GD_2175 : ℕ := 0x10
def EL_2175 : List (ℕ × ℕ) := [(M_2169, 7)]
def A_2175 : List Rec := [(0x220100200c10240000a10001220100200c10240000b90000, 0x1, 0), (0x104202010140040810811000104282818140140b10b10, 0, 0), (0x262000000808040040a00a00262000100818140040b10b10, 0, 0), (0x240104180400000000290211262104382400200100b90b10, 0, 0), (0x22000382818300000080000262104382c18340140080000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2175 : datOK FU GOAL cols Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 7 EL_2175 A_2175 = true := by
  decide +kernel
theorem n_2175 : A_2175.Nodup := by
  decide +kernel
def X_2175 : List (List Rec × ℕ) := (startsN Q PA_2175 LIM_2175 GD_2175 7 A_2175).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2175_0 : (X_2175.drop 0).all (fun c => !goN Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2175 : (startsN Q PA_2175 LIM_2175 GD_2175 7 A_2175).all (fun l => !goN Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 7 l 0) = true :=
  starts_of Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 7 A_2175 R_2175_0
theorem e2175 : LB FU GOAL cols M_2175 8 :=
  entry FU GOAL cols Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 7 EL_2175 A_2175 ⟨e2169, trivial⟩ d_2175 n_2175 s_2175
def PA_2184 : ℕ := 0xa6671c3c3c3c3c0fc0fd0bd0
def Tg_2184 : ℕ := 0xa6671c3c3c3c3c0fc0fd0bd0
def Tn_2184 : ℕ := 0xa6671c3c3c3c3c0fc0fd0bd1000000000000000000000000
def LIM_2184 : ℕ := 0x10
def GD_2184 : ℕ := 0x10
def EL_2184 : List (ℕ × ℕ) := [(M_2175, 8)]
def A_2184 : List Rec := [(0x224300240c342c0c00b50001224300240c342c0c80bd0080, 0, 0), (0x262104382c18340040a90a11262104382c18340140b90b10, 0, 0x1), (0x80010c2420301405c0d5095180010c2c28381c07c0f50b50, 0, 0), (0xa666100008080c0240b40b40a666181018181c0640f50b50, 0, 0), (0xa4450c1c1404000180390391a6671c3c3424200980b90b90, 0, 0), (0x22218383838380f80480080a6671c3c3c3c3c0fc04c00c0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2184 : datOK FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 EL_2184 A_2184 = true := by
  decide +kernel
theorem n_2184 : A_2184.Nodup := by
  decide +kernel
def X_2184 : List (List Rec × ℕ) := (startsN Q PA_2184 LIM_2184 GD_2184 8 A_2184).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2184_0 : (X_2184.drop 0).all (fun c => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 c.1 c.2) = true := by
  decide +kernel
theorem s_2184 : (startsN Q PA_2184 LIM_2184 GD_2184 8 A_2184).all (fun l => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 l 0) = true :=
  starts_of Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 A_2184 R_2184_0
theorem e2184 : LB FU GOAL cols M_2184 9 :=
  entry FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 8 EL_2184 A_2184 ⟨e2175, trivial⟩ d_2184 n_2184 s_2184
def PA_2092 : ℕ := 0x480000008000400028000000
def Tg_2092 : ℕ := 0x48000000810040002c000000
def Tn_2092 : ℕ := 0x480000008000400028000000000000000000000000000000
def LIM_2092 : ℕ := 0
def GD_2092 : ℕ := 0
def EL_2092 : List (ℕ × ℕ) := []
def A_2092 : List Rec := [(0x40002000000000000000810040002c000000, 0, 0), (0x40000000000000000800000048000000000000002c000000, 0, 0), (0x80000008000000000000000480000008100400000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2092 : datOK FU GOAL cols Q M_2092 PA_2092 Tg_2092 Tn_2092 LIM_2092 GD_2092 3 EL_2092 A_2092 = true := by
  decide +kernel
theorem n_2092 : A_2092.Nodup := by
  decide +kernel
def X_2092 : List (List Rec × ℕ) := (startsN Q PA_2092 LIM_2092 GD_2092 3 A_2092).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2092_0 : (X_2092.drop 0).all (fun c => !goN Q M_2092 PA_2092 Tg_2092 Tn_2092 LIM_2092 GD_2092 3 c.1 c.2) = true :=
  allF Q M_2092 PA_2092 Tg_2092 Tn_2092 LIM_2092 GD_2092 3 (by decide +kernel)
theorem s_2092 : (startsN Q PA_2092 LIM_2092 GD_2092 3 A_2092).all (fun l => !goN Q M_2092 PA_2092 Tg_2092 Tn_2092 LIM_2092 GD_2092 3 l 0) = true :=
  starts_of Q M_2092 PA_2092 Tg_2092 Tn_2092 LIM_2092 GD_2092 3 A_2092 R_2092_0
theorem e2092 : LB FU GOAL cols M_2092 4 :=
  entry FU GOAL cols Q M_2092 PA_2092 Tg_2092 Tn_2092 LIM_2092 GD_2092 3 EL_2092 A_2092 trivial d_2092 n_2092 s_2092
def PA_2174 : ℕ := 0x6a010220cd12640028a10029
def Tg_2174 : ℕ := 0x6a010220cd1264002eb9002f
def Tn_2174 : ℕ := 0x6a010220cd12640028a10029000000000000000000000000
def LIM_2174 : ℕ := 0x251
def GD_2174 : ℕ := 0x210
def EL_2174 : List (ℕ × ℕ) := [(M_2147, 5), (M_2092, 4)]
def A_2174 : List Rec := [(0x48000200c10240002800002848000200c10240002e00002f, 0, 0x20), (0x10220011044002081002100010220891044002cb1002f, 0, 0x1), (0x6a0000008800440028a000006a000000891044002cb10000, 0, 0x20), (0x6001000044000000082100096a010220440220002eb9002f, 0, 0), (0xa00022089122000000000006a010220cd12640002080000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2174 : datOK FU GOAL cols Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 6 EL_2174 A_2174 = true := by
  decide +kernel
theorem n_2174 : A_2174.Nodup := by
  decide +kernel
def X_2174 : List (List Rec × ℕ) := (startsN Q PA_2174 LIM_2174 GD_2174 6 A_2174).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2174_0 : (X_2174.drop 0).all (fun c => !goN Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 6 c.1 c.2) = true :=
  allF Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 6 (by decide +kernel)
theorem s_2174 : (startsN Q PA_2174 LIM_2174 GD_2174 6 A_2174).all (fun l => !goN Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 6 l 0) = true :=
  starts_of Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 6 A_2174 R_2174_0
theorem e2174 : LB FU GOAL cols M_2174 7 :=
  entry FU GOAL cols Q M_2174 PA_2174 Tg_2174 Tn_2174 LIM_2174 GD_2174 6 EL_2174 A_2174 ⟨e2147, e2092, trivial⟩ d_2174 n_2174 s_2174
def PA_2183 : ℕ := 0x6b4b0264cf76ef0c2db5002d
def Tg_2183 : ℕ := 0x6b4b0264cf76ef2cafbd20af
def Tn_2183 : ℕ := 0x6b4b0264cf76ef0c2db5002d000000000000000000000000
def LIM_2183 : ℕ := 0x10
def GD_2183 : ℕ := 0x10
def EL_2183 : List (ℕ × ℕ) := [(M_2174, 7)]
def A_2183 : List Rec := [(0x49080240c342c3002d00002c49080240c342c3202f00202f, 0, 0), (0x6a010220cd12640028a100296a010220cd1264002eb9002f, 0, 0x1), (0x102640330450425950025000102648b30cd24adb5002f, 0, 0), (0x6b4a00008800cc002db400006b4a00008910cd042db50000, 0, 0), (0x61410044444400000c31000d6b4b026446662228aeb920af, 0, 0), (0xa0a02208b32ab0c000000006b4b0264cf76ef2c830c2080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2183 : datOK FU GOAL cols Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 7 EL_2183 A_2183 = true := by
  decide +kernel
theorem n_2183 : A_2183.Nodup := by
  decide +kernel
def X_2183 : List (List Rec × ℕ) := (startsN Q PA_2183 LIM_2183 GD_2183 7 A_2183).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2183_0 : (X_2183.drop 0).all (fun c => !goN Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2183 : (startsN Q PA_2183 LIM_2183 GD_2183 7 A_2183).all (fun l => !goN Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 7 l 0) = true :=
  starts_of Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 7 A_2183 R_2183_0
theorem e2183 : LB FU GOAL cols M_2183 8 :=
  entry FU GOAL cols Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 7 EL_2183 A_2183 ⟨e2174, trivial⟩ d_2183 n_2183 s_2183
def PA_2179 : ℕ := 0x1090e183008100d01002d400
def Tg_2179 : ℕ := 0x1090e183008100d01002d400
def Tn_2179 : ℕ := 0x1090e183008100f01202f402000000000000000000000000
def LIM_2179 : ℕ := 0x10
def GD_2179 : ℕ := 0x10
def EL_2179 : List (ℕ × ℕ) := [(M_2170, 7)]
def A_2179 : List Rec := [(0x10802182008100100202840210802182008100500002c400, 0, 0x1), (0x6002000100701002540200006082008100d01002d400, 0, 0), (0x10908000008000900002d0001090c101008100901002d400, 0, 0), (0x10106181000000600200e4021090e183000000400002c400, 0, 0), (0x80c183008100e0120020001090e183008100d010001000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2179 : datOK FU GOAL cols Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 7 EL_2179 A_2179 = true := by
  decide +kernel
theorem n_2179 : A_2179.Nodup := by
  decide +kernel
def X_2179 : List (List Rec × ℕ) := (startsN Q PA_2179 LIM_2179 GD_2179 7 A_2179).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2179_0 : (X_2179.drop 0).all (fun c => !goN Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2179 : (startsN Q PA_2179 LIM_2179 GD_2179 7 A_2179).all (fun l => !goN Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 7 l 0) = true :=
  starts_of Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 7 A_2179 R_2179_0
theorem e2179 : LB FU GOAL cols M_2179 8 :=
  entry FU GOAL cols Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 7 EL_2179 A_2179 ⟨e2170, trivial⟩ d_2179 n_2179 s_2179
def PA_2024 : ℕ := 0x126ee66662269820820af
def Tg_2024 : ℕ := 0x126ee66662269820820af
def Tn_2024 : ℕ := 0x16fff7777336d924924bf000000000000000000000000
def LIM_2024 : ℕ := 0
def GD_2024 : ℕ := 0
def EL_2024 : List (ℕ × ℕ) := []
def A_2024 : List Rec := [(0x63c3434303601200242e000022c2424202600200202f, 0, 0), (0x102644776230c0001002d0001026446662228820820af, 0, 0), (0x127ba651330000209043b000126aa640220410208002f, 0, 0), (0x16e662331116590410437000126ee222000618000002f, 0, 0), (0x16ddd544400618209249f000126ee66662269820820af, 0, 0), (0x4bbb3333336d92482080000126ee6666226982082080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2024 : datOK FU GOAL cols Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 6 EL_2024 A_2024 = true := by
  decide +kernel
theorem n_2024 : A_2024.Nodup := by
  decide +kernel
def X_2024 : List (List Rec × ℕ) := (startsN Q PA_2024 LIM_2024 GD_2024 6 A_2024).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2024_0 : (X_2024.drop 0).all (fun c => !goN Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 6 c.1 c.2) = true :=
  allF Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 6 (by decide +kernel)
theorem s_2024 : (startsN Q PA_2024 LIM_2024 GD_2024 6 A_2024).all (fun l => !goN Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 6 l 0) = true :=
  starts_of Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 6 A_2024 R_2024_0
theorem e2024 : LB FU GOAL cols M_2024 7 :=
  entry FU GOAL cols Q M_2024 PA_2024 Tg_2024 Tn_2024 LIM_2024 GD_2024 6 EL_2024 A_2024 trivial d_2024 n_2024 s_2024
def PA_1934 : ℕ := 0x74012598440000000a29861b
def Tg_1934 : ℕ := 0x7ea127ba640220412ebbcf3f
def Tn_1934 : ℕ := 0x74012598440000000a29861b000000000000000000000000
def LIM_1934 : ℕ := 0x12
def GD_1934 : ℕ := 0x10
def EL_1934 : List (ℕ × ℕ) := [(M_1927, 4)]
def A_1934 : List Rec := [(0x50002180400000000a00840a58802382400200402e02c42f, 0, 0x1), (0x6001000044000000082100096a010220440220002eb9002f, 0x1, 0), (0x124000000000000010413000126aa200000412cb3cf3f, 0, 0), (0x7400000000000000082082007ea00110000000002cb3cf10, 0, 0), (0x19800000000020800007ea127ba6402204102080000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1934 : datOK FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 6 EL_1934 A_1934 = true := by
  decide +kernel
theorem n_1934 : A_1934.Nodup := by
  decide +kernel
def X_1934 : List (List Rec × ℕ) := (startsN Q PA_1934 LIM_1934 GD_1934 6 A_1934).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1934_0 : (X_1934.drop 0).all (fun c => !goN Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 6 c.1 c.2) = true :=
  allF Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 6 (by decide +kernel)
theorem s_1934 : (startsN Q PA_1934 LIM_1934 GD_1934 6 A_1934).all (fun l => !goN Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 6 l 0) = true :=
  starts_of Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 6 A_1934 R_1934_0
theorem e1934 : LB FU GOAL cols M_1934 7 :=
  entry FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 6 EL_1934 A_1934 ⟨e1927, trivial⟩ d_1934 n_1934 s_1934
def PA_1455 : ℕ := 0x22218383838380f80480080
def Tg_1455 : ℕ := 0xa6671c3c3c3c3c0fc04c00c0
def Tn_1455 : ℕ := 0x22218383838380f80480080000000000000000000000000
def LIM_1455 : ℕ := 0
def GD_1455 : ℕ := 0
def EL_1455 : List (ℕ × ℕ) := []
def A_1455 : List Rec := [(0x20200200830280c00000000224300240c342c0c800c0080, 0, 0), (0x22000382818300000080000262104382c18340140080000, 0, 0), (0x820203010058040000080010c2c28381c07c0440040, 0, 0), (0x22210000808080200000000a666181018181c0640440040, 0, 0), (0x8181000000180080080a6671c3c3424200980080080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1455 : datOK FU GOAL cols Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 5 EL_1455 A_1455 = true := by
  decide +kernel
theorem n_1455 : A_1455.Nodup := by
  decide +kernel
def X_1455 : List (List Rec × ℕ) := (startsN Q PA_1455 LIM_1455 GD_1455 5 A_1455).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1455_0 : (X_1455.drop 0).all (fun c => !goN Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 5 c.1 c.2) = true :=
  allF Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 5 (by decide +kernel)
theorem s_1455 : (startsN Q PA_1455 LIM_1455 GD_1455 5 A_1455).all (fun l => !goN Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 5 l 0) = true :=
  starts_of Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 5 A_1455 R_1455_0
theorem e1455 : LB FU GOAL cols M_1455 6 :=
  entry FU GOAL cols Q M_1455 PA_1455 Tg_1455 Tn_1455 LIM_1455 GD_1455 5 EL_1455 A_1455 trivial d_1455 n_1455 s_1455
def PA_top : ℕ := 0xffffffffffffffffffffffff
def Tg_top : ℕ := 0xffffffffffffffffffffffff
def Tn_top : ℕ := 0xffffffffffffffffffffffff000000000000000000000000
def LIM_top : ℕ := 0xa4e7294631
def GD_top : ℕ := 0x8421084210
def EL_top : List (ℕ × ℕ) := [(M_2177, 9), (M_2159, 9), (M_2184, 9), (M_2183, 8), (M_2179, 8), (M_2024, 7), (M_1934, 7), (M_1455, 6)]
def A_top : List Rec := [(0x5998e3c3c3c3c3f03f02f42e5998e3c3c3c3c3f03f02f42f, 0x800000400, 0x100000), (0x6b4b0264cf76ef0c2db5002d6b4b0264cf76ef2cafbd20af, 0x100000, 0x8000), (0x7ea127baed9b74106aab8e3b7ea127baed9b74516ebbcf3f, 0, 0x40000001), (0x80016e6623315575f5d75d7780016eeeabb9ddf7fdf7df7f, 0, 0x20), (0xfffe90008888cc926db6db40fffed9119999dd967df7df50, 0x2000000, 0), (0xf5556ddd544400618e39e79fffffffff76662269aebbefbf, 0, 0x40000000), (0xaaadbbbbbbbbbef92482080ffffffffffffffffd34c30c0, 0, 0x800000000)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_top : datOK FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top = true := by
  decide +kernel
theorem n_top : A_top.Nodup := by
  decide +kernel
def X_top : List (List Rec × ℕ) := (startsN Q PA_top LIM_top GD_top 10 A_top).map (fun l => (l, 0))
def X_top_s0 : List (List Rec × ℕ) := kidsN Q FU PA_top LIM_top GD_top 9 (X_top.getD 0 ([], 0)).1 (X_top.getD 0 ([], 0)).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_top_s0_7 : (X_top_s0.drop 11).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_6 : ((X_top_s0.drop 10).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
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
theorem C_top_s0_3 : ((X_top_s0.drop 5).take 3).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_3 : (X_top_s0.drop 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 5 3 C_top_s0_3 R_top_s0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_2 : ((X_top_s0.drop 4).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_2 : (X_top_s0.drop 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 4 1 C_top_s0_2 R_top_s0_3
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
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e2177, e2159, e2184, e2183, e2179, e2024, e1934, e1455, trivial⟩ d_top n_top s_top
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [13, 6]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 12]⟩], 17⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem upper : HasCircuitSize 7 target 11 :=
  ⟨wit, by simp [FanInTwo, wit], by decide, by decide +kernel⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem samp : ∀ k < Q2, target (pt cols k) = Nat.testBit GOAL k := by
  decide +kernel
theorem lower (s : ℕ) (h : HasCircuitSize 7 target s) : 11 ≤ s :=
  lowerVal7_mono FU GOAL Q2 11 cols target (fu_bits Q2) rfl samp (by decide +kernel) (by decide +kernel) etop s h
end PEqualNP.Outside.V_meta_110891__k11
theorem PEqualNP.Outside.V_meta_110891__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032763879288354736557139165184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282302032763879288354736557139165184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110891__k11.upper, PEqualNP.Outside.V_meta_110891__k11.lower⟩
