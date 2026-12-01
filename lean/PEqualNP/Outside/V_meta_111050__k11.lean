import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_111050__k11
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
def M_2116 : ℕ := 0x1000102080001220000000001000100080001000004000
def M_2122 : ℕ := 0x4101030a080001220801400041010108080001600005000
def M_2008 : ℕ := 0x1000002000005220080100000000002000014020084001
def M_2014 : ℕ := 0x41000202000005220081500000000202010014620085701
def M_718 : ℕ := 0x802010108080005220a81500002000008090011620e81701
def M_2170 : ℕ := 0x803000102080005220280100803000102080015020084001
def M_2176 : ℕ := 0x84301030a080005220a8150084301030a090015620e85701
def M_727 : ℕ := 0x8228909094950956a5e83f000020808084910916a1e81f01
def M_2017 : ℕ := 0x11000402001035220082900010000002000034020086081
def M_2107 : ℕ := 0x10000400004020080000800010000400004000080000880
def M_2161 : ℕ := 0x10800c00005030080002800010800c00005020080002880
def M_2179 : ℕ := 0x813800d020850352a0282900813800d020850350a0086881
def M_2131 : ℕ := 0x45105070b0a40a16a1801c00451050509084081681005880
def M_2023 : ℕ := 0x451040602431035625083f00410000202030034624087781
def M_2158 : ℕ := 0x822880800411014004682300822880a02431034024e82701
def M_1699 : ℕ := 0xc738d0f0b0a40a4084e83700861850703024024004e02700
def M_2185 : ℕ := 0xc738d0f0b4b50b56a5e83f00c738d0f0b4b50b56a5e87f81
def M_2009 : ℕ := 0x122000620800d368084103000020002200014120084001
def M_1766 : ℕ := 0x20004008009268004001000020000000010020084001
def M_1928 : ℕ := 0x20004008009268004001002420004082011060084001
def M_2171 : ℕ := 0x90362011628a00d36828c103903620116282015160084001
def M_1772 : ℕ := 0x20004008009268004001000020000018418638085021
def M_557 : ℕ := 0x400000d36808152b00000000001041863808172f
def M_2015 : ℕ := 0x4922022620800d36808552b00002022221841c73808572f
def M_2169 : ℕ := 0x10062001420a00814800c003100620014202000140000000
def M_2013 : ℕ := 0x822002420800814800402b00002002020840811800002e
def M_2175 : ℕ := 0x108621034a0a00814802c02b108621034a0a40815803802e
def M_2123 : ℕ := 0x4923133aa8a00126882542804921111888a001658005020
def M_1934 : ℕ := 0x2000400800926800400100242000c89a419678085021
def M_719 : ℕ := 0x90241111c88200d368aa952b00240000c892419678eb972f
def M_2177 : ℕ := 0x94b63133ea8a00d368aad52b94b63133ea9a41d778ebd72f
def M_2184 : ℕ := 0x38c72f0f4b4af4a95a17c0ff38c72f0f4b4af4a95a17807e
def M_1727 : ℕ := 0x2000220000082016790448904900000000082006180050a0
def M_1970 : ℕ := 0x6d9266662228a21e79045cb84900000000082006180050a0
def M_2108 : ℕ := 0x210002440004320882000890210000440004100082000890
def M_2132 : ℕ := 0x6d927777bbaeba3efb865cb86d925555998e3836db0458b0
def M_728 : ℕ := 0x926d9999ddd75df7ffffbf7f00248888ccd34db6fbef9f3f
def M_2162 : ℕ := 0x210902cc00053708820028d0210902cc00051608820028d0
def M_2168 : ℕ := 0x6b49cecc1575ff2c97552ad46b49cecc1565be28871428d0
def M_1775 : ℕ := 0x200022004009259268004891010022000000010020084081
def M_1779 : ℕ := 0x200022004048648058044091080022000008608018000020
def M_1781 : ℕ := 0x2000220044596596790448914900220000186186380850a1
def M_2159 : ℕ := 0x926d8888445145c10479a347926daaaa6671c7c924fba74f
def M_566 : ℕ := 0x445145d77d1c3f7f00000000001041863808172f
def M_2181 : ℕ := 0x8c00d020940c0201017002c08c00d020948e0a01817802e
def cols : List ℕ := [0xc738d0f0b4b50b56a5e83f00c738d0f0b4b50b56a5e87f81, 0x4ec0dd229d70c82415d7162c4ec0dd229d78e8a61df7972e, 0x94b63133ea8a00d368aad52b94b63133ea9a41d778ebd72f, 0x926d8888445145c10479a347926daaaa6671c7c924fba74f, 0x926d99999986182082e38000b6ffddddddc71c30c3e78810, 0x2000220044596596790448916924aa88ccdb6db6fb0c58b1, 0x6d9266662228a20800004080ffdb7777332cb249041060c0]
def target (x : Fin 7 → Bool) : Bool :=
  (340282365574059696016961095189068300288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def PA_2116 : ℕ := 0x1000100080001000000000
def Tg_2116 : ℕ := 0x1000100080001000004000
def Tn_2116 : ℕ := 0x1000102080001220000000000000000000000000000000
def LIM_2116 : ℕ := 0
def GD_2116 : ℕ := 0
def EL_2116 : List (ℕ × ℕ) := []
def A_2116 : List Rec := [(0x100080000000000000001000100080001000000000, 0, 0), (0x1220000000000000000080001000004000, 0, 0), (0x1000002000000000000000001000100000000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2116 : datOK FU GOAL cols Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 EL_2116 A_2116 = true := by
  decide +kernel
theorem n_2116 : A_2116.Nodup := by
  decide +kernel
def X_2116 : List (List Rec × ℕ) := (startsN Q PA_2116 LIM_2116 GD_2116 3 A_2116).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2116_0 : (X_2116.drop 0).all (fun c => !goN Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 c.1 c.2) = true :=
  allF Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 (by decide +kernel)
theorem s_2116 : (startsN Q PA_2116 LIM_2116 GD_2116 3 A_2116).all (fun l => !goN Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 l 0) = true :=
  starts_of Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 A_2116 R_2116_0
theorem e2116 : LB FU GOAL cols M_2116 4 :=
  entry FU GOAL cols Q M_2116 PA_2116 Tg_2116 Tn_2116 LIM_2116 GD_2116 3 EL_2116 A_2116 trivial d_2116 n_2116 s_2116
def PA_2122 : ℕ := 0x41010108080001200001000
def Tg_2122 : ℕ := 0x41010108080001600005000
def Tn_2122 : ℕ := 0x4101030a080001220801400000000000000000000000000
def LIM_2122 : ℕ := 0x10
def GD_2122 : ℕ := 0x10
def EL_2122 : List (ℕ × ℕ) := [(M_2116, 4)]
def A_2122 : List Rec := [(0x40010208000000000801400040010008000000600001000, 0x1, 0), (0x10108080000000800000041010108080001000000000, 0, 0), (0x1220000000000000008080001600005000, 0, 0), (0x41000202000000000000000041010100000000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2122 : datOK FU GOAL cols Q M_2122 PA_2122 Tg_2122 Tn_2122 LIM_2122 GD_2122 4 EL_2122 A_2122 = true := by
  decide +kernel
theorem n_2122 : A_2122.Nodup := by
  decide +kernel
def X_2122 : List (List Rec × ℕ) := (startsN Q PA_2122 LIM_2122 GD_2122 4 A_2122).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2122_0 : (X_2122.drop 0).all (fun c => !goN Q M_2122 PA_2122 Tg_2122 Tn_2122 LIM_2122 GD_2122 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2122 : (startsN Q PA_2122 LIM_2122 GD_2122 4 A_2122).all (fun l => !goN Q M_2122 PA_2122 Tg_2122 Tn_2122 LIM_2122 GD_2122 4 l 0) = true :=
  starts_of Q M_2122 PA_2122 Tg_2122 Tn_2122 LIM_2122 GD_2122 4 A_2122 R_2122_0
theorem e2122 : LB FU GOAL cols M_2122 5 :=
  entry FU GOAL cols Q M_2122 PA_2122 Tg_2122 Tn_2122 LIM_2122 GD_2122 4 EL_2122 A_2122 ⟨e2116, trivial⟩ d_2122 n_2122 s_2122
def PA_2008 : ℕ := 0x2000004020080000
def Tg_2008 : ℕ := 0x2000014020084001
def Tn_2008 : ℕ := 0x1000002000005220080100000000000000000000000000
def LIM_2008 : ℕ := 0
def GD_2008 : ℕ := 0
def EL_2008 : List (ℕ × ℕ) := []
def A_2008 : List Rec := [(0x4000080100000000002000014020080001, 0, 0), (0x1220000000000000000000010020084001, 0, 0), (0x1000002000000000000000000000002000004000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2008 : datOK FU GOAL cols Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 EL_2008 A_2008 = true := by
  decide +kernel
theorem n_2008 : A_2008.Nodup := by
  decide +kernel
def X_2008 : List (List Rec × ℕ) := (startsN Q PA_2008 LIM_2008 GD_2008 3 A_2008).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2008_0 : (X_2008.drop 0).all (fun c => !goN Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 c.1 c.2) = true :=
  allF Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 (by decide +kernel)
theorem s_2008 : (startsN Q PA_2008 LIM_2008 GD_2008 3 A_2008).all (fun l => !goN Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 l 0) = true :=
  starts_of Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 A_2008 R_2008_0
theorem e2008 : LB FU GOAL cols M_2008 4 :=
  entry FU GOAL cols Q M_2008 PA_2008 Tg_2008 Tn_2008 LIM_2008 GD_2008 3 EL_2008 A_2008 trivial d_2008 n_2008 s_2008
def PA_2014 : ℕ := 0x202000004220081500
def Tg_2014 : ℕ := 0x202010014620085701
def Tn_2014 : ℕ := 0x41000202000005220081500000000000000000000000000
def LIM_2014 : ℕ := 0x10
def GD_2014 : ℕ := 0x10
def EL_2014 : List (ℕ × ℕ) := [(M_2008, 4)]
def A_2014 : List Rec := [(0x40000200000000000001400000000200010000600001700, 0x1, 0), (0x4000080100000000202010014020080701, 0, 0), (0x1220000000000000000010010620085001, 0, 0), (0x41000202000000000000000000000202000004000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2014 : datOK FU GOAL cols Q M_2014 PA_2014 Tg_2014 Tn_2014 LIM_2014 GD_2014 4 EL_2014 A_2014 = true := by
  decide +kernel
theorem n_2014 : A_2014.Nodup := by
  decide +kernel
def X_2014 : List (List Rec × ℕ) := (startsN Q PA_2014 LIM_2014 GD_2014 4 A_2014).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2014_0 : (X_2014.drop 0).all (fun c => !goN Q M_2014 PA_2014 Tg_2014 Tn_2014 LIM_2014 GD_2014 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2014 : (startsN Q PA_2014 LIM_2014 GD_2014 4 A_2014).all (fun l => !goN Q M_2014 PA_2014 Tg_2014 Tn_2014 LIM_2014 GD_2014 4 l 0) = true :=
  starts_of Q M_2014 PA_2014 Tg_2014 Tn_2014 LIM_2014 GD_2014 4 A_2014 R_2014_0
theorem e2014 : LB FU GOAL cols M_2014 5 :=
  entry FU GOAL cols Q M_2014 PA_2014 Tg_2014 Tn_2014 LIM_2014 GD_2014 4 EL_2014 A_2014 ⟨e2008, trivial⟩ d_2014 n_2014 s_2014
def PA_718 : ℕ := 0x2000008080001220a81500
def Tg_718 : ℕ := 0x2000008090011620e81701
def Tn_718 : ℕ := 0x802010108080005220a81500000000000000000000000000
def LIM_718 : ℕ := 0
def GD_718 : ℕ := 0
def EL_718 : List (ℕ × ℕ) := []
def A_718 : List Rec := [(0x10008000000000801400000000008010000600e01700, 0, 0), (0x802000000000004000280100002000000010010020e80701, 0, 0), (0x802010108080000000a00000002000008080001000e00000, 0, 0), (0x1220000000002000008090011620081001, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_718 : datOK FU GOAL cols Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 4 EL_718 A_718 = true := by
  decide +kernel
theorem n_718 : A_718.Nodup := by
  decide +kernel
def X_718 : List (List Rec × ℕ) := (startsN Q PA_718 LIM_718 GD_718 4 A_718).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_718_0 : (X_718.drop 0).all (fun c => !goN Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 4 c.1 c.2) = true :=
  allF Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 4 (by decide +kernel)
theorem s_718 : (startsN Q PA_718 LIM_718 GD_718 4 A_718).all (fun l => !goN Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 4 l 0) = true :=
  starts_of Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 4 A_718 R_718_0
theorem e718 : LB FU GOAL cols M_718 5 :=
  entry FU GOAL cols Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 4 EL_718 A_718 trivial d_718 n_718 s_718
def PA_2170 : ℕ := 0x803000102080005020080000
def Tg_2170 : ℕ := 0x803000102080015020084001
def Tn_2170 : ℕ := 0x803000102080005220280100000000000000000000000000
def LIM_2170 : ℕ := 0x10
def GD_2170 : ℕ := 0x10
def EL_2170 : List (ℕ × ℕ) := [(M_2116, 4)]
def A_2170 : List Rec := [(0x802000000000004000280100802000002000014020080001, 0x1, 0), (0x802000100080000000200000803000100080001000000000, 0, 0), (0x1220000000002000000080011020084001, 0, 0), (0x1000002000000000000000801000102000004000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2170 : datOK FU GOAL cols Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 4 EL_2170 A_2170 = true := by
  decide +kernel
theorem n_2170 : A_2170.Nodup := by
  decide +kernel
def X_2170 : List (List Rec × ℕ) := (startsN Q PA_2170 LIM_2170 GD_2170 4 A_2170).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2170_0 : (X_2170.drop 0).all (fun c => !goN Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2170 : (startsN Q PA_2170 LIM_2170 GD_2170 4 A_2170).all (fun l => !goN Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 4 l 0) = true :=
  starts_of Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 4 A_2170 R_2170_0
theorem e2170 : LB FU GOAL cols M_2170 5 :=
  entry FU GOAL cols Q M_2170 PA_2170 Tg_2170 Tn_2170 LIM_2170 GD_2170 4 EL_2170 A_2170 ⟨e2116, trivial⟩ d_2170 n_2170 s_2170
def PA_2176 : ℕ := 0x84301030a080005220a81500
def Tg_2176 : ℕ := 0x84301030a090015620e85701
def Tn_2176 : ℕ := 0x84301030a080005220a81500000000000000000000000000
def LIM_2176 : ℕ := 0x8c631
def GD_2176 : ℕ := 0x84210
def EL_2176 : List (ℕ × ℕ) := [(M_2122, 5), (M_2014, 5), (M_718, 5), (M_2170, 5)]
def A_2176 : List Rec := [(0x40010208000000000801400040010208010000600e01700, 0x8000, 0), (0x802000000000004000280100802000202010014020e80701, 0x1, 0), (0x802010108080000000a00000843010108080001000e00000, 0x20, 0), (0x1220000000002000008090011620085001, 0, 0), (0x41000202000000000000000841010302000004000004000, 0x400, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2176 : datOK FU GOAL cols Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 6 EL_2176 A_2176 = true := by
  decide +kernel
theorem n_2176 : A_2176.Nodup := by
  decide +kernel
def X_2176 : List (List Rec × ℕ) := (startsN Q PA_2176 LIM_2176 GD_2176 6 A_2176).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2176_0 : (X_2176.drop 0).all (fun c => !goN Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 6 c.1 c.2) = true :=
  allF Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 6 (by decide +kernel)
theorem s_2176 : (startsN Q PA_2176 LIM_2176 GD_2176 6 A_2176).all (fun l => !goN Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 6 l 0) = true :=
  starts_of Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 6 A_2176 R_2176_0
theorem e2176 : LB FU GOAL cols M_2176 7 :=
  entry FU GOAL cols Q M_2176 PA_2176 Tg_2176 Tn_2176 LIM_2176 GD_2176 6 EL_2176 A_2176 ⟨e2122, e2014, e718, e2170, trivial⟩ d_2176 n_2176 s_2176
def PA_727 : ℕ := 0x20808084910916a1e81f00
def Tg_727 : ℕ := 0x20808084910916a1e81f01
def Tn_727 : ℕ := 0x8228909094950956a5e83f00000000000000000000000000
def LIM_727 : ℕ := 0x11
def GD_727 : ℕ := 0x10
def EL_727 : List (ℕ × ℕ) := [(M_718, 5)]
def A_727 : List Rec := [(0x20090009410080405c01600000080008410080601e01700, 0, 0), (0x802010108080005220a81500002000008090011620e81701, 0, 0x1), (0x822880800411014004682300002080800411010020e80701, 0, 0), (0x822890909084080080e00000002080808481081081e00800, 0, 0), (0x4110116210008000020808084910916a1081801, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_727 : datOK FU GOAL cols Q M_727 PA_727 Tg_727 Tn_727 LIM_727 GD_727 6 EL_727 A_727 = true := by
  decide +kernel
theorem n_727 : A_727.Nodup := by
  decide +kernel
def X_727 : List (List Rec × ℕ) := (startsN Q PA_727 LIM_727 GD_727 6 A_727).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_727_0 : (X_727.drop 0).all (fun c => !goN Q M_727 PA_727 Tg_727 Tn_727 LIM_727 GD_727 6 c.1 c.2) = true :=
  allF Q M_727 PA_727 Tg_727 Tn_727 LIM_727 GD_727 6 (by decide +kernel)
theorem s_727 : (startsN Q PA_727 LIM_727 GD_727 6 A_727).all (fun l => !goN Q M_727 PA_727 Tg_727 Tn_727 LIM_727 GD_727 6 l 0) = true :=
  starts_of Q M_727 PA_727 Tg_727 Tn_727 LIM_727 GD_727 6 A_727 R_727_0
theorem e727 : LB FU GOAL cols M_727 7 :=
  entry FU GOAL cols Q M_727 PA_727 Tg_727 Tn_727 LIM_727 GD_727 6 EL_727 A_727 ⟨e718, trivial⟩ d_727 n_727 s_727
def PA_2017 : ℕ := 0x10000002000034020082000
def Tg_2017 : ℕ := 0x10000002000034020086081
def Tn_2017 : ℕ := 0x11000402001035220082900000000000000000000000000
def LIM_2017 : ℕ := 0x10
def GD_2017 : ℕ := 0x10
def EL_2017 : List (ℕ × ℕ) := [(M_2008, 4)]
def A_2017 : List Rec := [(0x1000002000005220080100000000002000014020084001, 0, 0x1), (0x1014000082100000000002000034020082001, 0, 0), (0x1011220000800010000000000010020084081, 0, 0), (0x11000402000020000000000010000002000024000006080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2017 : datOK FU GOAL cols Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 EL_2017 A_2017 = true := by
  decide +kernel
theorem n_2017 : A_2017.Nodup := by
  decide +kernel
def X_2017 : List (List Rec × ℕ) := (startsN Q PA_2017 LIM_2017 GD_2017 4 A_2017).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2017_0 : (X_2017.drop 0).all (fun c => !goN Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2017 : (startsN Q PA_2017 LIM_2017 GD_2017 4 A_2017).all (fun l => !goN Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 l 0) = true :=
  starts_of Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 A_2017 R_2017_0
theorem e2017 : LB FU GOAL cols M_2017 5 :=
  entry FU GOAL cols Q M_2017 PA_2017 Tg_2017 Tn_2017 LIM_2017 GD_2017 4 EL_2017 A_2017 ⟨e2008, trivial⟩ d_2017 n_2017 s_2017
def PA_2107 : ℕ := 0x10000400004000080000800
def Tg_2107 : ℕ := 0x10000400004000080000880
def Tn_2107 : ℕ := 0x10000400004020080000800000000000000000000000000
def LIM_2107 : ℕ := 0
def GD_2107 : ℕ := 0
def EL_2107 : List (ℕ × ℕ) := []
def A_2107 : List Rec := [(0x4000080000000000000400004000080000800, 0, 0), (0x800010000000000000080000880, 0, 0), (0x10000400000020000000000010000400004000000000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2107 : datOK FU GOAL cols Q M_2107 PA_2107 Tg_2107 Tn_2107 LIM_2107 GD_2107 3 EL_2107 A_2107 = true := by
  decide +kernel
theorem n_2107 : A_2107.Nodup := by
  decide +kernel
def X_2107 : List (List Rec × ℕ) := (startsN Q PA_2107 LIM_2107 GD_2107 3 A_2107).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2107_0 : (X_2107.drop 0).all (fun c => !goN Q M_2107 PA_2107 Tg_2107 Tn_2107 LIM_2107 GD_2107 3 c.1 c.2) = true :=
  allF Q M_2107 PA_2107 Tg_2107 Tn_2107 LIM_2107 GD_2107 3 (by decide +kernel)
theorem s_2107 : (startsN Q PA_2107 LIM_2107 GD_2107 3 A_2107).all (fun l => !goN Q M_2107 PA_2107 Tg_2107 Tn_2107 LIM_2107 GD_2107 3 l 0) = true :=
  starts_of Q M_2107 PA_2107 Tg_2107 Tn_2107 LIM_2107 GD_2107 3 A_2107 R_2107_0
theorem e2107 : LB FU GOAL cols M_2107 4 :=
  entry FU GOAL cols Q M_2107 PA_2107 Tg_2107 Tn_2107 LIM_2107 GD_2107 3 EL_2107 A_2107 trivial d_2107 n_2107 s_2107
def PA_2161 : ℕ := 0x10800c00005020080002800
def Tg_2161 : ℕ := 0x10800c00005020080002880
def Tn_2161 : ℕ := 0x10800c00005030080002800000000000000000000000000
def LIM_2161 : ℕ := 0x10
def GD_2161 : ℕ := 0x10
def EL_2161 : List (ℕ × ℕ) := [(M_2107, 4)]
def A_2161 : List Rec := [(0x800800001010000002000000800800001020000002000, 0x1, 0), (0x800800004000080000000000800c00005000080000800, 0, 0), (0x1010000000800010000800001000080000880, 0, 0), (0x10000400000020000000000010800400004020000002080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2161 : datOK FU GOAL cols Q M_2161 PA_2161 Tg_2161 Tn_2161 LIM_2161 GD_2161 4 EL_2161 A_2161 = true := by
  decide +kernel
theorem n_2161 : A_2161.Nodup := by
  decide +kernel
def X_2161 : List (List Rec × ℕ) := (startsN Q PA_2161 LIM_2161 GD_2161 4 A_2161).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2161_0 : (X_2161.drop 0).all (fun c => !goN Q M_2161 PA_2161 Tg_2161 Tn_2161 LIM_2161 GD_2161 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2161 : (startsN Q PA_2161 LIM_2161 GD_2161 4 A_2161).all (fun l => !goN Q M_2161 PA_2161 Tg_2161 Tn_2161 LIM_2161 GD_2161 4 l 0) = true :=
  starts_of Q M_2161 PA_2161 Tg_2161 Tn_2161 LIM_2161 GD_2161 4 A_2161 R_2161_0
theorem e2161 : LB FU GOAL cols M_2161 5 :=
  entry FU GOAL cols Q M_2161 PA_2161 Tg_2161 Tn_2161 LIM_2161 GD_2161 4 EL_2161 A_2161 ⟨e2107, trivial⟩ d_2161 n_2161 s_2161
def PA_2179 : ℕ := 0x813800d020850350a0082800
def Tg_2179 : ℕ := 0x813800d020850350a0086881
def Tn_2179 : ℕ := 0x813800d020850352a0282900000000000000000000000000
def LIM_2179 : ℕ := 0x4a31
def GD_2179 : ℕ := 0x4210
def EL_2179 : List (ℕ × ℕ) := [(M_2017, 5), (M_2161, 5), (M_2116, 4)]
def A_2179 : List Rec := [(0x803000102080005220280100803000102080015020084001, 0x20, 0x400), (0x802800800001014000282100802800802001034020082001, 0x400, 0), (0x802800900084000080200000803800d00085001080000800, 0x1, 0), (0x10112200008000120008000810110a0084881, 0, 0), (0x11000402000020000000000811800502004024000006080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2179 : datOK FU GOAL cols Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 EL_2179 A_2179 = true := by
  decide +kernel
theorem n_2179 : A_2179.Nodup := by
  decide +kernel
def X_2179 : List (List Rec × ℕ) := (startsN Q PA_2179 LIM_2179 GD_2179 6 A_2179).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2179_0 : (X_2179.drop 0).all (fun c => !goN Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 c.1 c.2) = true :=
  allF Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 (by decide +kernel)
theorem s_2179 : (startsN Q PA_2179 LIM_2179 GD_2179 6 A_2179).all (fun l => !goN Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 l 0) = true :=
  starts_of Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 A_2179 R_2179_0
theorem e2179 : LB FU GOAL cols M_2179 7 :=
  entry FU GOAL cols Q M_2179 PA_2179 Tg_2179 Tn_2179 LIM_2179 GD_2179 6 EL_2179 A_2179 ⟨e2017, e2161, e2116, trivial⟩ d_2179 n_2179 s_2179
def PA_2131 : ℕ := 0x451050509084081681001800
def Tg_2131 : ℕ := 0x451050509084081681005880
def Tn_2131 : ℕ := 0x45105070b0a40a16a1801c00000000000000000000000000
def LIM_2131 : ℕ := 0
def GD_2131 : ℕ := 0
def EL_2131 : List (ℕ × ℕ) := []
def A_2131 : List Rec := [(0x440050209020080401801400440050009000080601001000, 0, 0), (0x4101030a080001220801400041010108080001600005000, 0, 0), (0x10109084080080800000041050509084081081000800, 0, 0), (0x1621000800410000008080081681005880, 0, 0), (0x451040602020020000000000451050501004000000004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2131 : datOK FU GOAL cols Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 EL_2131 A_2131 = true := by
  decide +kernel
theorem n_2131 : A_2131.Nodup := by
  decide +kernel
def X_2131 : List (List Rec × ℕ) := (startsN Q PA_2131 LIM_2131 GD_2131 5 A_2131).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2131_0 : (X_2131.drop 0).all (fun c => !goN Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 c.1 c.2) = true :=
  allF Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 (by decide +kernel)
theorem s_2131 : (startsN Q PA_2131 LIM_2131 GD_2131 5 A_2131).all (fun l => !goN Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 l 0) = true :=
  starts_of Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 A_2131 R_2131_0
theorem e2131 : LB FU GOAL cols M_2131 6 :=
  entry FU GOAL cols Q M_2131 PA_2131 Tg_2131 Tn_2131 LIM_2131 GD_2131 5 EL_2131 A_2131 trivial d_2131 n_2131 s_2131
def PA_2023 : ℕ := 0x410000202030034624083700
def Tg_2023 : ℕ := 0x410000202030034624087781
def Tn_2023 : ℕ := 0x451040602431035625083f00000000000000000000000000
def LIM_2023 : ℕ := 0
def GD_2023 : ℕ := 0
def EL_2023 : List (ℕ × ℕ) := []
def A_2023 : List Rec := [(0x440040200430000405001600400000200030000604001700, 0, 0), (0x41000202000005220081500000000202010014620085701, 0, 0), (0x411014004082300000000202030034024082701, 0, 0), (0x411011621000800410000000010010620085081, 0, 0), (0x451040602020020000000000410000202020024004006080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2023 : datOK FU GOAL cols Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 5 EL_2023 A_2023 = true := by
  decide +kernel
theorem n_2023 : A_2023.Nodup := by
  decide +kernel
def X_2023 : List (List Rec × ℕ) := (startsN Q PA_2023 LIM_2023 GD_2023 5 A_2023).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2023_0 : (X_2023.drop 0).all (fun c => !goN Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 5 c.1 c.2) = true :=
  allF Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 5 (by decide +kernel)
theorem s_2023 : (startsN Q PA_2023 LIM_2023 GD_2023 5 A_2023).all (fun l => !goN Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 5 l 0) = true :=
  starts_of Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 5 A_2023 R_2023_0
theorem e2023 : LB FU GOAL cols M_2023 6 :=
  entry FU GOAL cols Q M_2023 PA_2023 Tg_2023 Tn_2023 LIM_2023 GD_2023 5 EL_2023 A_2023 trivial d_2023 n_2023 s_2023
def PA_2158 : ℕ := 0x822880800411014004682300
def Tg_2158 : ℕ := 0x822880a02431034024e82701
def Tn_2158 : ℕ := 0x822880800411014004682300000000000000000000000000
def LIM_2158 : ℕ := 0
def GD_2158 : ℕ := 0
def EL_2158 : List (ℕ × ℕ) := []
def A_2158 : List Rec := [(0x20080000410000004400200020080200430000004e00700, 0, 0), (0x802000000000004000280100802000202010014020e80701, 0, 0), (0x822880800000000000600000822880800401000000e00000, 0, 0), (0x411010000000000002080800411010020080001, 0, 0), (0x820800202020024004002000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2158 : datOK FU GOAL cols Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 4 EL_2158 A_2158 = true := by
  decide +kernel
theorem n_2158 : A_2158.Nodup := by
  decide +kernel
def X_2158 : List (List Rec × ℕ) := (startsN Q PA_2158 LIM_2158 GD_2158 4 A_2158).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2158_0 : (X_2158.drop 0).all (fun c => !goN Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 4 c.1 c.2) = true :=
  allF Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 4 (by decide +kernel)
theorem s_2158 : (startsN Q PA_2158 LIM_2158 GD_2158 4 A_2158).all (fun l => !goN Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 4 l 0) = true :=
  starts_of Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 4 A_2158 R_2158_0
theorem e2158 : LB FU GOAL cols M_2158 5 :=
  entry FU GOAL cols Q M_2158 PA_2158 Tg_2158 Tn_2158 LIM_2158 GD_2158 4 EL_2158 A_2158 trivial d_2158 n_2158 s_2158
def PA_1699 : ℕ := 0x861850703024024004e02700
def Tg_1699 : ℕ := 0x861850703024024004e02700
def Tn_1699 : ℕ := 0xc738d0f0b0a40a4084e83700000000000000000000000000
def LIM_1699 : ℕ := 0
def GD_1699 : ℕ := 0
def EL_1699 : List (ℕ × ℕ) := []
def A_1699 : List Rec := [(0x4600d0209020080004c01600060050201020000004e00700, 0, 0), (0x84301030a080004000a81500841010302000004000e00700, 0, 0), (0x822880800000004004682300820800202020024004e02700, 0, 0), (0x822890909084080080e00000861850501004000000e00000, 0, 0), (0x451040602020020000000000861850703024024004002000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1699 : datOK FU GOAL cols Q M_1699 PA_1699 Tg_1699 Tn_1699 LIM_1699 GD_1699 4 EL_1699 A_1699 = true := by
  decide +kernel
theorem n_1699 : A_1699.Nodup := by
  decide +kernel
def X_1699 : List (List Rec × ℕ) := (startsN Q PA_1699 LIM_1699 GD_1699 4 A_1699).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1699_0 : (X_1699.drop 0).all (fun c => !goN Q M_1699 PA_1699 Tg_1699 Tn_1699 LIM_1699 GD_1699 4 c.1 c.2) = true :=
  allF Q M_1699 PA_1699 Tg_1699 Tn_1699 LIM_1699 GD_1699 4 (by decide +kernel)
theorem s_1699 : (startsN Q PA_1699 LIM_1699 GD_1699 4 A_1699).all (fun l => !goN Q M_1699 PA_1699 Tg_1699 Tn_1699 LIM_1699 GD_1699 4 l 0) = true :=
  starts_of Q M_1699 PA_1699 Tg_1699 Tn_1699 LIM_1699 GD_1699 4 A_1699 R_1699_0
theorem e1699 : LB FU GOAL cols M_1699 5 :=
  entry FU GOAL cols Q M_1699 PA_1699 Tg_1699 Tn_1699 LIM_1699 GD_1699 4 EL_1699 A_1699 trivial d_1699 n_1699 s_1699
def PA_2185 : ℕ := 0xc738d0f0b4b50b56a5e83f00
def Tg_2185 : ℕ := 0xc738d0f0b4b50b56a5e87f81
def Tn_2185 : ℕ := 0xc738d0f0b4b50b56a5e83f00000000000000000000000000
def LIM_2185 : ℕ := 0x4e7294631
def GD_2185 : ℕ := 0x421084210
def EL_2185 : List (ℕ × ℕ) := [(M_2176, 7), (M_727, 7), (M_2179, 7), (M_2131, 6), (M_2023, 6), (M_2158, 5), (M_1699, 5)]
def A_2185 : List Rec := [(0x4600d0209430080405c016004600d0209430080605e01700, 0x400, 0), (0x84301030a080005220a8150084301030a090015620e85701, 0, 0x1), (0x822880800411014004682300822880a02431034024e82701, 0x8000, 0x2000000), (0x822890909084080080e000008638d0d09485081081e00800, 0x100000, 0), (0x4110116210008004120808084910916a1085881, 0x40000000, 0), (0x451040602020020000000000c71850703024024004006080, 0x20, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2185 : datOK FU GOAL cols Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 8 EL_2185 A_2185 = true := by
  decide +kernel
theorem n_2185 : A_2185.Nodup := by
  decide +kernel
def X_2185 : List (List Rec × ℕ) := (startsN Q PA_2185 LIM_2185 GD_2185 8 A_2185).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2185_0 : (X_2185.drop 0).all (fun c => !goN Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 8 c.1 c.2) = true :=
  allF Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 8 (by decide +kernel)
theorem s_2185 : (startsN Q PA_2185 LIM_2185 GD_2185 8 A_2185).all (fun l => !goN Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 8 l 0) = true :=
  starts_of Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 8 A_2185 R_2185_0
theorem e2185 : LB FU GOAL cols M_2185 9 :=
  entry FU GOAL cols Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 8 EL_2185 A_2185 ⟨e2176, e727, e2179, e2131, e2023, e2158, e1699, trivial⟩ d_2185 n_2185 s_2185
def PA_2009 : ℕ := 0x20002200004120084001
def Tg_2009 : ℕ := 0x20002200014120084001
def Tn_2009 : ℕ := 0x122000620800d368084103000000000000000000000000
def LIM_2009 : ℕ := 0x10
def GD_2009 : ℕ := 0x10
def EL_2009 : List (ℕ × ℕ) := [(M_2008, 4)]
def A_2009 : List Rec := [(0x1000002000005220080100000000002000014020084001, 0, 0x1), (0x400000c100080103000020002200014120080001, 0, 0), (0x20004008009268004001000020000000010020084001, 0, 0), (0x1220002208000000004000000020002200004100004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2009 : datOK FU GOAL cols Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 EL_2009 A_2009 = true := by
  decide +kernel
theorem n_2009 : A_2009.Nodup := by
  decide +kernel
def X_2009 : List (List Rec × ℕ) := (startsN Q PA_2009 LIM_2009 GD_2009 4 A_2009).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2009_0 : (X_2009.drop 0).all (fun c => !goN Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2009 : (startsN Q PA_2009 LIM_2009 GD_2009 4 A_2009).all (fun l => !goN Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 l 0) = true :=
  starts_of Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 A_2009 R_2009_0
theorem e2009 : LB FU GOAL cols M_2009 5 :=
  entry FU GOAL cols Q M_2009 PA_2009 Tg_2009 Tn_2009 LIM_2009 GD_2009 4 EL_2009 A_2009 ⟨e2008, trivial⟩ d_2009 n_2009 s_2009
def PA_1766 : ℕ := 0x20000000000020004001
def Tg_1766 : ℕ := 0x20000000010020084001
def Tn_1766 : ℕ := 0x20004008009268004001000000000000000000000000
def LIM_1766 : ℕ := 0
def GD_1766 : ℕ := 0
def EL_1766 : List (ℕ × ℕ) := []
def A_1766 : List Rec := [(0x1220000000000000000000010020084001, 0, 0), (0x4000008000000001000020000000010020080001, 0, 0), (0x20000008000000004000000020000000000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1766 : datOK FU GOAL cols Q M_1766 PA_1766 Tg_1766 Tn_1766 LIM_1766 GD_1766 3 EL_1766 A_1766 = true := by
  decide +kernel
theorem n_1766 : A_1766.Nodup := by
  decide +kernel
def X_1766 : List (List Rec × ℕ) := (startsN Q PA_1766 LIM_1766 GD_1766 3 A_1766).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1766_0 : (X_1766.drop 0).all (fun c => !goN Q M_1766 PA_1766 Tg_1766 Tn_1766 LIM_1766 GD_1766 3 c.1 c.2) = true :=
  allF Q M_1766 PA_1766 Tg_1766 Tn_1766 LIM_1766 GD_1766 3 (by decide +kernel)
theorem s_1766 : (startsN Q PA_1766 LIM_1766 GD_1766 3 A_1766).all (fun l => !goN Q M_1766 PA_1766 Tg_1766 Tn_1766 LIM_1766 GD_1766 3 l 0) = true :=
  starts_of Q M_1766 PA_1766 Tg_1766 Tn_1766 LIM_1766 GD_1766 3 A_1766 R_1766_0
theorem e1766 : LB FU GOAL cols M_1766 4 :=
  entry FU GOAL cols Q M_1766 PA_1766 Tg_1766 Tn_1766 LIM_1766 GD_1766 3 EL_1766 A_1766 trivial d_1766 n_1766 s_1766
def PA_1928 : ℕ := 0x20004000001060004001
def Tg_1928 : ℕ := 0x2420004082011060084001
def Tn_1928 : ℕ := 0x20004008009268004001000000000000000000000000
def LIM_1928 : ℕ := 0x10
def GD_1928 : ℕ := 0x10
def EL_1928 : List (ℕ × ℕ) := [(M_1766, 4)]
def A_1928 : List Rec := [(0x1220000000002000000080011020084001, 0, 0), (0x4000008000000001002420004000010020080001, 0, 0), (0x2400004082001040000000, 0x1, 0), (0x20000008000000004000000020000000000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1928 : datOK FU GOAL cols Q M_1928 PA_1928 Tg_1928 Tn_1928 LIM_1928 GD_1928 4 EL_1928 A_1928 = true := by
  decide +kernel
theorem n_1928 : A_1928.Nodup := by
  decide +kernel
def X_1928 : List (List Rec × ℕ) := (startsN Q PA_1928 LIM_1928 GD_1928 4 A_1928).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1928_0 : (X_1928.drop 0).all (fun c => !goN Q M_1928 PA_1928 Tg_1928 Tn_1928 LIM_1928 GD_1928 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1928 : (startsN Q PA_1928 LIM_1928 GD_1928 4 A_1928).all (fun l => !goN Q M_1928 PA_1928 Tg_1928 Tn_1928 LIM_1928 GD_1928 4 l 0) = true :=
  starts_of Q M_1928 PA_1928 Tg_1928 Tn_1928 LIM_1928 GD_1928 4 A_1928 R_1928_0
theorem e1928 : LB FU GOAL cols M_1928 5 :=
  entry FU GOAL cols Q M_1928 PA_1928 Tg_1928 Tn_1928 LIM_1928 GD_1928 4 EL_1928 A_1928 ⟨e1766, trivial⟩ d_1928 n_1928 s_1928
def PA_2171 : ℕ := 0x903620116282005160084001
def Tg_2171 : ℕ := 0x903620116282015160084001
def Tn_2171 : ℕ := 0x90362011628a00d36828c103000000000000000000000000
def LIM_2171 : ℕ := 0x4631
def GD_2171 : ℕ := 0x4210
def EL_2171 : List (ℕ × ℕ) := [(M_2170, 5), (M_2009, 5), (M_1928, 5)]
def A_2171 : List Rec := [(0x803000102080005220280100803000102080015020084001, 0, 0x1), (0x90240000400000c100288103902420006200014120080001, 0, 0), (0x902400110082000000208000903600114082001040000000, 0x20, 0), (0x20004008009268004001002420004082011060084001, 0, 0x400), (0x1220002208000000004000901220112200004100004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2171 : datOK FU GOAL cols Q M_2171 PA_2171 Tg_2171 Tn_2171 LIM_2171 GD_2171 6 EL_2171 A_2171 = true := by
  decide +kernel
theorem n_2171 : A_2171.Nodup := by
  decide +kernel
def X_2171 : List (List Rec × ℕ) := (startsN Q PA_2171 LIM_2171 GD_2171 6 A_2171).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2171_0 : (X_2171.drop 0).all (fun c => !goN Q M_2171 PA_2171 Tg_2171 Tn_2171 LIM_2171 GD_2171 6 c.1 c.2) = true :=
  allF Q M_2171 PA_2171 Tg_2171 Tn_2171 LIM_2171 GD_2171 6 (by decide +kernel)
theorem s_2171 : (startsN Q PA_2171 LIM_2171 GD_2171 6 A_2171).all (fun l => !goN Q M_2171 PA_2171 Tg_2171 Tn_2171 LIM_2171 GD_2171 6 l 0) = true :=
  starts_of Q M_2171 PA_2171 Tg_2171 Tn_2171 LIM_2171 GD_2171 6 A_2171 R_2171_0
theorem e2171 : LB FU GOAL cols M_2171 7 :=
  entry FU GOAL cols Q M_2171 PA_2171 Tg_2171 Tn_2171 LIM_2171 GD_2171 6 EL_2171 A_2171 ⟨e2170, e2009, e1928, trivial⟩ d_2171 n_2171 s_2171
def PA_1772 : ℕ := 0x20000008008228004001
def Tg_1772 : ℕ := 0x20000018418638085021
def Tn_1772 : ℕ := 0x20004008009268004001000000000000000000000000
def LIM_1772 : ℕ := 0x10
def GD_1772 : ℕ := 0x10
def EL_1772 : List (ℕ × ℕ) := [(M_1766, 4)]
def A_1772 : List Rec := [(0x1220000000000000000010010620085001, 0, 0), (0x18408618001020, 0x1, 0), (0x4000008000000001000020000010418020080001, 0, 0), (0x20000008000000004000000020000008000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1772 : datOK FU GOAL cols Q M_1772 PA_1772 Tg_1772 Tn_1772 LIM_1772 GD_1772 4 EL_1772 A_1772 = true := by
  decide +kernel
theorem n_1772 : A_1772.Nodup := by
  decide +kernel
def X_1772 : List (List Rec × ℕ) := (startsN Q PA_1772 LIM_1772 GD_1772 4 A_1772).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1772_0 : (X_1772.drop 0).all (fun c => !goN Q M_1772 PA_1772 Tg_1772 Tn_1772 LIM_1772 GD_1772 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1772 : (startsN Q PA_1772 LIM_1772 GD_1772 4 A_1772).all (fun l => !goN Q M_1772 PA_1772 Tg_1772 Tn_1772 LIM_1772 GD_1772 4 l 0) = true :=
  starts_of Q M_1772 PA_1772 Tg_1772 Tn_1772 LIM_1772 GD_1772 4 A_1772 R_1772_0
theorem e1772 : LB FU GOAL cols M_1772 5 :=
  entry FU GOAL cols Q M_1772 PA_1772 Tg_1772 Tn_1772 LIM_1772 GD_1772 4 EL_1772 A_1772 ⟨e1766, trivial⟩ d_1772 n_1772 s_1772
def PA_557 : ℕ := 0x822808152b
def Tg_557 : ℕ := 0x1041863808172f
def Tn_557 : ℕ := 0x400000d36808152b000000000000000000000000
def LIM_557 : ℕ := 0
def GD_557 : ℕ := 0
def EL_557 : List (ℕ × ℕ) := []
def A_557 : List Rec := [(0x5220081500000000000010010620081701, 0, 0), (0x142800000000001040861800172e, 0, 0), (0x400000c10008010300000000001041802008070f, 0, 0), (0x4000009268000001000000000010418638081021, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_557 : datOK FU GOAL cols Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 4 EL_557 A_557 = true := by
  decide +kernel
theorem n_557 : A_557.Nodup := by
  decide +kernel
def X_557 : List (List Rec × ℕ) := (startsN Q PA_557 LIM_557 GD_557 4 A_557).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_557_0 : (X_557.drop 0).all (fun c => !goN Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 4 c.1 c.2) = true :=
  allF Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 4 (by decide +kernel)
theorem s_557 : (startsN Q PA_557 LIM_557 GD_557 4 A_557).all (fun l => !goN Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 4 l 0) = true :=
  starts_of Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 4 A_557 R_557_0
theorem e557 : LB FU GOAL cols M_557 5 :=
  entry FU GOAL cols Q M_557 PA_557 Tg_557 Tn_557 LIM_557 GD_557 4 EL_557 A_557 trivial d_557 n_557 s_557
def PA_2015 : ℕ := 0x2022220800c32808552b
def Tg_2015 : ℕ := 0x2022221841c73808572f
def Tn_2015 : ℕ := 0x4922022620800d36808552b000000000000000000000000
def LIM_2015 : ℕ := 0x8c631
def GD_2015 : ℕ := 0x84210
def EL_2015 : List (ℕ × ℕ) := [(M_2014, 5), (M_2009, 5), (M_1772, 5), (M_557, 5)]
def A_2015 : List Rec := [(0x41000202000005220081500000000202010014620085701, 0, 0x1), (0x4800022000000000000142800000022001840861800172e, 0x20, 0), (0x400000c10008010300002022221041c12008070f, 0, 0), (0x20004008009268004001000020000018418638085021, 0, 0x400), (0x49220222208000000004000000020222208004100004000, 0x8000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2015 : datOK FU GOAL cols Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 6 EL_2015 A_2015 = true := by
  decide +kernel
theorem n_2015 : A_2015.Nodup := by
  decide +kernel
def X_2015 : List (List Rec × ℕ) := (startsN Q PA_2015 LIM_2015 GD_2015 6 A_2015).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2015_0 : (X_2015.drop 0).all (fun c => !goN Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 6 c.1 c.2) = true :=
  allF Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 6 (by decide +kernel)
theorem s_2015 : (startsN Q PA_2015 LIM_2015 GD_2015 6 A_2015).all (fun l => !goN Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 6 l 0) = true :=
  starts_of Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 6 A_2015 R_2015_0
theorem e2015 : LB FU GOAL cols M_2015 7 :=
  entry FU GOAL cols Q M_2015 PA_2015 Tg_2015 Tn_2015 LIM_2015 GD_2015 6 EL_2015 A_2015 ⟨e2014, e2009, e1772, e557, trivial⟩ d_2015 n_2015 s_2015
def PA_2169 : ℕ := 0x100620014202000140000000
def Tg_2169 : ℕ := 0x100620014202000140000000
def Tn_2169 : ℕ := 0x10062001420a00814800c003000000000000000000000000
def LIM_2169 : ℕ := 0
def GD_2169 : ℕ := 0
def EL_2169 : List (ℕ × ℕ) := []
def A_2169 : List Rec := [(0x100400004000008100008003100420004200000100000000, 0, 0), (0x100400010002000000008000100600014002000040000000, 0, 0), (0x20004008008048004001000420004002000040000000, 0, 0), (0x220000208000000004000100220010200000100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2169 : datOK FU GOAL cols Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 3 EL_2169 A_2169 = true := by
  decide +kernel
theorem n_2169 : A_2169.Nodup := by
  decide +kernel
def X_2169 : List (List Rec × ℕ) := (startsN Q PA_2169 LIM_2169 GD_2169 3 A_2169).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2169_0 : (X_2169.drop 0).all (fun c => !goN Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 3 c.1 c.2) = true :=
  allF Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 3 (by decide +kernel)
theorem s_2169 : (startsN Q PA_2169 LIM_2169 GD_2169 3 A_2169).all (fun l => !goN Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 3 l 0) = true :=
  starts_of Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 3 A_2169 R_2169_0
theorem e2169 : LB FU GOAL cols M_2169 4 :=
  entry FU GOAL cols Q M_2169 PA_2169 Tg_2169 Tn_2169 LIM_2169 GD_2169 3 EL_2169 A_2169 trivial d_2169 n_2169 s_2169
def PA_2013 : ℕ := 0x2002020800810800002a
def Tg_2013 : ℕ := 0x2002020840811800002e
def Tn_2013 : ℕ := 0x822002420800814800402b000000000000000000000000
def LIM_2013 : ℕ := 0
def GD_2013 : ℕ := 0
def EL_2013 : List (ℕ × ℕ) := []
def A_2013 : List Rec := [(0x800002000000000000002800000002000840801800002e, 0, 0), (0x400000810000000300002002020040810000000e, 0, 0), (0x20004008008048004001000020000008408018000020, 0, 0), (0x8220020208000000004000000020020208000100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2013 : datOK FU GOAL cols Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 3 EL_2013 A_2013 = true := by
  decide +kernel
theorem n_2013 : A_2013.Nodup := by
  decide +kernel
def X_2013 : List (List Rec × ℕ) := (startsN Q PA_2013 LIM_2013 GD_2013 3 A_2013).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2013_0 : (X_2013.drop 0).all (fun c => !goN Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 3 c.1 c.2) = true :=
  allF Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 3 (by decide +kernel)
theorem s_2013 : (startsN Q PA_2013 LIM_2013 GD_2013 3 A_2013).all (fun l => !goN Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 3 l 0) = true :=
  starts_of Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 3 A_2013 R_2013_0
theorem e2013 : LB FU GOAL cols M_2013 4 :=
  entry FU GOAL cols Q M_2013 PA_2013 Tg_2013 Tn_2013 LIM_2013 GD_2013 3 EL_2013 A_2013 trivial d_2013 n_2013 s_2013
def PA_2175 : ℕ := 0x108621034a0a00814802802a
def Tg_2175 : ℕ := 0x108621034a0a40815803802e
def Tn_2175 : ℕ := 0x108621034a0a00814802c02b000000000000000000000000
def LIM_2175 : ℕ := 0x252
def GD_2175 : ℕ := 0x210
def EL_2175 : List (ℕ × ℕ) := [(M_2169, 4), (M_2013, 4)]
def A_2175 : List Rec := [(0x800102080000000002002800800102080840801803802e, 0x1, 0), (0x10040000400000810000800310042002420040810003800e, 0, 0), (0x100401010802000000028000108601014802000040038000, 0x20, 0), (0x2000400800804800400100042000480a408058000020, 0, 0), (0x8220020208000000004000108221030208000100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2175 : datOK FU GOAL cols Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 EL_2175 A_2175 = true := by
  decide +kernel
theorem n_2175 : A_2175.Nodup := by
  decide +kernel
def X_2175 : List (List Rec × ℕ) := (startsN Q PA_2175 LIM_2175 GD_2175 6 A_2175).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2175_0 : (X_2175.drop 0).all (fun c => !goN Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 c.1 c.2) = true :=
  allF Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 (by decide +kernel)
theorem s_2175 : (startsN Q PA_2175 LIM_2175 GD_2175 6 A_2175).all (fun l => !goN Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 l 0) = true :=
  starts_of Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 A_2175 R_2175_0
theorem e2175 : LB FU GOAL cols M_2175 7 :=
  entry FU GOAL cols Q M_2175 PA_2175 Tg_2175 Tn_2175 LIM_2175 GD_2175 6 EL_2175 A_2175 ⟨e2169, e2013, trivial⟩ d_2175 n_2175 s_2175
def PA_2123 : ℕ := 0x4921111888a001248005020
def Tg_2123 : ℕ := 0x4921111888a001658005020
def Tn_2123 : ℕ := 0x4923133aa8a001268825428000000000000000000000000
def LIM_2123 : ℕ := 0x10
def GD_2123 : ℕ := 0x10
def EL_2123 : List (ℕ × ℕ) := [(M_2122, 5)]
def A_2123 : List Rec := [(0x4101030a080001220801400041010108080001600005000, 0, 0x1), (0x48011228800000000821428048011008808000618001020, 0, 0), (0x11118882000000820000049211118882001040000000, 0, 0), (0x2000000800126800400000000000888a001658005020, 0, 0), (0x49220222208000000004000049211110008000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2123 : datOK FU GOAL cols Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 EL_2123 A_2123 = true := by
  decide +kernel
theorem n_2123 : A_2123.Nodup := by
  decide +kernel
def X_2123 : List (List Rec × ℕ) := (startsN Q PA_2123 LIM_2123 GD_2123 5 A_2123).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2123_0 : (X_2123.drop 0).all (fun c => !goN Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2123 : (startsN Q PA_2123 LIM_2123 GD_2123 5 A_2123).all (fun l => !goN Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 l 0) = true :=
  starts_of Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 A_2123 R_2123_0
theorem e2123 : LB FU GOAL cols M_2123 6 :=
  entry FU GOAL cols Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 EL_2123 A_2123 ⟨e2122, trivial⟩ d_2123 n_2123 s_2123
def PA_1934 : ℕ := 0x20004008009268004001
def Tg_1934 : ℕ := 0x242000c89a419678085021
def Tn_1934 : ℕ := 0x20004008009268004001000000000000000000000000
def LIM_1934 : ℕ := 0x10
def GD_1934 : ℕ := 0x10
def EL_1934 : List (ℕ × ℕ) := [(M_1928, 5)]
def A_1934 : List Rec := [(0x1220000000002000008090011620085001, 0, 0), (0x8818408618001020, 0x1, 0), (0x4000008000000001002420004010418020080001, 0, 0), (0x240000c882001040000000, 0, 0), (0x20000008000000004000000020000008000000004000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1934 : datOK FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 5 EL_1934 A_1934 = true := by
  decide +kernel
theorem n_1934 : A_1934.Nodup := by
  decide +kernel
def X_1934 : List (List Rec × ℕ) := (startsN Q PA_1934 LIM_1934 GD_1934 5 A_1934).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1934_0 : (X_1934.drop 0).all (fun c => !goN Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1934 : (startsN Q PA_1934 LIM_1934 GD_1934 5 A_1934).all (fun l => !goN Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 5 l 0) = true :=
  starts_of Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 5 A_1934 R_1934_0
theorem e1934 : LB FU GOAL cols M_1934 6 :=
  entry FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 5 EL_1934 A_1934 ⟨e1928, trivial⟩ d_1934 n_1934 s_1934
def PA_719 : ℕ := 0x240000c882009268aa952b
def Tg_719 : ℕ := 0x240000c892419678eb972f
def Tn_719 : ℕ := 0x90241111c88200d368aa952b000000000000000000000000
def LIM_719 : ℕ := 0x10
def GD_719 : ℕ := 0x10
def EL_719 : List (ℕ × ℕ) := [(M_718, 5)]
def A_719 : List Rec := [(0x802010108080005220a81500002000008090011620e81701, 0, 0x1), (0x11008800000000821428000000008810408618e3972e, 0, 0), (0x90240000400000c100288103002400004010418020eb870f, 0, 0), (0x902411118882000000a2800000240000c882001040e38000, 0, 0), (0x400000926800000100240000c892419678081021, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_719 : datOK FU GOAL cols Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 5 EL_719 A_719 = true := by
  decide +kernel
theorem n_719 : A_719.Nodup := by
  decide +kernel
def X_719 : List (List Rec × ℕ) := (startsN Q PA_719 LIM_719 GD_719 5 A_719).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_719_0 : (X_719.drop 0).all (fun c => !goN Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 5 c.1 c.2) = true := by
  decide +kernel
theorem s_719 : (startsN Q PA_719 LIM_719 GD_719 5 A_719).all (fun l => !goN Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 5 l 0) = true :=
  starts_of Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 5 A_719 R_719_0
theorem e719 : LB FU GOAL cols M_719 6 :=
  entry FU GOAL cols Q M_719 PA_719 Tg_719 Tn_719 LIM_719 GD_719 5 EL_719 A_719 ⟨e718, trivial⟩ d_719 n_719 s_719
def PA_2177 : ℕ := 0x94b63133ea8a00d368aad52b
def Tg_2177 : ℕ := 0x94b63133ea9a41d778ebd72f
def Tn_2177 : ℕ := 0x94b63133ea8a00d368aad52b000000000000000000000000
def LIM_2177 : ℕ := 0x4a528c631
def GD_2177 : ℕ := 0x421084210
def EL_2177 : List (ℕ × ℕ) := [(M_2176, 7), (M_2171, 7), (M_2015, 7), (M_2175, 7), (M_2123, 6), (M_1934, 6), (M_719, 6)]
def A_2177 : List Rec := [(0x84301030a080005220a8150084301030a090015620e85701, 0x8000, 0x1), (0x48011228800000000821428048011228818408618e3972e, 0x20, 0), (0x90240000400000c10028810390242022621041c120eb870f, 0x100000, 0), (0x902411118882000000a2800094b61111c882001040e38000, 0x400, 0), (0x2000400800926800400100242000c89a419678085021, 0, 0x2000000), (0x49220222208000000004000949231332208004100004000, 0x40000000, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2177 : datOK FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 EL_2177 A_2177 = true := by
  decide +kernel
theorem n_2177 : A_2177.Nodup := by
  decide +kernel
def X_2177 : List (List Rec × ℕ) := (startsN Q PA_2177 LIM_2177 GD_2177 8 A_2177).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2177_0 : (X_2177.drop 0).all (fun c => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 c.1 c.2) = true :=
  allF Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 (by decide +kernel)
theorem s_2177 : (startsN Q PA_2177 LIM_2177 GD_2177 8 A_2177).all (fun l => !goN Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 l 0) = true :=
  starts_of Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 A_2177 R_2177_0
theorem e2177 : LB FU GOAL cols M_2177 9 :=
  entry FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 EL_2177 A_2177 ⟨e2176, e2171, e2015, e2175, e2123, e1934, e719, trivial⟩ d_2177 n_2177 s_2177
def PA_2184 : ℕ := 0x38c72f0f4b4af4a95a17807e
def Tg_2184 : ℕ := 0x38c72f0f4b4af4a95a17807e
def Tn_2184 : ℕ := 0x38c72f0f4b4af4a95a17c0ff000000000000000000000000
def LIM_2184 : ℕ := 0x10
def GD_2184 : ℕ := 0x10
def EL_2184 : List (ℕ × ℕ) := [(M_2175, 7)]
def A_2184 : List Rec := [(0x8c00d020940c0201017002c08c00d020948e0a01817802e, 0, 0), (0x108621034a0a00814802c02b108621034a0a40815803802e, 0, 0x1), (0x10450808404044810011804710452a0a4240c4890013804e, 0, 0), (0x10450909090210200203800030c70d0d4942142042078010, 0, 0), (0x20002200404864805804409128042a08484a64a05a040030, 0, 0), (0x288226060208a0080000408038c327070308b00900100040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2184 : datOK FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 EL_2184 A_2184 = true := by
  decide +kernel
theorem n_2184 : A_2184.Nodup := by
  decide +kernel
def X_2184 : List (List Rec × ℕ) := (startsN Q PA_2184 LIM_2184 GD_2184 7 A_2184).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2184_0 : (X_2184.drop 0).all (fun c => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 c.1 c.2) = true := by
  decide +kernel
theorem s_2184 : (startsN Q PA_2184 LIM_2184 GD_2184 7 A_2184).all (fun l => !goN Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 l 0) = true :=
  starts_of Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 A_2184 R_2184_0
theorem e2184 : LB FU GOAL cols M_2184 8 :=
  entry FU GOAL cols Q M_2184 PA_2184 Tg_2184 Tn_2184 LIM_2184 GD_2184 7 EL_2184 A_2184 ⟨e2175, trivial⟩ d_2184 n_2184 s_2184
def PA_1727 : ℕ := 0x8200618004080
def Tg_1727 : ℕ := 0x4900000000082006180050a0
def Tn_1727 : ℕ := 0x200022000008201679044890000000000000000000000000
def LIM_1727 : ℕ := 0
def GD_1727 : ℕ := 0
def EL_1727 : List (ℕ × ℕ) := []
def A_1727 : List Rec := [(0x1621000800410000000000000600005080, 0, 0), (0x411040000480000000008200618001020, 0, 0), (0x20000008001268004000000000000008000618005020, 0, 0), (0x200022000008200000004080490000000008200000004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1727 : datOK FU GOAL cols Q M_1727 PA_1727 Tg_1727 Tn_1727 LIM_1727 GD_1727 3 EL_1727 A_1727 = true := by
  decide +kernel
theorem n_1727 : A_1727.Nodup := by
  decide +kernel
def X_1727 : List (List Rec × ℕ) := (startsN Q PA_1727 LIM_1727 GD_1727 3 A_1727).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1727_0 : (X_1727.drop 0).all (fun c => !goN Q M_1727 PA_1727 Tg_1727 Tn_1727 LIM_1727 GD_1727 3 c.1 c.2) = true :=
  allF Q M_1727 PA_1727 Tg_1727 Tn_1727 LIM_1727 GD_1727 3 (by decide +kernel)
theorem s_1727 : (startsN Q PA_1727 LIM_1727 GD_1727 3 A_1727).all (fun l => !goN Q M_1727 PA_1727 Tg_1727 Tn_1727 LIM_1727 GD_1727 3 l 0) = true :=
  starts_of Q M_1727 PA_1727 Tg_1727 Tn_1727 LIM_1727 GD_1727 3 A_1727 R_1727_0
theorem e1727 : LB FU GOAL cols M_1727 4 :=
  entry FU GOAL cols Q M_1727 PA_1727 Tg_1727 Tn_1727 LIM_1727 GD_1727 3 EL_1727 A_1727 trivial d_1727 n_1727 s_1727
def PA_1970 : ℕ := 0x4900000000082006180050a0
def Tg_1970 : ℕ := 0x4900000000082006180050a0
def Tn_1970 : ℕ := 0x6d9266662228a21e79045cb8000000000000000000000000
def LIM_1970 : ℕ := 0x10
def GD_1970 : ℕ := 0x10
def EL_1970 : List (ℕ × ℕ) := [(M_1727, 4)]
def A_1970 : List Rec := [(0x451040602020021621001c00410000000000000600005080, 0, 0), (0x4c8044220020800411041428480000000008200618001020, 0, 0), (0x49220222208001268005428000000000008000618005020, 0, 0), (0x2000220000082016790448904900000000082006180050a0, 0, 0x1), (0x6d9266662228a20800004080490000000008200000004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1970 : datOK FU GOAL cols Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 4 EL_1970 A_1970 = true := by
  decide +kernel
theorem n_1970 : A_1970.Nodup := by
  decide +kernel
def X_1970 : List (List Rec × ℕ) := (startsN Q PA_1970 LIM_1970 GD_1970 4 A_1970).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1970_0 : (X_1970.drop 0).all (fun c => !goN Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1970 : (startsN Q PA_1970 LIM_1970 GD_1970 4 A_1970).all (fun l => !goN Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 4 l 0) = true :=
  starts_of Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 4 A_1970 R_1970_0
theorem e1970 : LB FU GOAL cols M_1970 5 :=
  entry FU GOAL cols Q M_1970 PA_1970 Tg_1970 Tn_1970 LIM_1970 GD_1970 4 EL_1970 A_1970 ⟨e1727, trivial⟩ d_1970 n_1970 s_1970
def PA_2108 : ℕ := 0x210000440004100082000890
def Tg_2108 : ℕ := 0x210000440004100082000890
def Tn_2108 : ℕ := 0x210002440004320882000890000000000000000000000000
def LIM_2108 : ℕ := 0x10
def GD_2108 : ℕ := 0x10
def EL_2108 : List (ℕ × ℕ) := [(M_2107, 4)]
def A_2108 : List Rec := [(0x10000400004020080000800010000400004000080000880, 0, 0x1), (0x4100082000000200000440004100082000810, 0, 0), (0x200002000000200000000890210000000000000082000890, 0, 0), (0x210002440000220800000080210000440004100000000080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2108 : datOK FU GOAL cols Q M_2108 PA_2108 Tg_2108 Tn_2108 LIM_2108 GD_2108 4 EL_2108 A_2108 = true := by
  decide +kernel
theorem n_2108 : A_2108.Nodup := by
  decide +kernel
def X_2108 : List (List Rec × ℕ) := (startsN Q PA_2108 LIM_2108 GD_2108 4 A_2108).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2108_0 : (X_2108.drop 0).all (fun c => !goN Q M_2108 PA_2108 Tg_2108 Tn_2108 LIM_2108 GD_2108 4 c.1 c.2) = true := by
  decide +kernel
theorem s_2108 : (startsN Q PA_2108 LIM_2108 GD_2108 4 A_2108).all (fun l => !goN Q M_2108 PA_2108 Tg_2108 Tn_2108 LIM_2108 GD_2108 4 l 0) = true :=
  starts_of Q M_2108 PA_2108 Tg_2108 Tn_2108 LIM_2108 GD_2108 4 A_2108 R_2108_0
theorem e2108 : LB FU GOAL cols M_2108 5 :=
  entry FU GOAL cols Q M_2108 PA_2108 Tg_2108 Tn_2108 LIM_2108 GD_2108 4 EL_2108 A_2108 ⟨e2107, trivial⟩ d_2108 n_2108 s_2108
def PA_2132 : ℕ := 0x6d925555998e3836db0458b0
def Tg_2132 : ℕ := 0x6d925555998e3836db0458b0
def Tn_2132 : ℕ := 0x6d927777bbaeba3efb865cb8000000000000000000000000
def LIM_2132 : ℕ := 0x94a31
def GD_2132 : ℕ := 0x84210
def EL_2132 : List (ℕ × ℕ) := [(M_2131, 6), (M_2123, 6), (M_1970, 5), (M_2108, 5)]
def A_2132 : List Rec := [(0x45105070b0a40a16a1801c00451050509084081681005880, 0, 0x1), (0x4c80552299208824118614284c8055009908282619041020, 0x8000, 0), (0x4923133aa8a00126882542804921111888a001658005020, 0x8000, 0x20), (0x111199861820828200002492555599861830c3040810, 0x400, 0), (0x20002200000820167904489069000000888a2836db0458b0, 0, 0), (0x6d9266662228a208000040806d925555110c300000004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2132 : datOK FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 7 EL_2132 A_2132 = true := by
  decide +kernel
theorem n_2132 : A_2132.Nodup := by
  decide +kernel
def X_2132 : List (List Rec × ℕ) := (startsN Q PA_2132 LIM_2132 GD_2132 7 A_2132).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2132_0 : (X_2132.drop 0).all (fun c => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 7 c.1 c.2) = true :=
  allF Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 7 (by decide +kernel)
theorem s_2132 : (startsN Q PA_2132 LIM_2132 GD_2132 7 A_2132).all (fun l => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 7 l 0) = true :=
  starts_of Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 7 A_2132 R_2132_0
theorem e2132 : LB FU GOAL cols M_2132 8 :=
  entry FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 7 EL_2132 A_2132 ⟨e2131, e2123, e1970, e2108, trivial⟩ d_2132 n_2132 s_2132
def PA_728 : ℕ := 0x248888ccd34db6fbef9f3f
def Tg_728 : ℕ := 0x248888ccd34db6fbef9f3f
def Tn_728 : ℕ := 0x926d9999ddd75df7ffffbf7f000000000000000000000000
def LIM_728 : ℕ := 0x10
def GD_728 : ℕ := 0x10
def EL_728 : List (ℕ × ℕ) := [(M_727, 7)]
def A_728 : List Rec := [(0x8228909094950956a5e83f000020808084910916a1e81f01, 0, 0x1), (0x24099009d50482415d7162c000088008c5048a619e7972e, 0, 0), (0x90241111c88200d368aa952b00240000c892419678eb972f, 0, 0), (0x926d8888445145c10479a347002488884451458020eb870f, 0, 0), (0x926d99999986182082e3800000248888ccc30c30c3e78810, 0, 0), (0x445145967904081100248888ccd34db6fb0c1831, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_728 : datOK FU GOAL cols Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 7 EL_728 A_728 = true := by
  decide +kernel
theorem n_728 : A_728.Nodup := by
  decide +kernel
def X_728 : List (List Rec × ℕ) := (startsN Q PA_728 LIM_728 GD_728 7 A_728).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_728_0 : (X_728.drop 0).all (fun c => !goN Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 7 c.1 c.2) = true := by
  decide +kernel
theorem s_728 : (startsN Q PA_728 LIM_728 GD_728 7 A_728).all (fun l => !goN Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 7 l 0) = true :=
  starts_of Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 7 A_728 R_728_0
theorem e728 : LB FU GOAL cols M_728 8 :=
  entry FU GOAL cols Q M_728 PA_728 Tg_728 Tn_728 LIM_728 GD_728 7 EL_728 A_728 ⟨e727, trivial⟩ d_728 n_728 s_728
def PA_2162 : ℕ := 0x210902cc00051608820028d0
def Tg_2162 : ℕ := 0x210902cc00051608820028d0
def Tn_2162 : ℕ := 0x210902cc00053708820028d0000000000000000000000000
def LIM_2162 : ℕ := 0x10
def GD_2162 : ℕ := 0x10
def EL_2162 : List (ℕ × ℕ) := [(M_2161, 5)]
def A_2162 : List Rec := [(0x10800c00005030080002800010800c00005020080002880, 0, 0x1), (0x900880001050000002040000902880001060800002040, 0, 0), (0x900880004100082000000200900cc0005140082000810, 0, 0), (0x200002000001250000000890210002880001040082000890, 0, 0), (0x2100024400002208000000802109024400041208000020c0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2162 : datOK FU GOAL cols Q M_2162 PA_2162 Tg_2162 Tn_2162 LIM_2162 GD_2162 5 EL_2162 A_2162 = true := by
  decide +kernel
theorem n_2162 : A_2162.Nodup := by
  decide +kernel
def X_2162 : List (List Rec × ℕ) := (startsN Q PA_2162 LIM_2162 GD_2162 5 A_2162).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2162_0 : (X_2162.drop 0).all (fun c => !goN Q M_2162 PA_2162 Tg_2162 Tn_2162 LIM_2162 GD_2162 5 c.1 c.2) = true := by
  decide +kernel
theorem s_2162 : (startsN Q PA_2162 LIM_2162 GD_2162 5 A_2162).all (fun l => !goN Q M_2162 PA_2162 Tg_2162 Tn_2162 LIM_2162 GD_2162 5 l 0) = true :=
  starts_of Q M_2162 PA_2162 Tg_2162 Tn_2162 LIM_2162 GD_2162 5 A_2162 R_2162_0
theorem e2162 : LB FU GOAL cols M_2162 6 :=
  entry FU GOAL cols Q M_2162 PA_2162 Tg_2162 Tn_2162 LIM_2162 GD_2162 5 EL_2162 A_2162 ⟨e2161, trivial⟩ d_2162 n_2162 s_2162
def PA_2168 : ℕ := 0x6b49cecc1565be28871428d0
def Tg_2168 : ℕ := 0x6b49cecc1565be28871428d0
def Tn_2168 : ℕ := 0x6b49cecc1575ff2c97552ad4000000000000000000000000
def LIM_2168 : ℕ := 0x10
def GD_2168 : ℕ := 0x10
def EL_2168 : List (ℕ × ℕ) := [(M_2162, 6)]
def A_2168 : List Rec := [(0x4308c0c014350b0485402a004308c0c014250a0085002880, 0, 0), (0x4a40cc001570c824155502044a40cc001560a82005140000, 0x1, 0), (0x2498888045145000451224402498a880461860804102040, 0, 0), (0x249888811041820824100002249cccc15451c2083040810, 0, 0), (0x20000200045165041104089069008a8804412c2083040890, 0, 0), (0x690046440020a208000000806b4946441124b208041020c0, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2168 : datOK FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 EL_2168 A_2168 = true := by
  decide +kernel
theorem n_2168 : A_2168.Nodup := by
  decide +kernel
def X_2168 : List (List Rec × ℕ) := (startsN Q PA_2168 LIM_2168 GD_2168 6 A_2168).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2168_0 : (X_2168.drop 0).all (fun c => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 c.1 c.2) = true := by
  decide +kernel
theorem s_2168 : (startsN Q PA_2168 LIM_2168 GD_2168 6 A_2168).all (fun l => !goN Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 l 0) = true :=
  starts_of Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 A_2168 R_2168_0
theorem e2168 : LB FU GOAL cols M_2168 7 :=
  entry FU GOAL cols Q M_2168 PA_2168 Tg_2168 Tn_2168 LIM_2168 GD_2168 6 EL_2168 A_2168 ⟨e2162, trivial⟩ d_2168 n_2168 s_2168
def PA_1775 : ℕ := 0x22000000010020004081
def Tg_1775 : ℕ := 0x10022000000010020084081
def Tn_1775 : ℕ := 0x200022004009259268004891000000000000000000000000
def LIM_1775 : ℕ := 0x10
def GD_1775 : ℕ := 0x10
def EL_1775 : List (ℕ × ℕ) := [(M_1766, 4)]
def A_1775 : List Rec := [(0x1011220000800010000000000010020084081, 0, 0), (0x20004008009268004001000020000000010020084001, 0, 0x1), (0x4001058000000001000022000000010020080001, 0, 0), (0x200022000008200000004080010022000000000000004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1775 : datOK FU GOAL cols Q M_1775 PA_1775 Tg_1775 Tn_1775 LIM_1775 GD_1775 4 EL_1775 A_1775 = true := by
  decide +kernel
theorem n_1775 : A_1775.Nodup := by
  decide +kernel
def X_1775 : List (List Rec × ℕ) := (startsN Q PA_1775 LIM_1775 GD_1775 4 A_1775).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1775_0 : (X_1775.drop 0).all (fun c => !goN Q M_1775 PA_1775 Tg_1775 Tn_1775 LIM_1775 GD_1775 4 c.1 c.2) = true := by
  decide +kernel
theorem s_1775 : (startsN Q PA_1775 LIM_1775 GD_1775 4 A_1775).all (fun l => !goN Q M_1775 PA_1775 Tg_1775 Tn_1775 LIM_1775 GD_1775 4 l 0) = true :=
  starts_of Q M_1775 PA_1775 Tg_1775 Tn_1775 LIM_1775 GD_1775 4 A_1775 R_1775_0
theorem e1775 : LB FU GOAL cols M_1775 5 :=
  entry FU GOAL cols Q M_1775 PA_1775 Tg_1775 Tn_1775 LIM_1775 GD_1775 4 EL_1775 A_1775 ⟨e1766, trivial⟩ d_1775 n_1775 s_1775
def PA_1779 : ℕ := 0x22000008608018000000
def Tg_1779 : ℕ := 0x80022000008608018000020
def Tn_1779 : ℕ := 0x200022004048648058044091000000000000000000000000
def LIM_1779 : ℕ := 0
def GD_1779 : ℕ := 0
def EL_1779 : List (ℕ × ℕ) := []
def A_1779 : List Rec := [(0x40400010040000080000000008608018000020, 0, 0), (0x20004008008048004001000020000008408018000020, 0, 0), (0x4040448000000001000022000000408000000000, 0, 0), (0x200022000008200000004080080022000008200000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1779 : datOK FU GOAL cols Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 3 EL_1779 A_1779 = true := by
  decide +kernel
theorem n_1779 : A_1779.Nodup := by
  decide +kernel
def X_1779 : List (List Rec × ℕ) := (startsN Q PA_1779 LIM_1779 GD_1779 3 A_1779).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1779_0 : (X_1779.drop 0).all (fun c => !goN Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 3 c.1 c.2) = true :=
  allF Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 3 (by decide +kernel)
theorem s_1779 : (startsN Q PA_1779 LIM_1779 GD_1779 3 A_1779).all (fun l => !goN Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 3 l 0) = true :=
  starts_of Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 3 A_1779 R_1779_0
theorem e1779 : LB FU GOAL cols M_1779 4 :=
  entry FU GOAL cols Q M_1779 PA_1779 Tg_1779 Tn_1779 LIM_1779 GD_1779 3 EL_1779 A_1779 trivial d_1779 n_1779 s_1779
def PA_1781 : ℕ := 0x22000018618638004081
def Tg_1781 : ℕ := 0x4900220000186186380850a1
def Tn_1781 : ℕ := 0x200022004459659679044891000000000000000000000000
def LIM_1781 : ℕ := 0x94a31
def GD_1781 : ℕ := 0x84210
def EL_1781 : List (ℕ × ℕ) := [(M_1775, 5), (M_1772, 5), (M_1779, 4), (M_1727, 4)]
def A_1781 : List Rec := [(0x411011621000800410000000010010620085081, 0x400, 0), (0x450400411040000480000000018608618001020, 0x1, 0), (0x20004008009268004001000020000018418638085021, 0, 0x20), (0x4451458000000001000022000010418020080001, 0x8000, 0), (0x200022000008200000004080490022000008200000004080, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1781 : datOK FU GOAL cols Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 6 EL_1781 A_1781 = true := by
  decide +kernel
theorem n_1781 : A_1781.Nodup := by
  decide +kernel
def X_1781 : List (List Rec × ℕ) := (startsN Q PA_1781 LIM_1781 GD_1781 6 A_1781).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1781_0 : (X_1781.drop 0).all (fun c => !goN Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 6 c.1 c.2) = true :=
  allF Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 6 (by decide +kernel)
theorem s_1781 : (startsN Q PA_1781 LIM_1781 GD_1781 6 A_1781).all (fun l => !goN Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 6 l 0) = true :=
  starts_of Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 6 A_1781 R_1781_0
theorem e1781 : LB FU GOAL cols M_1781 7 :=
  entry FU GOAL cols Q M_1781 PA_1781 Tg_1781 Tn_1781 LIM_1781 GD_1781 6 EL_1781 A_1781 ⟨e1775, e1772, e1779, e1727, trivial⟩ d_1781 n_1781 s_1781
def PA_2159 : ℕ := 0x926d8888445145c10479a347
def Tg_2159 : ℕ := 0x926daaaa6671c7c924fba74f
def Tn_2159 : ℕ := 0x926d8888445145c10479a347000000000000000000000000
def LIM_2159 : ℕ := 0
def GD_2159 : ℕ := 0
def EL_2159 : List (ℕ × ℕ) := []
def A_2159 : List Rec := [(0x822880800411014004682300822880a02431034024e82701, 0, 0), (0x24088000450400004510204024088220470c08004f3870e, 0, 0), (0x90240000400000c10028810390242022621041c120eb870f, 0, 0), (0x926d88880000000000618000926d88884441040000e38000, 0, 0), (0x44514580000000010024aa884451458020080001, 0, 0), (0x924922222220824904102040, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2159 : datOK FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 EL_2159 A_2159 = true := by
  decide +kernel
theorem n_2159 : A_2159.Nodup := by
  decide +kernel
def X_2159 : List (List Rec × ℕ) := (startsN Q PA_2159 LIM_2159 GD_2159 5 A_2159).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2159_0 : (X_2159.drop 0).all (fun c => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 c.1 c.2) = true :=
  allF Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 (by decide +kernel)
theorem s_2159 : (startsN Q PA_2159 LIM_2159 GD_2159 5 A_2159).all (fun l => !goN Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 l 0) = true :=
  starts_of Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 A_2159 R_2159_0
theorem e2159 : LB FU GOAL cols M_2159 6 :=
  entry FU GOAL cols Q M_2159 PA_2159 Tg_2159 Tn_2159 LIM_2159 GD_2159 5 EL_2159 A_2159 trivial d_2159 n_2159 s_2159
def PA_566 : ℕ := 0x1041863808172f
def Tg_566 : ℕ := 0x1041863808172f
def Tn_566 : ℕ := 0x445145d77d1c3f7f000000000000000000000000
def LIM_566 : ℕ := 0x10
def GD_566 : ℕ := 0x10
def EL_566 : List (ℕ × ℕ) := [(M_557, 5)]
def A_566 : List Rec := [(0x411015625083f00000000000010010620081701, 0, 0), (0x45040041514162c00000000001040861800172e, 0, 0), (0x400000d36808152b00000000001041863808172f, 0, 0x1), (0x445145c10418234700000000001041802008070f, 0, 0), (0x4451459679040811000000000010418638081021, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_566 : datOK FU GOAL cols Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 5 EL_566 A_566 = true := by
  decide +kernel
theorem n_566 : A_566.Nodup := by
  decide +kernel
def X_566 : List (List Rec × ℕ) := (startsN Q PA_566 LIM_566 GD_566 5 A_566).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_566_0 : (X_566.drop 0).all (fun c => !goN Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 5 c.1 c.2) = true := by
  decide +kernel
theorem s_566 : (startsN Q PA_566 LIM_566 GD_566 5 A_566).all (fun l => !goN Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 5 l 0) = true :=
  starts_of Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 5 A_566 R_566_0
theorem e566 : LB FU GOAL cols M_566 6 :=
  entry FU GOAL cols Q M_566 PA_566 Tg_566 Tn_566 LIM_566 GD_566 5 EL_566 A_566 ⟨e557, trivial⟩ d_566 n_566 s_566
def PA_2181 : ℕ := 0x8c00d020940c0201017002c
def Tg_2181 : ℕ := 0x8c00d020948e0a01817802e
def Tn_2181 : ℕ := 0x8c00d020940c0201017002c000000000000000000000000
def LIM_2181 : ℕ := 0
def GD_2181 : ℕ := 0
def EL_2181 : List (ℕ × ℕ) := []
def A_2181 : List Rec := [(0x800102080000000002002800800102080840801803802e, 0, 0), (0x4008000040400000110004004008020040c0800013800e, 0, 0), (0x400900090000200003000000c00d000940002000078000, 0, 0), (0x4040001004000008000800084860a018040020, 0, 0), (0x8800402000080000000000008c005020108a00000100000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2181 : datOK FU GOAL cols Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 5 EL_2181 A_2181 = true := by
  decide +kernel
theorem n_2181 : A_2181.Nodup := by
  decide +kernel
def X_2181 : List (List Rec × ℕ) := (startsN Q PA_2181 LIM_2181 GD_2181 5 A_2181).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2181_0 : (X_2181.drop 0).all (fun c => !goN Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 5 c.1 c.2) = true :=
  allF Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 5 (by decide +kernel)
theorem s_2181 : (startsN Q PA_2181 LIM_2181 GD_2181 5 A_2181).all (fun l => !goN Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 5 l 0) = true :=
  starts_of Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 5 A_2181 R_2181_0
theorem e2181 : LB FU GOAL cols M_2181 6 :=
  entry FU GOAL cols Q M_2181 PA_2181 Tg_2181 Tn_2181 LIM_2181 GD_2181 5 EL_2181 A_2181 trivial d_2181 n_2181 s_2181
def PA_top : ℕ := 0xffffffffffffffffffffffff
def Tg_top : ℕ := 0xffffffffffffffffffffffff
def Tn_top : ℕ := 0xffffffffffffffffffffffff000000000000000000000000
def LIM_top : ℕ := 0x52949ce7294a31
def GD_top : ℕ := 0x42108421084210
def EL_top : List (ℕ × ℕ) := [(M_2185, 9), (M_2177, 9), (M_2184, 8), (M_2132, 8), (M_728, 8), (M_2168, 7), (M_1781, 7), (M_2179, 7), (M_2159, 6), (M_566, 6), (M_2181, 6)]
def A_top : List Rec := [(0xc738d0f0b4b50b56a5e83f00c738d0f0b4b50b56a5e87f81, 0x4000000000400, 0x800000001), (0x4ec0dd229d70c82415d7162c4ec0dd229d78e8a61df7972e, 0x800000000, 0x4000000000000), (0x94b63133ea8a00d368aad52b94b63133ea9a41d778ebd72f, 0x2000000, 0x20), (0x926d8888445145c10479a347926daaaa6671c7c924fba74f, 0x8000, 0x10000000000), (0x926d99999986182082e38000b6ffddddddc71c30c3e78810, 0x200040000000, 0), (0x2000220044596596790448916924aa88ccdb6db6fb0c58b1, 0, 0x40000000), (0x6d9266662228a20800004080ffdb7777332cb249041060c0, 0x200000100000, 0)]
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
theorem R_top_s0_5 : (X_top_s0.drop 13).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_4 : ((X_top_s0.drop 12).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_4 : (X_top_s0.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 12 1 C_top_s0_4 R_top_s0_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_3 : ((X_top_s0.drop 10).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_3 : (X_top_s0.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 10 2 C_top_s0_3 R_top_s0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_2 : ((X_top_s0.drop 8).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_2 : (X_top_s0.drop 8).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 8 2 C_top_s0_2 R_top_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_1 : ((X_top_s0.drop 7).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_1 : (X_top_s0.drop 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 7 1 C_top_s0_1 R_top_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_0 : ((X_top_s0.drop 0).take 7).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_0 : (X_top_s0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 0 7 C_top_s0_0 R_top_s0_1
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
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e2185, e2177, e2184, e2132, e728, e2168, e1781, e2179, e2159, e566, e2181, trivial⟩ d_top n_top s_top
def wit : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [12, 2]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 8]⟩], 17⟩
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
end PEqualNP.Outside.V_meta_111050__k11
theorem PEqualNP.Outside.V_meta_111050__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059696016961095189068300288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365574059696016961095189068300288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_111050__k11.upper, PEqualNP.Outside.V_meta_111050__k11.lower⟩
