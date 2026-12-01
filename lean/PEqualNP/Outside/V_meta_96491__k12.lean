import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_96491__k12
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
def M_2096 : ℕ := 0xd18169bea46bd3a70ffd3a10f981209c804383060d783000
def M_2123 : ℕ := 0x798600f221c210a7701d3274798600d400c20087311c3470
def M_1880 : ℕ := 0x198600222142008730091234018600040042008530000010
def M_1934 : ℕ := 0x99e6492ea563cf8734891a3481e6000c84634e8530000810
def M_1394 : ℕ := 0x618600f2218010a740142040018600d40080008300040000
def M_1448 : ℕ := 0xe1e779f725a9d3a74a14204001e730d504a0c18302040000
def M_2150 : ℕ := 0x8061790d8429cf000fe00d80806130098421cf000e600980
def M_718 : ℕ := 0x1800000880420c0035e91fb4780000000000080025581d70
def M_1688 : ℕ := 0x600130d1008810204b7425c078001040000000000b3c24e0
def M_2177 : ℕ := 0xf9e779ffa5ebdfa77ffd3ff4f9e730dd84e3cf873f7c3df0
def M_1133 : ℕ := 0x878049266421c38700000000078049266000000000000000
def M_1376 : ℕ := 0xc781edb66439d3a70a1420000781edb66018912200000000
def M_1862 : ℕ := 0x9780492eec67c3c704891a108780492ee847024400810200
def M_2078 : ℕ := 0x8601ed0ccc3dc3400fe2c8008601ed08880d83000ce0c000
def M_2104 : ℕ := 0x16818ca8e876904305fbda107c010ca06014904205db9200
def M_2102 : ℕ := 0x4701e4ba4c5d10e40b7fe000fa00c02a48591064093b6000
def M_2105 : ℕ := 0xd781edbeec7fd3e70ffffa10ff81edbee85f93660dfbf200
def M_1214 : ℕ := 0x87fe49266721c3870000000007fe49266720408100000000
def M_1940 : ℕ := 0xf7e402a4f450cdcb0090024822a402a4f4104cc90010004
def M_1205 : ℕ := 0x81e649262521c3870000000001e600040420408100000000
def M_484 : ℕ := 0x1800000888460c58b4891a340000000000040850a0810a14
def M_1943 : ℕ := 0x9ffe492eef67cfdfb4891a3487fe492eef674eddb0810a14
def M_1456 : ℕ := 0x26ff9ee173b0b0034010004004550ca173b0b00340000000
def M_968 : ℕ := 0x6001b6d1109830204a142040000092400018302042040000
def M_1457 : ℕ := 0xe7fffff777b9f3a74a14204007fffff777b8f1a342040000
def M_2185 : ℕ := 0x3eff9ee9fbf6bc5bf5fbdfff7c550ca173b4b853e5db9f7e
def M_2183 : ℕ := 0x6f7ff6fb5fdd3cfcfb7fe5effa2ad26a4f5934ecdb3f64ed
def M_2132 : ℕ := 0x798600f221c210a7701d3274798600f663d230e7f11f367c
def M_2159 : ℕ := 0x8679ff0dde3def588fe2cd8b8679ff099c2dcf180ee0c983
def cols : List ℕ := [0x3eff9ee9fbf6bc5bf5fbdfff7c550ca173b4b853e5db9f7e, 0x6f7ff6fb5fdd3cfcfb7fe5effa2ad26a4f5934ecdb3f64ed, 0xf9e779ffa5ebdfa77ffd3ff4f9e730dd84e3cf873f7c3df0, 0x8679ff0dde3def588fe2cd8b8679ff099c2dcf180ee0c983, 0xd781edbeec7fd3e70ffffa10ff81edbee85f93660dfbf200, 0x9ffe492eef67cfdfb4891a3487fe492eef674eddb0810a14, 0xe7fffff777b9f3a74a14204007fffff777b8f1a342040000]
def target (x : Fin 7 → Bool) : Bool :=
  (9467980858926866804615960371360921599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def PA_2096 : ℕ := 0xd181209c804383060d783000
def Tg_2096 : ℕ := 0xf981209c804383060d783000
def Tn_2096 : ℕ := 0xd18169bea46bd3a70ffd3a10000000000000000000000000
def LIM_2096 : ℕ := 0
def GD_2096 : ℕ := 0
def EL_2096 : List (ℕ × ℕ) := []
def A_2096 : List Rec := [(0x108108a8a062900305f91a10780100800000800205581000, 0, 0), (0x410160ba044910a40b7d2000f80000080041000409382000, 0, 0), (0x8001690c8429c3000fe0080080012008800183000c600000, 0, 0), (0x9180492ea463c38704891a108180000c8043020400000000, 0, 0), (0xc18169b62429d3a70a142000018120940000810200000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2096 : datOK FU GOAL cols Q M_2096 PA_2096 Tg_2096 Tn_2096 LIM_2096 GD_2096 6 EL_2096 A_2096 = true := by
  decide +kernel
theorem n_2096 : A_2096.Nodup := by
  decide +kernel
def X_2096 : List (List Rec × ℕ) := (startsN Q PA_2096 LIM_2096 GD_2096 6 A_2096).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2096_0 : (X_2096.drop 0).all (fun c => !goN Q M_2096 PA_2096 Tg_2096 Tn_2096 LIM_2096 GD_2096 6 c.1 c.2) = true :=
  allF Q M_2096 PA_2096 Tg_2096 Tn_2096 LIM_2096 GD_2096 6 (by decide +kernel)
theorem s_2096 : (startsN Q PA_2096 LIM_2096 GD_2096 6 A_2096).all (fun l => !goN Q M_2096 PA_2096 Tg_2096 Tn_2096 LIM_2096 GD_2096 6 l 0) = true :=
  starts_of Q M_2096 PA_2096 Tg_2096 Tn_2096 LIM_2096 GD_2096 6 A_2096 R_2096_0
theorem e2096 : LB FU GOAL cols M_2096 7 :=
  entry FU GOAL cols Q M_2096 PA_2096 Tg_2096 Tn_2096 LIM_2096 GD_2096 6 EL_2096 A_2096 trivial d_2096 n_2096 s_2096
def PA_2123 : ℕ := 0x798600d000c20087301c3070
def Tg_2123 : ℕ := 0x798600d400c20087311c3470
def Tn_2123 : ℕ := 0x798600f221c210a7701d3274000000000000000000000000
def LIM_2123 : ℕ := 0
def GD_2123 : ℕ := 0
def EL_2123 : List (ℕ × ℕ) := []
def A_2123 : List Rec := [(0x388600e021c2100370191274780400800080000321181470, 0, 0), (0x690600f201c010a4701d20647802004000400084111c2460, 0, 0), (0x518000b2204210a7001d3210798000940042000601183000, 0, 0), (0x198600222142008730091234018600040042008530000010, 0, 0), (0x618600f2218010a740142040018600d40080008300040000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2123 : datOK FU GOAL cols Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 EL_2123 A_2123 = true := by
  decide +kernel
theorem n_2123 : A_2123.Nodup := by
  decide +kernel
def X_2123 : List (List Rec × ℕ) := (startsN Q PA_2123 LIM_2123 GD_2123 5 A_2123).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2123_0 : (X_2123.drop 0).all (fun c => !goN Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 c.1 c.2) = true :=
  allF Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 (by decide +kernel)
theorem s_2123 : (startsN Q PA_2123 LIM_2123 GD_2123 5 A_2123).all (fun l => !goN Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 l 0) = true :=
  starts_of Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 A_2123 R_2123_0
theorem e2123 : LB FU GOAL cols M_2123 6 :=
  entry FU GOAL cols Q M_2123 PA_2123 Tg_2123 Tn_2123 LIM_2123 GD_2123 5 EL_2123 A_2123 trivial d_2123 n_2123 s_2123
def PA_1880 : ℕ := 0x18600000042008530000010
def Tg_1880 : ℕ := 0x18600040042008530000010
def Tn_1880 : ℕ := 0x198600222142008730091234000000000000000000000000
def LIM_1880 : ℕ := 0
def GD_1880 : ℕ := 0
def EL_1880 : List (ℕ × ℕ) := []
def A_1880 : List Rec := [(0x188600202142000330091234000400000000000120000010, 0, 0), (0x90600220140008430090024000200000040008410000000, 0, 0), (0x118000222042008700091210018000040042000400000000, 0, 0), (0x18600222100008700000000018600040000008100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1880 : datOK FU GOAL cols Q M_1880 PA_1880 Tg_1880 Tn_1880 LIM_1880 GD_1880 4 EL_1880 A_1880 = true := by
  decide +kernel
theorem n_1880 : A_1880.Nodup := by
  decide +kernel
def X_1880 : List (List Rec × ℕ) := (startsN Q PA_1880 LIM_1880 GD_1880 4 A_1880).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1880_0 : (X_1880.drop 0).all (fun c => !goN Q M_1880 PA_1880 Tg_1880 Tn_1880 LIM_1880 GD_1880 4 c.1 c.2) = true :=
  allF Q M_1880 PA_1880 Tg_1880 Tn_1880 LIM_1880 GD_1880 4 (by decide +kernel)
theorem s_1880 : (startsN Q PA_1880 LIM_1880 GD_1880 4 A_1880).all (fun l => !goN Q M_1880 PA_1880 Tg_1880 Tn_1880 LIM_1880 GD_1880 4 l 0) = true :=
  starts_of Q M_1880 PA_1880 Tg_1880 Tn_1880 LIM_1880 GD_1880 4 A_1880 R_1880_0
theorem e1880 : LB FU GOAL cols M_1880 5 :=
  entry FU GOAL cols Q M_1880 PA_1880 Tg_1880 Tn_1880 LIM_1880 GD_1880 4 EL_1880 A_1880 trivial d_1880 n_1880 s_1880
def PA_1934 : ℕ := 0x81e6000c84634e8530000810
def Tg_1934 : ℕ := 0x81e6000c84634e8530000810
def Tn_1934 : ℕ := 0x99e6492ea563cf8734891a34000000000000000000000000
def LIM_1934 : ℕ := 0x10
def GD_1934 : ℕ := 0x10
def EL_1934 : List (ℕ × ℕ) := [(M_1880, 5)]
def A_1934 : List Rec := [(0x18e60828a1628c0334891a34004400000020080120000810, 0, 0), (0x966402a05410c8430090024802200080441048410000000, 0, 0), (0x8060490c8421cf00048008008060000884214e0000000800, 0x1, 0), (0x9180492ea463c38704891a108180000c8043020400000000, 0, 0), (0x81e649262521c3870000000001e600040420408100000000, 0, 0)]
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
  entry FU GOAL cols Q M_1934 PA_1934 Tg_1934 Tn_1934 LIM_1934 GD_1934 5 EL_1934 A_1934 ⟨e1880, trivial⟩ d_1934 n_1934 s_1934
def PA_1394 : ℕ := 0x18600d00080008300040000
def Tg_1394 : ℕ := 0x18600d40080008300040000
def Tn_1394 : ℕ := 0x618600f2218010a740142040000000000000000000000000
def LIM_1394 : ℕ := 0
def GD_1394 : ℕ := 0
def EL_1394 : List (ℕ × ℕ) := []
def A_1394 : List Rec := [(0x208600e02180100340100040000400800080000300000000, 0, 0), (0x610600f2018010a440142040000200400000008000040000, 0, 0), (0x418000b2200010a700142000018000940000000200000000, 0, 0), (0x18600222100008700000000018600040000008100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1394 : datOK FU GOAL cols Q M_1394 PA_1394 Tg_1394 Tn_1394 LIM_1394 GD_1394 4 EL_1394 A_1394 = true := by
  decide +kernel
theorem n_1394 : A_1394.Nodup := by
  decide +kernel
def X_1394 : List (List Rec × ℕ) := (startsN Q PA_1394 LIM_1394 GD_1394 4 A_1394).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1394_0 : (X_1394.drop 0).all (fun c => !goN Q M_1394 PA_1394 Tg_1394 Tn_1394 LIM_1394 GD_1394 4 c.1 c.2) = true :=
  allF Q M_1394 PA_1394 Tg_1394 Tn_1394 LIM_1394 GD_1394 4 (by decide +kernel)
theorem s_1394 : (startsN Q PA_1394 LIM_1394 GD_1394 4 A_1394).all (fun l => !goN Q M_1394 PA_1394 Tg_1394 Tn_1394 LIM_1394 GD_1394 4 l 0) = true :=
  starts_of Q M_1394 PA_1394 Tg_1394 Tn_1394 LIM_1394 GD_1394 4 A_1394 R_1394_0
theorem e1394 : LB FU GOAL cols M_1394 5 :=
  entry FU GOAL cols Q M_1394 PA_1394 Tg_1394 Tn_1394 LIM_1394 GD_1394 4 EL_1394 A_1394 trivial d_1394 n_1394 s_1394
def PA_1448 : ℕ := 0x1e730d504a0c18302040000
def Tg_1448 : ℕ := 0x1e730d504a0c18302040000
def Tn_1448 : ℕ := 0xe1e779f725a9d3a74a142040000000000000000000000000
def LIM_1448 : ℕ := 0x10
def GD_1448 : ℕ := 0x10
def EL_1448 : List (ℕ × ℕ) := [(M_1394, 5)]
def A_1448 : List Rec := [(0x20e718e121a09003401000400045008100a0800300000000, 0, 0), (0x616770f3058910a44a142040002210400400008002040000, 0, 0), (0x806179050429c3000a000000006130010420c10002000000, 0x1, 0), (0xc18169b62429d3a70a142000018120940000810200000000, 0, 0), (0x81e649262521c3870000000001e600040420408100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1448 : datOK FU GOAL cols Q M_1448 PA_1448 Tg_1448 Tn_1448 LIM_1448 GD_1448 5 EL_1448 A_1448 = true := by
  decide +kernel
theorem n_1448 : A_1448.Nodup := by
  decide +kernel
def X_1448 : List (List Rec × ℕ) := (startsN Q PA_1448 LIM_1448 GD_1448 5 A_1448).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1448_0 : (X_1448.drop 0).all (fun c => !goN Q M_1448 PA_1448 Tg_1448 Tn_1448 LIM_1448 GD_1448 5 c.1 c.2) = true := by
  decide +kernel
theorem s_1448 : (startsN Q PA_1448 LIM_1448 GD_1448 5 A_1448).all (fun l => !goN Q M_1448 PA_1448 Tg_1448 Tn_1448 LIM_1448 GD_1448 5 l 0) = true :=
  starts_of Q M_1448 PA_1448 Tg_1448 Tn_1448 LIM_1448 GD_1448 5 A_1448 R_1448_0
theorem e1448 : LB FU GOAL cols M_1448 6 :=
  entry FU GOAL cols Q M_1448 PA_1448 Tg_1448 Tn_1448 LIM_1448 GD_1448 5 EL_1448 A_1448 ⟨e1394, trivial⟩ d_1448 n_1448 s_1448
def PA_2150 : ℕ := 0x806130098421cf000e600980
def Tg_2150 : ℕ := 0x806130098421cf000e600980
def Tn_2150 : ℕ := 0x8061790d8429cf000fe00d80000000000000000000000000
def LIM_2150 : ℕ := 0
def GD_2150 : ℕ := 0
def EL_2150 : List (ℕ × ℕ) := []
def A_2150 : List Rec := [(0x61180980208c0005e00d80004100010020880004400900, 0, 0), (0x61700904090c000b60058080201008040104000a200080, 0, 0), (0x8001690c8429c3000fe0080080012008800183000c600000, 0, 0), (0x8060490c8421cf00048008008060000884214e0000000800, 0, 0), (0x806179050429c3000a000000006130010420c10002000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2150 : datOK FU GOAL cols Q M_2150 PA_2150 Tg_2150 Tn_2150 LIM_2150 GD_2150 4 EL_2150 A_2150 = true := by
  decide +kernel
theorem n_2150 : A_2150.Nodup := by
  decide +kernel
def X_2150 : List (List Rec × ℕ) := (startsN Q PA_2150 LIM_2150 GD_2150 4 A_2150).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2150_0 : (X_2150.drop 0).all (fun c => !goN Q M_2150 PA_2150 Tg_2150 Tn_2150 LIM_2150 GD_2150 4 c.1 c.2) = true :=
  allF Q M_2150 PA_2150 Tg_2150 Tn_2150 LIM_2150 GD_2150 4 (by decide +kernel)
theorem s_2150 : (startsN Q PA_2150 LIM_2150 GD_2150 4 A_2150).all (fun l => !goN Q M_2150 PA_2150 Tg_2150 Tn_2150 LIM_2150 GD_2150 4 l 0) = true :=
  starts_of Q M_2150 PA_2150 Tg_2150 Tn_2150 LIM_2150 GD_2150 4 A_2150 R_2150_0
theorem e2150 : LB FU GOAL cols M_2150 5 :=
  entry FU GOAL cols Q M_2150 PA_2150 Tg_2150 Tn_2150 LIM_2150 GD_2150 4 EL_2150 A_2150 trivial d_2150 n_2150 s_2150
def PA_718 : ℕ := 0x180000000000080025481d30
def Tg_718 : ℕ := 0x780000000000080025581d70
def Tn_718 : ℕ := 0x1800000880420c0035e91fb4000000000000000000000000
def LIM_718 : ℕ := 0
def GD_718 : ℕ := 0
def EL_718 : List (ℕ × ℕ) := []
def A_718 : List Rec := [(0x800000800400c00316905a4780000000000000001180460, 0, 0), (0x880000c0005e00d80000000000000080004400900, 0, 0), (0x100000088042000005e91a10780000000000000005581000, 0, 0), (0x1800000880420c0034891a34000000000000080020000810, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_718 : datOK FU GOAL cols Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 3 EL_718 A_718 = true := by
  decide +kernel
theorem n_718 : A_718.Nodup := by
  decide +kernel
def X_718 : List (List Rec × ℕ) := (startsN Q PA_718 LIM_718 GD_718 3 A_718).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_718_0 : (X_718.drop 0).all (fun c => !goN Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 3 c.1 c.2) = true :=
  allF Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 3 (by decide +kernel)
theorem s_718 : (startsN Q PA_718 LIM_718 GD_718 3 A_718).all (fun l => !goN Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 3 l 0) = true :=
  starts_of Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 3 A_718 R_718_0
theorem e718 : LB FU GOAL cols M_718 4 :=
  entry FU GOAL cols Q M_718 PA_718 Tg_718 Tn_718 LIM_718 GD_718 3 EL_718 A_718 trivial d_718 n_718 s_718
def PA_1688 : ℕ := 0x60001040000000000b3424c0
def Tg_1688 : ℕ := 0x78001040000000000b3c24e0
def Tn_1688 : ℕ := 0x600130d1008810204b7425c0000000000000000000000000
def LIM_1688 : ℕ := 0
def GD_1688 : ℕ := 0
def EL_1688 : List (ℕ × ℕ) := []
def A_1688 : List Rec := [(0x200110c100801000417005c0780000000000000001180460, 0, 0), (0x13001000800000b60058000001000000000000a200080, 0, 0), (0x40012090000810200b742000780000000000000009382000, 0, 0), (0x600130d1008810204a142040000010400000000002040000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1688 : datOK FU GOAL cols Q M_1688 PA_1688 Tg_1688 Tn_1688 LIM_1688 GD_1688 3 EL_1688 A_1688 = true := by
  decide +kernel
theorem n_1688 : A_1688.Nodup := by
  decide +kernel
def X_1688 : List (List Rec × ℕ) := (startsN Q PA_1688 LIM_1688 GD_1688 3 A_1688).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1688_0 : (X_1688.drop 0).all (fun c => !goN Q M_1688 PA_1688 Tg_1688 Tn_1688 LIM_1688 GD_1688 3 c.1 c.2) = true :=
  allF Q M_1688 PA_1688 Tg_1688 Tn_1688 LIM_1688 GD_1688 3 (by decide +kernel)
theorem s_1688 : (startsN Q PA_1688 LIM_1688 GD_1688 3 A_1688).all (fun l => !goN Q M_1688 PA_1688 Tg_1688 Tn_1688 LIM_1688 GD_1688 3 l 0) = true :=
  starts_of Q M_1688 PA_1688 Tg_1688 Tn_1688 LIM_1688 GD_1688 3 A_1688 R_1688_0
theorem e1688 : LB FU GOAL cols M_1688 4 :=
  entry FU GOAL cols Q M_1688 PA_1688 Tg_1688 Tn_1688 LIM_1688 GD_1688 3 EL_1688 A_1688 trivial d_1688 n_1688 s_1688
def PA_2177 : ℕ := 0xf9e730dd84e3cf873f7c3df0
def Tg_2177 : ℕ := 0xf9e730dd84e3cf873f7c3df0
def Tn_2177 : ℕ := 0xf9e779ffa5ebdfa77ffd3ff4000000000000000000000000
def LIM_2177 : ℕ := 0x529394a51
def GD_2177 : ℕ := 0x421084210
def EL_2177 : List (ℕ × ℕ) := [(M_2096, 7), (M_2123, 6), (M_1934, 6), (M_1448, 6), (M_2150, 5), (M_718, 4), (M_1688, 4)]
def A_2177 : List Rec := [(0x38e718e9a1e29c0375f91ff47845008100a0880325581d70, 0, 0x2000000), (0x696770fb05c91ca47b7d25e4f8221048044104841b3c24e0, 0, 0x40000000), (0x8061790d8429cf000fe00d80806130098421cf000e600980, 0x20, 0x100000), (0xd18169bea46bd3a70ffd3a10f981209c804383060d783000, 0, 0x1), (0x99e6492ea563cf8734891a3481e6000c84634e8530000810, 0x40000000, 0x400), (0xe1e779f725a9d3a74a14204001e730d504a0c18302040000, 0x2000000, 0x8000)]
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
  entry FU GOAL cols Q M_2177 PA_2177 Tg_2177 Tn_2177 LIM_2177 GD_2177 8 EL_2177 A_2177 ⟨e2096, e2123, e1934, e1448, e2150, e718, e1688, trivial⟩ d_2177 n_2177 s_2177
def PA_1133 : ℕ := 0x78049266000000000000000
def Tg_1133 : ℕ := 0x78049266000000000000000
def Tn_1133 : ℕ := 0x878049266421c38700000000000000000000000000000000
def LIM_1133 : ℕ := 0
def GD_1133 : ℕ := 0
def EL_1133 : List (ℕ × ℕ) := []
def A_1133 : List Rec := [(0x68008206020800300000000040008206000000000000000, 0, 0), (0x70040224401008400000000020040224000000000000000, 0, 0), (0x818049262421c38700000000018000040000000000000000, 0, 0), (0x860049044421c30000000000060049000000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1133 : datOK FU GOAL cols Q M_1133 PA_1133 Tg_1133 Tn_1133 LIM_1133 GD_1133 5 EL_1133 A_1133 = true := by
  decide +kernel
theorem n_1133 : A_1133.Nodup := by
  decide +kernel
def X_1133 : List (List Rec × ℕ) := (startsN Q PA_1133 LIM_1133 GD_1133 5 A_1133).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1133_0 : (X_1133.drop 0).all (fun c => !goN Q M_1133 PA_1133 Tg_1133 Tn_1133 LIM_1133 GD_1133 5 c.1 c.2) = true :=
  allF Q M_1133 PA_1133 Tg_1133 Tn_1133 LIM_1133 GD_1133 5 (by decide +kernel)
theorem s_1133 : (startsN Q PA_1133 LIM_1133 GD_1133 5 A_1133).all (fun l => !goN Q M_1133 PA_1133 Tg_1133 Tn_1133 LIM_1133 GD_1133 5 l 0) = true :=
  starts_of Q M_1133 PA_1133 Tg_1133 Tn_1133 LIM_1133 GD_1133 5 A_1133 R_1133_0
theorem e1133 : LB FU GOAL cols M_1133 6 :=
  entry FU GOAL cols Q M_1133 PA_1133 Tg_1133 Tn_1133 LIM_1133 GD_1133 5 EL_1133 A_1133 trivial d_1133 n_1133 s_1133
def PA_1376 : ℕ := 0x781edb66018912200000000
def Tg_1376 : ℕ := 0x781edb66018912200000000
def Tn_1376 : ℕ := 0xc781edb66439d3a70a142000000000000000000000000000
def LIM_1376 : ℕ := 0x10
def GD_1376 : ℕ := 0x10
def EL_1376 : List (ℕ × ℕ) := [(M_1133, 6)]
def A_1376 : List Rec := [(0x6818ca0603090030010000004010ca06010900200000000, 0, 0), (0x4701e4b2441910a40a1420000200c0224018102000000000, 0, 0), (0xc18169b62429d3a70a142000018120940000810200000000, 0, 0), (0x8601ed044439c3000a0000000601ed000008810000000000, 0, 0), (0x878049266421c38700000000078049266000000000000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1376 : datOK FU GOAL cols Q M_1376 PA_1376 Tg_1376 Tn_1376 LIM_1376 GD_1376 6 EL_1376 A_1376 = true := by
  decide +kernel
theorem n_1376 : A_1376.Nodup := by
  decide +kernel
def X_1376 : List (List Rec × ℕ) := (startsN Q PA_1376 LIM_1376 GD_1376 6 A_1376).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1376_0 : (X_1376.drop 0).all (fun c => !goN Q M_1376 PA_1376 Tg_1376 Tn_1376 LIM_1376 GD_1376 6 c.1 c.2) = true := by
  decide +kernel
theorem s_1376 : (startsN Q PA_1376 LIM_1376 GD_1376 6 A_1376).all (fun l => !goN Q M_1376 PA_1376 Tg_1376 Tn_1376 LIM_1376 GD_1376 6 l 0) = true :=
  starts_of Q M_1376 PA_1376 Tg_1376 Tn_1376 LIM_1376 GD_1376 6 A_1376 R_1376_0
theorem e1376 : LB FU GOAL cols M_1376 7 :=
  entry FU GOAL cols Q M_1376 PA_1376 Tg_1376 Tn_1376 LIM_1376 GD_1376 6 EL_1376 A_1376 ⟨e1133, trivial⟩ d_1376 n_1376 s_1376
def PA_1862 : ℕ := 0x8780492ee847024400810200
def Tg_1862 : ℕ := 0x8780492ee847024400810200
def Tn_1862 : ℕ := 0x9780492eec67c3c704891a10000000000000000000000000
def LIM_1862 : ℕ := 0x10
def GD_1862 : ℕ := 0x10
def EL_1862 : List (ℕ × ℕ) := [(M_1133, 6)]
def A_1862 : List Rec := [(0x16800828e866804304891a10040008206004004000810200, 0, 0), (0x700402a4c4500c4000900008200402a4841004400010000, 0, 0), (0x9180492ea463c38704891a108180000c8043020400000000, 0, 0), (0x8600490ccc25c34004800800860049088805020000800000, 0, 0), (0x878049266421c38700000000078049266000000000000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1862 : datOK FU GOAL cols Q M_1862 PA_1862 Tg_1862 Tn_1862 LIM_1862 GD_1862 6 EL_1862 A_1862 = true := by
  decide +kernel
theorem n_1862 : A_1862.Nodup := by
  decide +kernel
def X_1862 : List (List Rec × ℕ) := (startsN Q PA_1862 LIM_1862 GD_1862 6 A_1862).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1862_0 : (X_1862.drop 0).all (fun c => !goN Q M_1862 PA_1862 Tg_1862 Tn_1862 LIM_1862 GD_1862 6 c.1 c.2) = true := by
  decide +kernel
theorem s_1862 : (startsN Q PA_1862 LIM_1862 GD_1862 6 A_1862).all (fun l => !goN Q M_1862 PA_1862 Tg_1862 Tn_1862 LIM_1862 GD_1862 6 l 0) = true :=
  starts_of Q M_1862 PA_1862 Tg_1862 Tn_1862 LIM_1862 GD_1862 6 A_1862 R_1862_0
theorem e1862 : LB FU GOAL cols M_1862 7 :=
  entry FU GOAL cols Q M_1862 PA_1862 Tg_1862 Tn_1862 LIM_1862 GD_1862 6 EL_1862 A_1862 ⟨e1133, trivial⟩ d_1862 n_1862 s_1862
def PA_2078 : ℕ := 0x8601ed08880d83000ce0c000
def Tg_2078 : ℕ := 0x8601ed08880d83000ce0c000
def Tn_2078 : ℕ := 0x8601ed0ccc3dc3400fe2c800000000000000000000000000
def LIM_2078 : ℕ := 0
def GD_2078 : ℕ := 0
def EL_2078 : List (ℕ × ℕ) := []
def A_2078 : List Rec := [(0x6018c08c834804005e2c80004010c000004800004c08000, 0, 0), (0x601e4084c1d00400b62c0008200c0080809000008204000, 0, 0), (0x8001690c8429c3000fe0080080012008800183000c600000, 0, 0), (0x8600490ccc25c34004800800860049088805020000800000, 0, 0), (0x8601ed044439c3000a0000000601ed000008810000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2078 : datOK FU GOAL cols Q M_2078 PA_2078 Tg_2078 Tn_2078 LIM_2078 GD_2078 4 EL_2078 A_2078 = true := by
  decide +kernel
theorem n_2078 : A_2078.Nodup := by
  decide +kernel
def X_2078 : List (List Rec × ℕ) := (startsN Q PA_2078 LIM_2078 GD_2078 4 A_2078).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2078_0 : (X_2078.drop 0).all (fun c => !goN Q M_2078 PA_2078 Tg_2078 Tn_2078 LIM_2078 GD_2078 4 c.1 c.2) = true :=
  allF Q M_2078 PA_2078 Tg_2078 Tn_2078 LIM_2078 GD_2078 4 (by decide +kernel)
theorem s_2078 : (startsN Q PA_2078 LIM_2078 GD_2078 4 A_2078).all (fun l => !goN Q M_2078 PA_2078 Tg_2078 Tn_2078 LIM_2078 GD_2078 4 l 0) = true :=
  starts_of Q M_2078 PA_2078 Tg_2078 Tn_2078 LIM_2078 GD_2078 4 A_2078 R_2078_0
theorem e2078 : LB FU GOAL cols M_2078 5 :=
  entry FU GOAL cols Q M_2078 PA_2078 Tg_2078 Tn_2078 LIM_2078 GD_2078 4 EL_2078 A_2078 trivial d_2078 n_2078 s_2078
def PA_2104 : ℕ := 0x14010ca06014904205db9200
def Tg_2104 : ℕ := 0x7c010ca06014904205db9200
def Tn_2104 : ℕ := 0x16818ca8e876904305fbda10000000000000000000000000
def LIM_2104 : ℕ := 0
def GD_2104 : ℕ := 0
def EL_2104 : List (ℕ × ℕ) := []
def A_2104 : List Rec := [(0x60184a848541040017bc0007800002040101040011b0000, 0, 0), (0x108108a8a062900305f91a10780100800000800205581000, 0, 0), (0x6018c08c834804005e2c80004010c000004800004c08000, 0, 0), (0x16800828e866804304891a10040008206004004000810200, 0, 0), (0x6818ca0603090030010000004010ca06010900200000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2104 : datOK FU GOAL cols Q M_2104 PA_2104 Tg_2104 Tn_2104 LIM_2104 GD_2104 4 EL_2104 A_2104 = true := by
  decide +kernel
theorem n_2104 : A_2104.Nodup := by
  decide +kernel
def X_2104 : List (List Rec × ℕ) := (startsN Q PA_2104 LIM_2104 GD_2104 4 A_2104).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2104_0 : (X_2104.drop 0).all (fun c => !goN Q M_2104 PA_2104 Tg_2104 Tn_2104 LIM_2104 GD_2104 4 c.1 c.2) = true :=
  allF Q M_2104 PA_2104 Tg_2104 Tn_2104 LIM_2104 GD_2104 4 (by decide +kernel)
theorem s_2104 : (startsN Q PA_2104 LIM_2104 GD_2104 4 A_2104).all (fun l => !goN Q M_2104 PA_2104 Tg_2104 Tn_2104 LIM_2104 GD_2104 4 l 0) = true :=
  starts_of Q M_2104 PA_2104 Tg_2104 Tn_2104 LIM_2104 GD_2104 4 A_2104 R_2104_0
theorem e2104 : LB FU GOAL cols M_2104 5 :=
  entry FU GOAL cols Q M_2104 PA_2104 Tg_2104 Tn_2104 LIM_2104 GD_2104 4 EL_2104 A_2104 trivial d_2104 n_2104 s_2104
def PA_2102 : ℕ := 0x4200c02a48591064093b6000
def Tg_2102 : ℕ := 0xfa00c02a48591064093b6000
def Tn_2102 : ℕ := 0x4701e4ba4c5d10e40b7fe000000000000000000000000000
def LIM_2102 : ℕ := 0
def GD_2102 : ℕ := 0
def EL_2102 : List (ℕ × ℕ) := []
def A_2102 : List Rec := [(0x60184a848541040017bc0007800002040101040011b0000, 0, 0), (0x410160ba044910a40b7d2000f80000080041000409382000, 0, 0), (0x601e4084c1d00400b62c0008200c0080809000008204000, 0, 0), (0x700402a4c4500c4000900008200402a4841004400010000, 0, 0), (0x4701e4b2441910a40a1420000200c0224018102000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2102 : datOK FU GOAL cols Q M_2102 PA_2102 Tg_2102 Tn_2102 LIM_2102 GD_2102 4 EL_2102 A_2102 = true := by
  decide +kernel
theorem n_2102 : A_2102.Nodup := by
  decide +kernel
def X_2102 : List (List Rec × ℕ) := (startsN Q PA_2102 LIM_2102 GD_2102 4 A_2102).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2102_0 : (X_2102.drop 0).all (fun c => !goN Q M_2102 PA_2102 Tg_2102 Tn_2102 LIM_2102 GD_2102 4 c.1 c.2) = true :=
  allF Q M_2102 PA_2102 Tg_2102 Tn_2102 LIM_2102 GD_2102 4 (by decide +kernel)
theorem s_2102 : (startsN Q PA_2102 LIM_2102 GD_2102 4 A_2102).all (fun l => !goN Q M_2102 PA_2102 Tg_2102 Tn_2102 LIM_2102 GD_2102 4 l 0) = true :=
  starts_of Q M_2102 PA_2102 Tg_2102 Tn_2102 LIM_2102 GD_2102 4 A_2102 R_2102_0
theorem e2102 : LB FU GOAL cols M_2102 5 :=
  entry FU GOAL cols Q M_2102 PA_2102 Tg_2102 Tn_2102 LIM_2102 GD_2102 4 EL_2102 A_2102 trivial d_2102 n_2102 s_2102
def PA_2105 : ℕ := 0xd781edbee85f93660dfbf200
def Tg_2105 : ℕ := 0xff81edbee85f93660dfbf200
def Tn_2105 : ℕ := 0xd781edbeec7fd3e70ffffa10000000000000000000000000
def LIM_2105 : ℕ := 0x2739c631
def GD_2105 : ℕ := 0x21084210
def EL_2105 : List (ℕ × ℕ) := [(M_1376, 7), (M_2096, 7), (M_1862, 7), (M_2078, 5), (M_2104, 5), (M_2102, 5)]
def A_2105 : List Rec := [(0x16818ca8e876904305fbda107c010ca06014904205db9200, 0, 0x100000), (0x4701e4ba4c5d10e40b7fe000fa00c02a48591064093b6000, 0, 0x2000000), (0xd18169bea46bd3a70ffd3a10f981209c804383060d783000, 0, 0x20), (0x8601ed0ccc3dc3400fe2c8008601ed08880d83000ce0c000, 0, 0x8000), (0x9780492eec67c3c704891a108780492ee847024400810200, 0, 0x400), (0xc781edb66439d3a70a1420000781edb66018912200000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2105 : datOK FU GOAL cols Q M_2105 PA_2105 Tg_2105 Tn_2105 LIM_2105 GD_2105 8 EL_2105 A_2105 = true := by
  decide +kernel
theorem n_2105 : A_2105.Nodup := by
  decide +kernel
def X_2105 : List (List Rec × ℕ) := (startsN Q PA_2105 LIM_2105 GD_2105 8 A_2105).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2105_0 : (X_2105.drop 0).all (fun c => !goN Q M_2105 PA_2105 Tg_2105 Tn_2105 LIM_2105 GD_2105 8 c.1 c.2) = true :=
  allF Q M_2105 PA_2105 Tg_2105 Tn_2105 LIM_2105 GD_2105 8 (by decide +kernel)
theorem s_2105 : (startsN Q PA_2105 LIM_2105 GD_2105 8 A_2105).all (fun l => !goN Q M_2105 PA_2105 Tg_2105 Tn_2105 LIM_2105 GD_2105 8 l 0) = true :=
  starts_of Q M_2105 PA_2105 Tg_2105 Tn_2105 LIM_2105 GD_2105 8 A_2105 R_2105_0
theorem e2105 : LB FU GOAL cols M_2105 9 :=
  entry FU GOAL cols Q M_2105 PA_2105 Tg_2105 Tn_2105 LIM_2105 GD_2105 8 EL_2105 A_2105 ⟨e1376, e2096, e1862, e2078, e2104, e2102, trivial⟩ d_2105 n_2105 s_2105
def PA_1214 : ℕ := 0x7fe49266720408100000000
def Tg_1214 : ℕ := 0x7fe49266720408100000000
def Tn_1214 : ℕ := 0x87fe49266721c38700000000000000000000000000000000
def LIM_1214 : ℕ := 0x10
def GD_1214 : ℕ := 0x10
def EL_1214 : List (ℕ × ℕ) := [(M_1133, 6)]
def A_1214 : List Rec := [(0x6fe08206320800300000000045408206320000100000000, 0, 0), (0x77e40224701008400000000022a40224700008000000000, 0, 0), (0x81e649262521c3870000000001e600040420408100000000, 0, 0), (0x867849044621c30000000000067849000420400000000000, 0, 0), (0x878049266421c38700000000078049266000000000000000, 0, 0x1)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1214 : datOK FU GOAL cols Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 6 EL_1214 A_1214 = true := by
  decide +kernel
theorem n_1214 : A_1214.Nodup := by
  decide +kernel
def X_1214 : List (List Rec × ℕ) := (startsN Q PA_1214 LIM_1214 GD_1214 6 A_1214).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1214_0 : (X_1214.drop 0).all (fun c => !goN Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 6 c.1 c.2) = true := by
  decide +kernel
theorem s_1214 : (startsN Q PA_1214 LIM_1214 GD_1214 6 A_1214).all (fun l => !goN Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 6 l 0) = true :=
  starts_of Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 6 A_1214 R_1214_0
theorem e1214 : LB FU GOAL cols M_1214 7 :=
  entry FU GOAL cols Q M_1214 PA_1214 Tg_1214 Tn_1214 LIM_1214 GD_1214 6 EL_1214 A_1214 ⟨e1133, trivial⟩ d_1214 n_1214 s_1214
def PA_1940 : ℕ := 0x22a402a4f4104cc90010004
def Tg_1940 : ℕ := 0x822a402a4f4104cc90010004
def Tn_1940 : ℕ := 0xf7e402a4f450cdcb0090024000000000000000000000000
def LIM_1940 : ℕ := 0
def GD_1940 : ℕ := 0
def EL_1940 : List (ℕ × ℕ) := []
def A_1940 : List Rec := [(0xe7e00284b440c58b0090024000000204300004080010004, 0, 0), (0x966402a05410c8430090024802200080441048410000000, 0, 0), (0x67840084e050c5880000000822840080c01040800000000, 0, 0), (0x700402a4c4500c4000900008200402a4841004400010000, 0, 0), (0x77e40224701008400000000022a40224700008000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1940 : datOK FU GOAL cols Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 4 EL_1940 A_1940 = true := by
  decide +kernel
theorem n_1940 : A_1940.Nodup := by
  decide +kernel
def X_1940 : List (List Rec × ℕ) := (startsN Q PA_1940 LIM_1940 GD_1940 4 A_1940).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1940_0 : (X_1940.drop 0).all (fun c => !goN Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 4 c.1 c.2) = true :=
  allF Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 4 (by decide +kernel)
theorem s_1940 : (startsN Q PA_1940 LIM_1940 GD_1940 4 A_1940).all (fun l => !goN Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 4 l 0) = true :=
  starts_of Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 4 A_1940 R_1940_0
theorem e1940 : LB FU GOAL cols M_1940 5 :=
  entry FU GOAL cols Q M_1940 PA_1940 Tg_1940 Tn_1940 LIM_1940 GD_1940 4 EL_1940 A_1940 trivial d_1940 n_1940 s_1940
def PA_1205 : ℕ := 0x1e600040420408100000000
def Tg_1205 : ℕ := 0x1e600040420408100000000
def Tn_1205 : ℕ := 0x81e649262521c38700000000000000000000000000000000
def LIM_1205 : ℕ := 0
def GD_1205 : ℕ := 0
def EL_1205 : List (ℕ × ℕ) := []
def A_1205 : List Rec := [(0xe608202120800300000000004400000020000100000000, 0, 0), (0x16640220501008400000000002200000400008000000000, 0, 0), (0x806049040421c30000000000006000000420400000000000, 0, 0), (0x818049262421c38700000000018000040000000000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1205 : datOK FU GOAL cols Q M_1205 PA_1205 Tg_1205 Tn_1205 LIM_1205 GD_1205 4 EL_1205 A_1205 = true := by
  decide +kernel
theorem n_1205 : A_1205.Nodup := by
  decide +kernel
def X_1205 : List (List Rec × ℕ) := (startsN Q PA_1205 LIM_1205 GD_1205 4 A_1205).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1205_0 : (X_1205.drop 0).all (fun c => !goN Q M_1205 PA_1205 Tg_1205 Tn_1205 LIM_1205 GD_1205 4 c.1 c.2) = true :=
  allF Q M_1205 PA_1205 Tg_1205 Tn_1205 LIM_1205 GD_1205 4 (by decide +kernel)
theorem s_1205 : (startsN Q PA_1205 LIM_1205 GD_1205 4 A_1205).all (fun l => !goN Q M_1205 PA_1205 Tg_1205 Tn_1205 LIM_1205 GD_1205 4 l 0) = true :=
  starts_of Q M_1205 PA_1205 Tg_1205 Tn_1205 LIM_1205 GD_1205 4 A_1205 R_1205_0
theorem e1205 : LB FU GOAL cols M_1205 5 :=
  entry FU GOAL cols Q M_1205 PA_1205 Tg_1205 Tn_1205 LIM_1205 GD_1205 4 EL_1205 A_1205 trivial d_1205 n_1205 s_1205
def PA_484 : ℕ := 0x40850a0810a14
def Tg_484 : ℕ := 0x40850a0810a14
def Tn_484 : ℕ := 0x1800000888460c58b4891a34000000000000000000000000
def LIM_484 : ℕ := 0
def GD_484 : ℕ := 0
def EL_484 : List (ℕ × ℕ) := []
def A_484 : List Rec := [(0x800000808440c58b0090024000000000000004080010004, 0, 0), (0x1800000880420c0034891a34000000000000080020000810, 0, 0), (0x888040c5884800800000000000004081000800800, 0, 0), (0x100000088846004004891a10000000000004004000810200, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_484 : datOK FU GOAL cols Q M_484 PA_484 Tg_484 Tn_484 LIM_484 GD_484 3 EL_484 A_484 = true := by
  decide +kernel
theorem n_484 : A_484.Nodup := by
  decide +kernel
def X_484 : List (List Rec × ℕ) := (startsN Q PA_484 LIM_484 GD_484 3 A_484).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_484_0 : (X_484.drop 0).all (fun c => !goN Q M_484 PA_484 Tg_484 Tn_484 LIM_484 GD_484 3 c.1 c.2) = true :=
  allF Q M_484 PA_484 Tg_484 Tn_484 LIM_484 GD_484 3 (by decide +kernel)
theorem s_484 : (startsN Q PA_484 LIM_484 GD_484 3 A_484).all (fun l => !goN Q M_484 PA_484 Tg_484 Tn_484 LIM_484 GD_484 3 l 0) = true :=
  starts_of Q M_484 PA_484 Tg_484 Tn_484 LIM_484 GD_484 3 A_484 R_484_0
theorem e484 : LB FU GOAL cols M_484 4 :=
  entry FU GOAL cols Q M_484 PA_484 Tg_484 Tn_484 LIM_484 GD_484 3 EL_484 A_484 trivial d_484 n_484 s_484
def PA_1943 : ℕ := 0x87fe492eef674eddb0810a14
def Tg_1943 : ℕ := 0x87fe492eef674eddb0810a14
def Tn_1943 : ℕ := 0x9ffe492eef67cfdfb4891a34000000000000000000000000
def LIM_1943 : ℕ := 0x2939ce31
def GD_1943 : ℕ := 0x21084210
def EL_1943 : List (ℕ × ℕ) := [(M_1214, 7), (M_1862, 7), (M_1940, 5), (M_1205, 5), (M_1880, 5), (M_484, 4)]
def A_1943 : List Rec := [(0x1efe0828eb668c5bb4891a340454082063240851a0810a14, 0, 0x2000000), (0xf7e402a4f450cdcb0090024822a402a4f4104cc90010004, 0, 0x400), (0x99e6492ea563cf8734891a3481e6000c84634e8530000810, 0, 0x108000), (0x8678490cce25cf5884800800867849088c254e1800800800, 0x100000, 0), (0x9780492eec67c3c704891a108780492ee847024400810200, 0, 0x20), (0x87fe49266721c3870000000007fe49266720408100000000, 0x2000000, 0x8001)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1943 : datOK FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 EL_1943 A_1943 = true := by
  decide +kernel
theorem n_1943 : A_1943.Nodup := by
  decide +kernel
def X_1943 : List (List Rec × ℕ) := (startsN Q PA_1943 LIM_1943 GD_1943 8 A_1943).map (fun l => (l, 0))
def X_1943_s0 : List (List Rec × ℕ) := kidsN Q M_1943 PA_1943 LIM_1943 GD_1943 7 (X_1943.getD 0 ([], 0)).1 (X_1943.getD 0 ([], 0)).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1943_s0_3 : (X_1943_s0.drop 15).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1943_s0_2 : ((X_1943_s0.drop 13).take 2).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true :=
  allF Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 (by decide +kernel)
theorem R_1943_s0_2 : (X_1943_s0.drop 13).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true :=
  all_step X_1943_s0 _ 13 2 C_1943_s0_2 R_1943_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1943_s0_1 : ((X_1943_s0.drop 9).take 4).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true :=
  allF Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 (by decide +kernel)
theorem R_1943_s0_1 : (X_1943_s0.drop 9).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true :=
  all_step X_1943_s0 _ 9 4 C_1943_s0_1 R_1943_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1943_s0_0 : ((X_1943_s0.drop 0).take 9).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true :=
  allF Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 (by decide +kernel)
theorem R_1943_s0_0 : (X_1943_s0.drop 0).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 c.1 c.2) = true :=
  all_step X_1943_s0 _ 0 9 C_1943_s0_0 R_1943_s0_1
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1943_1 : (X_1943.drop 1).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem F_1943_0 : finN Tg_1943 Tn_1943 (X_1943.getD 0 ([], 0)).1 = false := by
  decide +kernel
theorem C_1943_0 : ((X_1943.drop 0).take 1).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 c.1 c.2) = true :=
  split1 Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 7 X_1943 0 F_1943_0 R_1943_s0_0
theorem R_1943_0 : (X_1943.drop 0).all (fun c => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 c.1 c.2) = true :=
  all_step X_1943 _ 0 1 C_1943_0 R_1943_1
theorem s_1943 : (startsN Q PA_1943 LIM_1943 GD_1943 8 A_1943).all (fun l => !goN Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 l 0) = true :=
  starts_of Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 A_1943 R_1943_0
theorem e1943 : LB FU GOAL cols M_1943 9 :=
  entry FU GOAL cols Q M_1943 PA_1943 Tg_1943 Tn_1943 LIM_1943 GD_1943 8 EL_1943 A_1943 ⟨e1214, e1862, e1940, e1205, e1880, e484, trivial⟩ d_1943 n_1943 s_1943
def PA_1456 : ℕ := 0x4550ca173b0b00340000000
def Tg_1456 : ℕ := 0x4550ca173b0b00340000000
def Tn_1456 : ℕ := 0x26ff9ee173b0b00340100040000000000000000000000000
def LIM_1456 : ℕ := 0
def GD_1456 : ℕ := 0
def EL_1456 : List (ℕ × ℕ) := []
def A_1456 : List Rec := [(0x267f96e15390300040100040000000204310300040000000, 0, 0), (0x20e718e121a09003401000400045008100a0800300000000, 0, 0), (0x6799e015230a0000000000004510c011020800000000000, 0, 0), (0x6818ca0603090030010000004010ca06010900200000000, 0, 0), (0x6fe08206320800300000000045408206320000100000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_1456 : datOK FU GOAL cols Q M_1456 PA_1456 Tg_1456 Tn_1456 LIM_1456 GD_1456 4 EL_1456 A_1456 = true := by
  decide +kernel
theorem n_1456 : A_1456.Nodup := by
  decide +kernel
def X_1456 : List (List Rec × ℕ) := (startsN Q PA_1456 LIM_1456 GD_1456 4 A_1456).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_1456_0 : (X_1456.drop 0).all (fun c => !goN Q M_1456 PA_1456 Tg_1456 Tn_1456 LIM_1456 GD_1456 4 c.1 c.2) = true :=
  allF Q M_1456 PA_1456 Tg_1456 Tn_1456 LIM_1456 GD_1456 4 (by decide +kernel)
theorem s_1456 : (startsN Q PA_1456 LIM_1456 GD_1456 4 A_1456).all (fun l => !goN Q M_1456 PA_1456 Tg_1456 Tn_1456 LIM_1456 GD_1456 4 l 0) = true :=
  starts_of Q M_1456 PA_1456 Tg_1456 Tn_1456 LIM_1456 GD_1456 4 A_1456 R_1456_0
theorem e1456 : LB FU GOAL cols M_1456 5 :=
  entry FU GOAL cols Q M_1456 PA_1456 Tg_1456 Tn_1456 LIM_1456 GD_1456 4 EL_1456 A_1456 trivial d_1456 n_1456 s_1456
def PA_968 : ℕ := 0x92400018302042040000
def Tg_968 : ℕ := 0x92400018302042040000
def Tn_968 : ℕ := 0x6001b6d1109830204a142040000000000000000000000000
def LIM_968 : ℕ := 0
def GD_968 : ℕ := 0
def EL_968 : List (ℕ × ℕ) := []
def A_968 : List Rec := [(0x200196c11090300040100040000000000010300040000000, 0, 0), (0x600130d1008810204a142040000010400000000002040000, 0, 0), (0x1b601101820000a000000000092000008000002000000, 0, 0), (0x4001a490001810200a142000000080000018102000000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_968 : datOK FU GOAL cols Q M_968 PA_968 Tg_968 Tn_968 LIM_968 GD_968 3 EL_968 A_968 = true := by
  decide +kernel
theorem n_968 : A_968.Nodup := by
  decide +kernel
def X_968 : List (List Rec × ℕ) := (startsN Q PA_968 LIM_968 GD_968 3 A_968).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_968_0 : (X_968.drop 0).all (fun c => !goN Q M_968 PA_968 Tg_968 Tn_968 LIM_968 GD_968 3 c.1 c.2) = true :=
  allF Q M_968 PA_968 Tg_968 Tn_968 LIM_968 GD_968 3 (by decide +kernel)
theorem s_968 : (startsN Q PA_968 LIM_968 GD_968 3 A_968).all (fun l => !goN Q M_968 PA_968 Tg_968 Tn_968 LIM_968 GD_968 3 l 0) = true :=
  starts_of Q M_968 PA_968 Tg_968 Tn_968 LIM_968 GD_968 3 A_968 R_968_0
theorem e968 : LB FU GOAL cols M_968 4 :=
  entry FU GOAL cols Q M_968 PA_968 Tg_968 Tn_968 LIM_968 GD_968 3 EL_968 A_968 trivial d_968 n_968 s_968
def PA_1457 : ℕ := 0x7fffff777b8f1a342040000
def Tg_1457 : ℕ := 0x7fffff777b8f1a342040000
def Tn_1457 : ℕ := 0xe7fffff777b9f3a74a142040000000000000000000000000
def LIM_1457 : ℕ := 0x2939ce31
def GD_1457 : ℕ := 0x21084210
def EL_1457 : List (ℕ × ℕ) := [(M_1214, 7), (M_1376, 7), (M_1456, 5), (M_1205, 5), (M_1394, 5), (M_968, 4)]
def A_1457 : List Rec := [(0x26ff9ee173b0b0034010004004550ca173b0b00340000000, 0, 0x400), (0x677ff6f3579930a44a142040022ad262471830a042040000, 0, 0x2000000), (0xe1e779f725a9d3a74a14204001e730d504a0c18302040000, 0, 0x108000), (0x8679ff055639e3000a0000000679ff011428c10002000000, 0x100000, 0), (0xc781edb66439d3a70a1420000781edb66018912200000000, 0, 0x20), (0x87fe49266721c3870000000007fe49266720408100000000, 0x2000000, 0x8001)]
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
theorem R_1457_s0_3 : (X_1457_s0.drop 15).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_2 : ((X_1457_s0.drop 13).take 2).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_2 : (X_1457_s0.drop 13).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 13 2 C_1457_s0_2 R_1457_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_1 : ((X_1457_s0.drop 8).take 5).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_1 : (X_1457_s0.drop 8).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 8 5 C_1457_s0_1 R_1457_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_1457_s0_0 : ((X_1457_s0.drop 0).take 8).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  allF Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 (by decide +kernel)
theorem R_1457_s0_0 : (X_1457_s0.drop 0).all (fun c => !goN Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 7 c.1 c.2) = true :=
  all_step X_1457_s0 _ 0 8 C_1457_s0_0 R_1457_s0_1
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
  entry FU GOAL cols Q M_1457 PA_1457 Tg_1457 Tn_1457 LIM_1457 GD_1457 8 EL_1457 A_1457 ⟨e1214, e1376, e1456, e1205, e1394, e968, trivial⟩ d_1457 n_1457 s_1457
def PA_2185 : ℕ := 0x3c550ca173b4b853e5db9f7e
def Tg_2185 : ℕ := 0x7c550ca173b4b853e5db9f7e
def Tn_2185 : ℕ := 0x3eff9ee9fbf6bc5bf5fbdfff000000000000000000000000
def LIM_2185 : ℕ := 0
def GD_2185 : ℕ := 0
def EL_2185 : List (ℕ × ℕ) := []
def A_2185 : List Rec := [(0x2e7f96e95bd43c58f17bc5ef7800002043103040c11b046c, 0, 0), (0x38e718e9a1e29c0375f91ff47845008100a0880325581d70, 0, 0), (0x6799e09da34ac5885e2cd8b04510c011024881004c08902, 0, 0), (0x16818ca8e876904305fbda107c010ca06014904205db9200, 0, 0), (0x1efe0828eb668c5bb4891a340454082063240851a0810a14, 0, 0), (0x26ff9ee173b0b0034010004004550ca173b0b00340000000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2185 : datOK FU GOAL cols Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 EL_2185 A_2185 = true := by
  decide +kernel
theorem n_2185 : A_2185.Nodup := by
  decide +kernel
def X_2185 : List (List Rec × ℕ) := (startsN Q PA_2185 LIM_2185 GD_2185 6 A_2185).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2185_0 : (X_2185.drop 0).all (fun c => !goN Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 c.1 c.2) = true :=
  allF Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 (by decide +kernel)
theorem s_2185 : (startsN Q PA_2185 LIM_2185 GD_2185 6 A_2185).all (fun l => !goN Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 l 0) = true :=
  starts_of Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 A_2185 R_2185_0
theorem e2185 : LB FU GOAL cols M_2185 7 :=
  entry FU GOAL cols Q M_2185 PA_2185 Tg_2185 Tn_2185 LIM_2185 GD_2185 6 EL_2185 A_2185 trivial d_2185 n_2185 s_2185
def PA_2183 : ℕ := 0x6a2ad26a4f5934ecdb3f64ed
def Tg_2183 : ℕ := 0xfa2ad26a4f5934ecdb3f64ed
def Tn_2183 : ℕ := 0x6f7ff6fb5fdd3cfcfb7fe5ef000000000000000000000000
def LIM_2183 : ℕ := 0
def GD_2183 : ℕ := 0
def EL_2183 : List (ℕ × ℕ) := []
def A_2183 : List Rec := [(0x2e7f96e95bd43c58f17bc5ef7800002043103040c11b046c, 0, 0), (0x696770fb05c91ca47b7d25e4f8221048044104841b3c24e0, 0, 0), (0x679f6095e1d2c588b62c58b8228d2080c0904080a204081, 0, 0), (0x4701e4ba4c5d10e40b7fe000fa00c02a48591064093b6000, 0, 0), (0xf7e402a4f450cdcb0090024822a402a4f4104cc90010004, 0, 0), (0x677ff6f3579930a44a142040022ad262471830a042040000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2183 : datOK FU GOAL cols Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 6 EL_2183 A_2183 = true := by
  decide +kernel
theorem n_2183 : A_2183.Nodup := by
  decide +kernel
def X_2183 : List (List Rec × ℕ) := (startsN Q PA_2183 LIM_2183 GD_2183 6 A_2183).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2183_0 : (X_2183.drop 0).all (fun c => !goN Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 6 c.1 c.2) = true :=
  allF Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 6 (by decide +kernel)
theorem s_2183 : (startsN Q PA_2183 LIM_2183 GD_2183 6 A_2183).all (fun l => !goN Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 6 l 0) = true :=
  starts_of Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 6 A_2183 R_2183_0
theorem e2183 : LB FU GOAL cols M_2183 7 :=
  entry FU GOAL cols Q M_2183 PA_2183 Tg_2183 Tn_2183 LIM_2183 GD_2183 6 EL_2183 A_2183 trivial d_2183 n_2183 s_2183
def PA_2132 : ℕ := 0x798600f221c210a7701d3274
def Tg_2132 : ℕ := 0x798600f663d230e7f11f367c
def Tn_2132 : ℕ := 0x798600f221c210a7701d3274000000000000000000000000
def LIM_2132 : ℕ := 0x10
def GD_2132 : ℕ := 0x10
def EL_2132 : List (ℕ × ℕ) := [(M_2123, 6)]
def A_2132 : List Rec := [(0x388600e021c2100370191274780400a063903043e11b167c, 0, 0), (0x690600f201c010a4701d206478020062435030e4d11f246c, 0, 0), (0x798600f221c210a7701d3274798600d400c20087311c3470, 0, 0x1), (0x518000b2204210a7001d3210798000b660521066011b3200, 0, 0), (0x19860022214200873009123401860026634200c5b0010214, 0, 0), (0x618600f2218010a740142040018600f6639030a340040000, 0, 0)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem d_2132 : datOK FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 EL_2132 A_2132 = true := by
  decide +kernel
theorem n_2132 : A_2132.Nodup := by
  decide +kernel
def X_2132 : List (List Rec × ℕ) := (startsN Q PA_2132 LIM_2132 GD_2132 6 A_2132).map (fun l => (l, 0))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem R_2132_0 : (X_2132.drop 0).all (fun c => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 c.1 c.2) = true := by
  decide +kernel
theorem s_2132 : (startsN Q PA_2132 LIM_2132 GD_2132 6 A_2132).all (fun l => !goN Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 l 0) = true :=
  starts_of Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 A_2132 R_2132_0
theorem e2132 : LB FU GOAL cols M_2132 7 :=
  entry FU GOAL cols Q M_2132 PA_2132 Tg_2132 Tn_2132 LIM_2132 GD_2132 6 EL_2132 A_2132 ⟨e2123, trivial⟩ d_2132 n_2132 s_2132
def PA_2159 : ℕ := 0x8679ff099c2dcf180ee0c983
def Tg_2159 : ℕ := 0x8679ff099c2dcf180ee0c983
def Tn_2159 : ℕ := 0x8679ff0dde3def588fe2cd8b000000000000000000000000
def LIM_2159 : ℕ := 0
def GD_2159 : ℕ := 0
def EL_2159 : List (ℕ × ℕ) := []
def A_2159 : List Rec := [(0x6799e09da34ac5885e2cd8b04510c011024881004c08902, 0, 0), (0x679f6095e1d2c588b62c58b8228d2080c0904080a204081, 0, 0), (0x8061790d8429cf000fe00d80806130098421cf000e600980, 0, 0), (0x8601ed0ccc3dc3400fe2c8008601ed08880d83000ce0c000, 0, 0), (0x8678490cce25cf5884800800867849088c254e1800800800, 0, 0), (0x8679ff055639e3000a0000000679ff011428c10002000000, 0, 0)]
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
def PA_top : ℕ := 0xffffffffffffffffffffffff
def Tg_top : ℕ := 0xffffffffffffffffffffffff
def Tn_top : ℕ := 0xffffffffffffffffffffffff000000000000000000000000
def LIM_top : ℕ := 0xa4e738c631
def GD_top : ℕ := 0x8421084210
def EL_top : List (ℕ × ℕ) := [(M_2177, 9), (M_2105, 9), (M_1943, 9), (M_1457, 9), (M_2185, 7), (M_2183, 7), (M_2132, 7), (M_2159, 6)]
def A_top : List Rec := [(0x3eff9ee9fbf6bc5bf5fbdfff7c550ca173b4b853e5db9f7e, 0, 0x100000), (0x6f7ff6fb5fdd3cfcfb7fe5effa2ad26a4f5934ecdb3f64ed, 0, 0x2000000), (0xf9e779ffa5ebdfa77ffd3ff4f9e730dd84e3cf873f7c3df0, 0, 0x1), (0x8679ff0dde3def588fe2cd8b8679ff099c2dcf180ee0c983, 0x40000000, 0x800000000), (0xd781edbeec7fd3e70ffffa10ff81edbee85f93660dfbf200, 0, 0x20), (0x9ffe492eef67cfdfb4891a3487fe492eef674eddb0810a14, 0, 0x400), (0xe7fffff777b9f3a74a14204007fffff777b8f1a342040000, 0, 0x8000)]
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
theorem R_top_s0_4 : (X_top_s0.drop 12).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_3 : ((X_top_s0.drop 10).take 2).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_3 : (X_top_s0.drop 10).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 10 2 C_top_s0_3 R_top_s0_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_2 : ((X_top_s0.drop 6).take 4).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_2 : (X_top_s0.drop 6).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 6 4 C_top_s0_2 R_top_s0_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_1 : ((X_top_s0.drop 1).take 5).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_1 : (X_top_s0.drop 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 1 5 C_top_s0_1 R_top_s0_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem C_top_s0_0 : ((X_top_s0.drop 0).take 1).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  allF Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 (by decide +kernel)
theorem R_top_s0_0 : (X_top_s0.drop 0).all (fun c => !goN Q FU PA_top Tg_top Tn_top LIM_top GD_top 9 c.1 c.2) = true :=
  all_step X_top_s0 _ 0 1 C_top_s0_0 R_top_s0_1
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
  entry FU GOAL cols Q FU PA_top Tg_top Tn_top LIM_top GD_top 10 EL_top A_top ⟨e2177, e2105, e1943, e1457, e2185, e2183, e2132, e2159, trivial⟩ d_top n_top s_top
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
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 8]⟩, ⟨.and, [14, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [16, 15]⟩, ⟨.not, [17]⟩], 18⟩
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
end PEqualNP.Outside.V_meta_96491__k12
theorem PEqualNP.Outside.V_meta_96491__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9467980858926866804615960371360921599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (9467980858926866804615960371360921599 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_96491__k12.upper, PEqualNP.Outside.V_meta_96491__k12.lower⟩
