import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129617__k11.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tb (x p : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x p) 1) 1

lemma tb_eq (x p : ℕ) : tb x p = x.testBit p := by
  unfold tb
  show Nat.beq ((x >>> p) &&& 1) 1 = (1 &&& (x >>> p) != 0)
  rw [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x >>> p) with h | h <;> rw [h] <;> rfl

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl

lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

lemma xor_xor_self (x m : ℕ) : (x ^^^ m) ^^^ m = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

structure Ctx where
  M : ℕ
  z : ℕ
  T : ℕ
  S : ℕ

def nrm (c : Ctx) (x : ℕ) : ℕ := bif tb x c.z then Nat.xor x c.M else x

lemma nrm_bit (c : Ctx) (x i : ℕ) :
    (nrm c x).testBit i = (x.testBit i ^^ (x.testBit c.z && c.M.testBit i)) := by
  unfold nrm
  rw [tb_eq, xor_eq]
  cases x.testBit c.z
  · simp
  · simp [Nat.testBit_xor]

lemma nrm_cases (c : Ctx) (x : ℕ) : nrm c x = x ∨ nrm c x = x ^^^ c.M := by
  unfold nrm
  cases tb x c.z
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma nrm_xor (c : Ctx) (hz : c.M.testBit c.z = true) (x : ℕ) : nrm c (x ^^^ c.M) = nrm c x := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [nrm_bit, Nat.testBit_xor, hz]
  cases x.testBit i <;> cases x.testBit c.z <;> cases c.M.testBit i <;> rfl

lemma nrm_idem (c : Ctx) (hz : c.M.testBit c.z = true) (x : ℕ) : nrm c (nrm c x) = nrm c x := by
  rcases nrm_cases c x with h | h
  · rw [h]
    exact h
  · rw [h, nrm_xor c hz, h]

lemma nrm_zero (c : Ctx) : nrm c 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [nrm_bit]


def Ag (p q x : ℕ) : Prop := x.testBit p = x.testBit q

lemma ag_and {p q a b : ℕ} (ha : Ag p q a) (hb : Ag p q b) : Ag p q (a &&& b) := by
  unfold Ag at *
  simp [Nat.testBit_and, ha, hb]

lemma ag_xor {p q m a : ℕ} (hp : m.testBit p = true) (hq : m.testBit q = true) (ha : Ag p q a) :
    Ag p q (a ^^^ m) := by
  unfold Ag at *
  simp [Nat.testBit_xor, ha, hp, hq]

lemma ag_nrm (c : Ctx) {p q x : ℕ} (hp : c.M.testBit p = true) (hq : c.M.testBit q = true)
    (h : Ag p q x) : Ag p q (nrm c x) := by
  unfold Ag at *
  rw [nrm_bit, nrm_bit, hp, hq, h]

lemma ag_zero (p q : ℕ) : Ag p q 0 := by
  unfold Ag
  simp


def ops (c : Ctx) (a b : ℕ) : List ℕ :=
  [nrm c (Nat.land a b), nrm c (Nat.land a (Nat.xor b c.M)), nrm c (Nat.land (Nat.xor a c.M) b),
    nrm c (Nat.land (Nat.xor a c.M) (Nat.xor b c.M))]

def IsOp (c : Ctx) (a b v : ℕ) : Prop :=
  ∃ a' b', (a' = a ∨ a' = a ^^^ c.M) ∧ (b' = b ∨ b' = b ^^^ c.M) ∧ v = nrm c (a' &&& b')

lemma isOp_iff (c : Ctx) (a b v : ℕ) : IsOp c a b v ↔ v ∈ ops c a b := by
  constructor
  · rintro ⟨a', b', rfl | rfl, rfl | rfl, rfl⟩
    · simp [ops]
    · simp [ops]
    · simp [ops]
    · simp [ops]
  · intro h
    simp only [ops, land_eq, xor_eq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact ⟨a, b, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨a, b ^^^ c.M, Or.inl rfl, Or.inr rfl, rfl⟩
    · exact ⟨a ^^^ c.M, b, Or.inr rfl, Or.inl rfl, rfl⟩
    · exact ⟨a ^^^ c.M, b ^^^ c.M, Or.inr rfl, Or.inr rfl, rfl⟩

lemma isOp_comm {c : Ctx} {a b v : ℕ} (h : IsOp c a b v) : IsOp c b a v := by
  obtain ⟨a', b', ha, hb, rfl⟩ := h
  exact ⟨b', a', hb, ha, by rw [Nat.and_comm]⟩

lemma ag_isop (c : Ctx) {p q a b v : ℕ} (hp : c.M.testBit p = true) (hq : c.M.testBit q = true)
    (h : IsOp c a b v) (ha : Ag p q a) (hb : Ag p q b) : Ag p q v := by
  obtain ⟨a', b', ha', hb', rfl⟩ := h
  apply ag_nrm c hp hq
  apply ag_and
  · rcases ha' with rfl | rfl
    · exact ha
    · exact ag_xor hp hq ha
  · rcases hb' with rfl | rfl
    · exact hb
    · exact ag_xor hp hq hb

def Good (c : Ctx) (a : ℕ) : Prop :=
  (∀ i, a.testBit i = true → c.M.testBit i = true) ∧ a.testBit c.z = false

lemma good_zero (c : Ctx) : Good c 0 := by
  constructor
  · intro i h
    simp at h
  · simp

lemma nrm_good (c : Ctx) {a : ℕ} (h : Good c a) : nrm c a = a := by
  unfold nrm
  rw [tb_eq, h.2]
  rfl

lemma good_nrm (c : Ctx) (hz : c.M.testBit c.z = true) {y : ℕ}
    (hy : ∀ i, y.testBit i = true → c.M.testBit i = true) : Good c (nrm c y) := by
  constructor
  · intro i h
    rw [nrm_bit] at h
    have := hy i
    cases hyi : y.testBit i <;> cases hmi : c.M.testBit i <;> simp_all
  · rw [nrm_bit, hz]
    cases y.testBit c.z <;> rfl

lemma good_isop (c : Ctx) (hz : c.M.testBit c.z = true) {a b v : ℕ} (h : IsOp c a b v)
    (ha : Good c a) (_hb : Good c b) : Good c v := by
  obtain ⟨a', b', ha', _, rfl⟩ := h
  apply good_nrm c hz
  intro i hi
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  rcases ha' with rfl | rfl
  · exact ha.1 i hi.1
  · have h1 := hi.1
    rw [Nat.testBit_xor] at h1
    cases hm : c.M.testBit i
    · have := ha.1 i
      cases hai : a.testBit i <;> simp_all
    · rfl

lemma isOp_self (c : Ctx) (hz : c.M.testBit c.z = true) {a v : ℕ} (ha : Good c a)
    (h : IsOp c a a v) : v = 0 ∨ v = a := by
  obtain ⟨a', b', ha', hb', rfl⟩ := h
  have e1 : a &&& (a ^^^ c.M) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    have := ha.1 i
    cases hai : a.testBit i <;> cases hm : c.M.testBit i <;> simp_all
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · right
    rw [Nat.and_self, nrm_good c ha]
  · left
    rw [e1, nrm_zero]
  · left
    rw [Nat.and_comm, e1, nrm_zero]
  · right
    rw [Nat.and_self, nrm_xor c hz, nrm_good c ha]

lemma isOp_zero (c : Ctx) (hz : c.M.testBit c.z = true) {b v : ℕ} (hb : Good c b)
    (h : IsOp c 0 b v) : v = 0 ∨ v = b := by
  obtain ⟨a', b', ha', hb', rfl⟩ := h
  rcases ha' with rfl | rfl
  · left
    rw [Nat.zero_and, nrm_zero]
  · right
    rw [Nat.zero_xor]
    rcases hb' with rfl | rfl
    · have e : c.M &&& b' = b' := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and]
        have := hb.1 i
        cases hbi : b'.testBit i <;> cases hm : c.M.testBit i <;> simp_all
      rw [e, nrm_good c hb]
    · have e : c.M &&& (b ^^^ c.M) = b ^^^ c.M := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and, Nat.testBit_xor]
        have := hb.1 i
        cases hbi : b.testBit i <;> cases hm : c.M.testBit i <;> simp_all
      rw [e, nrm_xor c hz, nrm_good c hb]


def Reach (c : Ctx) : ℕ → Finset ℕ → ℕ → Prop
  | 0, A, t => t ∈ A
  | k + 1, A, t => t ∈ A ∨ ∃ a ∈ A, ∃ b ∈ A, ∃ v, IsOp c a b v ∧ Reach c k (insert v A) t

lemma reach_sub (c : Ctx) (t : ℕ) : ∀ (k : ℕ) (A B : Finset ℕ), A ⊆ B → Reach c k A t →
    Reach c k B t := by
  intro k
  induction k with
  | zero =>
    intro A B h hr
    exact h hr
  | succ k ih =>
    intro A B h hr
    rcases hr with hr | ⟨a, ha, b, hb, v, hop, hr⟩
    · exact Or.inl (h hr)
    · exact Or.inr ⟨a, h ha, b, h hb, v, hop, ih _ _ (Finset.insert_subset_insert v h) hr⟩

lemma reach_succ (c : Ctx) (t : ℕ) : ∀ (k : ℕ) (A : Finset ℕ), Reach c k A t →
    Reach c (k + 1) A t := by
  intro k
  induction k with
  | zero =>
    intro A h
    exact Or.inl h
  | succ k ih =>
    intro A h
    rcases h with h | ⟨a, ha, b, hb, v, hop, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, ha, b, hb, v, hop, ih _ h⟩

lemma reach_le (c : Ctx) (t : ℕ) {k k' : ℕ} (hk : k ≤ k') (A : Finset ℕ) (h : Reach c k A t) :
    Reach c k' A t := by
  induction hk with
  | refl => exact h
  | step _ ih => exact reach_succ c t _ A ih


def rs (c' : Ctx) (x : ℕ) : ℕ := nrm c' (Nat.land x c'.M)

lemma rs_zero (c' : Ctx) : rs c' 0 = 0 := by
  unfold rs
  rw [land_eq, Nat.zero_and, nrm_zero]

lemma good_rs (c' : Ctx) (hz' : c'.M.testBit c'.z = true) (x : ℕ) : Good c' (rs c' x) := by
  unfold rs
  apply good_nrm c' hz'
  intro i hi
  rw [land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2

lemma land_xor_sub {m m' : ℕ} (hsub : ∀ i, m'.testBit i = true → m.testBit i = true) (y : ℕ) :
    (y ^^^ m) &&& m' = (y &&& m') ^^^ m' := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  have := hsub i
  cases hy : y.testBit i <;> cases hm' : m'.testBit i <;> cases hm : m.testBit i <;> simp_all

lemma rs_nrm (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) (y : ℕ) : rs c' (nrm c y) = rs c' y := by
  unfold rs
  rcases nrm_cases c y with h | h
  · rw [h]
  · rw [h, land_eq, land_eq, land_xor_sub hsub, nrm_xor c' hz']

lemma rs_side (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    {x x' : ℕ} (h : x' = x ∨ x' = x ^^^ c.M) :
    x' &&& c'.M = rs c' x ∨ x' &&& c'.M = rs c' x ^^^ c'.M := by
  unfold rs
  rw [land_eq]
  rcases h with rfl | rfl
  · rcases nrm_cases c' (x' &&& c'.M) with h | h
    · exact Or.inl h.symm
    · right
      rw [h, xor_xor_self]
  · rw [land_xor_sub hsub]
    rcases nrm_cases c' (x &&& c'.M) with h | h
    · right
      rw [h]
    · left
      rw [h]

lemma isOp_rs (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) {a b v : ℕ} (h : IsOp c a b v) :
    IsOp c' (rs c' a) (rs c' b) (rs c' v) := by
  obtain ⟨a', b', ha, hb, rfl⟩ := h
  refine ⟨a' &&& c'.M, b' &&& c'.M, rs_side c c' hsub ha, rs_side c c' hsub hb, ?_⟩
  rw [rs_nrm c c' hsub hz']
  unfold rs
  congr 1
  rw [land_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases a'.testBit i <;> cases b'.testBit i <;> cases c'.M.testBit i <;> rfl

lemma reach_rs (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) (t : ℕ) : ∀ (k : ℕ) (A : Finset ℕ), Reach c k A t →
    Reach c' k (A.image (rs c')) (rs c' t) := by
  intro k
  induction k with
  | zero =>
    intro A h
    exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    intro A h
    rcases h with h | ⟨a, ha, b, hb, v, hop, h⟩
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    · refine Or.inr ⟨rs c' a, Finset.mem_image_of_mem _ ha, rs c' b, Finset.mem_image_of_mem _ hb,
        rs c' v, isOp_rs c c' hsub hz' hop, ?_⟩
      have h2 := ih _ h
      rwa [Finset.image_insert] at h2

lemma plus1 (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) (x p q : ℕ) (hp : c.M.testBit p = true)
    (hq : c.M.testBit q = true) (hx : rs c' x = 0) (t : ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ), (∀ a ∈ A, a = x ∨ Ag p q a) → Reach c k A t →
      (t = x ∨ Ag p q t) ∨
        ∃ k', k = k' + 1 ∧ Reach c' k' (insert 0 (A.image (rs c'))) (rs c' t) := by
  intro k
  induction k with
  | zero =>
    intro A hA h
    exact Or.inl (hA t h)
  | succ k ih =>
    intro A hA h
    rcases h with h | ⟨a, ha, b, hb, v, hop, h⟩
    · exact Or.inl (hA t h)
    · have hom := reach_rs c c' hsub hz' t k _ h
      rw [Finset.image_insert] at hom
      have himg : ∀ y ∈ A, rs c' y ∈ insert 0 (A.image (rs c')) := fun y hy =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
      have reader : ∀ a b : ℕ, a = x → b ∈ A → IsOp c a b v →
          rs c' v ∈ insert 0 (A.image (rs c')) := by
        intro a b hax hb hop
        have h1 := isOp_rs c c' hsub hz' hop
        rw [hax, hx] at h1
        rcases isOp_zero c' hz' (good_rs c' hz' b) h1 with h0 | h0
        · rw [h0]
          exact Finset.mem_insert_self _ _
        · rw [h0]
          exact himg b hb
      have absorb : rs c' v ∈ insert 0 (A.image (rs c')) →
          Reach c' k (insert 0 (A.image (rs c'))) (rs c' t) := by
        intro hv
        apply reach_sub c' _ k _ _ _ hom
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hv
        · exact Finset.mem_insert_of_mem hy
      by_cases hax : a = x
      · exact Or.inr ⟨k, rfl, absorb (reader a b hax hb hop)⟩
      · by_cases hbx : b = x
        · exact Or.inr ⟨k, rfl, absorb (reader b a hbx ha (isOp_comm hop))⟩
        · have hagA : Ag p q a := (hA a ha).resolve_left hax
          have hagB : Ag p q b := (hA b hb).resolve_left hbx
          have hagV : Ag p q v := ag_isop c hp hq hop hagA hagB
          have hA' : ∀ y ∈ insert v A, y = x ∨ Ag p q y := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Or.inr hagV
            · exact hA y hy
          rcases ih _ hA' h with h1 | ⟨k', rfl, h1⟩
          · exact Or.inl h1
          · refine Or.inr ⟨k' + 1, rfl, Or.inr ⟨rs c' a, himg a ha, rs c' b, himg b hb, rs c' v,
              isOp_rs c c' hsub hz' hop, ?_⟩⟩
            rw [Finset.image_insert, Finset.insert_comm] at h1
            exact h1


def Step (c : Ctx) (X Y : Finset ℕ) : Prop :=
  ∃ a b v, ∃ rest : Finset ℕ, a ≠ b ∧ IsOp c a b v ∧ v ≠ 0 ∧ v ∉ X ∧
    X = insert a (insert b rest) ∧ Y = insert v rest

def Der (c : Ctx) : ℕ → Finset ℕ → Finset ℕ → Prop
  | 0, X, Z => X = Z
  | n + 1, X, Z => ∃ Y, Step c X Y ∧ Der c n Y Z

lemma compress (c : Ctx) (hz : c.M.testBit c.z = true) (t : ℕ) (ht : t ≠ 0) :
    ∀ (k : ℕ) (A : Finset ℕ), (∀ a ∈ A, Good c a) → Reach c k A t →
      ∃ S : Finset ℕ, S ⊆ A.erase 0 ∧ ∃ n, n ≤ k ∧ Der c n S {t} := by
  have base : ∀ A : Finset ℕ, t ∈ A → ∀ k : ℕ,
      ∃ S : Finset ℕ, S ⊆ A.erase 0 ∧ ∃ n, n ≤ k ∧ Der c n S {t} := by
    intro A h k
    refine ⟨{t}, ?_, 0, Nat.zero_le _, rfl⟩
    intro y hy
    rw [Finset.mem_singleton] at hy
    rw [hy]
    exact Finset.mem_erase.mpr ⟨ht, h⟩
  intro k
  induction k with
  | zero =>
    intro A _ h
    exact base A h 0
  | succ k ih =>
    intro A hA h
    rcases h with h | ⟨a, ha, b, hb, v, hop, h⟩
    · exact base A h _
    · have hA' : ∀ y ∈ insert v A, Good c y := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact good_isop c hz hop (hA a ha) (hA b hb)
        · exact hA y hy
      obtain ⟨S', hS', n, hn, hD⟩ := ih (insert v A) hA' h
      by_cases hsub : S' ⊆ A.erase 0
      · exact ⟨S', hsub, n, by omega, hD⟩
      · have hv : v ∈ S' ∧ v ∉ A ∧ v ≠ 0 := by
          rw [Finset.not_subset] at hsub
          obtain ⟨u, huS, huA⟩ := hsub
          have hu := Finset.mem_erase.mp (hS' huS)
          rcases Finset.mem_insert.mp hu.2 with huv | huA'
          · rw [huv] at huS huA hu
            refine ⟨huS, ?_, hu.1⟩
            intro hvA
            exact huA (Finset.mem_erase.mpr ⟨hu.1, hvA⟩)
          · exact absurd (Finset.mem_erase.mpr ⟨hu.1, huA'⟩) huA
        obtain ⟨hvS, hvA, hv0⟩ := hv
        have hab : a ≠ b := by
          intro e
          rw [← e] at hop
          rcases isOp_self c hz (hA a ha) hop with h0 | h1
          · exact hv0 h0
          · exact hvA (by rw [h1]; exact ha)
        have ha0 : a ≠ 0 := by
          intro e
          rw [e] at hop
          rcases isOp_zero c hz (hA b hb) hop with h0 | h1
          · exact hv0 h0
          · exact hvA (by rw [h1]; exact hb)
        have hb0 : b ≠ 0 := by
          intro e
          rw [e] at hop
          rcases isOp_zero c hz (hA a ha) (isOp_comm hop) with h0 | h1
          · exact hv0 h0
          · exact hvA (by rw [h1]; exact ha)
        refine ⟨insert a (insert b (S'.erase v)), ?_, n + 1, by omega, S',
          ⟨a, b, v, S'.erase v, hab, hop, hv0, ?_, rfl, (Finset.insert_erase hvS).symm⟩, hD⟩
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_erase.mpr ⟨ha0, ha⟩
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_erase.mpr ⟨hb0, hb⟩
          · have hy' := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_erase.mp (hS' hy'.2)
            rcases Finset.mem_insert.mp hy2.2 with h3 | h3
            · exact absurd h3 hy'.1
            · exact Finset.mem_erase.mpr ⟨hy2.1, h3⟩
        · intro hy
          rcases Finset.mem_insert.mp hy with e | hy
          · exact hvA (by rw [e]; exact ha)
          rcases Finset.mem_insert.mp hy with e | hy
          · exact hvA (by rw [e]; exact hb)
          · exact (Finset.mem_erase.mp hy).1 rfl

def Ctx.ok (c : Ctx) : Bool := tb c.M c.z && !(Nat.beq c.T 0)

lemma ok_z (c : Ctx) (h : c.ok = true) : c.M.testBit c.z = true := by
  unfold Ctx.ok at h
  rw [Bool.and_eq_true, tb_eq] at h
  exact h.1

lemma ok_T0 (c : Ctx) (h : c.ok = true) : c.T ≠ 0 := by
  unfold Ctx.ok at h
  rw [Bool.and_eq_true] at h
  intro e
  have h2 := h.2
  rw [e] at h2
  exact Bool.noConfusion h2

def goodB (c : Ctx) (a : ℕ) : Bool := Nat.beq (Nat.land a c.M) a && !(tb a c.z)

lemma good_of_B (c : Ctx) {a : ℕ} (h : goodB c a = true) : Good c a := by
  unfold goodB at h
  simp only [Bool.and_eq_true, tb_eq, land_eq, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := Nat.eq_of_beq_eq_true h1
  refine ⟨?_, h2⟩
  intro i hi
  rw [← h3, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2


def Le (p q x : ℕ) : Prop := x.testBit p = true → x.testBit q = true

def LeS : Bool → ℕ → ℕ → ℕ → Prop
  | true, p, q, x => Le p q x
  | false, p, q, x => Le q p x

lemma le_and {p q a b : ℕ} (ha : Le p q a) (hb : Le p q b) : Le p q (a &&& b) := by
  unfold Le at *
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact fun h => ⟨ha h.1, hb h.2⟩

lemma le_xor {p q m a : ℕ} (hp : m.testBit p = true) (hq : m.testBit q = true) (h : Le q p a) :
    Le p q (a ^^^ m) := by
  unfold Le at *
  simp only [Nat.testBit_xor, hp, hq]
  cases hap : a.testBit p <;> cases haq : a.testBit q <;> simp_all

lemma le_of_xor {p q m a : ℕ} (hp : m.testBit p = true) (hq : m.testBit q = true)
    (h : Le p q (a ^^^ m)) : Le q p a := by
  unfold Le at *
  simp only [Nat.testBit_xor, hp, hq] at h
  cases hap : a.testBit p <;> cases haq : a.testBit q <;> simp_all

lemma les_and {s : Bool} {p q a b : ℕ} (ha : LeS s p q a) (hb : LeS s p q b) :
    LeS s p q (a &&& b) := by
  cases s
  · exact le_and ha hb
  · exact le_and ha hb

lemma les_xor {s : Bool} {p q m a : ℕ} (hp : m.testBit p = true) (hq : m.testBit q = true)
    (h : LeS (!s) p q a) : LeS s p q (a ^^^ m) := by
  cases s
  · exact le_xor hq hp h
  · exact le_xor hp hq h

lemma les_side (m : ℕ) {a a' : ℕ} (h : a' = a ∨ a' = a ^^^ m) (s : Bool) :
    ∃ sa : Bool, ∀ p q, m.testBit p = true → m.testBit q = true → LeS sa p q a → LeS s p q a' := by
  rcases h with rfl | rfl
  · exact ⟨s, fun p q _ _ h => h⟩
  · exact ⟨!s, fun p q hp hq h => les_xor hp hq h⟩

lemma les_isop (c : Ctx) {a b v : ℕ} (h : IsOp c a b v) (s : Bool) :
    ∃ sa sb : Bool, ∀ p q, c.M.testBit p = true → c.M.testBit q = true →
      LeS sa p q a → LeS sb p q b → LeS s p q v := by
  obtain ⟨a', b', ha', hb', rfl⟩ := h
  obtain ⟨s', hs'⟩ := les_side c.M ((nrm_cases c (a' &&& b')).imp (fun h => h) (fun h => h)) s
  obtain ⟨sa, hsa⟩ := les_side c.M ha' s'
  obtain ⟨sb, hsb⟩ := les_side c.M hb' s'
  exact ⟨sa, sb, fun p q hp hq h1 h2 => hs' p q hp hq (les_and (hsa p q hp hq h1) (hsb p q hp hq h2))⟩


lemma der_card (c : Ctx) : ∀ (n : ℕ) (X Z : Finset ℕ), Der c n X Z → X.card ≤ Z.card + n := by
  intro n
  induction n with
  | zero =>
    intro X Z h
    have hXZ : X = Z := h
    subst hXZ
    simp
  | succ n ih =>
    intro X Z h
    obtain ⟨Y, hs, hd⟩ := h
    have h2 := ih Y Z hd
    obtain ⟨a, b, v, rest, _, _, _, hvX, rfl, rfl⟩ := hs
    have hvr : v ∉ rest := fun h => hvX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvr] at h2
    have h3 : (insert a (insert b rest)).card ≤ rest.card + 2 :=
      le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_insert_le _ _))
    omega

lemma der_ag (c : Ctx) {p q : ℕ} (hp : c.M.testBit p = true) (hq : c.M.testBit q = true) :
    ∀ (n : ℕ) (X Z : Finset ℕ), Der c n X Z → (∀ x ∈ X, Ag p q x) → ∀ z ∈ Z, Ag p q z := by
  intro n
  induction n with
  | zero =>
    intro X Z h hX
    have hXZ : X = Z := h
    subst hXZ
    exact hX
  | succ n ih =>
    intro X Z h hX
    obtain ⟨Y, hs, hd⟩ := h
    apply ih Y Z hd
    obtain ⟨a, b, v, rest, _, hop, _, _, rfl, rfl⟩ := hs
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ag_isop c hp hq hop (hX a (Finset.mem_insert_self _ _))
        (hX b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    · exact hX y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))

lemma der_unate (c : Ctx) {t : ℕ} : ∀ (n : ℕ) (X : Finset ℕ), Der c n X {t} → X.card = n + 1 →
    ∃ σ : ℕ → Bool, ∀ p q, c.M.testBit p = true → c.M.testBit q = true →
      (∀ x ∈ X, LeS (σ x) p q x) → Le p q t := by
  intro n
  induction n with
  | zero =>
    intro X h _
    have hX : X = {t} := h
    subst hX
    exact ⟨fun _ => true, fun p q _ _ hP => hP t (Finset.mem_singleton_self _)⟩
  | succ n ih =>
    intro X h hc
    obtain ⟨Y, hs, hd⟩ := h
    have h1 := der_card c n Y {t} hd
    simp only [Finset.card_singleton] at h1
    obtain ⟨a, b, v, rest, hab, hop, _, hvX, rfl, rfl⟩ := hs
    have hvr : v ∉ rest := fun h => hvX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvr] at h1
    have hbr : b ∉ rest := by
      intro hb
      rw [Finset.insert_eq_of_mem hb] at hc
      have := Finset.card_insert_le a rest
      omega
    have har : a ∉ insert b rest := by
      intro ha
      rw [Finset.insert_eq_of_mem ha] at hc
      have := Finset.card_insert_le b rest
      omega
    rw [Finset.card_insert_of_notMem har, Finset.card_insert_of_notMem hbr] at hc
    obtain ⟨σ', hσ'⟩ := ih (insert v rest) hd (by rw [Finset.card_insert_of_notMem hvr]; omega)
    obtain ⟨sa, sb, hsab⟩ := les_isop c hop (σ' v)
    refine ⟨fun x => if x = a then sa else if x = b then sb else σ' x, ?_⟩
    intro p q hp hq hP
    apply hσ' p q hp hq
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · apply hsab p q hp hq
      · have := hP a (Finset.mem_insert_self _ _)
        simpa using this
      · have := hP b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        simpa [Ne.symm hab] using this
    · have hya : y ≠ a := fun e => har (Finset.mem_insert_of_mem (e ▸ hy))
      have hyb : y ≠ b := fun e => hbr (e ▸ hy)
      have := hP y (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hy))
      simpa [hya, hyb] using this


def Ctx.okE (c : Ctx) : Bool :=
  c.ok && Nat.beq (Nat.succ c.T) (Nat.pow 2 c.S) && Nat.beq (Nat.succ c.M) (Nat.pow 2 (2 * c.S))

lemma okE_parts (c : Ctx) (h : c.okE = true) :
    c.ok = true ∧ c.T = 2 ^ c.S - 1 ∧ c.M = 2 ^ (2 * c.S) - 1 := by
  unfold Ctx.okE at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have e2 : c.T + 1 = 2 ^ c.S := Nat.eq_of_beq_eq_true h2
  have e3 : c.M + 1 = 2 ^ (2 * c.S) := Nat.eq_of_beq_eq_true h3
  exact ⟨h1, by omega, by omega⟩

lemma okE_T (c : Ctx) (h : c.okE = true) (u : ℕ) : c.T.testBit u = decide (u < c.S) := by
  rw [(okE_parts c h).2.1, Nat.testBit_two_pow_sub_one]

lemma okE_M (c : Ctx) (h : c.okE = true) (u : ℕ) : c.M.testBit u = decide (u < 2 * c.S) := by
  rw [(okE_parts c h).2.2, Nat.testBit_two_pow_sub_one]

lemma okE_pair (c : Ctx) (h : c.okE = true) {u : ℕ} (hu : c.T.testBit u = true) :
    c.M.testBit u = true ∧ c.M.testBit (c.S + u) = true ∧ c.T.testBit (c.S + u) = false := by
  rw [okE_T c h, decide_eq_true_eq] at hu
  refine ⟨?_, ?_, ?_⟩
  · rw [okE_M c h, decide_eq_true_eq]
    omega
  · rw [okE_M c h, decide_eq_true_eq]
    omega
  · rw [okE_T c h, decide_eq_false_iff_not]
    omega

lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl

def dm (c : Ctx) (E : ℕ) : ℕ := Nat.land (Nat.xor E (Nat.shiftRight E c.S)) c.T

def pm (c : Ctx) (E : ℕ) : ℕ := Nat.land (Nat.land E (Nat.xor (Nat.shiftRight E c.S) c.T)) c.T

lemma dm_bit (c : Ctx) (E u : ℕ) :
    (dm c E).testBit u = ((E.testBit u ^^ E.testBit (c.S + u)) && c.T.testBit u) := by
  unfold dm
  rw [land_eq, xor_eq, shr_eq, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]

lemma pm_bit (c : Ctx) (E u : ℕ) :
    (pm c E).testBit u =
      ((E.testBit u && (E.testBit (c.S + u) ^^ c.T.testBit u)) && c.T.testBit u) := by
  unfold pm
  rw [land_eq, land_eq, xor_eq, shr_eq, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_shiftRight]

def orD (c : Ctx) (X : List ℕ) (a : ℕ) : ℕ := X.foldl (fun acc E => Nat.lor acc (dm c E)) a

def orP (c : Ctx) (Y : List ℕ) (a : ℕ) : ℕ := Y.foldl (fun acc E => Nat.lor acc (pm c E)) a

lemma foldor_bit (g : ℕ → ℕ) (u : ℕ) : ∀ (X : List ℕ) (a : ℕ),
    (X.foldl (fun acc E => Nat.lor acc (g E)) a).testBit u =
      (a.testBit u || X.any (fun E => (g E).testBit u)) := by
  intro X
  induction X with
  | nil =>
    intro a
    simp
  | cons x X ih =>
    intro a
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, lor_eq, Nat.testBit_or, Bool.or_assoc]

lemma orD_cons (c : Ctx) (v : ℕ) (L : List ℕ) :
    orD c (v :: L) 0 = Nat.lor (orD c L 0) (dm c v) := by
  apply Nat.eq_of_testBit_eq
  intro u
  have h1 : (orD c (v :: L) 0).testBit u =
      ((dm c v).testBit u || L.any (fun E => (dm c E).testBit u)) := by
    unfold orD
    rw [List.foldl_cons, foldor_bit]
    show ((0 ||| dm c v).testBit u || _) = _
    rw [Nat.testBit_or, Nat.zero_testBit, Bool.false_or]
  have h2 : (orD c L 0).testBit u = L.any (fun E => (dm c E).testBit u) := by
    unfold orD
    rw [foldor_bit, Nat.zero_testBit, Bool.false_or]
  rw [h1]
  show _ = (orD c L 0 ||| dm c v).testBit u
  rw [Nat.testBit_or, h2, Bool.or_comm]

lemma orP_snoc (c : Ctx) (Y : List ℕ) (x : ℕ) :
    orP c (Y ++ [x]) 0 = Nat.lor (orP c Y 0) (pm c x) := by
  unfold orP
  rw [List.foldl_append]
  rfl

lemma exists_bit {x : ℕ} (h : Nat.beq x 0 ≠ true) : ∃ q, x.testBit q = true := by
  by_contra hno
  apply h
  have h0 : x = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hb : x.testBit i
    · rfl
    · exact absurd ⟨i, hb⟩ hno
  rw [h0]
  rfl

lemma cov_fail (c : Ctx) (h : c.okE = true) {Y X : List ℕ}
    (hne : Nat.beq (orD c X (orP c Y 0)) c.T ≠ true) :
    ∃ p q, c.M.testBit p = true ∧ c.M.testBit q = true ∧ c.T.testBit p = true ∧
      c.T.testBit q = false ∧ (∀ y ∈ Y, Le p q y) ∧ (∀ x ∈ X, x.testBit p = x.testBit q) := by
  have bit : ∀ u, (orD c X (orP c Y 0)).testBit u =
      (Y.any (fun E => (pm c E).testBit u) || X.any (fun E => (dm c E).testBit u)) := by
    intro u
    unfold orD orP
    rw [foldor_bit, foldor_bit, Nat.zero_testBit, Bool.false_or]
  have hu : ∃ u, c.T.testBit u = true ∧ (orD c X (orP c Y 0)).testBit u = false := by
    by_contra hno
    apply hne
    have e : orD c X (orP c Y 0) = c.T := by
      apply Nat.eq_of_testBit_eq
      intro u
      cases hT : c.T.testBit u
      · rw [bit u]
        have h1 : Y.any (fun E => (pm c E).testBit u) = false := by
          rw [List.any_eq_false]
          intro y _
          rw [pm_bit, hT]
          simp
        have h2 : X.any (fun E => (dm c E).testBit u) = false := by
          rw [List.any_eq_false]
          intro x _
          rw [dm_bit, hT]
          simp
        rw [h1, h2]
        rfl
      · cases hb : (orD c X (orP c Y 0)).testBit u
        · exact absurd ⟨u, hT, hb⟩ hno
        · rfl
    rw [e]
    exact Nat.beq_refl _
  obtain ⟨u, hT, hb⟩ := hu
  obtain ⟨hMu, hMq, hTq⟩ := okE_pair c h hT
  rw [bit u, Bool.or_eq_false_iff, List.any_eq_false, List.any_eq_false] at hb
  refine ⟨u, c.S + u, hMu, hMq, hT, hTq, ?_, ?_⟩
  · intro y hy hyu
    have h1 := hb.1 y hy
    rw [pm_bit, hT, hyu] at h1
    cases hq : y.testBit (c.S + u)
    · rw [hq] at h1
      simp at h1
    · rfl
  · intro x hx
    have h1 := hb.2 x hx
    rw [dm_bit, hT] at h1
    cases hp : x.testBit u <;> cases hq : x.testBit (c.S + u) <;> simp_all

def sepE (c : Ctx) (X : List ℕ) : Bool := Nat.beq (orD c X 0) c.T

lemma sep_of_der (c : Ctx) (hE : c.okE = true) (n : ℕ) (X : Finset ℕ) (L : List ℕ)
    (hXL : ∀ x ∈ X, x ∈ L) (h : Der c n X {c.T}) : sepE c L = true := by
  by_contra hne
  obtain ⟨p, q, hp, hq, hTp, hTq, _, hag⟩ := cov_fail c hE (Y := []) (X := L) hne
  have htt : Ag p q c.T := der_ag c hp hq n _ _ h (fun x hx => hag x (hXL x hx)) c.T
    (Finset.mem_singleton_self _)
  unfold Ag at htt
  rw [hTp, hTq] at htt
  exact Bool.noConfusion htt

def unaAux (c : Ctx) : List ℕ → ℕ → Bool
  | [], acc => Nat.beq acc c.T
  | x :: X, acc => Nat.beq (orD c (x :: X) acc) c.T &&
      (unaAux c X (Nat.lor acc (pm c x)) || unaAux c X (Nat.lor acc (pm c (Nat.xor x c.M))))

def una (c : Ctx) (X : List ℕ) : Bool := unaAux c X 0

lemma unaAux_true (c : Ctx) (hE : c.okE = true) (σ : ℕ → Bool) : ∀ (L Y : List ℕ),
    (∀ p q, c.M.testBit p = true → c.M.testBit q = true → c.T.testBit p = true →
      c.T.testBit q = false → (∀ y ∈ Y, Le p q y) → (∀ x ∈ L, LeS (σ x) p q x) → False) →
    unaAux c L (orP c Y 0) = true := by
  intro L
  induction L with
  | nil =>
    intro Y H
    simp only [unaAux]
    by_contra hne
    obtain ⟨p, q, hp, hq, hTp, hTq, hall, _⟩ := cov_fail c hE (Y := Y) (X := []) hne
    exact H p q hp hq hTp hTq hall (by simp)
  | cons x L ih =>
    intro Y H
    have hmix : Nat.beq (orD c (x :: L) (orP c Y 0)) c.T = true := by
      by_contra hne
      obtain ⟨p, q, hp, hq, hTp, hTq, hY, hag⟩ := cov_fail c hE hne
      refine H p q hp hq hTp hTq hY ?_
      intro z hz
      have e := hag z hz
      cases σ z
      · intro h1
        rw [e]
        exact h1
      · intro h1
        rw [← e]
        exact h1
    simp only [unaAux, hmix, Bool.true_and, Bool.or_eq_true]
    cases hσ : σ x
    · right
      rw [← orP_snoc]
      apply ih
      intro p q hp hq hTp hTq hY' hL'
      refine H p q hp hq hTp hTq (fun y hy => hY' y (List.mem_append_left _ hy)) ?_
      intro z hz
      rcases List.mem_cons.mp hz with hzx | hz
      · rw [hzx, hσ]
        exact le_of_xor hp hq (hY' (x ^^^ c.M) (by rw [← xor_eq]; simp))
      · exact hL' z hz
    · left
      rw [← orP_snoc]
      apply ih
      intro p q hp hq hTp hTq hY' hL'
      refine H p q hp hq hTp hTq (fun y hy => hY' y (List.mem_append_left _ hy)) ?_
      intro z hz
      rcases List.mem_cons.mp hz with hzx | hz
      · rw [hzx, hσ]
        exact hY' x (by simp)
      · exact hL' z hz

lemma una_of_der (c : Ctx) (hE : c.okE = true) (n : ℕ) (X : Finset ℕ) (L : List ℕ)
    (hXL : ∀ x ∈ X, x ∈ L) (h : Der c n X {c.T}) (hc : X.card = n + 1) : una c L = true := by
  unfold una
  obtain ⟨σ, hσ⟩ := der_unate c n X h hc
  have h0 : (0 : ℕ) = orP c [] 0 := rfl
  rw [h0]
  apply unaAux_true c hE σ L []
  intro p q hp hq hTp hTq _ hL
  have h1 := hσ p q hp hq (fun x hx => hL x (hXL x hx)) hTp
  rw [hTq] at h1
  exact Bool.noConfusion h1


def goal (c : Ctx) : List ℕ → Bool
  | [x] => Nat.beq x c.T
  | _ => false

def withN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma withN_eq {α : Type} (n : ℕ) (k : ℕ → α) : withN n k = k n := by
  cases n <;> rfl

def body (c : Ctx) (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) : Bool :=
  X.any (fun a => X.any (fun b => Nat.blt a b &&
    withN (orD c ((X.erase a).erase b) 0) (fun r2 =>
      withN (bif lf then orD c (X.erase b) 0 else 0) (fun rb =>
        withN (bif lf then orD c (X.erase a) 0 else 0) (fun ra =>
          (ops c a b).any (fun v => !(Nat.beq v 0) && !(X.contains v) &&
            withN (dm c v) (fun dv =>
              (Nat.beq (Nat.lor r2 dv) c.T && s (v :: (X.erase a).erase b)) ||
                (lf && ((Nat.beq (Nat.lor rb dv) c.T && s (v :: X.erase b)) ||
                  (Nat.beq (Nat.lor ra dv) c.T && s (v :: X.erase a)))) ||
                (lg && s (v :: X)))))))))

lemma coe_erase_head {X : List ℕ} {a : ℕ} {R : Multiset ℕ} (h : (↑X : Multiset ℕ) = a ::ₘ R) :
    a ∈ X ∧ (↑(X.erase a) : Multiset ℕ) = R := by
  constructor
  · have : a ∈ (↑X : Multiset ℕ) := by rw [h]; simp
    exact Multiset.mem_coe.mp this
  · rw [← Multiset.coe_erase, h, Multiset.erase_cons_head]

lemma body_pick (c : Ctx) (s : List ℕ → Bool) (lf lg : Bool) (L : List ℕ) (a b v : ℕ)
    (rest : Finset ℕ) (hlt : a < b) (hop : IsOp c a b v) (hv0 : v ≠ 0)
    (hL : (↑L : Multiset ℕ) = (insert a (insert b rest)).val)
    (hvX : v ∉ insert a (insert b rest))
    (hs : ∀ L' : List ℕ, (↑L' : Multiset ℕ) = (insert v rest).val → s L' = true)
    (hsp : ∀ L' : List ℕ, (↑L' : Multiset ℕ) = (insert v rest).val → sepE c L' = true)
    (hlf : (insert v rest).card = L.length → lf = true)
    (hlg : (insert v rest).card = L.length + 1 → lg = true) : body c s lf lg L = true := by
  have hmem : ∀ y, y ∈ L ↔ y ∈ insert a (insert b rest) := by
    intro y
    rw [← Multiset.mem_coe, hL, Finset.mem_val]
  have ha : a ∈ L := (hmem a).mpr (Finset.mem_insert_self _ _)
  have hb : b ∈ L := (hmem b).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hvL : v ∉ L := fun h => hvX ((hmem v).mp h)
  have hvr : v ∉ rest := fun h => hvX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have hY : (insert v rest).val = v ::ₘ rest.val := Finset.insert_val_of_notMem hvr
  have hYc : (insert v rest).card = rest.card + 1 := Finset.card_insert_of_notMem hvr
  have hLc : L.length = (insert a (insert b rest)).card := by
    have h1 := congrArg Multiset.card hL
    rw [Multiset.coe_card, Finset.card_val] at h1
    exact h1
  have hsv : ∀ l : List ℕ, (↑l : Multiset ℕ) = rest.val →
      s (v :: l) = true ∧ Nat.beq (Nat.lor (orD c l 0) (dm c v)) c.T = true := by
    intro l hl
    have e : (↑(v :: l) : Multiset ℕ) = (insert v rest).val := by
      rw [hY, ← hl]
      rfl
    refine ⟨hs _ e, ?_⟩
    have h1 := hsp _ e
    unfold sepE at h1
    rw [orD_cons] at h1
    exact h1
  have key : ((Nat.beq (Nat.lor (orD c ((L.erase a).erase b) 0) (dm c v)) c.T &&
        s (v :: (L.erase a).erase b)) ||
      (lf && ((Nat.beq (Nat.lor (bif lf then orD c (L.erase b) 0 else 0) (dm c v)) c.T &&
          s (v :: L.erase b)) ||
        (Nat.beq (Nat.lor (bif lf then orD c (L.erase a) 0 else 0) (dm c v)) c.T &&
          s (v :: L.erase a)))) ||
      (lg && s (v :: L))) = true := by
    by_cases har : a ∈ rest
    · by_cases hbr : b ∈ rest
      · have hX : insert a (insert b rest) = rest := by
          rw [Finset.insert_eq_of_mem hbr, Finset.insert_eq_of_mem har]
        rw [hX] at hL hLc
        have h1 := (hsv L hL).1
        have h2 := hlg (by omega)
        simp only [h1, h2, Bool.and_true, Bool.or_true]
      · have hX : insert a (insert b rest) = insert b rest :=
          Finset.insert_eq_of_mem (Finset.mem_insert_of_mem har)
        rw [hX] at hL hLc
        rw [Finset.insert_val_of_notMem hbr] at hL
        rw [Finset.card_insert_of_notMem hbr] at hLc
        obtain ⟨h1, h3⟩ := hsv (L.erase b) (coe_erase_head hL).2
        have h2 := hlf (by omega)
        subst h2
        simp only [Bool.cond_true, h1, h3, Bool.and_true, Bool.or_true, Bool.true_or]
    · by_cases hbr : b ∈ rest
      · have hX : insert a (insert b rest) = insert a rest := by
          rw [Finset.insert_eq_of_mem hbr]
        rw [hX] at hL hLc
        rw [Finset.insert_val_of_notMem har] at hL
        rw [Finset.card_insert_of_notMem har] at hLc
        obtain ⟨h1, h3⟩ := hsv (L.erase a) (coe_erase_head hL).2
        have h2 := hlf (by omega)
        subst h2
        simp only [Bool.cond_true, h1, h3, Bool.and_true, Bool.or_true, Bool.true_or]
      · have hab' : a ∉ insert b rest := by
          intro h
          rcases Finset.mem_insert.mp h with e | h
          · omega
          · exact har h
        rw [Finset.insert_val_of_notMem hab', Finset.insert_val_of_notMem hbr] at hL
        have h0 := coe_erase_head hL
        obtain ⟨h1, h3⟩ := hsv ((L.erase a).erase b) (coe_erase_head h0.2).2
        simp only [h1, h3, Bool.true_and, Bool.true_or]
  have e0 : Nat.beq v 0 = false := by
    cases h : Nat.beq v 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h) hv0
  have e1 : L.contains v = false := by simpa using hvL
  unfold body
  simp only [withN_eq]
  rw [List.any_eq_true]
  refine ⟨a, ha, ?_⟩
  rw [List.any_eq_true]
  refine ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨Nat.ble_eq_true_of_le hlt, ?_⟩
  rw [List.any_eq_true]
  refine ⟨v, (isOp_iff c a b v).mp hop, ?_⟩
  rw [e0, e1, key]
  rfl

lemma body_complete (c : Ctx) (s : List ℕ → Bool) (lf lg : Bool) (L : List ℕ) (X Y : Finset ℕ)
    (hL : (↑L : Multiset ℕ) = X.val) (hstep : Step c X Y)
    (hs : ∀ L' : List ℕ, (↑L' : Multiset ℕ) = Y.val → s L' = true)
    (hsp : ∀ L' : List ℕ, (↑L' : Multiset ℕ) = Y.val → sepE c L' = true)
    (hlf : Y.card = L.length → lf = true) (hlg : Y.card = L.length + 1 → lg = true) :
    body c s lf lg L = true := by
  obtain ⟨a, b, v, rest, hab, hop, hv0, hvX, rfl, rfl⟩ := hstep
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · exact body_pick c s lf lg L a b v rest hlt hop hv0 hL hvX hs hsp hlf hlg
  · rw [Finset.insert_comm] at hL hvX
    exact body_pick c s lf lg L b a v rest hlt (isOp_comm hop) hv0 hL hvX hs hsp hlf hlg

def search (c : Ctx) : ℕ → List ℕ → Bool
  | 0, X => goal c X
  | f + 1, X =>
    goal c X || (Nat.ble X.length (f + 2) &&
      (bif Nat.ble X.length (f + 1) then sepE c X else una c X) &&
      body c (search c f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X)

lemma search_succ (c : Ctx) (f : ℕ) (X : List ℕ) : search c (f + 1) X =
    (goal c X || (Nat.ble X.length (f + 2) &&
      (bif Nat.ble X.length (f + 1) then sepE c X else una c X) &&
      body c (search c f) (Nat.ble X.length (f + 1)) (Nat.ble X.length f) X)) := by
  rw [search]

theorem search_complete (c : Ctx) (hE : c.okE = true) : ∀ (n fuel : ℕ) (X : Finset ℕ)
    (L : List ℕ), (↑L : Multiset ℕ) = X.val → Der c n X {c.T} → n ≤ fuel →
    search c fuel L = true := by
  intro n
  induction n with
  | zero =>
    intro fuel X L hL h _
    have hX : X = {c.T} := h
    subst hX
    have hL' : L = [c.T] := Multiset.coe_eq_singleton.mp (by rw [hL]; rfl)
    subst hL'
    cases fuel with
    | zero => simp [search, goal]
    | succ f => simp [search_succ, goal]
  | succ n ih =>
    intro fuel X L hL h hn
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have mem : ∀ (Z : Finset ℕ) (L' : List ℕ), (↑L' : Multiset ℕ) = Z.val → ∀ y ∈ Z, y ∈ L' := by
      intro Z L' hL' y hy
      rw [← Multiset.mem_coe, hL']
      exact Finset.mem_val.mpr hy
    have hXL := mem X L hL
    have hLc : L.length = X.card := by
      have h1 := congrArg Multiset.card hL
      rw [Multiset.coe_card, Finset.card_val] at h1
      exact h1
    have hsz := der_card c (n + 1) _ _ h
    simp only [Finset.card_singleton] at hsz
    have hsep : (bif Nat.ble L.length (f + 1) then sepE c L else una c L) = true := by
      cases hb : Nat.ble L.length (f + 1)
      · have hgt : ¬ L.length ≤ f + 1 := by
          intro hle
          rw [Nat.ble_eq_true_of_le hle] at hb
          exact Bool.noConfusion hb
        simp only [Bool.cond_false]
        exact una_of_der c hE (n + 1) X L hXL h (by omega)
      · simp only [Bool.cond_true]
        exact sep_of_der c hE (n + 1) X L hXL h
    obtain ⟨Y, hstep, hder⟩ := h
    have hszY := der_card c n _ _ hder
    simp only [Finset.card_singleton] at hszY
    have hguard : Nat.ble L.length (f + 2) = true := Nat.ble_eq_true_of_le (by omega)
    have key := body_complete c (search c f) (Nat.ble L.length (f + 1)) (Nat.ble L.length f) L X Y
      hL hstep (fun L' hL' => ih f Y L' hL' hder (by omega))
      (fun L' hL' => sep_of_der c hE n Y L' (mem Y L' hL') hder)
      (fun hc => Nat.ble_eq_true_of_le (by omega))
      (fun hc => Nat.ble_eq_true_of_le (by omega))
    rw [search_succ, key, hguard, hsep]
    simp

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (fun s => a :: s)

lemma mem_subs : ∀ (l s : List ℕ), s.Sublist l → s ∈ subs l := by
  intro l
  induction l with
  | nil =>
    intro s h
    have : s = [] := List.sublist_nil.mp h
    subst this
    simp [subs]
  | cons a l ih =>
    intro s h
    rw [List.sublist_cons_iff] at h
    simp only [subs, List.mem_append, List.mem_map]
    rcases h with h | ⟨r, rfl, hr⟩
    · exact Or.inl (ih s h)
    · exact Or.inr ⟨r, ih r hr, rfl⟩

theorem leaf (c : Ctx) (hE : c.okE = true) (base : List ℕ) (hnd : base.Nodup)
    (hgood : ∀ a ∈ base, goodB c a = true) (K : ℕ)
    (hchk : (subs base).all (fun S => !(search c K S)) = true) :
    ¬ Reach c K (insert 0 base.toFinset) c.T := by
  have hok := (okE_parts c hE).1
  intro h
  obtain ⟨S, hS, n, hn, hD⟩ := compress c (ok_z c hok) c.T (ok_T0 c hok) K _ (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact good_zero c
    · exact good_of_B c (hgood a (List.mem_toFinset.mp ha))) h
  have hSb : ∀ x ∈ S, x ∈ base := by
    intro x hx
    have h1 := Finset.mem_erase.mp (hS hx)
    rcases Finset.mem_insert.mp h1.2 with e | h2
    · exact absurd e h1.1
    · exact List.mem_toFinset.mp h2
  have hsub : (base.filter (fun i => decide (i ∈ S))).Sublist base := List.filter_sublist
  have e : (↑(base.filter (fun i => decide (i ∈ S))) : Multiset ℕ) = S.val := by
    symm
    apply (Multiset.Nodup.ext S.nodup (Multiset.coe_nodup.mpr (hnd.filter _))).mpr
    intro x
    simp only [Finset.mem_val, Multiset.mem_coe, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      exact ⟨hSb x hx, hx⟩
    · exact fun hx => hx.2
  have hc := List.all_eq_true.mp hchk _ (mem_subs _ _ hsub)
  simp only [Bool.not_eq_true'] at hc
  have hs := search_complete c hE n K S _ e hD hn
  rw [hc] at hs
  exact Bool.false_ne_true hs

def F : ℕ := 18446744073709551615

def base6 : List ℕ :=
  [12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920,
    18446462603027742720, 18446744069414584320]

lemma F_bit : ∀ p, p < 64 → F.testBit p = true := by decide

def gm (g : Gate) (w : List ℕ) : ℕ :=
  match g.op, g.inputs with
  | GateOp.and, [] => F
  | GateOp.and, [a] => w.getD a 0
  | GateOp.and, a :: b :: _ => w.getD a 0 &&& w.getD b 0
  | GateOp.or, [] => 0
  | GateOp.or, [a] => w.getD a 0
  | GateOp.or, a :: b :: _ => w.getD a 0 ||| w.getD b 0
  | GateOp.not, [] => F
  | GateOp.not, a :: _ => w.getD a 0 ^^^ F
  | _, _ => 0

def mw (gs : List Gate) : List ℕ := gs.foldl (fun w g => w ++ [gm g w]) base6

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

lemma getD_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map (fun m => m.testBit p)).getD i false = (w.getD i 0).testBit p := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

lemma gm_tb (p : ℕ) (hp : p < 64) (g : Gate) (hg : Ok g) (w : List ℕ) :
    (gm g w).testBit p =
      g.op.eval (g.inputs.map fun i => (w.map (fun m => m.testBit p)).getD i false) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  have hM := F_bit p hp
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_and]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval]
    | [a], _ =>
      simp [gm, GateOp.eval]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_or]
      cases w[a]? <;> cases w[b]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => simp [gm, GateOp.eval, hM]
    | [a], _ =>
      simp [gm, GateOp.eval, Nat.testBit_xor, hM]
      cases w[a]? <;> simp
    | [a, b], _ =>
      simp [gm, GateOp.eval, Nat.testBit_xor, hM]
      cases w[a]? <;> simp
    | _ :: _ :: _ :: _, h => simp at h

lemma fold_tb (p : ℕ) (hp : p < 64) : ∀ (gs : List Gate) (wm : List ℕ), (∀ g ∈ gs, Ok g) →
    (gs.foldl (fun w g => w ++ [gm g w]) wm).map (fun m => m.testBit p) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (wm.map (fun m => m.testBit p)) := by
  intro gs
  induction gs with
  | nil =>
    intro wm _
    rfl
  | cons g gs ih =>
    intro wm h
    simp only [List.foldl_cons]
    rw [ih (wm ++ [gm g wm]) (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    rw [List.map_append, List.map_singleton, gm_tb p hp g (h g (by simp)) wm]

lemma ti_lt : ∀ x : Fin 6 → Bool, tableIndex x < 64 := by decide

lemma base_tb : ∀ x : Fin 6 → Bool,
    base6.map (fun m => m.testBit (tableIndex x)) = List.ofFn x := by
  decide

lemma ti_of : ∀ i : Fin 64, tableIndex (fun k : Fin 6 => (i : ℕ).testBit k) = (i : ℕ) := by decide

lemma wires_tb (C : Circuit) (hC : FanInTwo C) (x : Fin 6 → Bool) :
    (mw C.gates).map (fun m => m.testBit (tableIndex x)) = C.wires (List.ofFn x) := by
  unfold mw Circuit.wires
  rw [fold_tb _ (ti_lt x) C.gates base6 (fun g hg => hC g hg), base_tb x]

lemma eval_tb (C : Circuit) (hC : FanInTwo C) (x : Fin 6 → Bool) :
    C.eval (List.ofFn x) = ((mw C.gates).getD C.output 0).testBit (tableIndex x) := by
  unfold Circuit.eval
  rw [← wires_tb C hC x, getD_tb]

lemma out_mask (C : Circuit) (hC : FanInTwo C) (T0 : ℕ) (hT : T0 < 2 ^ 64)
    (hR : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T0.testBit (tableIndex x)) :
    (mw C.gates).getD C.output 0 &&& F = T0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 64
  · have h := hR (fun k : Fin 6 => i.testBit k)
    rw [eval_tb C hC] at h
    have e := ti_of ⟨i, hi⟩
    simp only at e
    rw [e] at h
    rw [h, F_bit i hi, Bool.and_true]
  · have h1 : F.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : F < 2 ^ 64)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : T0.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2, Bool.and_false]

def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | GateOp.and, [_, _] => true
  | GateOp.or, [_, _] => true
  | _, _ => false

def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

lemma rs_full (c : Ctx) (hz : c.M.testBit c.z = true) : rs c c.M = 0 := by
  unfold rs
  rw [land_eq, Nat.and_self]
  have h := nrm_xor c hz 0
  rw [Nat.zero_xor, nrm_zero] at h
  exact h

lemma rs_xor (c : Ctx) (hz : c.M.testBit c.z = true) (x : ℕ) : rs c (x ^^^ c.M) = rs c x := by
  unfold rs
  rw [land_eq, land_eq, land_xor_sub (fun _ h => h), nrm_xor c hz]

lemma isOp_and (c : Ctx) (x y : ℕ) : IsOp c (rs c x) (rs c y) (rs c (x &&& y)) := by
  refine ⟨x &&& c.M, y &&& c.M, rs_side c c (fun _ h => h) (Or.inl rfl),
    rs_side c c (fun _ h => h) (Or.inl rfl), ?_⟩
  unfold rs
  congr 1
  rw [land_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> cases c.M.testBit i <;> rfl

lemma isOp_or (c : Ctx) (hz : c.M.testBit c.z = true) (x y : ℕ) :
    IsOp c (rs c x) (rs c y) (rs c (x ||| y)) := by
  have h := isOp_and c (x ^^^ c.M) (y ^^^ c.M)
  rw [rs_xor c hz, rs_xor c hz] at h
  have e : rs c (x ||| y) = rs c ((x ^^^ c.M) &&& (y ^^^ c.M)) := by
    have e1 : (x ||| y) &&& c.M = (((x ^^^ c.M) &&& (y ^^^ c.M)) &&& c.M) ^^^ c.M := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
      cases x.testBit i <;> cases y.testBit i <;> cases c.M.testBit i <;> rfl
    unfold rs
    rw [land_eq, land_eq, e1, nrm_xor c hz]
  rw [e]
  exact h

lemma gm_cls (c : Ctx) (hz : c.M.testBit c.z = true) (hM : c.M = F) (g : Gate) (hg : Ok g)
    (ws : List ℕ) (A : Finset ℕ) (h0 : 0 ∈ A) (hws : ∀ w ∈ ws, rs c w ∈ A) :
    rs c (gm g ws) ∈ A ∨
      (isBin g = true ∧ ∃ a ∈ A, ∃ b ∈ A, IsOp c a b (rs c (gm g ws))) := by
  have hget : ∀ i, rs c (ws.getD i 0) ∈ A := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none =>
      simp only [Option.getD_none]
      rw [rs_zero]
      exact h0
    | some w =>
      simp only [Option.getD_some]
      exact hws w (List.mem_of_getElem? h)
  have hF : rs c F ∈ A := by
    rw [← hM, rs_full c hz]
    exact h0
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => exact Or.inl hF
    | [a], _ => exact Or.inl (hget a)
    | [a, b], _ =>
      exact Or.inr ⟨rfl, _, hget a, _, hget b, isOp_and c _ _⟩
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ =>
      left
      show rs c 0 ∈ A
      rw [rs_zero]
      exact h0
    | [a], _ => exact Or.inl (hget a)
    | [a, b], _ =>
      exact Or.inr ⟨rfl, _, hget a, _, hget b, isOp_or c hz _ _⟩
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact Or.inl hF
    | [a], _ =>
      left
      show rs c (ws.getD a 0 ^^^ F) ∈ A
      rw [← hM, rs_xor c hz]
      exact hget a
    | [a, b], _ =>
      left
      show rs c (ws.getD a 0 ^^^ F) ∈ A
      rw [← hM, rs_xor c hz]
      exact hget a
    | _ :: _ :: _ :: _, h => simp at h

lemma reach_gates (c : Ctx) (hz : c.M.testBit c.z = true) (hM : c.M = F) :
    ∀ (gs : List Gate), (∀ g ∈ gs, Ok g) → ∀ (ws : List ℕ) (A : Finset ℕ), 0 ∈ A →
      (∀ w ∈ ws, rs c w ∈ A) → ∀ o : ℕ,
      Reach c (gs.countP isBin) A (rs c ((gs.foldl (fun w g => w ++ [gm g w]) ws).getD o 0)) := by
  intro gs
  induction gs with
  | nil =>
    intro _ ws A h0 hws o
    show rs c (ws.getD o 0) ∈ A
    rw [List.getD_eq_getElem?_getD]
    cases h : ws[o]? with
    | none =>
      simp only [Option.getD_none]
      rw [rs_zero]
      exact h0
    | some w =>
      simp only [Option.getD_some]
      exact hws w (List.mem_of_getElem? h)
  | cons g gs ih =>
    intro hok ws A h0 hws o
    simp only [List.foldl_cons]
    have hg := hok g (by simp)
    have hok' : ∀ g' ∈ gs, Ok g' := fun g' hg' => hok g' (List.mem_cons_of_mem _ hg')
    rcases gm_cls c hz hM g hg ws A h0 hws with h1 | ⟨hb, a, ha, b, hb', hop⟩
    · have hws' : ∀ w ∈ ws ++ [gm g ws], rs c w ∈ A := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws w hw
        · rw [List.mem_singleton] at hw
          rw [hw]
          exact h1
      refine reach_le c _ ?_ A (ih hok' _ A h0 hws' o)
      rw [List.countP_cons]
      exact Nat.le_add_right _ _
    · have hws' : ∀ w ∈ ws ++ [gm g ws], rs c w ∈ insert (rs c (gm g ws)) A := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact Finset.mem_insert_of_mem (hws w hw)
        · rw [List.mem_singleton] at hw
          rw [hw]
          exact Finset.mem_insert_self _ _
      have h2 := ih hok' _ (insert (rs c (gm g ws)) A) (Finset.mem_insert_of_mem h0) hws' o
      have e : (g :: gs).countP isBin = gs.countP isBin + 1 := by
        rw [List.countP_cons, hb]
        rfl
      rw [e]
      exact Or.inr ⟨a, ha, b, hb', _, hop, h2⟩


lemma le_zero (p q : ℕ) : Le p q 0 := by
  intro h
  simp at h

lemma le_or {p q a b : ℕ} (ha : Le p q a) (hb : Le p q b) : Le p q (a ||| b) := by
  unfold Le at *
  simp only [Nat.testBit_or, Bool.or_eq_true]
  exact fun h => h.elim (fun h => Or.inl (ha h)) (fun h => Or.inr (hb h))

lemma getD_le {p q : ℕ} {ws : List ℕ} (h : ∀ w ∈ ws, Le p q w) (i : ℕ) : Le p q (ws.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : ws[i]? with
  | none =>
    simp only [Option.getD_none]
    exact le_zero p q
  | some w =>
    simp only [Option.getD_some]
    exact h w (List.mem_of_getElem? hi)

lemma gm_le {p q : ℕ} (hq : q < 64) (g : Gate) (hg : Ok g) (hn : isNot g = false) (ws : List ℕ)
    (hws : ∀ w ∈ ws, Le p q w) : Le p q (gm g ws) := by
  obtain ⟨o, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  dsimp only at hlen
  rcases hop with rfl | rfl | rfl
  · match inputs, hlen with
    | [], _ => exact fun _ => F_bit q hq
    | [a], _ => exact getD_le hws a
    | [a, b], _ => exact le_and (getD_le hws a) (getD_le hws b)
    | _ :: _ :: _ :: _, h => simp at h
  · match inputs, hlen with
    | [], _ => exact le_zero p q
    | [a], _ => exact getD_le hws a
    | [a, b], _ => exact le_or (getD_le hws a) (getD_le hws b)
    | _ :: _ :: _ :: _, h => simp at h
  · simp [isNot] at hn

lemma fold_le {p q : ℕ} (hq : q < 64) : ∀ (gs : List Gate), (∀ g ∈ gs, Ok g) →
    (∀ g ∈ gs, isNot g = false) → ∀ ws : List ℕ, (∀ w ∈ ws, Le p q w) →
    ∀ w ∈ gs.foldl (fun w g => w ++ [gm g w]) ws, Le p q w := by
  intro gs
  induction gs with
  | nil =>
    intro _ _ ws h
    exact h
  | cons g gs ih =>
    intro hok hn ws hws
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' => hn g' (List.mem_cons_of_mem _ hg'))
    intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact hws w hw
    · rw [List.mem_singleton] at hw
      rw [hw]
      exact gm_le hq g (hok g (by simp)) (hn g (by simp)) ws hws

lemma not_split : ∀ gs : List Gate, gs.countP isNot = 1 →
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧ (∀ h ∈ pre, isNot h = false) ∧
      (∀ h ∈ post, isNot h = false) := by
  intro gs
  induction gs with
  | nil =>
    intro h
    simp at h
  | cons g gs ih =>
    intro h
    rw [List.countP_cons] at h
    cases hg : isNot g
    · rw [hg] at h
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h
      obtain ⟨pre, g', post, rfl, hg', hpre, hpost⟩ := ih h
      refine ⟨g :: pre, g', post, rfl, hg', ?_, hpost⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hpre x hx
    · rw [hg] at h
      simp only [ite_true] at h
      have h' : gs.countP isNot = 0 := by omega
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have := List.countP_eq_zero.mp h' x hx
      simpa using this

theorem two_nots (gs : List Gate) (hok : ∀ g ∈ gs, Ok g) (o p1 p2 p3 p4 : ℕ)
    (h2 : p2 < 64) (h3 : p3 < 64) (h4 : p4 < 64)
    (hb12 : ∀ w ∈ base6, Le p1 p2 w) (hb23 : ∀ w ∈ base6, Le p2 p3 w)
    (hb34 : ∀ w ∈ base6, Le p3 p4 w)
    (t1 : ((mw gs).getD o 0).testBit p1 = true) (t2 : ((mw gs).getD o 0).testBit p2 = false)
    (t3 : ((mw gs).getD o 0).testBit p3 = true) (t4 : ((mw gs).getD o 0).testBit p4 = false) :
    2 ≤ gs.countP isNot := by
  by_contra hlt
  have hcases : gs.countP isNot = 0 ∨ gs.countP isNot = 1 := by omega
  rcases hcases with h0 | h0
  · have hn : ∀ g ∈ gs, isNot g = false := by
      intro g hg
      have := List.countP_eq_zero.mp h0 g hg
      simpa using this
    have hall := fold_le h2 gs hok hn base6 hb12
    have h5 := getD_le hall o t1
    unfold mw at t2
    rw [t2] at h5
    exact Bool.noConfusion h5
  · obtain ⟨pre, g, post, rfl, hg, hpre, hpost⟩ := not_split gs h0
    have okpre : ∀ g' ∈ pre, Ok g' := fun g' hg' => hok g' (by simp [hg'])
    have okpost : ∀ g' ∈ post, Ok g' := fun g' hg' => hok g' (by simp [hg'])
    have okg : Ok g := hok g (by simp)
    unfold mw at t1 t2 t3 t4
    rw [List.foldl_append, List.foldl_cons] at t1 t2 t3 t4
    have W12 := fold_le h2 pre okpre hpre base6 hb12
    have W23 := fold_le h3 pre okpre hpre base6 hb23
    have W34 := fold_le h4 pre okpre hpre base6 hb34
    generalize pre.foldl (fun w g => w ++ [gm g w]) base6 = W1 at t1 t2 t3 t4 W12 W23 W34
    have after : ∀ p q : ℕ, q < 64 → (∀ w ∈ W1, Le p q w) → Le p q (gm g W1) →
        Le p q ((post.foldl (fun w g => w ++ [gm g w]) (W1 ++ [gm g W1])).getD o 0) := by
      intro p q hq hW hm
      apply getD_le
      apply fold_le hq post okpost hpost
      intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hW w hw
      · rw [List.mem_singleton] at hw
        rw [hw]
        exact hm
    have n12 : ¬ Le p1 p2 (gm g W1) := by
      intro hm
      have h5 := after p1 p2 h2 W12 hm t1
      rw [t2] at h5
      exact Bool.noConfusion h5
    have n34 : ¬ Le p3 p4 (gm g W1) := by
      intro hm
      have h5 := after p3 p4 h4 W34 hm t3
      rw [t4] at h5
      exact Bool.noConfusion h5
    obtain ⟨o', inputs⟩ := g
    have ho : o' = GateOp.not := by
      cases o' <;> simp [isNot] at hg ⊢
    subst ho
    match inputs with
    | [] => exact n12 (fun _ => F_bit p2 h2)
    | a :: tl =>
      have e : gm ⟨GateOp.not, a :: tl⟩ W1 = W1.getD a 0 ^^^ F := rfl
      rw [e] at n12 n34
      have a2 : (W1.getD a 0).testBit p2 = true := by
        cases hc : (W1.getD a 0).testBit p2
        · exfalso
          apply n12
          intro _
          rw [Nat.testBit_xor, F_bit p2 h2, hc]
          rfl
        · rfl
      have a3 : (W1.getD a 0).testBit p3 = false := by
        cases hc : (W1.getD a 0).testBit p3
        · rfl
        · exfalso
          apply n34
          intro h5
          rw [Nat.testBit_xor, F_bit p3 h3, hc] at h5
          exact absurd h5 (by decide)
      have h5 := getD_le W23 a a2
      rw [a3] at h5
      exact Bool.noConfusion h5

lemma count_le : ∀ gs : List Gate, gs.countP isBin + gs.countP isNot ≤ gs.length := by
  intro gs
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    have hdis : ¬ (isBin g = true ∧ isNot g = true) := by
      obtain ⟨o, inputs⟩ := g
      cases o <;> simp [isBin, isNot]
    have h1 : (if isBin g = true then 1 else 0) + (if isNot g = true then 1 else 0) ≤ 1 := by
      cases hb : isBin g <;> cases hn : isNot g
      · simp
      · simp
      · simp
      · exact absurd ⟨hb, hn⟩ hdis
    omega

theorem lower_bound (c : Ctx) (hok : c.ok = true) (hM : c.M = F) (T0 : ℕ) (hT : T0 < 2 ^ 64)
    (hcT : nrm c T0 = c.T) (base : List ℕ) (hbase : ∀ w ∈ base6, rs c w ∈ insert 0 base.toFinset)
    (L : ℕ) (hNR : ¬ Reach c L (insert 0 base.toFinset) c.T) (p1 p2 p3 p4 : ℕ)
    (h1 : p1 < 64) (h2 : p2 < 64) (h3 : p3 < 64) (h4 : p4 < 64)
    (hb12 : ∀ w ∈ base6, Le p1 p2 w) (hb23 : ∀ w ∈ base6, Le p2 p3 w)
    (hb34 : ∀ w ∈ base6, Le p3 p4 w)
    (t1 : T0.testBit p1 = true) (t2 : T0.testBit p2 = false)
    (t3 : T0.testBit p3 = true) (t4 : T0.testBit p4 = false)
    (C : Circuit) (hC : FanInTwo C)
    (hev : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T0.testBit (tableIndex x)) :
    L + 3 ≤ C.size := by
  have hout := out_mask C hC T0 hT hev
  have hz := ok_z c hok
  have hok' : ∀ g ∈ C.gates, Ok g := fun g hg => hC g hg
  have hr := reach_gates c hz hM C.gates hok' base6 (insert 0 base.toFinset)
    (Finset.mem_insert_self _ _) hbase C.output
  have e : rs c ((C.gates.foldl (fun w g => w ++ [gm g w]) base6).getD C.output 0) = c.T := by
    unfold rs
    rw [hM, land_eq]
    unfold mw at hout
    rw [hout, hcT]
  rw [e] at hr
  have hbin : L + 1 ≤ C.gates.countP isBin := by
    by_contra hlt
    exact hNR (reach_le c _ (by omega) _ hr)
  have bit : ∀ p, p < 64 → ((mw C.gates).getD C.output 0).testBit p = T0.testBit p := by
    intro p hp
    rw [← hout, Nat.testBit_and, F_bit p hp, Bool.and_true]
  have hnot := two_nots C.gates hok' C.output p1 p2 p3 p4 h2 h3 h4 hb12 hb23 hb34
    (by rw [bit p1 h1]; exact t1) (by rw [bit p2 h2]; exact t2)
    (by rw [bit p3 h3]; exact t3) (by rw [bit p4 h4]; exact t4)
  have hcount := count_le C.gates
  unfold Circuit.size
  omega

lemma sub_of_land {m' m : ℕ} (h : Nat.land m' m = m') :
    ∀ i, m'.testBit i = true → m.testBit i = true := by
  intro i hi
  rw [← h, land_eq, Nat.testBit_and, Bool.and_eq_true] at hi
  exact hi.2

def inB (base : List ℕ) (v : ℕ) : Bool := Nat.beq v 0 || base.any (fun b => Nat.beq b v)

lemma inB_mem {base : List ℕ} {v : ℕ} (h : inB base v = true) : v ∈ insert 0 base.toFinset := by
  unfold inB at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.eq_of_beq_eq_true h]
    exact Finset.mem_insert_self _ _
  · rw [List.any_eq_true] at h
    obtain ⟨b, hb, hbv⟩ := h
    rw [← Nat.eq_of_beq_eq_true hbv]
    exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr hb)

def ruleOK (c c' : Ctx) (x p q : ℕ) (base base' : List ℕ) : Bool :=
  c'.ok && Nat.beq (Nat.land c'.M c.M) c'.M && tb c.M p && tb c.M q && Nat.beq (rs c' x) 0 &&
    base.all (fun a => Nat.beq a x || Nat.beq (Nat.land (Nat.shiftRight a p) 1)
      (Nat.land (Nat.shiftRight a q) 1)) &&
    !(Nat.beq c.T x) && tb c.T p && !(tb c.T q) &&
    base.all (fun a => inB base' (rs c' a)) && Nat.beq (rs c' c.T) c'.T

lemma ag_of_shift {a p q : ℕ}
    (h : Nat.beq (Nat.land (Nat.shiftRight a p) 1) (Nat.land (Nat.shiftRight a q) 1) = true) :
    Ag p q a := by
  have h1 := Nat.eq_of_beq_eq_true h
  unfold Ag
  rw [← tb_eq, ← tb_eq]
  unfold tb
  rw [h1]

theorem rule1 (c c' : Ctx) (x p q : ℕ) (base base' : List ℕ)
    (h : ruleOK c c' x p q base base' = true) (k : ℕ)
    (child : ¬ Reach c' k (insert 0 base'.toFinset) c'.T) :
    ¬ Reach c (k + 1) (insert 0 base.toFinset) c.T := by
  unfold ruleOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok', hsub⟩, hp⟩, hq⟩, hx⟩, hbase⟩, htx⟩, htp⟩, htq⟩, himg⟩, hT⟩ := h
  rw [tb_eq] at hp hq htp
  have hsub' := sub_of_land (Nat.eq_of_beq_eq_true hsub)
  have hx' := Nat.eq_of_beq_eq_true hx
  have hT' := Nat.eq_of_beq_eq_true hT
  have hz' := ok_z c' hok'
  intro hr
  have hA : ∀ a ∈ insert 0 base.toFinset, a = x ∨ Ag p q a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inr (ag_zero p q)
    · have h1 := List.all_eq_true.mp hbase a (List.mem_toFinset.mp ha)
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl (Nat.eq_of_beq_eq_true h1)
      · exact Or.inr (ag_of_shift h1)
  rcases plus1 c c' hsub' hz' x p q hp hq hx' c.T (k + 1) _ hA hr with h1 | ⟨k', hk, h1⟩
  · rcases h1 with h1 | h1
    · rw [h1, Nat.beq_refl] at htx
      exact Bool.noConfusion htx
    · unfold Ag at h1
      rw [tb_eq, ← h1, htp] at htq
      exact Bool.noConfusion htq
  · have hk' : k' = k := by omega
    subst hk'
    rw [hT'] at h1
    apply child
    apply reach_sub c' _ k' _ _ _ h1
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [rs_zero]
        exact Finset.mem_insert_self _ _
      · exact inB_mem (List.all_eq_true.mp himg a (List.mem_toFinset.mp ha))

def leafOK (c : Ctx) (base : List ℕ) : Bool :=
  c.okE && base.all (fun a => goodB c a) && decide base.Nodup

theorem leaf' (c : Ctx) (base : List ℕ) (h : leafOK c base = true) (K : ℕ)
    (hchk : (subs base).all (fun S => !(search c K S)) = true) :
    ¬ Reach c K (insert 0 base.toFinset) c.T := by
  unfold leafOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hgood⟩, hnd⟩ := h
  exact leaf c hok base hnd (fun a ha => List.all_eq_true.mp hgood a ha) K hchk

def chainOK (T0 p1 p2 p3 p4 : ℕ) : Bool :=
  Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 && Nat.blt p4 64 &&
    base6.all (fun w => (!(tb w p1) || tb w p2) && (!(tb w p2) || tb w p3) &&
      (!(tb w p3) || tb w p4)) &&
    tb T0 p1 && !(tb T0 p2) && tb T0 p3 && !(tb T0 p4)

def rootOK (c : Ctx) (T0 : ℕ) (base : List ℕ) : Bool :=
  c.ok && Nat.beq c.M F && Nat.blt T0 18446744073709551616 && Nat.beq (nrm c T0) c.T &&
    base6.all (fun w => inB base (rs c w))

lemma le_of_B {w p q : ℕ} (h : (!(tb w p) || tb w q) = true) : Le p q w := by
  intro h1
  rw [tb_eq, tb_eq, h1] at h
  simpa using h

theorem lower (c : Ctx) (T0 : ℕ) (base : List ℕ) (hroot : rootOK c T0 base = true) (L : ℕ)
    (hNR : ¬ Reach c L (insert 0 base.toFinset) c.T) (p1 p2 p3 p4 : ℕ)
    (hchain : chainOK T0 p1 p2 p3 p4 = true) (C : Circuit) (hC : FanInTwo C)
    (hev : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T0.testBit (tableIndex x)) :
    L + 3 ≤ C.size := by
  unfold rootOK at hroot
  simp only [Bool.and_eq_true] at hroot
  obtain ⟨⟨⟨⟨hok, hM⟩, hT⟩, hcT⟩, hbase⟩ := hroot
  unfold chainOK at hchain
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchain
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hb⟩, t1⟩, t2⟩, t3⟩, t4⟩ := hchain
  rw [tb_eq] at t1 t2 t3 t4
  have hb' := List.all_eq_true.mp hb
  have hT' : T0 < 2 ^ 64 := lt_of_lt_of_eq (Nat.le_of_ble_eq_true hT) (by norm_num)
  exact lower_bound c hok (Nat.eq_of_beq_eq_true hM) T0 hT' (Nat.eq_of_beq_eq_true hcT) base
    (fun w hw => inB_mem (List.all_eq_true.mp hbase w hw)) L hNR p1 p2 p3 p4
    (Nat.le_of_ble_eq_true h1) (Nat.le_of_ble_eq_true h2) (Nat.le_of_ble_eq_true h3)
    (Nat.le_of_ble_eq_true h4)
    (fun w hw => le_of_B (by
      have := hb' w hw
      simp only [Bool.and_eq_true] at this
      exact this.1.1))
    (fun w hw => le_of_B (by
      have := hb' w hw
      simp only [Bool.and_eq_true] at this
      exact this.1.2))
    (fun w hw => le_of_B (by
      have := hb' w hw
      simp only [Bool.and_eq_true] at this
      exact this.2))
    t1 t2 t3 t4 C hC hev

def okB (g : Gate) : Bool :=
  (match g.op with
    | GateOp.and => true
    | GateOp.or => true
    | GateOp.not => true
    | _ => false) && Nat.ble g.inputs.length 2

lemma ok_of_B (g : Gate) (h : okB g = true) : Ok g := by
  unfold okB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, Nat.le_of_ble_eq_true h2⟩
  obtain ⟨o, inputs⟩ := g
  cases o <;> simp at h1 ⊢

theorem upper (W : Circuit) (T0 V : ℕ)
    (h : (W.gates.all okB && Nat.ble W.gates.length V &&
      Nat.beq ((mw W.gates).getD W.output 0) T0) = true) :
    HasCircuitSize 6 (fun x : Fin 6 → Bool => T0.testBit (tableIndex x)) V := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hW, hsz⟩, hout⟩ := h
  have hF : FanInTwo W := fun g hg => ok_of_B g (List.all_eq_true.mp hW g hg)
  refine ⟨W, hF, Nat.le_of_ble_eq_true hsz, fun x => ?_⟩
  rw [eval_tb W hF x, Nat.eq_of_beq_eq_true hout]

def kids (c : Ctx) (lf lg : Bool) (X : List ℕ) : List (List ℕ) :=
  X.flatMap (fun a => X.flatMap (fun b => bif Nat.blt a b then
    withN (orD c ((X.erase a).erase b) 0) (fun r2 =>
      withN (bif lf then orD c (X.erase b) 0 else 0) (fun rb =>
        withN (bif lf then orD c (X.erase a) 0 else 0) (fun ra =>
          (ops c a b).flatMap (fun v => bif !(Nat.beq v 0) && !(X.contains v) then
            withN (dm c v) (fun dv =>
              ((bif Nat.beq (Nat.lor r2 dv) c.T then [v :: (X.erase a).erase b] else []) ++
                (bif lf then
                  (bif Nat.beq (Nat.lor rb dv) c.T then [v :: X.erase b] else []) ++
                    (bif Nat.beq (Nat.lor ra dv) c.T then [v :: X.erase a] else [])
                else [])) ++ (bif lg then [v :: X] else []))
          else [])))) else []))

lemma any_bif {α : Type} (t : Bool) (l : List α) (s : α → Bool) :
    (bif t then l else []).any s = (t && l.any s) := by
  cases t <;> simp

lemma body_kids (c : Ctx) (s : List ℕ → Bool) (lf lg : Bool) (X : List ℕ) :
    body c s lf lg X = (kids c lf lg X).any s := by
  unfold body kids
  simp only [withN_eq, List.any_flatMap, any_bif, List.any_append, List.any_cons, List.any_nil,
    Bool.or_false]

lemma search_of_goal (c : Ctx) (f : ℕ) (X : List ℕ) (h : goal c X = true) :
    search c f X = true := by
  cases f with
  | zero => simpa [search] using h
  | succ f => simp [search_succ, h]

def front (c : Ctx) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, X => [X]
  | d + 1, f, X =>
    bif goal c X then [X]
    else bif Nat.ble X.length (f + d + 2) &&
        (bif Nat.ble X.length (f + d + 1) then sepE c X else una c X) then
      (kids c (Nat.ble X.length (f + d + 1)) (Nat.ble X.length (f + d)) X).flatMap (front c d f)
    else []

lemma front_sound (c : Ctx) : ∀ (d f : ℕ) (X : List ℕ),
    (∀ L ∈ front c d f X, search c f L = false) → search c (f + d) X = false := by
  intro d
  induction d with
  | zero =>
    intro f X h
    exact h X (by simp [front])
  | succ d ih =>
    intro f X h
    have e : f + (d + 1) = (f + d) + 1 := by omega
    rw [e, search_succ]
    cases hg : goal c X
    · simp only [Bool.false_or]
      cases ht : (Nat.ble X.length (f + d + 2) &&
          (bif Nat.ble X.length (f + d + 1) then sepE c X else una c X))
      · simp only [Bool.false_and]
      · simp only [Bool.true_and]
        rw [body_kids]
        rw [List.any_eq_false]
        intro K hK
        have h1 := ih f K (by
          intro L hL
          apply h L
          simp only [front, hg, ht, Bool.cond_false, Bool.cond_true]
          exact List.mem_flatMap.mpr ⟨K, hK, hL⟩)
        rw [h1]
        exact Bool.false_ne_true
    · exfalso
      have h1 := h X (by simp [front, hg])
      rw [search_of_goal c f X hg] at h1
      exact Bool.noConfusion h1

def pickAux {α : Type} (m j : ℕ) : ℕ → List α → List α
  | _, [] => []
  | i, x :: l => bif Nat.beq (i % m) j then x :: pickAux m j (i + 1) l else pickAux m j (i + 1) l

lemma mem_pick {α : Type} (m : ℕ) (hm : 0 < m) (x : α) : ∀ (l : List α) (i : ℕ), x ∈ l →
    ∃ j, j < m ∧ x ∈ pickAux m j i l := by
  intro l
  induction l with
  | nil =>
    intro i h
    simp at h
  | cons y l ih =>
    intro i h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨i % m, Nat.mod_lt _ hm, ?_⟩
      simp [pickAux]
    · obtain ⟨j, hj, hx⟩ := ih (i + 1) h
      refine ⟨j, hj, ?_⟩
      simp only [pickAux]
      cases Nat.beq (i % m) j
      · simpa using hx
      · simpa using Or.inr hx

lemma lt_step {P : ℕ → Prop} (n : ℕ) (h : P n) (ih : ∀ j, j < n → P j) : ∀ j, j < n + 1 → P j := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
  · exact ih j h1
  · rw [h1]
    exact h

lemma lt_zero {P : ℕ → Prop} : ∀ j, j < 0 → P j := fun j hj => absurd hj (Nat.not_lt_zero j)

theorem leafS (c : Ctx) (base : List ℕ) (h : leafOK c base = true) (d f m : ℕ) (hm : 0 < m)
    (hch : ∀ j, j < m → (pickAux m j 0 ((subs base).flatMap (front c d f))).all
      (fun L => !(search c f L)) = true) :
    ¬ Reach c (f + d) (insert 0 base.toFinset) c.T := by
  apply leaf' c base h
  rw [List.all_eq_true]
  intro S hS
  rw [Bool.not_eq_true']
  apply front_sound
  intro L hL
  obtain ⟨j, hj, hx⟩ := mem_pick m hm L _ 0 (List.mem_flatMap.mpr ⟨S, hS, hL⟩)
  have h1 := List.all_eq_true.mp (hch j hj) L hx
  simpa using h1

lemma step_rs (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) {A : Finset ℕ} {a b w t k : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hop : IsOp c a b w)
    (h : Reach c' k (insert 0 ((insert w A).image (rs c'))) (rs c' t)) :
    Reach c' (k + 1) (insert 0 (A.image (rs c'))) (rs c' t) := by
  refine Or.inr ⟨rs c' a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha), rs c' b,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb), rs c' w, isOp_rs c c' hsub hz' hop, ?_⟩
  rw [Finset.image_insert, Finset.insert_comm] at h
  exact h

lemma dead_rs (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) {A : Finset ℕ} {a b w t k : ℕ} (ha : rs c' a = 0) (hb : b ∈ A)
    (hop : IsOp c a b w) (h : Reach c k (insert w A) t) :
    Reach c' k (insert 0 (A.image (rs c'))) (rs c' t) := by
  have hom := reach_rs c c' hsub hz' t k _ h
  rw [Finset.image_insert] at hom
  have h1 := isOp_rs c c' hsub hz' hop
  rw [ha] at h1
  apply reach_sub c' _ k _ _ _ hom
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · rcases isOp_zero c' hz' (good_rs c' hz' b) h1 with h0 | h0
    · rw [h0]
      exact Finset.mem_insert_self _ _
    · rw [h0]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hb)
  · exact Finset.mem_insert_of_mem hy

lemma absorb_v (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) (v : ℕ) (hv : rs c' v = 0) (t : ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ), v ∈ A → Reach c k A t →
      (Reach c k (A.erase v) t ∨ t = v) ∨
        ∃ k', k = k' + 1 ∧ Reach c' k' (insert 0 (A.image (rs c'))) (rs c' t) := by
  intro k
  induction k with
  | zero =>
    intro A _ h
    by_cases htv : t = v
    · exact Or.inl (Or.inr htv)
    · exact Or.inl (Or.inl (Finset.mem_erase.mpr ⟨htv, h⟩))
  | succ k ih =>
    intro A hvA h
    rcases h with h | ⟨a, ha, b, hb, w, hop, h⟩
    · by_cases htv : t = v
      · exact Or.inl (Or.inr htv)
      · exact Or.inl (Or.inl (Or.inl (Finset.mem_erase.mpr ⟨htv, h⟩)))
    · by_cases hav : a = v
      · exact Or.inr ⟨k, rfl, dead_rs c c' hsub hz' (by rw [hav]; exact hv) hb hop h⟩
      · by_cases hbv : b = v
        · exact Or.inr ⟨k, rfl, dead_rs c c' hsub hz' (by rw [hbv]; exact hv) ha (isOp_comm hop) h⟩
        · have ha' : a ∈ A.erase v := Finset.mem_erase.mpr ⟨hav, ha⟩
          have hb' : b ∈ A.erase v := Finset.mem_erase.mpr ⟨hbv, hb⟩
          rcases ih (insert w A) (Finset.mem_insert_of_mem hvA) h with (h1 | h1) | ⟨k', hk, h1⟩
          · left
            left
            by_cases hwv : w = v
            · rw [hwv, Finset.insert_eq_of_mem hvA] at h1
              exact reach_succ c t k _ h1
            · rw [Finset.erase_insert_of_ne hwv] at h1
              exact Or.inr ⟨a, ha', b, hb', w, hop, h1⟩
          · exact Or.inl (Or.inr h1)
          · exact Or.inr ⟨k' + 1, by omega, step_rs c c' hsub hz' ha hb hop h1⟩

lemma kill_rs (c c' : Ctx) (hsub : ∀ i, c'.M.testBit i = true → c.M.testBit i = true)
    (hz' : c'.M.testBit c'.z = true) {y b' : ℕ} (hk : y &&& c'.M = 0) :
    rs c' (nrm c (y &&& b')) = 0 := by
  rw [rs_nrm c c' hsub hz']
  unfold rs
  have e : Nat.land (y &&& b') c'.M = 0 := by
    rw [land_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    have h1 : (y &&& c'.M).testBit i = false := by
      rw [hk]
      simp
    rw [Nat.testBit_and] at h1
    simp only [Nat.testBit_and, Nat.zero_testBit]
    cases hy : y.testBit i <;> cases hm : c'.M.testBit i <;> simp_all
  rw [e, nrm_zero]

lemma plus2 (c c0 c1 : Ctx) (hsub0 : ∀ i, c0.M.testBit i = true → c.M.testBit i = true)
    (hz0 : c0.M.testBit c0.z = true) (hsub1 : ∀ i, c1.M.testBit i = true → c.M.testBit i = true)
    (hz1 : c1.M.testBit c1.z = true) (x p q : ℕ) (hp : c.M.testBit p = true)
    (hq : c.M.testBit q = true) (hk0 : x &&& c0.M = 0) (hk1 : (x ^^^ c.M) &&& c1.M = 0) (t : ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ), (∀ a ∈ A, a = x ∨ Ag p q a) → Reach c k A t →
      (t = x ∨ Ag p q t) ∨ (∃ k0, k = k0 + 1 ∧ Reach c k0 A t) ∨ (rs c0 t = 0 ∨ rs c1 t = 0) ∨
        ∃ k2, k = k2 + 2 ∧ (Reach c0 k2 (insert 0 (A.image (rs c0))) (rs c0 t) ∨
          Reach c1 k2 (insert 0 (A.image (rs c1))) (rs c1 t)) := by
  intro k
  induction k with
  | zero =>
    intro A hA h
    exact Or.inl (hA t h)
  | succ k ih =>
    intro A hA h
    rcases h with h | ⟨a, ha, b, hb, w, hop, h⟩
    · exact Or.inl (hA t h)
    · have reader : ∀ a b : ℕ, a = x → b ∈ A → IsOp c a b w →
          (∃ k0, k + 1 = k0 + 1 ∧ Reach c k0 A t) ∨ (rs c0 t = 0 ∨ rs c1 t = 0) ∨
            ∃ k2, k + 1 = k2 + 2 ∧ (Reach c0 k2 (insert 0 (A.image (rs c0))) (rs c0 t) ∨
              Reach c1 k2 (insert 0 (A.image (rs c1))) (rs c1 t)) := by
        intro a b hax _ hop
        obtain ⟨a', b', ha', _, hw⟩ := hop
        rw [hax] at ha'
        have fin : ∀ c' : Ctx, (∀ i, c'.M.testBit i = true → c.M.testBit i = true) →
            c'.M.testBit c'.z = true → rs c' w = 0 →
            (Reach c k A t ∨ rs c' t = 0) ∨
              ∃ k', k = k' + 1 ∧ Reach c' k' (insert 0 (A.image (rs c'))) (rs c' t) := by
          intro c' hsub hz' hw0
          rcases absorb_v c c' hsub hz' w hw0 t k (insert w A) (Finset.mem_insert_self _ _) h with
            (h1 | h1) | ⟨k', hk, h1⟩
          · left
            left
            apply reach_sub c t k _ _ _ h1
            intro y hy
            have hy' := Finset.mem_erase.mp hy
            rcases Finset.mem_insert.mp hy'.2 with e | e
            · exact absurd e hy'.1
            · exact e
          · left
            right
            rw [h1]
            exact hw0
          · right
            refine ⟨k', hk, ?_⟩
            apply reach_sub c' _ k' _ _ _ h1
            intro y hy
            rcases Finset.mem_insert.mp hy with e | hy
            · rw [e]
              exact Finset.mem_insert_self _ _
            · rw [Finset.image_insert] at hy
              rcases Finset.mem_insert.mp hy with e | hy
              · rw [e, hw0]
                exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem hy
        rcases ha' with e | e
        · have hw0 : rs c0 w = 0 := by
            rw [hw, e]
            exact kill_rs c c0 hsub0 hz0 hk0
          rcases fin c0 hsub0 hz0 hw0 with (h1 | h1) | ⟨k', hk, h1⟩
          · exact Or.inl ⟨k, rfl, h1⟩
          · exact Or.inr (Or.inl (Or.inl h1))
          · exact Or.inr (Or.inr ⟨k', by omega, Or.inl h1⟩)
        · have hw0 : rs c1 w = 0 := by
            rw [hw, e]
            exact kill_rs c c1 hsub1 hz1 hk1
          rcases fin c1 hsub1 hz1 hw0 with (h1 | h1) | ⟨k', hk, h1⟩
          · exact Or.inl ⟨k, rfl, h1⟩
          · exact Or.inr (Or.inl (Or.inr h1))
          · exact Or.inr (Or.inr ⟨k', by omega, Or.inr h1⟩)
      by_cases hax : a = x
      · exact Or.inr (reader a b hax hb hop)
      · by_cases hbx : b = x
        · exact Or.inr (reader b a hbx ha (isOp_comm hop))
        · have hagV : Ag p q w := ag_isop c hp hq hop ((hA a ha).resolve_left hax)
            ((hA b hb).resolve_left hbx)
          have hA' : ∀ y ∈ insert w A, y = x ∨ Ag p q y := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Or.inr hagV
            · exact hA y hy
          rcases ih _ hA' h with h1 | ⟨k0, hk, h1⟩ | h1 | ⟨k2, hk, h1 | h1⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨k0 + 1, by omega, Or.inr ⟨a, ha, b, hb, w, hop, h1⟩⟩)
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr ⟨k2 + 1, by omega,
              Or.inl (step_rs c c0 hsub0 hz0 ha hb hop h1)⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨k2 + 1, by omega,
              Or.inr (step_rs c c1 hsub1 hz1 ha hb hop h1)⟩))

def rule2OK (c c0 c1 : Ctx) (x p q : ℕ) (base base0 base1 : List ℕ) : Bool :=
  c0.ok && c1.ok && Nat.beq (Nat.land c0.M c.M) c0.M && Nat.beq (Nat.land c1.M c.M) c1.M &&
    tb c.M p && tb c.M q && Nat.beq (Nat.land x c0.M) 0 &&
    Nat.beq (Nat.land (Nat.xor x c.M) c1.M) 0 &&
    base.all (fun a => Nat.beq a x || Nat.beq (Nat.land (Nat.shiftRight a p) 1)
      (Nat.land (Nat.shiftRight a q) 1)) &&
    !(Nat.beq c.T x) && tb c.T p && !(tb c.T q) &&
    base.all (fun a => inB base0 (rs c0 a)) && base.all (fun a => inB base1 (rs c1 a)) &&
    Nat.beq (rs c0 c.T) c0.T && Nat.beq (rs c1 c.T) c1.T

theorem rule2 (c c0 c1 : Ctx) (x p q : ℕ) (base base0 base1 : List ℕ)
    (h : rule2OK c c0 c1 x p q base base0 base1 = true) (k : ℕ)
    (child0 : ¬ Reach c0 k (insert 0 base0.toFinset) c0.T)
    (child1 : ¬ Reach c1 k (insert 0 base1.toFinset) c1.T) :
    ¬ Reach c (k + 2) (insert 0 base.toFinset) c.T := by
  unfold rule2OK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hok0, hok1⟩, hs0⟩, hs1⟩, hp⟩, hq⟩, hk0⟩, hk1⟩, hbase⟩, htx⟩, htp⟩, htq⟩,
    himg0⟩, himg1⟩, hT0⟩, hT1⟩ := h
  rw [tb_eq] at hp hq htp
  have hsub0 := sub_of_land (Nat.eq_of_beq_eq_true hs0)
  have hsub1 := sub_of_land (Nat.eq_of_beq_eq_true hs1)
  have hz0 := ok_z c0 hok0
  have hz1 := ok_z c1 hok1
  have hk0' : x &&& c0.M = 0 := Nat.eq_of_beq_eq_true hk0
  have hk1' : (x ^^^ c.M) &&& c1.M = 0 := Nat.eq_of_beq_eq_true hk1
  have hT0' := Nat.eq_of_beq_eq_true hT0
  have hT1' := Nat.eq_of_beq_eq_true hT1
  intro hr
  have hA : ∀ a ∈ insert 0 base.toFinset, a = x ∨ Ag p q a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inr (ag_zero p q)
    · have h1 := List.all_eq_true.mp hbase a (List.mem_toFinset.mp ha)
      rw [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl (Nat.eq_of_beq_eq_true h1)
      · exact Or.inr (ag_of_shift h1)
  have sub : ∀ (c' : Ctx) (base' : List ℕ), (base.all (fun a => inB base' (rs c' a)) = true) →
      ∀ y ∈ insert 0 ((insert 0 base.toFinset).image (rs c')), y ∈ insert 0 base'.toFinset := by
    intro c' base' himg y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rw [rs_zero]
        exact Finset.mem_insert_self _ _
      · exact inB_mem (List.all_eq_true.mp himg a (List.mem_toFinset.mp ha))
  classical
  have hex : ∃ m, Reach c m (insert 0 base.toFinset) c.T := ⟨k + 2, hr⟩
  have hm := Nat.find_spec hex
  have hle : Nat.find hex ≤ k + 2 := Nat.find_min' hex hr
  have hmin : ∀ m', m' < Nat.find hex → ¬ Reach c m' (insert 0 base.toFinset) c.T :=
    fun m' hm' => Nat.find_min hex hm'
  rcases plus2 c c0 c1 hsub0 hz0 hsub1 hz1 x p q hp hq hk0' hk1' c.T (Nat.find hex) _ hA hm with
    h1 | ⟨k0, hk, h1⟩ | h1 | ⟨k2, hk, h1 | h1⟩
  · rcases h1 with h1 | h1
    · rw [h1, Nat.beq_refl] at htx
      exact Bool.noConfusion htx
    · unfold Ag at h1
      rw [tb_eq, ← h1, htp] at htq
      exact Bool.noConfusion htq
  · exact hmin k0 (by omega) h1
  · rcases h1 with h1 | h1
    · rw [hT0'] at h1
      exact ok_T0 c0 hok0 h1
    · rw [hT1'] at h1
      exact ok_T0 c1 hok1 h1
  · rw [hT0'] at h1
    exact child0 (reach_le c0 _ (by omega) _ (reach_sub c0 _ k2 _ _ (sub c0 base0 himg0) h1))
  · rw [hT1'] at h1
    exact child1 (reach_le c1 _ (by omega) _ (reach_sub c1 _ k2 _ _ (sub c1 base1 himg1) h1))

def expand (φ : List ℕ) (x : ℕ) : ℕ := φ.foldr (fun p acc => Nat.bit (tb x p) acc) 0

lemma expand_bit (x : ℕ) : ∀ (φ : List ℕ) (j : ℕ),
    (expand φ x).testBit j = (decide (j < φ.length) && x.testBit (φ.getD j 0)) := by
  intro φ
  induction φ with
  | nil =>
    intro j
    simp [expand]
  | cons p φ ih =>
    intro j
    have e : expand (p :: φ) x = Nat.bit (tb x p) (expand φ x) := rfl
    rw [e]
    cases j with
    | zero =>
      rw [Nat.testBit_bit_zero, tb_eq]
      simp
    | succ j =>
      rw [Nat.testBit_bit_succ, ih j]
      simp

lemma ex_and (φ : List ℕ) (a b : ℕ) : expand φ (a &&& b) = expand φ a &&& expand φ b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [expand_bit, Nat.testBit_and]
  cases decide (j < φ.length) <;> cases a.testBit (φ.getD j 0) <;>
    cases b.testBit (φ.getD j 0) <;> rfl

lemma ex_xor (c cE : Ctx) (φ : List ℕ) (hφ : ∀ p ∈ φ, c.M.testBit p = true)
    (hM : cE.M = 2 ^ φ.length - 1) (a : ℕ) : expand φ (a ^^^ c.M) = expand φ a ^^^ cE.M := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [expand_bit, Nat.testBit_xor, hM, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < φ.length
  · have hm : c.M.testBit φ[j] = true := hφ _ (List.getElem_mem hj)
    simp [hj, hm]
  · simp [hj]

lemma ex_nrm (c cE : Ctx) (φ : List ℕ) (hφ : ∀ p ∈ φ, c.M.testBit p = true)
    (hM : cE.M = 2 ^ φ.length - 1) (hz1 : cE.z < φ.length) (hz2 : φ.getD cE.z 0 = c.z) (y : ℕ) :
    expand φ (nrm c y) = nrm cE (expand φ y) := by
  have hb : (expand φ y).testBit cE.z = y.testBit c.z := by
    rw [expand_bit, hz2]
    simp [hz1]
  unfold nrm
  rw [tb_eq, tb_eq, hb]
  cases y.testBit c.z
  · rfl
  · show expand φ (y ^^^ c.M) = expand φ y ^^^ cE.M
    exact ex_xor c cE φ hφ hM y

lemma isOp_ex (c cE : Ctx) (φ : List ℕ) (hφ : ∀ p ∈ φ, c.M.testBit p = true)
    (hM : cE.M = 2 ^ φ.length - 1) (hz1 : cE.z < φ.length) (hz2 : φ.getD cE.z 0 = c.z)
    {a b v : ℕ} (h : IsOp c a b v) : IsOp cE (expand φ a) (expand φ b) (expand φ v) := by
  obtain ⟨a', b', ha, hb, rfl⟩ := h
  refine ⟨expand φ a', expand φ b', ?_, ?_, ?_⟩
  · rcases ha with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (ex_xor c cE φ hφ hM a)
  · rcases hb with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (ex_xor c cE φ hφ hM b)
  · rw [ex_nrm c cE φ hφ hM hz1 hz2, ex_and]

lemma reach_ex (c cE : Ctx) (φ : List ℕ) (hφ : ∀ p ∈ φ, c.M.testBit p = true)
    (hM : cE.M = 2 ^ φ.length - 1) (hz1 : cE.z < φ.length) (hz2 : φ.getD cE.z 0 = c.z) (t : ℕ) :
    ∀ (k : ℕ) (A : Finset ℕ), Reach c k A t → Reach cE k (A.image (expand φ)) (expand φ t) := by
  intro k
  induction k with
  | zero =>
    intro A h
    exact Finset.mem_image_of_mem _ h
  | succ k ih =>
    intro A h
    rcases h with h | ⟨a, ha, b, hb, v, hop, h⟩
    · exact Or.inl (Finset.mem_image_of_mem _ h)
    · refine Or.inr ⟨expand φ a, Finset.mem_image_of_mem _ ha, expand φ b,
        Finset.mem_image_of_mem _ hb, expand φ v, isOp_ex c cE φ hφ hM hz1 hz2 hop, ?_⟩
      have h2 := ih _ h
      rwa [Finset.image_insert] at h2

def phi (ones zeros : List ℕ) : List ℕ :=
  ones.flatMap (fun p => zeros.map (fun _ => p)) ++ ones.flatMap (fun _ => zeros)

def exOK (c cE : Ctx) (φ base baseE : List ℕ) : Bool :=
  Nat.beq (Nat.succ cE.M) (Nat.pow 2 φ.length) && φ.all (fun p => tb c.M p) &&
    Nat.blt cE.z φ.length && Nat.beq (φ.getD cE.z 0) c.z &&
    base.all (fun a => inB baseE (expand φ a)) && Nat.beq (expand φ c.T) cE.T

theorem ruleX (c cE : Ctx) (φ base baseE : List ℕ) (h : exOK c cE φ base baseE = true) (k : ℕ)
    (child : ¬ Reach cE k (insert 0 baseE.toFinset) cE.T) :
    ¬ Reach c k (insert 0 base.toFinset) c.T := by
  unfold exOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hM : cE.M = 2 ^ φ.length - 1 := by
    have e : cE.M + 1 = 2 ^ φ.length := Nat.eq_of_beq_eq_true h1
    omega
  have hφ : ∀ p ∈ φ, c.M.testBit p = true := by
    intro p hp
    have := List.all_eq_true.mp h2 p hp
    rwa [tb_eq] at this
  have hz1 : cE.z < φ.length := Nat.le_of_ble_eq_true h3
  have hz2 := Nat.eq_of_beq_eq_true h4
  have hT := Nat.eq_of_beq_eq_true h6
  intro hr
  have h7 := reach_ex c cE φ hφ hM hz1 hz2 c.T k _ hr
  rw [hT] at h7
  apply child
  apply reach_sub cE _ k _ _ _ h7
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_insert.mp ha with rfl | ha
  · have e : expand φ 0 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp [expand_bit]
    rw [e]
    exact Finset.mem_insert_self _ _
  · exact inB_mem (List.all_eq_true.mp h5 a (List.mem_toFinset.mp ha))

def c0 : Ctx := ⟨18446744073709551615, 2, 9871758458393713923, 0⟩

def b0 : List ℕ := [12297829382473034410, 3689348814741910323, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

def c1 : Ctx := ⟨1085102592571150095, 0, 504410906420838924, 0⟩

def b1 : List ℕ := [723401728380766730, 868082074056920076, 1080880403494997760, 1085086035472220160, 1085102592318504960]

def c2 : Ctx := ⟨16557098929935, 0, 7748121002508, 0⟩

def b2 : List ℕ := [11038065953290, 13245679143948, 16492674420480, 16557098926080]

def c3 : Ctx := ⟨3855, 0, 524, 0⟩

def b3 : List ℕ := [2570, 3084, 3840]

def c4 : Ctx := ⟨2570, 1, 520, 0⟩

def b4 : List ℕ := [2056, 2560]

def e4 : Ctx := ⟨255, 4, 15, 4⟩

def be4 : List ℕ := [163, 172]

theorem m4 : ¬ Reach e4 1 (insert 0 be4.toFinset) e4.T :=
  leaf' e4 be4 (by decide +kernel) 1 (by decide +kernel)

theorem n4 : ¬ Reach c4 1 (insert 0 b4.toFinset) c4.T :=
  ruleX c4 e4 (phi [3, 9] [1, 11]) b4 be4 (by decide +kernel) 1 m4

theorem n3 : ¬ Reach c3 2 (insert 0 b3.toFinset) c3.T :=
  rule1 c3 c4 2570 9 8 b3 b4 (by decide +kernel) 1 n4

def c5 : Ctx := ⟨16557098926080, 34, 8808977924096, 0⟩

def b5 : List ℕ := [11038065950720, 3311419785216, 16492674416640]

def c6 : Ctx := ⟨11038065950720, 33, 2233382993920, 0⟩

def b6 : List ℕ := [8830452760576, 10995116277760]

def e6 : Ctx := ⟨255, 4, 15, 4⟩

def be6 : List ℕ := [163, 172]

theorem m6 : ¬ Reach e6 1 (insert 0 be6.toFinset) e6.T :=
  leaf' e6 be6 (by decide +kernel) 1 (by decide +kernel)

theorem n6 : ¬ Reach c6 1 (insert 0 b6.toFinset) c6.T :=
  ruleX c6 e6 (phi [35, 41] [33, 43]) b6 be6 (by decide +kernel) 1 m6

theorem n5 : ¬ Reach c5 2 (insert 0 b5.toFinset) c5.T :=
  rule1 c5 c6 11038065950720 43 42 b5 b6 (by decide +kernel) 1 n6

theorem n2 : ¬ Reach c2 4 (insert 0 b2.toFinset) c2.T :=
  rule2 c2 c3 c5 16557098926080 40 8 b2 b3 b5 (by decide +kernel) 2 n3 n5

def c7 : Ctx := ⟨1085086035472220160, 16, 504403158299836416, 0⟩

def b7 : List ℕ := [723390690314813440, 868068828377776128, 1080863910820577280, 1085086035219578880]

def c8 : Ctx := ⟨361695345157406720, 16, 360287970189901824, 0⟩

def b8 : List ℕ := [289356276125925376, 360287970273525760, 361695345073192960]

def c9 : Ctx := ⟨289356276125925376, 26, 288230376151973888, 0⟩

def b9 : List ℕ := [1125899907104768, 289356276058554368]

def e9 : Ctx := ⟨255, 4, 15, 4⟩

def be9 : List ℕ := [163, 172]

theorem m9 : ¬ Reach e9 1 (insert 0 be9.toFinset) e9.T :=
  leaf' e9 be9 (by decide +kernel) 1 (by decide +kernel)

theorem n9 : ¬ Reach c9 1 (insert 0 b9.toFinset) c9.T :=
  ruleX c9 e9 (phi [18, 58] [26, 50]) b9 be9 (by decide +kernel) 1 m9

theorem n8 : ¬ Reach c8 2 (insert 0 b8.toFinset) c8.T :=
  rule1 c8 c9 289356276125925376 18 16 b8 b9 (by decide +kernel) 1 n9

def c10 : Ctx := ⟨723390690314813440, 17, 144115188109934592, 0⟩

def b10 : List ℕ := [578712552251850752, 720575940547051520, 723390690146385920]

def c11 : Ctx := ⟨168427520, 17, 34078720, 0⟩

def b11 : List ℕ := [134742016, 167772160]

def e11 : Ctx := ⟨255, 4, 15, 4⟩

def be11 : List ℕ := [163, 172]

theorem m11 : ¬ Reach e11 1 (insert 0 be11.toFinset) e11.T :=
  leaf' e11 be11 (by decide +kernel) 1 (by decide +kernel)

theorem n11 : ¬ Reach c11 1 (insert 0 b11.toFinset) c11.T :=
  ruleX c11 e11 (phi [19, 25] [17, 27]) b11 be11 (by decide +kernel) 1 m11

theorem n10 : ¬ Reach c10 2 (insert 0 b10.toFinset) c10.T :=
  rule1 c10 c11 723390690146385920 19 51 b10 b11 (by decide +kernel) 1 n11

theorem n7 : ¬ Reach c7 4 (insert 0 b7.toFinset) c7.T :=
  rule2 c7 c8 c10 723390690314813440 25 24 b7 b8 b10 (by decide +kernel) 2 n8 n10

theorem n1 : ¬ Reach c1 6 (insert 0 b1.toFinset) c1.T :=
  rule2 c1 c2 c7 1085086035472220160 34 50 b1 b2 b7 (by decide +kernel) 4 n2 n7

def c12 : Ctx := ⟨17361641481138401520, 4, 9291066772243402752, 0⟩

def b12 : List ℕ := [11574427654092267680, 13889313184910721216, 17294086455919964160, 17361376567555522560, 17361641477096079360]

def c13 : Ctx := ⟨3472328296227680304, 4, 13510799150551040, 0⟩

def b13 : List ℕ := [2314885530818453536, 3458817291183992832, 3472275313511104512, 3472328295419215872]

def c14 : Ctx := ⟨1157442765409226768, 4, 4503599895810048, 0⟩

def b14 : List ℕ := [1152939097061330944, 1157425104503701504, 1157442765139738624]

def c15 : Ctx := ⟨1157425104503701504, 28, 1152921504607895552, 0⟩

def b15 : List ℕ := [4503599628419072, 1157425104234217472]

def e15 : Ctx := ⟨255, 4, 15, 4⟩

def be15 : List ℕ := [163, 172]

theorem m15 : ¬ Reach e15 2 (insert 0 be15.toFinset) e15.T :=
  leaf' e15 be15 (by decide +kernel) 2 (by decide +kernel)

theorem n15 : ¬ Reach c15 2 (insert 0 b15.toFinset) c15.T :=
  ruleX c15 e15 (phi [20, 60] [28, 52]) b15 be15 (by decide +kernel) 2 m15

theorem n14 : ¬ Reach c14 3 (insert 0 b14.toFinset) c14.T :=
  rule1 c14 c15 1157425104503701504 52 36 b14 b15 (by decide +kernel) 2 n15

theorem n13 : ¬ Reach c13 4 (insert 0 b13.toFinset) c13.T :=
  rule1 c13 c14 2314885530818453536 12 13 b13 b14 (by decide +kernel) 3 n14

def c16 : Ctx := ⟨13889313184910721216, 14, 4611757211817869504, 0⟩

def b16 : List ℕ := [9259542123273814144, 54044020174749888, 13889101254044418048, 13889313181676863488]

def c17 : Ctx := ⟨4629771061636907072, 6, 18014399583240192, 0⟩

def b17 : List ℕ := [4611756388245323776, 4629700418014806016, 4629771060558954496]

def c18 : Ctx := ⟨4629700418014806016, 30, 4611686018431582208, 0⟩

def b18 : List ℕ := [18014398513676288, 4629700416936869888]

def e18 : Ctx := ⟨255, 4, 15, 4⟩

def be18 : List ℕ := [163, 172]

theorem m18 : ¬ Reach e18 2 (insert 0 be18.toFinset) e18.T :=
  leaf' e18 be18 (by decide +kernel) 2 (by decide +kernel)

theorem n18 : ¬ Reach c18 2 (insert 0 b18.toFinset) c18.T :=
  ruleX c18 e18 (phi [22, 62] [30, 54]) b18 be18 (by decide +kernel) 2 m18

theorem n17 : ¬ Reach c17 3 (insert 0 b17.toFinset) c17.T :=
  rule1 c17 c18 4629700418014806016 54 38 b17 b18 (by decide +kernel) 2 n18

theorem n16 : ¬ Reach c16 4 (insert 0 b16.toFinset) c16.T :=
  rule1 c16 c17 9259542123273814144 46 47 b16 b17 (by decide +kernel) 3 n17

theorem n12 : ¬ Reach c12 6 (insert 0 b12.toFinset) c12.T :=
  rule2 c12 c13 c16 13889313184910721216 15 13 b12 b13 b16 (by decide +kernel) 4 n13 n16

theorem n0 : ¬ Reach c0 8 (insert 0 b0.toFinset) c0.T :=
  rule2 c0 c1 c12 17361641481138401520 0 4 b0 b1 b12 (by decide +kernel) 6 n1 n12

def W : Circuit := ⟨[⟨GateOp.and, [0, 1]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [9, 8]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.or, [15, 10]⟩], 16⟩

end PEqualNP.Outside.V_meta_129617__k11.Helpers

theorem PEqualNP.Outside.V_meta_129617__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574985615315837692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574985615315837692 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129617__k11.Helpers.upper PEqualNP.Outside.V_meta_129617__k11.Helpers.W 8574985615315837692 11 (by decide +kernel),
    fun t ht => by
      obtain ⟨C, hC, hs, hev⟩ := ht
      exact le_trans (PEqualNP.Outside.V_meta_129617__k11.Helpers.lower PEqualNP.Outside.V_meta_129617__k11.Helpers.c0 8574985615315837692 PEqualNP.Outside.V_meta_129617__k11.Helpers.b0 (by decide +kernel) 8 PEqualNP.Outside.V_meta_129617__k11.Helpers.n0 2 10 42 43
        (by decide +kernel) C hC hev) hs⟩
