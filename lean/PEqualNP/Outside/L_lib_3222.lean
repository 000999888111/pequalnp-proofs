import PEqualNP.Defs

-- L-lib-3222 (lane O1): odd endpoint sets of series-parallel triangle networks, via a 52-set closed family.

namespace PEqualNP.Outside.L_lib_3222_aux

def pv : Fin 6 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]
def invI : Fin 6 → Fin 6 := ![0, 1, 2, 4, 3, 5]
def dI : Fin 6 → Fin 6 → Fin 6 := ![![0, 1, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3], ![2, 3, 0, 1, 5, 4], ![4, 5, 1, 0, 3, 2], ![3, 2, 5, 4, 0, 1], ![5, 4, 3, 2, 1, 0]]
def evenI : Fin 6 → Bool := ![true, false, false, true, true, false]
def Fm : List ℕ := [0, 32, 16, 48, 8, 40, 24, 56, 4, 36, 20, 52, 12, 44, 28, 60, 2, 34, 18, 50, 10, 42, 26, 58, 6, 38, 22, 14, 30, 1, 33, 17, 49, 9, 41, 25, 5, 37, 21, 53, 13, 45, 3, 35, 19, 51, 11, 43, 7, 23, 15, 63]
def tbl3 : List (ℕ × ℕ) := [(0, 0), (11, 11), (11, 13), (3, 11), (11, 19), (9, 10), (11, 273), (11, 257), (11, 37), (11, 161), (9, 12), (11, 129), (11, 48), (11, 33), (11, 17), (9, 8), (11, 22), (11, 266), (11, 24), (10, 22), (3, 19), (11, 258), (10, 13), (1, 10), (11, 84), (10, 10), (11, 20), (0, 0), (10, 37), (0, 0), (8, 12), (0, 0), (11, 38), (11, 40), (11, 140), (10, 38), (11, 98), (11, 34), (10, 12), (0, 0), (3, 37), (10, 11), (11, 132), (1, 12), (10, 19), (8, 10), (0, 0), (0, 0), (9, 20), (11, 10), (11, 12), (8, 8), (11, 66), (9, 16), (0, 0), (0, 0), (11, 68), (0, 0), (9, 24), (0, 0), (1, 8), (0, 0), (0, 0), (0, 10)]

def okB (B : Fin 3 → Fin 3 → Bool) (x y : Fin 6) : Bool :=
  decide (∀ a b : Fin 3, B a b = true → pv x a ≠ pv y b)

def bdV (v : Fin 9 → Bool) : Fin 3 → Fin 3 → Bool := fun a b => v ⟨3*a.val+b.val, by omega⟩

def bdN (m : ℕ) : Fin 3 → Fin 3 → Bool := fun a b => m.testBit (3*a.val+b.val)


def seriesR (r1 r2 : Fin 6 → Bool) : Fin 6 → Bool := fun h =>
  Bool.xor (r1 0 && r2 (dI 0 h)) (Bool.xor (r1 1 && r2 (dI 1 h)) (Bool.xor (r1 2 && r2 (dI 2 h))
    (Bool.xor (r1 3 && r2 (dI 3 h)) (Bool.xor (r1 4 && r2 (dI 4 h)) (r1 5 && r2 (dI 5 h))))))

def andR (r1 r2 : Fin 6 → Bool) : Fin 6 → Bool := fun h => r1 h && r2 h

def missN (R : Fin 6 → Bool) : ℕ :=
  (if R 0 then 0 else 1) + (if R 1 then 0 else 1) + (if R 2 then 0 else 1) +
  (if R 3 then 0 else 1) + (if R 4 then 0 else 1) + (if R 5 then 0 else 1)

def possB (R : Fin 6 → Bool) : Bool :=
  decide (missN R = 0 ∨ 3 ≤ missN R ∨
    (missN R = 2 ∧ ∃ a b, R a = false ∧ R b = false ∧ evenI a ≠ evenI b))

def midx (R : Fin 6 → Bool) : ℕ :=
  (if R 0 then 1 else 0) + (if R 1 then 2 else 0) + (if R 2 then 4 else 0) +
  (if R 3 then 8 else 0) + (if R 4 then 16 else 0) + (if R 5 then 32 else 0)

def T3 (R : Fin 6 → Bool) : ℕ × ℕ := tbl3.getD (midx R) (0, 0)

def isF (r : Fin 6 → Bool) : Bool := decide (midx r ∈ Fm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkF1 : ∀ b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : Bool,
    isF ![b0, b1, b2, b3, b4, b5] = true → isF ![c0, c1, c2, c3, c4, c5] = true →
    isF (seriesR ![b0, b1, b2, b3, b4, b5] ![c0, c1, c2, c3, c4, c5]) = true ∧
    isF (andR ![b0, b1, b2, b3, b4, b5] ![c0, c1, c2, c3, c4, c5]) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkF2 : ∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 : Bool,
    isF (fun h => okB (bdV ![c0, c1, c2, c3, c4, c5, c6, c7, c8]) 0 h) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkF3 : ∀ b0 b1 b2 b3 b4 b5 : Bool, isF ![b0, b1, b2, b3, b4, b5] = true →
    possB ![b0, b1, b2, b3, b4, b5] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checkT : ∀ b0 b1 b2 b3 b4 b5 : Bool, possB ![b0, b1, b2, b3, b4, b5] = true → ∀ k,
    ![b0, b1, b2, b3, b4, b5] k = seriesR (fun h => okB (bdN (T3 ![b0, b1, b2, b3, b4, b5]).1) 0 h)
      (fun h => okB (bdN (T3 ![b0, b1, b2, b3, b4, b5]).2) 0 h) k := by
  decide +kernel

theorem value_lemma : ∀ x y : Fin 6, ∀ a b : Fin 3, (pv x a ≠ pv y b) ↔ (a ≠ pv (dI x y) b) := by
  decide +kernel

def encV (x y : Fin 3) : Fin 6 :=
  if x = 0 then (if y = 1 then 0 else 1) else if x = 1 then (if y = 0 then 2 else 3)
  else (if y = 0 then 4 else 5)

theorem encV_spec : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
    pv (encV x y) 0 = x ∧ pv (encV x y) 1 = y ∧ pv (encV x y) 2 = z := by
  decide

theorem encV_pv : ∀ k : Fin 6, encV (pv k 0) (pv k 1) = k := by decide

theorem inv_left : ∀ (k : Fin 6) (a : Fin 3), pv (invI k) (pv k a) = a := by decide
theorem inv_right : ∀ (k : Fin 6) (a : Fin 3), pv k (pv (invI k) a) = a := by decide

def dec (k : Fin 6) : Equiv.Perm (Fin 3) :=
  ⟨pv k, pv (invI k), fun a => inv_left k a, fun a => inv_right k a⟩

def enc (g : Equiv.Perm (Fin 3)) : Fin 6 := encV (g 0) (g 1)

theorem enc_spec (g : Equiv.Perm (Fin 3)) (a : Fin 3) : pv (enc g) a = g a := by
  have h01 : g 0 ≠ g 1 := fun h => by have := g.injective h; exact absurd this (by decide)
  have h02 : g 0 ≠ g 2 := fun h => by have := g.injective h; exact absurd this (by decide)
  have h12 : g 1 ≠ g 2 := fun h => by have := g.injective h; exact absurd this (by decide)
  obtain ⟨e0, e1, e2⟩ := encV_spec (g 0) (g 1) (g 2) h01 h02 h12
  fin_cases a
  · exact e0
  · exact e1
  · exact e2

theorem dec_apply (k : Fin 6) (a : Fin 3) : dec k a = pv k a := rfl

theorem dec_enc (g : Equiv.Perm (Fin 3)) : dec (enc g) = g :=
  Equiv.ext (fun a => enc_spec g a)

theorem enc_dec (k : Fin 6) : enc (dec k) = k := encV_pv k

theorem dec_inj {k k' : Fin 6} (h : dec k = dec k') : k = k' := by
  rw [← enc_dec k, ← enc_dec k', h]

theorem symm_dec (k : Fin 6) : (dec k).symm = dec (invI k) := Equiv.ext (fun _ => rfl)

def evenA (u : Equiv.Perm (Fin 3)) : Prop := u = 1 ∨ ∀ a : Fin 3, u a ≠ a

theorem evenI_iff : ∀ k : Fin 6, ((∀ a : Fin 3, pv k a = a) ∨ (∀ a : Fin 3, pv k a ≠ a)) ↔ evenI k = true := by
  decide

theorem even_dec (k : Fin 6) : evenA (dec k) ↔ evenI k = true := by
  rw [← evenI_iff]
  unfold evenA
  have : dec k = 1 ↔ ∀ a, pv k a = a := by
    rw [Equiv.ext_iff]
    simp only [Equiv.Perm.one_apply, dec_apply]
  rw [this]
  simp only [dec_apply]

theorem pv0 : ∀ a : Fin 3, pv 0 a = a := by decide
theorem dI0 : ∀ y : Fin 6, dI 0 y = y := by decide

theorem ok_enc (B : Fin 3 → Fin 3 → Bool) (x y : Equiv.Perm (Fin 3)) :
    (∀ a b : Fin 3, B a b = true → x a ≠ y b) ↔ okB B (enc x) (enc y) = true := by
  unfold okB
  rw [decide_eq_true_iff]
  simp only [enc_spec]

theorem ok_shift (B : Fin 3 → Fin 3 → Bool) (x y : Fin 6) : okB B x y = okB B 0 (dI x y) := by
  unfold okB
  congr 1
  apply propext
  constructor
  · intro h a b hb
    rw [pv0, ← value_lemma]
    exact h a b hb
  · intro h a b hb
    rw [value_lemma, ← pv0 a]
    exact h a b hb

theorem board_eq (B : Fin 3 → Fin 3 → Bool) :
    B = bdV ![B 0 0, B 0 1, B 0 2, B 1 0, B 1 1, B 1 2, B 2 0, B 2 1, B 2 2] := by
  funext a b
  fin_cases a <;> fin_cases b <;> rfl

theorem vec_eq (R : Fin 6 → Bool) : R = ![R 0, R 1, R 2, R 3, R 4, R 5] := by
  funext k
  fin_cases k <;> rfl


def cI : Fin 6 → Fin 6 → Fin 6 := ![![0, 1, 2, 3, 4, 5], ![1, 0, 4, 5, 2, 3], ![2, 3, 0, 1, 5, 4], ![3, 2, 5, 4, 0, 1], ![4, 5, 1, 0, 3, 2], ![5, 4, 3, 2, 1, 0]]

theorem dI_cI : ∀ X W : Fin 6, dI X (cI X W) = W := by decide
theorem cI_dI : ∀ X Z : Fin 6, cI X (dI X Z) = Z := by decide
theorem dI_mid : ∀ X W Y : Fin 6, dI (cI X W) Y = dI W (dI X Y) := by decide
theorem dI_mid2 : ∀ X Z Y : Fin 6, dI (dI X Z) (dI X Y) = dI Z Y := by decide

theorem par6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    ((Finset.univ.filter (fun W : Fin 6 => ![b0, b1, b2, b3, b4, b5] W = true)).card % 2 = 1) ↔
    Bool.xor b0 (Bool.xor b1 (Bool.xor b2 (Bool.xor b3 (Bool.xor b4 b5)))) = true := by
  decide

theorem par6' (f : Fin 6 → Bool) :
    ((Finset.univ.filter (fun W : Fin 6 => f W = true)).card % 2 = 1) ↔
    Bool.xor (f 0) (Bool.xor (f 1) (Bool.xor (f 2) (Bool.xor (f 3) (Bool.xor (f 4) (f 5))))) = true := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  generalize f 0 = b0
  generalize f 1 = b1
  generalize f 2 = b2
  generalize f 3 = b3
  generalize f 4 = b4
  generalize f 5 = b5
  revert b0 b1 b2 b3 b4 b5
  decide

theorem miss6' (f : Fin 6 → Bool) :
    (Finset.univ.filter (fun W : Fin 6 => f W = false)).card = missN f := by
  rw [Finset.card_filter, Fin.sum_univ_six]
  unfold missN
  generalize f 0 = b0
  generalize f 1 = b1
  generalize f 2 = b2
  generalize f 3 = b3
  generalize f 4 = b4
  generalize f 5 = b5
  revert b0 b1 b2 b3 b4 b5
  decide

theorem miss6 : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    (Finset.univ.filter (fun W : Fin 6 => ![b0, b1, b2, b3, b4, b5] W = false)).card =
      missN ![b0, b1, b2, b3, b4, b5] := by
  decide

theorem sign_dec : ∀ k : Fin 6, Equiv.Perm.sign (dec k) = if evenI k then 1 else -1 := by
  decide

theorem sign_ne : ∀ p q : Bool, ((if p then 1 else -1 : ℤˣ) ≠ (if q then 1 else -1)) ↔ p ≠ q := by
  decide

theorem enc_one : enc 1 = 0 := by decide

open Classical

def linkA (B : Fin 3 → Fin 3 → Bool) : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop :=
  fun x y => ∀ i j : Fin 3, B i j = true → x i ≠ y j

def seriesA (A B : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop) :
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  fun x y => ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun z => A x z ∧ B z y)).card % 2 = 1

noncomputable def suppA (A : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop) : Finset (Equiv.Perm (Fin 3)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun y => A 1 y)

def builtA (S : Finset (Equiv.Perm (Fin 3))) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  ∃ (n : Nat) (A : Fin (n+1) → (Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop)),
    (∀ i, (∃ B : Fin 3 → Fin 3 → Bool, A i = linkA B) ∨
      ∃ j k : Fin (n+1), j.val < i.val ∧ k.val < i.val ∧
        (A i = seriesA (A j) (A k) ∨ A i = (fun x y => A j x y ∧ A k x y))) ∧
    suppA (A (Fin.last n)) = S

def possA (S : Finset (Equiv.Perm (Fin 3))) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ \ S).card = 0 ∨ 3 ≤ (Finset.univ \ S).card ∨
    ((Finset.univ \ S).card = 2 ∧ ∃ a ∈ Finset.univ \ S, ∃ b ∈ Finset.univ \ S,
      Equiv.Perm.sign a ≠ Equiv.Perm.sign b)

def Rep (A : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop) (r : Fin 6 → Bool) : Prop :=
  ∀ x y, A x y ↔ r (dI (enc x) (enc y)) = true

theorem rep_link (B : Fin 3 → Fin 3 → Bool) : Rep (linkA B) (fun h => okB B 0 h) := by
  intro x y
  unfold linkA
  rw [ok_enc, ok_shift]

theorem rep_and {A B : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop} {r1 r2 : Fin 6 → Bool}
    (h1 : Rep A r1) (h2 : Rep B r2) : Rep (fun x y => A x y ∧ B x y) (andR r1 r2) := by
  intro x y
  unfold andR
  show A x y ∧ B x y ↔ _
  rw [Bool.and_eq_true, h1, h2]

theorem rep_series {A B : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop} {r1 r2 : Fin 6 → Bool}
    (h1 : Rep A r1) (h2 : Rep B r2) : Rep (seriesA A B) (seriesR r1 r2) := by
  intro x y
  unfold seriesA
  set X := enc x
  set h := dI X (enc y)
  have hc : (@Finset.filter _ (fun z => A x z ∧ B z y) (fun z => Classical.propDecidable _)
      (Finset.univ : Finset (Equiv.Perm (Fin 3)))).card =
      ((Finset.univ : Finset (Fin 6)).filter (fun W => (fun W => r1 W && r2 (dI W h)) W = true)).card := by
    symm
    apply Finset.card_bij (fun W _ => dec (cI X W))
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hW ⊢
      rw [h1, h2, enc_dec, dI_cI, dI_mid]
      exact hW
    · intro W1 _ W2 _ he
      have := congrArg (dI X) (dec_inj he)
      rw [dI_cI, dI_cI] at this
      exact this
    · intro z hz
      refine ⟨dI X (enc z), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hz ⊢
        rw [h1, h2] at hz
        rw [dI_mid2]
        exact hz
      · rw [cI_dI, dec_enc]
  have hv := vec_eq (fun W => r1 W && r2 (dI W h))
  have key : (@Finset.filter _ (fun z => A x z ∧ B z y) (fun z => Classical.propDecidable _)
      (Finset.univ : Finset (Equiv.Perm (Fin 3)))).card % 2 = 1 ↔ seriesR r1 r2 h = true := by
    rw [hc, par6']
    rfl
  convert key using 4
  ext z
  simp only [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]

theorem supp_rep {A : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Prop} {r : Fin 6 → Bool}
    (hA : Rep A r) (S : Finset (Equiv.Perm (Fin 3))) :
    suppA A = S ↔ ∀ k : Fin 6, (dec k ∈ S ↔ r k = true) := by
  have mem : ∀ y, y ∈ suppA A ↔ r (enc y) = true := by
    intro y
    unfold suppA
    rw [Finset.mem_filter, hA, enc_one, dI0]
    simp
  constructor
  · intro hS k
    rw [← hS, mem, enc_dec]
  · intro hk
    ext y
    rw [mem, ← dec_enc y, hk, enc_dec]


def possN (S : Finset (Equiv.Perm (Fin 3))) : Prop :=
  (Finset.univ \ S).card = 0 ∨ 3 ≤ (Finset.univ \ S).card ∨
    ((Finset.univ \ S).card = 2 ∧ ∃ a ∈ Finset.univ \ S, ∃ b ∈ Finset.univ \ S,
      Equiv.Perm.sign a ≠ Equiv.Perm.sign b)

noncomputable def RS (S : Finset (Equiv.Perm (Fin 3))) : Fin 6 → Bool := fun k => decide (dec k ∈ S)

theorem possN_iff (S : Finset (Equiv.Perm (Fin 3))) : possN S ↔ possB (RS S) = true := by
  have hm : (Finset.univ \ S).card = missN (RS S) := by
    rw [← miss6']
    symm
    apply Finset.card_bij (fun k _ => dec k)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RS, decide_eq_false_iff_not] at hk
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hk⟩
    · intro k1 _ k2 _ h
      exact dec_inj h
    · intro g hg
      refine ⟨enc g, ?_, dec_enc g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RS, decide_eq_false_iff_not]
      rw [dec_enc]
      exact (Finset.mem_sdiff.1 hg).2
  have hmem : ∀ a, a ∈ Finset.univ \ S ↔ RS S (enc a) = false := by
    intro a
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, RS, decide_eq_false_iff_not, dec_enc]
  have hex : (∃ a ∈ Finset.univ \ S, ∃ b ∈ Finset.univ \ S, Equiv.Perm.sign a ≠ Equiv.Perm.sign b) ↔
      ∃ a b : Fin 6, RS S a = false ∧ RS S b = false ∧ evenI a ≠ evenI b := by
    constructor
    · rintro ⟨a, ha, b, hb, hs⟩
      refine ⟨enc a, enc b, (hmem a).1 ha, (hmem b).1 hb, ?_⟩
      rw [← dec_enc a, ← dec_enc b, sign_dec, sign_dec, sign_ne] at hs
      exact hs
    · rintro ⟨a, b, ha, hb, hs⟩
      refine ⟨dec a, (hmem _).2 (by rw [enc_dec]; exact ha), dec b, (hmem _).2 (by rw [enc_dec]; exact hb), ?_⟩
      rw [sign_dec, sign_dec, sign_ne]
      exact hs
  unfold possN possB
  rw [decide_eq_true_iff, hm]
  constructor
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, hex.1 h2⟩)
  · rintro (h | h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h1, hex.2 h2⟩)

theorem poss_iff (S : Finset (Equiv.Perm (Fin 3))) : possA S ↔ possB (RS S) = true := by
  rw [← possN_iff]
  unfold possA possN
  convert Iff.rfl

theorem isF_link (B : Fin 3 → Fin 3 → Bool) : isF (fun h => okB B 0 h) = true := by
  rw [board_eq B]
  exact checkF2 _ _ _ _ _ _ _ _ _

theorem checkF1' (r1 r2 : Fin 6 → Bool) (f1 : isF r1 = true) (f2 : isF r2 = true) :
    isF (seriesR r1 r2) = true ∧ isF (andR r1 r2) = true := by
  have := checkF1 (r1 0) (r1 1) (r1 2) (r1 3) (r1 4) (r1 5) (r2 0) (r2 1) (r2 2) (r2 3) (r2 4) (r2 5)
    (by rw [← vec_eq r1]; exact f1) (by rw [← vec_eq r2]; exact f2)
  rw [← vec_eq r1, ← vec_eq r2] at this
  exact this

theorem checkF3' (r : Fin 6 → Bool) (f : isF r = true) : possB r = true := by
  have := checkF3 (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (by rw [← vec_eq r]; exact f)
  rw [← vec_eq r] at this
  exact this

theorem checkT' (R : Fin 6 → Bool) (h : possB R = true) (k : Fin 6) :
    R k = seriesR (fun h => okB (bdN (T3 R).1) 0 h) (fun h => okB (bdN (T3 R).2) 0 h) k := by
  have := checkT (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) (by rw [← vec_eq R]; exact h) k
  rw [← vec_eq R] at this
  exact this

theorem built_poss (S : Finset (Equiv.Perm (Fin 3))) (h : builtA S) : possA S := by
  unfold builtA at h
  obtain ⟨n, A, hA, hS⟩ := h
  have key : ∀ v : ℕ, ∀ i : Fin (n+1), i.val < v → ∃ r, isF r = true ∧ Rep (A i) r := by
    intro v
    induction v with
    | zero => intro i hi; omega
    | succ v ih =>
      intro i hi
      rcases hA i with ⟨B, hB⟩ | ⟨j, k, hj, hk, hjk⟩
      · exact ⟨_, isF_link B, by rw [hB]; exact rep_link B⟩
      · obtain ⟨r1, f1, p1⟩ := ih j (by omega)
        obtain ⟨r2, f2, p2⟩ := ih k (by omega)
        rcases hjk with e | e
        · exact ⟨seriesR r1 r2, (checkF1' r1 r2 f1 f2).1, by rw [e]; exact rep_series p1 p2⟩
        · exact ⟨andR r1 r2, (checkF1' r1 r2 f1 f2).2, by rw [e]; exact rep_and p1 p2⟩
  obtain ⟨r, fr, pr⟩ := key (n+1) (Fin.last n) (by simp)
  have hk := (supp_rep pr S).1 hS
  have hr : r = RS S := by
    funext k
    unfold RS
    rw [Bool.eq_iff_iff, decide_eq_true_iff, hk k]
  rw [poss_iff, ← hr]
  exact checkF3' r fr

theorem poss_two (S : Finset (Equiv.Perm (Fin 3))) (h : possA S) :
    ∃ B C : Fin 3 → Fin 3 → Bool, suppA (seriesA (linkA B) (linkA C)) = S := by
  have hp := (poss_iff S).1 h
  refine ⟨bdN (T3 (RS S)).1, bdN (T3 (RS S)).2, ?_⟩
  rw [supp_rep (rep_series (rep_link _) (rep_link _)) S]
  intro k
  rw [← checkT' (RS S) hp k]
  unfold RS
  rw [decide_eq_true_iff]

theorem two_built (S : Finset (Equiv.Perm (Fin 3)))
    (h : ∃ B C : Fin 3 → Fin 3 → Bool, suppA (seriesA (linkA B) (linkA C)) = S) : builtA S := by
  obtain ⟨B, C, h⟩ := h
  unfold builtA
  refine ⟨2, ![linkA B, linkA C, seriesA (linkA B) (linkA C)], ?_, h⟩
  intro i
  fin_cases i
  · exact Or.inl ⟨B, rfl⟩
  · exact Or.inl ⟨C, rfl⟩
  · exact Or.inr ⟨0, 1, by decide, by decide, Or.inl rfl⟩

theorem mainT (S : Finset (Equiv.Perm (Fin 3))) :
    (builtA S ↔ possA S) ∧ (possA S ↔ ∃ B C : Fin 3 → Fin 3 → Bool, suppA (seriesA (linkA B) (linkA C)) = S) :=
  ⟨⟨built_poss S, fun h => two_built S (poss_two S h)⟩, ⟨poss_two S, fun h => built_poss S (two_built S h)⟩⟩

end PEqualNP.Outside.L_lib_3222_aux

theorem PEqualNP.Outside.L_lib_3222 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let P := Equiv.Perm (Fin 3)
let Board := Fin 3 → Fin 3 → Bool
let Rel := P → P → Prop
let link := fun (B : Board) (x y : P) =>
  ∀ i j : Fin 3, B i j = true → x i ≠ y j
let series := fun (A B : Rel) (x y : P) =>
  ((Finset.univ : Finset P).filter (fun z => A x z ∧ B z y)).card % 2 = 1
let supp := fun (A : Rel) => (Finset.univ : Finset P).filter (fun y => A 1 y)
let built := fun (S : Finset P) =>
  ∃ (n : Nat) (A : Fin (n+1) → Rel),
    (∀ i, (∃ B : Board, A i = link B) ∨
      ∃ j k : Fin (n+1), j.val < i.val ∧ k.val < i.val ∧
        (A i = series (A j) (A k) ∨ A i = (fun x y => A j x y ∧ A k x y))) ∧
    supp (A (Fin.last n)) = S
∀ S : Finset P,
  let missing := Finset.univ \ S
  let possible := missing.card = 0 ∨ 3 ≤ missing.card ∨
    (missing.card = 2 ∧ ∃ a ∈ missing, ∃ b ∈ missing,
      Equiv.Perm.sign a ≠ Equiv.Perm.sign b)
  (built S ↔ possible) ∧
    (possible ↔ ∃ B C : Board, supp (series (link B) (link C)) = S) := by
  intro P Board Rel link series supp built S missing possible
  exact PEqualNP.Outside.L_lib_3222_aux.mainT S
