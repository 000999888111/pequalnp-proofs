import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5056

def enc {n : Nat} (p : Fin n → Bool) : Nat := ∑ i : Fin n, if p i = true then 2 ^ (i : Nat) else 0

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : Prop :=
  ∃ c : (Fin n → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull {n : Nat} (k : Nat) (R : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  @Finset.filter (Fin n → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

theorem mem_hull_iff {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) : x ∈ hull k R ↔ InHull k R x := by
  exact (@Finset.mem_filter _ (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ x).trans
    (and_iff_right (Finset.mem_univ x))

theorem inHull_of_mem {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (hx : x ∈ R) : InHull k R x := by
  classical
  refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
  · rw [Finset.sum_ite_eq' R x (fun _ => (1 : ZMod k))]
    simp only [hx, ↓reduceIte]
  · intro i
    have h : ∀ p : Fin n → Bool, (if p = x then (1 : ZMod k) else 0) * bit k (p i) = if p = x then bit k (p i) else 0 := by
      intro p
      split <;> simp
    rw [Finset.sum_congr rfl (fun p _ => h p), Finset.sum_ite_eq' R x (fun p => bit k (p i))]
    simp only [hx, ↓reduceIte]

theorem not_inHull {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool) (u : ZMod k) (w : Fin n → ZMod k)
    (h0 : ∀ p ∈ R, u + ∑ i, w i * bit k (p i) = 0) (hx : u + ∑ i, w i * bit k (x i) ≠ 0) : ¬ InHull k R x := by
  rintro ⟨c, h1, h2⟩
  apply hx
  have key : u + ∑ i, w i * bit k (x i) = ∑ p ∈ R, c p * (u + ∑ i, w i * bit k (p i)) := by
    have e1 : ∑ p ∈ R, c p * (u + ∑ i, w i * bit k (p i)) = (∑ p ∈ R, c p) * u + ∑ i, w i * ∑ p ∈ R, c p * bit k (p i) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro p _
      ring
    rw [e1, h1, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [h2 i]
  rw [key]
  apply Finset.sum_eq_zero
  intro p hp
  rw [h0 p hp, mul_zero]

theorem enc_succ {n : Nat} (p : Fin (n + 1) → Bool) :
    enc p = enc (fun i : Fin n => p i.castSucc) + if p (Fin.last n) = true then 2 ^ n else 0 := by
  unfold enc
  rw [Fin.sum_univ_castSucc]
  rfl

theorem enc_lt : ∀ {n : Nat} (p : Fin n → Bool), enc p < 2 ^ n := by
  intro n
  induction n with
  | zero => intro p; simp [enc]
  | succ n ih =>
    intro p
    rw [enc_succ]
    have := ih (fun i : Fin n => p i.castSucc)
    rw [pow_succ]
    split <;> omega

theorem testBit_enc : ∀ {n : Nat} (p : Fin n → Bool) (i : Fin n), (enc p).testBit i = p i := by
  intro n
  induction n with
  | zero => intro p i; exact i.elim0
  | succ n ih =>
    intro p i
    rw [enc_succ]
    have hlt := enc_lt (fun i : Fin n => p i.castSucc)
    induction i using Fin.lastCases with
    | last =>
      cases hp : p (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Fin.val_last, Nat.testBit_lt_two_pow hlt]
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Fin.val_last, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        rfl
    | cast j =>
      have hj := ih (fun i : Fin n => p i.castSucc) j
      cases hp : p (Fin.last n)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_zero, Fin.val_castSucc, hj]
      · simp only [↓reduceIte]
        rw [Nat.add_comm, Fin.val_castSucc, Nat.testBit_two_pow_add_gt j.isLt, hj]

def ev : Nat → List Nat → Nat → Nat
  | 0, f, _ => f.headD 0
  | j + 1, f, m => ev j f m + f.getD (j + 1) 0 * (if m.testBit j = true then 1 else 0)

theorem ev_eq (f : List Nat) (m : Nat) : ∀ n : Nat,
    ev n f m = f.headD 0 + ∑ i ∈ Finset.range n, f.getD (i + 1) 0 * (if m.testBit i = true then 1 else 0) := by
  intro n
  induction n with
  | zero => simp [ev]
  | succ n ih => rw [ev, ih, Finset.sum_range_succ, Nat.add_assoc]

theorem cast_ev {n k : Nat} (f : List Nat) (p : Fin n → Bool) :
    ((ev n f (enc p) : Nat) : ZMod k) = ((f.headD 0 : Nat) : ZMod k) + ∑ i : Fin n, ((f.getD ((i : Nat) + 1) 0 : Nat) : ZMod k) * bit k (p i) := by
  rw [ev_eq, ← Fin.sum_univ_eq_sum_range (fun i => f.getD (i + 1) 0 * (if (enc p).testBit i = true then 1 else 0)) n]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [testBit_enc p i]
  unfold bit
  cases p i <;> simp

theorem hull_eq_of_check {n k : Nat} (R : Finset (Fin n → Bool)) (Q : Nat → Prop) (F : List (List Nat))
    (hR : ∀ p : Fin n → Bool, p ∈ R ↔ Q (enc p))
    (hc : ∀ m, m < 2 ^ n → ((Q m → ∀ f ∈ F, ev n f m % k = 0) ∧ (¬ Q m → ∃ f ∈ F, ev n f m % k ≠ 0))) :
    hull k R = R := by
  apply Finset.ext
  intro x
  rw [mem_hull_iff]
  constructor
  · intro hin
    by_contra hx
    have hq : ¬ Q (enc x) := fun h => hx ((hR x).mpr h)
    obtain ⟨f, hf, hne⟩ := (hc (enc x) (enc_lt x)).2 hq
    refine not_inHull R x ((f.headD 0 : Nat) : ZMod k) (fun i => ((f.getD ((i : Nat) + 1) 0 : Nat) : ZMod k)) ?_ ?_ hin
    · intro p hp
      rw [← cast_ev, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero ((hc (enc p) (enc_lt p)).1 ((hR p).mp hp) f hf)
    · rw [← cast_ev, Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact hne (Nat.mod_eq_zero_of_dvd hd)
  · exact inHull_of_mem R x

def dec (n : Nat) (m : Nat) : Fin n → Bool := fun i => m.testBit i

theorem sum_coef {n k : Nat} (R : Finset (Fin n → Bool)) (h : (Fin n → Bool) → ZMod k) :
    ∀ L : List ((Fin n → Bool) × ZMod k), (∀ q ∈ L, q.1 ∈ R) →
      ∑ p ∈ R, (L.map (fun q => if q.1 = p then q.2 else 0)).sum * h p = (L.map (fun q => q.2 * h q.1)).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons q L ih =>
    intro hL
    have hq : q.1 ∈ R := hL q (List.mem_cons_self)
    have ih' := ih (fun q' hq' => hL q' (List.mem_cons_of_mem q hq'))
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih', ite_mul, zero_mul]
    rw [Finset.sum_ite_eq R q.1 (fun p => q.2 * h p)]
    simp only [hq, ↓reduceIte]

theorem hull_ne_of_witness {n k : Nat} (R : Finset (Fin n → Bool)) (x : Fin n → Bool)
    (L : List ((Fin n → Bool) × ZMod k)) (hL : ∀ q ∈ L, q.1 ∈ R)
    (h1 : (L.map (fun q => q.2)).sum = 1)
    (h2 : ∀ i, (L.map (fun q => q.2 * bit k (q.1 i))).sum = bit k (x i)) (hx : x ∉ R) : hull k R ≠ R := by
  intro heq
  apply hx
  rw [← heq, mem_hull_iff]
  refine ⟨fun p => (L.map (fun q => if q.1 = p then q.2 else 0)).sum, ?_, ?_⟩
  · have := sum_coef R (fun _ => (1 : ZMod k)) L hL
    simp only [mul_one] at this
    rw [this, h1]
  · intro i
    rw [sum_coef R (fun p => bit k (p i)) L hL, h2 i]

theorem hull_ne_of_check {n k : Nat} (R : Finset (Fin n → Bool)) (Q : Nat → Prop) (X : Nat) (LN : List (Nat × Nat))
    (hR : ∀ p : Fin n → Bool, p ∈ R ↔ Q (enc p))
    (hL : ∀ q ∈ LN, Q (enc (dec n q.1)))
    (h1 : (LN.map (fun q => ((q.2 : Nat) : ZMod k))).sum = 1)
    (h2 : ∀ i : Fin n, (LN.map (fun q => ((q.2 : Nat) : ZMod k) * bit k (dec n q.1 i))).sum = bit k (dec n X i))
    (hx : ¬ Q (enc (dec n X))) : hull k R ≠ R := by
  refine hull_ne_of_witness R (dec n X) (LN.map (fun q => (dec n q.1, ((q.2 : Nat) : ZMod k)))) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact (hR _).mpr (hL q' hq')
  · rw [List.map_map]
    exact h1
  · intro i
    rw [List.map_map]
    exact h2 i
  · intro h
    exact hx ((hR _).mp h)

def rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

theorem rel_iff (p : Fin 7 → Bool) : p ∈ rel ↔ (fun m : Nat => (m ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1)) (enc p) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ p))

def ln : List (Nat × Nat) := [(0, 3), (1, 1), (4, 1)]

theorem hl : ∀ q ∈ ln, (fun m : Nat => (m ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1)) (enc (dec 7 q.1)) := by
  decide +kernel

theorem h1 : (ln.map (fun q => ((q.2 : Nat) : ZMod 4))).sum = 1 := by
  decide +kernel

theorem h2 : ∀ i : Fin 7, (ln.map (fun q => ((q.2 : Nat) : ZMod 4) * bit 4 (dec 7 q.1 i))).sum = bit 4 (dec 7 5 i) := by
  decide +kernel

theorem hx : ¬ (fun m : Nat => (m ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1)) (enc (dec 7 5)) := by
  decide +kernel

theorem main : rel ≠ hull 4 rel :=
  fun h => hull_ne_of_check rel (fun m : Nat => (m ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1)) 5 ln rel_iff hl h1 h2 hx h.symm

end PEqualNP.Outside.L_lib_5056

theorem PEqualNP.Outside.L_lib_5056 :
(¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 11, 12, 16, 17, 18, 19, 24, 27, 28, 32, 33, 34, 35, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 56, 59, 68, 71, 74, 75, 76, 77, 78, 79, 83, 84, 87, 91, 92, 93, 94, 95, 99, 100, 103, 108, 109, 110, 111, 115, 116, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) :=
  PEqualNP.Outside.L_lib_5056.main
