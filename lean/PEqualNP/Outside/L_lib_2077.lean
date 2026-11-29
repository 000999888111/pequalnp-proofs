import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2077_aux

abbrev E (n : ℕ) := (Fin n × Fin n) ⊕ (Bool × Fin n × Fin (2*(n-1)))

noncomputable def lab (n : ℕ) (s : Bool) (i p : ℕ) : ℕ :=
  (@ite _ (s = true) (Classical.propDecidable _) (2*n*n) 0) + 2*n*i + p

noncomputable def ends (n : ℕ) : E n → ℕ × ℕ := Sum.elim
    (fun a => (lab n false a.1.val (2*a.2.val), lab n true a.2.val (2*a.1.val)))
    (fun u => (lab n u.1 u.2.1.val u.2.2.val, lab n u.1 u.2.1.val (u.2.2.val+1)))

def hitN (n v : ℕ) (e : E n) : Prop := v = (ends n e).1 ∨ v = (ends n e).2

theorem ipos {c : Prop} {_ : Decidable c} {α : Sort*} {t e : α} (h : c) : ite c t e = t := by simp [h]

theorem ineg {c : Prop} {_ : Decidable c} {α : Sort*} {t e : α} (h : ¬c) : ite c t e = e := by
  simp [h]

theorem dpos {c : Prop} {_ : Decidable c} {α : Sort*} {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h := by simp [h]

theorem dneg {c : Prop} {_ : Decidable c} {α : Sort*} {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h := by simp [h]

theorem divmod_unique {m a b c d : ℕ} (hb : b < m) (hd : d < m) (h : m * a + b = m * c + d) :
    a = c ∧ b = d := by
  have hm : 0 < m := by omega
  have e1 : (m*a+b)/m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (m*c+d)/m = c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hd, Nat.zero_add]
  have f1 : (m*a+b) % m = b := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have f2 : (m*c+d) % m = d := by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  rw [h] at e1 f1
  exact ⟨e1.symm.trans e2, f1.symm.trans f2⟩

def sv (s : Bool) : ℕ := if s then 1 else 0

theorem lab_eq (n : ℕ) (s : Bool) (i p : ℕ) :
    lab n s i p = 2*n*(sv s * n + i) + p := by
  unfold lab sv
  cases s
  · rw [ineg (by decide), ineg (by decide)]; ring
  · rw [ipos rfl, ipos rfl]; ring

theorem lab_inj {n : ℕ} {s s' : Bool} {i i' p p' : ℕ} (hi : i < n) (hi' : i' < n)
    (hp : p < 2*n) (hp' : p' < 2*n) :
    lab n s i p = lab n s' i' p' ↔ (s = s' ∧ i = i' ∧ p = p') := by
  constructor
  · intro h
    rw [lab_eq, lab_eq] at h
    obtain ⟨h1, h2⟩ := divmod_unique hp hp' h
    cases s <;> cases s' <;> simp only [sv, Bool.false_eq_true, ite_false, ite_true] at h1 <;>
      first | omega | (exact ⟨rfl, by omega, h2⟩)
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem lab_lt {n : ℕ} (s : Bool) {i p : ℕ} (hi : i < n) (hp : p < 2*n) :
    lab n s i p < 4*n*n := by
  rw [lab_eq]
  have h1 : sv s * n + i + 1 ≤ 2*n := by cases s <;> simp [sv] <;> omega
  have h2 : 2*n*(sv s * n + i) + 2*n ≤ 2*n*(2*n) := by
    have := Nat.mul_le_mul_left (2*n) h1
    linarith
  nlinarith

theorem decode {n v : ℕ} (hv : v < 4*n*n) :
    ∃ s i p, i < n ∧ p < 2*n ∧ v = lab n s i p := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hv
    · exact h
  have h2n : 0 < 2*n := by omega
  have q1 : 4*n*n = 4*(n*n) := by ring
  have q2 : 2*n*n = 2*(n*n) := by ring
  have q3 : n*(2*n) = 2*(n*n) := by ring
  by_cases hs : 2*n*n ≤ v
  · refine ⟨true, (v - 2*n*n) / (2*n), (v - 2*n*n) % (2*n), ?_, Nat.mod_lt _ h2n, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul h2n]; omega
    · unfold lab; rw [ipos rfl]
      have := Nat.div_add_mod (v - 2*n*n) (2*n)
      omega
  · refine ⟨false, v / (2*n), v % (2*n), ?_, Nat.mod_lt _ h2n, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul h2n]; omega
    · unfold lab; rw [ineg (by decide), Nat.zero_add]
      exact (Nat.div_add_mod v (2*n)).symm

def fP (n : ℕ) (f : E n → Fin 3) (s : Bool) (i : Fin n) (q : ℕ) : Fin 3 :=
  if h : q < 2*(n-1) then f (Sum.inr (s, i, ⟨q, h⟩)) else 0

def fC (n : ℕ) (f : E n → Fin 3) (s : Bool) (i b : Fin n) : Fin 3 :=
  if s then f (Sum.inl (b, i)) else f (Sum.inl (i, b))

def fX (n : ℕ) (f : E n → Fin 3) (s : Bool) (i : Fin n) (x : ℕ) : Fin 3 :=
  if h : x % 2 = 0 ∧ x / 2 < n then fC n f s i ⟨x/2, h.2⟩ else 0

def L (n : ℕ) (f : E n → Fin 3) (s : Bool) (i : Fin n) (x : ℕ) : Fin 3 :=
  (if 1 ≤ x then fP n f s i (x-1) else 0) + fP n f s i x + fX n f s i x

theorem hit_cross {n : ℕ} {s : Bool} {i : Fin n} {x : ℕ} (hx : x < 2*n) (a b : Fin n) :
    hitN n (lab n s i.val x) (Sum.inl (a, b)) ↔
      ((s = false ∧ i = a ∧ x = 2*b.val) ∨ (s = true ∧ i = b ∧ x = 2*a.val)) := by
  unfold hitN ends
  simp only [Sum.elim_inl]
  rw [lab_inj i.isLt a.isLt hx (by omega), lab_inj i.isLt b.isLt hx (by omega), Fin.ext_iff,
    Fin.ext_iff]

theorem hit_path {n : ℕ} {s : Bool} {i : Fin n} {x : ℕ} (hx : x < 2*n) (s' : Bool) (i' : Fin n)
    (q : Fin (2*(n-1))) :
    hitN n (lab n s i.val x) (Sum.inr (s', i', q)) ↔
      ((s = s' ∧ i = i' ∧ x = q.val) ∨ (s = s' ∧ i = i' ∧ x = q.val + 1)) := by
  have := q.isLt
  unfold hitN ends
  simp only [Sum.elim_inr]
  rw [lab_inj i.isLt i'.isLt hx (by omega), lab_inj i.isLt i'.isLt hx (by omega), Fin.ext_iff]

theorem sum_cross {n : ℕ} (f : E n → Fin 3) (s : Bool) (i : Fin n) {x : ℕ} (hx : x < 2*n)
    (inst : ∀ e, Decidable (hitN n (lab n s i.val x) e)) :
    ∑ a : Fin n × Fin n, @ite _ (hitN n (lab n s i.val x) (Sum.inl a)) (inst _) (f (Sum.inl a)) 0
      = fX n f s i x := by
  unfold fX
  split_ifs with h
  · let b : Fin n := ⟨x/2, h.2⟩
    let t : Fin n × Fin n := if s then (b, i) else (i, b)
    rw [Fintype.sum_eq_single t]
    · rw [ipos]
      · unfold fC; cases s <;> rfl
      · rw [hit_cross hx]
        cases s
        · left; exact ⟨rfl, rfl, by simp [t, b]; omega⟩
        · right; exact ⟨rfl, rfl, by simp [t, b]; omega⟩
    · rintro ⟨a1, a2⟩ hne
      rw [ineg]
      rw [hit_cross hx]
      rintro (⟨rfl, rfl, h3⟩ | ⟨rfl, rfl, h3⟩)
      · apply hne; simp only [t, b, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and]
        exact Fin.ext (by simp; omega)
      · apply hne; simp only [t, b, ite_true, Prod.mk.injEq, and_true]
        exact Fin.ext (by simp; omega)
  · apply Finset.sum_eq_zero
    rintro ⟨a1, a2⟩ -
    rw [ineg]
    rw [hit_cross hx]
    rintro (⟨-, -, h3⟩ | ⟨-, -, h3⟩)
    · exact h ⟨by omega, by have := a2.isLt; omega⟩
    · exact h ⟨by omega, by have := a1.isLt; omega⟩

theorem sum_path {n : ℕ} (f : E n → Fin 3) (s : Bool) (i : Fin n) {x : ℕ} (hx : x < 2*n)
    (inst : ∀ e, Decidable (hitN n (lab n s i.val x) e)) :
    ∑ u : Bool × Fin n × Fin (2*(n-1)),
        @ite _ (hitN n (lab n s i.val x) (Sum.inr u)) (inst _) (f (Sum.inr u)) 0
      = (if 1 ≤ x then fP n f s i (x-1) else 0) + fP n f s i x := by
  have step : ∀ u : Bool × Fin n × Fin (2*(n-1)),
      @ite _ (hitN n (lab n s i.val x) (Sum.inr u)) (inst _) (f (Sum.inr u)) 0 =
        (if (u.1 = s ∧ u.2.1 = i ∧ u.2.2.val + 1 = x) then f (Sum.inr u) else 0) +
        (if (u.1 = s ∧ u.2.1 = i ∧ u.2.2.val = x) then f (Sum.inr u) else 0) := by
    rintro ⟨s', i', q⟩
    dsimp only
    by_cases h1 : (s' = s ∧ i' = i ∧ q.val + 1 = x)
    · rw [ipos ((hit_path hx s' i' q).2 (Or.inr ⟨h1.1.symm, h1.2.1.symm, h1.2.2.symm⟩)),
        ipos h1, ineg (fun h2 => by have := h1.2.2; have := h2.2.2; omega), add_zero]
    · by_cases h2 : (s' = s ∧ i' = i ∧ q.val = x)
      · rw [ipos ((hit_path hx s' i' q).2 (Or.inl ⟨h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩)),
          ipos h2, ineg h1, zero_add]
      · rw [ineg, ineg h1, ineg h2, add_zero]
        rw [hit_path hx]
        rintro (⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩)
        · exact h2 ⟨h3.symm, h4.symm, h5.symm⟩
        · exact h1 ⟨h3.symm, h4.symm, h5.symm⟩
  rw [Finset.sum_congr rfl (fun u _ => step u), Finset.sum_add_distrib]
  congr 1
  · split_ifs with hx1
    · unfold fP
      split_ifs with hq
      · rw [Fintype.sum_eq_single (s, i, ⟨x-1, hq⟩)]
        · rw [ipos ⟨rfl, rfl, by simp only; omega⟩]
        · rintro ⟨s', i', q⟩ hne
          rw [ineg]
          rintro ⟨h3, h4, h5⟩
          apply hne
          simp only at h3 h4 h5
          subst h3; subst h4
          simp only [Prod.mk.injEq, true_and]
          exact Fin.ext (by simp only; omega)
      · apply Finset.sum_eq_zero
        rintro ⟨s', i', q⟩ -
        rw [ineg]
        rintro ⟨-, -, h5⟩
        have := q.isLt
        simp only at h5
        omega
    · apply Finset.sum_eq_zero
      rintro ⟨s', i', q⟩ -
      rw [ineg]
      rintro ⟨-, -, h5⟩
      simp only at h5
      omega
  · unfold fP
    split_ifs with hq
    · rw [Fintype.sum_eq_single (s, i, ⟨x, hq⟩)]
      · rw [ipos ⟨rfl, rfl, rfl⟩]
      · rintro ⟨s', i', q⟩ hne
        rw [ineg]
        rintro ⟨h3, h4, h5⟩
        apply hne
        simp only at h3 h4 h5
        subst h3; subst h4
        simp only [Prod.mk.injEq, true_and]
        exact Fin.ext h5
    · apply Finset.sum_eq_zero
      rintro ⟨s', i', q⟩ -
      rw [ineg]
      rintro ⟨-, -, h5⟩
      have := q.isLt
      simp only at h5
      omega

theorem sum_hit {n : ℕ} (f : E n → Fin 3) (s : Bool) (i : Fin n) {x : ℕ} (hx : x < 2*n)
    (inst : ∀ e, Decidable (hitN n (lab n s i.val x) e)) :
    ∑ e : E n, @ite _ (hitN n (lab n s i.val x) e) (inst e) (f e) 0 = L n f s i x := by
  rw [Fintype.sum_sum_type, sum_cross f s i hx, sum_path f s i hx]
  unfold L
  abel

theorem L_sub (n : ℕ) (f g : E n → Fin 3) (s : Bool) (i : Fin n) {x : ℕ} (hx : x < 2*n) :
    L n (fun e => f e - g e) s i x = L n f s i x - L n g s i x := by
  rw [← sum_hit _ s i hx (fun e => Classical.propDecidable _),
    ← sum_hit f s i hx (fun e => Classical.propDecidable _),
    ← sum_hit g s i hx (fun e => Classical.propDecidable _), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem L_add (n : ℕ) (f g : E n → Fin 3) (s : Bool) (i : Fin n) {x : ℕ} (hx : x < 2*n) :
    L n (fun e => f e + g e) s i x = L n f s i x + L n g s i x := by
  rw [← sum_hit _ s i hx (fun e => Classical.propDecidable _),
    ← sum_hit f s i hx (fun e => Classical.propDecidable _),
    ← sum_hit g s i hx (fun e => Classical.propDecidable _), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem L_neg (n : ℕ) (f : E n → Fin 3) (s : Bool) (i : Fin n) {x : ℕ} (hx : x < 2*n) :
    L n (fun e => - f e) s i x = - L n f s i x := by
  rw [← sum_hit _ s i hx (fun e => Classical.propDecidable _),
    ← sum_hit f s i hx (fun e => Classical.propDecidable _), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

def J (n : ℕ) (p : Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) : Fin n :=
  if s then p.symm i else p i

abbrev pat (b q : ℕ) : Prop := (q % 2 = 0 ∧ q < 2*b) ∨ (q % 2 = 1 ∧ 2*b < q)

def yv (n : ℕ) (p : Equiv.Perm (Fin n)) : E n → Fin 3 := Sum.elim
  (fun a => if p a.1 = a.2 then 1 else 0)
  (fun u => if pat (J n p u.1 u.2.1).val u.2.2.val then 1 else 0)

def base (n : ℕ) (e : E n) : Fin 3 := - yv n (Equiv.refl _) e

def encode (n : ℕ) (p : Equiv.Perm (Fin n)) (e : E n) : Fin 3 := base n e + yv n p e

theorem yv01 (n : ℕ) (p : Equiv.Perm (Fin n)) (e : E n) : yv n p e = 0 ∨ yv n p e = 1 := by
  rcases e with a | u <;> simp only [yv, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> simp

theorem fP_yv_val (n : ℕ) (p : Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) (q : ℕ) :
    (fP n (yv n p) s i q).val = if (q < 2*(n-1) ∧ pat (J n p s i).val q) then 1 else 0 := by
  unfold fP
  by_cases h1 : q < 2*(n-1)
  · rw [dpos h1]
    simp only [yv, Sum.elim_inr]
    by_cases h2 : pat (J n p s i).val q
    · rw [ipos h2, ipos ⟨h1, h2⟩]; rfl
    · rw [ineg h2, ineg (fun h => h2 h.2)]; rfl
  · rw [dneg h1, ineg (fun h => h1 h.1)]; rfl

theorem fX_yv_val (n : ℕ) (p : Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) (x : ℕ) :
    (fX n (yv n p) s i x).val =
      if (x % 2 = 0 ∧ x / 2 < n ∧ x / 2 = (J n p s i).val) then 1 else 0 := by
  unfold fX
  by_cases h1 : x % 2 = 0 ∧ x / 2 < n
  · rw [dpos h1]
    have key : fC n (yv n p) s i ⟨x/2, h1.2⟩ = if x / 2 = (J n p s i).val then 1 else 0 := by
      unfold fC yv J
      cases s
      · simp only [Bool.false_eq_true, ite_false, Sum.elim_inl]
        by_cases h2 : p i = ⟨x/2, h1.2⟩
        · rw [ipos h2, ipos (by rw [h2])]
        · rw [ineg h2, ineg (fun h => h2 (Fin.ext h.symm))]
      · simp only [ite_true, Sum.elim_inl]
        by_cases h2 : p ⟨x/2, h1.2⟩ = i
        · rw [ipos h2, ipos (by rw [← h2, Equiv.symm_apply_apply])]
        · rw [ineg h2, ineg]
          intro h; apply h2
          rw [← Equiv.eq_symm_apply]; exact Fin.ext h
    rw [key]
    by_cases h3 : x / 2 = (J n p s i).val
    · rw [ipos h3, ipos ⟨h1.1, h1.2, h3⟩]; rfl
    · rw [ineg h3, ineg (fun h => h3 h.2.2)]; rfl
  · rw [dneg h1, ineg (fun h => h1 ⟨h.1, h.2.1⟩)]; rfl

theorem L_yv (n : ℕ) (p : Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) (x : ℕ) :
    L n (yv n p) s i x = if x + 1 < 2*n then 1 else 0 := by
  have hj := (J n p s i).isLt
  apply Fin.ext
  have v1 : (if 1 ≤ x then fP n (yv n p) s i (x-1) else 0).val =
      if (1 ≤ x ∧ x - 1 < 2*(n-1) ∧ pat (J n p s i).val (x-1)) then 1 else 0 := by
    by_cases h : 1 ≤ x
    · rw [ipos h, fP_yv_val]
      by_cases h2 : x - 1 < 2*(n-1) ∧ pat (J n p s i).val (x-1)
      · rw [ipos h2, ipos ⟨h, h2⟩]
      · rw [ineg h2, ineg (fun h' => h2 h'.2)]
    · rw [ineg h, ineg (fun h' => h h'.1)]; rfl
  unfold L
  rw [Fin.val_add, Fin.val_add, v1, fP_yv_val, fX_yv_val]
  simp only [pat] at *
  split_ifs <;> simp <;> omega

theorem PL (N : ℕ) (hN : 1 ≤ N) (P C : ℕ → ℕ) (hP1 : ∀ q, P q ≤ 1) (hC1 : ∀ y, C y ≤ 1)
    (hPend : ∀ q, 2*N - 2 ≤ q → P q = 0) (hCodd : ∀ y, y % 2 = 1 → C y = 0)
    (hcon : ∀ y, y ≤ 2*N - 2 → (if 1 ≤ y then P (y-1) else 0) + P y + C y = 1) :
    ∃ b, b < N ∧ C (2*b) = 1 ∧ (∀ b', b' < N → C (2*b') = 1 → b' = b) ∧
      ∀ q, q < 2*N - 2 → P q = if pat b q then 1 else 0 := by
  have hev : ∀ k, 2*k ≤ 2*N-2 → (if 1 ≤ k then P (2*k-1) else 0) + P (2*k) + C (2*k) = 1 := by
    intro k hk
    have := hcon (2*k) hk
    by_cases h : 1 ≤ k
    · rw [ipos (show 1 ≤ 2*k by omega)] at this; rw [ipos h]; exact this
    · rw [ineg (show ¬ 1 ≤ 2*k by omega)] at this; rw [ineg h]; exact this
  have hod : ∀ k, 2*k+1 ≤ 2*N-2 → P (2*k) + P (2*k+1) = 1 := by
    intro k hk
    have := hcon (2*k+1) hk
    rw [ipos (show 1 ≤ 2*k+1 by omega), show 2*k+1-1 = 2*k by omega,
      hCodd (2*k+1) (by omega)] at this
    omega
  have stepA : ∀ k, (∀ k', k' < k → C (2*k') = 0) → 2*k ≤ 2*N-2 → (k = 0 ∨ P (2*k-1) = 0) := by
    intro k
    induction k with
    | zero => intro _ _; left; rfl
    | succ k ih =>
      intro hC hk
      right
      have h1 := ih (fun k' hk' => hC k' (by omega)) (by omega)
      have h2 := hev k (by omega)
      have h3 := hod k (by omega)
      have h4 := hC k (by omega)
      rw [show 2*(k+1)-1 = 2*k+1 by omega]
      by_cases hk0 : 1 ≤ k
      · rw [ipos hk0] at h2
        rcases h1 with h1 | h1 <;> omega
      · rw [ineg hk0] at h2; omega
  have hex : ∃ b, b < N ∧ C (2*b) = 1 := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hC0 : ∀ k', k' < N → C (2*k') = 0 := fun k' hk' => by
      have := hne k' hk'; have := hC1 (2*k'); omega
    have hA := stepA (N-1) (fun k' hk' => hC0 k' (by omega)) (by omega)
    have h2 := hev (N-1) (by omega)
    have h5 := hPend (2*(N-1)) (by omega)
    have h6 := hC0 (N-1) (by omega)
    by_cases hk0 : 1 ≤ N - 1
    · rw [ipos hk0] at h2; rcases hA with hA | hA <;> omega
    · rw [ineg hk0] at h2; omega
  classical
  obtain ⟨hb1, hb2⟩ := Nat.find_spec hex
  have hmin : ∀ k', k' < Nat.find hex → C (2*k') = 0 := by
    intro k' hk'
    have hm := Nat.find_min hex hk'
    have := hC1 (2*k')
    by_contra hc
    exact hm ⟨by omega, by omega⟩
  generalize Nat.find hex = b at hb1 hb2 hmin
  have hA := stepA b hmin (by omega)
  have hPb : P (2*b) = 0 := by
    have h2 := hev b (by omega)
    by_cases hk0 : 1 ≤ b
    · rw [ipos hk0] at h2; rcases hA with hA | hA <;> omega
    · rw [ineg hk0] at h2; omega
  have stepD : ∀ m, 2*(b+1+m) ≤ 2*N-2 →
      P (2*(b+m)+1) = 1 ∧ P (2*(b+1+m)) = 0 ∧ C (2*(b+1+m)) = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h3 := hod b (by omega)
      have h2 := hev (b+1) hm
      rw [ipos (show 1 ≤ b+1 by omega), show 2*(b+1)-1 = 2*b+1 by omega] at h2
      have := hP1 (2*(b+1)); have := hC1 (2*(b+1))
      simp only [Nat.add_zero]
      refine ⟨by omega, by omega, by omega⟩
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h3 := hod (b+1+m) (by omega)
      have h2 := hev (b+1+(m+1)) hm
      rw [ipos (show 1 ≤ b+1+(m+1) by omega),
        show 2*(b+1+(m+1))-1 = 2*(b+1+m)+1 by omega] at h2
      have := hP1 (2*(b+1+(m+1))); have := hC1 (2*(b+1+(m+1)))
      rw [show 2*(b+(m+1))+1 = 2*(b+1+m)+1 by omega]
      refine ⟨by omega, by omega, by omega⟩
  have hE : ∀ k, 2*k < 2*N-2 → P (2*k) = if k < b then 1 else 0 := by
    intro k hk
    rcases lt_trichotomy k b with h | h | h
    · rw [ipos h]
      have hAk := stepA k (fun k' hk' => hmin k' (by omega)) (by omega)
      have h2 := hev k (by omega)
      have h4 := hmin k h
      by_cases hk0 : 1 ≤ k
      · rw [ipos hk0] at h2; rcases hAk with hAk | hAk <;> omega
      · rw [ineg hk0] at h2; omega
    · subst h; rw [ineg (lt_irrefl _)]; exact hPb
    · obtain ⟨m, rfl⟩ : ∃ m, k = b + 1 + m := ⟨k - b - 1, by omega⟩
      rw [ineg (show ¬ (b + 1 + m < b) by omega)]
      exact (stepD m (by omega)).2.1
  have hO : ∀ k, 2*k+1 < 2*N-2 → P (2*k+1) = if b ≤ k then 1 else 0 := by
    intro k hk
    by_cases h : k < b
    · rw [ineg (show ¬ b ≤ k by omega)]
      have hAk := stepA (k+1) (fun k' hk' => hmin k' (by omega)) (by omega)
      rcases hAk with hAk | hAk
      · omega
      · rw [show 2*(k+1)-1 = 2*k+1 by omega] at hAk; exact hAk
    · obtain ⟨m, rfl⟩ : ∃ m, k = b + m := ⟨k - b, by omega⟩
      rw [ipos (show b ≤ b + m by omega)]
      exact (stepD m (by omega)).1
  refine ⟨b, hb1, hb2, ?_, ?_⟩
  · intro b' hb' hcb'
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hmin b' h; omega
    · obtain ⟨m, rfl⟩ : ∃ m, b' = b + 1 + m := ⟨b' - b - 1, by omega⟩
      have := (stepD m (by omega)).2.2; omega
  · intro q hq
    rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
    · rw [hE k hq]
      by_cases hkb : k < b
      · rw [ipos hkb, ipos (show pat b (2*k) from Or.inl ⟨by omega, by omega⟩)]
      · rw [ineg hkb, ineg (show ¬ pat b (2*k) from fun h => by rcases h with h | h <;> omega)]
    · rw [hO k hq]
      by_cases hkb : b ≤ k
      · rw [ipos hkb, ipos (show pat b (2*k+1) from Or.inr ⟨by omega, by omega⟩)]
      · rw [ineg hkb, ineg (show ¬ pat b (2*k+1) from fun h => by rcases h with h | h <;> omega)]

theorem fP_val_le (n : ℕ) (d : E n → Fin 3) (hd : ∀ e, d e = 0 ∨ d e = 1) (s : Bool) (i : Fin n)
    (q : ℕ) : (fP n d s i q).val ≤ 1 := by
  unfold fP
  split_ifs
  · rcases hd (Sum.inr (s, i, ⟨q, by omega⟩)) with h | h <;> rw [h] <;> decide
  · decide

theorem fX_val_le (n : ℕ) (d : E n → Fin 3) (hd : ∀ e, d e = 0 ∨ d e = 1) (s : Bool) (i : Fin n)
    (x : ℕ) : (fX n d s i x).val ≤ 1 := by
  unfold fX fC
  split_ifs
  · rcases hd (Sum.inl (⟨x/2, by omega⟩, i)) with h | h <;> rw [h] <;> decide
  · rcases hd (Sum.inl (i, ⟨x/2, by omega⟩)) with h | h <;> rw [h] <;> decide
  · decide

theorem row_struct (n : ℕ) (hn : 1 ≤ n) (d : E n → Fin 3) (hd : ∀ e, d e = 0 ∨ d e = 1)
    (hL : ∀ (s : Bool) (i : Fin n) (y : ℕ), y < 2*n → L n d s i y = if y + 1 < 2*n then 1 else 0)
    (s : Bool) (i : Fin n) :
    ∃ b : Fin n, fC n d s i b = 1 ∧ (∀ b', fC n d s i b' = 1 → b' = b) ∧
      ∀ (q : ℕ) (hq : q < 2*(n-1)), d (Sum.inr (s, i, ⟨q, hq⟩)) = if pat b.val q then 1 else 0 := by
  obtain ⟨b, hb, hCb, huniq, hpat⟩ := PL n hn (fun q => (fP n d s i q).val)
    (fun y => (fX n d s i y).val) (fun q => fP_val_le n d hd s i q) (fun y => fX_val_le n d hd s i y)
    (by
      intro q hq
      unfold fP
      rw [dneg (by omega)]; rfl)
    (by
      intro y hy
      unfold fX
      rw [dneg (by omega)]; rfl)
    (by
      intro y hy
      have h1 := hL s i y (by omega)
      rw [ipos (show y + 1 < 2*n by omega)] at h1
      have h2 := congrArg Fin.val h1
      unfold L at h2
      rw [Fin.val_add, Fin.val_add] at h2
      have e1 := fP_val_le n d hd s i (y-1)
      have e2 := fP_val_le n d hd s i y
      have e3 := fX_val_le n d hd s i y
      by_cases hy1 : 1 ≤ y
      · rw [ipos hy1] at h2 ⊢
        simp only [Fin.val_one] at h2
        omega
      · rw [ineg hy1] at h2 ⊢
        simp only [Fin.val_zero, Fin.val_one] at h2
        omega)
  have hfX : ∀ b' : Fin n, fX n d s i (2*b'.val) = fC n d s i b' := by
    intro b'
    unfold fX
    rw [dpos ⟨by omega, by omega⟩]
    congr 1
    exact Fin.ext (by simp)
  refine ⟨⟨b, hb⟩, ?_, ?_, ?_⟩
  · rw [← hfX]; exact Fin.ext hCb
  · intro b' hb'
    have := huniq b'.val b'.isLt (by show (fX n d s i (2*b'.val)).val = 1; rw [hfX, hb']; rfl)
    exact Fin.ext this
  · intro q hq
    have := hpat q (by omega)
    change (fP n d s i q).val = _ at this
    unfold fP at this
    rw [dpos hq] at this
    apply Fin.ext
    rw [this]
    split_ifs <;> rfl

theorem main_iff (n : ℕ) (hn : 1 ≤ n) (A : Fin n → Fin n → Bool) (x : E n → Fin 3)
    (inst : ∀ (v : Fin (4*n*n)) (e : E n), Decidable (hitN n v.val e)) :
    ((∀ v : Fin (4*n*n), (∑ e : E n, @ite _ (hitN n v.val e) (inst v e) (x e) 0) = 0) ∧
      ∀ e : E n, x e = base n e ∨ (x e = base n e + 1 ∧
        Sum.elim (fun a : Fin n × Fin n => A a.1 a.2 = true) (fun _ => True) e)) ↔
    ∃ p : Equiv.Perm (Fin n), x = encode n p ∧ ∀ i, A i (p i) = true := by
  constructor
  · rintro ⟨hsum, hx⟩
    let d : E n → Fin 3 := fun e => x e - base n e
    have hd : ∀ e, d e = 0 ∨ d e = 1 := by
      intro e
      rcases hx e with h | ⟨h, -⟩
      · left; simp only [d, h, sub_self]
      · right; simp only [d, h, add_sub_cancel_left]
    have hxd : ∀ e, x e = base n e + d e := by
      intro e; simp only [d, add_sub_cancel]
    have hL : ∀ (s : Bool) (i : Fin n) (y : ℕ), y < 2*n →
        L n d s i y = if y + 1 < 2*n then 1 else 0 := by
      intro s i y hy
      have h0 := hsum ⟨lab n s i.val y, lab_lt s i.isLt hy⟩
      rw [sum_hit x s i hy] at h0
      show L n (fun e => x e - base n e) s i y = _
      rw [L_sub n x (base n) s i hy, h0]
      have hb : L n (base n) s i y = - L n (yv n (Equiv.refl _)) s i y :=
        L_neg n (yv n (Equiv.refl _)) s i hy
      rw [hb, L_yv, zero_sub, neg_neg]
    have hrow := row_struct n hn d hd hL
    choose F hF1 hF2 hF3 using hrow false
    choose G hG1 hG2 hG3 using hrow true
    simp only [fC, Bool.false_eq_true, ite_false, ite_true] at hF1 hF2 hG1 hG2
    have linv : ∀ i, G (F i) = i := fun i => (hG2 (F i) i (hF1 i)).symm
    have rinv : ∀ j, F (G j) = j := fun j => (hF2 (G j) j (hG1 j)).symm
    let σ : Equiv.Perm (Fin n) := ⟨F, G, linv, rinv⟩
    have hdy : ∀ e, d e = yv n σ e := by
      rintro (⟨i, j⟩ | ⟨s, i, ⟨q, hq⟩⟩)
      · simp only [yv, Sum.elim_inl]
        show d (Sum.inl (i, j)) = if F i = j then 1 else 0
        by_cases h : F i = j
        · rw [ipos h, ← h]; exact hF1 i
        · rw [ineg h]
          rcases hd (Sum.inl (i, j)) with h' | h'
          · exact h'
          · exact absurd (hF2 i j h').symm h
      · simp only [yv, Sum.elim_inr]
        cases s
        · rw [hF3 i q hq]; rfl
        · rw [hG3 i q hq]; rfl
    refine ⟨σ, ?_, ?_⟩
    · funext e; rw [hxd e, hdy e]; rfl
    · intro i
      have h1 : d (Sum.inl (i, F i)) = 1 := hF1 i
      rcases hx (Sum.inl (i, F i)) with h | ⟨-, h⟩
      · exfalso
        have := hxd (Sum.inl (i, F i))
        rw [h1, h] at this
        have h2 := congrArg (fun z => z - base n (Sum.inl (i, F i))) this
        simp only [sub_self, add_sub_cancel_left] at h2
        exact absurd h2 (by decide)
      · exact h
  · rintro ⟨p, rfl, hA⟩
    constructor
    · intro v
      obtain ⟨s, i, y, hi, hy, hv⟩ := decode v.isLt
      have hv' : v = ⟨lab n s (⟨i, hi⟩ : Fin n).val y, lab_lt s hi hy⟩ := Fin.ext hv
      subst hv'
      rw [sum_hit (encode n p) s ⟨i, hi⟩ hy]
      show L n (fun e => (fun e => - yv n (Equiv.refl _) e) e + yv n p e) s ⟨i, hi⟩ y = 0
      rw [L_add n _ _ s ⟨i, hi⟩ hy, L_neg n _ s ⟨i, hi⟩ hy, L_yv, L_yv, neg_add_cancel]
    · intro e
      rcases yv01 n p e with h | h
      · left; unfold encode; rw [h, add_zero]
      · right
        refine ⟨by unfold encode; rw [h], ?_⟩
        rcases e with ⟨a, b⟩ | u
        · simp only [Sum.elim_inl]
          have hab : p a = b := by
            simp only [yv, Sum.elim_inl] at h
            by_contra hne
            rw [ineg hne] at h
            exact absurd h (by decide)
          rw [← hab]; exact hA a
        · trivial

theorem base_ne (n : ℕ) (e : E n) : base n e ≠ 1 := by
  rcases yv01 n (Equiv.refl _) e with h | h <;> rw [base, h] <;> decide

theorem enc_cross (n : ℕ) (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    encode n p (Sum.inl (i, j)) = base n (Sum.inl (i, j)) + 1 ↔ p i = j := by
  unfold encode
  rw [add_right_inj]
  simp only [yv, Sum.elim_inl]
  by_cases h : p i = j
  · rw [ipos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ineg h]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem enc_inj (n : ℕ) : Function.Injective (encode n) := by
  intro p p' h
  ext i
  have h1 := (enc_cross n p i (p i)).2 rfl
  rw [h] at h1
  exact congrArg Fin.val ((enc_cross n p' i (p i)).1 h1).symm

theorem enc_id (n : ℕ) (e : E n) : encode n (Equiv.refl (Fin n)) e = 0 := by
  unfold encode base; exact neg_add_cancel _

end PEqualNP.Outside.L_lib_2077_aux

open PEqualNP.Outside.L_lib_2077_aux in
theorem PEqualNP.Outside.L_lib_2077 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 1 ≤ n →
  let B := Fin n × Fin n
  let E := Sum B (Bool × Fin n × Fin (2*(n-1)))
  let V := Fin (4*n*n)
  let label := fun (s : Bool) (i p : Nat) => (if s then 2*n*n else 0) + 2*n*i + p
  let ends : E → Nat × Nat := Sum.elim
    (fun a : B => (label false a.1.val (2*a.2.val), label true a.2.val (2*a.1.val)))
    (fun u : Bool × Fin n × Fin (2*(n-1)) =>
      (label u.1 u.2.1.val u.2.2.val, label u.1 u.2.1.val (u.2.2.val+1)))
  let hit := fun (v : V) (e : E) => v.val = (ends e).1 ∨ v.val = (ends e).2
  ∃ (base : E → Fin 3) (encode : Equiv.Perm (Fin n) → E → Fin 3),
    (∀ e, base e ≠ 1) ∧ Function.Injective encode ∧
    (∀ e, encode (Equiv.refl (Fin n)) e = 0) ∧
    (∀ (p : Equiv.Perm (Fin n)) (i j : Fin n),
      encode p (Sum.inl (i,j)) = base (Sum.inl (i,j)) + 1 ↔ p i = j) ∧
    ∀ (A : Fin n → Fin n → Bool) (x : E → Fin 3),
      ((∀ v : V, (∑ e : E, if hit v e then x e else 0) = 0) ∧
       ∀ e : E, x e = base e ∨ (x e = base e + 1 ∧
         Sum.elim (fun a : B => A a.1 a.2 = true) (fun _ => True) e)) ↔
      ∃ p : Equiv.Perm (Fin n), x = encode p ∧ ∀ i, A i (p i) = true) := by
  intro n hn
  refine ⟨base n, encode n, base_ne n, enc_inj n, enc_id n, enc_cross n, ?_⟩
  intro A x
  beta_reduce
  exact main_iff n hn A x (fun v e => Classical.propDecidable _)
