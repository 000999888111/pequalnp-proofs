import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Tactic.Abel

namespace PEqualNP.Outside.L_lib_7382

open scoped BigOperators

open MvPolynomial

variable {R : Type} [CommRing R] {n : ℕ}

private def edge (adj : Fin n → Fin n → Bool) (u v : Fin n) : Prop :=
  u.val < v.val ∧ adj u v = true

private instance (adj : Fin n → Fin n → Bool) (u v : Fin n) : Decidable (edge adj u v) :=
  inferInstanceAs (Decidable (u.val < v.val ∧ adj u v = true))

private def mask (adj : Fin n → Fin n → Bool) (f : Fin n → Fin n → R) (u v : Fin n) : R :=
  if edge adj u v then f u v else 0

private def incident (adj : Fin n → Fin n → Bool) (f : Fin n → Fin n → R) (u v : Fin n) : R :=
  mask adj f u v + mask adj f v u

private lemma incident_comm (adj : Fin n → Fin n → Bool) (f : Fin n → Fin n → R) (u v : Fin n) :
    incident adj f u v = incident adj f v u := add_comm _ _

private lemma incident_eq (adj : Fin n → Fin n → Bool) (f : Fin n → Fin n → R) (u v : Fin n) :
    incident adj f u v =
      if edge adj u v then f u v else if edge adj v u then f v u else 0 := by
  by_cases h : edge adj u v
  · have h' : ¬edge adj v u := fun hv => lt_asymm h.1 hv.1
    simp [incident, mask, h, h']
  · simp [incident, mask, h]

-- A list records the variable occurrences of a monomial.
private def exps (s : List (Fin n)) : Fin n →₀ ℕ :=
  Multiset.toFinsupp (s : Multiset (Fin n))

private noncomputable def term (s : List (Fin n)) (r : R) : MvPolynomial (Fin n) R :=
  monomial (exps s) r

private def extract (s : List (Fin n)) (p : MvPolynomial (Fin n) R) : R :=
  p.coeff (exps s)

private lemma term_C (r : R) : (C r : MvPolynomial (Fin n) R) = term [] r := by
  rw [term, exps, Multiset.coe_nil, Multiset.toFinsupp_zero, monomial_zero']

private lemma term_X (a : Fin n) : (X a : MvPolynomial (Fin n) R) = term [a] 1 := by
  rw [term, exps, Multiset.coe_singleton, Multiset.toFinsupp_singleton] <;> rfl

private lemma term_mul (s t : List (Fin n)) (r r' : R) :
    term s r * term t r' = term (s ++ t) (r * r') := by
  simp only [term, exps, monomial_mul_monomial, ← Multiset.coe_add, Multiset.toFinsupp_add]

private lemma term_add (s : List (Fin n)) (r r' : R) :
    term s (r + r') = term s r + term s r' := map_add (monomial (exps s)) _ _

private lemma term_zero (s : List (Fin n)) : term s (0 : R) = 0 := monomial_zero

private lemma extract_term (s t : List (Fin n)) (r : R) :
    extract s (term t r) = if (t : Multiset (Fin n)) = s then r else 0 := by
  simp only [extract, term, exps, coeff_monomial, Multiset.toFinsupp.injective.eq_iff]

private lemma extract_length_ne {s t : List (Fin n)} (h : t.length ≠ s.length) (r : R) :
    extract s (term t r) = 0 := by
  rw [extract_term, if_neg]
  intro he
  exact h (congrArg Multiset.card he)

private lemma extract_add (s : List (Fin n)) (p p' : MvPolynomial (Fin n) R) :
    extract s (p + p') = extract s p + extract s p' := by
  simp [extract]

private lemma extract_sub (s : List (Fin n)) (p p' : MvPolynomial (Fin n) R) :
    extract s (p - p') = extract s p - extract s p' := coeff_sub _ _ _ _

private lemma extract_sum {α : Type*} (s : List (Fin n)) (t : Finset α)
    (f : α → MvPolynomial (Fin n) R) :
    extract s (∑ i ∈ t, f i) = ∑ i ∈ t, extract s (f i) := coeff_sum _ _ _

private noncomputable def form (k : Bool) (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) :
    MvPolynomial (Fin n) R :=
  (∑ u, ∑ v, if edge adj u v then
    (C (c u v) + ∑ w, C (d u v w) * X w) *
      (X u ^ 2 + X u * X v + X v ^ 2 - (if k then 1 else 0))
    else 0) +
  ∑ v, C (q v) * (X v ^ 3 - (if k then X v else 1))

-- Group the square terms by their squared variable.
private noncomputable def highTwo (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R) :
    MvPolynomial (Fin n) R :=
  (∑ u, ∑ v, term [u, u] (incident adj c u v)) +
  ∑ u, ∑ v, term [u, v] (mask adj c u v)

private noncomputable def highThree (adj : Fin n → Fin n → Bool) (d : Fin n → Fin n → Fin n → R)
    (q : Fin n → R) : MvPolynomial (Fin n) R :=
  (∑ u, ∑ v, ∑ w, term [u, u, w] (incident adj (fun a b => d a b w) u v)) +
  (∑ u, ∑ v, ∑ w, term [u, v, w] (mask adj (fun a b => d a b w) u v)) +
  ∑ v, term [v, v, v] (q v)

private noncomputable def low (k : Bool) (adj : Fin n → Fin n → Bool)
    (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) :
    MvPolynomial (Fin n) R :=
  if k then
    (∑ u, ∑ v, (term [] (mask adj c u v) + ∑ w, term [w] (mask adj (fun a b => d a b w) u v))) +
    ∑ v, term [v] (q v)
  else
    ∑ v, term [] (q v)


private lemma term_X_sq (u : Fin n) : (X u : MvPolynomial (Fin n) R) ^ 2 = term [u,u] 1 := by
  rw [pow_two, term_X, term_mul, one_mul] <;> rfl

private lemma term_X_cube (u : Fin n) : (X u : MvPolynomial (Fin n) R) ^ 3 = term [u,u,u] 1 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, term_X_sq, term_X, term_mul, one_mul] <;> rfl

private lemma quad_mul_term (u v : Fin n) (s : List (Fin n)) (r : R) :
    (X u ^ 2 + X u * X v + X v ^ 2) * term s r =
      term ([u,u] ++ s) r + term ([u,v] ++ s) r + term ([v,v] ++ s) r := by
  simp only [term_X_sq, add_mul]
  simp only [term_X, term_mul, one_mul, List.cons_append, List.nil_append]

private lemma edge_row (k : Bool) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (u v : Fin n) :
    (if edge adj u v then
      (C (c u v) + ∑ w, C (d u v w) * X w) *
        (X u ^ 2 + X u * X v + X v ^ 2 - (if k then 1 else 0))
    else 0) =
    (term [u,u] (mask adj c u v) + term [u,v] (mask adj c u v) + term [v,v] (mask adj c u v)) +
    (∑ w, (term [u,u,w] (mask adj (fun a b => d a b w) u v) +
      term [u,v,w] (mask adj (fun a b => d a b w) u v) +
      term [v,v,w] (mask adj (fun a b => d a b w) u v))) -
    (if k then term [] (mask adj c u v) + ∑ w, term [w] (mask adj (fun a b => d a b w) u v)
     else 0) := by
  by_cases hu : edge adj u v
  · simp only [mask, hu, if_true, mul_sub]
    have hx (w : Fin n) : C (d u v w) * X w = term [w] (d u v w) := by
      rw [term_C, term_X, term_mul, mul_one] <;> rfl
    simp only [hx]
    congr 1
    · rw [mul_comm, mul_add, Finset.mul_sum]
      simp only [term_C, quad_mul_term] <;> rfl
    · cases k <;> simp [term_C]
  · simp [hu, mask, term_zero]

private lemma vertex_row (k : Bool) (q : Fin n → R) (v : Fin n) :
    C (q v) * (X v ^ 3 - (if k then X v else 1)) =
      term [v,v,v] (q v) - (if k then term [v] (q v) else term [] (q v)) := by
  rw [mul_sub, term_X_cube, term_C, term_mul, mul_one, List.nil_append]
  cases k <;> simp [term_X, term_mul]

private lemma form_split (k : Bool) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) :
    form k adj c d q = highTwo adj c + highThree adj d q - low k adj c d q := by
  have h₂ : (∑ u, ∑ v, term [u,u] (incident adj c u v)) =
      (∑ u, ∑ v, term [u,u] (mask adj c u v)) + ∑ u, ∑ v, term [v,v] (mask adj c u v) := by
    simp only [incident, term_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => term [u,u] (mask adj c v u))]
  have h₃ : (∑ u, ∑ v, ∑ w, term [u,u,w] (incident adj (fun a b => d a b w) u v)) =
      (∑ u, ∑ v, ∑ w, term [u,u,w] (mask adj (fun a b => d a b w) u v)) +
      ∑ u, ∑ v, ∑ w, term [v,v,w] (mask adj (fun a b => d a b w) u v) := by
    simp only [incident, term_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => ∑ w, term [u,u,w] (mask adj (fun a b => d a b w) v u))]
  simp only [form, edge_row, vertex_row, highTwo, highThree, h₂, h₃]
  cases k <;>
    simp only [low, Bool.false_eq_true, if_false, if_true, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const_zero, sub_zero] <;> abel

private lemma extract_highTwo_ne (s : List (Fin n)) (hs : s.length ≠ 2)
    (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R) :
    extract s (highTwo adj c) = 0 := by
  have h (u v : Fin n) (r : R) :
      extract s (term [u,v] r) = 0 := extract_length_ne (s := s) (t := [u,v]) hs.symm r
  simp only [highTwo, extract_add, extract_sum, h, Finset.sum_const_zero, add_zero]

private lemma extract_highThree_ne (s : List (Fin n)) (hs : s.length ≠ 3)
    (adj : Fin n → Fin n → Bool) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) :
    extract s (highThree adj d q) = 0 := by
  have h (u v w : Fin n) (r : R) :
      extract s (term [u,v,w] r) = 0 := extract_length_ne (s := s) (t := [u,v,w]) hs.symm r
  simp only [highThree, extract_add, extract_sum, h, Finset.sum_const_zero, add_zero]

private lemma extract_low_ne (s : List (Fin n)) (h₀ : s.length ≠ 0) (h₁ : s.length ≠ 1)
    (k : Bool) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) :
    extract s (low k adj c d q) = 0 := by
  have h0 (r : R) : extract s (term [] r) = 0 := extract_length_ne (s := s) (t := []) h₀.symm r
  have h1 (u : Fin n) (r : R) : extract s (term [u] r) = 0 := extract_length_ne (s := s) (t := [u]) h₁.symm r
  cases k <;>
    simp only [low, Bool.false_eq_true, if_false, if_true, extract_add, extract_sum, h0, h1,
      Finset.sum_const_zero, add_zero]

private lemma highTwo_vanish {k : Bool} {adj : Fin n → Fin n → Bool} {c : Fin n → Fin n → R}
    {d : Fin n → Fin n → Fin n → R} {q : Fin n → R} {lam : R} (hf : form k adj c d q = C lam)
    (a b : Fin n) : extract [a,b] (highTwo adj c) = 0 := by
  have hh := congrArg (extract [a,b]) hf
  simpa only [form_split, extract_add, extract_sub, extract_highThree_ne [a,b] (by simp),
    extract_low_ne [a,b] (by simp) (by simp), add_zero, sub_zero, term_C,
    extract_length_ne (by simp : ([] : List (Fin n)).length ≠ [a,b].length)] using hh

private lemma highThree_vanish {k : Bool} {adj : Fin n → Fin n → Bool} {c : Fin n → Fin n → R}
    {d : Fin n → Fin n → Fin n → R} {q : Fin n → R} {lam : R} (hf : form k adj c d q = C lam)
    (a b e : Fin n) : extract [a,b,e] (highThree adj d q) = 0 := by
  have hh := congrArg (extract [a,b,e]) hf
  simpa only [form_split, extract_add, extract_sub, extract_highTwo_ne [a,b,e] (by simp),
    extract_low_ne [a,b,e] (by simp) (by simp), zero_add, sub_zero, term_C,
    extract_length_ne (by simp : ([] : List (Fin n)).length ≠ [a,b,e].length)] using hh


private lemma pair_eq_iff (u v a b : Fin n) :
    ([u,v] : Multiset (Fin n)) = [a,b] ↔
      (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  change u ::ₘ v ::ₘ 0 = a ::ₘ b ::ₘ 0 ↔ _
  constructor
  · intro h
    have hu : u = a ∨ u = b := by
      have hm := h ▸ Multiset.mem_cons_self u (v ::ₘ 0)
      simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using hm
    rcases hu with hu | hu
    · subst u
      exact Or.inl ⟨rfl, (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right _).mp h)⟩
    · subst u
      rw [Multiset.cons_swap a b] at h
      exact Or.inr ⟨rfl, (Multiset.cons_inj_left 0).mp ((Multiset.cons_inj_right _).mp h)⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · exact Multiset.cons_swap _ _ _

private lemma triple_left (u v w a b e : Fin n)
    (h : ([u,v,w] : Multiset (Fin n)) = [a,b,e]) : u = a ∨ u = b ∨ u = e := by
  change u ::ₘ v ::ₘ w ::ₘ 0 = a ::ₘ b ::ₘ e ::ₘ 0 at h
  have hm := h ▸ Multiset.mem_cons_self u (v ::ₘ w ::ₘ 0)
  simpa only [Multiset.mem_cons, Multiset.notMem_zero, or_false] using hm

private lemma triple_cancel (a v w b e : Fin n) :
    ([a,v,w] : Multiset (Fin n)) = [a,b,e] ↔ ([v,w] : Multiset (Fin n)) = [b,e] :=
  by
    change a ::ₘ (↑[v,w] : Multiset (Fin n)) = a ::ₘ (↑[b,e] : Multiset (Fin n)) ↔ _
    exact Multiset.cons_inj_right a

private lemma triple_swap_front (a b e : Fin n) :
    ([a,b,e] : Multiset (Fin n)) = [b,a,e] := Multiset.cons_swap a b (e ::ₘ 0)

private lemma triple_rotate (a b e : Fin n) :
    ([a,b,e] : Multiset (Fin n)) = [e,a,b] := by
  change a ::ₘ b ::ₘ e ::ₘ 0 = e ::ₘ a ::ₘ b ::ₘ 0
  rw [Multiset.cons_swap b e, Multiset.cons_swap a e]

private lemma repeat_eq_iff (u w a b : Fin n) (hab : a ≠ b) :
    ([u,u,w] : Multiset (Fin n)) = [a,a,b] ↔ u = a ∧ w = b := by
  constructor
  · intro h
    rcases triple_left u u w a a b h with hu | hu | hu
    · subst u
      exact ⟨rfl, by simpa only [triple_cancel, pair_eq_iff, hab, eq_self, true_and, false_and, or_false] using h⟩
    · subst u
      exact ⟨rfl, by simpa only [triple_cancel, pair_eq_iff, hab, eq_self, true_and, false_and, or_false] using h⟩
    · subst u
      rw [triple_rotate a a b, triple_cancel, pair_eq_iff] at h
      exact False.elim (h.elim (fun hh => hab hh.1.symm) (fun hh => hab hh.1.symm))
  · rintro ⟨rfl,rfl⟩
    rfl

private lemma cube_eq_iff (u v w a : Fin n) :
    ([u,v,w] : Multiset (Fin n)) = [a,a,a] ↔ u = a ∧ v = a ∧ w = a := by
  constructor
  · intro h
    have hu : u = a := by simpa only [or_self] using triple_left u v w a a a h
    subst u
    rw [triple_cancel, pair_eq_iff, or_self] at h
    exact ⟨rfl, h⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private lemma repeat_distinct_ne (u w a b e : Fin n) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    ([u,u,w] : Multiset (Fin n)) ≠ [a,b,e] := by
  intro h
  rcases triple_left u u w a b e h with hu | hu | hu
  · subst u
    rw [triple_cancel, pair_eq_iff] at h
    exact h.elim (fun hh => hab hh.1) (fun hh => hae hh.1)
  · subst u
    rw [triple_swap_front a b e, triple_cancel, pair_eq_iff] at h
    exact h.elim (fun hh => hab hh.1.symm) (fun hh => hbe hh.1)
  · subst u
    rw [triple_rotate a b e, triple_cancel, pair_eq_iff] at h
    exact h.elim (fun hh => hae hh.1.symm) (fun hh => hbe hh.1.symm)

private lemma sum_pair (a b : Fin n) (hab : a ≠ b) (f : Fin n → Fin n → R) :
    (∑ u, ∑ v, if ([u,v] : Multiset (Fin n)) = [a,b] then f u v else 0) = f a b + f b a := by
  have h (u v : Fin n) :
      (if ([u,v] : Multiset (Fin n)) = [a,b] then f u v else 0) =
        (if u = a ∧ v = b then f u v else 0) + (if u = b ∧ v = a then f u v else 0) := by
    simp only [pair_eq_iff]
    by_cases hu : u = a <;> by_cases hu' : u = b <;> simp_all
  simp only [h, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Fintype.sum_ite_eq',
    Finset.sum_const_zero]

private lemma sum_triple_distinct (a b e : Fin n) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (f : Fin n → Fin n → Fin n → R) :
    (∑ u, ∑ v, ∑ w, if ([u,v,w] : Multiset (Fin n)) = [a,b,e] then f u v w else 0) =
      (f a b e + f a e b) + (f b a e + f b e a) + (f e a b + f e b a) := by
  have h (u v w : Fin n) :
      (if ([u,v,w] : Multiset (Fin n)) = [a,b,e] then f u v w else 0) =
        (if u = a ∧ ([v,w] : Multiset (Fin n)) = [b,e] then f u v w else 0) +
        (if u = b ∧ ([v,w] : Multiset (Fin n)) = [a,e] then f u v w else 0) +
        (if u = e ∧ ([v,w] : Multiset (Fin n)) = [a,b] then f u v w else 0) := by
    by_cases h₁ : u = a
    · subst u
      simp [triple_cancel, hab, hae]
    by_cases h₂ : u = b
    · subst u
      simp [triple_swap_front a b e, triple_cancel, hab.symm, hbe]
    by_cases h₃ : u = e
    · subst u
      simp [triple_rotate a b e, triple_cancel, hae.symm, hbe.symm]
    have hn heq := (triple_left u v w a b e heq).elim h₁ (fun hh => hh.elim h₂ h₃)
    simp only [h₁, h₂, h₃, false_and, if_false, zero_add]
    exact if_neg hn
  simp only [h, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Fintype.sum_ite_eq',
    Finset.sum_const_zero]
  rw [sum_pair b e hbe, sum_pair a e hae, sum_pair a b hab]

private lemma sum_triple_repeat (a b : Fin n) (hab : a ≠ b)
    (f : Fin n → Fin n → Fin n → R) :
    (∑ u, ∑ v, ∑ w, if ([u,v,w] : Multiset (Fin n)) = [a,a,b] then f u v w else 0) =
      f a a b + f a b a + f b a a := by
  have h (u v w : Fin n) :
      (if ([u,v,w] : Multiset (Fin n)) = [a,a,b] then f u v w else 0) =
        (if u = a ∧ ([v,w] : Multiset (Fin n)) = [a,b] then f u v w else 0) +
        (if u = b ∧ v = a ∧ w = a then f u v w else 0) := by
    by_cases h₁ : u = a
    · subst u
      simp [triple_cancel, hab]
    by_cases h₂ : u = b
    · subst u
      simp only [triple_rotate a a b, triple_cancel, pair_eq_iff, or_self, hab.symm, eq_self, false_and, true_and, if_false, zero_add]
    have hn heq := (triple_left u v w a a b heq).elim h₁ (fun hh => hh.elim h₁ h₂)
    simp only [h₁, h₂, false_and, if_false, zero_add]
    exact if_neg hn
  simp only [h, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Fintype.sum_ite_eq',
    Finset.sum_const_zero]
  rw [sum_pair a b hab]


private lemma mask_self (adj : Fin n → Fin n → Bool) (f : Fin n → Fin n → R) (a : Fin n) :
    mask adj f a a = 0 := by simp [mask, edge]

private lemma extract_two (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (a b : Fin n) (hab : a ≠ b) :
    extract [a,b] (highTwo adj c) = incident adj c a b := by
  have h (u : Fin n) : ([u,u] : Multiset (Fin n)) ≠ [a,b] := by
    intro he
    exact ((pair_eq_iff u u a b).mp he).elim
      (fun p => hab (p.1.symm.trans p.2)) (fun p => hab (p.2.symm.trans p.1))
  simp only [highTwo, extract_add, extract_sum, extract_term, h, if_false,
    Finset.sum_const_zero, zero_add, sum_pair a b hab, incident]

private lemma extract_three_distinct (adj : Fin n → Fin n → Bool) (d : Fin n → Fin n → Fin n → R)
    (q : Fin n → R) (a b e : Fin n) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    extract [a,b,e] (highThree adj d q) =
      incident adj (fun u v => d u v e) a b +
      incident adj (fun u v => d u v b) a e +
      incident adj (fun u v => d u v a) b e := by
  simp only [highThree, extract_add, extract_sum, extract_term, repeat_distinct_ne _ _ a b e hab hae hbe,
    if_false, Finset.sum_const_zero, zero_add, add_zero, sum_triple_distinct a b e hab hae hbe, incident]
  abel

private lemma extract_three_repeat (adj : Fin n → Fin n → Bool) (d : Fin n → Fin n → Fin n → R)
    (q : Fin n → R) (a b : Fin n) (hab : a ≠ b) :
    extract [a,a,b] (highThree adj d q) =
      (∑ v, incident adj (fun u w => d u w b) a v) +
      incident adj (fun u w => d u w a) a b := by
  simp only [highThree, extract_add, extract_sum, extract_term, repeat_eq_iff _ _ a b hab, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', sum_triple_repeat a b hab,
    mask_self, zero_add, incident, hab, if_false, add_zero]

private lemma extract_three_cube (adj : Fin n → Fin n → Bool) (d : Fin n → Fin n → Fin n → R)
    (q : Fin n → R) (a : Fin n) :
    extract [a,a,a] (highThree adj d q) =
      q a + ∑ v, incident adj (fun u w => d u w a) a v := by
  simp only [highThree, extract_add, extract_sum, extract_term, cube_eq_iff, ← and_assoc, and_self,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq', mask_self, add_zero]
  exact add_comm _ _

private lemma edge_ne {adj : Fin n → Fin n → Bool} {u v : Fin n} (h : edge adj u v) : u ≠ v :=
  fun he => (Nat.ne_of_lt h.1) (congrArg Fin.val he)

private lemma mask_eq_zero_of_adj {adj : Fin n → Fin n → Bool} (f : Fin n → Fin n → R)
    {u v : Fin n} (h : adj u v = false) : mask adj f u v = 0 := by
  simp [mask, edge, h]

private lemma incident_of_noedge {adj : Fin n → Fin n → Bool} (hs : ∀ u v, adj u v = adj v u)
    (f : Fin n → Fin n → R) {u v : Fin n} (h : adj u v = false) :
    incident adj f u v = 0 := by
  rw [incident, mask_eq_zero_of_adj f h, mask_eq_zero_of_adj f ((hs v u).trans h), add_zero]

private lemma incident_of_edge {adj : Fin n → Fin n → Bool} (f : Fin n → Fin n → R)
    {u v : Fin n} (h : edge adj u v) : incident adj f u v = f u v := by
  rw [incident_eq, if_pos h]

private lemma const_coeffs_zero {k : Bool} {adj : Fin n → Fin n → Bool} {c : Fin n → Fin n → R}
    {d : Fin n → Fin n → Fin n → R} {q : Fin n → R} {lam : R} (hf : form k adj c d q = C lam) :
    ∀ u v, edge adj u v → c u v = 0 := by
  intro u v h
  have hh := highTwo_vanish hf u v
  rwa [extract_two adj c u v (edge_ne h), incident_of_edge c h] at hh

private lemma constant_value {k : Bool} {adj : Fin n → Fin n → Bool} {c : Fin n → Fin n → R}
    {d : Fin n → Fin n → Fin n → R} {q : Fin n → R} {lam : R} (hf : form k adj c d q = C lam) :
    -(if k then (∑ u, ∑ v, mask adj c u v) else ∑ v, q v) = lam := by
  have hh := congrArg (extract ([] : List (Fin n))) hf
  have hz (v : Fin n) (r : R) : extract [] (term [v] r) = 0 := extract_length_ne (by simp) r
  have he (r : R) : extract ([] : List (Fin n)) (term [] r) = r := by rw [extract_term, if_pos rfl]
  cases k <;>
    simpa only [form_split, extract_add, extract_sub, extract_sum, term_C,
      extract_highTwo_ne ([] : List (Fin n)) (by simp),
      extract_highThree_ne ([] : List (Fin n)) (by simp),
      low, Bool.false_eq_true, if_false, if_true, hz, he, Finset.sum_const_zero,
      zero_sub, add_zero] using hh

private lemma lam_zero_second {adj : Fin n → Fin n → Bool} {c : Fin n → Fin n → R}
    {d : Fin n → Fin n → Fin n → R} {q : Fin n → R} {lam : R}
    (hf : form true adj c d q = C lam) : lam = 0 := by
  have hc := const_coeffs_zero hf
  have hz (u v : Fin n) : mask adj c u v = 0 := by
    by_cases h : edge adj u v
    · exact (if_pos h).trans (hc u v h)
    · exact if_neg h
  have hh := constant_value hf
  simpa only [if_true, hz, Finset.sum_const_zero, neg_zero] using hh.symm


private lemma bool_false {b : Bool} (h : b ≠ true) : b = false := by
  cases b
  · rfl
  · exact False.elim (h rfl)

private lemma one_edge_zero {adj : Fin n → Fin n → Bool} {d : Fin n → Fin n → Fin n → R}
    {q : Fin n → R} (hs : ∀ u v, adj u v = adj v u)
    (hcub : ∀ a b e, extract [a,b,e] (highThree adj d q) = 0)
    (a b e : Fin n) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e)
    (he₁ : adj a e = false) (he₂ : adj b e = false) :
    incident adj (fun u v => d u v e) a b = 0 := by
  have h := hcub a b e
  rwa [extract_three_distinct adj d q a b e hab hae hbe,
    incident_of_noedge hs _ he₁, incident_of_noedge hs _ he₂, add_zero, add_zero] at h

-- The repeated-variable coefficient on the path endpoints isolates the shared neighbor.
private lemma path_zero {adj : Fin n → Fin n → Bool} {d : Fin n → Fin n → Fin n → R}
    {q : Fin n → R} (hl : ∀ u, adj u u = false) (hs : ∀ u v, adj u v = adj v u)
    (h₃ : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (h₄ : ∀ a b₁ b₂ e, a ≠ e → adj a b₁ = true → adj b₁ e = true →
      adj a b₂ = true → adj b₂ e = true → b₁ = b₂)
    (hcub : ∀ a b e, extract [a,b,e] (highThree adj d q) = 0)
    (a b e : Fin n) (hae : a ≠ e) (hab : adj a b = true) (hbe : adj b e = true) :
    incident adj (fun u v => d u v e) a b = 0 := by
  have hn := h₃ a b e hab hbe
  have hv : (∑ v, incident adj (fun u w => d u w e) a v) =
      incident adj (fun u w => d u w e) a b := by
    apply Finset.sum_eq_single b
    · intro v _ hvb
      by_cases hav : adj a v = true
      · have hav' : a ≠ v := by
          rintro rfl
          simp [hl] at hav
        have hve' : v ≠ e := by
          rintro rfl
          simp [hn] at hav
        have hve : adj v e = false := by
          cases hh : adj v e
          · rfl
          · exact False.elim (hvb (h₄ a v b e hae hav hh hab hbe))
        exact one_edge_zero hs hcub a v e hav' hae hve' hn hve
      · exact incident_of_noedge hs _ (bool_false hav)
    · simp
  have hh := hcub a a e
  rwa [extract_three_repeat adj d q a e hae, incident_of_noedge hs _ hn, add_zero, hv] at hh

private lemma off_edge_zero {adj : Fin n → Fin n → Bool} {d : Fin n → Fin n → Fin n → R}
    {q : Fin n → R} (hl : ∀ u, adj u u = false) (hs : ∀ u v, adj u v = adj v u)
    (h₃ : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (h₄ : ∀ a b₁ b₂ e, a ≠ e → adj a b₁ = true → adj b₁ e = true →
      adj a b₂ = true → adj b₂ e = true → b₁ = b₂)
    (hcub : ∀ a b e, extract [a,b,e] (highThree adj d q) = 0)
    (a b e : Fin n) (hae : a ≠ e) (hbe : b ≠ e) :
    incident adj (fun u v => d u v e) a b = 0 := by
  by_cases hab : adj a b = true
  · have hab' : a ≠ b := by
      rintro rfl
      simp [hl] at hab
    cases hbe' : adj b e
    · cases hae' : adj a e
      · exact one_edge_zero hs hcub a b e hab' hae hbe hae' hbe'
      · rw [incident_comm]
        exact path_zero hl hs h₃ h₄ hcub b a e hbe ((hs b a).trans hab) hae'
    · exact path_zero hl hs h₃ h₄ hcub a b e hae hab hbe'
  · exact incident_of_noedge hs _ (bool_false hab)

private lemma endpoint_zero {adj : Fin n → Fin n → Bool} {d : Fin n → Fin n → Fin n → R}
    {q : Fin n → R} (hcub : ∀ a b e, extract [a,b,e] (highThree adj d q) = 0)
    (hoff : ∀ a b e, a ≠ e → b ≠ e → incident adj (fun u v => d u v e) a b = 0)
    (a b : Fin n) (he : edge adj a b) : d a b a + d a b b = 0 := by
  have hab := edge_ne he
  have hsum : (∑ v, incident adj (fun u w => d u w b) a v) =
      incident adj (fun u w => d u w b) a b := by
    apply Finset.sum_eq_single b
    · intro v _ hv
      exact hoff a v b hab hv
    · simp
  have h := hcub a a b
  rw [extract_three_repeat adj d q a b hab, hsum, incident_of_edge _ he,
    incident_of_edge _ he, add_comm] at h
  exact h

private lemma sum_cubes_zero {adj : Fin n → Fin n → Bool} {d : Fin n → Fin n → Fin n → R}
    {q : Fin n → R} (hcub : ∀ v, q v + ∑ u, incident adj (fun x y => d x y v) v u = 0)
    (hend : ∀ u v, edge adj u v → d u v u + d u v v = 0) : ∑ v, q v = 0 := by
  have hzero (u v : Fin n) :
      mask adj (fun x y => d x y u) u v + mask adj (fun x y => d x y v) u v = 0 := by
    by_cases he : edge adj u v
    · simpa only [mask, he, if_true] using hend u v he
    · simp [mask, he]
  have hs : (∑ v, ∑ u, incident adj (fun x y => d x y v) v u) = 0 := by
    simp only [incident, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun v u => mask adj (fun x y => d x y v) u v)]
    simp only [← Finset.sum_add_distrib, hzero, Finset.sum_const_zero]
  have h : (∑ v, (q v + ∑ u, incident adj (fun x y => d x y v) v u)) = 0 := by
    simp only [hcub, Finset.sum_const_zero]
  rwa [Finset.sum_add_distrib, hs, add_zero] at h

private lemma all_constraints {k : Bool} {adj : Fin n → Fin n → Bool} {c : Fin n → Fin n → R}
    {d : Fin n → Fin n → Fin n → R} {q : Fin n → R} {lam : R}
    (hl : ∀ u, adj u u = false) (hs : ∀ u v, adj u v = adj v u)
    (h₃ : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (h₄ : ∀ a b₁ b₂ e, a ≠ e → adj a b₁ = true → adj b₁ e = true →
      adj a b₂ = true → adj b₂ e = true → b₁ = b₂)
    (hf : form k adj c d q = C lam) :
    lam = 0 ∧
    (∀ u v, edge adj u v → c u v = 0) ∧
    (∀ u v w, edge adj u v → w ≠ u → w ≠ v → d u v w = 0) ∧
    (∀ u v, edge adj u v → d u v u + d u v v = 0) ∧
    (∀ v, q v + ∑ u, incident adj (fun a b => d a b v) u v = 0) := by
  have hcub := highThree_vanish hf
  have hoff := off_edge_zero hl hs h₃ h₄ hcub
  have hend := endpoint_zero hcub hoff
  have hq (v : Fin n) : q v + ∑ u, incident adj (fun a b => d a b v) v u = 0 := by
    have h := hcub v v v
    rwa [extract_three_cube] at h
  have hlam : lam = 0 := by
    cases k
    · have h := constant_value hf
      simp only [Bool.false_eq_true, if_false, sum_cubes_zero hq hend, neg_zero] at h
      exact h.symm
    · exact lam_zero_second hf
  refine ⟨hlam, const_coeffs_zero hf, ?_, hend, ?_⟩
  · intro u v w he hwu hwv
    have h := hoff u v w hwu.symm hwv.symm
    rwa [incident_of_edge _ he] at h
  · intro v
    simpa only [incident_comm adj (fun a b => d a b v) v] using hq v


private lemma full_claim (k : Bool) (adj : Fin n → Fin n → Bool) (c : Fin n → Fin n → R)
    (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R)
    (hl : ∀ u, adj u u = false) (hs : ∀ u v, adj u v = adj v u)
    (h₃ : ∀ u v w, adj u v = true → adj v w = true → adj u w = false)
    (h₄ : ∀ a b₁ b₂ e, a ≠ e → adj a b₁ = true → adj b₁ e = true →
      adj a b₂ = true → adj b₂ e = true → b₁ = b₂) :
    (form k adj c d q = C lam →
      lam = 0 ∧
      (∀ u v, edge adj u v → c u v = 0) ∧
      (∀ u v w, edge adj u v → w ≠ u → w ≠ v → d u v w = 0) ∧
      (∀ u v, edge adj u v → d u v u + d u v v = 0) ∧
      (∀ v, q v + ∑ u, incident adj (fun a b => d a b v) u v = 0)) ∧
    ((1 : R) ≠ 0 → form k adj c d q ≠ 1) := by
  refine ⟨all_constraints hl hs h₃ h₄, ?_⟩
  intro h hf
  have he : form k adj c d q = C (1 : R) := by simpa only [C_1] using hf
  exact h (all_constraints hl hs h₃ h₄ he).1

end PEqualNP.Outside.L_lib_7382

theorem PEqualNP.Outside.L_lib_7382 : (∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    (F2 = C lam →
      lam = (0 : R) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R))) ∧
    ((1 : R) ≠ (0 : R) → F2 ≠ (1 : MvPolynomial (Fin n) R))) ∧
(∀ (R : Type) [CommRing R] (n : ℕ) (adj : Fin n → Fin n → Bool),
  (∀ u : Fin n, adj u u = false) →
  (∀ u v : Fin n, adj u v = adj v u) →
  (∀ u v w : Fin n, adj u v = true → adj v w = true → adj u w = false) →
  (∀ a b1 b2 c0 : Fin n, a ≠ c0 → adj a b1 = true → adj b1 c0 = true →
    adj a b2 = true → adj b2 c0 = true → b1 = b2) →
  ∀ (c : Fin n → Fin n → R) (d : Fin n → Fin n → Fin n → R) (q : Fin n → R) (lam : R),
    let X (v : Fin n) : MvPolynomial (Fin n) R := MvPolynomial.X v
    let C (r : R) : MvPolynomial (Fin n) R := MvPolynomial.C r
    let F1 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - (1 : MvPolynomial (Fin n) R)))
    let F2 : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
        (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
          if u.val < v.val ∧ adj u v = true then
            (C (c u v) +
              (Finset.univ : Finset (Fin n)).sum (fun w : Fin n => C (d u v w) * X w)) *
            (X u ^ (2 : ℕ) + X u * X v + X v ^ (2 : ℕ) - (1 : MvPolynomial (Fin n) R))
          else (0 : MvPolynomial (Fin n) R))) +
      (Finset.univ : Finset (Fin n)).sum (fun v : Fin n =>
        C (q v) * (X v ^ (3 : ℕ) - X v))
    ((F1 = C lam →
      lam = (0 : R) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
      (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) ∧
      (∀ v : Fin n, q v +
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          if u.val < v.val ∧ adj u v = true then d u v v
          else if v.val < u.val ∧ adj v u = true then d v u v
          else (0 : R)) = (0 : R))) ∧
     ((1 : R) ≠ (0 : R) → F1 ≠ (1 : MvPolynomial (Fin n) R))) ∧
    ((F2 = C lam →
      lam = (0 : R) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → c u v = (0 : R)) ∧
      (∀ u v w : Fin n, u.val < v.val → adj u v = true → w ≠ u → w ≠ v → d u v w = (0 : R)) ∧
      (∀ u v : Fin n, u.val < v.val → adj u v = true → d u v u + d u v v = (0 : R)) ∧
      (∀ v : Fin n, q v +
        (Finset.univ : Finset (Fin n)).sum (fun u : Fin n =>
          if u.val < v.val ∧ adj u v = true then d u v v
          else if v.val < u.val ∧ adj v u = true then d v u v
          else (0 : R)) = (0 : R))) ∧
     ((1 : R) ≠ (0 : R) → F2 ≠ (1 : MvPolynomial (Fin n) R)))) := by
  constructor
  · intro R _ n adj _ _ c d q lam
    constructor
    · intro hf
      change PEqualNP.Outside.L_lib_7382.form true adj c d q = MvPolynomial.C lam at hf
      exact ⟨PEqualNP.Outside.L_lib_7382.lam_zero_second hf,
        fun u v h ha => PEqualNP.Outside.L_lib_7382.const_coeffs_zero hf u v ⟨h,ha⟩⟩
    · intro h hf
      change PEqualNP.Outside.L_lib_7382.form true adj c d q = 1 at hf
      have he : PEqualNP.Outside.L_lib_7382.form true adj c d q = MvPolynomial.C (1 : R) := by
        simpa only [MvPolynomial.C_1] using hf
      exact h (PEqualNP.Outside.L_lib_7382.lam_zero_second he)
  · intro R _ n adj hl hs h₃ h₄ c d q lam
    constructor
    · have claim := PEqualNP.Outside.L_lib_7382.full_claim false adj c d q lam hl hs h₃ h₄
      constructor
      · intro hf
        have he : PEqualNP.Outside.L_lib_7382.form false adj c d q = MvPolynomial.C lam := by
          simp only [PEqualNP.Outside.L_lib_7382.form, Bool.false_eq_true, if_false, sub_zero]
          exact hf
        obtain ⟨hlam, hc, hd, hend, hq⟩ := claim.1 he
        refine ⟨hlam, (fun u v h ha => hc u v ⟨h,ha⟩),
          (fun u v w h ha => hd u v w ⟨h,ha⟩), (fun u v h ha => hend u v ⟨h,ha⟩), ?_⟩
        intro v
        have hv := hq v
        simp only [PEqualNP.Outside.L_lib_7382.incident_eq] at hv
        exact hv
      · intro hn hf
        apply claim.2 hn
        simp only [PEqualNP.Outside.L_lib_7382.form, Bool.false_eq_true, if_false, sub_zero]
        exact hf
    · have claim := PEqualNP.Outside.L_lib_7382.full_claim true adj c d q lam hl hs h₃ h₄
      constructor
      · intro hf
        obtain ⟨hlam, hc, hd, hend, hq⟩ := claim.1 hf
        refine ⟨hlam, (fun u v h ha => hc u v ⟨h,ha⟩),
          (fun u v w h ha => hd u v w ⟨h,ha⟩), (fun u v h ha => hend u v ⟨h,ha⟩), ?_⟩
        intro v
        have hv := hq v
        simp only [PEqualNP.Outside.L_lib_7382.incident_eq] at hv
        exact hv
      · exact claim.2
