import PEqualNP.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace PEqualNP.Outside.L_lib_2172_aux

section Mesh

private abbrev D (s b l : ℕ) : ℕ := s * (b + l) + b
private abbrev V (s b l : ℕ) : Type := Fin (D s b l + 1) × Fin (D s b l + 1)

private def site (s b l : ℕ) (u : V s b l) : Prop :=
  u.1.val % (b + l) ≤ b ∨ u.2.val % (b + l) ≤ b

private instance instDecidableSite (s b l : ℕ) (u : V s b l) : Decidable (site s b l u) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def adj (s b l : ℕ) (u v : V s b l) : Prop :=
  site s b l u ∧ site s b l v ∧ Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

private lemma adj_symm {s b l : ℕ} {u v : V s b l} (h : adj s b l u v) : adj s b l v u :=
  ⟨h.2.1, h.1, by rw [Nat.dist_comm, Nat.dist_comm v.2.val]; exact h.2.2⟩

private def legal (s b l : ℕ) (f : V s b l → Fin 3) : Prop :=
  ∀ u v, adj s b l u v → f u ≠ f v

private def lift (s b l : ℕ) (h : V s b l → ℤ) : Prop :=
  ∀ u v, adj s b l u v → |h u - h v| = 1

private def step {s b l : ℕ} (f : V s b l → Fin 3) (u v : V s b l) : ℤ :=
  if ((f u).val + 1) % 3 = (f v).val then 1 else -1

private lemma step_symm {s b l : ℕ} {f : V s b l → Fin 3} (hf : legal s b l f)
    {u v : V s b l} (h : adj s b l u v) :
    step f v u = - step f u v := by
  have hne := hf u v h
  unfold step
  have hu := (f u).isLt
  have hv := (f v).isLt
  have hval : (f u).val ≠ (f v).val := fun e => hne (Fin.ext e)
  interval_cases h1 : (f u).val <;> interval_cases h2 : (f v).val <;> simp_all

private lemma step_mod3 {s b l : ℕ} {f : V s b l → Fin 3} (hf : legal s b l f)
    {u v : V s b l} (h : adj s b l u v) :
    (((f u).val : ℤ) + step f u v - ((f v).val : ℤ)) % 3 = 0 := by
  have hne := hf u v h
  unfold step
  have hu := (f u).isLt
  have hv := (f v).isLt
  have hval : (f u).val ≠ (f v).val := fun e => hne (Fin.ext e)
  interval_cases h1 : (f u).val <;> interval_cases h2 : (f v).val <;> simp_all

private lemma step_abs_one {s b l : ℕ} (f : V s b l → Fin 3) (u v : V s b l) :
    |step f u v| = 1 := by
  unfold step
  split_ifs <;> norm_num

private lemma step_le_one {s b l : ℕ} (f : V s b l → Fin 3) (u v : V s b l) :
    step f u v ≤ 1 := by
  unfold step
  split_ifs <;> norm_num

private lemma natDist_eq_zero {a b : ℕ} (h : Nat.dist a b = 0) : a = b := by
  unfold Nat.dist at h; omega

private lemma natDist_tri (a b c : ℕ) : Nat.dist a c ≤ Nat.dist a b + Nat.dist b c := by
  unfold Nat.dist; omega

private lemma adj_parity {s b l : ℕ} {u v : V s b l} (h : adj s b l u v) :
    ((u.1.val + u.2.val : ℕ) : ℤ) % 2 ≠ ((v.1.val + v.2.val : ℕ) : ℤ) % 2 := by
  have hd := h.2.2
  have h1 : Nat.dist u.1.val v.1.val = 1 ∧ Nat.dist u.2.val v.2.val = 0 ∨
            Nat.dist u.1.val v.1.val = 0 ∧ Nat.dist u.2.val v.2.val = 1 := by omega
  rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hy' : u.2.val = v.2.val := natDist_eq_zero hy
    have hx' : u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
      unfold Nat.dist at hx; omega
    omega
  · have hx' : u.1.val = v.1.val := natDist_eq_zero hx
    have hy' : u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val := by
      unfold Nat.dist at hy; omega
    omega

private lemma square_sum_zero {s b l : ℕ} {f : V s b l → Fin 3} (hf : legal s b l f)
    {u00 u10 u11 u01 : V s b l}
    (h1 : adj s b l u00 u10) (h2 : adj s b l u10 u11)
    (h3 : adj s b l u11 u01) (h4 : adj s b l u01 u00) :
    step f u00 u10 + step f u10 u11 + step f u11 u01 + step f u01 u00 = 0 := by
  have m1 := step_mod3 hf h1
  have m2 := step_mod3 hf h2
  have m3 := step_mod3 hf h3
  have m4 := step_mod3 hf h4
  unfold step at m1 m2 m3 m4 ⊢
  split_ifs at m1 m2 m3 m4 ⊢ <;> omega

private inductive Walk {s b l : ℕ} : V s b l → V s b l → ℕ → Type
  | nil (u : V s b l) : Walk u u 0
  | cons {u v w : V s b l} {n : ℕ} : adj s b l u v → Walk v w n → Walk u w (n + 1)

private def walkSum {s b l : ℕ} (f : V s b l → Fin 3) : {u v : V s b l} → {n : ℕ} → Walk u v n → ℤ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons (u := u) (v := v) _ rest => step f u v + walkSum f rest

private def walkCast {s b l : ℕ} {u v : V s b l} {m n : ℕ} (h : m = n) (w : Walk u v m) :
    Walk u v n := h ▸ w

private lemma walkSum_cast {s b l : ℕ} (f : V s b l → Fin 3) {u v : V s b l} {m n : ℕ}
    (h : m = n) (w : Walk u v m) : walkSum f (walkCast h w) = walkSum f w := by
  subst h; rfl

private def walkAppend {s b l : ℕ} : {u v w : V s b l} → {m n : ℕ} →
    Walk u v m → Walk v w n → Walk u w (m + n)
  | _, _, _, _, n, .nil _, q => walkCast (Nat.zero_add n).symm q
  | _, _, _, _, n, .cons (n := m) h p, q => walkCast (Nat.succ_add m n).symm (.cons h (walkAppend p q))

private lemma walkSum_append {s b l : ℕ} (f : V s b l → Fin 3) :
    ∀ {u v w : V s b l} {m n : ℕ} (p : Walk u v m) (q : Walk v w n),
      walkSum f (walkAppend p q) = walkSum f p + walkSum f q
  | _, _, _, _, _, .nil _, q => by
    unfold walkAppend
    rw [walkSum_cast]
    simp [walkSum]
  | _, _, _, _, _, .cons h p, q => by
    have ih := walkSum_append f p q
    unfold walkAppend
    rw [walkSum_cast]
    simp only [walkSum, ih]
    ring

private lemma walkSum_le_len {s b l : ℕ} (f : V s b l → Fin 3) :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n), walkSum f p ≤ (n : ℤ)
  | _, _, _, .nil _ => by simp [walkSum]
  | _, _, _, .cons (u := u) (v := v) _ p => by
    have ih := walkSum_le_len f p
    have hs := step_le_one f u v
    simp only [walkSum, Nat.cast_add, Nat.cast_one]
    linarith

private lemma walkSum_mod3 {s b l : ℕ} {f : V s b l → Fin 3} (hf : legal s b l f) :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n),
      (((f u).val : ℤ) + walkSum f p - ((f v).val : ℤ)) % 3 = 0
  | _, _, _, .nil _ => by simp [walkSum]
  | _, _, _, .cons (u := u) (v := v) h p => by
    have hm := step_mod3 hf h
    have ih := walkSum_mod3 hf p
    simp only [walkSum]
    omega

private lemma walk_parity {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ}, Walk u v n →
      (((u.1.val + u.2.val : ℕ) : ℤ) + (n : ℤ) - ((v.1.val + v.2.val : ℕ) : ℤ)) % 2 = 0
  | _, _, _, .nil _ => by simp
  | _, _, _, .cons h p => by
    have hp := adj_parity h
    have ih := walk_parity p
    omega

private lemma walkSum_parity {s b l : ℕ} (f : V s b l → Fin 3) :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n),
      (walkSum f p - (n : ℤ)) % 2 = 0
  | _, _, _, .nil _ => by simp [walkSum]
  | _, _, _, .cons (u := u) (v := v) _ p => by
    have ih := walkSum_parity f p
    have hs : step f u v = 1 ∨ step f u v = -1 := by
      unfold step; split_ifs <;> simp
    simp only [walkSum, Nat.cast_add, Nat.cast_one]
    rcases hs with h1 | h1 <;> omega

private lemma lift_walk_bound {s b l : ℕ} {h : V s b l → ℤ} (hh : lift s b l h) :
    ∀ {u v : V s b l} {n : ℕ}, Walk u v n → |h v - h u| ≤ (n : ℤ)
  | _, _, _, .nil _ => by simp
  | u, w, _, .cons (v := v) hadj p => by
    have h1 := hh u v hadj
    have ih := lift_walk_bound hh p
    have htri : |h w - h u| ≤ |h w - h v| + |h v - h u| := by
      rw [show h w - h u = (h w - h v) + (h v - h u) by ring]
      exact abs_add_le _ _
    have hsym : |h v - h u| = 1 := by rw [← abs_neg, neg_sub]; exact h1
    push_cast
    linarith

private lemma lift_walk_parity {s b l : ℕ} {h : V s b l → ℤ} (hh : lift s b l h) :
    ∀ {u v : V s b l} {n : ℕ}, Walk u v n → (h v - h u - (n : ℤ)) % 2 = 0
  | _, _, _, .nil _ => by simp
  | _, _, _, .cons (u := u) (v := v) hadj p => by
    have h1 := hh u v hadj
    have ih := lift_walk_parity hh p
    have hpm : h v - h u = 1 ∨ h v - h u = -1 := by
      rcases eq_or_eq_neg_of_abs_eq h1 with e | e <;> [right; left] <;> omega
    push_cast
    rcases hpm with e | e <;> omega

private def walkVerts {s b l : ℕ} : {u v : V s b l} → {n : ℕ} → Walk u v n → List (V s b l)
  | u, _, _, .nil _ => [u]
  | u, _, _, .cons _ p => u :: walkVerts p

private lemma walk_potential_zero {s b l : ℕ} {f : V s b l → Fin 3} (H : V s b l → ℤ) :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n),
      (∀ x y, x ∈ walkVerts p → y ∈ walkVerts p → adj s b l x y → step f x y = H y - H x) →
      walkSum f p = H v - H u
  | _, _, _, .nil _ => fun _ => by simp [walkSum]
  | _, _, _, .cons (u := u) (v := v) hadj p => fun hH => by
    have hu : u ∈ walkVerts (Walk.cons hadj p) := List.mem_cons_self
    have hv : v ∈ walkVerts (Walk.cons hadj p) := by
      cases p with
      | nil _ => exact List.mem_cons_of_mem _ List.mem_cons_self
      | cons _ _ => exact List.mem_cons_of_mem _ List.mem_cons_self
    have hstep := hH u v hu hv hadj
    have ih := walk_potential_zero H p (fun x y hx hy hxy =>
      hH x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy) hxy)
    simp only [walkSum, hstep, ih]
    ring

private lemma walk_dx_sum {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n),
      (∀ z ∈ walkVerts p, z.1.val ≤ v.1.val ∨ True) → True := fun _ _ => trivial

private def walkXLen {s b l : ℕ} : {u v : V s b l} → {n : ℕ} → Walk u v n → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons (u := u) (v := v) _ p => Nat.dist u.1.val v.1.val + walkXLen p

private def walkYLen {s b l : ℕ} : {u v : V s b l} → {n : ℕ} → Walk u v n → ℕ
  | _, _, _, .nil _ => 0
  | _, _, _, .cons (u := u) (v := v) _ p => Nat.dist u.2.val v.2.val + walkYLen p

private lemma walk_xlen_add_ylen {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n), walkXLen p + walkYLen p = n
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons hadj p => by
    have ih := walk_xlen_add_ylen p
    have hd := hadj.2.2
    simp only [walkXLen, walkYLen]
    omega

private lemma walkXLen_ge_dist {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n), Nat.dist u.1.val v.1.val ≤ walkXLen p
  | _, _, _, .nil _ => by simp [walkXLen]
  | u, w, _, .cons (v := v) _ p => by
    have ih := walkXLen_ge_dist p
    have htri := natDist_tri u.1.val v.1.val w.1.val
    simp only [walkXLen]
    omega

private lemma walkYLen_ge_dist {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n), Nat.dist u.2.val v.2.val ≤ walkYLen p
  | _, _, _, .nil _ => by simp [walkYLen]
  | u, w, _, .cons (v := v) _ p => by
    have ih := walkYLen_ge_dist p
    have htri := natDist_tri u.2.val v.2.val w.2.val
    simp only [walkYLen]
    omega

private lemma walkXLen_cast {s b l : ℕ} {u v : V s b l} {m n : ℕ} (h : m = n) (w : Walk u v m) :
    walkXLen (walkCast h w) = walkXLen w := by subst h; rfl

private lemma walkYLen_cast {s b l : ℕ} {u v : V s b l} {m n : ℕ} (h : m = n) (w : Walk u v m) :
    walkYLen (walkCast h w) = walkYLen w := by subst h; rfl

private lemma walkXLen_append {s b l : ℕ} :
    ∀ {u v w : V s b l} {m n : ℕ} (p : Walk u v m) (q : Walk v w n),
      walkXLen (walkAppend p q) = walkXLen p + walkXLen q
  | _, _, _, _, _, .nil _, q => by unfold walkAppend; rw [walkXLen_cast]; simp [walkXLen]
  | _, _, _, _, _, .cons _ p, q => by
    unfold walkAppend; rw [walkXLen_cast]; simp only [walkXLen, walkXLen_append p q]; omega

private lemma walkYLen_append {s b l : ℕ} :
    ∀ {u v w : V s b l} {m n : ℕ} (p : Walk u v m) (q : Walk v w n),
      walkYLen (walkAppend p q) = walkYLen p + walkYLen q
  | _, _, _, _, _, .nil _, q => by unfold walkAppend; rw [walkYLen_cast]; simp [walkYLen]
  | _, _, _, _, _, .cons _ p, q => by
    unfold walkAppend; rw [walkYLen_cast]; simp only [walkYLen, walkYLen_append p q]; omega

private lemma walk_split_at_mem {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n) (z : V s b l),
      z ∈ walkVerts p →
      ∃ (m1 m2 : ℕ) (p1 : Walk u z m1) (p2 : Walk z v m2),
        walkXLen p1 + walkXLen p2 = walkXLen p ∧
        walkYLen p1 + walkYLen p2 = walkYLen p ∧
        ∀ x ∈ walkVerts p, x ∈ walkVerts p1 ∨ x ∈ walkVerts p2
  | u, _, _, .nil _, z, hz => by
    simp only [walkVerts, List.mem_singleton] at hz
    subst hz
    exact ⟨0, 0, .nil _, .nil _, rfl, rfl, fun x hx => Or.inl hx⟩
  | u, _, _, .cons (v := v) hadj p, z, hz => by
    simp only [walkVerts, List.mem_cons] at hz
    rcases hz with rfl | hmem
    · exact ⟨0, _, .nil _, .cons hadj p, by simp [walkXLen], by simp [walkYLen], fun x hx => Or.inr hx⟩
    · obtain ⟨m1, m2, p1, p2, hx, hy, hverts⟩ := walk_split_at_mem p z hmem
      refine ⟨m1 + 1, m2, .cons hadj p1, p2, ?_, ?_, ?_⟩
      · simp only [walkXLen]; omega
      · simp only [walkYLen]; omega
      · intro x hxm
        simp only [walkVerts, List.mem_cons] at hxm ⊢
        rcases hxm with rfl | hxm
        · exact Or.inl (Or.inl rfl)
        · rcases hverts x hxm with h1 | h2
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h2

private lemma walkVerts_cast {s b l : ℕ} {u v : V s b l} {m n : ℕ} (h : m = n) (w : Walk u v m) :
    walkVerts (walkCast h w) = walkVerts w := by subst h; rfl

private lemma mem_walkVerts_append {s b l : ℕ} :
    ∀ {u v w : V s b l} {m n : ℕ} (p : Walk u v m) (q : Walk v w n) (x : V s b l),
      x ∈ walkVerts p ∨ x ∈ walkVerts q → x ∈ walkVerts (walkAppend p q)
  | _, _, _, _, _, .nil _, q, x, h => by
    unfold walkAppend; rw [walkVerts_cast]
    rcases h with h1 | h2
    · simp only [walkVerts, List.mem_singleton] at h1
      subst h1
      cases q <;> simp [walkVerts]
    · exact h2
  | _, _, _, _, _, .cons _ p, q, x, h => by
    unfold walkAppend; rw [walkVerts_cast]
    simp only [walkVerts, List.mem_cons] at h ⊢
    rcases h with (rfl | h1) | h2
    · exact Or.inl rfl
    · exact Or.inr (mem_walkVerts_append p q x (Or.inl h1))
    · exact Or.inr (mem_walkVerts_append p q x (Or.inr h2))

private lemma closed_walk_xlen_ge {s b l : ℕ} {u : V s b l} {n : ℕ} (p : Walk u u n)
    {a c : V s b l} (ha : a ∈ walkVerts p) (hc : c ∈ walkVerts p) :
    2 * Nat.dist a.1.val c.1.val ≤ walkXLen p := by
  obtain ⟨m1, m2, p1, p2, hx1, _, hverts⟩ := walk_split_at_mem p a ha
  let p' := walkAppend p2 p1
  have hc' : c ∈ walkVerts p' := mem_walkVerts_append p2 p1 c ((hverts c hc).symm)
  obtain ⟨k1, k2, q1, q2, hx2, _, _⟩ := walk_split_at_mem p' c hc'
  have d1 := walkXLen_ge_dist q1
  have d2 := walkXLen_ge_dist q2
  have hcomm : Nat.dist c.1.val a.1.val = Nat.dist a.1.val c.1.val := Nat.dist_comm _ _
  have hxp' : walkXLen p' = walkXLen p := by
    simp only [p', walkXLen_append]; omega
  omega

private lemma closed_walk_ylen_ge {s b l : ℕ} {u : V s b l} {n : ℕ} (p : Walk u u n)
    {a c : V s b l} (ha : a ∈ walkVerts p) (hc : c ∈ walkVerts p) :
    2 * Nat.dist a.2.val c.2.val ≤ walkYLen p := by
  obtain ⟨m1, m2, p1, p2, _, hy1, hverts⟩ := walk_split_at_mem p a ha
  let p' := walkAppend p2 p1
  have hc' : c ∈ walkVerts p' := mem_walkVerts_append p2 p1 c ((hverts c hc).symm)
  obtain ⟨k1, k2, q1, q2, _, hy2, _⟩ := walk_split_at_mem p' c hc'
  have d1 := walkYLen_ge_dist q1
  have d2 := walkYLen_ge_dist q2
  have hcomm : Nat.dist c.2.val a.2.val = Nat.dist a.2.val c.2.val := Nat.dist_comm _ _
  have hyp' : walkYLen p' = walkYLen p := by
    simp only [p', walkYLen_append]; omega
  omega

private lemma solid_between {b l : ℕ} (hb : 0 < b) (hl : 2 ≤ l) {x1 x2 t : ℕ}
    (h1 : x1 % (b + l) ≤ b) (h2 : x2 % (b + l) ≤ b)
    (hdist : Nat.dist x1 x2 < l)
    (ht : (x1 ≤ t ∧ t ≤ x2) ∨ (x2 ≤ t ∧ t ≤ x1)) :
    t % (b + l) ≤ b := by
  have hbl : 0 < b + l := by omega
  have hcase : ∀ a c : ℕ, a % (b + l) ≤ b → c % (b + l) ≤ b → a ≤ t → t ≤ c → c - a < l →
      t % (b + l) ≤ b := by
    intro a c ha hc hat htc hca
    by_contra hgt
    push Not at hgt
    have hqa : a / (b + l) ≤ t / (b + l) := Nat.div_le_div_right hat
    have hqc : t / (b + l) ≤ c / (b + l) := Nat.div_le_div_right htc
    have hdivt := Nat.div_add_mod t (b + l)
    have hdiva := Nat.div_add_mod a (b + l)
    have hdivc := Nat.div_add_mod c (b + l)
    have hqa_eq : a / (b + l) = t / (b + l) ∨ a / (b + l) + 1 ≤ t / (b + l) := by omega
    have hqc_eq : t / (b + l) = c / (b + l) ∨ t / (b + l) + 1 ≤ c / (b + l) := by omega
    rcases hqc_eq with hceq | hclt
    · rw [← hceq] at hdivc; omega
    · have h1 : (b + l) * (t / (b + l) + 1) ≤ (b + l) * (c / (b + l)) :=
        Nat.mul_le_mul_left (b + l) hclt
      have h2 : (b + l) * (t / (b + l) + 1) = (b + l) * (t / (b + l)) + (b + l) := by ring
      rcases hqa_eq with haeq | halt
      · rw [haeq] at hdiva; omega
      · have h3 : (b + l) * (a / (b + l) + 1) ≤ (b + l) * (t / (b + l)) :=
          Nat.mul_le_mul_left (b + l) halt
        have h4 : (b + l) * (a / (b + l) + 1) = (b + l) * (a / (b + l)) + (b + l) := by ring
        omega
  rcases ht with ⟨h1t, ht2⟩ | ⟨h2t, ht1⟩
  · exact hcase x1 x2 h1 h2 h1t ht2 (by unfold Nat.dist at hdist; omega)
  · exact hcase x2 x1 h2 h1 h2t ht1 (by unfold Nat.dist at hdist; omega)

private def horizPath {s b l : ℕ} (f : V s b l → Fin 3) (x0 : ℕ) (x y : Fin (D s b l + 1)) : ℤ :=
  if h : x0 ≤ x.val then
    ∑ i ∈ Finset.Ico x0 x.val,
      if hi : i + 1 ≤ D s b l then
        step f (⟨i, by omega⟩, y) (⟨i + 1, by omega⟩, y)
      else 0
  else
    -(∑ i ∈ Finset.Ico x.val x0,
      if hi : i + 1 ≤ D s b l then
        step f (⟨i, by omega⟩, y) (⟨i + 1, by omega⟩, y)
      else 0)

private def vertPath {s b l : ℕ} (f : V s b l → Fin 3) (x0 : Fin (D s b l + 1))
    (y : Fin (D s b l + 1)) : ℤ :=
  ∑ j ∈ Finset.range y.val,
    if hj : j + 1 ≤ D s b l then
      step f (x0, ⟨j, by omega⟩) (x0, ⟨j + 1, by omega⟩)
    else 0

private lemma horizPath_step_right {s b l : ℕ} (f : V s b l → Fin 3) (x0 : ℕ)
    (x : ℕ) (hx : x + 1 ≤ D s b l) (y : Fin (D s b l + 1)) :
    horizPath f x0 ⟨x + 1, by omega⟩ y - horizPath f x0 ⟨x, by omega⟩ y =
      step f (⟨x, by omega⟩, y) (⟨x + 1, by omega⟩, y) := by
  unfold horizPath
  by_cases h1 : x0 ≤ x
  · have h2 : x0 ≤ x + 1 := by omega
    rw [dif_pos h2, dif_pos h1, Finset.sum_Ico_succ_top h1]
    simp only [hx, ↓reduceDIte]
    ring
  · by_cases h2 : x0 ≤ x + 1
    · have heq : x0 = x + 1 := by omega
      have hIco : Finset.Ico x (x + 1) = {x} := by ext z; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [dif_pos h2, dif_neg h1, heq, hIco]
      simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_singleton,
                 hx, ↓reduceDIte]
      ring
    · have hlt : x < x0 := by omega
      rw [dif_neg h2, dif_neg h1, Finset.sum_eq_sum_Ico_succ_bot hlt]
      simp only [hx, ↓reduceDIte]
      ring

private lemma vertPath_step_up {s b l : ℕ} (f : V s b l → Fin 3) (x0 : Fin (D s b l + 1))
    (y : ℕ) (hy : y + 1 ≤ D s b l) :
    vertPath f x0 ⟨y + 1, by omega⟩ - vertPath f x0 ⟨y, by omega⟩ =
      step f (x0, ⟨y, by omega⟩) (x0, ⟨y + 1, by omega⟩) := by
  unfold vertPath
  rw [Finset.sum_range_succ]
  simp only [hy, ↓reduceDIte]
  ring

private lemma horizPath_step_up {s b l : ℕ} {f : V s b l → Fin 3} (hf : legal s b l f)
    (x0 : Fin (D s b l + 1)) (x : Fin (D s b l + 1)) (y : ℕ) (hy : y + 1 ≤ D s b l)
    (hstrip : ∀ t : ℕ, (x0.val ≤ t ∧ t ≤ x.val) ∨ (x.val ≤ t ∧ t ≤ x0.val) →
      ∀ ht : t ≤ D s b l,
        site s b l (⟨t, by omega⟩, ⟨y, by omega⟩) ∧
        site s b l (⟨t, by omega⟩, ⟨y + 1, by omega⟩)) :
    (vertPath f x0 ⟨y + 1, by omega⟩ + horizPath f x0.val x ⟨y + 1, by omega⟩) -
    (vertPath f x0 ⟨y, by omega⟩ + horizPath f x0.val x ⟨y, by omega⟩) =
      step f (x, ⟨y, by omega⟩) (x, ⟨y + 1, by omega⟩) := by
  have hsq : ∀ (t : ℕ) (ht : t + 1 ≤ D s b l),
      ((x0.val ≤ t ∧ t + 1 ≤ x.val) ∨ (x.val ≤ t ∧ t + 1 ≤ x0.val)) →
      step f (⟨t, by omega⟩, ⟨y + 1, by omega⟩) (⟨t + 1, by omega⟩, ⟨y + 1, by omega⟩) -
      step f (⟨t, by omega⟩, ⟨y, by omega⟩) (⟨t + 1, by omega⟩, ⟨y, by omega⟩) =
      step f (⟨t + 1, by omega⟩, ⟨y, by omega⟩) (⟨t + 1, by omega⟩, ⟨y + 1, by omega⟩) -
      step f (⟨t, by omega⟩, ⟨y, by omega⟩) (⟨t, by omega⟩, ⟨y + 1, by omega⟩) := by
    intro t ht hrange
    have hs1 := hstrip t (by omega) (by omega)
    have hs2 := hstrip (t + 1) (by omega) ht
    have ha1 : adj s b l (⟨t, by omega⟩, ⟨y, by omega⟩) (⟨t + 1, by omega⟩, ⟨y, by omega⟩) :=
      ⟨hs1.1, hs2.1, by simp [Nat.dist]⟩
    have ha2 : adj s b l (⟨t + 1, by omega⟩, ⟨y, by omega⟩) (⟨t + 1, by omega⟩, ⟨y + 1, by omega⟩) :=
      ⟨hs2.1, hs2.2, by simp [Nat.dist]⟩
    have ha3 : adj s b l (⟨t + 1, by omega⟩, ⟨y + 1, by omega⟩) (⟨t, by omega⟩, ⟨y + 1, by omega⟩) :=
      ⟨hs2.2, hs1.2, by simp [Nat.dist]⟩
    have ha4 : adj s b l (⟨t, by omega⟩, ⟨y + 1, by omega⟩) (⟨t, by omega⟩, ⟨y, by omega⟩) :=
      ⟨hs1.2, hs1.1, by simp [Nat.dist]⟩
    have h0 := square_sum_zero hf ha1 ha2 ha3 ha4
    have hsym3 := step_symm hf ha3
    have hsym4 := step_symm hf ha4
    linarith
  have hvp := vertPath_step_up f x0 y hy
  unfold horizPath
  by_cases hle : x0.val ≤ x.val
  · rw [dif_pos hle, dif_pos hle]
    have htele :
        ∀ (xv : ℕ) (hxv : xv ≤ D s b l) (hle' : x0.val ≤ xv),
        (∀ t : ℕ, x0.val ≤ t ∧ t ≤ xv → ∀ ht : t ≤ D s b l,
          site s b l (⟨t, by omega⟩, ⟨y, by omega⟩) ∧
          site s b l (⟨t, by omega⟩, ⟨y + 1, by omega⟩)) →
        (∑ i ∈ Finset.Ico x0.val xv,
          if hi : i + 1 ≤ D s b l then
            step f (⟨i, by omega⟩, ⟨y + 1, by omega⟩) (⟨i + 1, by omega⟩, ⟨y + 1, by omega⟩)
          else 0) -
        (∑ i ∈ Finset.Ico x0.val xv,
          if hi : i + 1 ≤ D s b l then
            step f (⟨i, by omega⟩, ⟨y, by omega⟩) (⟨i + 1, by omega⟩, ⟨y, by omega⟩)
          else 0) =
        step f (⟨xv, by omega⟩, ⟨y, by omega⟩) (⟨xv, by omega⟩, ⟨y + 1, by omega⟩) -
        step f (x0, ⟨y, by omega⟩) (x0, ⟨y + 1, by omega⟩) := by
      intro xv hxv hle'
      induction xv, hle' using Nat.le_induction with
      | base =>
        intro _
        simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
      | succ m hm ih =>
        intro hst
        have hs1 := hst m ⟨hm, Nat.le_succ m⟩ (by omega)
        have hs2 := hst (m + 1) ⟨by omega, le_rfl⟩ hxv
        have ha1 : adj s b l (⟨m, by omega⟩, ⟨y, by omega⟩) (⟨m + 1, by omega⟩, ⟨y, by omega⟩) :=
          ⟨hs1.1, hs2.1, by simp only [Nat.dist]; omega⟩
        have ha2 : adj s b l (⟨m + 1, by omega⟩, ⟨y, by omega⟩) (⟨m + 1, by omega⟩, ⟨y + 1, by omega⟩) :=
          ⟨hs2.1, hs2.2, by simp only [Nat.dist]; omega⟩
        have ha3 : adj s b l (⟨m + 1, by omega⟩, ⟨y + 1, by omega⟩) (⟨m, by omega⟩, ⟨y + 1, by omega⟩) :=
          ⟨hs2.2, hs1.2, by simp only [Nat.dist]; omega⟩
        have ha4 : adj s b l (⟨m, by omega⟩, ⟨y + 1, by omega⟩) (⟨m, by omega⟩, ⟨y, by omega⟩) :=
          ⟨hs1.2, hs1.1, by simp only [Nat.dist]; omega⟩
        have h0 := square_sum_zero hf ha1 ha2 ha3 ha4
        have hsym3 := step_symm hf ha3
        have hsym4 := step_symm hf ha4
        have ih' := ih (by omega) (fun t ht => hst t ⟨ht.1, ht.2.trans (Nat.le_succ m)⟩)
        rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
        simp only [hxv, ↓reduceDIte]
        linarith
    have htele' := htele x.val (by omega) hle (fun t ht => hstrip t (Or.inl ht))
    have hfin : (⟨x.val, by omega⟩ : Fin (D s b l + 1)) = x := Fin.eta x x.isLt
    rw [hfin] at htele'
    linarith
  · have hlt : x.val ≤ x0.val := by omega
    rw [dif_neg hle, dif_neg hle]
    have htele :
        ∀ (x0v : ℕ) (hx0v : x0v ≤ D s b l) (hlt' : x.val ≤ x0v),
        (∀ t : ℕ, x.val ≤ t ∧ t ≤ x0v → ∀ ht : t ≤ D s b l,
          site s b l (⟨t, by omega⟩, ⟨y, by omega⟩) ∧
          site s b l (⟨t, by omega⟩, ⟨y + 1, by omega⟩)) →
        (∑ i ∈ Finset.Ico x.val x0v,
          if hi : i + 1 ≤ D s b l then
            step f (⟨i, by omega⟩, ⟨y + 1, by omega⟩) (⟨i + 1, by omega⟩, ⟨y + 1, by omega⟩)
          else 0) -
        (∑ i ∈ Finset.Ico x.val x0v,
          if hi : i + 1 ≤ D s b l then
            step f (⟨i, by omega⟩, ⟨y, by omega⟩) (⟨i + 1, by omega⟩, ⟨y, by omega⟩)
          else 0) =
        step f (⟨x0v, by omega⟩, ⟨y, by omega⟩) (⟨x0v, by omega⟩, ⟨y + 1, by omega⟩) -
        step f (x, ⟨y, by omega⟩) (x, ⟨y + 1, by omega⟩) := by
      intro x0v hx0v hlt'
      induction x0v, hlt' using Nat.le_induction with
      | base =>
        intro _
        simp only [Finset.Ico_self, Finset.sum_empty, sub_self]
      | succ m hm ih =>
        intro hst
        have hs1 := hst m ⟨hm, Nat.le_succ m⟩ (by omega)
        have hs2 := hst (m + 1) ⟨by omega, le_rfl⟩ hx0v
        have ha1 : adj s b l (⟨m, by omega⟩, ⟨y, by omega⟩) (⟨m + 1, by omega⟩, ⟨y, by omega⟩) :=
          ⟨hs1.1, hs2.1, by simp only [Nat.dist]; omega⟩
        have ha2 : adj s b l (⟨m + 1, by omega⟩, ⟨y, by omega⟩) (⟨m + 1, by omega⟩, ⟨y + 1, by omega⟩) :=
          ⟨hs2.1, hs2.2, by simp only [Nat.dist]; omega⟩
        have ha3 : adj s b l (⟨m + 1, by omega⟩, ⟨y + 1, by omega⟩) (⟨m, by omega⟩, ⟨y + 1, by omega⟩) :=
          ⟨hs2.2, hs1.2, by simp only [Nat.dist]; omega⟩
        have ha4 : adj s b l (⟨m, by omega⟩, ⟨y + 1, by omega⟩) (⟨m, by omega⟩, ⟨y, by omega⟩) :=
          ⟨hs1.2, hs1.1, by simp only [Nat.dist]; omega⟩
        have h0 := square_sum_zero hf ha1 ha2 ha3 ha4
        have hsym3 := step_symm hf ha3
        have hsym4 := step_symm hf ha4
        have ih' := ih (by omega) (fun t ht => hst t ⟨ht.1, ht.2.trans (Nat.le_succ m)⟩)
        rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm]
        simp only [hx0v, ↓reduceDIte]
        linarith
    have htele' := htele x0.val (by omega) hlt (fun t ht => hstrip t (Or.inr ht))
    have hfin : (⟨x0.val, by omega⟩ : Fin (D s b l + 1)) = x0 := Fin.eta x0 x0.isLt
    rw [hfin] at htele'
    linarith

private lemma walkSum_zero_of_xspan_lt {s b l : ℕ} (hb : 0 < b) (hl : 2 ≤ l)
    {f : V s b l → Fin 3} (hf : legal s b l f) {u : V s b l} {n : ℕ} (p : Walk u u n)
    (hspan : ∀ a ∈ walkVerts p, ∀ c ∈ walkVerts p, Nat.dist a.1.val c.1.val < l) :
    walkSum f p = 0 := by
  by_cases hex : ∃ x0 ∈ walkVerts p, x0.1.val % (b + l) ≤ b
  · obtain ⟨x0, hx0mem, hx0sol⟩ := hex
    let H : V s b l → ℤ := fun v => vertPath f x0.1 v.2 + horizPath f x0.1.val v.1 v.2
    suffices hH : ∀ a c, a ∈ walkVerts p → c ∈ walkVerts p → adj s b l a c →
        step f a c = H c - H a by
      have h0 := walk_potential_zero H p hH
      linarith
    intro a c ha hc hadj
    have hd := hadj.2.2
    have hcases : (a.1.val + 1 = c.1.val ∧ a.2 = c.2) ∨
                  (c.1.val + 1 = a.1.val ∧ a.2 = c.2) ∨
                  (a.1 = c.1 ∧ a.2.val + 1 = c.2.val) ∨
                  (a.1 = c.1 ∧ c.2.val + 1 = a.2.val) := by
      have h1 : (Nat.dist a.1.val c.1.val = 1 ∧ Nat.dist a.2.val c.2.val = 0) ∨
                (Nat.dist a.1.val c.1.val = 0 ∧ Nat.dist a.2.val c.2.val = 1) := by omega
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hy' : a.2 = c.2 := Fin.ext (natDist_eq_zero hy)
        unfold Nat.dist at hx
        by_cases hlt : a.1.val < c.1.val
        · exact Or.inl ⟨by omega, hy'⟩
        · exact Or.inr (Or.inl ⟨by omega, hy'⟩)
      · have hx' : a.1 = c.1 := Fin.ext (natDist_eq_zero hx)
        unfold Nat.dist at hy
        by_cases hlt : a.2.val < c.2.val
        · exact Or.inr (Or.inr (Or.inl ⟨hx', by omega⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hx', by omega⟩))
    rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hstep := horizPath_step_right f x0.1.val a.1.val (by omega) a.2
      have hce : c = (⟨a.1.val + 1, by omega⟩, a.2) := Prod.ext (Fin.ext (by simp [hx])) hy.symm
      rw [hce]
      simp only [H]
      linarith
    · have hstep := horizPath_step_right f x0.1.val c.1.val (by omega) c.2
      have hae : a = (⟨c.1.val + 1, by omega⟩, c.2) := Prod.ext (Fin.ext (by simp [hx])) hy
      have hsym := step_symm hf hadj
      rw [hae] at hsym ⊢
      simp only [H]
      linarith
    · have hstrip : ∀ t : ℕ, (x0.1.val ≤ t ∧ t ≤ a.1.val) ∨ (a.1.val ≤ t ∧ t ≤ x0.1.val) →
          ∀ ht : t ≤ D s b l,
            site s b l (⟨t, by omega⟩, ⟨a.2.val, by omega⟩) ∧
            site s b l (⟨t, by omega⟩, ⟨a.2.val + 1, by omega⟩) := by
        intro t ht htd
        by_cases hrow : a.2.val % (b + l) ≤ b ∧ (a.2.val + 1) % (b + l) ≤ b
        · exact ⟨Or.inr hrow.1, Or.inr hrow.2⟩
        · have hasol : a.1.val % (b + l) ≤ b := by
            rcases hadj.1 with ha1 | ha2
            · exact ha1
            · have hc2 : c.2.val = a.2.val + 1 := hy.symm
              rcases hadj.2.1 with hc1 | hc3
              · rw [← hx] at hc1; exact hc1
              · rw [hc2] at hc3; exact absurd ⟨ha2, hc3⟩ hrow
          have htsol := solid_between hb hl hx0sol hasol (hspan x0 hx0mem a ha) ht
          exact ⟨Or.inl htsol, Or.inl htsol⟩
      have hstep := horizPath_step_up hf x0.1 a.1 a.2.val (by omega) hstrip
      have hce : c = (a.1, ⟨a.2.val + 1, by omega⟩) := Prod.ext hx.symm (Fin.ext (by simp [hy]))
      rw [hce]
      simp only [H]
      linarith
    · have hstrip : ∀ t : ℕ, (x0.1.val ≤ t ∧ t ≤ c.1.val) ∨ (c.1.val ≤ t ∧ t ≤ x0.1.val) →
          ∀ ht : t ≤ D s b l,
            site s b l (⟨t, by omega⟩, ⟨c.2.val, by omega⟩) ∧
            site s b l (⟨t, by omega⟩, ⟨c.2.val + 1, by omega⟩) := by
        intro t ht htd
        by_cases hrow : c.2.val % (b + l) ≤ b ∧ (c.2.val + 1) % (b + l) ≤ b
        · exact ⟨Or.inr hrow.1, Or.inr hrow.2⟩
        · have hcsol : c.1.val % (b + l) ≤ b := by
            rcases hadj.2.1 with hc1 | hc2
            · exact hc1
            · have ha2 : a.2.val = c.2.val + 1 := hy.symm
              rcases hadj.1 with ha1 | ha3
              · rw [hx] at ha1; exact ha1
              · rw [ha2] at ha3; exact absurd ⟨hc2, ha3⟩ hrow
          have htsol := solid_between hb hl hx0sol hcsol (hspan x0 hx0mem c hc) ht
          exact ⟨Or.inl htsol, Or.inl htsol⟩
      have hstep := horizPath_step_up hf x0.1 c.1 c.2.val (by omega) hstrip
      have hae : a = (c.1, ⟨c.2.val + 1, by omega⟩) := Prod.ext hx (Fin.ext (by simp [hy]))
      have hsym := step_symm hf hadj
      rw [hae] at hsym ⊢
      simp only [H]
      linarith
  · push Not at hex
    cases p with
    | nil _ => simp [walkSum]
    | cons hadj0 rest =>
      let p' := Walk.cons hadj0 rest
      have hall_y : ∀ a ∈ walkVerts p', a.2.val % (b + l) ≤ b := by
        intro a ha
        have hnotx := hex a ha
        have hmem_site : ∀ {u1 v1 : V s b l} {m : ℕ} (q : Walk u1 v1 m),
            m > 0 → ∀ z ∈ walkVerts q, site s b l z := by
          intro u1 v1 m q hm z hz
          induction q with
          | nil _ => omega
          | cons hq r ih =>
            simp only [walkVerts, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact hq.1
            · cases r with
              | nil _ =>
                simp only [walkVerts, List.mem_singleton] at hz
                subst hz; exact hq.2.1
              | cons _ _ => exact ih (Nat.succ_pos _) hz
        have hsite := hmem_site p' (Nat.succ_pos _) a ha
        rcases hsite with h1 | h2
        · omega
        · exact h2
      let H : V s b l → ℤ := fun v => vertPath f u.1 v.2 + horizPath f u.1.val v.1 v.2
      suffices hH : ∀ a c, a ∈ walkVerts p' → c ∈ walkVerts p' → adj s b l a c →
          step f a c = H c - H a by
        have h0 := walk_potential_zero H p' hH
        linarith
      intro a c ha hc hadj
      have hd := hadj.2.2
      have hcases : (a.1.val + 1 = c.1.val ∧ a.2 = c.2) ∨
                    (c.1.val + 1 = a.1.val ∧ a.2 = c.2) ∨
                    (a.1 = c.1 ∧ a.2.val + 1 = c.2.val) ∨
                    (a.1 = c.1 ∧ c.2.val + 1 = a.2.val) := by
        have h1 : (Nat.dist a.1.val c.1.val = 1 ∧ Nat.dist a.2.val c.2.val = 0) ∨
                  (Nat.dist a.1.val c.1.val = 0 ∧ Nat.dist a.2.val c.2.val = 1) := by omega
        rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have hy' : a.2 = c.2 := Fin.ext (natDist_eq_zero hy)
          unfold Nat.dist at hx
          by_cases hlt : a.1.val < c.1.val
          · exact Or.inl ⟨by omega, hy'⟩
          · exact Or.inr (Or.inl ⟨by omega, hy'⟩)
        · have hx' : a.1 = c.1 := Fin.ext (natDist_eq_zero hx)
          unfold Nat.dist at hy
          by_cases hlt : a.2.val < c.2.val
          · exact Or.inr (Or.inr (Or.inl ⟨hx', by omega⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hx', by omega⟩))
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hstep := horizPath_step_right f u.1.val a.1.val (by omega) a.2
        have hce : c = (⟨a.1.val + 1, by omega⟩, a.2) := Prod.ext (Fin.ext (by simp [hx])) hy.symm
        rw [hce]; simp only [H]; linarith
      · have hstep := horizPath_step_right f u.1.val c.1.val (by omega) c.2
        have hae : a = (⟨c.1.val + 1, by omega⟩, c.2) := Prod.ext (Fin.ext (by simp [hx])) hy
        have hsym := step_symm hf hadj
        rw [hae] at hsym ⊢; simp only [H]; linarith
      · have hay := hall_y a ha
        have hcy := hall_y c hc
        have hcy' : (a.2.val + 1) % (b + l) ≤ b := by rwa [hy]
        have hstep := horizPath_step_up hf u.1 a.1 a.2.val (by omega)
          (fun _ _ _ => ⟨Or.inr hay, Or.inr hcy'⟩)
        have hce : c = (a.1, ⟨a.2.val + 1, by omega⟩) := Prod.ext hx.symm (Fin.ext (by simp [hy]))
        rw [hce]; simp only [H]; linarith
      · have hay := hall_y a ha
        have hcy := hall_y c hc
        have hay' : (c.2.val + 1) % (b + l) ≤ b := by rwa [hy]
        have hstep := horizPath_step_up hf u.1 c.1 c.2.val (by omega)
          (fun _ _ _ => ⟨Or.inr hcy, Or.inr hay'⟩)
        have hae : a = (c.1, ⟨c.2.val + 1, by omega⟩) := Prod.ext hx (Fin.ext (by simp [hy]))
        have hsym := step_symm hf hadj
        rw [hae] at hsym ⊢; simp only [H]; linarith

private def swapV {s b l : ℕ} (u : V s b l) : V s b l := (u.2, u.1)

private lemma adj_swap {s b l : ℕ} {u v : V s b l} (h : adj s b l u v) :
    adj s b l (swapV u) (swapV v) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases h.1 with h1 | h2 <;> [exact Or.inr h1; exact Or.inl h2]
  · rcases h.2.1 with h1 | h2 <;> [exact Or.inr h1; exact Or.inl h2]
  · dsimp only [swapV]; have := h.2.2; omega

private def walkSwap {s b l : ℕ} : {u v : V s b l} → {n : ℕ} →
    Walk u v n → Walk (swapV u) (swapV v) n
  | _, _, _, .nil u => .nil (swapV u)
  | _, _, _, .cons h p => .cons (adj_swap h) (walkSwap p)

private lemma walkSwap_verts {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n),
      walkVerts (walkSwap p) = (walkVerts p).map swapV
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ p => by simp [walkSwap, walkVerts, walkSwap_verts p]

private lemma walkSwap_sum {s b l : ℕ} (f : V s b l → Fin 3) :
    ∀ {u v : V s b l} {n : ℕ} (p : Walk u v n),
      walkSum (fun z => f (swapV z)) (walkSwap p) = walkSum f p
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ p => by
    simp only [walkSwap, walkSum, walkSwap_sum f p]
    rfl

private lemma charged_walk_ge_4l {s b l : ℕ} (hb : 0 < b) (hl : 2 ≤ l)
    {f : V s b l → Fin 3} (hf : legal s b l f) {u : V s b l} {n : ℕ} (p : Walk u u n)
    (hne : walkSum f p ≠ 0) :
    4 * l ≤ n := by
  have hx : ∃ a ∈ walkVerts p, ∃ c ∈ walkVerts p, l ≤ Nat.dist a.1.val c.1.val := by
    by_contra h
    push Not at h
    exact hne (walkSum_zero_of_xspan_lt hb hl hf p h)
  have hy : ∃ a ∈ walkVerts p, ∃ c ∈ walkVerts p, l ≤ Nat.dist a.2.val c.2.val := by
    by_contra h
    push Not at h
    have hf' : legal s b l (fun z => f (swapV z)) := fun x y hxy =>
      hf (swapV x) (swapV y) (adj_swap hxy)
    have hspan' : ∀ a ∈ walkVerts (walkSwap p), ∀ c ∈ walkVerts (walkSwap p),
        Nat.dist a.1.val c.1.val < l := by
      intro a ha c hc
      rw [walkSwap_verts] at ha hc
      rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      exact h a0 ha0 c0 hc0
    have h0 := walkSum_zero_of_xspan_lt hb hl hf' (walkSwap p) hspan'
    rw [walkSwap_sum] at h0
    exact hne h0
  obtain ⟨a1, ha1, c1, hc1, hdx⟩ := hx
  obtain ⟨a2, ha2, c2, hc2, hdy⟩ := hy
  have h1 := closed_walk_xlen_ge p ha1 hc1
  have h2 := closed_walk_ylen_ge p ha2 hc2
  have hlen := walk_xlen_add_ylen p
  omega

private lemma walk_to_origin_x {s b l : ℕ} (x : ℕ) (hx : x ≤ D s b l)
    (y : Fin (D s b l + 1)) (hy : y.val % (b + l) ≤ b) :
    Nonempty (Walk (⟨x, by omega⟩, y) (⟨0, by omega⟩, y) x) := by
  induction x with
  | zero => exact ⟨.nil _⟩
  | succ m ih =>
    obtain ⟨w⟩ := ih (by omega)
    have hadj : adj s b l (⟨m + 1, by omega⟩, y) (⟨m, by omega⟩, y) :=
      ⟨Or.inr hy, Or.inr hy, by simp only [Nat.dist]; omega⟩
    exact ⟨.cons hadj w⟩

private lemma walk_to_origin_y {s b l : ℕ} (x : Fin (D s b l + 1)) (hx : x.val % (b + l) ≤ b)
    (y : ℕ) (hy : y ≤ D s b l) :
    Nonempty (Walk (x, ⟨y, by omega⟩) (x, ⟨0, by omega⟩) y) := by
  induction y with
  | zero => exact ⟨.nil _⟩
  | succ m ih =>
    obtain ⟨w⟩ := ih (by omega)
    have hadj : adj s b l (x, ⟨m + 1, by omega⟩) (x, ⟨m, by omega⟩) :=
      ⟨Or.inl hx, Or.inl hx, by simp only [Nat.dist]; omega⟩
    exact ⟨.cons hadj w⟩

private lemma walk_reverse {s b l : ℕ} :
    ∀ {u v : V s b l} {n : ℕ}, Walk u v n → Nonempty (Walk v u n)
  | _, _, _, .nil u => ⟨.nil u⟩
  | _, _, _, .cons hadj p => by
    obtain ⟨q⟩ := walk_reverse p
    exact ⟨walkAppend q (.cons (adj_symm hadj) (.nil _))⟩

private lemma site_connected {s b l : ℕ} {u v : V s b l} (hu : site s b l u) (hv : site s b l v) :
    ∃ n : ℕ, Nonempty (Walk u v n) := by
  have toZero : ∀ w : V s b l, site s b l w → ∃ n : ℕ, Nonempty (Walk w (⟨0, by omega⟩, ⟨0, by omega⟩) n) := by
    intro w hw
    have hw1 : w.1.val ≤ D s b l := Nat.le_of_lt_succ w.1.isLt
    have hw2 : w.2.val ≤ D s b l := Nat.le_of_lt_succ w.2.isLt
    rcases hw with hwx | hwy
    · obtain ⟨w1⟩ := walk_to_origin_y w.1 hwx w.2.val hw2
      obtain ⟨w2⟩ := walk_to_origin_x w.1.val hw1 ⟨0, by omega⟩ (by simp)
      have he1 : (w.1, ⟨w.2.val, by omega⟩) = w := Prod.ext rfl (Fin.eta w.2 w.2.isLt)
      have he2 : (⟨w.1.val, by omega⟩, (⟨0, by omega⟩ : Fin (D s b l + 1))) = (w.1, ⟨0, by omega⟩) :=
        Prod.ext (Fin.eta w.1 w.1.isLt) rfl
      rw [he1] at w1
      rw [he2] at w2
      exact ⟨w.2.val + w.1.val, ⟨walkAppend w1 w2⟩⟩
    · obtain ⟨w1⟩ := walk_to_origin_x w.1.val hw1 w.2 hwy
      obtain ⟨w2⟩ := walk_to_origin_y ⟨0, by omega⟩ (by simp) w.2.val hw2
      have he1 : (⟨w.1.val, by omega⟩, w.2) = w := Prod.ext (Fin.eta w.1 w.1.isLt) rfl
      have he2 : ((⟨0, by omega⟩ : Fin (D s b l + 1)), ⟨w.2.val, by omega⟩) = (⟨0, by omega⟩, w.2) :=
        Prod.ext rfl (Fin.eta w.2 w.2.isLt)
      rw [he1] at w1
      rw [he2] at w2
      exact ⟨w.1.val + w.2.val, ⟨walkAppend w1 w2⟩⟩
  obtain ⟨n1, ⟨w1⟩⟩ := toZero u hu
  obtain ⟨n2, ⟨w2⟩⟩ := toZero v hv
  obtain ⟨w2r⟩ := walk_reverse w2
  exact ⟨n1 + n2, ⟨walkAppend w1 w2r⟩⟩

private noncomputable def distM {s b l : ℕ} (u v : V s b l) : ℕ :=
  open Classical in
  if h : ∃ n : ℕ, Nonempty (Walk u v n) then Nat.find h else 0

private lemma distM_spec {s b l : ℕ} {u v : V s b l} (hu : site s b l u) (hv : site s b l v) :
    Nonempty (Walk u v (distM u v)) := by
  classical
  have h := site_connected hu hv
  simp only [distM, dif_pos h]
  exact Nat.find_spec h

private lemma distM_le_of_walk {s b l : ℕ} {u v : V s b l} {n : ℕ} (p : Walk u v n) :
    distM u v ≤ n := by
  classical
  have h : ∃ m : ℕ, Nonempty (Walk u v m) := ⟨n, ⟨p⟩⟩
  simp only [distM, dif_pos h]
  exact Nat.find_min' h ⟨p⟩

private lemma distM_self {s b l : ℕ} (u : V s b l) : distM u u = 0 :=
  Nat.eq_zero_of_le_zero (distM_le_of_walk (.nil u))

private lemma distM_adj_triangle {s b l : ℕ} {u v w : V s b l}
    (hu : site s b l u) (hadj : adj s b l v w) :
    distM u w ≤ distM u v + 1 := by
  obtain ⟨p⟩ := distM_spec hu hadj.1
  exact distM_le_of_walk (walkAppend p (.cons hadj (.nil w)))

private def r0 {s b l : ℕ} (f : V s b l → Fin 3) (u : V s b l) : ℤ :=
  let c : ℤ := (f u).val
  if c % 2 = ((u.1.val + u.2.val : ℕ) : ℤ) % 2 then c else c + 3

private lemma r0_mod3 {s b l : ℕ} (f : V s b l → Fin 3) (u : V s b l) :
    r0 f u % 3 = ((f u).val : ℤ) := by
  unfold r0
  dsimp only
  have hlt := (f u).isLt
  split_ifs <;> omega

private lemma r0_mod2 {s b l : ℕ} (f : V s b l → Fin 3) (u : V s b l) :
    r0 f u % 2 = ((u.1.val + u.2.val : ℕ) : ℤ) % 2 := by
  unfold r0
  dsimp only
  split_ifs with h <;> omega

private noncomputable def edgeW {s b l : ℕ} (f : V s b l → Fin 3) (u v : V s b l) : ℤ :=
  ((distM u v : ℤ) - (r0 f v - r0 f u)) / 6

private lemma edgeW_self {s b l : ℕ} (f : V s b l → Fin 3) (u : V s b l) :
    edgeW f u u = 0 := by
  simp [edgeW, distM_self]

private lemma edgeW_bounds {s b l : ℕ} (f : V s b l → Fin 3) {u v : V s b l}
    (hu : site s b l u) (hv : site s b l v) :
    6 * edgeW f u v ≤ (distM u v : ℤ) - (r0 f v - r0 f u) ∧
    (distM u v : ℤ) - (r0 f v - r0 f u) ≤ 6 * edgeW f u v + 4 := by
  obtain ⟨p⟩ := distM_spec hu hv
  have hp := walk_parity p
  have hru := r0_mod2 f u
  have hrv := r0_mod2 f v
  unfold edgeW
  have heven : ((distM u v : ℤ) - (r0 f v - r0 f u)) % 2 = 0 := by omega
  omega

private lemma walkSum_le_six_edgeW {s b l : ℕ} {f : V s b l → Fin 3} (hf : legal s b l f)
    {u v : V s b l} (hu : site s b l u) (hv : site s b l v) (p : Walk u v (distM u v)) :
    walkSum f p - (r0 f v - r0 f u) ≤ 6 * edgeW f u v := by
  have hle := walkSum_le_len f p
  have hm3 := walkSum_mod3 hf p
  have hpar := walkSum_parity f p
  have hwp := walk_parity p
  have hru3 := r0_mod3 f u
  have hrv3 := r0_mod3 f v
  have hru2 := r0_mod2 f u
  have hrv2 := r0_mod2 f v
  unfold edgeW
  have hmod6 : (walkSum f p - (r0 f v - r0 f u)) % 6 = 0 := by omega
  omega

private lemma getLast?_append_of_ne_nil {α : Type*} (A B : List α) (hB : B ≠ []) :
    (A ++ B).getLast? = B.getLast? := by
  induction A with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => contradiction
      | cons b bs => rfl
    | cons a2 as2 => exact ih

private lemma bellman_ford_finset {α : Type*} [DecidableEq α] (T : Finset α) (hT : T.Nonempty)
    (w : α → α → ℤ) (hself : ∀ x ∈ T, w x x = 0)
    (hcyc : ∀ (L : List α), L.Nodup → L ≠ [] → (∀ x ∈ L, x ∈ T) →
      ∀ (a : α) (ha : L.head? = some a),
      0 ≤ (L.zip (L.tail ++ [a])).foldl (fun acc p => acc + w p.1 p.2) 0) :
    ∃ q : α → ℤ, ∀ u ∈ T, ∀ v ∈ T, q v - q u ≤ w u v := by
  let dp : ℕ → α → ℤ := fun n =>
    Nat.rec (fun _ => 0)
      (fun _ prev v => T.inf' hT (fun u => prev u + w u v)) n
  have hdp_step : ∀ n v, dp (n + 1) v = T.inf' hT (fun u => dp n u + w u v) := fun _ _ => rfl
  have hdp_le : ∀ n u, u ∈ T → ∀ v, dp (n + 1) v ≤ dp n u + w u v := fun n u hu v =>
    Finset.inf'_le (fun u => dp n u + w u v) hu
  have hdp_mono : ∀ n v, v ∈ T → dp (n + 1) v ≤ dp n v := fun n v hv => by
    have h := hdp_le n v hv v
    rw [hself v hv, add_zero] at h
    exact h
  have hdp_mono_le : ∀ m n, m ≤ n → ∀ v ∈ T, dp n v ≤ dp m v := by
    intro m n hmn v hv
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (hdp_mono k v hv).trans ih
  have hex_path : ∀ n, ∀ v ∈ T, ∃ P : List α,
      P.length = n + 1 ∧ (∀ x ∈ P, x ∈ T) ∧ P.getLast? = some v ∧
      dp n v = (P.zip P.tail).foldl (fun acc p => acc + w p.1 p.2) 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv
      exact ⟨[v], rfl, by simpa using hv, rfl, rfl⟩
    | succ n ih =>
      intro v hv
      obtain ⟨u, huT, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun u => dp n u + w u v)
      obtain ⟨P, hlen, hmem, hlast, hval⟩ := ih u huT
      refine ⟨P ++ [v], by simp [hlen], ?_, by simp, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with h1 | rfl
        · exact hmem x h1
        · exact hv
      · rw [hdp_step, hmin, hval]
        have hPne : P ≠ [] := by intro he; simp [he] at hlen
        have htail : (P ++ [v]).tail = P.tail ++ [v] := by
          cases P with
          | nil => contradiction
          | cons _ _ => rfl
        have hzip : (P ++ [v]).zip (P.tail ++ [v]) = P.zip P.tail ++ [(u, v)] := by
          have hP : ∀ (Q : List α), Q ≠ [] → Q.getLast? = some u →
              (Q ++ [v]).zip (Q.tail ++ [v]) = Q.zip Q.tail ++ [(u, v)] := by
            intro Q hQne hQlast
            induction Q with
            | nil => contradiction
            | cons a rest ihP =>
              cases rest with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hQlast
                subst hQlast
                simp
              | cons b rest' =>
                have hrec := ihP (List.cons_ne_nil _ _) (by simpa using hQlast)
                simpa [List.zip_cons_cons] using hrec
          exact hP P hPne hlast
        rw [htail, hzip, List.foldl_append]
        rfl
  have hdp_le_path : ∀ (P : List α) (v : α),
      P ≠ [] → (∀ x ∈ P, x ∈ T) → P.getLast? = some v →
      dp (P.length - 1) v ≤ (P.zip P.tail).foldl (fun acc p => acc + w p.1 p.2) 0 := by
    intro P
    induction P using List.reverseRecOn with
    | nil => intro _ h; contradiction
    | append_singleton P b ih =>
      intro v _ hmem hlast
      rw [getLast?_append_of_ne_nil P [b] (List.cons_ne_nil _ _)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      cases P with
      | nil => simp [dp]
      | cons a rest =>
        have hne : a :: rest ≠ [] := List.cons_ne_nil _ _
        have hmemP : ∀ x ∈ a :: rest, x ∈ T := fun x hx =>
          hmem x (List.mem_append_left _ hx)
        have hlastP : ∃ u, (a :: rest).getLast? = some u ∧ u ∈ T := by
          refine ⟨(a :: rest).getLast hne, List.getLast?_eq_some_getLast hne,
                  hmemP _ (List.getLast_mem hne)⟩
        obtain ⟨u, huLast, huT⟩ := hlastP
        have ihu := ih u hne hmemP huLast
        have hlen : ((a :: rest) ++ [b]).length - 1 = ((a :: rest).length - 1) + 1 := by
          simp
        rw [hlen]
        have htail : ((a :: rest) ++ [b]).tail = (a :: rest).tail ++ [b] := rfl
        have hzip : ((a :: rest) ++ [b]).zip ((a :: rest).tail ++ [b]) =
            (a :: rest).zip (a :: rest).tail ++ [(u, b)] := by
          have hP : ∀ (Q : List α), Q ≠ [] → Q.getLast? = some u →
              (Q ++ [b]).zip (Q.tail ++ [b]) = Q.zip Q.tail ++ [(u, b)] := by
            intro Q hQne hQlast
            induction Q with
            | nil => contradiction
            | cons x xs ihQ =>
              cases xs with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hQlast
                subst hQlast; simp
              | cons y ys =>
                have hrec := ihQ (List.cons_ne_nil _ _) (by simpa using hQlast)
                simpa [List.zip_cons_cons] using hrec
          exact hP (a :: rest) hne huLast
        rw [htail, hzip, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact (hdp_le _ u huT b).trans (Int.add_le_add_right ihu _)
  have hfold_shift : ∀ (L : List (α × α)) (z : ℤ),
      L.foldl (fun acc p => acc + w p.1 p.2) z = z + L.foldl (fun acc p => acc + w p.1 p.2) 0 := by
    intro L
    induction L with
    | nil => intro z; simp
    | cons p rest ih =>
      intro z
      simp only [List.foldl_cons, zero_add]
      rw [ih (z + w p.1 p.2), ih (w p.1 p.2)]
      ring
  have hreduce : ∀ (P : List α) (v : α),
      P ≠ [] → (∀ x ∈ P, x ∈ T) → P.getLast? = some v →
      ∃ Q : List α, Q.Nodup ∧ Q ≠ [] ∧ (∀ x ∈ Q, x ∈ T) ∧ Q.getLast? = some v ∧
        (Q.zip Q.tail).foldl (fun acc p => acc + w p.1 p.2) 0 ≤
          (P.zip P.tail).foldl (fun acc p => acc + w p.1 p.2) 0 := by
    intro P
    have hstrong : ∀ m (P : List α), P.length = m → ∀ v,
        P ≠ [] → (∀ x ∈ P, x ∈ T) → P.getLast? = some v →
        ∃ Q : List α, Q.Nodup ∧ Q ≠ [] ∧ (∀ x ∈ Q, x ∈ T) ∧ Q.getLast? = some v ∧
          (Q.zip Q.tail).foldl (fun acc p => acc + w p.1 p.2) 0 ≤
            (P.zip P.tail).foldl (fun acc p => acc + w p.1 p.2) 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro P hm v hPne hPmem hPlast
        by_cases hnd : P.Nodup
        · exact ⟨P, hnd, hPne, hPmem, hPlast, le_rfl⟩
        · have hmin_dup : ∃ (A C B : List α) (x : α),
              P = A ++ [x] ++ C ++ [x] ++ B ∧ (x :: C).Nodup := by
            clear ih hPlast hPmem hPne hm hcyc hself hdp_step hdp_le hdp_mono hdp_mono_le hex_path hdp_le_path hfold_shift
            induction P with
            | nil => simp at hnd
            | cons a rest ihR =>
              by_cases hrnd : rest.Nodup
              · rw [List.nodup_cons] at hnd
                have ha : a ∈ rest := by tauto
                obtain ⟨C, B, rfl⟩ := List.append_of_mem ha
                refine ⟨[], C, B, a, by simp, ?_⟩
                rw [List.nodup_cons]
                have hndCB := List.nodup_append.mp hrnd
                refine ⟨?_, hndCB.1⟩
                intro haC
                have := hndCB.2.2 a haC a List.mem_cons_self
                exact this rfl
              · obtain ⟨A, C, B, x, hPeq, hCnd⟩ := ihR hrnd
                exact ⟨a :: A, C, B, x, by simp [hPeq], hCnd⟩
          obtain ⟨A, C, B, x, hPeq, hCnd⟩ := hmin_dup
          let P' := A ++ [x] ++ B
          have hP'_len : P'.length < P.length := by
            simp only [P', hPeq, List.length_append, List.length_singleton]; omega
          have hP'_ne : P' ≠ [] := by simp [P']
          have hP'_mem : ∀ y ∈ P', y ∈ T := by
            intro y hy
            apply hPmem
            rw [hPeq]
            simp only [P', List.mem_append, List.mem_singleton] at hy ⊢
            tauto
          have hP'_last : P'.getLast? = some v := by
            rw [hPeq] at hPlast
            cases B with
            | nil =>
              have h1 : (A ++ [x] ++ C ++ [x] ++ []).getLast? = some x := by
                rw [List.append_nil, getLast?_append_of_ne_nil _ [x] (List.cons_ne_nil _ _)]; rfl
              have h2 : (A ++ [x] ++ []).getLast? = some x := by
                rw [List.append_nil, getLast?_append_of_ne_nil _ [x] (List.cons_ne_nil _ _)]; rfl
              simp only [P', h2]; rw [h1] at hPlast; exact hPlast
            | cons b bs =>
              have h1 : (A ++ [x] ++ C ++ [x] ++ (b :: bs)).getLast? = (b :: bs).getLast? :=
                getLast?_append_of_ne_nil _ (b :: bs) (List.cons_ne_nil _ _)
              have h2 : (A ++ [x] ++ (b :: bs)).getLast? = (b :: bs).getLast? :=
                getLast?_append_of_ne_nil _ (b :: bs) (List.cons_ne_nil _ _)
              simp only [P', h2]; rw [h1] at hPlast; exact hPlast
          have hzip_split : ∀ (X Y : List α) (x : α),
              (X ++ [x] ++ Y).zip (X ++ [x] ++ Y).tail =
                (X ++ [x]).zip (X ++ [x]).tail ++ ([x] ++ Y).zip ([x] ++ Y).tail := by
            intro X Y x
            induction X with
            | nil => simp
            | cons a xs ihX =>
              cases xs with
              | nil => simp
              | cons b bs =>
                have hrec := ihX
                simpa [List.zip_cons_cons] using hrec
          have hzipP : P.zip P.tail =
              (A ++ [x]).zip (A ++ [x]).tail ++
              ((x :: C).zip ((x :: C).tail ++ [x])) ++
              ([x] ++ B).zip ([x] ++ B).tail := by
            have h1 := hzip_split A (C ++ [x] ++ B) x
            have h2 := hzip_split (x :: C) B x
            have hP1 : P = A ++ [x] ++ (C ++ [x] ++ B) := by simp [hPeq]
            have hP2 : [x] ++ (C ++ [x] ++ B) = (x :: C) ++ [x] ++ B := by simp
            have hCtail : ((x :: C) ++ [x]).zip ((x :: C) ++ [x]).tail =
                (x :: C).zip ((x :: C).tail ++ [x]) := by
              have hzip2 : ∀ (a : α) (as : List α),
                  ((a :: as) ++ [x]).zip (as ++ [x]) = (a :: as).zip (as ++ [x]) := by
                intro a as
                induction as generalizing a with
                | nil => simp
                | cons b bs ihQ =>
                  simpa [List.zip_cons_cons] using ihQ b
              simpa [List.tail_cons] using hzip2 x C
            rw [hP1, h1, hP2, h2, hCtail, List.append_assoc]
          have hzipP' : P'.zip P'.tail =
              (A ++ [x]).zip (A ++ [x]).tail ++ ([x] ++ B).zip ([x] ++ B).tail :=
            hzip_split A B x
          have hcyc_ge : 0 ≤ ((x :: C).zip ((x :: C).tail ++ [x])).foldl
              (fun acc p => acc + w p.1 p.2) 0 :=
            hcyc (x :: C) hCnd (List.cons_ne_nil _ _) (fun y hy => by
              apply hPmem; rw [hPeq]
              simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hy ⊢
              tauto) x rfl
          have hcost_le :
              (P'.zip P'.tail).foldl (fun acc p => acc + w p.1 p.2) 0 ≤
              (P.zip P.tail).foldl (fun acc p => acc + w p.1 p.2) 0 := by
            let L1 := (A ++ [x]).zip (A ++ [x]).tail
            let L2 := (x :: C).zip ((x :: C).tail ++ [x])
            let L3 := ([x] ++ B).zip ([x] ++ B).tail
            have hL : (L1 ++ L3).foldl (fun acc p => acc + w p.1 p.2) 0 =
                L1.foldl (fun acc p => acc + w p.1 p.2) 0 +
                L3.foldl (fun acc p => acc + w p.1 p.2) 0 := by
              rw [List.foldl_append, hfold_shift]
            have hR : (L1 ++ L2 ++ L3).foldl (fun acc p => acc + w p.1 p.2) 0 =
                L1.foldl (fun acc p => acc + w p.1 p.2) 0 +
                L2.foldl (fun acc p => acc + w p.1 p.2) 0 +
                L3.foldl (fun acc p => acc + w p.1 p.2) 0 := by
              rw [List.foldl_append, List.foldl_append, hfold_shift L3, hfold_shift L2]
            rw [hzipP, hzipP']
            change (L1 ++ L3).foldl _ 0 ≤ (L1 ++ L2 ++ L3).foldl _ 0
            rw [hL, hR]
            linarith
          obtain ⟨Q, hQnd, hQne, hQmem, hQlast, hQle⟩ :=
            ih P'.length (by omega) P' rfl v hP'_ne hP'_mem hP'_last
          exact ⟨Q, hQnd, hQne, hQmem, hQlast, hQle.trans hcost_le⟩
    exact hstrong P.length P rfl
  refine ⟨dp (T.card - 1), fun u hu v hv => ?_⟩
  have h1 : dp T.card v ≤ dp (T.card - 1) u + w u v := by
    have hcard_pos : 0 < T.card := Finset.card_pos.mpr hT
    have hstep := hdp_le (T.card - 1) u hu v
    rwa [Nat.sub_add_cancel hcard_pos] at hstep
  have h2 : dp (T.card - 1) v ≤ dp T.card v := by
    obtain ⟨P, hPlen, hPmem, hPlast, hPval⟩ := hex_path T.card v hv
    have hPne : P ≠ [] := by intro h; simp [h] at hPlen
    obtain ⟨Q, hQnd, hQne, hQmem, hQlast, hQle⟩ := hreduce P v hPne hPmem hPlast
    have hQlen : Q.length ≤ T.card := by
      have hsub : Q.toFinset ⊆ T := fun x hx => hQmem x (List.mem_toFinset.mp hx)
      calc Q.length = Q.toFinset.card := (List.toFinset_card_of_nodup hQnd).symm
        _ ≤ T.card := Finset.card_le_card hsub
    have hQpos : 0 < Q.length := List.length_pos_of_ne_nil hQne
    have hle1 := hdp_mono_le (Q.length - 1) (T.card - 1) (by omega) v hv
    have hle2 := hdp_le_path Q v hQne hQmem hQlast
    linarith
  linarith

private lemma lift_of_card_le {s b l : ℕ} (hb : 0 < b) (hl : 2 ≤ l)
    (T : Finset (V s b l)) (hTcard : T.card ≤ l + 1) (hTsite : ∀ u ∈ T, site s b l u)
    (f : V s b l → Fin 3) (hf : legal s b l f) :
    ∃ h : V s b l → ℤ, lift s b l h ∧ ∀ u ∈ T, h u % 3 = ((f u).val : ℤ) := by
  by_cases hTe : T.Nonempty
  · have hcyc : ∀ (L : List (V s b l)), L.Nodup → L ≠ [] → (∀ x ∈ L, x ∈ T) →
        ∀ (a : V s b l) (ha : L.head? = some a),
        0 ≤ (L.zip (L.tail ++ [a])).foldl (fun acc p => acc + edgeW f p.1 p.2) 0 := by
      intro L hLnd hLne hLmem a hhead
      by_contra hneg
      push Not at hneg
      have hLlen : L.length ≤ l + 1 := by
        have hsub : L.toFinset ⊆ T := fun x hx => hLmem x (List.mem_toFinset.mp hx)
        calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hLnd).symm
          _ ≤ T.card := Finset.card_le_card hsub
          _ ≤ l + 1 := hTcard
      have hbuild : ∀ (Q : List (V s b l)) (u0 : V s b l),
          Q ≠ [] → (∀ x ∈ Q, site s b l x) → Q.head? = some u0 →
          ∀ (t0 : V s b l), site s b l t0 →
          ∃ (n : ℕ) (w : Walk u0 t0 n),
            (n : ℤ) - (r0 f t0 - r0 f u0) ≤
              6 * (Q.zip (Q.tail ++ [t0])).foldl (fun acc p => acc + edgeW f p.1 p.2) 0 +
              4 * (Q.length : ℤ) ∧
            walkSum f w - (r0 f t0 - r0 f u0) ≤
              6 * (Q.zip (Q.tail ++ [t0])).foldl (fun acc p => acc + edgeW f p.1 p.2) 0 := by
        intro Q
        induction Q with
        | nil => intro _ h; contradiction
        | cons x xs ih =>
          intro u0 _ hQsite hQh t0 ht0
          simp only [List.head?_cons, Option.some.injEq] at hQh
          subst hQh
          cases xs with
          | nil =>
            have hxs : site s b l x := hQsite x List.mem_cons_self
            obtain ⟨p⟩ := distM_spec hxs ht0
            refine ⟨distM x t0, p, ?_, ?_⟩
            · have hbnd := (edgeW_bounds f hxs ht0).2
              simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
                         List.foldl_cons, List.foldl_nil, zero_add, List.length_singleton,
                         Nat.cast_one, mul_one]
              linarith
            · have hws := walkSum_le_six_edgeW hf hxs ht0 p
              simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_left,
                         List.foldl_cons, List.foldl_nil, zero_add]
              linarith
          | cons y ys =>
            have hxs : site s b l x := hQsite x List.mem_cons_self
            have hys : site s b l y := hQsite y (List.mem_cons_of_mem _ List.mem_cons_self)
            obtain ⟨p1⟩ := distM_spec hxs hys
            obtain ⟨n2, p2, hlen2, hsum2⟩ :=
              ih y (List.cons_ne_nil _ _) (fun z hz => hQsite z (List.mem_cons_of_mem _ hz)) rfl t0 ht0
            have hfold_sh : ∀ (M : List (V s b l × V s b l)) (z : ℤ),
                M.foldl (fun acc p => acc + edgeW f p.1 p.2) z =
                z + M.foldl (fun acc p => acc + edgeW f p.1 p.2) 0 := by
              intro M; induction M with
              | nil => intro z; simp
              | cons q qs ihM =>
                intro z; simp only [List.foldl_cons, zero_add]
                rw [ihM (z + edgeW f q.1 q.2), ihM (edgeW f q.1 q.2)]; ring
            have hzip_step : ((x :: y :: ys).zip ((x :: y :: ys).tail ++ [t0])).foldl
                (fun acc p => acc + edgeW f p.1 p.2) 0 =
                edgeW f x y + ((y :: ys).zip ((y :: ys).tail ++ [t0])).foldl
                  (fun acc p => acc + edgeW f p.1 p.2) 0 := by
              simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.foldl_cons,
                         zero_add]
              exact hfold_sh _ _
            have hbnd1 := (edgeW_bounds f hxs hys).2
            have hws1 := walkSum_le_six_edgeW hf hxs hys p1
            refine ⟨distM x y + n2, walkAppend p1 p2, ?_, ?_⟩
            · rw [hzip_step]
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hlen2 ⊢
              linarith
            · rw [walkSum_append, hzip_step]
              linarith
      have hLsite : ∀ x ∈ L, site s b l x := fun x hx => hTsite x (hLmem x hx)
      have ha_mem : a ∈ L := List.mem_of_head? hhead
      obtain ⟨n, w, hlen, hsum⟩ := hbuild L a hLne hLsite hhead a (hLsite a ha_mem)
      simp only [sub_self, sub_zero] at hlen hsum
      have hws_neg : walkSum f w ≤ -6 := by linarith
      have hge := charged_walk_ge_4l hb hl hf w (by omega)
      have hlt : (n : ℤ) < 4 * (l : ℤ) := by
        have hLle : (L.length : ℤ) ≤ (l : ℤ) + 1 := by exact_mod_cast hLlen
        linarith
      have hgeZ : 4 * (l : ℤ) ≤ (n : ℤ) := by exact_mod_cast hge
      linarith
    obtain ⟨q, hq⟩ := bellman_ford_finset T hTe (edgeW f) (fun x _ => edgeW_self f x) hcyc
    let h0 : V s b l → ℤ := fun u => 6 * q u + r0 f u
    have hh0_lip : ∀ u ∈ T, ∀ v ∈ T, h0 v - h0 u ≤ (distM u v : ℤ) := by
      intro u hu v hv
      have hqv := hq u hu v hv
      have hbnd := (edgeW_bounds f (hTsite u hu) (hTsite v hv)).1
      dsimp only [h0]
      linarith
    let h : V s b l → ℤ := fun w =>
      if site s b l w then T.inf' hTe (fun u => h0 u + (distM u w : ℤ)) else 0
    have hh_on_T : ∀ v ∈ T, h v = h0 v := by
      intro v hv
      simp only [h, hTsite v hv, ↓reduceIte]
      apply le_antisymm
      · have hle := Finset.inf'_le (fun u => h0 u + (distM u v : ℤ)) hv
        rw [distM_self, Nat.cast_zero, add_zero] at hle
        exact hle
      · rw [Finset.le_inf'_iff]
        intro u hu
        linarith [hh0_lip u hu v hv]
    have hh_par : ∀ w : V s b l, site s b l w →
        h w % 2 = ((w.1.val + w.2.val : ℕ) : ℤ) % 2 := by
      intro w hw
      simp only [h, hw, ↓reduceIte]
      obtain ⟨u, huT, heq⟩ := Finset.exists_mem_eq_inf' hTe (fun u => h0 u + (distM u w : ℤ))
      rw [heq]
      obtain ⟨p⟩ := distM_spec (hTsite u huT) hw
      have hp := walk_parity p
      have hru := r0_mod2 f u
      dsimp only [h0]
      omega
    refine ⟨h, ?_, ?_⟩
    · intro u v hadj
      have h1 : h v ≤ h u + 1 := by
        simp only [h, hadj.1, hadj.2.1, ↓reduceIte]
        obtain ⟨u0, hu0T, heq⟩ := Finset.exists_mem_eq_inf' hTe (fun x => h0 x + (distM x u : ℤ))
        rw [heq]
        have hle := Finset.inf'_le (fun x => h0 x + (distM x v : ℤ)) hu0T
        have htri : (distM u0 v : ℤ) ≤ (distM u0 u : ℤ) + 1 := by
          exact_mod_cast distM_adj_triangle (hTsite u0 hu0T) hadj
        linarith
      have h2 : h u ≤ h v + 1 := by
        simp only [h, hadj.1, hadj.2.1, ↓reduceIte]
        obtain ⟨u0, hu0T, heq⟩ := Finset.exists_mem_eq_inf' hTe (fun x => h0 x + (distM x v : ℤ))
        rw [heq]
        have hle := Finset.inf'_le (fun x => h0 x + (distM x u : ℤ)) hu0T
        have htri : (distM u0 u : ℤ) ≤ (distM u0 v : ℤ) + 1 := by
          exact_mod_cast distM_adj_triangle (hTsite u0 hu0T) (adj_symm hadj)
        linarith
      have hp1 := hh_par u hadj.1
      have hp2 := hh_par v hadj.2.1
      have hne := adj_parity hadj
      have hdiff_ne : h u - h v ≠ 0 := by omega
      rcases le_or_gt 0 (h u - h v) with hpos | hneg
      · rw [abs_of_nonneg hpos]; omega
      · rw [abs_of_neg hneg]; omega
    · intro u hu
      rw [hh_on_T u hu]
      dsimp only [h0]
      have hm := r0_mod3 f u
      omega
  · refine ⟨fun u => ((u.1.val + u.2.val : ℕ) : ℤ), ?_, ?_⟩
    · intro u v hadj
      have hd := hadj.2.2
      have h1 : (Nat.dist u.1.val v.1.val = 1 ∧ Nat.dist u.2.val v.2.val = 0) ∨
                (Nat.dist u.1.val v.1.val = 0 ∧ Nat.dist u.2.val v.2.val = 1) := by omega
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hy' : u.2.val = v.2.val := natDist_eq_zero hy
        unfold Nat.dist at hx
        by_cases hlt : u.1.val < v.1.val
        · have : ((u.1.val + u.2.val : ℕ) : ℤ) - ((v.1.val + v.2.val : ℕ) : ℤ) = -1 := by omega
          rw [this]; norm_num
        · have : ((u.1.val + u.2.val : ℕ) : ℤ) - ((v.1.val + v.2.val : ℕ) : ℤ) = 1 := by omega
          rw [this]; norm_num
      · have hx' : u.1.val = v.1.val := natDist_eq_zero hx
        unfold Nat.dist at hy
        by_cases hlt : u.2.val < v.2.val
        · have : ((u.1.val + u.2.val : ℕ) : ℤ) - ((v.1.val + v.2.val : ℕ) : ℤ) = -1 := by omega
          rw [this]; norm_num
        · have : ((u.1.val + u.2.val : ℕ) : ℤ) - ((v.1.val + v.2.val : ℕ) : ℤ) = 1 := by omega
          rw [this]; norm_num
    · intro u hu
      exact absurd ⟨u, hu⟩ hTe

private def wallPt {s b l : ℕ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (t : ℕ) : V s b l :=
  have hbl : b + l ≤ D s b l := by
    have h1 : 1 * (b + l) ≤ s * (b + l) := Nat.mul_le_mul_right _ hs
    dsimp only [D]; omega
  let r := t % (4 * l)
  if hr1 : r < l then
    (⟨b + r, by omega⟩, ⟨b, by omega⟩)
  else if hr2 : r < 2 * l then
    (⟨b + l, by omega⟩, ⟨b + (r - l), by omega⟩)
  else if hr3 : r < 3 * l then
    (⟨b + l - (r - 2 * l), by omega⟩, ⟨b + l, by omega⟩)
  else
    (⟨b, by omega⟩, ⟨b + l - (r - 3 * l), by omega⟩)

private lemma wallPt_site {s b l : ℕ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (t : ℕ) :
    site s b l (wallPt hs hb hl t) := by
  unfold wallPt site
  dsimp only
  have hbm : b % (b + l) = b := Nat.mod_eq_of_lt (by omega)
  have hblm : (b + l) % (b + l) = 0 := Nat.mod_self (b + l)
  split_ifs <;> simp [hbm, hblm]

private lemma wallPt_adj {s b l : ℕ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (t : ℕ) :
    adj s b l (wallPt hs hb hl t) (wallPt hs hb hl (t + 1)) := by
  refine ⟨wallPt_site hs hb hl t, wallPt_site hs hb hl (t + 1), ?_⟩
  have h4l : 0 < 4 * l := by omega
  have hr : (t + 1) % (4 * l) = if t % (4 * l) + 1 < 4 * l then t % (4 * l) + 1 else 0 := by
    have hm := Nat.mod_lt t h4l
    have h1 : (t + 1) % (4 * l) = (t % (4 * l) + 1) % (4 * l) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 4 * l)]
    rw [h1]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : t % (4 * l) + 1 = 4 * l := by omega
      rw [heq, Nat.mod_self]
  have hmod := Nat.mod_lt t h4l
  dsimp only [wallPt]
  simp only [hr]
  split_ifs <;> simp only [Nat.dist] <;> omega

private lemma wallPt_walk {s b l : ℕ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (t k : ℕ) :
    Nonempty (Walk (s := s) (b := b) (l := l) (wallPt hs hb hl t) (wallPt hs hb hl (t + k)) k) := by
  induction k generalizing t with
  | zero => exact ⟨.nil _⟩
  | succ k ih =>
    obtain ⟨w⟩ := ih (t + 1)
    have h : t + 1 + k = t + (k + 1) := by omega
    rw [h] at w
    exact ⟨.cons (wallPt_adj hs hb hl t) w⟩

private def wallStep (t : ℕ) : ℤ :=
  if t < 6 then -1 else if t % 2 = 0 then 1 else -1

private def wallH (t : ℕ) : ℤ :=
  ∑ j ∈ Finset.range t, wallStep j

private lemma wallH_succ (t : ℕ) : wallH (t + 1) = wallH t + wallStep t :=
  Finset.sum_range_succ _ _

private lemma wallH_small :
    wallH 0 = 0 ∧ wallH 2 = -2 ∧ wallH 4 = -4 ∧ wallH 6 = -6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wallH, wallStep, Finset.sum_range_succ]

private lemma wallH_even_ge6 (m : ℕ) (hm : 3 ≤ m) : wallH (2 * m) = -6 := by
  induction m, hm using Nat.le_induction with
  | base => exact wallH_small.2.2.2
  | succ k hk ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h1, wallH_succ, wallH_succ, ih]
    unfold wallStep
    have hgt1 : ¬ (2 * k < 6) := by omega
    have hgt2 : ¬ (2 * k + 1 < 6) := by omega
    have hm1 : (2 * k) % 2 = 0 := by omega
    have hm2 : (2 * k + 1) % 2 ≠ 0 := by omega
    simp [hgt1, hgt2, hm1, hm2]

private def wallPos (b l x y : ℕ) : ℕ :=
  if y = b then x - b
  else if x = b + l then l + (y - b)
  else if y = b + l then 2 * l + (b + l - x)
  else 3 * l + (b + l - y)

private lemma wallPos_wallPt {s b l : ℕ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) (t : ℕ) (ht : t < 4 * l) :
    wallPos b l (wallPt hs hb hl t).1.val (wallPt hs hb hl t).2.val = t := by
  have hmod : t % (4 * l) = t := Nat.mod_eq_of_lt ht
  by_cases h1 : t < l
  · have hp : (wallPt hs hb hl t).1.val = b + t ∧ (wallPt hs hb hl t).2.val = b := by
      simp [wallPt, hmod, h1]
    rw [hp.1, hp.2]; unfold wallPos; split_ifs <;> omega
  · by_cases h2 : t < 2 * l
    · have hp : (wallPt hs hb hl t).1.val = b + l ∧ (wallPt hs hb hl t).2.val = b + (t - l) := by
        simp [wallPt, hmod, h1, h2]
      rw [hp.1, hp.2]; unfold wallPos; split_ifs <;> omega
    · by_cases h3 : t < 3 * l
      · have hp : (wallPt hs hb hl t).1.val = b + l - (t - 2 * l) ∧ (wallPt hs hb hl t).2.val = b + l := by
          simp [wallPt, hmod, h1, h2, h3]
        rw [hp.1, hp.2]; unfold wallPos; split_ifs <;> omega
      · have hp : (wallPt hs hb hl t).1.val = b ∧ (wallPt hs hb hl t).2.val = b + l - (t - 3 * l) := by
          simp [wallPt, hmod, h1, h2, h3]
        rw [hp.1, hp.2]; unfold wallPos; split_ifs <;> omega

private lemma wallPos_step_adj {b l : ℕ} (hl : 2 ≤ l) {x1 y1 x2 y2 : ℕ}
    (hb1 : b ≤ x1 ∧ x1 ≤ b + l ∧ b ≤ y1 ∧ y1 ≤ b + l ∧ (x1 = b ∨ x1 = b + l ∨ y1 = b ∨ y1 = b + l))
    (hb2 : b ≤ x2 ∧ x2 ≤ b + l ∧ b ≤ y2 ∧ y2 ≤ b + l ∧ (x2 = b ∨ x2 = b + l ∨ y2 = b ∨ y2 = b + l))
    (hd : Nat.dist x1 x2 + Nat.dist y1 y2 = 1) :
    (wallH (wallPos b l x2 y2) - wallH (wallPos b l x1 y1)) % 3 = 1 ∨
    (wallH (wallPos b l x2 y2) - wallH (wallPos b l x1 y1)) % 3 = 2 := by
  have hlt1 : wallPos b l x1 y1 < 4 * l := by
    unfold wallPos; split_ifs <;> omega
  have hlt2 : wallPos b l x2 y2 < 4 * l := by
    unfold wallPos; split_ifs <;> omega
  have hdiff : wallPos b l x2 y2 = wallPos b l x1 y1 + 1 ∨
               wallPos b l x1 y1 = wallPos b l x2 y2 + 1 ∨
               (wallPos b l x1 y1 = 0 ∧ wallPos b l x2 y2 = 4 * l - 1) ∨
               (wallPos b l x2 y2 = 0 ∧ wallPos b l x1 y1 = 4 * l - 1) := by
    unfold wallPos
    unfold Nat.dist at hd
    split_ifs <;> omega
  have h4l : wallH (4 * l) = -6 := by
    have h := wallH_even_ge6 (2 * l) (by omega)
    rwa [show 2 * (2 * l) = 4 * l by omega] at h
  have hws : ∀ k, wallStep k = 1 ∨ wallStep k = -1 := fun k => by
    unfold wallStep; split_ifs <;> simp
  rcases hdiff with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h, wallH_succ]
    rcases hws (wallPos b l x1 y1) with e | e <;> omega
  · rw [h, wallH_succ]
    rcases hws (wallPos b l x2 y2) with e | e <;> omega
  · rw [h1, h2]
    have hsucc : wallH (4 * l) = wallH (4 * l - 1) + wallStep (4 * l - 1) := by
      have : 4 * l - 1 + 1 = 4 * l := by omega
      conv_lhs => rw [← this]
      exact wallH_succ _
    have h0 := wallH_small.1
    rcases hws (4 * l - 1) with e | e <;> omega
  · rw [h1, h2]
    have hsucc : wallH (4 * l) = wallH (4 * l - 1) + wallStep (4 * l - 1) := by
      have : 4 * l - 1 + 1 = 4 * l := by omega
      conv_lhs => rw [← this]
      exact wallH_succ _
    have h0 := wallH_small.1
    rcases hws (4 * l - 1) with e | e <;> omega

private def clamp (b l z : ℕ) : ℕ := max b (min z (b + l))

private def sharpColor {s b l : ℕ} (u : V s b l) : Fin 3 :=
  let cx := clamp b l u.1.val
  let cy := clamp b l u.2.val
  let off : ℤ := ((Nat.dist u.1.val cx + Nat.dist u.2.val cy : ℕ) : ℤ)
  let raw : ℤ := (wallH (wallPos b l cx cy) + off) % 3
  ⟨raw.toNat, by omega⟩

private lemma sharpColor_val {s b l : ℕ} (u : V s b l) :
    ((sharpColor u).val : ℤ) =
      (wallH (wallPos b l (clamp b l u.1.val) (clamp b l u.2.val)) +
        ((Nat.dist u.1.val (clamp b l u.1.val) + Nat.dist u.2.val (clamp b l u.2.val) : ℕ) : ℤ)) % 3 := by
  unfold sharpColor
  dsimp only
  omega

private lemma clamp_on_wall {s b l : ℕ} (hb : 0 < b) (hl : 2 ≤ l) (u : V s b l) (hu : site s b l u) :
    b ≤ clamp b l u.1.val ∧ clamp b l u.1.val ≤ b + l ∧
    b ≤ clamp b l u.2.val ∧ clamp b l u.2.val ≤ b + l ∧
    (clamp b l u.1.val = b ∨ clamp b l u.1.val = b + l ∨
     clamp b l u.2.val = b ∨ clamp b l u.2.val = b + l) := by
  unfold clamp
  refine ⟨le_max_left _ _, max_le (by omega) (min_le_right _ _),
          le_max_left _ _, max_le (by omega) (min_le_right _ _), ?_⟩
  by_cases h1 : u.1.val ≤ b
  · left; omega
  · by_cases h2 : b + l ≤ u.1.val
    · right; left; omega
    · have hmodx : u.1.val % (b + l) = u.1.val := Nat.mod_eq_of_lt (by omega)
      have hy : u.2.val % (b + l) ≤ b := by
        rcases hu with hux | huy
        · rw [hmodx] at hux; omega
        · exact huy
      by_cases h3 : u.2.val ≤ b
      · right; right; left; omega
      · right; right; right
        have h4 : b + l ≤ u.2.val := by
          by_contra hlt
          have hmody : u.2.val % (b + l) = u.2.val := Nat.mod_eq_of_lt (by omega)
          rw [hmody] at hy; omega
        omega

private lemma sharpColor_legal {s b l : ℕ} (hb : 0 < b) (hl : 2 ≤ l) :
    legal s b l (sharpColor (s := s) (b := b) (l := l)) := by
  intro u v hadj
  have hcu := clamp_on_wall hb hl u hadj.1
  have hcv := clamp_on_wall hb hl v hadj.2.1
  have hval : ((sharpColor u).val : ℤ) ≠ ((sharpColor v).val : ℤ) → sharpColor u ≠ sharpColor v := by
    intro hne heq; exact hne (by rw [heq])
  apply hval
  rw [sharpColor_val, sharpColor_val]
  have hd := hadj.2.2
  have h1d : ∀ a c : ℕ, Nat.dist a c = 1 →
      (Nat.dist (clamp b l a) (clamp b l c) = 1 ∧ Nat.dist a (clamp b l a) = Nat.dist c (clamp b l c)) ∨
      (clamp b l a = clamp b l c ∧ Nat.dist (Nat.dist a (clamp b l a)) (Nat.dist c (clamp b l c)) = 1) := by
    intro a c hac
    unfold clamp Nat.dist at hac ⊢
    omega
  have hstep : (Nat.dist (clamp b l u.1.val) (clamp b l v.1.val) +
                Nat.dist (clamp b l u.2.val) (clamp b l v.2.val) = 1 ∧
                Nat.dist u.1.val (clamp b l u.1.val) + Nat.dist u.2.val (clamp b l u.2.val) =
                Nat.dist v.1.val (clamp b l v.1.val) + Nat.dist v.2.val (clamp b l v.2.val)) ∨
               (clamp b l u.1.val = clamp b l v.1.val ∧
                clamp b l u.2.val = clamp b l v.2.val ∧
                Nat.dist (Nat.dist u.1.val (clamp b l u.1.val) + Nat.dist u.2.val (clamp b l u.2.val))
                         (Nat.dist v.1.val (clamp b l v.1.val) + Nat.dist v.2.val (clamp b l v.2.val)) = 1) := by
    have hxy : (Nat.dist u.1.val v.1.val = 1 ∧ Nat.dist u.2.val v.2.val = 0) ∨
               (Nat.dist u.1.val v.1.val = 0 ∧ Nat.dist u.2.val v.2.val = 1) := by omega
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hy' : u.2.val = v.2.val := natDist_eq_zero hy
      rw [hy']
      rcases h1d u.1.val v.1.val hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Nat.dist_self, add_zero, h1, h2, and_self]
      · right; refine ⟨h1, rfl, ?_⟩; unfold Nat.dist at h2 ⊢; omega
    · have hx' : u.1.val = v.1.val := natDist_eq_zero hx
      rw [hx']
      rcases h1d u.2.val v.2.val hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp only [Nat.dist_self, zero_add, h1, h2, and_self]
      · right; refine ⟨rfl, h1, ?_⟩; unfold Nat.dist at h2 ⊢; omega
  rcases hstep with ⟨hcd, hoff⟩ | ⟨hcx, hcy, hoff⟩
  · have hmod := wallPos_step_adj hl hcu hcv hcd
    rw [hoff]
    rcases hmod with h1 | h2 <;> omega
  · rw [hcx, hcy] at hoff ⊢
    set A := Nat.dist u.1.val (clamp b l v.1.val) + Nat.dist u.2.val (clamp b l v.2.val)
    set B := Nat.dist v.1.val (clamp b l v.1.val) + Nat.dist v.2.val (clamp b l v.2.val)
    have hAB : A = B + 1 ∨ B = A + 1 := by unfold Nat.dist at hoff; omega
    rcases hAB with hAB | hAB <;> rw [hAB] <;> push_cast <;> omega

private lemma no_lift_sharp {s b l : ℕ} (hs : 0 < s) (hb : 0 < b) (hl : 2 ≤ l) :
    ∃ T : Finset (V s b l), T.card = l + 2 ∧ (∀ u ∈ T, site s b l u) ∧
      ¬ ∃ h : V s b l → ℤ, lift s b l h ∧ ∀ u ∈ T, h u % 3 = ((sharpColor u).val : ℤ) := by
  let idx : Fin (l + 2) → ℕ := fun j => if j.val < 4 then 2 * j.val else 4 * j.val - 8
  have hidx_lt : ∀ j : Fin (l + 2), idx j < 4 * l := by
    intro j; dsimp only [idx]; split_ifs <;> omega
  have hidx_inj : Function.Injective (fun j : Fin (l + 2) => wallPt hs hb hl (idx j)) := by
    intro j1 j2 h
    have hpos := congrArg (fun v : V s b l => wallPos b l v.1.val v.2.val) h
    rw [wallPos_wallPt hs hb hl _ (hidx_lt j1), wallPos_wallPt hs hb hl _ (hidx_lt j2)] at hpos
    apply Fin.ext
    dsimp only [idx] at hpos
    split_ifs at hpos <;> omega
  let T : Finset (V s b l) := Finset.univ.image (fun j : Fin (l + 2) => wallPt hs hb hl (idx j))
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨j, _, rfl⟩
    exact wallPt_site hs hb hl _
  · rintro ⟨h, hlift, hmod⟩
    have hpt_mod : ∀ j : Fin (l + 2), h (wallPt hs hb hl (idx j)) % 3 = wallH (idx j) % 3 := by
      intro j
      have hmem : wallPt hs hb hl (idx j) ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
      rw [hmod _ hmem, sharpColor_val]
      have hbl : b ≤ (wallPt hs hb hl (idx j)).1.val ∧ (wallPt hs hb hl (idx j)).1.val ≤ b + l ∧
                 b ≤ (wallPt hs hb hl (idx j)).2.val ∧ (wallPt hs hb hl (idx j)).2.val ≤ b + l := by
        have hlt := hidx_lt j
        have hm := Nat.mod_eq_of_lt hlt
        dsimp only [wallPt]
        simp only [hm]
        split_ifs <;> simp only [] <;> omega
      have hcx : clamp b l (wallPt hs hb hl (idx j)).1.val = (wallPt hs hb hl (idx j)).1.val := by
        unfold clamp; omega
      have hcy : clamp b l (wallPt hs hb hl (idx j)).2.val = (wallPt hs hb hl (idx j)).2.val := by
        unfold clamp; omega
      rw [hcx, hcy, Nat.dist_self, Nat.dist_self, add_zero, Nat.cast_zero, add_zero,
          wallPos_wallPt hs hb hl _ (hidx_lt j)]
    have hgap_force : ∀ (t d : ℕ) (Δ : ℤ),
        (d = 2 ∧ (Δ = -2 ∨ Δ = 0) ∨ d = 4 ∧ Δ = 0) →
        (h (wallPt hs hb hl (t + d)) - h (wallPt hs hb hl t)) % 3 = Δ % 3 →
        h (wallPt hs hb hl (t + d)) - h (wallPt hs hb hl t) = Δ := by
      intro t d Δ hd hmod3
      obtain ⟨w⟩ := wallPt_walk hs hb hl t d
      have hbd := lift_walk_bound hlift w
      have hpar := lift_walk_parity hlift w
      have hle := abs_le.mp hbd
      rcases hd with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have h01 : h (wallPt hs hb hl 2) - h (wallPt hs hb hl 0) = -2 := by
      have hm0 := hpt_mod ⟨0, by omega⟩
      have hm1 := hpt_mod ⟨1, by omega⟩
      norm_num [idx] at hm0 hm1
      have h0 : wallH 0 = 0 := wallH_small.1
      have h2 : wallH 2 = -2 := wallH_small.2.1
      exact hgap_force 0 2 (-2) (Or.inl ⟨rfl, Or.inl rfl⟩) (by show (h (wallPt hs hb hl 2) - h (wallPt hs hb hl 0)) % 3 = (-2 : ℤ) % 3; omega)
    have h12 : h (wallPt hs hb hl 4) - h (wallPt hs hb hl 2) = -2 := by
      have hm1 := hpt_mod ⟨1, by omega⟩
      have hm2 := hpt_mod ⟨2, by omega⟩
      norm_num [idx] at hm1 hm2
      have h2 : wallH 2 = -2 := wallH_small.2.1
      have h4 : wallH 4 = -4 := wallH_small.2.2.1
      exact hgap_force 2 2 (-2) (Or.inl ⟨rfl, Or.inl rfl⟩) (by show (h (wallPt hs hb hl 4) - h (wallPt hs hb hl 2)) % 3 = (-2 : ℤ) % 3; omega)
    have h23 : h (wallPt hs hb hl 6) - h (wallPt hs hb hl 4) = -2 := by
      have hm2 := hpt_mod ⟨2, by omega⟩
      have hm3 := hpt_mod ⟨3, by omega⟩
      norm_num [idx] at hm2 hm3
      have h4 : wallH 4 = -4 := wallH_small.2.2.1
      have h6 : wallH 6 = -6 := wallH_small.2.2.2
      exact hgap_force 4 2 (-2) (Or.inl ⟨rfl, Or.inl rfl⟩) (by show (h (wallPt hs hb hl 6) - h (wallPt hs hb hl 4)) % 3 = (-2 : ℤ) % 3; omega)
    have hwrap : wallPt hs hb hl (4 * l) = wallPt hs hb hl 0 := by
      unfold wallPt
      simp
    have h6_to_end : h (wallPt hs hb hl (4 * l)) = h (wallPt hs hb hl 6) := by
      by_cases hl2 : l = 2
      · subst hl2
        have hm3 := hpt_mod ⟨3, by omega⟩
        have hm0 := hpt_mod ⟨0, by omega⟩
        norm_num [idx] at hm3 hm0
        have h6 : wallH 6 = -6 := wallH_small.2.2.2
        have h0 : wallH 0 = 0 := wallH_small.1
        have heq := hgap_force 6 2 0 (Or.inl ⟨rfl, Or.inr rfl⟩) (by rw [show 6 + 2 = 4 * 2 by rfl, hwrap]; omega)
        linarith
      · have h34 : h (wallPt hs hb hl 8) = h (wallPt hs hb hl 6) := by
          have hm3 := hpt_mod ⟨3, by omega⟩
          have hm4 := hpt_mod ⟨4, by omega⟩
          norm_num [idx] at hm3 hm4
          have h6 : wallH 6 = -6 := wallH_small.2.2.2
          have h8 : wallH 8 = -6 := wallH_even_ge6 4 (by omega)
          have heq := hgap_force 6 2 0 (Or.inl ⟨rfl, Or.inr rfl⟩) (by show (h (wallPt hs hb hl 8) - h (wallPt hs hb hl 6)) % 3 = (0 : ℤ) % 3; omega)
          linarith
        have hstep4 : ∀ m : ℕ, 2 ≤ m → m ≤ l → h (wallPt hs hb hl (4 * m)) = h (wallPt hs hb hl 8) := by
          intro m hm2 hml
          induction m, hm2 using Nat.le_induction with
          | base => rfl
          | succ k hk ih =>
            have ih' := ih (by omega)
            have hmk := hpt_mod ⟨k + 2, by omega⟩
            have hmk_val : idx ⟨k + 2, by omega⟩ = 4 * k := by dsimp only [idx]; split_ifs <;> omega
            rw [hmk_val] at hmk
            have hwk : wallH (4 * k) = -6 := by
              have h := wallH_even_ge6 (2 * k) (by omega)
              rwa [show 2 * (2 * k) = 4 * k by omega] at h
            have hmod_next : h (wallPt hs hb hl (4 * k + 4)) % 3 = (-6 : ℤ) % 3 := by
              by_cases hlast : k + 1 = l
              · rw [show 4 * k + 4 = 4 * l by omega, hwrap]
                have hm0 := hpt_mod ⟨0, by omega⟩
                norm_num [idx] at hm0
                have h0 : wallH 0 = 0 := wallH_small.1
                omega
              · have hmk1 := hpt_mod ⟨k + 3, by omega⟩
                have hmk1_val : idx ⟨k + 3, by omega⟩ = 4 * k + 4 := by
                  dsimp only [idx]; split_ifs <;> omega
                rw [hmk1_val] at hmk1
                have hwk1 : wallH (4 * k + 4) = -6 := by
                  have h := wallH_even_ge6 (2 * k + 2) (by omega)
                  rwa [show 2 * (2 * k + 2) = 4 * k + 4 by omega] at h
                omega
            have heq := hgap_force (4 * k) 4 0 (Or.inr ⟨rfl, rfl⟩) (by omega)
            rw [show 4 * (k + 1) = 4 * k + 4 by omega]
            linarith
        have hfin := hstep4 l (by omega) le_rfl
        linarith
    rw [hwrap] at h6_to_end
    linarith

end Mesh

end PEqualNP.Outside.L_lib_2172_aux

theorem PEqualNP.Outside.L_lib_2172 : (∀ s b l : Nat, 0 < s → 0 < b → 2 ≤ l →
  let D := s*(b+l)+b
  let V := Fin (D+1) × Fin (D+1)
  let site := fun (u : V) => u.1.val % (b+l) ≤ b ∨ u.2.val % (b+l) ≤ b
  let adj := fun (u v : V) => site u ∧ site v ∧
    Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
  let legal := fun (f : V → Fin 3) => ∀ u v, adj u v → f u ≠ f v
  let lift := fun (h : V → Int) => ∀ u v, adj u v → |h u - h v| = 1
  ∀ k : Nat,
    (∀ (T : Finset V), T.card ≤ k → (∀ u ∈ T, site u) →
      ∀ f : V → Fin 3, legal f →
        ∃ h : V → Int, lift h ∧ ∀ u ∈ T, h u % 3 = ((f u).val : Int)) ↔ k ≤ l+1) := by
  intro s b l hs hb hl D V site adj legal lift k
  constructor
  · intro hall
    by_contra hgt
    have hge : l + 2 ≤ k := by omega
    obtain ⟨T, hTcard, hTsite, hno⟩ :=
      PEqualNP.Outside.L_lib_2172_aux.no_lift_sharp (s := s) (b := b) (l := l) hs hb hl
    exact hno (hall T (by omega) hTsite _ (PEqualNP.Outside.L_lib_2172_aux.sharpColor_legal hb hl))
  · intro hk T hTcard hTsite f hf
    exact PEqualNP.Outside.L_lib_2172_aux.lift_of_card_le hb hl T (hTcard.trans hk) hTsite f hf
