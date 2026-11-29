import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1857_aux

inductive Walk {h m : ℕ} (src dst : Fin m → Fin (h + 1)) : Fin (h + 1) → Fin (h + 1) → Type
  | nil (x : Fin (h + 1)) : Walk src dst x x
  | fwd {x y z : Fin (h + 1)} (e : Fin m) (h1 : src e = x) (h2 : dst e = y) :
      Walk src dst y z → Walk src dst x z
  | bwd {x y z : Fin (h + 1)} (e : Fin m) (h1 : dst e = x) (h2 : src e = y) :
      Walk src dst y z → Walk src dst x z

def Walk.append {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x y z : Fin (h + 1)} :
    Walk src dst x y → Walk src dst y z → Walk src dst x z
  | .nil _, w2 => w2
  | .fwd e h1 h2 r, w2 => .fwd e h1 h2 (r.append w2)
  | .bwd e h1 h2 r, w2 => .bwd e h1 h2 (r.append w2)

def Walk.rev {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x y : Fin (h + 1)} :
    Walk src dst x y → Walk src dst y x
  | .nil x => .nil x
  | .fwd e h1 h2 r => r.rev.append (.bwd e h2 h1 (.nil _))
  | .bwd e h1 h2 r => r.rev.append (.fwd e h2 h1 (.nil _))

def Walk.flow {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x y : Fin (h + 1)} :
    Walk src dst x y → Fin m → ℤ
  | .nil _, _ => 0
  | .fwd e0 _ _ r, e => (if e = e0 then 1 else 0) + r.flow e
  | .bwd e0 _ _ r, e => (if e = e0 then -1 else 0) + r.flow e

lemma Walk.flow_append {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x y z : Fin (h + 1)}
    (w1 : Walk src dst x y) (w2 : Walk src dst y z) (e : Fin m) :
    (w1.append w2).flow e = w1.flow e + w2.flow e := by
  induction w1 with
  | nil _ => simp [Walk.append, Walk.flow]
  | fwd e0 h1 h2 r ih => simp [Walk.append, Walk.flow, ih, add_assoc]
  | bwd e0 h1 h2 r ih => simp [Walk.append, Walk.flow, ih, add_assoc]

lemma Walk.flow_rev {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x y : Fin (h + 1)}
    (w : Walk src dst x y) (e : Fin m) :
    w.rev.flow e = - w.flow e := by
  induction w with
  | nil _ => simp [Walk.rev, Walk.flow]
  | fwd e0 h1 h2 r ih =>
    rw [Walk.rev, Walk.flow_append, ih]
    simp only [Walk.flow, add_zero]
    by_cases he : e = e0 <;> simp [he]
  | bwd e0 h1 h2 r ih =>
    rw [Walk.rev, Walk.flow_append, ih]
    simp only [Walk.flow, add_zero]
    by_cases he : e = e0 <;> simp [he]

lemma Walk.flow_div {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x y : Fin (h + 1)}
    (w : Walk src dst x y) (p : Fin (h + 1)) :
    (∑ e : Fin m, if src e = p then w.flow e else 0) -
    (∑ e : Fin m, if dst e = p then w.flow e else 0) =
    (if x = p then (1 : ℤ) else 0) - (if y = p then (1 : ℤ) else 0) := by
  induction w with
  | nil x => simp [Walk.flow]
  | fwd e0 h1 h2 r ih =>
    have hs : (∑ e : Fin m, if src e = p then (if e = e0 then (1 : ℤ) else 0) + r.flow e else 0) =
        (if src e0 = p then (1 : ℤ) else 0) + ∑ e : Fin m, if src e = p then r.flow e else 0 := by
      have hsplit : ∀ e : Fin m, (if src e = p then (if e = e0 then (1 : ℤ) else 0) + r.flow e else 0) =
          (if e = e0 then (if src e = p then (1 : ℤ) else 0) else 0) +
          (if src e = p then r.flow e else 0) := by
        intro e; by_cases he : e = e0
        · subst he; by_cases hsp : src e = p <;> simp [hsp]
        · simp [he]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hd : (∑ e : Fin m, if dst e = p then (if e = e0 then (1 : ℤ) else 0) + r.flow e else 0) =
        (if dst e0 = p then (1 : ℤ) else 0) + ∑ e : Fin m, if dst e = p then r.flow e else 0 := by
      have hsplit : ∀ e : Fin m, (if dst e = p then (if e = e0 then (1 : ℤ) else 0) + r.flow e else 0) =
          (if e = e0 then (if dst e = p then (1 : ℤ) else 0) else 0) +
          (if dst e = p then r.flow e else 0) := by
        intro e; by_cases he : e = e0
        · subst he; by_cases hdp : dst e = p <;> simp [hdp]
        · simp [he]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Walk.flow]
    rw [hs, hd, h1, h2]
    linarith
  | bwd e0 h1 h2 r ih =>
    have hs : (∑ e : Fin m, if src e = p then (if e = e0 then (-1 : ℤ) else 0) + r.flow e else 0) =
        (if src e0 = p then (-1 : ℤ) else 0) + ∑ e : Fin m, if src e = p then r.flow e else 0 := by
      have hsplit : ∀ e : Fin m, (if src e = p then (if e = e0 then (-1 : ℤ) else 0) + r.flow e else 0) =
          (if e = e0 then (if src e = p then (-1 : ℤ) else 0) else 0) +
          (if src e = p then r.flow e else 0) := by
        intro e; by_cases he : e = e0
        · subst he; by_cases hsp : src e = p <;> simp [hsp]
        · simp [he]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hd : (∑ e : Fin m, if dst e = p then (if e = e0 then (-1 : ℤ) else 0) + r.flow e else 0) =
        (if dst e0 = p then (-1 : ℤ) else 0) + ∑ e : Fin m, if dst e = p then r.flow e else 0 := by
      have hsplit : ∀ e : Fin m, (if dst e = p then (if e = e0 then (-1 : ℤ) else 0) + r.flow e else 0) =
          (if e = e0 then (if dst e = p then (-1 : ℤ) else 0) else 0) +
          (if dst e = p then r.flow e else 0) := by
        intro e; by_cases he : e = e0
        · subst he; by_cases hdp : dst e = p <;> simp [hdp]
        · simp [he]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Walk.flow]
    rw [hs, hd, h1, h2]
    split_ifs at ih ⊢ <;> linarith

lemma Walk.flow_closed_circ {h m : ℕ} {src dst : Fin m → Fin (h + 1)} {x : Fin (h + 1)}
    (w : Walk src dst x x) :
    ∀ p : Fin (h + 1),
      (∑ e : Fin m, if src e = p then w.flow e else 0) =
      ∑ e : Fin m, if dst e = p then w.flow e else 0 := by
  intro p
  have hdiv := w.flow_div p
  linarith

lemma exists_walk_of_rtg {h m : ℕ} (src dst : Fin m → Fin (h + 1)) {x y : Fin (h + 1)}
    (hrtg : Relation.ReflTransGen
      (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) x y) :
    Nonempty (Walk src dst x y) := by
  induction hrtg with
  | refl => exact ⟨.nil x⟩
  | tail _ hstep ih =>
    obtain ⟨w⟩ := ih
    rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨w.append (.fwd e h1 h2 (.nil _))⟩
    · exact ⟨w.append (.bwd e h2 h1 (.nil _))⟩

def stepFn {h m : ℕ} (src dst : Fin m → Fin (h + 1)) (f : Fin (h + 1) → Fin 3) (e : Fin m) : ℤ :=
  if ((f (src e)).val + 1) % 3 = (f (dst e)).val then 1 else -1

lemma stepFn_spec (a b : Fin 3) (hab : a ≠ b) :
    let s : ℤ := if (a.val + 1) % 3 = b.val then 1 else -1
    (s = 1 ∨ s = -1) ∧ ((a.val : ℤ) + s - (b.val : ℤ)) % 3 = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all

lemma stepFn_eq_of_mod3 (a b : Fin 3) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hmod : ((a.val : ℤ) + s - (b.val : ℤ)) % 3 = 0) :
    a ≠ b ∧ (if (a.val + 1) % 3 = b.val then (1 : ℤ) else -1) = s := by
  rcases hs with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp_all

lemma coboundary_circ_zero {h m : ℕ} (src dst : Fin m → Fin (h + 1))
    (d : Fin (h + 1) → ℤ) (z : Fin m → ℤ)
    (hcirc : ∀ p : Fin (h + 1),
      (∑ e : Fin m, if src e = p then z e else 0) =
      ∑ e : Fin m, if dst e = p then z e else 0) :
    ∑ e : Fin m, z e * (d (dst e) - d (src e)) = 0 := by
  have h1 : ∑ e : Fin m, z e * (d (dst e) - d (src e)) =
      (∑ e : Fin m, z e * d (dst e)) - (∑ e : Fin m, z e * d (src e)) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  rw [h1]
  have hdst : ∑ e : Fin m, z e * d (dst e) =
      ∑ p : Fin (h + 1), d p * (∑ e : Fin m, if dst e = p then z e else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    have : ∀ p : Fin (h + 1), d p * (if dst e = p then z e else 0) =
        if p = dst e then z e * d p else 0 := by
      intro p; by_cases hp : p = dst e <;> simp [hp, eq_comm, mul_comm]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsrc : ∑ e : Fin m, z e * d (src e) =
      ∑ p : Fin (h + 1), d p * (∑ e : Fin m, if src e = p then z e else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    have : ∀ p : Fin (h + 1), d p * (if src e = p then z e else 0) =
        if p = src e then z e * d p else 0 := by
      intro p; by_cases hp : p = src e <;> simp [hp, eq_comm, mul_comm]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hdst, hsrc]
  have heq : (∑ p : Fin (h + 1), d p * ∑ e : Fin m, if dst e = p then z e else 0) =
      ∑ p : Fin (h + 1), d p * ∑ e : Fin m, if src e = p then z e else 0 := by
    apply Finset.sum_congr rfl; intro p _; rw [hcirc p]
  linarith

lemma min_step_valid (s0 s1 s2 a1 b1 a2 b2 : ℤ)
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (ha1 : a1 % 2 = 0) (ha2 : a2 % 2 = 0)
    (hd1 : b1 - a1 = s1 - s0) (hd2 : b2 - a2 = s2 - s0) :
    let sm := s0 + (min b1 b2 - min a1 a2)
    sm = 1 ∨ sm = -1 := by
  dsimp only
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
    simp only [min_def] <;> split_ifs <;> omega

lemma exists_lift {h m : ℕ} (src dst : Fin m → Fin (h + 1)) (u : Fin (h + 1))
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen
      (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 x)
    (f f0 : Fin (h + 1) → Fin 3)
    (hpf : ∀ e, f (src e) ≠ f (dst e)) (hpf0 : ∀ e, f0 (src e) ≠ f0 (dst e))
    (hwind : ∀ z : Fin m → ℤ,
      (∀ p, (∑ e, if src e = p then z e else 0) = ∑ e, if dst e = p then z e else 0) →
      (∑ e, z e * stepFn src dst f e) = ∑ e, z e * stepFn src dst f0 e)
    (c0 : ℤ) (hc0_even : c0 % 2 = 0)
    (hc0_mod3 : (c0 - ((f u).val : ℤ) + ((f0 u).val : ℤ)) % 3 = 0) :
    ∃ d : Fin (h + 1) → ℤ,
      d u = c0 ∧
      (∀ x, d x % 2 = 0) ∧
      (∀ x, (d x - ((f x).val : ℤ) + ((f0 x).val : ℤ)) % 3 = 0) ∧
      (∀ e, d (dst e) - d (src e) = stepFn src dst f e - stepFn src dst f0 e) := by
  have hex : ∀ x : Fin (h + 1), Nonempty (Walk src dst u x) := by
    intro x
    obtain ⟨wu⟩ := exists_walk_of_rtg src dst (hconn u)
    obtain ⟨wx⟩ := exists_walk_of_rtg src dst (hconn x)
    exact ⟨wu.rev.append wx⟩
  let d : Fin (h + 1) → ℤ := fun x =>
    c0 + ∑ e : Fin m, (Classical.choice (hex x)).flow e * (stepFn src dst f e - stepFn src dst f0 e)
  have hwalk_eq : ∀ {x : Fin (h + 1)} (w : Walk src dst u x),
      d x = c0 + ∑ e : Fin m, w.flow e * (stepFn src dst f e - stepFn src dst f0 e) := by
    intro x w
    dsimp only [d]
    congr 1
    let w0 := Classical.choice (hex x)
    let wc : Walk src dst u u := w0.append w.rev
    have hzc := hwind wc.flow wc.flow_closed_circ
    have hdiff : ∑ e : Fin m, wc.flow e * (stepFn src dst f e - stepFn src dst f0 e) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    have hflow : ∀ e : Fin m, wc.flow e = w0.flow e - w.flow e := by
      intro e; simp [wc, Walk.flow_append, Walk.flow_rev, sub_eq_add_neg]
    simp_rw [hflow, sub_mul, Finset.sum_sub_distrib] at hdiff
    linarith
  have hdu : d u = c0 := by
    rw [hwalk_eq (.nil u)]; simp [Walk.flow]
  have hedge : ∀ e0 : Fin m, d (dst e0) - d (src e0) = stepFn src dst f e0 - stepFn src dst f0 e0 := by
    intro e0
    obtain ⟨w⟩ := hex (src e0)
    have h1 := hwalk_eq w
    have h2 := hwalk_eq (w.append (.fwd e0 rfl rfl (.nil _)))
    rw [h2, h1]
    have hfl : ∀ e : Fin m, (w.append (.fwd e0 rfl rfl (.nil _))).flow e =
        w.flow e + (if e = e0 then 1 else 0) := by
      intro e; simp [Walk.flow_append, Walk.flow]
    simp_rw [hfl, add_mul, Finset.sum_add_distrib]
    have hsingle : (∑ e : Fin m, (if e = e0 then (1 : ℤ) else 0) *
        (stepFn src dst f e - stepFn src dst f0 e)) =
        stepFn src dst f e0 - stepFn src dst f0 e0 := by
      have : ∀ e : Fin m, (if e = e0 then (1 : ℤ) else 0) *
          (stepFn src dst f e - stepFn src dst f0 e) =
          if e = e0 then stepFn src dst f e - stepFn src dst f0 e else 0 := by
        intro e; by_cases he : e = e0 <;> simp [he]
      simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linarith
  have heven_edge : ∀ e : Fin m, (stepFn src dst f e - stepFn src dst f0 e) % 2 = 0 := by
    intro e
    have h1 := (stepFn_spec (f (src e)) (f (dst e)) (hpf e)).1
    have h2 := (stepFn_spec (f0 (src e)) (f0 (dst e)) (hpf0 e)).1
    change (stepFn src dst f e = 1 ∨ stepFn src dst f e = -1) at h1
    change (stepFn src dst f0 e = 1 ∨ stepFn src dst f0 e = -1) at h2
    omega
  have hmod3_edge : ∀ e : Fin m,
      ((stepFn src dst f e - stepFn src dst f0 e) -
        (((f (dst e)).val : ℤ) - ((f (src e)).val : ℤ)) +
        (((f0 (dst e)).val : ℤ) - ((f0 (src e)).val : ℤ))) % 3 = 0 := by
    intro e
    have h1 := (stepFn_spec (f (src e)) (f (dst e)) (hpf e)).2
    have h2 := (stepFn_spec (f0 (src e)) (f0 (dst e)) (hpf0 e)).2
    change (((f (src e)).val : ℤ) + stepFn src dst f e - ((f (dst e)).val : ℤ)) % 3 = 0 at h1
    change (((f0 (src e)).val : ℤ) + stepFn src dst f0 e - ((f0 (dst e)).val : ℤ)) % 3 = 0 at h2
    omega
  have hwalk_props : ∀ {x y : Fin (h + 1)} (w : Walk src dst x y),
      (d x % 2 = 0 → d y % 2 = 0) ∧
      ((d x - ((f x).val : ℤ) + ((f0 x).val : ℤ)) % 3 = 0 →
       (d y - ((f y).val : ℤ) + ((f0 y).val : ℤ)) % 3 = 0) := by
    intro x y w
    induction w with
    | nil _ => exact ⟨id, id⟩
    | fwd e h1 h2 r ih =>
      have he := hedge e; rw [h1, h2] at he
      have hev := heven_edge e
      have hm3 := hmod3_edge e; rw [h1, h2] at hm3
      exact ⟨fun hx => ih.1 (by omega), fun hx => ih.2 (by omega)⟩
    | bwd e h1 h2 r ih =>
      have he := hedge e; rw [h1, h2] at he
      have hev := heven_edge e
      have hm3 := hmod3_edge e; rw [h1, h2] at hm3
      exact ⟨fun hx => ih.1 (by omega), fun hx => ih.2 (by omega)⟩
  refine ⟨d, hdu, ?_, ?_, hedge⟩
  · intro x; obtain ⟨w⟩ := hex x; exact (hwalk_props w).1 (by rw [hdu]; exact hc0_even)
  · intro x; obtain ⟨w⟩ := hex x; exact (hwalk_props w).2 (by rw [hdu]; exact hc0_mod3)

lemma forward_1857 (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3))
    (h m : ℕ) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
    (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool)
    (hconn : ∀ x : Fin (h + 1), Relation.ReflTransGen
      (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 x)
    (hpg : ∀ e, g (src e) ≠ g (dst e))
    (hreal : ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
      ∃ f : Fin (h + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ x, A x (f x) = true) ∧
        f u = a ∧ f v = b ∧
        ∀ z : Fin m → ℤ,
          (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
          (∑ e, z e * stepFn src dst f e) = ∑ e, z e * stepFn src dst g e) :
    S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a + c := by
  by_cases hcard : S.card ≤ 2
  · left; exact hcard
  · right
    have hSuniv : ∀ a : Fin 3, a ∈ S := by
      have h3 : S.card = 3 := by
        have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
        omega
      have hEq : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h3)
      intro a; rw [hEq]; exact Finset.mem_univ a
    obtain ⟨f0, hpf0, hAf0, hf0u, hf0v, hwf0⟩ := (hreal 0 (σ 0)).mp ⟨hSuniv 0, rfl⟩
    obtain ⟨f1, hpf1, hAf1, hf1u, hf1v, hwf1⟩ := (hreal 1 (σ 1)).mp ⟨hSuniv 1, rfl⟩
    obtain ⟨f2, hpf2, hAf2, hf2u, hf2v, hwf2⟩ := (hreal 2 (σ 2)).mp ⟨hSuniv 2, rfl⟩
    have hmono : ∀ (fa fb : Fin (h + 1) → Fin 3) (da db : Fin (h + 1) → ℤ),
        (∀ x, A x (fa x) = true) → (∀ x, A x (fb x) = true) →
        (∀ e, fa (src e) ≠ fa (dst e)) → (∀ e, fb (src e) ≠ fb (dst e)) →
        (∀ x, da x % 2 = 0) → (∀ x, db x % 2 = 0) →
        (∀ x, (da x - ((fa x).val : ℤ) + ((f0 x).val : ℤ)) % 3 = 0) →
        (∀ x, (db x - ((fb x).val : ℤ) + ((f0 x).val : ℤ)) % 3 = 0) →
        (∀ e, da (dst e) - da (src e) = stepFn src dst fa e - stepFn src dst f0 e) →
        (∀ e, db (dst e) - db (src e) = stepFn src dst fb e - stepFn src dst f0 e) →
        fa v = σ (fa u) → fb v = σ (fb u) → fa u ≠ fb u → da u < db u → da v < db v := by
      intro fa fb da db hAa hAb hpa hpb heva hevb hm3a hm3b hea heb hvfa hvfb hne hu
      let dm : Fin (h + 1) → ℤ := fun x => min (da x) (db x)
      let fm : Fin (h + 1) → Fin 3 := fun x => if da x ≤ db x then fa x else fb x
      have hAm : ∀ x, A x (fm x) = true := by
        intro x; dsimp only [fm]; split_ifs
        · exact hAa x
        · exact hAb x
      have hdm_mod3 : ∀ x, (dm x - ((fm x).val : ℤ) + ((f0 x).val : ℤ)) % 3 = 0 := by
        intro x; dsimp only [dm, fm]; simp only [min_def]; split_ifs
        · exact hm3a x
        · exact hm3b x
      have hpm_step : ∀ e : Fin m, fm (src e) ≠ fm (dst e) ∧
          stepFn src dst fm e = stepFn src dst f0 e + (dm (dst e) - dm (src e)) := by
        intro e
        have hs0 := (stepFn_spec (f0 (src e)) (f0 (dst e)) (hpf0 e)).1
        have hsa := (stepFn_spec (fa (src e)) (fa (dst e)) (hpa e)).1
        have hsb := (stepFn_spec (fb (src e)) (fb (dst e)) (hpb e)).1
        have hms := min_step_valid (stepFn src dst f0 e) (stepFn src dst fa e) (stepFn src dst fb e)
          (da (src e)) (da (dst e)) (db (src e)) (db (dst e))
          hs0 hsa hsb (heva (src e)) (hevb (src e)) (hea e) (heb e)
        have hm0 := (stepFn_spec (f0 (src e)) (f0 (dst e)) (hpf0 e)).2
        change (((f0 (src e)).val : ℤ) + stepFn src dst f0 e - ((f0 (dst e)).val : ℤ)) % 3 = 0 at hm0
        have hm3s := hdm_mod3 (src e)
        have hm3d := hdm_mod3 (dst e)
        have hmod : (((fm (src e)).val : ℤ) + (stepFn src dst f0 e + (dm (dst e) - dm (src e))) -
            ((fm (dst e)).val : ℤ)) % 3 = 0 := by omega
        exact stepFn_eq_of_mod3 (fm (src e)) (fm (dst e))
          (stepFn src dst f0 e + (dm (dst e) - dm (src e))) hms hmod
      have hwm : ∀ z : Fin m → ℤ,
          (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
          (∑ e, z e * stepFn src dst fm e) = ∑ e, z e * stepFn src dst g e := by
        intro z hcz
        have h1 : (∑ e, z e * stepFn src dst fm e) =
            (∑ e, z e * stepFn src dst f0 e) + ∑ e, z e * (dm (dst e) - dm (src e)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro e _
          rw [(hpm_step e).2]; ring
        rw [h1, coboundary_circ_zero src dst dm z hcz, add_zero, hwf0 z hcz]
      have hmem := (hreal (fm u) (fm v)).mpr ⟨fm, fun e => (hpm_step e).1, hAm, rfl, rfl, hwm⟩
      have hfmu : fm u = fa u := by dsimp only [fm]; rw [if_pos (le_of_lt hu)]
      rw [hfmu] at hmem
      have hfmv : fm v = fa v := by rw [hmem.2, hvfa]
      by_contra hnot
      push_neg at hnot
      have hneq_v : fa v ≠ fb v := by rw [hvfa, hvfb]; exact fun heq => hne (σ.injective heq)
      by_cases heqv : da v = db v
      · have h1 := hm3a v; have h2 := hm3b v; rw [heqv] at h1
        have hval : (fa v).val = (fb v).val := by
          have ha3 := (fa v).isLt; have hb3 := (fb v).isLt; omega
        exact hneq_v (Fin.ext hval)
      · have hlt : db v < da v := lt_of_le_of_ne hnot (Ne.symm heqv)
        have hfmv2 : fm v = fb v := by dsimp only [fm]; rw [if_neg (not_le.mpr hlt)]
        exact hneq_v (hfmv.symm.trans hfmv2)
    have hwf0' : ∀ z : Fin m → ℤ,
        (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
        (∑ e, z e * stepFn src dst f0 e) = ∑ e, z e * stepFn src dst f0 e := fun _ _ => rfl
    have hwf1' : ∀ z : Fin m → ℤ,
        (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
        (∑ e, z e * stepFn src dst f1 e) = ∑ e, z e * stepFn src dst f0 e := by
      intro z hz; rw [hwf1 z hz, hwf0 z hz]
    have hwf2' : ∀ z : Fin m → ℤ,
        (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
        (∑ e, z e * stepFn src dst f2 e) = ∑ e, z e * stepFn src dst f0 e := by
      intro z hz; rw [hwf2 z hz, hwf0 z hz]
    obtain ⟨d0, hd0u, hd0ev, hd0m3, hd0e⟩ := exists_lift src dst u hconn f0 f0 hpf0 hpf0 hwf0' 0
      (by omega) (by rw [hf0u]; simp)
    obtain ⟨d2, hd2u, hd2ev, hd2m3, hd2e⟩ := exists_lift src dst u hconn f2 f0 hpf2 hpf0 hwf2' 2
      (by omega) (by rw [hf2u, hf0u]; simp)
    obtain ⟨d1, hd1u, hd1ev, hd1m3, hd1e⟩ := exists_lift src dst u hconn f1 f0 hpf1 hpf0 hwf1' 4
      (by omega) (by rw [hf1u, hf0u]; simp)
    let d0' : Fin (h + 1) → ℤ := fun x => d0 x + 6
    have hd0'u : d0' u = 6 := by simp [d0', hd0u]
    have hd0'ev : ∀ x, d0' x % 2 = 0 := fun x => by dsimp only [d0']; have := hd0ev x; omega
    have hd0'm3 : ∀ x, (d0' x - ((f0 x).val : ℤ) + ((f0 x).val : ℤ)) % 3 = 0 := fun x => by
      dsimp only [d0']; have := hd0m3 x; omega
    have hd0'e : ∀ e, d0' (dst e) - d0' (src e) = stepFn src dst f0 e - stepFn src dst f0 e := fun e => by
      dsimp only [d0']; have := hd0e e; omega
    have hlt1 : d0 v < d2 v := hmono f0 f2 d0 d2 hAf0 hAf2 hpf0 hpf2 hd0ev hd2ev hd0m3 hd2m3 hd0e hd2e
      (by rw [hf0u, hf0v]) (by rw [hf2u, hf2v]) (by rw [hf0u, hf2u]; decide) (by omega)
    have hlt2 : d2 v < d1 v := hmono f2 f1 d2 d1 hAf2 hAf1 hpf2 hpf1 hd2ev hd1ev hd2m3 hd1m3 hd2e hd1e
      (by rw [hf2u, hf2v]) (by rw [hf1u, hf1v]) (by rw [hf2u, hf1u]; decide) (by omega)
    have hlt3 : d1 v < d0 v + 6 := hmono f1 f0 d1 d0' hAf1 hAf0 hpf1 hpf0 hd1ev hd0'ev hd1m3 hd0'm3 hd1e hd0'e
      (by rw [hf1u, hf1v]) (by rw [hf0u, hf0v]) (by rw [hf1u, hf0u]; decide) (by omega)
    have hev0 := hd0ev v; have hev2 := hd2ev v; have hev1 := hd1ev v
    have hd2_eq : d2 v = d0 v + 2 := by omega
    have hd1_eq : d1 v = d0 v + 4 := by omega
    have hm0 := hd0m3 v; have hm2 := hd2m3 v; have hm1 := hd1m3 v
    rw [hf0v] at hm0 hm2 hm1
    rw [hf2v, hd2_eq] at hm2
    rw [hf1v, hd1_eq] at hm1
    refine ⟨σ 0, fun a => ?_⟩
    fin_cases a
    · simp
    · have h1v := (σ 1).isLt; have h0v := (σ 0).isLt
      have hs1 : (σ 1).val = (1 + (σ 0).val) % 3 := by omega
      exact Fin.ext (by simpa [Fin.val_add] using hs1)
    · have h2v := (σ 2).isLt; have h0v := (σ 0).isLt
      have hs2 : (σ 2).val = (2 + (σ 0).val) % 3 := by omega
      exact Fin.ext (by simpa [Fin.val_add] using hs2)

lemma backward_shift (S : Finset (Fin 3)) (c : Fin 3) :
    ∃ (h m : ℕ) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
      (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
      (∀ x : Fin (h + 1), Relation.ReflTransGen
        (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 x) ∧
      (∀ e, g (src e) ≠ g (dst e)) ∧
      ∀ a b : Fin 3, (a ∈ S ∧ b = a + c) ↔
        ∃ f : Fin (h + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ x, A x (f x) = true) ∧
          f u = a ∧ f v = b ∧
          ∀ z : Fin m → ℤ,
            (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
            (∑ e, z e * stepFn src dst f e) = ∑ e, z e * stepFn src dst g e := by
  refine ⟨2, 3, ![0, 1, 2], ![1, 2, 0], 0, c, ![0, 1, 2],
    fun x col => if x = 0 then decide (col ∈ S) else true, ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩) ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · intro e; fin_cases e <;> decide
  · intro a b
    constructor
    · rintro ⟨haS, rfl⟩
      refine ⟨fun x => a + x, ?_, ?_, ?_, ?_, ?_⟩
      · intro e; fin_cases e <;> fin_cases a <;> decide
      · intro x; fin_cases x <;> simp [haS]
      · simp
      · rfl
      · intro z _
        apply Finset.sum_congr rfl; intro e _
        congr 1
        fin_cases e <;> fin_cases a <;> decide
    · rintro ⟨f, hpf, hAf, hfu, hfv, hwf⟩
      have hcirc1 : ∀ x : Fin 3,
          (∑ e : Fin 3, if (![0, 1, 2] : Fin 3 → Fin 3) e = x then (1 : ℤ) else 0) =
          ∑ e : Fin 3, if (![1, 2, 0] : Fin 3 → Fin 3) e = x then (1 : ℤ) else 0 := by
        intro x; fin_cases x <;> decide
      have hsum := hwf (fun _ => 1) hcirc1
      have haS : a ∈ S := by
        have := hAf 0
        rw [hfu] at this
        simpa using this
      have hstep_all : f 1 = a + 1 ∧ f 2 = a + 2 := by
        have h01 : f 0 ≠ f 1 := hpf 0
        have h12 : f 1 ≠ f 2 := hpf 1
        have h20 : f 2 ≠ f 0 := hpf 2
        rw [hfu] at h01 h20
        have hsum' : (if (a.val + 1) % 3 = (f 1).val then (1 : ℤ) else -1) +
            (if ((f 1).val + 1) % 3 = (f 2).val then (1 : ℤ) else -1) +
            (if ((f 2).val + 1) % 3 = a.val then (1 : ℤ) else -1) = 3 := by
          rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
          have hr : (1 : ℤ) * stepFn ![0, 1, 2] ![1, 2, 0] ![0, 1, 2] 0 +
              1 * stepFn ![0, 1, 2] ![1, 2, 0] ![0, 1, 2] 1 +
              1 * stepFn ![0, 1, 2] ![1, 2, 0] ![0, 1, 2] 2 = 3 := by decide
          rw [hr] at hsum
          change 1 * (if ((f 0).val + 1) % 3 = (f 1).val then (1 : ℤ) else -1) +
            1 * (if ((f 1).val + 1) % 3 = (f 2).val then (1 : ℤ) else -1) +
            1 * (if ((f 2).val + 1) % 3 = (f 0).val then (1 : ℤ) else -1) = 3 at hsum
          rw [hfu] at hsum
          linarith
        generalize hf1 : f 1 = x1 at h01 h12 hsum'
        generalize hf2 : f 2 = x2 at h12 h20 hsum'
        revert h01 h12 h20 hsum'
        fin_cases a <;> fin_cases x1 <;> fin_cases x2 <;> decide
      refine ⟨haS, ?_⟩
      rw [← hfv]
      fin_cases c
      · simpa using hfu
      · exact hstep_all.1
      · exact hstep_all.2

lemma backward_empty :
    ∃ (h m : ℕ) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
      (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
      (∀ x : Fin (h + 1), Relation.ReflTransGen
        (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 x) ∧
      (∀ e, g (src e) ≠ g (dst e)) ∧
      ∀ a b : Fin 3, False ↔
        ∃ f : Fin (h + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ x, A x (f x) = true) ∧
          f u = a ∧ f v = b ∧
          ∀ z : Fin m → ℤ,
            (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
            (∑ e, z e * stepFn src dst f e) = ∑ e, z e * stepFn src dst g e := by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, 0, 0, fun _ => 0, fun _ _ => false, ?_, ?_, ?_⟩
  · intro x; fin_cases x; exact Relation.ReflTransGen.refl
  · intro e; exact Fin.elim0 e
  · intro a b; constructor
    · intro h; exact False.elim h
    · rintro ⟨f, _, hAf, _, _, _⟩; have := hAf 0; simp at this

lemma backward_pair_reflect (a0 a1 c : Fin 3) (hne : a0 ≠ a1) :
    ∃ (h m : ℕ) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
      (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
      (∀ x : Fin (h + 1), Relation.ReflTransGen
        (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 x) ∧
      (∀ e, g (src e) ≠ g (dst e)) ∧
      ∀ a b : Fin 3, ((a = a0 ∧ b = a1 + c) ∨ (a = a1 ∧ b = a0 + c)) ↔
        ∃ f : Fin (h + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ x, A x (f x) = true) ∧
          f u = a ∧ f v = b ∧
          ∀ z : Fin m → ℤ,
            (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
            (∑ e, z e * stepFn src dst f e) = ∑ e, z e * stepFn src dst g e := by
  let src : Fin 4 → Fin 4 := ![0, 1, 2, 3]
  let dst : Fin 4 → Fin 4 := ![1, 2, 3, 1]
  let v : Fin 4 := if c = 0 then 1 else if c = 1 then 2 else 3
  let g : Fin 4 → Fin 3 := ![a0, a1, a1 + 1, a1 + 2]
  let A : Fin 4 → Fin 3 → Bool := fun x col =>
    if x = 0 ∨ x = 1 then decide (col = a0 ∨ col = a1) else true
  refine ⟨3, 4, src, dst, 0, v, g, A, ?_, ?_, ?_⟩
  · intro x
    fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩) ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩) ⟨1, Or.inl ⟨rfl, rfl⟩⟩)
        ⟨2, Or.inl ⟨rfl, rfl⟩⟩
  · intro e
    fin_cases e <;> fin_cases a0 <;> fin_cases a1 <;> simp_all [src, dst, g]
  · intro a b
    have hcirc_z0 : ∀ z : Fin 4 → ℤ,
        (∀ x : Fin 4, (∑ e : Fin 4, if src e = x then z e else 0) =
          ∑ e : Fin 4, if dst e = x then z e else 0) → z 0 = 0 := by
      intro z hz
      have h0 := hz 0
      simpa [src, dst, Fin.sum_univ_four] using h0
    constructor
    · intro hor
      rcases hor with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨![a0, a1, a1 + 1, a1 + 2], ?_, ?_, ha.symm, ?_, ?_⟩
        · intro e; fin_cases e <;> fin_cases a0 <;> fin_cases a1 <;> simp_all [src, dst]
        · intro x; fin_cases x <;> simp [A]
        · rw [hb]; fin_cases c <;> simp [v]
        · intro z _; rfl
      · refine ⟨![a1, a0, a0 + 1, a0 + 2], ?_, ?_, ha.symm, ?_, ?_⟩
        · intro e; fin_cases e <;> fin_cases a0 <;> fin_cases a1 <;> simp_all [src, dst]
        · intro x; fin_cases x <;> simp [A]
        · rw [hb]; fin_cases c <;> simp [v]
        · intro z hz
          have hz0 := hcirc_z0 z hz
          simp only [Fin.sum_univ_four, hz0, zero_mul, zero_add]
          have h1 : stepFn src dst ![a1, a0, a0 + 1, a0 + 2] 1 = stepFn src dst g 1 := by
            dsimp only [stepFn, src, dst, g]; fin_cases a0 <;> fin_cases a1 <;> decide
          have h2 : stepFn src dst ![a1, a0, a0 + 1, a0 + 2] 2 = stepFn src dst g 2 := by
            dsimp only [stepFn, src, dst, g]; fin_cases a0 <;> fin_cases a1 <;> decide
          have h3 : stepFn src dst ![a1, a0, a0 + 1, a0 + 2] 3 = stepFn src dst g 3 := by
            dsimp only [stepFn, src, dst, g]; fin_cases a0 <;> fin_cases a1 <;> decide
          rw [h1, h2, h3]
    · rintro ⟨f, hpf, hAf, hfu, hfv, hwf⟩
      have ha01 : a = a0 ∨ a = a1 := by
        have := hAf 0; rw [hfu] at this; simpa [A] using this
      have hf1_01 : f 1 = a0 ∨ f 1 = a1 := by
        have := hAf 1; simpa [A] using this
      have h01 : f 0 ≠ f 1 := hpf 0
      rw [hfu] at h01
      have hcirc1 : ∀ x : Fin 4,
          (∑ e : Fin 4, if src e = x then (![0, 1, 1, 1] : Fin 4 → ℤ) e else 0) =
          ∑ e : Fin 4, if dst e = x then (![0, 1, 1, 1] : Fin 4 → ℤ) e else 0 := by
        intro x; fin_cases x <;> decide
      have hsum := hwf ![0, 1, 1, 1] hcirc1
      have hsum_g : stepFn src dst g 1 + stepFn src dst g 2 + stepFn src dst g 3 = 3 := by
        dsimp only [stepFn, src, dst, g]; fin_cases a0 <;> fin_cases a1 <;> decide
      have hsum_f : stepFn src dst f 1 + stepFn src dst f 2 + stepFn src dst f 3 = 3 := by
        have h1 : (∑ e : Fin 4, (![0, 1, 1, 1] : Fin 4 → ℤ) e * stepFn src dst f e) =
            stepFn src dst f 1 + stepFn src dst f 2 + stepFn src dst f 3 := by
          simp [Fin.sum_univ_four, add_assoc]
        have h2 : (∑ e : Fin 4, (![0, 1, 1, 1] : Fin 4 → ℤ) e * stepFn src dst g e) =
            stepFn src dst g 1 + stepFn src dst g 2 + stepFn src dst g 3 := by
          simp [Fin.sum_univ_four, add_assoc]
        linarith
      have hcyc : f 2 = f 1 + 1 ∧ f 3 = f 1 + 2 := by
        have h12 : f 1 ≠ f 2 := hpf 1
        have h23 : f 2 ≠ f 3 := hpf 2
        have h31 : f 3 ≠ f 1 := hpf 3
        have hsf : (if ((f 1).val + 1) % 3 = (f 2).val then (1 : ℤ) else -1) +
            (if ((f 2).val + 1) % 3 = (f 3).val then (1 : ℤ) else -1) +
            (if ((f 3).val + 1) % 3 = (f 1).val then (1 : ℤ) else -1) = 3 := hsum_f
        generalize hf1 : f 1 = x1 at h12 h31 hsf
        generalize hf2 : f 2 = x2 at h12 h23 hsf
        generalize hf3 : f 3 = x3 at h23 h31 hsf
        revert h12 h23 h31 hsf
        fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide
      have hfv_eq : f v = f 1 + c := by
        fin_cases c <;> simp [v, hcyc.1, hcyc.2]
      rcases ha01 with rfl | rfl
      · left; refine ⟨rfl, ?_⟩
        have hf1 : f 1 = a1 := by rcases hf1_01 with h1 | h1; exact absurd h1.symm h01; exact h1
        rw [← hfv, hfv_eq, hf1]
      · right; refine ⟨rfl, ?_⟩
        have hf1 : f 1 = a0 := by rcases hf1_01 with h1 | h1; exact h1; exact absurd h1.symm h01
        rw [← hfv, hfv_eq, hf1]

lemma main_1857 (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3)) :
    (∃ (h m : ℕ) (src dst : Fin m → Fin (h + 1)) (u v : Fin (h + 1))
        (g : Fin (h + 1) → Fin 3) (A : Fin (h + 1) → Fin 3 → Bool),
      (∀ x : Fin (h + 1), Relation.ReflTransGen
        (fun a b => ∃ e, (src e = a ∧ dst e = b) ∨ (src e = b ∧ dst e = a)) 0 x) ∧
      (∀ e, g (src e) ≠ g (dst e)) ∧
      ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
        ∃ f : Fin (h + 1) → Fin 3, (∀ e, f (src e) ≠ f (dst e)) ∧ (∀ x, A x (f x) = true) ∧
          f u = a ∧ f v = b ∧
          ∀ z : Fin m → ℤ,
            (∀ x, (∑ e, if src e = x then z e else 0) = ∑ e, if dst e = x then z e else 0) →
            (∑ e, z e * stepFn src dst f e) = ∑ e, z e * stepFn src dst g e)
    ↔ S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a + c := by
  constructor
  · rintro ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩
    exact forward_1857 σ S h m src dst u v g A hconn hpg hreal
  · intro hr
    rcases hr with hcard | ⟨c, hc⟩
    · by_cases h0 : S.card = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        subst hSe
        obtain ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩ := backward_empty
        exact ⟨h, m, src, dst, u, v, g, A, hconn, hpg, fun a b => by simpa using hreal a b⟩
      · by_cases h1 : S.card = 1
        · obtain ⟨a0, rfl⟩ := Finset.card_eq_one.mp h1
          obtain ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩ := backward_shift {a0} (σ a0 - a0)
          refine ⟨h, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
          rw [← hreal a b]
          constructor
          · rintro ⟨ha, rfl⟩
            have ha' : a = a0 := Finset.mem_singleton.mp ha
            subst ha'; exact ⟨Finset.mem_singleton_self _, by abel⟩
          · rintro ⟨ha, rfl⟩
            have ha' : a = a0 := Finset.mem_singleton.mp ha
            subst ha'; exact ⟨Finset.mem_singleton_self _, by abel⟩
        · have h2 : S.card = 2 := by omega
          obtain ⟨a0, a1, hne, rfl⟩ := Finset.card_eq_two.mp h2
          by_cases hshift : σ a1 - σ a0 = a1 - a0
          · obtain ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩ := backward_shift {a0, a1} (σ a0 - a0)
            refine ⟨h, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
            rw [← hreal a b]
            constructor
            · rintro ⟨ha, rfl⟩
              refine ⟨ha, ?_⟩
              rcases Finset.mem_insert.mp ha with rfl | ha1
              · abel
              · rw [Finset.mem_singleton.mp ha1]
                have h := congrArg (· + σ a0) hshift
                simp only [sub_add_cancel] at h
                rw [h]; abel
            · rintro ⟨ha, rfl⟩
              refine ⟨ha, ?_⟩
              rcases Finset.mem_insert.mp ha with rfl | ha1
              · abel
              · rw [Finset.mem_singleton.mp ha1]
                have h := congrArg (· + σ a0) hshift
                simp only [sub_add_cancel] at h
                rw [h]; abel
          · have hrefl : σ a0 - a1 = σ a1 - a0 := by
              have hne_b : σ a0 ≠ σ a1 := fun h => hne (σ.injective h)
              generalize hb0 : σ a0 = b0 at hshift hne_b
              generalize hb1 : σ a1 = b1 at hshift hne_b
              revert hne hshift hne_b
              fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;> decide
            obtain ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩ :=
              backward_pair_reflect a0 a1 (σ a0 - a1) hne
            refine ⟨h, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
            rw [← hreal a b]
            constructor
            · rintro ⟨ha, rfl⟩
              rcases Finset.mem_insert.mp ha with rfl | ha1
              · left; exact ⟨rfl, by abel⟩
              · rw [Finset.mem_singleton.mp ha1]
                right; refine ⟨rfl, ?_⟩
                rw [hrefl]; abel
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨Finset.mem_insert_self _ _, by abel⟩
              · refine ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
                rw [hrefl]; abel
    · obtain ⟨h, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩ := backward_shift S c
      refine ⟨h, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
      rw [← hreal a b, hc a]

end PEqualNP.Outside.L_lib_1857_aux

theorem PEqualNP.Outside.L_lib_1857 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (σ : Equiv.Perm (Fin 3)) (S : Finset (Fin 3)),
  (∃ (h m : Nat) (src dst : Fin m → Fin (h+1)) (u v : Fin (h+1))
      (g : Fin (h+1) → Fin 3) (A : Fin (h+1) → Fin 3 → Bool),
    let V := Fin (h+1)
    let adj := fun x y : V => ∃ e, (src e = x ∧ dst e = y) ∨ (src e = y ∧ dst e = x)
    let proper := fun f : V → Fin 3 => ∀ e, f (src e) ≠ f (dst e)
    let circ := fun (z : Fin m → Int) => ∀ x : V,
      (∑ e : Fin m, if src e = x then z e else 0) = ∑ e : Fin m, if dst e = x then z e else 0
    let step := fun (f : V → Fin 3) (e : Fin m) =>
      if ((f (src e)).val+1) % 3 = (f (dst e)).val then (1 : Int) else -1
    (∀ x : V, Relation.ReflTransGen adj 0 x) ∧ proper g ∧
    ∀ a b : Fin 3, (a ∈ S ∧ b = σ a) ↔
      ∃ f : V → Fin 3, proper f ∧ (∀ x, A x (f x) = true) ∧ f u = a ∧ f v = b ∧
        ∀ z, circ z → (∑ e : Fin m, z e * step f e) = ∑ e : Fin m, z e * step g e)
  ↔ S.card ≤ 2 ∨ ∃ c : Fin 3, ∀ a : Fin 3, σ a = a+c) := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro σ S
  have h := PEqualNP.Outside.L_lib_1857_aux.main_1857 σ S
  rw [← h]
  constructor
  · rintro ⟨hm, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩
    refine ⟨hm, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
    rw [hreal a b]
    have hstep : ∀ (f : Fin (hm + 1) → Fin 3) (e : Fin m),
        PEqualNP.Outside.L_lib_1857_aux.stepFn src dst f e =
          (if ((f (src e)).val + 1) % 3 = (f (dst e)).val then (1 : Int) else -1) := fun f e => by
      dsimp only [PEqualNP.Outside.L_lib_1857_aux.stepFn]; congr 1
    constructor
    · rintro ⟨f, hpf, hAf, hfu, hfv, hwf⟩
      refine ⟨f, hpf, hAf, hfu, hfv, fun z hz => ?_⟩
      simpa only [hstep] using hwf z (fun x => by convert hz x)
    · rintro ⟨f, hpf, hAf, hfu, hfv, hwf⟩
      refine ⟨f, hpf, hAf, hfu, hfv, fun z hz => ?_⟩
      simpa only [hstep] using hwf z (fun x => by convert hz x)
  · rintro ⟨hm, m, src, dst, u, v, g, A, hconn, hpg, hreal⟩
    refine ⟨hm, m, src, dst, u, v, g, A, hconn, hpg, fun a b => ?_⟩
    rw [hreal a b]
    have hstep : ∀ (f : Fin (hm + 1) → Fin 3) (e : Fin m),
        PEqualNP.Outside.L_lib_1857_aux.stepFn src dst f e =
          (if ((f (src e)).val + 1) % 3 = (f (dst e)).val then (1 : Int) else -1) := fun f e => by
      dsimp only [PEqualNP.Outside.L_lib_1857_aux.stepFn]; congr 1
    constructor
    · rintro ⟨f, hpf, hAf, hfu, hfv, hwf⟩
      refine ⟨f, hpf, hAf, hfu, hfv, fun z hz => ?_⟩
      simpa only [hstep] using hwf z (fun x => by convert hz x)
    · rintro ⟨f, hpf, hAf, hfu, hfv, hwf⟩
      refine ⟨f, hpf, hAf, hfu, hfv, fun z hz => ?_⟩
      simpa only [hstep] using hwf z (fun x => by convert hz x)
