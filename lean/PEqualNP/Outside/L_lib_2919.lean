import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2919_aux

namespace ThreePath

inductive Port (k m : ℕ)
  | red (i : Fin m) (lane : Bool)
  | blue (query : Bool) (j : Fin k) (lane : Bool)
  | pass (j : Fin k)
  | pad (i : Fin (k - 1))
  | pin
  | mid
  deriving DecidableEq

private abbrev Fixed (k : ℕ) := Unit ⊕ ((Bool × Fin k) × Bool)
private abbrev Moving (k m : ℕ) := (Fin m × Bool) ⊕ (Fin k ⊕ (Fin (k-1) ⊕ Unit))

private def portShape (k m : ℕ) : Port k m ≃ Fixed k ⊕ Moving k m where
  toFun
    | .pin => .inl (.inl ())
    | .blue u j b => .inl (.inr ((u, j), b))
    | .red i b => .inr (.inl (i, b))
    | .pass j => .inr (.inr (.inl j))
    | .pad i => .inr (.inr (.inr (.inl i)))
    | .mid => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (.inl ()) => .pin
    | .inl (.inr ((u, j), b)) => .blue u j b
    | .inr (.inl (i, b)) => .red i b
    | .inr (.inr (.inl j)) => .pass j
    | .inr (.inr (.inr (.inl i))) => .pad i
    | .inr (.inr (.inr (.inr ()))) => .mid
  left_inv p := by cases p <;> rfl
  right_inv
    | .inl (.inl ()) => rfl
    | .inl (.inr ((_, _), _)) => rfl
    | .inr (.inl (_, _)) => rfl
    | .inr (.inr (.inl _)) => rfl
    | .inr (.inr (.inr (.inl _))) => rfl
    | .inr (.inr (.inr (.inr ()))) => rfl

instance : Fintype (Port k m) := Fintype.ofEquiv _ (portShape k m).symm

def previous {k : ℕ} (π : Equiv.Perm (Fin k)) (i : Fin k) : Fin (k + 1) :=
  if hi : i.val = 0 then Fin.last k else (π ⟨i.val - 1, by omega⟩).castSucc

end ThreePath

namespace ThreePath

abbrev Vertex (n : ℕ) := Fin n ⊕ Fin n
abbrev Edge (n : ℕ) := Fin n × Fin n

def Joins {n : ℕ} (e : Edge n) (u v : Vertex n) : Prop :=
  (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

def Good {n : ℕ} (s t : Fin n) (D : Finset (Edge n)) : Prop :=
  ∃ (c p : Fin 3) (l r : Fin n → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

abbrev Positions (len : Fin 3 → ℕ) := (i : Fin 3) × Fin (len i + 1)
abbrev Steps (len : Fin 3 → ℕ) := (i : Fin 3) × Fin (len i)

def before {len : Fin 3 → ℕ} (z : Steps len) : Positions len := ⟨z.1, z.2.castSucc⟩
def after {len : Fin 3 → ℕ} (z : Steps len) : Positions len := ⟨z.1, z.2.succ⟩

theorem layout {n : ℕ} {len : Fin 3 → ℕ} (v : Positions len ↪ Vertex n) :
    ∃ f : Vertex n ≃ Fin (2 * n), ∀ z : Steps len,
      Nat.dist (f (v (before z))).val (f (v (after z))).val = 1 := by
  classical
  let base : Vertex n ≃ Fin (2 * n) := Fintype.equivFinOfCardEq (by simp [two_mul])
  let size := ∑ i, (len i + 1)
  have hsize : size ≤ 2 * n := by
    simpa [size, Fintype.card_sigma, two_mul] using Fintype.card_le_of_injective v v.injective
  let blk : Positions len ↪ Fin (2 * n) :=
    finSigmaFinEquiv.toEmbedding.trans (Fin.castLEEmb hsize)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun z => base (v z)) blk
    (base.injective.comp v.injective) blk.injective
  refine ⟨base.trans σ, fun z => ?_⟩
  simp only [Equiv.trans_apply, hσ]
  change Nat.dist (finSigmaFinEquiv (before z)).val (finSigmaFinEquiv (after z)).val = 1
  have h : (finSigmaFinEquiv (after z)).val = (finSigmaFinEquiv (before z)).val + 1 := by
    rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    rfl
  rw [h]
  simp [Nat.dist]

private theorem two_colors (c p a b : Fin 3) (hcp : c ≠ p) (ha : a ≠ c) (hb : b ≠ c)
    (hab : a ≠ b) : a ≠ p ↔ b = p := by
  revert c p a b
  decide

theorem good_iff {n : ℕ} {len : Fin 3 → ℕ} {s t : Fin n} {D : Finset (Edge n)}
    (v : Positions len ↪ Vertex n) (u w : Positions len)
    (hs : v u = Sum.inl s) (ht : v w = Sum.inr t)
    (listed : ∀ e ∈ D, ∃ z, Joins e (v (before z)) (v (after z)))
    (covered : ∀ z, ∃ e ∈ D, Joins e (v (before z)) (v (after z))) :
    Good s t D ↔ u.1 ≠ w.1 := by
  classical
  constructor
  · rintro ⟨c, p, l, r, hcp, hls, hrt, hc, hedge⟩
    let mark : Vertex n → Prop := Sum.elim (fun x => l x ≠ p) (fun x => r x = p)
    have step (z : Steps len) : mark (v (before z)) ↔ mark (v (after z)) := by
      obtain ⟨e, he, pair | pair⟩ := covered z
      · rw [pair.1, pair.2]
        exact two_colors c p _ _ hcp (hc _).1 (hc _).2 (hedge e he)
      · rw [pair.1, pair.2]
        exact (two_colors c p _ _ hcp (hc _).1 (hc _).2 (hedge e he)).symm
    have same (i : Fin 3) (j : Fin (len i + 1)) :
        mark (v ⟨i, 0⟩) ↔ mark (v ⟨i, j⟩) := by
      induction j using Fin.induction with
      | zero => rfl
      | succ p ih => exact ih.trans (step ⟨i, p⟩)
    rcases u with ⟨i, a⟩
    rcases w with ⟨j, b⟩
    intro h
    change i = j at h
    subst j
    have hm := (same i a).symm.trans (same i b)
    rw [hs, ht] at hm
    exact hrt (hm.mp hls)
  · intro h
    let home (x : Vertex n) : Prop := ∃ j, v ⟨u.1, j⟩ = x
    have inside (z : Positions len) : home (v z) ↔ u.1 = z.1 := by
      constructor
      · rintro ⟨j, hj⟩
        have e := congrArg (fun x : Positions len => x.1)
          (show (⟨u.1, j⟩ : Positions len) = z from v.injective hj)
        exact e
      · rcases z with ⟨i, j⟩
        rintro rfl
        exact ⟨j, rfl⟩
    have ms : home (Sum.inl s) := hs ▸ (inside u).mpr rfl
    have mt : ¬home (Sum.inr t) := ht ▸ fun hh => h ((inside w).mp hh)
    refine ⟨0, 1, fun x => if home (Sum.inl x) then 2 else 1,
      fun x => if home (Sum.inr x) then 1 else 2, by decide, by simp [ms], by simp [mt], ?_, ?_⟩
    · intro i
      constructor <;> dsimp only <;> split <;> decide
    · intro e he
      obtain ⟨z, pair⟩ := listed e he
      have hm := (inside (before z)).trans (inside (after z)).symm
      have eqv : home (Sum.inl e.1) ↔ home (Sum.inr e.2) := by
        rcases pair with h | h
        · simpa only [h.1, h.2] using hm
        · simpa only [h.1, h.2] using hm.symm
      by_cases hx : home (Sum.inl e.1)
      · simp [hx, eqv.mp hx]
      · have hy : ¬home (Sum.inr e.2) := fun hh => hx (eqv.mpr hh)
        simp [hx, hy]

end ThreePath

namespace ThreePath

private theorem sigma_fin_eq {f : Fin 3 → ℕ} {x y : (i : Fin 3) × Fin (f i)} :
    x = y ↔ x.1 = y.1 ∧ x.2.val = y.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rcases x with ⟨i, p⟩
    rcases y with ⟨j, q⟩
    rintro ⟨h, h'⟩
    change i = j at h
    subst j
    exact congrArg (Sigma.mk i) (Fin.ext h')

private def Touch {len : Fin 3 → ℕ} (z : Steps len) (p : Positions len) : Prop :=
  before z = p ∨ after z = p

private theorem touch_iff {len : Fin 3 → ℕ} {z : Steps len} {p : Positions len} :
    Touch z p ↔ z.1 = p.1 ∧ (z.2.val = p.2.val ∨ z.2.val + 1 = p.2.val) := by
  rw [Touch, sigma_fin_eq, sigma_fin_eq]
  exact (and_or_left).symm

private theorem unique_touch {len : Fin 3 → ℕ} (hl : ∀ i, 0 < len i) (p : Positions len) :
    (∃! z, Touch z p) ↔ p.2.val = 0 ∨ p.2.val = len p.1 := by
  rcases p with ⟨i, p⟩
  have hp := p.isLt
  have hi := hl i
  constructor
  · rintro ⟨w, _, hw⟩
    by_contra! h
    change p.val ≠ 0 ∧ p.val ≠ len i at h
    let a : Steps len := ⟨i, ⟨p.val, by omega⟩⟩
    let b : Steps len := ⟨i, ⟨p.val - 1, by omega⟩⟩
    have ha : Touch a ⟨i, p⟩ := touch_iff.mpr ⟨rfl, Or.inl rfl⟩
    have hb : Touch b ⟨i, p⟩ := touch_iff.mpr ⟨rfl, Or.inr (by change p.val - 1 + 1 = p.val; omega)⟩
    have e := (sigma_fin_eq.mp ((hw a ha).trans (hw b hb).symm)).2
    change p.val = p.val - 1 at e
    omega
  · rintro (h | h)
    · let a : Steps len := ⟨i, ⟨0, hi⟩⟩
      refine ⟨a, touch_iff.mpr ⟨rfl, Or.inl h.symm⟩, fun z hz => ?_⟩
      obtain ⟨e, e'⟩ := touch_iff.mp hz
      refine sigma_fin_eq.mpr ⟨e, ?_⟩
      change z.2.val = 0
      change p.val = 0 at h
      change z.2.val = p.val ∨ z.2.val + 1 = p.val at e'
      omega
    · change p.val = len i at h
      let a : Steps len := ⟨i, ⟨len i - 1, by omega⟩⟩
      refine ⟨a, touch_iff.mpr ⟨rfl, Or.inr (by change len i - 1 + 1 = p.val; omega)⟩, fun z hz => ?_⟩
      obtain ⟨e, e'⟩ := touch_iff.mp hz
      refine sigma_fin_eq.mpr ⟨e, ?_⟩
      have ez := z.2.isLt
      change z.1 = i at e
      have ez' := ez.trans_le (congrArg len e).le
      change z.2.val = len i - 1
      change z.2.val = p.val ∨ z.2.val + 1 = p.val at e'
      omega

private def Incident {n : ℕ} (e : Edge n) (x : Vertex n) : Prop :=
  Sum.inl e.1 = x ∨ Sum.inr e.2 = x

private theorem incident_iff {n : ℕ} {e : Edge n} {x a b : Vertex n} (hh : Joins e a b) :
    Incident e x ↔ a = x ∨ b = x := by
  rcases hh with h | h
  · simp only [Incident, h.1, h.2]
  · simp only [Incident, h.1, h.2, or_comm]

private theorem step_injective {n : ℕ} {len : Fin 3 → ℕ} (v : Positions len ↪ Vertex n)
    (ed : Steps len → Edge n) (hj : ∀ z, Joins (ed z) (v (before z)) (v (after z))) :
    Function.Injective ed := by
  intro z w eq
  have hz := hj z
  rw [eq] at hz
  have hw := hj w
  have hor : before z = before w ∧ after z = after w ∨ before z = after w ∧ after z = before w := by
    rcases hz with h | h <;> rcases hw with g | g
    · exact Or.inl ⟨v.injective (h.1.trans g.1.symm), v.injective (h.2.trans g.2.symm)⟩
    · exact Or.inr ⟨v.injective (h.1.trans g.2.symm), v.injective (h.2.trans g.1.symm)⟩
    · exact Or.inr ⟨v.injective (h.1.trans g.2.symm), v.injective (h.2.trans g.1.symm)⟩
    · exact Or.inl ⟨v.injective (h.1.trans g.1.symm), v.injective (h.2.trans g.2.symm)⟩
  rcases hor with h | h
  · have hs := sigma_fin_eq.mp h.1
    exact sigma_fin_eq.mpr hs
  · have e₁ := (sigma_fin_eq.mp h.1).2
    have e₂ := (sigma_fin_eq.mp h.2).2
    change z.2.val = w.2.val + 1 at e₁
    change z.2.val + 1 = w.2.val at e₂
    omega

private def endPos (len : Fin 3 → ℕ) (b : Fin 3 × Bool) : Positions len :=
  ⟨b.1, if b.2 then Fin.last _ else 0⟩

private theorem endPos_inj {len : Fin 3 → ℕ} (hl : ∀ i, 0 < len i) :
    Function.Injective (endPos len) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  obtain ⟨h, h'⟩ := sigma_fin_eq.mp eq
  change i = j at h
  subst j
  cases a <;> cases b <;> simp [endPos, (hl i).ne', (hl i).ne'.symm] at h' ⊢

theorem cover_geometry {n : ℕ} {len : Fin 3 → ℕ} (hl : ∀ i, 0 < len i)
    (v : Positions len ↪ Vertex n) (ed : Steps len → Edge n)
    (hj : ∀ z, Joins (ed z) (v (before z)) (v (after z))) :
    let D := Finset.univ.image ed
    (∃ f : Vertex n ≃ Fin (2 * n), ∀ e ∈ D, Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val = 1) ∧
    (Finset.univ.filter (fun x : Vertex n =>
      (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1)).card = 6 ∧
    D.card = ∑ i, len i := by
  classical
  let D := Finset.univ.image ed
  change (∃ f : Vertex n ≃ Fin (2 * n), ∀ e ∈ D, _) ∧ _ ∧ _
  have hedinj := step_injective v ed hj
  have exists_iff (x : Vertex n) : (∃! e, e ∈ D ∧ Incident e x) ↔ (∃! z, Incident (ed z) x) := by
    constructor
    · rintro ⟨e, ⟨he, hx⟩, hu⟩
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨z, hx, fun w hw => hedinj (hu _ ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hw⟩)⟩
    · rintro ⟨z, hz, hu⟩
      refine ⟨ed z, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hz⟩, ?_⟩
      rintro e ⟨he, hx⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
      exact congrArg ed (hu w hx)
  have inc_at (p : Positions len) (z : Steps len) : Incident (ed z) (v p) ↔ Touch z p := by
    rw [incident_iff (hj z)]
    simp [Touch]
  have leaf (x : Vertex n) :
      (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1 ↔
      ∃ b, v (endPos len b) = x := by
    rw [Finset.card_eq_one_iff_existsUnique]
    simp only [Finset.mem_filter]
    change (∃! e, e ∈ D ∧ Incident e x) ↔ _
    rw [exists_iff]
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := hx.exists
      obtain ⟨p, rfl⟩ : ∃ p, v p = x := by
        rcases (incident_iff (hj z)).mp hz with e | e
        · exact ⟨_, e⟩
        · exact ⟨_, e⟩
      simp_rw [inc_at] at hx
      rcases (unique_touch hl p).mp hx with h | h
      · exact ⟨(p.1, false), congrArg v (sigma_fin_eq.mpr ⟨rfl, h.symm⟩)⟩
      · exact ⟨(p.1, true), congrArg v (sigma_fin_eq.mpr ⟨rfl, h.symm⟩)⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      simp_rw [inc_at]
      apply (unique_touch hl _).mpr
      cases b <;> simp [endPos]
  obtain ⟨f, hf⟩ := layout v
  refine ⟨⟨f, ?_⟩, ?_, ?_⟩
  · rintro e he
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp he
    rcases hj z with h | h
    · simpa only [h.1, h.2] using hf z
    · simpa only [h.1, h.2, Nat.dist_comm (f (Sum.inr (ed z).2)).val] using hf z
  · have hset : Finset.univ.filter (fun x : Vertex n =>
        (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1) =
        Finset.univ.image (fun b => v (endPos len b)) := by
      ext x
      simp [leaf]
    change (Finset.univ.filter (fun x : Vertex n =>
        (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1)).card = 6
    have hinj : Function.Injective (fun b => v (endPos len b)) := v.injective.comp (endPos_inj hl)
    rw [hset, Finset.card_image_of_injective _ hinj]
    decide
  · rw [Finset.card_image_of_injective _ hedinj, Finset.card_univ]
    simp [Steps, Fintype.card_sigma]

end ThreePath

namespace ThreePath

open Finset
open scoped Classical

abbrev Point := Fin 3 × ℕ

def switchAt (cut : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) (x : Point) : Point :=
  if x.2 ≤ cut x.1 then x else (ρ x.1, cut (ρ x.1) + (x.2 - cut x.1))

theorem switchAt_inj (cut : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) :
    Function.Injective (switchAt cut ρ) := by
  rintro ⟨i, p⟩ ⟨j, q⟩
  by_cases hi : p ≤ cut i <;> by_cases hj : q ≤ cut j
  · simp [switchAt, hi, hj]
  · simp only [switchAt, ite_eq_left hi, ite_eq_right hj, Prod.mk.injEq]
    rintro ⟨rfl, e⟩
    omega
  · simp only [switchAt, ite_eq_right hi, ite_eq_left hj, Prod.mk.injEq]
    rintro ⟨h, e⟩
    rw [← h] at hj
    omega
  · simp only [switchAt, ite_eq_right hi, ite_eq_right hj, Prod.mk.injEq]
    rintro ⟨e, e'⟩
    obtain rfl := ρ.injective e
    exact ⟨rfl, by omega⟩

def lengths (cut tail : Fin 3 → ℕ) (i : Fin 3) := cut i + 1 + tail i

theorem splice_certificate {n : ℕ} (D : Finset (Edge n)) (s t : Fin n)
    (cut tail : Fin 3 → ℕ) (ρ : Equiv.Perm (Fin 3)) (pt : Point → Vertex n)
    (inj : ∀ a b : Point, a.2 ≤ lengths cut tail a.1 → b.2 ≤ lengths cut tail b.1 →
      pt a = pt b → a = b)
    (ordinary : ∀ i j, j < lengths cut tail i → j ≠ cut i →
      ∃ e ∈ D, Joins e (pt (i, j)) (pt (i, j + 1)))
    (cross : ∀ i, ∃ e ∈ D, Joins e (pt (i, cut i)) (pt (ρ i, cut (ρ i) + 1)))
    (a b : Fin 3) (hs : pt (a, 0) = Sum.inl s) (ht : pt (b, lengths cut tail b) = Sum.inr t)
    (hcard : D.card ≤ ∑ i, lengths cut tail i) :
    (∃ f : Vertex n ≃ Fin (2 * n), ∀ e ∈ D, Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val = 1) ∧
    (univ.filter (fun x : Vertex n =>
      (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1)).card = 6 ∧
    D.card = ∑ i, lengths cut tail i ∧ (Good s t D ↔ ρ a ≠ b) := by
  classical
  let len i := lengths cut (tail ∘ ρ) i
  let key (z : Positions len) : Point := (z.1, z.2.val)
  have bound (z : Positions len) : (switchAt cut ρ (key z)).2 ≤ lengths cut tail (switchAt cut ρ (key z)).1 := by
    rcases z with ⟨i, p⟩
    have hp := p.isLt
    change p.val < cut i + 1 + tail (ρ i) + 1 at hp
    by_cases h : p.val ≤ cut i <;> simp [switchAt, key, h, lengths] <;> omega
  let v : Positions len ↪ Vertex n := ⟨fun z => pt (switchAt cut ρ (key z)), by
    intro x y e
    have h := switchAt_inj cut ρ (inj _ _ (bound x) (bound y) e)
    rcases x with ⟨i, p⟩
    rcases y with ⟨j, q⟩
    change (i, p.val) = (j, q.val) at h
    obtain ⟨rfl, hq⟩ := Prod.mk.inj h
    exact congrArg (Sigma.mk i) (Fin.ext hq)⟩
  have covered (z : Steps len) : ∃ e ∈ D, Joins e (v (before z)) (v (after z)) := by
    rcases z with ⟨i, j⟩
    have hj := j.isLt
    change j.val < cut i + 1 + tail (ρ i) at hj
    change ∃ e ∈ D, Joins e (pt (switchAt cut ρ (i, j.val))) (pt (switchAt cut ρ (i, j.val + 1)))
    rcases lt_trichotomy j.val (cut i) with h | h | h
    · simpa [switchAt, h.le, h] using ordinary i j.val (by simp [lengths]; omega) h.ne
    · simpa [switchAt, h] using cross i
    · have h₁ : ¬j.val ≤ cut i := by omega
      have h₂ : ¬j.val + 1 ≤ cut i := by omega
      have h₃ : j.val + 1 - cut i = (j.val - cut i) + 1 := by omega
      simpa [switchAt, h₁, h₂, h₃, Nat.add_assoc] using
        ordinary (ρ i) (cut (ρ i) + (j.val - cut i)) (by simp [lengths]; omega) (by omega)
  choose ed edmem edjoin using covered
  have hp (i : Fin 3) : 0 < len i := by simp [len, lengths]
  obtain ⟨geom, deg, card⟩ := cover_geometry hp v ed edjoin
  have totals : (∑ i, len i) = ∑ i, lengths cut tail i := by
    simp only [len, lengths, Finset.sum_add_distrib, Function.comp_apply]
    rw [Equiv.sum_comp ρ tail]
  have eqD : univ.image ed = D := Finset.eq_of_subset_of_card_le
    (by intro e he; obtain ⟨z, _, rfl⟩ := mem_image.mp he; exact edmem z)
    (hcard.trans (totals.symm.le.trans card.symm.le))
  rw [eqD] at geom deg card
  refine ⟨geom, deg, card.trans totals, ?_⟩
  let u : Positions len := ⟨a, 0⟩
  let w : Positions len := ⟨ρ.symm b, Fin.last _⟩
  have hu : v u = Sum.inl s := by simpa [v, u, key, switchAt] using hs
  have hw : v w = Sum.inr t := by
    change pt (switchAt cut ρ (ρ.symm b, cut (ρ.symm b) + 1 + tail (ρ (ρ.symm b)))) = Sum.inr t
    simp only [Equiv.apply_symm_apply, switchAt]
    rw [ite_eq_right (by omega)]
    convert ht using 2
    simp [lengths, Nat.add_assoc]
  have hh := good_iff v u w hu hw (D := D) (by
    intro e he
    rw [← eqD] at he
    obtain ⟨z, _, rfl⟩ := mem_image.mp he
    exact ⟨z, edjoin z⟩) (fun z => ⟨ed z, edmem z, edjoin z⟩)
  exact hh.trans (not_congr ρ.eq_symm_apply)

end ThreePath

namespace ThreePathPacking

open Finset

abbrev Edge (n : ℕ) := Fin n × Fin n

def available {n : ℕ} (A : Finset (Edge n)) (L R : Finset (Fin n)) :=
  A.filter (fun e => e.1 ∉ L ∧ e.2 ∉ R)

theorem available_card {n : ℕ} (A : Finset (Edge n)) (L R : Finset (Fin n))
    (hA : n * n ≤ 3 * A.card) (hsmall : 12 * (L.card + R.card) ≤ n) :
    n * n ≤ 4 * (available A L R).card := by
  have hsub : A ⊆ available A L R ∪ (L ×ˢ univ ∪ univ ×ˢ R) := by
    intro e he
    by_cases h₁ : e.1 ∈ L
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨h₁, mem_univ _⟩))
    by_cases h₂ : e.2 ∈ R
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _, h₂⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨he, h₁, h₂⟩)
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  simp only [card_product, card_univ, Fintype.card_fin] at h
  have hn := Nat.mul_le_mul_right n hsmall
  nlinarith

noncomputable def histories {n : ℕ} (A : Finset (Edge n)) :
    (m : ℕ) → Finset (Fin n) → Finset (Fin n) → Finset (Fin m → Edge n)
  | 0, _, _ => {Fin.elim0}
  | m + 1, L, R => (available A L R).biUnion fun e =>
      (histories A m (insert e.1 L) (insert e.2 R)).image (Fin.cons e)

private theorem hist_card_succ {n m : ℕ} (A : Finset (Edge n)) (L R : Finset (Fin n)) :
    (histories A (m + 1) L R).card =
      ∑ e ∈ available A L R, (histories A m (insert e.1 L) (insert e.2 R)).card := by
  classical
  rw [histories, card_biUnion]
  · exact sum_congr rfl fun _ _ => card_image_of_injective _ (Fin.cons_injective2.right _)
  · intro e _ e' _ hne
    refine disjoint_left.mpr ?_
    intro f hf hg
    obtain ⟨a, _, rfl⟩ := mem_image.mp hf
    obtain ⟨b, _, hb⟩ := mem_image.mp hg
    exact hne (Fin.cons_injective2 hb).1.symm

theorem hist_card {n : ℕ} (A : Finset (Edge n)) (hA : n * n ≤ 3 * A.card) (m : ℕ)
    (L R : Finset (Fin n)) (hsmall : 12 * (L.card + R.card + 2 * m) ≤ n) :
    (n * n) ^ m ≤ 4 ^ m * (histories A m L R).card := by
  classical
  induction m generalizing L R with
  | zero => simp [histories]
  | succ m ih =>
    have hav := available_card A L R hA (by omega)
    have each (e : Edge n) : (n * n) ^ m ≤ 4 ^ m * (histories A m (insert e.1 L) (insert e.2 R)).card := by
      apply ih
      have hl := card_insert_le e.1 L
      have hr := card_insert_le e.2 R
      omega
    have hsum := sum_le_sum (s := available A L R) (fun e _ => each e)
    simp only [sum_const, smul_eq_mul, ← mul_sum, ← hist_card_succ] at hsum
    calc
      (n * n) ^ (m + 1) = (n * n) * (n * n) ^ m := pow_succ' _ _
      _ ≤ (4 * (available A L R).card) * (n * n) ^ m := Nat.mul_le_mul_right _ hav
      _ = 4 * ((available A L R).card * (n * n) ^ m) := by ring
      _ ≤ 4 * (4 ^ m * (histories A (m + 1) L R).card) := Nat.mul_le_mul_left _ hsum
      _ = 4 ^ (m + 1) * (histories A (m + 1) L R).card := by ring

theorem hist_spec {n : ℕ} (A : Finset (Edge n)) (m : ℕ) (L R : Finset (Fin n))
    (f : Fin m → Edge n) (hf : f ∈ histories A m L R) :
    Function.Injective (fun i => (f i).1) ∧ Function.Injective (fun i => (f i).2) ∧
    ∀ i, f i ∈ A ∧ (f i).1 ∉ L ∧ (f i).2 ∉ R := by
  classical
  induction m generalizing L R with
  | zero => exact ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, fun i => i.elim0⟩
  | succ m ih =>
    rw [histories] at hf
    obtain ⟨e, he, hf⟩ := mem_biUnion.mp hf
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    obtain ⟨eA, eL, eR⟩ := mem_filter.mp he
    obtain ⟨igL, igR, hg⟩ := ih _ _ g hg
    have funL : (fun i => (Fin.cons (α := fun _ => Edge n) e g i).1) = Fin.cons (α := fun _ => Fin n) e.1 (fun i => (g i).1) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have funR : (fun i => (Fin.cons (α := fun _ => Edge n) e g i).2) = Fin.cons (α := fun _ => Fin n) e.2 (fun i => (g i).2) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [funL, funR]
    refine ⟨Fin.cons_injective_of_injective ?_ igL, Fin.cons_injective_of_injective ?_ igR, ?_⟩
    · rintro ⟨i, hi⟩
      exact (hg i).2.1 (mem_insert.mpr (Or.inl hi))
    · rintro ⟨i, hi⟩
      exact (hg i).2.2 (mem_insert.mpr (Or.inl hi))
    · refine Fin.cases ⟨eA, eL, eR⟩ fun i => ?_
      exact ⟨(hg i).1, fun h => (hg i).2.1 (mem_insert_of_mem h), fun h => (hg i).2.2 (mem_insert_of_mem h)⟩

end ThreePathPacking

namespace ThreePathPacking

open Finset
open scoped Classical

private theorem swap_sum {X Y : Type*} [Fintype X] [Fintype Y] (P : X → Y → Prop)
    [∀ x, DecidablePred (P x)] [∀ y, DecidablePred (fun x => P x y)] :
    ∑ x, (univ.filter (P x)).card = ∑ y, (univ.filter (fun x => P x y)).card := by
  classical
  calc
    _ = ∑ x, ∑ y, if P x y then 1 else 0 := by simp
    _ = ∑ y, ∑ x, if P x y then 1 else 0 := sum_comm
    _ = _ := by simp

theorem uniform_average {G X I : Type*} [Fintype G] [Fintype X] [Fintype I]
    [Nonempty G] [Nonempty X] (act : G → X ≃ X)
    (trans : ∀ x y : X, ∃ e : G ≃ G, ∀ g, act (e g) y = act g x)
    (B : Finset X) (a : I → X) (c : ℕ) (hd : Fintype.card X ≤ c * B.card) :
    ∃ g, Fintype.card I ≤ c * (univ.filter (fun i => act g (a i) ∈ B)).card := by
  classical
  let count (x : X) := (univ.filter (fun g => act g x ∈ B)).card
  have same (x y : X) : count x = count y := by
    obtain ⟨e, he⟩ := trans x y
    exact card_equiv e (fun g => by simp [he])
  have perm_count (g : G) : (univ.filter (fun x => act g x ∈ B)).card = B.card := by
    exact card_equiv (act g) (fun _ => by simp)
  have ratio (x : X) : Fintype.card X * count x = Fintype.card G * B.card := by
    calc
      _ = ∑ y : X, count y := by simp [fun y => same y x]
      _ = ∑ g : G, (univ.filter (fun y => act g y ∈ B)).card := swap_sum (fun y g => act g y ∈ B)
      _ = _ := by simp [perm_count]
  have lower (i : I) : Fintype.card G ≤ c * count (a i) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := X))
    calc
      Fintype.card X * Fintype.card G ≤ (c * B.card) * Fintype.card G := Nat.mul_le_mul_right _ hd
      _ = c * (Fintype.card G * B.card) := by ring
      _ = c * (Fintype.card X * count (a i)) := by rw [ratio]
      _ = Fintype.card X * (c * count (a i)) := by ring
  by_contra! h
  have lhs := sum_le_sum (s := (univ : Finset I)) (fun i _ => lower i)
  have rhs := sum_lt_sum_of_nonempty (univ_nonempty (α := G)) (fun g _ => h g)
  have hs := swap_sum (fun i g => act g (a i) ∈ B)
  change (∑ i, count (a i)) = _ at hs
  simp only [sum_const, card_univ, smul_eq_mul, ← mul_sum] at lhs rhs
  rw [← hs] at rhs
  rw [Nat.mul_comm (Fintype.card G) (Fintype.card I)] at rhs
  omega

abbrev Samples (m : ℕ) (X Y : Type*) := (Fin m ↪ X) × (Fin m ↪ Y)
abbrev Frames (X Y : Type*) := Equiv.Perm X × Equiv.Perm Y

def move {m : ℕ} {X Y : Type*} (g : Frames X Y) : Samples m X Y ≃ Samples m X Y :=
  (Equiv.embeddingCongr (Equiv.refl _) g.1).prodCongr (Equiv.embeddingCongr (Equiv.refl _) g.2)

theorem reindex {m : ℕ} {X Y : Type*} (x y : Samples m X Y) :
    ∃ e : Frames X Y ≃ Frames X Y, ∀ g, move (e g) y = move g x := by
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_extending_pair y.1 x.1 y.1.injective x.1.injective
  obtain ⟨t, ht⟩ := Equiv.Perm.exists_extending_pair y.2 x.2 y.2.injective x.2.injective
  let e : Frames X Y ≃ Frames X Y := (Equiv.mulRight s).prodCongr (Equiv.mulRight t)
  refine ⟨e, fun g => Prod.ext ?_ ?_⟩
  · ext i
    change g.1 (s (y.1 i)) = g.1 (x.1 i)
    rw [hs]
  · ext i
    change g.2 (t (y.2 i)) = g.2 (x.2 i)
    rw [ht]

end ThreePathPacking

namespace ThreePathPacking

open Finset
open scoped Classical

abbrev Free {n : ℕ} (U : Finset (Fin n)) := {x : Fin n // x ∉ U}

def recorded {n m : ℕ} {L R : Finset (Fin n)}
    (x : Samples m (Free L) (Free R)) (i : Fin m) : Edge n := ((x.1 i).val, (x.2 i).val)

private theorem recorded_injective {n m : ℕ} {L R : Finset (Fin n)} :
    Function.Injective (@recorded n m L R) := by
  intro x y h
  refine Prod.ext ?_ ?_
  · ext i
    exact congrArg (fun e : Edge n => e.1.val) (congrFun h i)
  · ext i
    exact congrArg (fun e : Edge n => e.2.val) (congrFun h i)

theorem find_frame {n m : ℕ} (A : Finset (Edge n)) (hA : n * n ≤ 3 * A.card)
    (L R : Finset (Fin n)) (hsmall : 12 * (L.card + R.card + 2 * m) ≤ n)
    {I : Type*} [Fintype I] [Nonempty I] (a : I → Samples m (Free L) (Free R)) :
    ∃ g : Frames (Free L) (Free R),
      Fintype.card I ≤ 4 ^ m * (univ.filter (fun u => ∀ j, recorded (move g (a u)) j ∈ A)).card := by
  classical
  let X := Samples m (Free L) (Free R)
  let B : Finset X := univ.filter fun x => ∀ j, recorded x j ∈ A
  let H := histories A m L R
  have specs (f : H) := hist_spec A m L R f.val f.property
  let build (f : H) : X := (⟨fun i => ⟨(f.val i).1, ((specs f).2.2 i).2.1⟩,
    fun i j h => (specs f).1 (congrArg Subtype.val h)⟩,
    ⟨fun i => ⟨(f.val i).2, ((specs f).2.2 i).2.2⟩, fun i j h => (specs f).2.1 (congrArg Subtype.val h)⟩)
  have hbuild (f : H) : build f ∈ B := by
    exact mem_filter.mpr ⟨mem_univ _, fun i => ((specs f).2.2 i).1⟩
  have inj : Function.Injective (fun f : H => (⟨build f, hbuild f⟩ : B)) := by
    intro f g h
    have he : build f = build g := congrArg Subtype.val h
    exact Subtype.ext (congrArg recorded he)
  have hB : H.card ≤ B.card := by simpa using Fintype.card_le_of_injective _ inj
  have hX : Fintype.card X ≤ (n * n) ^ m := by
    simpa [X, Fintype.card_fun, Fintype.card_prod] using
      Fintype.card_le_of_injective _ (@recorded_injective n m L R)
  let : Nonempty X := Nonempty.map a inferInstance
  have hd : Fintype.card X ≤ 4 ^ m * B.card :=
    hX.trans ((hist_card A hA m L R hsmall).trans (Nat.mul_le_mul_left _ hB))
  obtain ⟨g, hg⟩ := uniform_average move reindex B a (4 ^ m) hd
  exact ⟨g, by simpa [B] using hg⟩

end ThreePathPacking

namespace ThreePath

open Finset
open scoped Classical

abbrev RawEdge (k : ℕ) := Port k (k + 1) × Port k k
abbrev RawVertex (k : ℕ) := Port k (k + 1) ⊕ Port k k
abbrev FixedSlot (k : ℕ) := (Fin k × Fin 7) ⊕ Fin (k - 1) ⊕ Fin 4 ⊕ (Fin (k - 1) × Bool)

def lastLabel (k : ℕ) [NeZero k] : Fin k := ⟨k - 1, by have := NeZero.pos k; omega⟩

def padNext {k : ℕ} [NeZero k] (j : Fin (k - 1)) : Port k (k + 1) :=
  if h : j.val + 1 < k - 1 then .pad ⟨j.val + 1, h⟩ else .blue true 0 true

def fixedStage {k : ℕ} (j : Fin k) (c : Fin 7) : RawEdge k :=
  match c with
  | 0 => (.blue false j false, .red j false)
  | 1 => (.blue false j true, .red j true)
  | 2 => (.blue true j false, .blue false j false)
  | 3 => (.pass j, .blue false j true)
  | 4 => (.red j.castSucc false, .blue true j false)
  | 5 => (.red j.castSucc true, .pass j)
  | _ => (.pass j, .pass j)

def fixedEdge {k : ℕ} [NeZero k] : FixedSlot k → RawEdge k
  | .inl (j, c) => fixedStage j c
  | .inr (.inl j) => (.blue true ⟨j.val + 1, by have := j.isLt; omega⟩ true,
      .blue true ⟨j.val, by have := j.isLt; omega⟩ true)
  | .inr (.inr (.inl c)) => match c with
    | 0 => (.pin, .mid)
    | 1 => (.red (Fin.last k) false, .mid)
    | 2 => (.mid, .blue true (lastLabel k) true)
    | _ => (.mid, .pin)
  | .inr (.inr (.inr (j, false))) => (.pad j, .pad j)
  | .inr (.inr (.inr (j, true))) => (padNext j, .pad j)

def redEdge {k : ℕ} (π : Equiv.Perm (Fin k)) (z : Fin k × Bool) : RawEdge k :=
  (.red (previous π z.1) z.2, .red (π z.1) z.2)

def blueEdge {k : ℕ} (q : Fin k) (y : Fin k → Bool) (z : Bool × Fin k × Bool) : RawEdge k :=
  (.blue z.1 z.2.1 z.2.2, .blue z.1 z.2.1 (xor z.2.2 (if z.1 then decide (z.2.1 = q) else y z.2.1)))

def network {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool) :
    Finset (RawEdge k) := univ.image fixedEdge ∪ univ.image (redEdge π) ∪ univ.image (blueEdge q y)

theorem network_card_le {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool) :
    (network π q y).card ≤ 16 * k + 1 := by
  have hk := NeZero.pos k
  have hF : (univ.image (@fixedEdge k _)).card ≤ 7 * k + (k - 1) + 4 + 2 * (k - 1) := by
    refine card_image_le.trans ?_
    simp [FixedSlot, Fintype.card_sum, Fintype.card_prod]
    omega
  have hR : (univ.image (redEdge π)).card ≤ 2 * k := by
    refine card_image_le.trans ?_
    simp [Fintype.card_prod, Nat.mul_comm]
  have hB : (univ.image (blueEdge q y)).card ≤ 4 * k := by
    refine card_image_le.trans ?_
    simp [Fintype.card_prod]
    omega
  have h := (card_union_le (univ.image fixedEdge ∪ univ.image (redEdge π)) (univ.image (blueEdge q y))).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  dsimp [network]
  omega

def placeEdge {k n : ℕ} (L : Port k (k + 1) ↪ Fin n) (R : Port k k ↪ Fin n) (e : RawEdge k) : Edge n :=
  (L e.1, R e.2)

def placeVertex {k n : ℕ} (L : Port k (k + 1) ↪ Fin n) (R : Port k k ↪ Fin n) : RawVertex k ↪ Vertex n :=
  L.sumMap R

def RawJoins {k : ℕ} (e : RawEdge k) (u v : RawVertex k) : Prop :=
  (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1)

theorem place_joins {k n : ℕ} (L : Port k (k + 1) ↪ Fin n) (R : Port k k ↪ Fin n)
    {e : RawEdge k} {u v : RawVertex k} (h : RawJoins e u v) :
    Joins (placeEdge L R e) (placeVertex L R u) (placeVertex L R v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem fixed_mem {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (z : FixedSlot k) : fixedEdge z ∈ network π q y :=
  mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))

theorem red_mem {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (z : Fin k × Bool) : redEdge π z ∈ network π q y :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

theorem blue_mem {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (z : Bool × Fin k × Bool) : blueEdge q y z ∈ network π q y :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

end ThreePath

namespace ThreePath

open Finset
open scoped Classical

def rail (b : Bool) : Fin 3 := if b then 1 else 0
def offset (b : Bool) : ℕ := if b then 0 else 2
def padding (k : ℕ) := 2 * (k - 1)

def observed {k : ℕ} (π : Equiv.Perm (Fin k)) (m : ℕ) : Finset (Fin k) :=
  univ.filter (fun j => (π.symm j).val < m)

def accumulated {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Fin k → Bool) (m : ℕ) : Bool :=
  decide (((observed π m).filter (fun j => y j = true)).card % 2 = 1)

theorem acc_zero {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Fin k → Bool) :
    accumulated π y 0 = false := by simp [accumulated, observed]

theorem acc_step {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Fin k → Bool) (i : Fin k) :
    accumulated π y (i.val + 1) = xor (accumulated π y i.val) (y (π i)) := by
  have obs : observed π (i.val + 1) = insert (π i) (observed π i.val) := by
    ext j
    simp only [observed, mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
      · exact Or.inr h'
      · exact Or.inl (π.symm_apply_eq.mp (Fin.ext h'))
    · rintro (rfl | h)
      · simp
      · omega
  have absent : π i ∉ observed π i.val := by simp [observed]
  cases hb : y (π i) <;> simp [accumulated, obs, hb, absent, Finset.filter_insert]
  generalize (Finset.filter (fun j => y j = true) (observed π i.val)).card = c
  by_cases h : c % 2 = 1
  · have hh : (c + 1) % 2 ≠ 1 := by omega
    simp [h, hh]
  · have hh : (c + 1) % 2 = 1 := by omega
    simp [h, hh]

def localLane {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Fin k → Bool) (b : Bool)
    (i : ℕ) (d : Fin 6) : Bool := xor b (accumulated π y (if d.val < 2 then i else i + 1))

def cell {k : ℕ} (j : Fin k) (d : Fin 6) (b : Bool) : RawVertex k :=
  match d with
  | 0 => .inr (.red j b)
  | 1 => .inl (.blue false j b)
  | 2 => .inr (.blue false j b)
  | 3 => if b then .inl (.pass j) else .inl (.blue true j false)
  | 4 => if b then .inr (.pass j) else .inr (.blue true j false)
  | _ => .inl (.red j.castSucc b)

inductive Address (k : ℕ)
  | data (j : Fin k) (d : Fin 6) (b : Bool)
  | start (lane : Bool)
  | source (mid : Bool)
  | auxiliary (position : ℕ)

def address {k : ℕ} : RawVertex k → Address k
  | .inl (.red j b) => if h : j.val < k then .data ⟨j.val, h⟩ 5 b else .start b
  | .inr (.red j b) => .data j 0 b
  | .inl (.blue false j b) => .data j 1 b
  | .inr (.blue false j b) => .data j 2 b
  | .inl (.blue true j false) => .data j 3 false
  | .inr (.blue true j false) => .data j 4 false
  | .inl (.blue true j true) => .auxiliary (padding k + 2 * j.val)
  | .inr (.blue true j true) => .auxiliary (padding k + 2 * j.val + 1)
  | .inl (.pass j) => .data j 3 true
  | .inr (.pass j) => .data j 4 true
  | .inl (.pad j) => .auxiliary (2 * j.val)
  | .inr (.pad j) => .auxiliary (2 * j.val + 1)
  | .inl .pin => .source false
  | .inr .mid => .source true
  | .inl .mid => .auxiliary (padding k + 2 * k)
  | .inr .pin => .auxiliary (padding k + 2 * k + 1)

theorem address_cell {k : ℕ} (j : Fin k) (d : Fin 6) (b : Bool) :
    address (cell j d b) = .data j d b := by
  fin_cases d <;> cases b <;> simp [cell, address, j.isLt]

def pointAddress {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Fin k → Bool) : Address k → Fin 3 × ℕ
  | .data j d b =>
    let i := (π.symm j).val
    let b₀ := localLane π y b i d
    (rail b₀, offset b₀ + 6 * i + d.val + 1)
  | .start b => (rail b, offset b)
  | .source b => (0, if b then 1 else 0)
  | .auxiliary p => (2, p)

theorem point_cell {k : ℕ} (π : Equiv.Perm (Fin k)) (y : Fin k → Bool)
    (b : Bool) (i : Fin k) (d : Fin 6) :
    pointAddress π y (address (cell (π i) d (localLane π y b i.val d))) =
      (rail b, offset b + 6 * i.val + d.val + 1) := by
  rw [address_cell]
  simp [pointAddress, localLane]

def dataPoint {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (y : Fin k → Bool) (b : Bool)
    (p : ℕ) : RawVertex k :=
  if p < offset b then (if p = 0 then .inl .pin else .inr .mid)
  else if p = offset b then .inl (.red (Fin.last k) b)
  else
    let d : Fin 6 := ⟨(p - offset b - 1) % 6, Nat.mod_lt _ (by decide)⟩
    let i := Fin.ofNat k ((p - offset b - 1) / 6)
    cell (π i) d (localLane π y b i.val d)

theorem data_point_cell {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (y : Fin k → Bool)
    (b : Bool) (i : Fin k) (d : Fin 6) :
    dataPoint π y b (offset b + 6 * i.val + d.val + 1) =
      cell (π i) d (localLane π y b i.val d) := by
  have hp : ¬offset b + 6 * i.val + d.val + 1 < offset b := by omega
  have hp' : offset b + 6 * i.val + d.val + 1 ≠ offset b := by omega
  have he : offset b + 6 * i.val + d.val + 1 - offset b - 1 = 6 * i.val + d.val := by omega
  have hd := d.isLt
  have hr : (6 * i.val + d.val) % 6 = d.val := by omega
  have hq : (6 * i.val + d.val) / 6 = i.val := by omega
  simp [dataPoint, hp, hp', he, hr, hq, Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

theorem data_bound_cases {k : ℕ} (b : Bool) (p : ℕ) (h : p ≤ offset b + 6 * k) :
    p < offset b ∨ p = offset b ∨ ∃ (i : Fin k) (d : Fin 6), p = offset b + 6 * i.val + d.val + 1 := by
  by_cases h₁ : p < offset b
  · exact Or.inl h₁
  by_cases h₂ : p = offset b
  · exact Or.inr (Or.inl h₂)
  refine Or.inr (Or.inr ⟨⟨(p - offset b - 1) / 6, by omega⟩, ⟨(p - offset b - 1) % 6, by omega⟩, ?_⟩)
  dsimp
  omega

theorem decode_data {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (y : Fin k → Bool)
    (b : Bool) (p : ℕ) (h : p ≤ offset b + 6 * k) :
    pointAddress π y (address (dataPoint π y b p)) = (rail b, p) := by
  rcases data_bound_cases b p h with h | rfl | ⟨i, d, rfl⟩
  · cases b
    · have hp : p=0 ∨ p=1 := by change p < 2 at h; omega
      rcases hp with rfl | rfl <;> rfl
    · simp [offset] at h
  · simp [dataPoint, address, pointAddress]
  · rw [data_point_cell, point_cell]

end ThreePath

namespace ThreePath

open Finset
open scoped Classical

def RawAdj {k : ℕ} (D : Finset (RawEdge k)) (a b : RawVertex k) : Prop :=
  ∃ e ∈ D, RawJoins e a b

theorem adj_lr {k : ℕ} {D : Finset (RawEdge k)} {a : Port k (k + 1)} {b : Port k k}
    (h : (a, b) ∈ D) : RawAdj D (.inl a) (.inr b) := ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
theorem adj_rl {k : ℕ} {D : Finset (RawEdge k)} {a : Port k (k + 1)} {b : Port k k}
    (h : (a, b) ∈ D) : RawAdj D (.inr b) (.inl a) := ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

def auxPoint (k p : ℕ) : RawVertex k :=
  if hp : p < padding k then
    let i : Fin (k - 1) := ⟨p / 2, by dsimp [padding] at hp; omega⟩
    if p % 2 = 0 then .inl (.pad i) else .inr (.pad i)
  else if hl : p < padding k + 2 * k then
    let j : Fin k := ⟨(p - padding k) / 2, by omega⟩
    if (p - padding k) % 2 = 0 then .inl (.blue true j true) else .inr (.blue true j true)
  else if p = padding k + 2 * k then .inl .mid else .inr .pin

theorem aux_pad_l {k : ℕ} (i : Fin (k - 1)) : auxPoint k (2 * i.val) = .inl (.pad i) := by
  have hi : 2 * i.val < padding k := by dsimp [padding]; have := i.isLt; omega
  simp [auxPoint, hi]

theorem aux_pad_r {k : ℕ} (i : Fin (k - 1)) : auxPoint k (2 * i.val + 1) = .inr (.pad i) := by
  have hi : 2 * i.val + 1 < padding k := by dsimp [padding]; have := i.isLt; omega
  have h₁ : (2 * i.val + 1) % 2 = 1 := by omega
  have h₂ : (2 * i.val + 1) / 2 = i.val := by omega
  simp [auxPoint, hi, h₁, h₂]

theorem aux_query_l {k : ℕ} (j : Fin k) : auxPoint k (padding k + 2 * j.val) = .inl (.blue true j true) := by
  have h : padding k + 2 * j.val < padding k + 2 * k := by have := j.isLt; omega
  simp [auxPoint, h]

theorem aux_query_r {k : ℕ} (j : Fin k) : auxPoint k (padding k + 2 * j.val + 1) = .inr (.blue true j true) := by
  have h : padding k + 2 * j.val + 1 < padding k + 2 * k := by have := j.isLt; omega
  have ha : ¬padding k + 2 * j.val + 1 < padding k := by omega
  have hs : padding k + 2 * j.val + 1 - padding k = 2 * j.val + 1 := by omega
  have h₁ : (2 * j.val + 1) % 2 = 1 := by omega
  have h₂ : (2 * j.val + 1) / 2 = j.val := by omega
  simp [auxPoint, h, ha, hs, h₁, h₂]

theorem aux_mid (k : ℕ) : auxPoint k (padding k + 2 * k) = .inl .mid := by simp [auxPoint]
theorem aux_end (k : ℕ) : auxPoint k (padding k + 2 * k + 1) = .inr .pin := by
  have h : ¬padding k + 2 * k + 1 < padding k := by omega
  simp [auxPoint, h]

private theorem aux_cases (k p : ℕ) (h : p ≤ padding k + 2 * k + 1) :
    (∃ i : Fin (k - 1), p = 2 * i.val ∨ p = 2 * i.val + 1) ∨
    (∃ j : Fin k, p = padding k + 2 * j.val ∨ p = padding k + 2 * j.val + 1) ∨
    p = padding k + 2 * k ∨ p = padding k + 2 * k + 1 := by
  by_cases hp : p < padding k
  · refine Or.inl ⟨⟨p / 2, by dsimp [padding] at hp; omega⟩, ?_⟩
    dsimp
    omega
  by_cases hq : p < padding k + 2 * k
  · refine Or.inr (Or.inl ⟨⟨(p - padding k) / 2, by omega⟩, ?_⟩)
    dsimp
    omega
  exact Or.inr (Or.inr (by omega))

theorem decode_aux (k p : ℕ) (h : p ≤ padding k + 2 * k + 1) :
    address (auxPoint k p) = .auxiliary p := by
  rcases aux_cases k p h with ⟨i, rfl|rfl⟩ | ⟨j, rfl|rfl⟩ | rfl | rfl
  · rw [aux_pad_l]; rfl
  · rw [aux_pad_r]; rfl
  · rw [aux_query_l]; rfl
  · rw [aux_query_r]; rfl
  · rw [aux_mid]; rfl
  · rw [aux_end]; rfl

theorem aux_ordinary {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (p : ℕ) (hp : p < padding k + 2 * k + 1) (hn : p ≠ padding k + 2 * q.val) :
    RawAdj (network π q y) (auxPoint k p) (auxPoint k (p + 1)) := by
  rcases aux_cases k p hp.le with ⟨i, rfl|rfl⟩ | ⟨j, rfl|rfl⟩ | rfl | rfl
  · rw [aux_pad_l, aux_pad_r]
    exact adj_lr (fixed_mem π q y (.inr (.inr (.inr (i, false)))))
  · rw [aux_pad_r]
    have hnxt : auxPoint k (2 * i.val + 1 + 1) = .inl (padNext i) := by
      unfold padNext
      split
      next hi =>
        let j : Fin (k - 1) := ⟨i.val + 1, hi⟩
        exact aux_pad_l j
      next hi =>
        have eq : 2 * i.val + 1 + 1 = padding k + 2 * (0 : Fin k).val := by
          dsimp [padding]; have := i.isLt; omega
        rw [eq, aux_query_l]
    rw [hnxt]
    exact adj_rl (fixed_mem π q y (.inr (.inr (.inr (i, true)))))
  · rw [aux_query_l, aux_query_r]
    have hne : j ≠ q := fun e => hn (e ▸ rfl)
    apply adj_lr
    simpa [blueEdge, hne] using blue_mem π q y (true, j, true)
  · rw [aux_query_r]
    by_cases h : j.val + 1 < k
    · let j' : Fin k := ⟨j.val + 1, h⟩
      have he : padding k + 2 * j.val + 1 + 1 = padding k + 2 * j'.val := by dsimp [j']; omega
      rw [he, aux_query_l]
      exact adj_rl (fixed_mem π q y (.inr (.inl ⟨j.val, by omega⟩)))
    · have he : padding k + 2 * j.val + 1 + 1 = padding k + 2 * k := by have := j.isLt; omega
      have hj : j = lastLabel k := Fin.ext (by dsimp [lastLabel]; have := j.isLt; omega)
      rw [he, aux_mid, hj]
      exact adj_rl (fixed_mem π q y (.inr (.inr (.inl 2))))
  · rw [aux_mid, aux_end]
    exact adj_lr (fixed_mem π q y (.inr (.inr (.inl 3))))
  · omega

end ThreePath

namespace ThreePath

open Finset
open scoped Classical

theorem data_boundary {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (y : Fin k → Bool)
    (b : Bool) (i : Fin k) :
    dataPoint π y b (offset b + 6 * i.val) =
      .inl (.red (previous π i) (xor b (accumulated π y i.val))) := by
  by_cases h : i.val = 0
  · simp [h, dataPoint, previous, acc_zero]
  · let j : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have he : offset b + 6 * i.val = offset b + 6 * j.val + (5 : Fin 6).val + 1 := by
      dsimp [j]; omega
    have hij : j.val + 1 = i.val := by dsimp [j]; omega
    rw [he, data_point_cell]
    simp [cell, localLane, previous, h, hij, j]

def dataCut {k : ℕ} (π : Equiv.Perm (Fin k)) (q : Fin k) (b : Bool) :=
  offset b + 6 * (π.symm q).val + 4

theorem data_ordinary {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (b : Bool) (p : ℕ) (hp : p < offset b + 6 * k) (hn : p ≠ dataCut π q b) :
    RawAdj (network π q y) (dataPoint π y b p) (dataPoint π y b (p + 1)) := by
  by_cases hsmall : p < offset b
  · cases b
    · have hh : p = 0 ∨ p = 1 := by change p < 2 at hsmall; omega
      rcases hh with rfl | rfl
      · exact adj_lr (fixed_mem π q y (.inr (.inr (.inl 0))))
      · exact adj_rl (fixed_mem π q y (.inr (.inr (.inl 1))))
    · simp [offset] at hsmall
  let i : Fin k := ⟨(p - offset b) / 6, by omega⟩
  let d : Fin 6 := ⟨(p - offset b) % 6, by omega⟩
  have hd : p = offset b + 6 * i.val + d.val := by dsimp [i, d]; omega
  clear_value i d
  subst p
  let j := π i
  let beforeBit := xor b (accumulated π y i.val)
  let afterBit := xor b (accumulated π y (i.val + 1))
  have enter : afterBit = xor beforeBit (y j) := by
    dsimp [afterBit, beforeBit, j]; rw [acc_step, Bool.xor_assoc]
  have hc (r : Fin 6) : dataPoint π y b (offset b + 6 * i.val + r.val + 1) =
      cell j r (if r.val < 2 then beforeBit else afterBit) := by
    rw [data_point_cell]
    simp only [localLane, beforeBit, afterBit, j]
    split <;> rfl
  have hpos (r : Fin 6) : dataPoint π y b (offset b + 6 * i.val + (r.val + 1)) =
      cell j r (if r.val < 2 then beforeBit else afterBit) := by
    rw [← Nat.add_assoc]; exact hc r
  have h0 : dataPoint π y b (offset b + 6 * i.val + 1) = cell j 0 beforeBit := hpos 0
  have h1 : dataPoint π y b (offset b + 6 * i.val + 2) = cell j 1 beforeBit := hpos 1
  have h2 : dataPoint π y b (offset b + 6 * i.val + 3) = cell j 2 afterBit := hpos 2
  have h3 : dataPoint π y b (offset b + 6 * i.val + 4) = cell j 3 afterBit := hpos 3
  have h4 : dataPoint π y b (offset b + 6 * i.val + 5) = cell j 4 afterBit := hpos 4
  have h5 : dataPoint π y b (offset b + 6 * i.val + 6) = cell j 5 afterBit := hpos 5
  fin_cases d
  · change RawAdj _ (dataPoint π y b (offset b + 6 * i.val)) (dataPoint π y b (offset b + 6 * i.val + 1))
    rw [data_boundary, h0]
    exact adj_lr (red_mem π q y (i, beforeBit))
  · change RawAdj _ (dataPoint π y b (offset b + 6 * i.val + 1)) (dataPoint π y b (offset b + 6 * i.val + 2))
    rw [h0, h1]
    cases hb : beforeBit
    · exact adj_rl (fixed_mem π q y (.inl (j, 0)))
    · exact adj_rl (fixed_mem π q y (.inl (j, 1)))
  · change RawAdj _ (dataPoint π y b (offset b + 6 * i.val + 2)) (dataPoint π y b (offset b + 6 * i.val + 3))
    rw [h1, h2]
    change RawAdj _ (.inl (.blue false j beforeBit)) (.inr (.blue false j afterBit))
    rw [enter]
    exact adj_lr (blue_mem π q y (false, j, beforeBit))
  · change RawAdj _ (dataPoint π y b (offset b + 6 * i.val + 3)) (dataPoint π y b (offset b + 6 * i.val + 4))
    rw [h2, h3]
    cases hb : afterBit
    · exact adj_rl (fixed_mem π q y (.inl (j, 2)))
    · exact adj_rl (fixed_mem π q y (.inl (j, 3)))
  · change RawAdj _ (dataPoint π y b (offset b + 6 * i.val + 4)) (dataPoint π y b (offset b + 6 * i.val + 5))
    rw [h3, h4]
    have hne : j ≠ q := by
      intro h
      have e : i = π.symm q := π.eq_symm_apply.mpr h
      apply hn
      simp [dataCut, e]
    cases hb : afterBit
    · apply adj_lr
      simpa [blueEdge, hne] using blue_mem π q y (true, j, false)
    · exact adj_lr (fixed_mem π q y (.inl (j, 6)))
  · change RawAdj _ (dataPoint π y b (offset b + 6 * i.val + 5)) (dataPoint π y b (offset b + 6 * i.val + 6))
    rw [h4, h5]
    cases hb : afterBit
    · exact adj_rl (fixed_mem π q y (.inl (j, 4)))
    · exact adj_rl (fixed_mem π q y (.inl (j, 5)))

theorem data_cut_points {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (b : Bool) :
    let d := xor b (accumulated π y ((π.symm q).val + 1))
    dataPoint π y b (dataCut π q b) = cell q 3 d ∧
    dataPoint π y b (dataCut π q b + 1) = cell q 4 d := by
  dsimp only
  constructor
  · simpa [dataCut, localLane] using data_point_cell π y b (π.symm q) 3
  · simpa [dataCut, localLane] using data_point_cell π y b (π.symm q) 4

end ThreePath

namespace ThreePath

open Finset
open scoped Classical

def onRails {α : Type*} (data : Bool → α) (aux : α) (i : Fin 3) : α :=
  match i with
  | 0 => data false
  | 1 => data true
  | _ => aux

def basePoint {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (y : Fin k → Bool)
    (x : Point) : RawVertex k := onRails (fun b => dataPoint π y b x.2) (auxPoint k x.2) x.1

def baseLength (k : ℕ) : Fin 3 → ℕ := onRails (fun b => offset b + 6 * k) (padding k + 2 * k + 1)

def cuts {k : ℕ} (π : Equiv.Perm (Fin k)) (q : Fin k) : Fin 3 → ℕ :=
  onRails (dataCut π q) (padding k + 2 * q.val)

def twist (b : Bool) : Equiv.Perm (Fin 3) := Equiv.swap (rail b) 2

theorem base_decode {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (y : Fin k → Bool)
    (x : Point) (h : x.2 ≤ baseLength k x.1) : pointAddress π y (address (basePoint π y x)) = x := by
  rcases x with ⟨i, p⟩
  fin_cases i
  · exact decode_data π y false p h
  · exact decode_data π y true p h
  · change pointAddress π y (address (auxPoint k p)) = (2, p)
    rw [decode_aux k p h]
    rfl

theorem cuts_lt {k : ℕ} (π : Equiv.Perm (Fin k)) (q : Fin k) (i : Fin 3) :
    cuts π q i < baseLength k i := by
  have hq := q.isLt
  have hp := (π.symm q).isLt
  fin_cases i <;> simp [cuts, baseLength, onRails, dataCut, offset] <;> omega

theorem base_ordinary {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (i : Fin 3) (p : ℕ) (hp : p < baseLength k i) (hn : p ≠ cuts π q i) :
    RawAdj (network π q y) (basePoint π y (i, p)) (basePoint π y (i, p + 1)) := by
  fin_cases i
  · exact data_ordinary π q y false p hp hn
  · exact data_ordinary π q y true p hp hn
  · exact aux_ordinary π q y p hp hn

theorem base_cross {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool)
    (i : Fin 3) :
    let ρ := twist (accumulated π y ((π.symm q).val + 1))
    RawAdj (network π q y) (basePoint π y (i, cuts π q i)) (basePoint π y (ρ i, cuts π q (ρ i) + 1)) := by
  dsimp only
  have hx := data_cut_points π q y false
  have hy := data_cut_points π q y true
  have dat : RawAdj (network π q y) (.inl (.blue true q false)) (.inr (.blue true q true)) := by
    apply adj_lr
    simpa [blueEdge] using blue_mem π q y (true, q, false)
  have aux : RawAdj (network π q y) (.inl (.blue true q true)) (.inr (.blue true q false)) := by
    apply adj_lr
    simpa [blueEdge] using blue_mem π q y (true, q, true)
  have passthrough : RawAdj (network π q y) (.inl (.pass q)) (.inr (.pass q)) :=
    adj_lr (fixed_mem π q y (.inl (q, 6)))
  cases h : accumulated π y ((π.symm q).val + 1)
  · simp [h, cell] at hx hy
    fin_cases i
    · change RawAdj _ (dataPoint π y false (dataCut π q false)) (auxPoint k (padding k + 2 * q.val + 1))
      rw [hx.1, aux_query_r]; exact dat
    · change RawAdj _ (dataPoint π y true (dataCut π q true)) (dataPoint π y true (dataCut π q true + 1))
      rw [hy.1, hy.2]; exact passthrough
    · change RawAdj _ (auxPoint k (padding k + 2 * q.val)) (dataPoint π y false (dataCut π q false + 1))
      rw [aux_query_l, hx.2]; exact aux
  · simp [h, cell] at hx hy
    fin_cases i
    · change RawAdj _ (dataPoint π y false (dataCut π q false)) (dataPoint π y false (dataCut π q false + 1))
      rw [hx.1, hx.2]; exact passthrough
    · change RawAdj _ (dataPoint π y true (dataCut π q true)) (auxPoint k (padding k + 2 * q.val + 1))
      rw [hy.1, aux_query_r]; exact dat
    · change RawAdj _ (auxPoint k (padding k + 2 * q.val)) (dataPoint π y true (dataCut π q true + 1))
      rw [aux_query_l, hy.2]; exact aux

theorem network_geometry {k n : ℕ} [NeZero k] (L : Port k (k + 1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool) :
    let D := (network π q y).image (placeEdge L R)
    (∃ f : Vertex n ≃ Fin (2 * n), ∀ e ∈ D, Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val = 1) ∧
    (univ.filter (fun x : Vertex n =>
      (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1)).card = 6 ∧
    D.card = 16 * k + 1 ∧ (Good (L .pin) (R .pin) D ↔ accumulated π y ((π.symm q).val + 1) = true) := by
  classical
  let cut := cuts π q
  let tail i := baseLength k i - cut i - 1
  let ρ := twist (accumulated π y ((π.symm q).val + 1))
  let D := (network π q y).image (placeEdge L R)
  let pt x := placeVertex L R (basePoint π y x)
  have lens (i : Fin 3) : lengths cut tail i = baseLength k i := by
    have h : cut i < baseLength k i := cuts_lt π q i
    dsimp [lengths, tail]; omega
  have total : (∑ i, lengths cut tail i) = 16 * k + 1 := by
    simp only [lens, Fin.sum_univ_three]
    change (2 + 6 * k) + (0 + 6 * k) + (padding k + 2 * k + 1) = _
    dsimp [padding]
    have hk := NeZero.pos k
    omega
  have transfer (x x' : Point) (h : RawAdj (network π q y) (basePoint π y x) (basePoint π y x')) :
      ∃ e ∈ D, Joins e (pt x) (pt x') := by
    obtain ⟨e, he, hj⟩ := h
    exact ⟨_, mem_image_of_mem _ he, place_joins L R hj⟩
  have hv (x x' : Point) (hx : x.2 ≤ lengths cut tail x.1) (hx' : x'.2 ≤ lengths cut tail x'.1)
      (he : pt x = pt x') : x = x' := by
    rw [lens] at hx hx'
    have he' := (placeVertex L R).injective he
    exact (base_decode π y x hx).symm.trans ((congrArg (fun z => pointAddress π y (address z)) he').trans (base_decode π y x' hx'))
  have ord i j (hj : j < lengths cut tail i) (hn : j ≠ cut i) :
      ∃ e ∈ D, Joins e (pt (i, j)) (pt (i, j + 1)) := by
    rw [lens] at hj
    exact transfer _ _ (base_ordinary π q y i j hj hn)
  have cr i : ∃ e ∈ D, Joins e (pt (i, cut i)) (pt (ρ i, cut (ρ i) + 1)) :=
    transfer _ _ (base_cross π q y i)
  have ht : pt (2, lengths cut tail 2) = Sum.inr (R .pin) := by
    rw [lens]
    change placeVertex L R (auxPoint k (padding k + 2 * k + 1)) = _
    rw [aux_end]; rfl
  have hc : D.card ≤ ∑ i, lengths cut tail i := by rw [total]; exact card_image_le.trans (network_card_le π q y)
  obtain ⟨hgeo, hdeg, hcard, hgood⟩ := splice_certificate D (L .pin) (R .pin) cut tail ρ pt hv ord cr 0 2 rfl ht hc
  refine ⟨hgeo, hdeg, hcard.trans total, hgood.trans ?_⟩
  dsimp only [ρ]
  cases accumulated π y ((π.symm q).val + 1) <;> decide

end ThreePath

namespace ThreePathBlue

open Finset

open scoped BigOperators

theorem c4_ex {n : ℕ} (hn : 1024 ≤ n) (A : Finset (Fin n × Fin n)) (hA : n * n ≤ 3 * A.card) (UL UR : Finset (Fin n))
    (hU : 50 * (UL.card + UR.card) ≤ n) :
    ∃ l1 l2 r1 r2 : Fin n, l1 ≠ l2 ∧ r1 ≠ r2 ∧ l1 ∉ UL ∧ l2 ∉ UL ∧ r1 ∉ UR ∧ r2 ∉ UR ∧
      (l1, r1) ∈ A ∧ (l1, r2) ∈ A ∧ (l2, r1) ∈ A ∧ (l2, r2) ∈ A := by
  classical
  let A' := A.filter fun x => x.1 ∉ UL ∧ x.2 ∉ UR
  by_contra hno
  push Not at hno
  let d : Fin n → ℕ := fun l => (A'.filter fun x => x.1 = l).card
  have hsum : ∑ l, d l = A'.card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  have hd : ∀ l, d l = (univ.filter fun r => (l, r) ∈ A').card := by
    intro l
    refine card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← h2]; exact h1
    · intro x hx y hy e
      exact Prod.ext ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) e
    · intro r hr
      exact ⟨(l, r), mem_filter.2 ⟨(mem_filter.1 hr).2, rfl⟩, rfl⟩
  have hsq : ∑ l, d l ^ 2 ≤ A'.card + n * n := by
    have h1 : ∀ l, d l ^ 2 = ∑ z : Fin n × Fin n, if (l, z.1) ∈ A' ∧ (l, z.2) ∈ A' then 1 else 0 := by
      intro l
      rw [hd, sq, ← card_product, card_eq_sum_ones, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext z; simp
    rw [sum_congr rfl fun l _ => h1 l, sum_comm]
    have h2 : ∀ z : Fin n × Fin n, (∑ l, if (l, z.1) ∈ A' ∧ (l, z.2) ∈ A' then 1 else 0) ≤ (if z.1 = z.2 then ∑ l, (if (l, z.1) ∈ A' then 1 else 0) else 0) + 1 := by
      intro z
      by_cases hz : z.1 = z.2
      · rw [ite_eq_left hz, ← hz]; simp
      · rw [ite_eq_right hz, zero_add, ← card_filter]
        refine card_le_one.2 fun a ha b hb => ?_
        by_contra hab
        obtain ⟨a1, a2⟩ := (mem_filter.1 ha).2
        obtain ⟨b1, b2⟩ := (mem_filter.1 hb).2
        have m1 := mem_filter.1 a1; have m2 := mem_filter.1 a2; have m3 := mem_filter.1 b1; have m4 := mem_filter.1 b2
        exact hno a b z.1 z.2 hab hz m1.2.1 m3.2.1 m1.2.2 m2.2.2 m1.1 m2.1 m3.1 m4.1
    refine (sum_le_sum fun z _ => h2 z).trans ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ (by simp [Fintype.card_prod])
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm, ← hsum]
    refine le_of_eq (sum_congr rfl fun l _ => ?_)
    rw [hd, card_filter]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℕ)) d
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hcs
  rw [hsum] at hcs
  have hle : A'.card ≤ n * n := by
    have := card_le_univ A'; rwa [Fintype.card_prod, Fintype.card_fin] at this
  have e1 : n * n ≤ 4 * A'.card :=
    ThreePathPacking.available_card A UL UR hA (by omega)
  have e2 : A'.card ^ 2 ≤ n * (2 * (n * n)) := hcs.trans (Nat.mul_le_mul_left _ (hsq.trans (by omega)))
  have e3 : (n * n) ^ 2 ≤ 16 * A'.card ^ 2 := by nlinarith
  have e4 : (n * n) ^ 2 ≤ 32 * (n * (n * n)) := by linarith
  have e5 : 1024 * (n * (n * n)) ≤ (n * n) ^ 2 := by
    have : (n * n) ^ 2 = n * (n * (n * n)) := by ring
    rw [this]; exact Nat.mul_le_mul_right _ hn
  have e6 : 0 < n * (n * n) := by positivity
  omega

theorem c4_family {n : ℕ} (hn : 1024 ≤ n) (Q : ℕ → Finset (Fin n × Fin n)) (hQ : ∀ T, n * n ≤ 3 * (Q T).card) (s t : Fin n) (M : ℕ)
    (hM : 200 * M ≤ n + 100) :
    ∃ lc rc : ℕ → Bool → Fin n, (∀ T < M, ∀ a b, (lc T a, rc T b) ∈ Q T) ∧
      (∀ T < M, ∀ a, lc T a ≠ s ∧ rc T a ≠ t) ∧
      (∀ T < M, ∀ T' < M, ∀ a b, lc T a = lc T' b → T = T' ∧ a = b) ∧
      (∀ T < M, ∀ T' < M, ∀ a b, rc T a = rc T' b → T = T' ∧ a = b) := by
  classical
  induction M with
  | zero => exact ⟨fun _ _ => s, fun _ _ => t, fun T h => by omega, fun T h => by omega, fun T h => by omega, fun T h => by omega⟩
  | succ M ih =>
    obtain ⟨lc, rc, i1, i2, i3, i4⟩ := ih (by omega)
    let UL : Finset (Fin n) := insert s ((range M ×ˢ univ).image fun z => lc z.1 z.2)
    let UR : Finset (Fin n) := insert t ((range M ×ˢ univ).image fun z => rc z.1 z.2)
    have cL : UL.card ≤ 2 * M + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
      rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.mul_comm]
    have cR : UR.card ≤ 2 * M + 1 := by
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
      rw [card_product, card_range, card_univ, Fintype.card_bool, Nat.mul_comm]
    obtain ⟨l1, l2, r1, r2, hl, hr, a1, a2, a3, a4, b1, b2, b3, b4⟩ := c4_ex hn (Q M) (hQ M) UL UR (by omega)
    have nL : ∀ l, l ∉ UL → l ≠ s ∧ ∀ T < M, ∀ a, lc T a ≠ l := fun l h =>
      ⟨fun e => h (e ▸ mem_insert_self _ _), fun T hT a e => h (mem_insert_of_mem (mem_image.2 ⟨(T, a), by simpa using hT, e⟩))⟩
    have nR : ∀ l, l ∉ UR → l ≠ t ∧ ∀ T < M, ∀ a, rc T a ≠ l := fun l h =>
      ⟨fun e => h (e ▸ mem_insert_self _ _), fun T hT a e => h (mem_insert_of_mem (mem_image.2 ⟨(T, a), by simpa using hT, e⟩))⟩
    let L : Bool → Fin n := fun b => if b then l2 else l1
    let R : Bool → Fin n := fun b => if b then r2 else r1
    have Lm : ∀ b, L b ∉ UL := by intro b; cases b <;> simp [L, a1, a2]
    have Rm : ∀ b, R b ∉ UR := by intro b; cases b <;> simp [R, a3, a4]
    have Li : ∀ a b, L a = L b → a = b := by intro a b; cases a <;> cases b <;> simp [L, hl, hl.symm]
    have Ri : ∀ a b, R a = R b → a = b := by intro a b; cases a <;> cases b <;> simp [R, hr, hr.symm]
    refine ⟨Function.update lc M L, Function.update rc M R, fun T hT a b => ?_, fun T hT a => ?_, fun T hT T' hT' a b e => ?_, fun T hT T' hT' a b e => ?_⟩
    · by_cases h : T = M
      · subst h
        rw [Function.update_self, Function.update_self]
        cases a <;> cases b <;> simp [L, R, b1, b2, b3, b4]
      · rw [Function.update_of_ne h, Function.update_of_ne h]; exact i1 T (by omega) a b
    · by_cases h : T = M
      · subst h
        rw [Function.update_self, Function.update_self]
        exact ⟨(nL _ (Lm a)).1, (nR _ (Rm a)).1⟩
      · rw [Function.update_of_ne h, Function.update_of_ne h]; exact i2 T (by omega) a
    · by_cases h : T = M <;> by_cases h' : T' = M
      · subst h; subst h'
        rw [Function.update_self] at e
        exact ⟨rfl, Li _ _ e⟩
      · subst h
        rw [Function.update_self, Function.update_of_ne h'] at e
        exact absurd e.symm ((nL _ (Lm a)).2 T' (by omega) b)
      · subst h'
        rw [Function.update_self, Function.update_of_ne h] at e
        exact absurd e ((nL _ (Lm b)).2 T (by omega) a)
      · rw [Function.update_of_ne h, Function.update_of_ne h'] at e
        exact i3 T (by omega) T' (by omega) a b e
    · by_cases h : T = M <;> by_cases h' : T' = M
      · subst h; subst h'
        rw [Function.update_self] at e
        exact ⟨rfl, Ri _ _ e⟩
      · subst h
        rw [Function.update_self, Function.update_of_ne h'] at e
        exact absurd e.symm ((nR _ (Rm a)).2 T' (by omega) b)
      · subst h'
        rw [Function.update_self, Function.update_of_ne h] at e
        exact absurd e ((nR _ (Rm b)).2 T (by omega) a)
      · rw [Function.update_of_ne h, Function.update_of_ne h'] at e
        exact i4 T (by omega) T' (by omega) a b e

end ThreePathBlue

namespace ThreePath

open Finset ThreePathPacking

private theorem port_card_bound {k m : ℕ} (hm : m ≤ k+1) :
    Fintype.card (Port k m) ≤ 8*k+4 := by
  rw [Fintype.card_congr (portShape k m)]
  simp only [Fixed, Moving, Fintype.card_sum, Fintype.card_prod, Fintype.card_unit,
    Fintype.card_fin, Fintype.card_bool]
  omega

private theorem extendFixed {k m n : ℕ} (fixed : Fixed k ↪ Fin n)
    (size : Fintype.card (Port k m) ≤ n) :
    ∃ e : Port k m ↪ Fin n, ∀ x : Fixed k, e ((portShape k m).symm (.inl x)) = fixed x := by
  classical
  let used := (univ : Finset (Fixed k)).map fixed
  let spare := usedᶜ
  have sizes : Fintype.card (Fixed k) + Fintype.card (Moving k m) ≤ n := by
    rwa [Fintype.card_congr (portShape k m), Fintype.card_sum] at size
  have hroom : Fintype.card (Moving k m) ≤ Fintype.card ↥spare := by
    rw [Fintype.card_coe]
    have remaining : spare.card = n - Fintype.card (Fixed k) := by
      simp only [spare, card_compl, card_univ, Fintype.card_fin, used, card_map]
    omega
  obtain ⟨extra⟩ := Function.Embedding.nonempty_of_card_le hroom
  let f : Fixed k ⊕ Moving k m → Fin n := Sum.elim fixed (fun x => (extra x).val)
  have occupied (x : Fixed k) : fixed x ∈ used := mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have fresh (y : Moving k m) : (extra y).val ∉ used := mem_compl.mp (extra y).property
  have inj : Function.Injective f := by
    rintro (x | x) (y | y) h
    · exact congrArg Sum.inl (fixed.injective h)
    · change fixed x = (extra y).val at h
      exact False.elim (fresh y (h ▸ occupied x))
    · change (extra x).val = fixed y at h
      exact False.elim (fresh x (h.symm ▸ occupied y))
    · exact congrArg Sum.inr (extra.injective (Subtype.ext h))
  refine ⟨(portShape k m).toEmbedding.trans ⟨f, inj⟩, fun x => ?_⟩
  change f ((portShape k m) ((portShape k m).symm (.inl x))) = fixed x
  rw [Equiv.apply_symm_apply]
  rfl

private def redPort {k m : ℕ} : Port k m → Bool
  | .red .. => true
  | _ => false

private def reserved {k m n : ℕ} (e : Port k m ↪ Fin n) : Finset (Fin n) :=
  (univ.filter fun p => redPort p = false).map e

private theorem reserved_iff {k m n : ℕ} (e : Port k m ↪ Fin n) (p : Port k m) :
    e p ∈ reserved e ↔ redPort p = false := by
  constructor
  · intro h
    obtain ⟨q, hq, hqp⟩ := mem_map.mp h
    obtain rfl := e.injective hqp
    exact (mem_filter.mp hq).2
  · intro h
    exact mem_map.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

private theorem reserved_size {k m n : ℕ} (e : Port k m ↪ Fin n) :
    (reserved e).card ≤ Fintype.card (Port k m) := by
  simpa [reserved] using
    (card_filter_le (s := (univ : Finset (Port k m))) (p := fun p => redPort p = false))

private def moveFree {n : ℕ} {U : Finset (Fin n)} (g : Equiv.Perm (Free U)) (x : Fin n) : Fin n :=
  if h : x ∈ U then x else (g ⟨x, h⟩).val

private theorem moveFree_inj {n : ℕ} {U : Finset (Fin n)} (g : Equiv.Perm (Free U)) :
    Function.Injective (moveFree g) := by
  intro x y e
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
  · simpa [moveFree, hx, hy] using e
  · simp only [moveFree, dite_eq_left hx, dite_eq_right hy] at e
    exact False.elim ((g ⟨y, hy⟩).property (e ▸ hx))
  · simp only [moveFree, dite_eq_right hx, dite_eq_left hy] at e
    exact False.elim ((g ⟨x, hx⟩).property (e.symm ▸ hy))
  · simp only [moveFree, dite_eq_right hx, dite_eq_right hy] at e
    exact congrArg Subtype.val (g.injective (Subtype.ext e))

theorem previous_inj {k : ℕ} (π : Equiv.Perm (Fin k)) :
    Function.Injective (previous π) := by
  intro i j e
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · exact Fin.ext (hi.trans hj.symm)
  · simp only [previous, dite_eq_left hi, dite_eq_right hj] at e
    have he := congrArg Fin.val e
    simp only [Fin.val_last, Fin.val_castSucc] at he
    have hb := (π ⟨j.val - 1, by omega⟩).isLt
    omega
  · simp only [previous, dite_eq_right hi, dite_eq_left hj] at e
    have he := congrArg Fin.val e
    simp only [Fin.val_last, Fin.val_castSucc] at he
    have hb := (π ⟨i.val - 1, by omega⟩).isLt
    omega
  · simp only [previous, dite_eq_right hi, dite_eq_right hj, Fin.castSucc_inj] at e
    have he := congrArg Fin.val (π.injective e)
    apply Fin.ext
    dsimp at he
    omega

private def blueIndex {k : ℕ} (p : Bool × Fin k) : Fin (2*k) :=
  ⟨p.2.val + (if p.1 then k else 0), by have := p.2.isLt; split <;> omega⟩

private theorem blueIndex_inj {k : ℕ} : Function.Injective (@blueIndex k) := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have hi := i.isLt
  have hj := j.isLt
  have e := congrArg Fin.val h
  cases a <;> cases b <;> simp [blueIndex] at e
  all_goals first | omega | exact congrArg (Prod.mk _) (Fin.ext (by omega))

private def fixedOf {k n : ℕ} (pin : Fin n) (f : ℕ → Bool → Fin n)
    (avoid : ∀ i < 2*k, ∀ b, f i b ≠ pin)
    (unique : ∀ i < 2*k, ∀ j < 2*k, ∀ a b, f i a = f j b → i = j ∧ a = b) :
    Fixed k ↪ Fin n where
  toFun := Sum.elim (fun _ => pin) (fun p => f (blueIndex p.1) p.2)
  inj' := by
    rintro (_ | ⟨x, a⟩) (_ | ⟨y, b⟩) e
    · congr
    · exact False.elim (avoid _ (blueIndex y).isLt _ e.symm)
    · exact False.elim (avoid _ (blueIndex x).isLt _ e)
    · obtain ⟨he, hbit⟩ := unique _ (blueIndex x).isLt _ (blueIndex y).isLt _ _ e
      exact congrArg Sum.inr (Prod.ext (blueIndex_inj (Fin.ext he)) hbit)

private theorem basePlacement {n k : ℕ} (hpos : 0 < k) (hn : 4096*k ≤ n)
    (A : Finset (Fin n × Fin n)) (hB : n*n ≤ 3*Aᶜ.card) (s t : Fin n) :
    ∃ (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n),
      L .pin = s ∧ R .pin = t ∧
        ∀ u j a b, (L (.blue u j a), R (.blue u j b)) ∉ A := by
  obtain ⟨lc, rc, owned, avoid, unique_l, unique_r⟩ :=
    ThreePathBlue.c4_family (by omega) (fun _ => Aᶜ) (fun _ => hB) s t (2*k) (by omega)
  let fixed_l : Fixed k ↪ Fin n :=
    fixedOf s lc (fun i hi b => (avoid i hi b).1) unique_l
  let fixed_r : Fixed k ↪ Fin n :=
    fixedOf t rc (fun i hi b => (avoid i hi b).2) unique_r
  obtain ⟨L, hL⟩ := extendFixed (m := k+1) fixed_l
    ((port_card_bound (k := k) (m := k+1) (by omega)).trans (by omega))
  obtain ⟨R, hR⟩ := extendFixed (m := k) fixed_r
    ((port_card_bound (k := k) (m := k) (by omega)).trans (by omega))
  refine ⟨L, R, hL (.inl ()), hR (.inl ()), fun u j a b => ?_⟩
  have hl := hL (.inr ((u, j), a))
  have hr := hR (.inr ((u, j), b))
  change L (.blue u j a) = lc (blueIndex (u, j)) a at hl
  change R (.blue u j b) = rc (blueIndex (u, j)) b at hr
  rw [hl, hr]
  exact mem_compl.mp (owned _ (blueIndex (u, j)).isLt a b)

private def redInFree {k m n : ℕ} (e : Port k m ↪ Fin n) :
    (Fin m × Bool) ↪ Free (reserved e) where
  toFun p := ⟨e (.red p.1 p.2), by simp [reserved_iff, redPort]⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ eq
    have h := e.injective (congrArg Subtype.val eq)
    simpa using h

theorem port_placement {n k : ℕ} (hpos : 0 < k) (hn : 4096*k ≤ n)
    (A : Finset (Fin n × Fin n)) (ha : n*n ≤ 3*A.card) (hb : n*n ≤ 3*Aᶜ.card)
    (s t : Fin n) :
    ∃ (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
      (F : Finset (Equiv.Perm (Fin k))),
      L .pin = s ∧ R .pin = t ∧ k.factorial ≤ 16^k*F.card ∧
      (∀ u j a b, (L (.blue u j a), R (.blue u j b)) ∉ A) ∧
      ∀ π ∈ F, ∀ i b, (L (.red (previous π i) b), R (.red (π i) b)) ∈ A := by
  classical
  obtain ⟨L₀, R₀, left_pin, right_pin, blue⟩ := basePlacement hpos hn A hb s t
  let idx : Fin (2*k) ≃ Fin k × Bool := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let samples (π : Equiv.Perm (Fin k)) :
      Samples (2*k) (Free (reserved L₀)) (Free (reserved R₀)) :=
    let leftIndex : Fin k ↪ Fin (k+1) := ⟨previous π, previous_inj π⟩
    let lane := Function.Embedding.refl Bool
    ((idx.toEmbedding.trans (leftIndex.prodMap lane)).trans (redInFree L₀),
      (idx.toEmbedding.trans (π.toEmbedding.prodMap lane)).trans (redInFree R₀))
  have left_count := (reserved_size L₀).trans (port_card_bound (k := k) (m := k+1) (by omega))
  have right_count := (reserved_size R₀).trans (port_card_bound (k := k) (m := k) (by omega))
  obtain ⟨g, enough⟩ :=
    find_frame A ha (reserved L₀) (reserved R₀) (by omega) samples
  let F := univ.filter fun π => ∀ j, recorded (move g (samples π)) j ∈ A
  have power : (4 : ℕ) ^ (2*k) = 16^k := by rw [pow_mul]; norm_num
  have packed : k.factorial ≤ 16 ^ k * F.card := by
    simpa [F, Fintype.card_perm, power] using enough
  let L := L₀.trans ⟨moveFree g.1, moveFree_inj g.1⟩
  let R := R₀.trans ⟨moveFree g.2, moveFree_inj g.2⟩
  have fixedL (p) (hp : redPort p = false) : L p = L₀ p := by
    change moveFree g.1 (L₀ p) = L₀ p
    exact dite_eq_left ((reserved_iff L₀ p).mpr hp)
  have fixedR (p) (hp : redPort p = false) : R p = R₀ p := by
    change moveFree g.2 (R₀ p) = R₀ p
    exact dite_eq_left ((reserved_iff R₀ p).mpr hp)
  refine ⟨L, R, F, (fixedL .pin rfl).trans left_pin, (fixedR .pin rfl).trans right_pin,
    packed, fun u j a b => ?_, fun π hπ i b => ?_⟩
  · rw [fixedL _ rfl, fixedR _ rfl]
    exact blue u j a b
  · let z := idx.symm (i,b)
    have hz : idx z = (i,b) := idx.apply_symm_apply _
    have belongs := (mem_filter.mp hπ).2 z
    have hx : L₀ (.red (previous π i) b) ∉ reserved L₀ :=
      (redInFree L₀ (previous π i,b)).property
    have hy : R₀ (.red (π i) b) ∉ reserved R₀ :=
      (redInFree R₀ (π i,b)).property
    have he : recorded (move g (samples π)) z =
        (L (.red (previous π i) b), R (.red (π i) b)) := by
      change ((g.1 (redInFree L₀ (previous π (idx z).1, (idx z).2))).val,
        (g.2 (redInFree R₀ (π (idx z).1, (idx z).2))).val) =
          (moveFree g.1 (L₀ (.red (previous π i) b)), moveFree g.2 (R₀ (.red (π i) b)))
      rw [hz]
      rw [moveFree, moveFree, dite_eq_right hx, dite_eq_right hy]
      rfl
    exact he ▸ belongs

end ThreePath

namespace PrefixCount

private theorem fixedQueries {k m : ℕ}
    (P : Finset (Equiv.Perm (Fin k))) (Q : Finset (Fin k))
    (observe : Equiv.Perm (Fin k) → Fin k → Finset (Fin k))
    (options : Fin k → Finset (Finset (Fin k)))
    (size_observation : ∀ π q, (observe π q).card = (π.symm q).val + 1)
    (size_options : ∀ q, (options q).card ≤ m)
    (valid : ∀ π ∈ P, ∀ q ∈ Q, observe π q ∈ options q) :
    P.card ≤ m ^ Q.card * k ^ (k - Q.card) := by
  classical
  let index (q : Fin k) : ↥(options q) ↪ Fin m :=
    (Fintype.equivFin _).toEmbedding.trans
      (Fin.castLEEmb (by simpa using size_options q))
  let code (π : ↥P) : (↥Q → Fin m) × (↥(Qᶜ) → Fin k) :=
    (fun q => index q ⟨observe π q, valid π π.property q q.property⟩,
      fun q => π.val.symm q)
  have injective_code : Function.Injective code := by
    intro π τ eq
    apply Subtype.ext
    suffices π.val.symm = τ.val.symm by simpa using congrArg Equiv.symm this
    apply Equiv.ext
    intro q
    apply Fin.ext
    by_cases hq : q ∈ Q
    · have eq_index := congrArg (fun c : (↥Q → Fin m) × (↥(Qᶜ) → Fin k) =>
          c.1 ⟨q, hq⟩) eq
      have eq_obs : observe π q = observe τ q :=
        congrArg Subtype.val ((index q).injective eq_index)
      have eq_size := congrArg Finset.card eq_obs
      rw [size_observation, size_observation] at eq_size
      exact Nat.add_right_cancel eq_size
    · have hqc : q ∈ Qᶜ := Finset.mem_compl.mpr hq
      exact congrArg (fun c : (↥Q → Fin m) × (↥(Qᶜ) → Fin k) =>
        (c.2 ⟨q, hqc⟩).val) eq
  simpa [Fintype.card_fun, Finset.card_compl] using Fintype.card_le_of_injective code injective_code

theorem card_le {k m r : ℕ}
    (P : Finset (Equiv.Perm (Fin k)))
    (observe : Equiv.Perm (Fin k) → Fin k → Finset (Fin k))
    (options : Fin k → Finset (Finset (Fin k)))
    (size_observation : ∀ π q, (observe π q).card = (π.symm q).val + 1)
    (size_options : ∀ q, (options q).card ≤ m)
    (enough : ∀ π ∈ P, r ≤ (Finset.univ.filter (fun q => observe π q ∈ options q)).card) :
    P.card ≤ k.choose r * m ^ r * k ^ (k - r) := by
  classical
  let choices := (Finset.univ : Finset (Fin k)).powersetCard r
  let group (Q : Finset (Fin k)) := P.filter (fun π => ∀ q ∈ Q, observe π q ∈ options q)
  have cover : P ⊆ choices.biUnion group := by
    intro π hπ
    obtain ⟨Q, subset, size⟩ := Finset.exists_subset_card_eq (enough π hπ)
    refine Finset.mem_biUnion.mpr ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, size⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hπ, fun q hq => (Finset.mem_filter.mp (subset hq)).2⟩
  calc
    P.card ≤ (choices.biUnion group).card := Finset.card_le_card cover
    _ ≤ ∑ Q ∈ choices, (group Q).card := Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ choices, m ^ r * k ^ (k - r) := by
      apply Finset.sum_le_sum
      intro Q hQ
      have size : Q.card = r := (Finset.mem_powersetCard.mp hQ).2
      simpa [size] using fixedQueries (group Q) Q observe options size_observation size_options
        (fun π hπ => (Finset.mem_filter.mp hπ).2)
    _ = k.choose r * m ^ r * k ^ (k - r) := by
      simp [choices, Finset.card_powersetCard, Nat.mul_assoc]

end PrefixCount

namespace WalshList

variable {α : Type*} [DecidableEq α] [Fintype α]

def bitSign (b : Bool) : ℝ := if b then -1 else 1

theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by
  cases b <;> norm_num [bitSign]

theorem bitSign_mul (b c : Bool) :
    bitSign b * bitSign c = 2 * (if b = c then 1 else 0) - 1 := by
  cases b <;> cases c <;> norm_num [bitSign]

def parity (q : Finset α) (y : α → Bool) : ℝ :=
  ∏ i, if i ∈ q then bitSign (y i) else 1

theorem parity_eq_power (q : Finset α) (y : α → Bool) :
    parity q y = (-1 : ℝ) ^ (q.filter fun i => y i = true).card := by
  classical
  rw [parity, ← Finset.prod_filter]
  have indices : Finset.univ.filter (fun i => i ∈ q) = q := by ext; simp
  rw [indices]
  simp only [bitSign]
  rw [← Finset.prod_filter, Finset.prod_const]

def score (decode : (α → Bool) → ℝ) (q : Finset α) : ℝ :=
  ∑ y, decode y * parity q y

private theorem orthogonal (q r : Finset α) :
    (∑ y : α → Bool, parity q y * parity r y) =
      if q = r then (Fintype.card (α → Bool) : ℝ) else 0 := by
  classical
  let f (i : α) (b : Bool) :=
    (if i ∈ q then bitSign b else 1) * (if i ∈ r then bitSign b else 1)
  simp only [parity, ← Finset.prod_mul_distrib]
  change (∑ y : α → Bool, ∏ i, f i (y i)) = _
  rw [← Fintype.prod_sum f]
  by_cases h : q = r
  · subst r
    have two (i : α) : ∑ b : Bool, f i b = 2 := by
      by_cases hi : i ∈ q <;> norm_num [f, bitSign, Fintype.univ_bool, hi]
    simp_rw [two]
    simp
  · have hm : ∃ i : α, ¬ (i ∈ q ↔ i ∈ r) := by
      by_contra! he
      exact h (Finset.ext he)
    obtain ⟨i, hi⟩ := hm
    have zero : ∑ b : Bool, f i b = 0 := by
      by_cases hq : i ∈ q <;> by_cases hr : i ∈ r
      all_goals simp_all [f, bitSign, Fintype.univ_bool]
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) zero

theorem card_high_scores
    (decode : (α → Bool) → ℝ) (unit_bound : ∀ y, (decode y) ^ 2 ≤ 1) (a : ℕ) :
    (Finset.univ.filter fun q : Finset α =>
      (Fintype.card (α → Bool) : ℝ) ≤ (2 * (a : ℝ)) * score decode q).card ≤ 4 * a ^ 2 := by
  classical
  let d : ℝ := Fintype.card (α → Bool)
  let high := (Finset.univ : Finset (Finset α)).filter (fun q => d ≤ (2 * (a : ℝ)) * score decode q)
  let m : ℝ := high.card
  let g (y : α → Bool) := ∑ q ∈ high, parity q y
  let total : ℝ := ∑ y, decode y * g y
  have positive_d : 0 < d := by
    have : Nonempty (α → Bool) := ⟨fun _ => false⟩
    change (0 : ℝ) < (Fintype.card (α → Bool) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (α → Bool))
  have nonneg_m : 0 ≤ m := Nat.cast_nonneg _
  have corr : total = ∑ q ∈ high, score decode q := by
    simp only [total, g, Finset.mul_sum, score]
    exact Finset.sum_comm
  have low : m * d ≤ (2 * (a : ℝ)) * total := by
    rw [corr, Finset.mul_sum]
    simpa [m, nsmul_eq_mul] using
      (Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2 :
        (∑ _q ∈ high, d) ≤ ∑ q ∈ high, (2 * (a : ℝ)) * score decode q)
  have norm_g : (∑ y, g y ^ 2) = m * d := by
    simp only [g, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (α → Bool))), orthogonal]
    simp [d, m, nsmul_eq_mul]
  have upper : total ^ 2 ≤ d * (m * d) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ decode g
    rw [norm_g] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg nonneg_m positive_d.le))
    simpa [d] using (Finset.sum_le_sum fun y _ => unit_bound y :
      (∑ y, decode y ^ 2) ≤ ∑ _y : α → Bool, (1 : ℝ))
  change high.card ≤ 4 * a ^ 2
  by_contra! too_many
  have lt : 4 * (a : ℝ) ^ 2 < m := by
    change 4 * (a : ℝ) ^ 2 < (high.card : ℝ)
    exact_mod_cast too_many
  have positive_m : 0 < m := (by positivity : 0 ≤ 4 * (a : ℝ) ^ 2).trans_lt lt
  have cross := mul_lt_mul_of_pos_right lt (mul_pos positive_m (sq_pos_of_pos positive_d))
  have sq_low := pow_le_pow_left₀ (mul_nonneg nonneg_m positive_d.le) low 2
  have sq_high := mul_le_mul_of_nonneg_left upper (sq_nonneg (2 * (a : ℝ)))
  nlinarith only [cross, sq_low, sq_high]

end WalshList

namespace ProtocolCount

private theorem sum_bound_of_few_high {k a : ℕ} (positive : 0 < a)
    (f : Fin k → ℝ) (unit_bound : ∀ q, f q ≤ 1)
    (few : (Finset.univ.filter (fun q => 1 ≤ (2 * (a : ℝ)) * f q)).card < k / (4 * a)) :
    (4 * (a : ℝ)) * (∑ q, f q) ≤ 3 * (k : ℝ) := by
  classical
  let high := Finset.univ.filter (fun q => 1 ≤ (2 * (a : ℝ)) * f q)
  have cap_nat : high.card * (4 * a) ≤ k :=
    (Nat.le_div_iff_mul_le (by positivity)).mp (le_of_lt few)
  have cap : (high.card : ℝ) * (4 * (a : ℝ)) ≤ k := by exact_mod_cast cap_nat
  have scaled : (2 * (a : ℝ)) * (∑ q, f q) ≤ (high.card : ℝ) * (2 * (a : ℝ)) + k := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ q : Fin k, ((if q ∈ high then 2 * (a : ℝ) else 0) + 1) := by
        apply Finset.sum_le_sum
        intro q hq
        by_cases member : q ∈ high
        · have h := mul_le_mul_of_nonneg_left (unit_bound q) (by positivity : 0 ≤ 2 * (a : ℝ))
          simp only [ite_eq_left member]
          linarith
        · have h : ¬ (1 ≤ (2 * (a : ℝ)) * f q) :=
            fun v => member (Finset.mem_filter.mpr ⟨hq, v⟩)
          simpa [member] using (lt_of_not_ge h).le
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [high, ← Finset.sum_filter, nsmul_eq_mul]
  nlinarith only [scaled, cap]

theorem message_bound {k a h : ℕ} (positive_k : 0 < k) (positive_a : 0 < a)
    (P : Finset (Equiv.Perm (Fin k))) (enc : Equiv.Perm (Fin k) → Fin h)
    (observe : Equiv.Perm (Fin k) → Fin k → Finset (Fin k))
    (size_obs : ∀ π q, (observe π q).card = (π.symm q).val + 1)
    (corr : Fin h → Fin k → Finset (Fin k) → ℝ)
    (unit_bound : ∀ message q t, corr message q t ≤ 1)
    (short_lists : ∀ message q, (Finset.univ.filter
      (fun t => 1 ≤ (2 * (a : ℝ)) * corr message q t)).card ≤ 4 * a ^ 2)
    (mean : (P.card : ℝ) * k ≤ (a : ℝ) * ∑ π ∈ P, ∑ q, corr (enc π) q (observe π q)) :
    let r := k / (4 * a)
    P.card ≤ (4 * a) * h * k.choose r * (4 * a ^ 2) ^ r * k ^ (k - r) := by
  classical
  let r := k / (4 * a)
  let options (message : Fin h) (q : Fin k) :=
    (Finset.univ : Finset (Finset (Fin k))).filter
      (fun t => 1 ≤ (2 * (a : ℝ)) * corr message q t)
  let enough (π : Equiv.Perm (Fin k)) :=
    r ≤ (Finset.univ.filter (fun q => observe π q ∈ options (enc π) q)).card
  let good := P.filter enough
  let bucket (msg : Fin h) := good.filter (fun π => enc π = msg)
  have cover : good ⊆ Finset.univ.biUnion bucket := by
    intro π hp
    exact Finset.mem_biUnion.mpr ⟨enc π, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  have each (msg : Fin h) :
      (bucket msg).card ≤ k.choose r * (4 * a ^ 2) ^ r * k ^ (k - r) := by
    apply PrefixCount.card_le (bucket msg) observe (options msg) size_obs (short_lists msg)
    intro π hπ
    obtain ⟨hg, hm⟩ := Finset.mem_filter.mp hπ
    have he := (Finset.mem_filter.mp hg).2
    simpa [enough, hm] using he
  have good_bound : good.card ≤ h * (k.choose r * (4 * a ^ 2) ^ r * k ^ (k - r)) := by
    calc
      good.card ≤ (Finset.univ.biUnion bucket).card := Finset.card_le_card cover
      _ ≤ ∑ msg, (bucket msg).card := Finset.card_biUnion_le
      _ ≤ ∑ _msg : Fin h, k.choose r * (4 * a ^ 2) ^ r * k ^ (k - r) :=
        Finset.sum_le_sum fun msg _ => each msg
      _ = _ := by simp
  have weighted (π : Equiv.Perm (Fin k)) (hp : π ∈ P) :
      (4 * (a : ℝ)) * (∑ q, corr (enc π) q (observe π q)) ≤
        3 * (k : ℝ) + if π ∈ good then (4 * (a : ℝ)) * k else 0 := by
    by_cases hg : π ∈ good
    · have sum_le : (∑ q, corr (enc π) q (observe π q)) ≤ k := by
        simpa using (Finset.sum_le_sum fun q _ => unit_bound (enc π) q (observe π q) :
          (∑ q, corr (enc π) q (observe π q)) ≤ ∑ _q : Fin k, (1 : ℝ))
      have hscale := mul_le_mul_of_nonneg_left sum_le (by positivity : 0 ≤ 4 * (a : ℝ))
      simp only [ite_eq_left hg]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · have few : (Finset.univ.filter
            (fun q => 1 ≤ (2 * (a : ℝ)) * corr (enc π) q (observe π q))).card < r := by
        have hn : ¬ enough π := fun he => hg (Finset.mem_filter.mpr ⟨hp, he⟩)
        simpa [enough, options] using lt_of_not_ge hn
      simpa [hg] using sum_bound_of_few_high positive_a
        (fun q => corr (enc π) q (observe π q)) (fun q => unit_bound (enc π) q (observe π q)) few
  have total_bound : (4 * (a : ℝ)) * (∑ π ∈ P, ∑ q, corr (enc π) q (observe π q)) ≤
      (P.card : ℝ) * (3 * (k : ℝ)) + (good.card : ℝ) * (4 * (a : ℝ) * k) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum weighted).trans_eq ?_
    have hfilter : P.filter (fun π => π ∈ good) = good := by
      ext π
      simp only [good, Finset.mem_filter]
      tauto
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
    simp [nsmul_eq_mul]
  have hpos : 0 < (k : ℝ) := by exact_mod_cast positive_k
  have enough_good : P.card ≤ 4 * a * good.card := by
    have inequality : (P.card : ℝ) * k ≤ (4 * (a : ℝ) * good.card) * k := by
      nlinarith only [mean, total_bound]
    have := (mul_le_mul_iff_left₀ hpos).mp inequality
    exact_mod_cast this
  simpa [r, Nat.mul_assoc] using enough_good.trans (Nat.mul_le_mul_left (4 * a) good_bound)

end ProtocolCount

namespace RandomizedCount

open WalshList

theorem result {k a h seeds : ℕ}
    (positive_k : 0 < k) (positive_a : 0 < a) (positive_seeds : 0 < seeds)
    (P : Finset (Equiv.Perm (Fin k))) (packing : k.factorial ≤ 16 ^ k * P.card)
    (observe : Equiv.Perm (Fin k) → Fin k → Finset (Fin k))
    (size_obs : ∀ π q, (observe π q).card = (π.symm q).val + 1)
    (truth : Equiv.Perm (Fin k) → Fin k → (Fin k → Bool) → Bool)
    (truth_sign : ∀ π q y, bitSign (truth π q y) = parity (observe π q) y)
    (enc : Fin seeds → Equiv.Perm (Fin k) → Fin h)
    (out : Fin seeds → Fin h → Fin k → (Fin k → Bool) → Bool) :
    let queries := (Finset.univ : Finset (Fin k × (Fin k → Bool)))
    let hits := ∑ u : Fin seeds, ((P ×ˢ queries).filter
      (fun z => out u (enc u z.1) z.2.1 z.2.2 = truth z.1 z.2.1 z.2.2)).card
    (a + 1) * (seeds * P.card * (queries.card)) ≤ 2 * a * hits →
    let r := k / (4 * a)
    k.factorial ≤ 16 ^ k * (4 * a) * h * k.choose r * (4 * a ^ 2) ^ r * k ^ (k - r) := by
  classical
  intro queries hits advantage
  let d : ℝ := Fintype.card (Fin k → Bool)
  have d_pos : 0 < d := by
    change (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin k → Bool))
  let agrees (u : Fin seeds) (z : Equiv.Perm (Fin k) × (Fin k × (Fin k → Bool))) :=
    out u (enc u z.1) z.2.1 z.2.2 = truth z.1 z.2.1 z.2.2
  let hit (u : Fin seeds) := ((P ×ˢ queries).filter (agrees u)).card
  have hseeds : (Finset.univ : Finset (Fin seeds)).Nonempty :=
    ⟨⟨0, positive_seeds⟩, Finset.mem_univ _⟩
  have some_seed : (∑ _u : Fin seeds, (a + 1) * (P.card * queries.card)) ≤
      ∑ u : Fin seeds, (2 * a) * hit u := by
    simpa [← Finset.mul_sum, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using advantage
  obtain ⟨u, _, good_seed⟩ := Finset.exists_le_of_sum_le hseeds some_seed
  let decode (message : Fin h) (q : Fin k) (y : Fin k → Bool) := bitSign (out u message q y)
  let corr (message : Fin h) (q : Fin k) (t : Finset (Fin k)) := score (decode message q) t / d
  have short_lists (msg : Fin h) (q : Fin k) :
      (Finset.univ.filter (fun t => 1 ≤ (2 * (a : ℝ)) * corr msg q t)).card ≤ 4 * a ^ 2 := by
    simpa only [corr, ← mul_div_assoc, le_div_iff₀ d_pos, one_mul] using
      card_high_scores (decode msg q) (fun y => (bitSign_sq (out u msg q y)).le) a
  have unit_bound (message : Fin h) (q : Fin k) (t : Finset (Fin k)) : corr message q t ≤ 1 := by
    apply (div_le_one d_pos).mpr
    refine (Finset.sum_le_sum fun y _ => ?_ :
      (∑ y, decode message q y * parity t y) ≤ ∑ _y : Fin k → Bool, (1 : ℝ)).trans ?_
    · rw [parity_eq_power]
      obtain even | odd := Nat.even_or_odd (t.filter fun i => y i = true).card
      · rw [even.neg_one_pow]
        cases output : out u message q y <;> norm_num [decode, output, bitSign]
      · rw [odd.neg_one_pow]
        cases output : out u message q y <;> norm_num [decode, output, bitSign]
    · simp [d]
  have score_eq :
      d * (∑ π ∈ P, ∑ q, corr (enc u π) q (observe π q)) =
        2 * (hit u : ℝ) - (P.card : ℝ) * ((k : ℝ) * d) := by
    calc
      _ = ∑ π ∈ P, ∑ q, score (decode (enc u π) q) (observe π q) := by
        simp_rw [Finset.mul_sum, corr]
        apply Finset.sum_congr rfl
        intro π _
        apply Finset.sum_congr rfl
        intro q _
        field_simp [d_pos.ne']
      _ = ∑ z ∈ P ×ˢ queries, (2 * (if agrees u z then (1 : ℝ) else 0) - 1) := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro π _
        rw [Fintype.sum_prod_type]
        simp only [score, decode, ← truth_sign, bitSign_mul, agrees]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
        simp [hit, queries, Finset.card_product, Fintype.card_prod, d]
  have seed_real : ((a : ℝ) + 1) * ((P.card : ℝ) * ((k : ℝ) * d)) ≤
      2 * (a : ℝ) * (hit u : ℝ) := by
    dsimp only [d]
    exact_mod_cast (show (a + 1) * (P.card * (k * Fintype.card (Fin k → Bool))) ≤
      2 * a * hit u by simpa [queries, Fintype.card_prod] using good_seed)
  have mean : (P.card : ℝ) * k ≤ (a : ℝ) * ∑ π ∈ P, ∑ q, corr (enc u π) q (observe π q) := by
    apply (mul_le_mul_iff_right₀ d_pos).mp
    nlinarith only [score_eq, seed_real, congrArg (fun z : ℝ => (a : ℝ) * z) score_eq]
  have := ProtocolCount.message_bound positive_k positive_a P (enc u) observe size_obs corr
    unit_bound short_lists mean
  dsimp only at this ⊢
  calc
    k.factorial ≤ 16 ^ k * P.card := packing
    _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (16 ^ k) this

end RandomizedCount

namespace ThreePath

open Finset

abbrev Query (k : ℕ) := Fin k × (Fin k → Bool)

private def prefixTruth {k : ℕ} (π : Equiv.Perm (Fin k)) (z : Query k) : Bool :=
  accumulated π z.2 ((π.symm z.1).val + 1)

private theorem prefix_size {k : ℕ} (π : Equiv.Perm (Fin k)) (q : Fin k) :
    (observed π ((π.symm q).val + 1)).card = (π.symm q).val + 1 := by
  classical
  have he : observed π ((π.symm q).val + 1) = (Iic (π.symm q)).map π.toEmbedding := by
    ext j
    simp only [observed, mem_filter, mem_univ, true_and, mem_map, mem_Iic,
      Equiv.toEmbedding_apply]
    exact ⟨fun hj => ⟨π.symm j, by exact Nat.lt_succ_iff.mp hj, π.apply_symm_apply j⟩,
      fun ⟨i, hi, hij⟩ => by subst j; simpa using Nat.lt_succ_of_le hi⟩
  rw [he, card_map, Fin.card_Iic]

private theorem prefix_sign {k : ℕ} (π : Equiv.Perm (Fin k)) (q : Fin k) (y : Fin k → Bool) :
    WalshList.bitSign (prefixTruth π (q, y)) =
      WalshList.parity (observed π ((π.symm q).val + 1)) y := by
  rw [WalshList.parity_eq_power]
  unfold prefixTruth accumulated
  dsimp only
  generalize ((observed π ((π.symm q).val + 1)).filter fun j => y j = true).card = c
  rcases Nat.even_or_odd c with even | odd
  · have he := Nat.even_iff.mp even
    have hn : ¬c % 2 = 1 := by omega
    simp [WalshList.bitSign, hn, even.neg_one_pow]
  · have ho := Nat.odd_iff.mp odd
    simp [WalshList.bitSign, ho, odd.neg_one_pow]

private theorem parity_sum_zero {k : ℕ} (p : Finset (Fin k)) (hp : p.Nonempty) :
    (∑ y : Fin k → Bool, WalshList.parity p y) = 0 := by
  classical
  obtain ⟨i, hi⟩ := hp
  let f (j : Fin k) (b : Bool) : ℝ := if j ∈ p then WalshList.bitSign b else 1
  change (∑ y : Fin k → Bool, ∏ j, f j (y j)) = 0
  rw [← Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ i)
  norm_num [f, hi, WalshList.bitSign, Fintype.univ_bool]

private theorem prefix_balance {k : ℕ} (F : Finset (Equiv.Perm (Fin k))) :
    2 * ((F ×ˢ (univ : Finset (Query k))).filter
      (fun z => prefixTruth z.1 z.2 = true)).card = F.card * (univ : Finset (Query k)).card := by
  classical
  let D := F ×ˢ (univ : Finset (Query k))
  let pos := fun z : Equiv.Perm (Fin k) × Query k => prefixTruth z.1 z.2 = true
  have hzero : (∑ z ∈ D, WalshList.bitSign (prefixTruth z.1 z.2)) = 0 := by
    rw [Finset.sum_product]
    apply Finset.sum_eq_zero
    intro π _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro q _
    simp only [prefix_sign]
    exact parity_sum_zero _ (card_pos.mp (by rw [prefix_size]; omega))
  have bit_sign_value (b : Bool) :
      WalshList.bitSign b = 1 - 2 * (if b = true then (1 : ℝ) else 0) := by
    cases b <;> norm_num [WalshList.bitSign]
  have hsign (z : Equiv.Perm (Fin k) × Query k) :
      WalshList.bitSign (prefixTruth z.1 z.2) = 1 - 2 * (if pos z then (1 : ℝ) else 0) :=
    bit_sign_value _
  simp only [hsign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_one] at hzero
  have heq : (2 : ℝ) * ((D.filter pos).card : ℝ) = (D.card : ℝ) := by linarith
  have hn : 2 * (D.filter pos).card = D.card := by exact_mod_cast heq
  simpa [D, pos, Finset.card_product] using hn

private theorem filter_image_card {α β : Type*} (D : Finset α) (f : α → β)
    [DecidableEq β] (inject : Set.InjOn f D) (P : β → Prop) (Q : α → Prop)
    [DecidablePred P] [DecidablePred Q]
    (iff_on : ∀ z ∈ D, P (f z) ↔ Q z) :
    ((D.image f).filter P).card = (D.filter Q).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn (inject.mono (filter_subset _ _))]
  congr 1
  exact Finset.filter_congr iff_on

theorem transport_family {k n : ℕ} (A : Finset (Edge n))
    (paths good : Finset (Edge n) → Prop) :
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    ∀ (_ : 0 < k) (F : Finset (Equiv.Perm (Fin k)))
      (_ : k.factorial ≤ 16 ^ k * F.card)
      (alice : Equiv.Perm (Fin k) → Finset (Edge n)) (bob : Query k → Finset (Edge n))
      (_ : Set.InjOn alice F) (_ : Function.Injective bob)
      (_ : ∀ π ∈ F, alice π ⊆ A) (_ : ∀ z, bob z ⊆ Aᶜ)
      (_ : ∀ π ∈ F, ∀ z, paths (alice π ∪ bob z) ∧ (alice π ∪ bob z).card = 16 * k + 1)
      (_ : ∀ π ∈ F, ∀ z, good (alice π ∪ bob z) ↔
        accumulated π z.2 ((π.symm z.1).val + 1) = true),
    ∃ S T : Finset (Finset (Edge n)), S.Nonempty ∧ T.Nonempty ∧
      (∀ X ∈ S, X ⊆ A) ∧ (∀ Y ∈ T, Y ⊆ Aᶜ) ∧
      (∀ z ∈ S ×ˢ T, paths (z.1 ∪ z.2) ∧ (z.1 ∪ z.2).card = 16 * k + 1) ∧
      2 * ((S ×ˢ T).filter (fun z => good (z.1 ∪ z.2))).card = S.card * T.card ∧
      ∀ (a h seeds : ℕ), 0 < a → 0 < seeds →
        ∀ (enc : Fin seeds → Finset (Edge n) → Fin h)
          (out : Fin seeds → Fin h → Finset (Edge n) → Bool),
          let hits := ∑ u : Fin seeds, ((S ×ˢ T).filter (fun z =>
            (out u (enc u z.1) z.2 = true ↔ good (z.1 ∪ z.2)))).card
          let r := k / (4 * a)
          (a + 1) * (seeds * S.card * T.card) ≤ 2 * a * hits →
            k.factorial ≤ 16 ^ k * (4 * a) * h * (k.choose r) * (4 * a ^ 2) ^ r * k ^ (k - r) := by
  intro positive_k F packing alice bob alice_inj bob_inj alice_owns bob_owns graph good_iff
  classical
  let U := (univ : Finset (Query k))
  let S := F.image alice
  let T := U.image bob
  let encode := Prod.map alice bob
  have pos_F : F.Nonempty := by
    apply card_pos.mp
    by_contra! h
    have hp := Nat.factorial_pos k
    simp [Nat.eq_zero_of_le_zero h] at packing
    exact hp.ne' packing
  have pos_U : U.Nonempty := ⟨(⟨0, positive_k⟩, fun _ => false), mem_univ _⟩
  have card_S : S.card = F.card := card_image_of_injOn alice_inj
  have card_T : T.card = U.card := card_image_of_injective _ bob_inj
  have product_image : (F ×ˢ U).image encode = S ×ˢ T := by
    ext d
    constructor
    · intro hd
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
      exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp hz).1,
        mem_image_of_mem _ (mem_product.mp hz).2⟩
    · intro hd
      obtain ⟨hX, hY⟩ := mem_product.mp hd
      obtain ⟨π, hπ, hπ'⟩ := mem_image.mp hX
      obtain ⟨z, hz, hz'⟩ := mem_image.mp hY
      exact mem_image.mpr ⟨(π, z), mem_product.mpr ⟨hπ, hz⟩, Prod.ext hπ' hz'⟩
  have product_inj : Set.InjOn encode (↑(F ×ˢ U) : Set (Equiv.Perm (Fin k) × Query k)) := by
    intro x hx y hy hxy
    exact Prod.ext (alice_inj (mem_product.mp hx).1 (mem_product.mp hy).1 (congrArg Prod.fst hxy))
      (bob_inj (congrArg Prod.snd hxy))
  refine ⟨S, T, pos_F.image _, pos_U.image _, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨π, hπ, rfl⟩ := mem_image.mp hX
    exact alice_owns π hπ
  · intro Y hY
    obtain ⟨z, _, rfl⟩ := mem_image.mp hY
    exact bob_owns z
  · intro d hd
    rw [← product_image] at hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    exact graph z.1 (mem_product.mp hz).1 z.2
  · rw [← product_image, card_S, card_T, ← prefix_balance F]
    apply congrArg (fun m : ℕ => 2 * m)
    apply filter_image_card _ _ product_inj
    intro z hz
    exact good_iff z.1 (mem_product.mp hz).1 z.2
  · intro a h seeds ha hs enc out hits r advantage
    let abstractEnc := fun u π => enc u (alice π)
    let abstractOut := fun u m q y => out u m (bob (q, y))
    have equal_hits : hits = ∑ u : Fin seeds,
        ((F ×ˢ U).filter (fun z => abstractOut u (abstractEnc u z.1) z.2.1 z.2.2 =
          prefixTruth z.1 z.2)).card := by
      dsimp only [hits]
      apply Finset.sum_congr rfl
      intro u _
      rw [← product_image]
      refine @filter_image_card _ _ _ _ _ product_inj _ _ (fun _ => Classical.propDecidable _) _ ?_
      intro z hz
      refine (iff_congr Iff.rfl (good_iff z.1 (mem_product.mp hz).1 z.2)).trans ?_
      rcases z with ⟨π, q, y⟩
      change ((_ = true) ↔ prefixTruth π (q, y) = true) ↔ _
      exact Bool.eq_iff_iff.symm
    rw [card_S, card_T, equal_hits] at advantage
    exact RandomizedCount.result positive_k ha hs F packing
      (fun π q => observed π ((π.symm q).val + 1)) prefix_size
      (fun π q y => prefixTruth π (q, y)) prefix_sign abstractEnc abstractOut advantage

end ThreePath

namespace ThreePath

open Finset

private def fixedFamily {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n) :
    Finset (Edge n) :=
  (univ.image (@fixedEdge k _)).image (placeEdge L R)

def aliceFamily {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) (π : Equiv.Perm (Fin k)) : Finset (Edge n) :=
  ((fixedFamily L R).filter (· ∈ A)) ∪ (univ.image (redEdge π)).image (placeEdge L R)

def bobFamily {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) (z : Fin k × (Fin k → Bool)) : Finset (Edge n) :=
  ((fixedFamily L R).filter (· ∉ A)) ∪ (univ.image (blueEdge z.1 z.2)).image (placeEdge L R)

theorem family_union {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) (π : Equiv.Perm (Fin k)) (z : Fin k × (Fin k → Bool)) :
    aliceFamily L R A π ∪ bobFamily L R A z = (network π z.1 z.2).image (placeEdge L R) := by
  simp only [aliceFamily, bobFamily, network, image_union]
  rw [union_union_union_comm, filter_union_filter_not_eq, union_assoc]
  rfl

theorem alice_family_owns {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) (π : Equiv.Perm (Fin k))
    (owns : ∀ i b, placeEdge L R (redEdge π (i, b)) ∈ A) : aliceFamily L R A π ⊆ A := by
  intro e he
  rcases mem_union.mp he with h | h
  · exact (mem_filter.mp h).2
  · obtain ⟨raw, hr, rfl⟩ := mem_image.mp h
    obtain ⟨⟨i, b⟩, _, rfl⟩ := mem_image.mp hr
    exact owns i b

theorem bob_family_owns {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) (z : Fin k × (Fin k → Bool))
    (owns : ∀ u j a b, (L (.blue u j a), R (.blue u j b)) ∉ A) : bobFamily L R A z ⊆ Aᶜ := by
  intro e he
  apply mem_compl.mpr
  rcases mem_union.mp he with h | h
  · exact (mem_filter.mp h).2
  · obtain ⟨raw, hr, rfl⟩ := mem_image.mp h
    obtain ⟨⟨u, j, b⟩, _, rfl⟩ := mem_image.mp hr
    exact owns u j b _

private theorem place_inj {k n : ℕ} (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n) :
    Function.Injective (placeEdge L R) := by
  intro x y h
  exact Prod.ext (L.injective (congrArg Prod.fst h)) (R.injective (congrArg Prod.snd h))

private theorem fixed_ne_red {k : ℕ} [NeZero k] (π : Equiv.Perm (Fin k)) (z : Fin k × Bool)
    (c : FixedSlot k) : fixedEdge c ≠ redEdge π z := by
  rcases c with ⟨j, s⟩ | j | s | ⟨j, b⟩
  · fin_cases s <;> simp [fixedEdge, fixedStage, redEdge]
  · simp [fixedEdge, redEdge]
  · fin_cases s <;> simp [fixedEdge, redEdge]
  · cases b <;> simp [fixedEdge, redEdge]

private theorem fixed_ne_blue {k : ℕ} [NeZero k] (q : Fin k) (y : Fin k → Bool)
    (z : Bool × Fin k × Bool) (c : FixedSlot k) : fixedEdge c ≠ blueEdge q y z := by
  rcases z with ⟨u, l, b⟩
  rcases c with ⟨j, s⟩ | j | s | ⟨j, a⟩
  · fin_cases s <;> cases u <;> simp [fixedEdge, fixedStage, blueEdge]
  · intro he
    have h₁ := (Port.blue.inj (congrArg Prod.fst he)).2.1
    have h₂ := (Port.blue.inj (congrArg Prod.snd he)).2.1
    have e₁ := congrArg Fin.val h₁
    have e₂ := congrArg Fin.val h₂
    dsimp at e₁ e₂
    omega
  · fin_cases s <;> simp [fixedEdge, blueEdge]
  · cases a <;> simp [fixedEdge, blueEdge]

private theorem recover_variable {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n)
    (R : Port k k ↪ Fin n) {H : Finset (Edge n)} (hH : H ⊆ fixedFamily L R)
    {P Q : Finset (RawEdge k)}
    (h : H ∪ P.image (placeEdge L R) = H ∪ Q.image (placeEdge L R))
    {e : RawEdge k} (he : e ∈ P) (fresh : ∀ c, fixedEdge c ≠ e) : e ∈ Q := by
  have hin : placeEdge L R e ∈ H ∪ Q.image (placeEdge L R) := by
    rw [← h]
    exact mem_union_right _ (mem_image_of_mem _ he)
  rcases mem_union.mp hin with hfixed | hvar
  · obtain ⟨raw, hr, heq⟩ := mem_image.mp (hH hfixed)
    obtain ⟨c, _, rfl⟩ := mem_image.mp hr
    exact False.elim (fresh c (place_inj L R heq))
  · obtain ⟨raw, hr, heq⟩ := mem_image.mp hvar
    exact place_inj L R heq ▸ hr

theorem alice_family_inj {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) : Function.Injective (aliceFamily L R A) := by
  intro π σ h
  have follow (i : Fin k) (hprev : previous π i = previous σ i) : π i = σ i := by
    have hmem : redEdge π (i, false) ∈ univ.image (redEdge σ) :=
      recover_variable L R (filter_subset _ _) h (mem_image_of_mem _ (mem_univ _)) (fixed_ne_red π _)
    obtain ⟨⟨j, b⟩, _, heq⟩ := mem_image.mp hmem
    have es := (Port.red.inj (congrArg Prod.fst heq)).1
    have et := (Port.red.inj (congrArg Prod.snd heq)).1
    have hj : j = i := previous_inj σ (es.trans hprev)
    exact hj ▸ et.symm
  have at_index : ∀ i (hi : i < k), π ⟨i, hi⟩ = σ ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero => exact fun hi => follow ⟨0, hi⟩ rfl
    | succ i ih =>
      intro hi
      apply follow
      have hi' : i < k := Nat.lt_of_succ_lt hi
      simpa [previous] using congrArg Fin.castSucc (ih hi')
  exact Equiv.ext fun i => at_index i.val i.isLt

theorem bob_family_inj {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) : Function.Injective (bobFamily L R A) := by
  rintro ⟨q, y⟩ ⟨q', y'⟩ h
  have recover (u : Bool) (j : Fin k) :
      (if u then decide (j = q) else y j) = (if u then decide (j = q') else y' j) := by
    have hmem : blueEdge q y (u, j, false) ∈ univ.image (blueEdge q' y') :=
      recover_variable L R (filter_subset _ _) h (mem_image_of_mem _ (mem_univ _)) (fixed_ne_blue q y _)
    obtain ⟨⟨u', j', b'⟩, _, heq⟩ := mem_image.mp hmem
    have hfirst : Port.blue u' j' b' = Port.blue u j false := congrArg Prod.fst heq
    obtain ⟨rfl, rfl, rfl⟩ := Port.blue.inj hfirst
    simpa [blueEdge] using ((Port.blue.inj (congrArg Prod.snd heq)).2.2).symm
  have hq : q = q' := by simpa using recover true q
  exact Prod.ext hq (funext (recover false))

theorem encoded_families {k n : ℕ} [NeZero k] (L : Port k (k+1) ↪ Fin n) (R : Port k k ↪ Fin n)
    (A : Finset (Edge n)) (F : Finset (Equiv.Perm (Fin k)))
    (red : ∀ π ∈ F, ∀ i b, placeEdge L R (redEdge π (i, b)) ∈ A)
    (blue : ∀ u j a b, (L (.blue u j a), R (.blue u j b)) ∉ A) :
    ∃ (alice : Equiv.Perm (Fin k) → Finset (Edge n)) (bob : Fin k × (Fin k → Bool) → Finset (Edge n)),
      Set.InjOn alice F ∧ Function.Injective bob ∧ (∀ π ∈ F, alice π ⊆ A) ∧
      (∀ z, bob z ⊆ Aᶜ) ∧
      (∀ π z, alice π ∪ bob z = (network π z.1 z.2).image (placeEdge L R)) := by
  exact ⟨aliceFamily L R A, bobFamily L R A, (alice_family_inj L R A).injOn, bob_family_inj L R A,
    fun π hπ => alice_family_owns L R A π (red π hπ), fun z => bob_family_owns L R A z blue,
    family_union L R A⟩

end ThreePath

end PEqualNP.Outside.L_lib_2919_aux

open PEqualNP.Outside.L_lib_2919_aux.ThreePath in
theorem PEqualNP.Outside.L_lib_2919 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : ℕ,
  let V := Fin n
  let E := V × V
  ∀ s t : V,
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
      (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2
  let paths := fun D : Finset E =>
    (∃ f : (V ⊕ V) ≃ Fin (2*n), ∀ e ∈ D,
      Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val = 1) ∧
    (Finset.univ.filter (fun v : V ⊕ V =>
      (D.filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card = 1)).card = 6
  ∀ (k : ℕ) (A : Finset E), 0 < k → 4096*k ≤ n →
    n*n ≤ 3*A.card → n*n ≤ 3*Aᶜ.card →
    ∃ S T : Finset (Finset E), S.Nonempty ∧ T.Nonempty ∧
      (∀ X ∈ S, X ⊆ A) ∧ (∀ Y ∈ T, Y ⊆ Aᶜ) ∧
      (∀ z ∈ S ×ˢ T, paths (z.1 ∪ z.2) ∧ (z.1 ∪ z.2).card = 16*k+1) ∧
      2*((S ×ˢ T).filter (fun z => good (z.1 ∪ z.2))).card = S.card*T.card ∧
      ∀ (a h seeds : ℕ), 0 < a → 0 < seeds →
        ∀ (enc : Fin seeds → Finset E → Fin h)
          (out : Fin seeds → Fin h → Finset E → Bool),
          let hits := ∑ u : Fin seeds, ((S ×ˢ T).filter (fun z =>
            (out u (enc u z.1) z.2 = true ↔ good (z.1 ∪ z.2)))).card
          let r := k/(4*a)
          (a+1)*(seeds*S.card*T.card) ≤ 2*a*hits →
            k.factorial ≤ 16^k*(4*a)*h*(k.choose r)*(4*a^2)^r*k^(k-r)) := by
  classical
  dsimp only
  intro n s t k A hk hn hA hB
  let : NeZero k := ⟨hk.ne'⟩
  have edge_dec : (fun x y : Edge n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Edge n)) := Subsingleton.elim _ _
  rw [edge_dec] at hB
  obtain ⟨L, R, F, hs, ht, packed, blue, red⟩ := port_placement hk hn A hA hB s t
  obtain ⟨alice, bob, ai, bi, ao, bo, joint⟩ := encoded_families L R A F red blue
  let paths (D : Finset (Edge n)) : Prop :=
    letI : ∀ P : Prop, Decidable P := Classical.propDecidable
    (∃ f : Vertex n ≃ Fin (2 * n), ∀ e ∈ D,
      Nat.dist (f (Sum.inl e.1)).val (f (Sum.inr e.2)).val = 1) ∧
      (Finset.univ.filter (fun x : Vertex n =>
        (D.filter (fun e => Sum.inl e.1 = x ∨ Sum.inr e.2 = x)).card = 1)).card = 6
  have geom (π : Equiv.Perm (Fin k)) (z : Query k) :
      paths (alice π ∪ bob z) ∧ (alice π ∪ bob z).card = 16 * k + 1 ∧
      (Good s t (alice π ∪ bob z) ↔ accumulated π z.2 ((π.symm z.1).val + 1) = true) := by
    rw [joint]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := network_geometry L R π z.1 z.2
    refine ⟨⟨h₁, ?_⟩, h₃, hs ▸ ht ▸ h₄⟩
    convert h₂ using 0
    congr! 6
  refine transport_family A paths (Good s t) hk F packed alice bob ai bi ao ?_ ?_ ?_
  · rw [edge_dec]
    exact bo
  · rw [edge_dec]
    exact fun π _ z => ⟨(geom π z).1, (geom π z).2.1⟩
  · rw [edge_dec]
    exact fun π _ z => (geom π z).2.2
