import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_517_aux

def GoodGroup (k q : ℕ) {Y : Type} (f : (Fin k → Y) → Prop) : Prop :=
  ∃ (box : Fin q → Fin k → Y → Prop) (rep : Fin q → Fin k → Y),
    (∀ y, f y ↔ ∃ t, ∀ j, box t j (y j)) ∧ (∀ t, f (rep t)) ∧
    ∀ t t', t ≠ t' → ∃ j0, ¬ f (fun j => if j = j0 then rep t' j else rep t j)

lemma good_of_type {k q : ℕ} {Y R : Type} [Fintype R] (hR : Fintype.card R = q)
    (f : (Fin k → Y) → Prop) (box : R → Fin k → Y → Prop) (rep : R → Fin k → Y)
    (h1 : ∀ y, f y ↔ ∃ t, ∀ j, box t j (y j)) (h2 : ∀ t, f (rep t))
    (h3 : ∀ t t', t ≠ t' → ∃ j0, ¬ f (fun j => if j = j0 then rep t' j else rep t j)) :
    GoodGroup k q f := by
  let e := Fintype.equivFinOfCardEq hR
  refine ⟨fun t => box (e.symm t), fun t => rep (e.symm t), ?_, ?_, ?_⟩
  · intro y
    rw [h1]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨e t, by simpa using ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨_, ht⟩
  · intro t
    exact h2 _
  · intro t t' hne
    exact h3 _ _ (fun h => hne (e.symm.injective h))

lemma prod_good (k g : ℕ) (hk : 0 < k) (Y : Fin g → Type) (f : ∀ i, (Fin k → Y i) → Prop)
    (q : Fin g → ℕ) (hg : ∀ i, GoodGroup k (q i) (f i)) (s : ℕ) :
    (∃ P : Fin s → Fin k → ((i : Fin g) → Y i) → Prop, ∀ x : Fin k → (i : Fin g) → Y i,
      (∀ i, f i (fun j => x j i)) ↔ ∃ h, ∀ j, P h j (x j)) ↔ (∏ i, q i) ≤ s := by
  choose box rep hcov hrep hfool using hg
  have hcard : Fintype.card ((i : Fin g) → Fin (q i)) = ∏ i, q i := by simp
  let e := Fintype.equivFinOfCardEq hcard
  constructor
  · rintro ⟨P, hP⟩
    have hacc : ∀ t : ((i : Fin g) → Fin (q i)), ∃ h, ∀ j, P h j (fun i => rep i (t i) j) := by
      intro t
      exact (hP (fun j i => rep i (t i) j)).1 (fun i => hrep i (t i))
    choose H hH using hacc
    have hinj : Function.Injective H := by
      intro t t' htt
      by_contra hne
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
      obtain ⟨j0, hj0⟩ := hfool i (t i) (t' i) hi
      apply hj0
      have hz := (hP (fun j => if j = j0 then (fun i => rep i (t' i) j)
          else (fun i => rep i (t i) j))).2 ⟨H t, fun j => by
        by_cases hj : j = j0
        · simp only [if_pos hj]
          rw [htt]
          exact hH t' j
        · simp only [if_neg hj]
          exact hH t j⟩ i
      have heq : (fun j => (if j = j0 then (fun i => rep i (t' i) j)
          else (fun i => rep i (t i) j)) i) =
          (fun j => if j = j0 then rep i (t' i) j else rep i (t i) j) := by
        funext j
        split_ifs <;> rfl
      rw [heq] at hz
      exact hz
    have := Fintype.card_le_of_injective H hinj
    simpa [hcard] using this
  · intro hQ
    refine ⟨fun h j y => if hh : h.val < ∏ i, q i then
      ∀ i, box i ((e.symm ⟨h.val, hh⟩) i) j (y i) else False, ?_⟩
    intro x
    constructor
    · intro hx
      have : ∀ i, ∃ t, ∀ j, box i t j (x j i) := fun i => (hcov i _).1 (hx i)
      choose t ht using this
      have hlt : (e t).val < ∏ i, q i := (e t).isLt
      refine ⟨⟨(e t).val, lt_of_lt_of_le hlt hQ⟩, fun j => ?_⟩
      simp only [dif_pos hlt]
      intro i
      have h' : e.symm ⟨(e t).val, hlt⟩ = t := by simp
      rw [h']
      exact ht i j
    · rintro ⟨h, hh⟩ i
      by_cases hlt : h.val < ∏ i, q i
      · apply (hcov i _).2
        refine ⟨(e.symm ⟨h.val, hlt⟩) i, fun j => ?_⟩
        have := hh j
        simp only [dif_pos hlt] at this
        exact this i
      · have := hh ⟨0, hk⟩
        simp only [dif_neg hlt] at this

lemma full_good (k r c : ℕ) :
    GoodGroup k (k ^ (r * c))
      (fun y : Fin k → Finset (Fin r × Fin c) => ∀ u, ∀ v, ∃ j, (u, v) ∈ y j) := by
  refine good_of_type (R := Fin r × Fin c → Fin k) (by simp [Fintype.card_fun]) _
    (fun o j y => ∀ e, o e = j → e ∈ y)
    (fun o j => Finset.univ.filter (fun e => o e = j)) ?_ ?_ ?_
  · intro y
    constructor
    · intro H
      choose o ho using H
      refine ⟨fun e => o e.1 e.2, fun j e he => ?_⟩
      subst he
      exact ho e.1 e.2
    · rintro ⟨o, ho⟩ u v
      exact ⟨o (u, v), ho _ (u, v) rfl⟩
  · intro o u v
    exact ⟨o (u, v), by simp⟩
  · intro o o' hne
    obtain ⟨e, he⟩ := Function.ne_iff.1 hne
    refine ⟨o e, fun H => ?_⟩
    obtain ⟨j, hj⟩ := H e.1 e.2
    dsimp only at hj
    by_cases hjj : j = o e
    · rw [if_pos hjj] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact he (hjj ▸ hj).symm
    · rw [if_neg hjj] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hjj hj.symm

def rowRep {k r c : ℕ} (u : Fin r) (o : Fin c → Fin k) (j : Fin k) : Finset (Fin r × Fin c) :=
  Finset.univ.filter (fun e => e.1 = u ∧ o e.2 = j)

lemma pair_fool {k r c : ℕ} (hr : 0 < r) (hc : 0 < c) (u u' : Fin r) (o o' : Fin c → Fin k)
    (hne : (u, o) ≠ (u', o')) (hv : (¬ ∀ v w, o v = o w) ∨ u = ⟨0, hr⟩)
    (hv' : (¬ ∀ v w, o' v = o' w) ∨ u' = ⟨0, hr⟩) :
    ∃ j0, ¬ ∃ w, ∀ v, ∃ j, (w, v) ∈ (if j = j0 then rowRep u' o' j else rowRep u o j) := by
  have mem : ∀ j0 j w v, (w, v) ∈ (if j = j0 then rowRep u' o' j else rowRep u o j) ↔
      if j = j0 then (w = u' ∧ o' v = j) else (w = u ∧ o v = j) := by
    intro j0 j w v
    split_ifs <;> simp [rowRep]
  by_cases huu : u = u'
  · subst huu
    have hoo : o ≠ o' := fun h => hne (by rw [h])
    obtain ⟨v0, hv0⟩ := Function.ne_iff.1 hoo
    refine ⟨o v0, fun ⟨w, H⟩ => ?_⟩
    obtain ⟨j, hj⟩ := H v0
    rw [mem] at hj
    split_ifs at hj with hjj
    · exact hv0 (hjj ▸ hj.2).symm
    · exact hjj hj.2.symm
  · have key : ∃ j0, (∃ v, o v = j0) ∧ (∃ v, o' v ≠ j0) := by
      by_cases hc' : ∀ v w, o' v = o' w
      · have hu' : u' = ⟨0, hr⟩ := by
          rcases hv' with h | h
          · exact absurd hc' h
          · exact h
        have hu : ¬ (∀ v w, o v = o w) := by
          rcases hv with h | h
          · exact h
          · exact absurd (h.trans hu'.symm) huu
        have : ∃ v, o v ≠ o' ⟨0, hc⟩ := by
          by_contra hh
          push Not at hh
          exact hu (fun v w => (hh v).trans (hh w).symm)
        obtain ⟨v, hv⟩ := this
        exact ⟨o v, ⟨v, rfl⟩, ⟨⟨0, hc⟩, fun h => hv h.symm⟩⟩
      · refine ⟨o ⟨0, hc⟩, ⟨⟨0, hc⟩, rfl⟩, ?_⟩
        by_contra hh
        push Not at hh
        exact hc' (fun v w => (hh v).trans (hh w).symm)
    obtain ⟨j0, ⟨v1, hv1⟩, ⟨v2, hv2⟩⟩ := key
    refine ⟨j0, fun ⟨w, H⟩ => ?_⟩
    by_cases hw : w = u
    · obtain ⟨j, hj⟩ := H v1
      rw [mem] at hj
      split_ifs at hj with hjj
      · exact huu (hw.symm.trans hj.1)
      · exact hjj (hj.2.symm.trans hv1)
    · obtain ⟨j, hj⟩ := H v2
      rw [mem] at hj
      split_ifs at hj with hjj
      · exact hv2 (hj.2.trans hjj)
      · exact hw hj.1

def constEquiv (k c : ℕ) (hc : 0 < c) :
    {o : Fin c → Fin k // ∀ v w, o v = o w} ≃ Fin k where
  toFun o := o.1 ⟨0, hc⟩
  invFun a := ⟨fun _ => a, fun _ _ => rfl⟩
  left_inv o := by
    apply Subtype.ext
    funext v
    exact o.2 ⟨0, hc⟩ v
  right_inv a := rfl

lemma some_good (k r c : ℕ) (hr : 0 < r) (hc : 0 < c) :
    GoodGroup k (r * (k ^ c - k) + k)
      (fun y : Fin k → Finset (Fin r × Fin c) => ∃ u, ∀ v, ∃ j, (u, v) ∈ y j) := by
  let R := (Fin r × {o : Fin c → Fin k // ¬ ∀ v w, o v = o w}) ⊕ Fin k
  have hR : Fintype.card R = r * (k ^ c - k) + k := by
    have h1 : Fintype.card {o : Fin c → Fin k // ¬ ∀ v w, o v = o w} = k ^ c - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_congr (constEquiv k c hc)]
      simp [Fintype.card_fun]
    simp only [R, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, h1]
  let toPair : R → Fin r × (Fin c → Fin k) := fun t =>
    Sum.elim (fun p => (p.1, p.2.1)) (fun a => (⟨0, hr⟩, fun _ => a)) t
  have hvalid : ∀ t, (¬ ∀ v w, (toPair t).2 v = (toPair t).2 w) ∨ (toPair t).1 = ⟨0, hr⟩ := by
    intro t
    rcases t with ⟨u, o⟩ | a
    · exact Or.inl o.2
    · exact Or.inr rfl
  have hinj : ∀ t t', t ≠ t' → toPair t ≠ toPair t' := by
    intro t t' hne h
    apply hne
    rcases t with ⟨u, o⟩ | a <;> rcases t' with ⟨u', o'⟩ | a'
    · simp only [toPair, Sum.elim_inl, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      rw [Subtype.ext h2]
    · simp only [toPair, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd (fun v w => (congrFun h.2 v).trans (congrFun h.2 w).symm) o.2
    · simp only [toPair, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd (fun v w => (congrFun h.2 v).symm.trans (congrFun h.2 w)) o'.2
    · simp only [toPair, Sum.elim_inr, Prod.mk.injEq] at h
      rw [congrFun h.2 ⟨0, hc⟩]
  refine good_of_type hR _
    (fun t => Sum.elim (fun p j y => ∀ v, p.2.1 v = j → (p.1, v) ∈ y)
      (fun a j y => j = a → ∃ w, ∀ v, (w, v) ∈ y) t)
    (fun t j => rowRep (toPair t).1 (toPair t).2 j) ?_ ?_ ?_
  · intro y
    constructor
    · rintro ⟨u, H⟩
      choose o ho using H
      by_cases hcst : ∀ v w, o v = o w
      · refine ⟨Sum.inr (o ⟨0, hc⟩), fun j hj => ⟨u, fun v => ?_⟩⟩
        rw [hj, ← hcst v ⟨0, hc⟩]
        exact ho v
      · refine ⟨Sum.inl (u, ⟨o, hcst⟩), fun j v hv => ?_⟩
        simp only at hv
        rw [← hv]
        exact ho v
    · rintro ⟨t, H⟩
      rcases t with ⟨u, o⟩ | a
      · exact ⟨u, fun v => ⟨o.1 v, H (o.1 v) v rfl⟩⟩
      · obtain ⟨w, hw⟩ := H a rfl
        exact ⟨w, fun v => ⟨a, hw v⟩⟩
  · intro t
    exact ⟨(toPair t).1, fun v => ⟨(toPair t).2 v, by simp [rowRep]⟩⟩
  · intro t t' hne
    exact pair_fool hr hc _ _ _ _ (hinj t t' hne) (hvalid t) (hvalid t')

end PEqualNP.Outside.L_pcx_517_aux

theorem PEqualNP.Outside.L_pcx_517 : (∀ (k g : Nat) (rows cols : Fin g → Nat) (full : Fin g → Bool),
  2 ≤ k → (∀ i, 0 < rows i ∧ 0 < cols i) →
  let X := (i : Fin g) → Finset (Fin (rows i) × Fin (cols i))
  let accepts := fun x : Fin k → X => ∀ i : Fin g,
    let denied := fun u : Fin (rows i) =>
      ∀ v : Fin (cols i), ∃ j : Fin k, (u, v) ∈ x j i
    if full i then ∀ u, denied u else ∃ u, denied u
  let Q := Finset.univ.prod (fun i : Fin g =>
    if full i then k ^ (rows i * cols i)
    else rows i * (k ^ cols i - k) + k)
  ∀ s : Nat,
    (∃ P : Fin s → Fin k → X → Prop, ∀ x, accepts x ↔ ∃ h, ∀ j, P h j (x j))
      ↔ Q ≤ s) := by
  intro k g rows cols full hk hpos
  intro X accepts Q s
  have hg : ∀ i, PEqualNP.Outside.L_pcx_517_aux.GoodGroup k
      (if full i then k ^ (rows i * cols i) else rows i * (k ^ cols i - k) + k)
      (fun y : Fin k → Finset (Fin (rows i) × Fin (cols i)) =>
        if full i then ∀ u, ∀ v, ∃ j, (u, v) ∈ y j else ∃ u, ∀ v, ∃ j, (u, v) ∈ y j) := by
    intro i
    by_cases hf : full i = true
    · simp only [hf, ↓reduceIte]
      exact PEqualNP.Outside.L_pcx_517_aux.full_good k (rows i) (cols i)
    · simp only [hf, ↓reduceIte, Bool.false_eq_true]
      exact PEqualNP.Outside.L_pcx_517_aux.some_good k (rows i) (cols i) (hpos i).1 (hpos i).2
  exact PEqualNP.Outside.L_pcx_517_aux.prod_good k g (by omega)
    (fun i => Finset (Fin (rows i) × Fin (cols i))) _ _ hg s
