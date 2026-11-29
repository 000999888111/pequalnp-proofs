import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3238_aux

open Finset

section basic
variable {n q : ℕ}

abbrev mono (c : Fin n → ℕ) (x : Fin n → Fin q) : Prop := ∀ u v, c u = c v → x u = x v

def merge (c : Fin n → ℕ) (u w : Fin n) : Fin n → ℕ := fun a => if c a = c u then c w else c a

theorem mono_merge (c : Fin n → ℕ) (u w : Fin n) (x : Fin n → Fin q) :
    mono (merge c u w) x ↔ mono c x ∧ x u = x w := by
  unfold mono merge
  constructor
  · intro h
    refine ⟨fun a b hab => h a b (by rw [hab]), ?_⟩
    apply h
    simp
  · rintro ⟨h, huw⟩ a b hab
    by_cases ha : c a = c u <;> by_cases hb : c b = c u
    · rw [h a u ha, h b u hb]
    · rw [if_pos ha, if_neg hb] at hab
      rw [h a u ha, huw, h w b hab]
    · rw [if_neg ha, if_pos hb] at hab
      rw [h a w hab, ← huw, h u b hb.symm]
    · rw [if_neg ha, if_neg hb] at hab
      exact h a b hab

def T {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ)
    (E : Finset (Fin n × Fin n)) : R :=
  ∑ x, if mono c x ∧ ∀ e ∈ E, x e.1 ≠ x e.2 then g x else 0

theorem T_insert {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ)
    (E : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    T g c (insert e E) = T g c E - T g (merge c e.1 e.2) E := by
  unfold T
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hm := mono_merge c e.1 e.2 x
  by_cases h1 : mono c x <;> by_cases h2 : x e.1 = x e.2 <;>
    by_cases h3 : ∀ e' ∈ E, x e'.1 ≠ x e'.2
  · rw [if_neg (fun h => (h.2 e (mem_insert_self e E)) h2), if_pos ⟨h1, h3⟩,
      if_pos ⟨hm.mpr ⟨h1, h2⟩, h3⟩, sub_self]
  · rw [if_neg (fun h => (h.2 e (mem_insert_self e E)) h2), if_neg (fun h => h3 h.2),
      if_neg (fun h => h3 h.2), sub_self]
  · have h4 : ∀ e' ∈ insert e E, x e'.1 ≠ x e'.2 := by
      intro e' he'
      rcases mem_insert.mp he' with h | h
      · rw [h]; exact h2
      · exact h3 e' h
    rw [if_pos ⟨h1, h4⟩, if_pos ⟨h1, h3⟩, if_neg (fun h => h2 (hm.mp h.1).2), sub_zero]
  · rw [if_neg (fun h => h3 (fun e' he' => h.2 e' (mem_insert_of_mem he'))),
      if_neg (fun h => h3 h.2), if_neg (fun h => h3 h.2), sub_self]
  all_goals rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1 h.1),
      if_neg (fun h => h1 (hm.mp h.1).1), sub_self]

def nb (c : Fin n → ℕ) : ℕ := (univ.image c).card

end basic

section linkrec
variable {n q : ℕ}

abbrev link (c : Fin n → ℕ) (u v : Fin n) : Prop :=
  u < v ∧ c u = c v ∧ ∀ w : Fin n, u < w → w < v → c w ≠ c u

def Mk {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ) (k : ℕ) : R :=
  ∑ x, if (∀ u v, link c u v → (v.val < k → x u = x v) ∧ (k ≤ v.val → x u ≠ x v))
    then g x else 0

def cut (c : Fin n → ℕ) (kv : Fin n) : Fin n → ℕ :=
  fun w => if c w = c kv ∧ kv ≤ w then univ.sup c + 1 else c w

theorem lt_fresh (c : Fin n → ℕ) (w : Fin n) : c w < univ.sup c + 1 :=
  Nat.lt_succ_of_le (le_sup (f := c) (mem_univ w))

theorem link_cut (c : Fin n → ℕ) (kv u v : Fin n) :
    link (cut c kv) u v ↔ link c u v ∧ v ≠ kv := by
  have hF := lt_fresh c
  unfold link cut
  constructor
  · rintro ⟨huv, hd, hbet⟩
    by_cases hu : c u = c kv ∧ kv ≤ u <;> by_cases hv : c v = c kv ∧ kv ≤ v
    · refine ⟨⟨huv, by rw [hu.1, hv.1], fun w h1 h2 hw => ?_⟩, ?_⟩
      · have hw' : c w = c kv ∧ kv ≤ w := ⟨by rw [hw, hu.1], le_trans hu.2 (le_of_lt h1)⟩
        exact hbet w h1 h2 (by rw [if_pos hw', if_pos hu])
      · intro h; rw [h] at huv; exact absurd (lt_of_le_of_lt hu.2 huv) (lt_irrefl _)
    · rw [if_pos hu, if_neg hv] at hd; exact absurd hd (ne_of_gt (hF v))
    · rw [if_neg hu, if_pos hv] at hd; exact absurd hd (ne_of_lt (hF u))
    · rw [if_neg hu, if_neg hv] at hd
      refine ⟨⟨huv, hd, fun w h1 h2 hw => ?_⟩, ?_⟩
      · by_cases hw' : c w = c kv ∧ kv ≤ w
        · have hu' : u < kv := by
            by_contra h; exact hu ⟨by rw [← hw, hw'.1], not_lt.mp h⟩
          have hv' : v < kv := by
            by_contra h; exact hv ⟨by rw [← hd, ← hw, hw'.1], not_lt.mp h⟩
          exact absurd (lt_of_le_of_lt hw'.2 h2) (not_lt.mpr (le_of_lt hv'))
        · exact hbet w h1 h2 (by rw [if_neg hw', if_neg hu, hw])
      · intro h; exact hv ⟨by rw [h], le_of_eq h.symm⟩
  · rintro ⟨⟨huv, hc, hbet⟩, hvk⟩
    by_cases hck : c u = c kv
    · by_cases hku : kv ≤ u
      · have hu : c u = c kv ∧ kv ≤ u := ⟨hck, hku⟩
        have hv : c v = c kv ∧ kv ≤ v := ⟨by rw [← hc, hck], le_trans hku (le_of_lt huv)⟩
        refine ⟨huv, by rw [if_pos hu, if_pos hv], fun w h1 h2 hw => ?_⟩
        rw [if_pos hu] at hw
        by_cases hw' : c w = c kv ∧ kv ≤ w
        · exact hbet w h1 h2 (by rw [hw'.1, hck])
        · rw [if_neg hw'] at hw; exact absurd hw (ne_of_lt (hF w))
      · have hku' : u < kv := not_le.mp hku
        have hvk' : v < kv := by
          by_contra h
          have : kv < v := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hvk)
          exact hbet kv hku' this hck.symm
        have hu : ¬ (c u = c kv ∧ kv ≤ u) := fun h => hku h.2
        have hv : ¬ (c v = c kv ∧ kv ≤ v) := fun h => absurd h.2 (not_le.mpr hvk')
        refine ⟨huv, by rw [if_neg hu, if_neg hv, hc], fun w h1 h2 hw => ?_⟩
        rw [if_neg hu] at hw
        by_cases hw' : c w = c kv ∧ kv ≤ w
        · rw [if_pos hw'] at hw; exact absurd hw (ne_of_gt (hF u))
        · rw [if_neg hw'] at hw; exact hbet w h1 h2 hw
    · have hu : ¬ (c u = c kv ∧ kv ≤ u) := fun h => hck h.1
      have hv : ¬ (c v = c kv ∧ kv ≤ v) := fun h => hck (by rw [hc, h.1])
      refine ⟨huv, by rw [if_neg hu, if_neg hv, hc], fun w h1 h2 hw => ?_⟩
      rw [if_neg hu] at hw
      by_cases hw' : c w = c kv ∧ kv ≤ w
      · rw [if_pos hw'] at hw; exact absurd hw (ne_of_gt (hF u))
      · rw [if_neg hw'] at hw; exact hbet w h1 h2 hw

theorem link_unique (c : Fin n → ℕ) (p p' v : Fin n) (hp : link c p v) (hp' : link c p' v) :
    p = p' := by
  rcases lt_trichotomy p p' with h | h | h
  · exact absurd (by rw [hp'.2.1, ← hp.2.1]) (hp.2.2 p' h hp'.1)
  · exact h
  · exact absurd (by rw [hp.2.1, ← hp'.2.1]) (hp'.2.2 p h hp.1)

theorem Mk_succ_link {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ)
    (k : ℕ) (kv : Fin n) (hkv : kv.val = k) (p : Fin n) (hp : link c p kv) :
    Mk g c (k+1) = Mk g (cut c kv) k - Mk g c k := by
  unfold Mk
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have hne : ∀ v : Fin n, v ≠ kv → v.val ≠ k := fun v hv h => hv (Fin.ext (by rw [h, hkv]))
  set A := ∀ u v, link c u v → v ≠ kv → (v.val < k → x u = x v) ∧ (k ≤ v.val → x u ≠ x v)
  have h1 : (∀ u v, link c u v → (v.val < k+1 → x u = x v) ∧ (k+1 ≤ v.val → x u ≠ x v)) ↔
      A ∧ x p = x kv := by
    constructor
    · intro H
      refine ⟨fun u v huv hv => ?_, (H p kv hp).1 (by omega)⟩
      have := hne v hv
      exact ⟨fun h => (H u v huv).1 (by omega), fun h => (H u v huv).2 (by omega)⟩
    · rintro ⟨hA, he⟩ u v huv
      by_cases hv : v = kv
      · subst hv
        have := link_unique c u p _ huv hp
        subst this
        exact ⟨fun _ => he, fun h => by omega⟩
      · have := hne v hv
        exact ⟨fun h => (hA u v huv hv).1 (by omega), fun h => (hA u v huv hv).2 (by omega)⟩
  have h2 : (∀ u v, link c u v → (v.val < k → x u = x v) ∧ (k ≤ v.val → x u ≠ x v)) ↔
      A ∧ x p ≠ x kv := by
    constructor
    · intro H
      exact ⟨fun u v huv _ => H u v huv, (H p kv hp).2 (by omega)⟩
    · rintro ⟨hA, he⟩ u v huv
      by_cases hv : v = kv
      · subst hv
        have := link_unique c u p _ huv hp
        subst this
        exact ⟨fun h => by omega, fun _ => he⟩
      · exact hA u v huv hv
  have h3 : (∀ u v, link (cut c kv) u v → (v.val < k → x u = x v) ∧ (k ≤ v.val → x u ≠ x v)) ↔
      A := by
    constructor
    · intro H u v huv hv; exact H u v ((link_cut c kv u v).mpr ⟨huv, hv⟩)
    · intro H u v huv
      have := (link_cut c kv u v).mp huv
      exact H u v this.1 this.2
  by_cases hA : A <;> by_cases he : x p = x kv
  · rw [if_pos (h1.mpr ⟨hA, he⟩), if_pos (h3.mpr hA), if_neg (fun h => (h2.mp h).2 he), sub_zero]
  · rw [if_neg (fun h => he (h1.mp h).2), if_pos (h3.mpr hA), if_pos (h2.mpr ⟨hA, he⟩), sub_self]
  · rw [if_neg (fun h => hA (h1.mp h).1), if_neg (fun h => hA (h3.mp h)),
      if_neg (fun h => hA (h2.mp h).1), sub_self]
  · rw [if_neg (fun h => hA (h1.mp h).1), if_neg (fun h => hA (h3.mp h)),
      if_neg (fun h => hA (h2.mp h).1), sub_self]

theorem Mk_succ_nolink {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ)
    (k : ℕ) (kv : Fin n) (hkv : kv.val = k) (hno : ∀ p, ¬ link c p kv) :
    Mk g c (k+1) = Mk g c k := by
  unfold Mk
  apply Finset.sum_congr rfl
  intro x _
  have key : (∀ u v, link c u v → (v.val < k+1 → x u = x v) ∧ (k+1 ≤ v.val → x u ≠ x v)) ↔
      (∀ u v, link c u v → (v.val < k → x u = x v) ∧ (k ≤ v.val → x u ≠ x v)) := by
    constructor
    · intro H u v huv
      have : v.val ≠ k := fun h => hno u (by rw [show kv = v from Fin.ext (by rw [h, hkv])]; exact huv)
      exact ⟨fun h => (H u v huv).1 (by omega), fun h => (H u v huv).2 (by omega)⟩
    · intro H u v huv
      have : v.val ≠ k := fun h => hno u (by rw [show kv = v from Fin.ext (by rw [h, hkv])]; exact huv)
      exact ⟨fun h => (H u v huv).1 (by omega), fun h => (H u v huv).2 (by omega)⟩
  by_cases h : (∀ u v, link c u v → (v.val < k → x u = x v) ∧ (k ≤ v.val → x u ≠ x v))
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem pred_exists (c : Fin n → ℕ) (u v : Fin n) (huv : u < v) (hc : c u = c v) :
    ∃ p, link c p v ∧ u ≤ p := by
  obtain ⟨p, hpS, hmax⟩ := (univ.filter (fun w => c w = c v ∧ w < v)).exists_max_image id
    ⟨u, by simp [hc, huv]⟩
  simp only [mem_filter, mem_univ, true_and, id] at hpS hmax
  refine ⟨p, ⟨hpS.2, hpS.1, fun w h1 h2 hw => ?_⟩, hmax u ⟨hc, huv⟩⟩
  exact absurd (hmax w ⟨by rw [hw, hpS.1], h2⟩) (not_le.mpr h1)

theorem chain (c : Fin n → ℕ) (x : Fin n → Fin q) (h : ∀ u v, link c u v → x u = x v) :
    mono c x := by
  have key : ∀ m, ∀ v : Fin n, v.val = m → ∀ u, u < v → c u = c v → x u = x v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv u huv hc
      obtain ⟨p, hp, hup⟩ := pred_exists c u v huv hc
      rw [← h p v hp]
      rcases eq_or_lt_of_le hup with h' | h'
      · rw [h']
      · exact ih p.val (by rw [← hv]; exact hp.1) p rfl u h' (by rw [hc, hp.2.1])
  intro u v hc
  rcases lt_trichotomy u v with h' | h' | h'
  · exact key _ v rfl u h' hc
  · rw [h']
  · exact (key _ u rfl v h' hc.symm).symm

theorem Mk_zero {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ) :
    Mk g c 0 = ∑ x, if (∀ u v, link c u v → x u ≠ x v) then g x else 0 := by
  unfold Mk
  apply Finset.sum_congr rfl
  intro x _
  have key : (∀ u v, link c u v → (v.val < 0 → x u = x v) ∧ (0 ≤ v.val → x u ≠ x v)) ↔
      (∀ u v, link c u v → x u ≠ x v) :=
    ⟨fun H u v huv => (H u v huv).2 (Nat.zero_le _),
     fun H u v huv => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => H u v huv⟩⟩
  by_cases h : (∀ u v, link c u v → x u ≠ x v)
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem Mk_n {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ) :
    Mk g c n = T g c ∅ := by
  unfold Mk T
  apply Finset.sum_congr rfl
  intro x _
  have key : (∀ u v, link c u v → (v.val < n → x u = x v) ∧ (n ≤ v.val → x u ≠ x v)) ↔
      (mono c x ∧ ∀ e ∈ (∅ : Finset (Fin n × Fin n)), x e.1 ≠ x e.2) := by
    constructor
    · intro H
      exact ⟨chain c x (fun u v huv => (H u v huv).1 v.isLt), fun e he => absurd he (Finset.notMem_empty e)⟩
    · intro H u v huv
      exact ⟨fun _ => H.1 u v huv.2.1, fun h => absurd v.isLt (not_lt.mpr h)⟩
  by_cases h : mono c x ∧ ∀ e ∈ (∅ : Finset (Fin n × Fin n)), x e.1 ≠ x e.2
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

end linkrec

section forest
variable {n q : ℕ}

def fl (c : Fin n → ℕ) (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (c v = c r))

theorem mem_fl (c : Fin n → ℕ) (r v : Fin n) : v ∈ fl c r ↔ c v = c r := by
  unfold fl; simp

theorem len_fl (c : Fin n → ℕ) (r : Fin n) :
    (fl c r).length = (univ.filter (fun v => c v = c r)).card := by
  unfold fl
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp

theorem fl_sorted (c : Fin n → ℕ) (r : Fin n) : (fl c r).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange n).filter _

theorem consec_sorted (l : List (Fin n)) (hl : l.Pairwise (· < ·)) (a b : Fin n) :
    (a, b) ∈ l.zip l.tail ↔ a ∈ l ∧ b ∈ l ∧ a < b ∧ ∀ z ∈ l, ¬ (a < z ∧ z < b) := by
  induction l with
  | nil => simp
  | cons x r ih =>
    cases r with
    | nil =>
      constructor
      · intro h; simp at h
      · rintro ⟨h1, h2, h3, -⟩
        simp only [List.mem_singleton] at h1 h2
        subst h1; subst h2; exact absurd h3 (lt_irrefl _)
    | cons y r' =>
      have hl' : (y :: r').Pairwise (· < ·) := hl.of_cons
      have hx : ∀ z ∈ y :: r', x < z := (List.pairwise_cons.mp hl).1
      have hy : ∀ z ∈ r', y < z := (List.pairwise_cons.mp hl').1
      have ih' := ih hl'
      rw [List.tail_cons] at ih'
      rw [List.tail_cons, List.zip_cons_cons, List.mem_cons, ih']
      constructor
      · rintro (h | ⟨ha, hb, hab, hz⟩)
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨by simp, by simp, hx _ (by simp), ?_⟩
          rintro z hz ⟨h1, h2⟩
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lt_irrefl _ h1
          rcases List.mem_cons.mp hz with rfl | hz
          · exact lt_irrefl _ h2
          exact lt_asymm h2 (hy z hz)
        · refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, ?_⟩
          rintro z hzm ⟨h1, h2⟩
          rcases List.mem_cons.mp hzm with rfl | hzm
          · exact lt_asymm h1 (hx a ha)
          · exact hz z hzm ⟨h1, h2⟩
      · rintro ⟨ha, hb, hab, hz⟩
        rcases List.mem_cons.mp ha with ha2 | ha2
        · left
          subst ha2
          rcases List.mem_cons.mp hb with hb2 | hb2
          · subst hb2; exact absurd hab (lt_irrefl _)
          rcases List.mem_cons.mp hb2 with hb3 | hb3
          · subst hb3; rfl
          · exact absurd ⟨hx y (by simp), hy b hb3⟩ (hz y (by simp))
        · right
          rcases List.mem_cons.mp hb with hb2 | hb2
          · subst hb2; exact absurd hab (not_lt.mpr (le_of_lt (hx a ha2)))
          exact ⟨ha2, hb2, hab, fun z hzm => hz z (List.mem_cons_of_mem _ hzm)⟩

abbrev isMin (c : Fin n → ℕ) (r : Fin n) : Prop := ∀ w, c w = c r → r ≤ w

def parts (c : Fin n → ℕ) : List (List (Fin n)) :=
  (List.finRange n).map (fun r => if isMin c r then fl c r else [])

theorem exists_min (c : Fin n → ℕ) (u : Fin n) : ∃ r, c r = c u ∧ isMin c r := by
  obtain ⟨r, hr, hmin⟩ := (univ.filter (fun w => c w = c u)).exists_min_image id ⟨u, by simp⟩
  simp only [mem_filter, mem_univ, true_and, id] at hr hmin
  exact ⟨r, hr, fun w hw => hmin w (by rw [hw, hr])⟩

theorem mem_parts_zip (c : Fin n → ℕ) (u v : Fin n) :
    (∃ p ∈ parts c, (u, v) ∈ p.zip p.tail) ↔ link c u v := by
  constructor
  · rintro ⟨p, hp, huv⟩
    unfold parts at hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    split_ifs at huv with hr
    · obtain ⟨hu, hv, hlt, hz⟩ := (consec_sorted _ (fl_sorted c r) u v).mp huv
      rw [mem_fl] at hu hv
      exact ⟨hlt, by rw [hu, hv], fun w h1 h2 hw =>
        hz w ((mem_fl c r w).mpr (by rw [hw, hu])) ⟨h1, h2⟩⟩
    · simp at huv
  · rintro ⟨hlt, hc, hbet⟩
    obtain ⟨r, hr, hmin⟩ := exists_min c u
    refine ⟨fl c r, ?_, ?_⟩
    · unfold parts; exact List.mem_map.mpr ⟨r, List.mem_finRange r, if_pos hmin⟩
    · refine (consec_sorted _ (fl_sorted c r) u v).mpr ⟨(mem_fl c r u).mpr hr.symm,
        (mem_fl c r v).mpr (by rw [← hc, hr]), hlt, fun z hz hzz => hbet z hzz.1 hzz.2 ?_⟩
      rw [(mem_fl c r z).mp hz, hr]

abbrev small (c : Fin n → ℕ) (q : ℕ) : Prop := ∀ w, (univ.filter (fun v => c v = c w)).card ≤ q

theorem paths_Gamma (c : Fin n → ℕ) (hs : small c q) :
    ∃ parts : List (List (Fin n)), parts.flatten.Nodup ∧ (∀ u, u ∈ parts.flatten) ∧
      (∀ p ∈ parts, p.length ≤ q) ∧ ∀ u v, (SimpleGraph.fromRel (link c)).Adj u v ↔
        ∃ p ∈ parts, (u, v) ∈ p.zip p.tail ∨ (v, u) ∈ p.zip p.tail := by
  refine ⟨parts c, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · intro l hl
      unfold parts at hl
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hl
      split_ifs
      · exact (List.nodup_finRange n).filter _
      · exact List.nodup_nil
    · unfold parts
      rw [List.pairwise_map]
      apply (List.nodup_finRange n).pairwise_of_forall_ne
      intro r _ r' _ hne
      split_ifs with h1 h2
      · intro a ha hb
        rw [mem_fl] at ha hb
        have hcr : c r' = c r := by rw [← hb, ha]
        exact hne (le_antisymm (h1 r' hcr) (h2 r hcr.symm))
      all_goals simp
  · intro u
    obtain ⟨r, hr, hmin⟩ := exists_min c u
    rw [List.mem_flatten]
    exact ⟨fl c r, by unfold parts; exact List.mem_map.mpr ⟨r, List.mem_finRange r, if_pos hmin⟩,
      (mem_fl c r u).mpr hr.symm⟩
  · intro p hp
    unfold parts at hp
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    split_ifs
    · rw [len_fl]; exact hs r
    · simp
  · intro u v
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · obtain ⟨p, hp, h'⟩ := (mem_parts_zip c u v).mpr h; exact ⟨p, hp, Or.inl h'⟩
      · obtain ⟨p, hp, h'⟩ := (mem_parts_zip c v u).mpr h; exact ⟨p, hp, Or.inr h'⟩
    · rintro ⟨p, hp, h | h⟩
      · have := (mem_parts_zip c u v).mp ⟨p, hp, h⟩; exact ⟨ne_of_lt this.1, Or.inl this⟩
      · have := (mem_parts_zip c v u).mp ⟨p, hp, h⟩; exact ⟨ne_of_gt this.1, Or.inr this⟩

theorem card_links (c : Fin n → ℕ) :
    (univ.filter (fun uv : Fin n × Fin n => link c uv.1 uv.2)).card = n - nb c := by
  have h1 : (univ.filter (fun uv : Fin n × Fin n => link c uv.1 uv.2)).card =
      (univ.filter (fun v : Fin n => ∃ u, u < v ∧ c u = c v)).card := by
    apply Finset.card_bij (fun uv _ => uv.2)
    · intro uv huv
      simp only [mem_filter, mem_univ, true_and] at huv ⊢
      exact ⟨uv.1, huv.1, huv.2.1⟩
    · intro a ha b hb hab
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have hb' : link c b.1 a.2 := by rw [hab]; exact hb
      exact Prod.ext (link_unique c a.1 b.1 a.2 ha hb') hab
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      obtain ⟨u, huv, hc⟩ := hv
      obtain ⟨p, hp, -⟩ := pred_exists c u v huv hc
      exact ⟨(p, v), by simp only [mem_filter, mem_univ, true_and]; exact hp, rfl⟩
  have h2 : (univ.filter (fun v : Fin n => ¬ ∃ u, u < v ∧ c u = c v)).card = nb c := by
    unfold nb
    have hinj : Set.InjOn c ↑(univ.filter (fun v : Fin n => ¬ ∃ u, u < v ∧ c u = c v)) := by
      intro a ha b hb hab
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd ⟨a, h, hab⟩ hb
      · exact h
      · exact absurd ⟨b, h, hab.symm⟩ ha
    rw [← Finset.card_image_of_injOn hinj]
    · congr 1
      ext k
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨a, -, rfl⟩; exact ⟨a, rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨r, hr, hmin⟩ := exists_min c a
        exact ⟨r, fun ⟨u, hu, hc⟩ => absurd (hmin u hc) (not_le.mpr hu), hr⟩
  have h3 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v : Fin n => ∃ u, u < v ∧ c u = c v)
  rw [card_univ, Fintype.card_fin] at h3
  omega

theorem edges_Gamma (c : Fin n → ℕ) (P : Fin n × Fin n → Prop) (inst : DecidablePred P)
    (hP : ∀ uv, P uv ↔ uv.1.val < uv.2.val ∧ (SimpleGraph.fromRel (link c)).Adj uv.1 uv.2) :
    (univ.filter P).card = n - nb c := by
  have : univ.filter P = univ.filter (fun uv : Fin n × Fin n => link c uv.1 uv.2) := by
    apply Finset.filter_congr
    intro uv _
    rw [hP, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hlt, -, h | h⟩
      · exact h
      · exact absurd h.1 (not_lt.mpr (le_of_lt hlt))
    · intro h; exact ⟨h.1, ne_of_lt h.1, Or.inl h⟩
  rw [this, card_links]

theorem nb_ge (c : Fin n → ℕ) (hq : 0 < q) (hs : small c q) : (n + q - 1) / q ≤ nb c := by
  have hn : n ≤ nb c * q := by
    have := Finset.card_eq_sum_card_image c (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin] at this
    unfold nb
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine le_of_eq_of_le this ?_
    apply Finset.sum_le_sum
    intro k hk
    obtain ⟨w, -, rfl⟩ := mem_image.mp hk
    exact hs w
  have h2 : (n + q - 1) / q < nb c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hq, add_mul, one_mul]
    generalize nb c * q = M at hn
    omega
  omega

theorem cut_refines (c : Fin n → ℕ) (kv : Fin n) (a b : Fin n) (h : cut c kv a = cut c kv b) :
    c a = c b := by
  have hF := lt_fresh c
  unfold cut at h
  split_ifs at h with ha hb hb
  · rw [ha.1, hb.1]
  · exact absurd h (ne_of_gt (hF b))
  · exact absurd h (ne_of_lt (hF a))
  · exact h

theorem small_cut (c : Fin n → ℕ) (kv : Fin n) (hs : small c q) : small (cut c kv) q := by
  intro w
  refine le_trans (Finset.card_le_card ?_) (hs w)
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact cut_refines c kv v w hv

theorem base {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R)
    (hyp : ∀ c : Fin n → ℕ, small c q →
      (∑ x, if (∀ u v, link c u v → x u ≠ x v) then g x else 0) = 0) :
    ∀ c, small c q → T g c ∅ = 0 := by
  have key : ∀ k, k ≤ n → ∀ c : Fin n → ℕ, small c q → Mk g c k = 0 := by
    intro k
    induction k with
    | zero => intro _ c hc; rw [Mk_zero]; exact hyp c hc
    | succ k ih =>
      intro hk c hc
      by_cases h : ∃ p, link c p ⟨k, by omega⟩
      · obtain ⟨p, hp⟩ := h
        rw [Mk_succ_link g c k ⟨k, by omega⟩ rfl p hp, ih (by omega) _ (small_cut c _ hc),
          ih (by omega) c hc, sub_self]
      · have h' : ∀ p, ¬ link c p ⟨k, by omega⟩ := fun p hp => h ⟨p, hp⟩
        rw [Mk_succ_nolink g c k ⟨k, by omega⟩ rfl h', ih (by omega) c hc]
  intro c hc
  rw [← Mk_n]
  exact key n le_rfl c hc

end forest

section core
variable {n q : ℕ}

abbrev Dm (t : ℕ → Fin n) (m : ℕ) (x : Fin n → Fin q) : Prop :=
  ∀ i j, i ≤ m → j ≤ m → i ≠ j → x (t i) ≠ x (t j)

noncomputable def Ed (f : (Fin n → Fin q) → ℚ) (t : ℕ → Fin n) (m : ℕ) (c : Fin n → ℕ) : ℚ := by
  classical exact ∑ x, if mono c x ∧ Dm t m x then f x else 0

theorem Ed_zero (f : (Fin n → Fin q) → ℚ) (t : ℕ → Fin n) (c : Fin n → ℕ) :
    Ed f t 0 c = T f c ∅ := by
  unfold Ed T
  apply Finset.sum_congr rfl
  intro x _
  have hD : Dm t 0 x := fun i j hi hj hij => absurd (by omega) hij
  by_cases hm : mono c x
  · rw [if_pos ⟨hm, hD⟩, if_pos ⟨hm, fun e he => absurd he (Finset.notMem_empty e)⟩]
  · rw [if_neg (fun h => hm h.1), if_neg (fun h => hm h.1)]

theorem Ed_succ (f : (Fin n → Fin q) → ℚ) (t : ℕ → Fin n) (m : ℕ) (c : Fin n → ℕ) :
    Ed f t (m+1) c = Ed f t m c - ∑ i ∈ range (m+1), Ed f t m (merge c (t (m+1)) (t i)) := by
  unfold Ed
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hA : mono c x ∧ Dm t m x
  · by_cases hD : Dm t (m+1) x
    · rw [if_pos ⟨hA.1, hD⟩, if_pos hA, Finset.sum_eq_zero, sub_zero]
      intro i hi
      rw [mem_range] at hi
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hD (m+1) i le_rfl (by omega) (by omega) ((mono_merge c _ _ x).mp h1).2
    · have : ∃ i0, i0 ≤ m ∧ x (t (m+1)) = x (t i0) := by
        by_contra hno
        push_neg at hno
        apply hD
        intro i j hi hj hij
        rcases Nat.lt_or_ge i (m+1) with hi' | hi' <;> rcases Nat.lt_or_ge j (m+1) with hj' | hj'
        · exact hA.2 i j (by omega) (by omega) hij
        · have : j = m+1 := by omega
          subst this; exact fun h => hno i (by omega) h.symm
        · have : i = m+1 := by omega
          subst this; exact hno j (by omega)
        · omega
      obtain ⟨i0, hi0, he⟩ := this
      rw [if_neg (fun h => hD h.2), if_pos hA, Finset.sum_eq_single i0,
        if_pos ⟨(mono_merge c _ _ x).mpr ⟨hA.1, he⟩, hA.2⟩, sub_self]
      · intro i hi hne
        rw [mem_range] at hi
        rw [if_neg]
        rintro ⟨h1, -⟩
        have := ((mono_merge c _ _ x).mp h1).2
        exact hA.2 i i0 (by omega) hi0 hne (by rw [← this, he])
      · intro h; exact absurd (mem_range.mpr (by omega)) h
  · rw [if_neg (fun h => hA ⟨h.1, fun i j hi hj => h.2 i j (by omega) (by omega)⟩), if_neg hA,
      Finset.sum_eq_zero, sub_zero]
    intro i _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hA ⟨((mono_merge c _ _ x).mp h1).1, h2⟩

theorem merge_R (c c' : Fin n → ℕ) (u0 w0 : Fin n) (hR : ∀ u v, c' u = c' v → c u = c v)
    (hc : c u0 = c w0) : ∀ a b, merge c' u0 w0 a = merge c' u0 w0 b → c a = c b := by
  intro a b h
  unfold merge at h
  split_ifs at h with ha hb hb
  · rw [hR a u0 ha, hR b u0 hb]
  · rw [hR a u0 ha, hc, hR w0 b h]
  · rw [hR a w0 h, ← hc, hR u0 b hb.symm]
  · exact hR a b h

theorem merge_A (c' : Fin n → ℕ) (u0 w0 a b : Fin n) (h : merge c' u0 w0 a = merge c' u0 w0 b) :
    c' a = c' b ∨ ((c' a = c' u0 ∨ c' a = c' w0) ∧ (c' b = c' u0 ∨ c' b = c' w0)) := by
  unfold merge at h
  split_ifs at h with ha hb hb
  · left; rw [ha, hb]
  · right; exact ⟨Or.inl ha, Or.inr h.symm⟩
  · right; exact ⟨Or.inr h, Or.inl hb⟩
  · left; exact h

theorem merge_B (c' : Fin n → ℕ) (u0 w0 a z : Fin n) (h : merge c' u0 w0 a = merge c' u0 w0 z) :
    c' a = c' u0 ∨ c' a = c' w0 ∨ c' a = c' z := by
  unfold merge at h
  split_ifs at h with ha hz hz
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem QP (f : (Fin n → Fin q) → ℚ) (c : Fin n → ℕ) (t : ℕ → Fin n)
    (ht : ∀ i, c (t i) = c (t 0))
    (IH : ∀ c' : Fin n → ℕ, (∀ u v, c' u = c' v → c u = c v) →
      (∃ u v, c u = c v ∧ c' u ≠ c' v) → T f c' ∅ = 0) (m : ℕ) :
    (∀ c' : Fin n → ℕ, (∀ u v, c' u = c' v → c u = c v) →
      (∃ u v, c u = c v ∧
        ¬ (c' u = c' v ∨ ((∃ i ≤ m, c' u = c' (t i)) ∧ (∃ j ≤ m, c' v = c' (t j))))) →
      Ed f t m c' = 0) ∧
    (∀ c' : Fin n → ℕ, (∀ u v, c' u = c' v → c u = c v) →
      (∀ u v, c u = c v →
        (c' u = c' v ∨ ((∃ i ≤ m, c' u = c' (t i)) ∧ (∃ j ≤ m, c' v = c' (t j))))) →
      (∀ i j, i ≤ m → j ≤ m → i ≠ j → c' (t i) ≠ c' (t j)) →
      Ed f t m c' = ((-1 : ℚ)^m * m.factorial) * T f c ∅) := by
  induction m with
  | zero =>
    refine ⟨fun c' hR ⟨u, v, huv, hJ⟩ => ?_, fun c' hR hJ hd => ?_⟩
    · rw [Ed_zero]; exact IH c' hR ⟨u, v, huv, fun h => hJ (Or.inl h)⟩
    · rw [Ed_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, one_mul]
      unfold T
      apply Finset.sum_congr rfl
      intro x _
      have key : mono c' x ↔ mono c x := by
        constructor
        · intro h u v huv
          rcases hJ u v huv with h' | ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩
          · exact h u v h'
          · have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            subst hi0; subst hj0
            exact h u v (by rw [h1, h2])
        · intro h u v huv; exact h u v (hR u v huv)
      by_cases hm : mono c x
      · rw [if_pos ⟨key.mpr hm, fun e he => absurd he (Finset.notMem_empty e)⟩,
          if_pos ⟨hm, fun e he => absurd he (Finset.notMem_empty e)⟩]
      · rw [if_neg (fun h => hm (key.mp h.1)), if_neg (fun h => hm h.1)]
  | succ m ih =>
    obtain ⟨ihQ, ihP⟩ := ih
    have Jmono : ∀ (c' : Fin n → ℕ) u v,
        (c' u = c' v ∨ ((∃ i ≤ m, c' u = c' (t i)) ∧ (∃ j ≤ m, c' v = c' (t j)))) →
        (c' u = c' v ∨ ((∃ i ≤ m+1, c' u = c' (t i)) ∧ (∃ j ≤ m+1, c' v = c' (t j)))) := by
      rintro c' u v (h | ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨i, by omega, h1⟩, ⟨j, by omega, h2⟩⟩
    have Jmerge : ∀ (c' : Fin n → ℕ) i, i ≤ m → ∀ u v,
        ((merge c' (t (m+1)) (t i)) u = (merge c' (t (m+1)) (t i)) v ∨
          ((∃ i' ≤ m, (merge c' (t (m+1)) (t i)) u = (merge c' (t (m+1)) (t i)) (t i')) ∧
           (∃ j' ≤ m, (merge c' (t (m+1)) (t i)) v = (merge c' (t (m+1)) (t i)) (t j')))) →
        (c' u = c' v ∨ ((∃ i ≤ m+1, c' u = c' (t i)) ∧ (∃ j ≤ m+1, c' v = c' (t j)))) := by
      intro c' i hi u v h
      have hB : ∀ a i', i' ≤ m →
          merge c' (t (m+1)) (t i) a = merge c' (t (m+1)) (t i) (t i') →
          ∃ k ≤ m+1, c' a = c' (t k) := by
        intro a i' hi' h
        rcases merge_B c' _ _ a _ h with h | h | h
        · exact ⟨m+1, le_rfl, h⟩
        · exact ⟨i, by omega, h⟩
        · exact ⟨i', by omega, h⟩
      rcases h with h | ⟨⟨i', hi', h1⟩, ⟨j', hj', h2⟩⟩
      · rcases merge_A c' _ _ u v h with h | ⟨hu, hv⟩
        · exact Or.inl h
        · right
          refine ⟨?_, ?_⟩
          · rcases hu with h | h
            · exact ⟨m+1, le_rfl, h⟩
            · exact ⟨i, by omega, h⟩
          · rcases hv with h | h
            · exact ⟨m+1, le_rfl, h⟩
            · exact ⟨i, by omega, h⟩
      · exact Or.inr ⟨hB u i' hi' h1, hB v j' hj' h2⟩
    refine ⟨fun c' hR ⟨u, v, huv, hJ⟩ => ?_, fun c' hR hJ hd => ?_⟩
    · rw [Ed_succ, ihQ c' hR ⟨u, v, huv, fun h => hJ (Jmono c' u v h)⟩, Finset.sum_eq_zero,
        sub_zero]
      intro i hi
      rw [mem_range] at hi
      exact ihQ _ (merge_R c c' _ _ hR (by rw [ht (m+1), ht i]))
        ⟨u, v, huv, fun h => hJ (Jmerge c' i (by omega) u v h)⟩
    · have hfirst : Ed f t m c' = 0 := by
        apply ihQ c' hR
        refine ⟨t (m+1), t 0, ht (m+1), ?_⟩
        rintro (h | ⟨⟨i, hi, h1⟩, -⟩)
        · exact hd (m+1) 0 le_rfl (by omega) (by omega) h
        · exact hd (m+1) i le_rfl (by omega) (by omega) h1
      have hterm : ∀ i ∈ range (m+1), Ed f t m (merge c' (t (m+1)) (t i)) =
          ((-1 : ℚ)^m * m.factorial) * T f c ∅ := by
        intro i hi
        rw [mem_range] at hi
        have hmi : ∀ j, j ≤ m → merge c' (t (m+1)) (t i) (t j) = c' (t j) := by
          intro j hj
          unfold merge
          rw [if_neg (hd j (m+1) (by omega) le_rfl (by omega))]
        apply ihP _ (merge_R c c' _ _ hR (by rw [ht (m+1), ht i]))
        · intro u v huv
          have hC : ∀ a, (∃ k ≤ m+1, c' a = c' (t k)) →
              ∃ k ≤ m, merge c' (t (m+1)) (t i) a = merge c' (t (m+1)) (t i) (t k) := by
            rintro a ⟨k, hk, h⟩
            rcases Nat.lt_or_ge k (m+1) with hk' | hk'
            · exact ⟨k, by omega, by unfold merge; rw [h]⟩
            · have : k = m+1 := by omega
              subst this
              refine ⟨i, by omega, ?_⟩
              rw [hmi i (by omega)]
              unfold merge
              rw [if_pos h]
          rcases hJ u v huv with h | ⟨h1, h2⟩
          · left; unfold merge; rw [h]
          · exact Or.inr ⟨hC u h1, hC v h2⟩
        · intro a b ha hb hab
          rw [hmi a ha, hmi b hb]
          exact hd a b (by omega) (by omega) hab
      rw [Ed_succ, hfirst, Finset.sum_congr rfl hterm, Finset.sum_const, card_range, nsmul_eq_mul,
        Nat.factorial_succ]
      push_cast
      ring

theorem mu_lt (c c' : Fin n → ℕ) (hR : ∀ u v, c' u = c' v → c u = c v)
    (hs : ∃ u v, c u = c v ∧ c' u ≠ c' v) :
    (univ.filter (fun p : Fin n × Fin n => c' p.1 = c' p.2)).card <
      (univ.filter (fun p : Fin n × Fin n => c p.1 = c p.2)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · obtain ⟨u, v, h1, h2⟩ := hs
    exact ⟨(u, v), by simp [h1], by simp [h2]⟩
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact hR _ _ hp

theorem core (f : (Fin n → Fin q) → ℚ) (h0 : ∀ c : Fin n → ℕ, small c q → T f c ∅ = 0) :
    ∀ c : Fin n → ℕ, T f c ∅ = 0 := by
  suffices H : ∀ N, ∀ c : Fin n → ℕ,
      (univ.filter (fun p : Fin n × Fin n => c p.1 = c p.2)).card = N → T f c ∅ = 0 from
    fun c => H _ c rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c hc
  have IH : ∀ c' : Fin n → ℕ, (∀ u v, c' u = c' v → c u = c v) →
      (∃ u v, c u = c v ∧ c' u ≠ c' v) → T f c' ∅ = 0 :=
    fun c' hR hs => ih _ (by rw [← hc]; exact mu_lt c c' hR hs) c' rfl
  by_cases hbig : ∃ w, q + 1 ≤ (univ.filter (fun v => c v = c w)).card
  swap
  · apply h0; intro w; by_contra h; exact hbig ⟨w, by omega⟩
  obtain ⟨w, hw⟩ := hbig
  classical
  set lst := fl c w with hlst
  have hlen : q + 1 ≤ lst.length := by rw [hlst, len_fl]; exact hw
  have hnd : lst.Nodup := (List.nodup_finRange n).filter _
  let t : ℕ → Fin n := fun i => lst.getD i w
  have htw : ∀ i, c (t i) = c w := by
    intro i
    by_cases h : i < lst.length
    · show c (lst.getD i w) = c w
      rw [List.getD_eq_getElem _ _ h]
      exact (mem_fl c w _).mp (List.getElem_mem h)
    · show c (lst.getD i w) = c w
      rw [List.getD_eq_default _ _ (not_lt.mp h)]
  have ht : ∀ i, c (t i) = c (t 0) := fun i => by rw [htw, htw]
  have tinj : ∀ i j, i ≤ q → j ≤ q → t i = t j → i = j := by
    intro i j hi hj h
    have h' : lst.getD i w = lst.getD j w := h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h'
    exact (hnd.getElem_inj_iff).mp h'
  set M := univ.sup c with hM
  have hcM : ∀ v, c v ≤ M := fun v => le_sup (f := c) (mem_univ v)
  let c0 : Fin n → ℕ := fun v => if (∃ j, 1 ≤ j ∧ j ≤ q ∧ t j = v) then M + 1 + v.val else c v
  have hfr : ∀ j, 1 ≤ j → j ≤ q → c0 (t j) = M + 1 + (t j).val :=
    fun j h1 h2 => if_pos ⟨j, h1, h2, rfl⟩
  have h0t : c0 (t 0) = c (t 0) := by
    apply if_neg
    rintro ⟨j, hj1, hjq, hj⟩
    have := tinj j 0 hjq (Nat.zero_le _) hj
    omega
  have hR : ∀ u v, c0 u = c0 v → c u = c v := by
    intro u v h
    simp only [c0] at h
    split_ifs at h with hu hv hv
    · have : u = v := Fin.ext (by omega)
      rw [this]
    · have := hcM v; omega
    · have := hcM u; omega
    · exact h
  have hD : ∀ u, c u = c (t 0) → ∃ i ≤ q, c0 u = c0 (t i) := by
    intro u hu
    by_cases hf : ∃ j, 1 ≤ j ∧ j ≤ q ∧ t j = u
    · obtain ⟨j, -, hjq, rfl⟩ := hf
      exact ⟨j, hjq, rfl⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [h0t]
      simp only [c0]
      rw [if_neg hf]; exact hu
  have hJ : ∀ u v, c u = c v →
      (c0 u = c0 v ∨ ((∃ i ≤ q, c0 u = c0 (t i)) ∧ (∃ j ≤ q, c0 v = c0 (t j)))) := by
    intro u v huv
    by_cases h0' : c u = c (t 0)
    · exact Or.inr ⟨hD u h0', hD v (by rw [← huv, h0'])⟩
    · left
      have hu : ¬ ∃ j, 1 ≤ j ∧ j ≤ q ∧ t j = u := by
        rintro ⟨j, -, -, rfl⟩; exact h0' (ht j)
      have hv : ¬ ∃ j, 1 ≤ j ∧ j ≤ q ∧ t j = v := by
        rintro ⟨j, -, -, rfl⟩; exact h0' (by rw [huv, ht j])
      simp only [c0]
      rw [if_neg hu, if_neg hv, huv]
  have hd : ∀ i j, i ≤ q → j ≤ q → i ≠ j → c0 (t i) ≠ c0 (t j) := by
    intro i j hi hj hij
    rcases Nat.eq_zero_or_pos i with rfl | hi1 <;> rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact absurd rfl hij
    · rw [h0t, hfr j hj1 hj]; have := hcM (t 0); omega
    · rw [h0t, hfr i hi1 hi]; have := hcM (t 0); omega
    · rw [hfr i hi1 hi, hfr j hj1 hj]
      intro h
      exact hij (tinj i j hi hj (Fin.ext (by omega)))
  have hP := (QP f c t ht IH q).2 c0 hR hJ hd
  have hZ : Ed f t q c0 = 0 := by
    unfold Ed
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    rintro ⟨-, hDx⟩
    have hinj : Function.Injective (fun i : Fin (q+1) => x (t i.val)) := by
      intro i j hij
      by_contra hne
      exact hDx i j (by omega) (by omega) (fun h => hne (Fin.ext h)) hij
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [hZ] at hP
  have hne : ((-1 : ℚ)^q * q.factorial) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero q)
  exact (mul_eq_zero.mp hP.symm).resolve_left hne

theorem T_all {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R)
    (hcore : ∀ c : Fin n → ℕ, T g c ∅ = 0) :
    ∀ (E : Finset (Fin n × Fin n)) (c : Fin n → ℕ), T g c E = 0 := by
  intro E
  induction E using Finset.induction_on with
  | empty => exact hcore
  | @insert e E he ih => intro c; rw [T_insert, ih, ih, sub_self]

end core

section weight
variable {n q : ℕ}

theorem exists_unbal (c : Fin n → ℕ) (s : Fin n) (hq : 0 < q) (h : (n + q - 1) / q < nb c) :
    ∃ v : Fin n, c v ≠ c s ∧ ¬ q ∣ (univ.filter (fun u => c u = c v)).card := by
  by_contra hno
  push_neg at hno
  have hs : c s ∈ univ.image c := mem_image_of_mem c (mem_univ s)
  have hn : 1 + (nb c - 1) * q ≤ n := by
    have := Finset.card_eq_sum_card_image c (univ : Finset (Fin n))
    rw [card_univ, Fintype.card_fin] at this
    refine le_of_le_of_eq ?_ this.symm
    rw [← Finset.add_sum_erase _ _ hs]
    have h1 : 1 ≤ (univ.filter (fun a => c a = c s)).card := card_pos.mpr ⟨s, by simp⟩
    have h2 : (nb c - 1) * q ≤
        ∑ x ∈ (univ.image c).erase (c s), (univ.filter (fun a => c a = x)).card := by
      have : (nb c - 1) * q = ∑ x ∈ (univ.image c).erase (c s), q := by
        rw [sum_const, card_erase_of_mem hs, smul_eq_mul]; rfl
      rw [this]
      apply sum_le_sum
      intro k hk
      obtain ⟨hne, hk'⟩ := mem_erase.mp hk
      obtain ⟨v, -, rfl⟩ := mem_image.mp hk'
      exact Nat.le_of_dvd (card_pos.mpr ⟨v, by simp⟩) (hno v hne)
    omega
  have h3 : nb c ≤ (n + q - 1) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    obtain ⟨m, hm⟩ : ∃ m, nb c = m + 1 :=
      ⟨nb c - 1, (Nat.sub_add_cancel (lt_of_le_of_lt (Nat.zero_le _) h)).symm⟩
    rw [hm] at hn ⊢
    simp only [Nat.add_sub_cancel] at hn
    rw [add_mul, one_mul]
    generalize m * q = Mq at hn ⊢
    omega
  omega

theorem shift_zero (c : Fin n → ℕ) (s v0 : Fin n) (hq : 2 ≤ q) (ω : ℂ) (hω : IsPrimitiveRoot ω q)
    (ch : Fin n → ℕ) (hch : ∀ v, v ≠ s → ch v = 1) (hv0 : c v0 ≠ c s)
    (hnd : ¬ q ∣ (univ.filter (fun u => c u = c v0)).card) :
    T (fun x : Fin n → Fin q => ∏ v, ω ^ (ch v * (x v).val)) c ∅ = 0 := by
  have : NeZero q := ⟨by omega⟩
  have hmod : ∀ m, ω ^ (m % q) = ω ^ m := fun m => by rw [hω.eq_orderOf, pow_mod_orderOf]
  have hpow : ∀ a : Fin q, ω ^ ((a + 1 : Fin q).val) = ω * ω ^ a.val := by
    intro a
    rw [Fin.val_add, hmod, pow_add, Fin.val_one', hmod, pow_one, mul_comm]
  let σ : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
    { toFun := fun x v => if c v = c v0 then x v + 1 else x v
      invFun := fun x v => if c v = c v0 then x v - 1 else x v
      left_inv := by intro x; funext v; by_cases h : c v = c v0 <;> simp [h]
      right_inv := by intro x; funext v; by_cases h : c v = c v0 <;> simp [h] }
  set K := (univ.filter (fun u => c u = c v0)).card with hK
  have hωK : ω ^ K ≠ 1 := fun h => hnd ((hω.pow_eq_one_iff_dvd K).mp h)
  have hw : ∀ x, (∏ v, ω ^ (ch v * (σ x v).val)) = ω ^ K * ∏ v, ω ^ (ch v * (x v).val) := by
    intro x
    have : ∀ v, ω ^ (ch v * (σ x v).val) =
        (if c v = c v0 then ω else 1) * ω ^ (ch v * (x v).val) := by
      intro v
      show ω ^ (ch v * (if c v = c v0 then x v + 1 else x v).val) = _
      by_cases h : c v = c v0
      · have hvs : v ≠ s := fun h' => hv0 (by rw [← h, h'])
        rw [if_pos h, if_pos h, hch v hvs, one_mul, one_mul, hpow]
      · rw [if_neg h, if_neg h, one_mul]
    rw [Finset.prod_congr rfl (fun v _ => this v), Finset.prod_mul_distrib, Finset.prod_ite,
      prod_const, prod_const_one, mul_one]
  have hm : ∀ x, mono c (σ x) ↔ mono c x := by
    intro x
    constructor
    · intro h u v huv
      have := h u v huv
      change (if c u = c v0 then x u + 1 else x u) = (if c v = c v0 then x v + 1 else x v) at this
      by_cases hu : c u = c v0
      · rw [if_pos hu, if_pos (by rw [← huv, hu])] at this
        exact add_right_cancel this
      · rw [if_neg hu, if_neg (by rw [← huv]; exact hu)] at this
        exact this
    · intro h u v huv
      change (if c u = c v0 then x u + 1 else x u) = (if c v = c v0 then x v + 1 else x v)
      by_cases hu : c u = c v0
      · rw [if_pos hu, if_pos (by rw [← huv, hu]), h u v huv]
      · rw [if_neg hu, if_neg (by rw [← huv]; exact hu), h u v huv]
  unfold T
  set F : (Fin n → Fin q) → ℂ := fun x =>
    if mono c x ∧ ∀ e ∈ (∅ : Finset (Fin n × Fin n)), x e.1 ≠ x e.2
    then ∏ v, ω ^ (ch v * (x v).val) else 0 with hF
  have hFs : ∀ x, F (σ x) = ω ^ K * F x := by
    intro x
    simp only [hF]
    by_cases h : mono c x
    · rw [if_pos ⟨(hm x).mpr h, fun e he => absurd he (Finset.notMem_empty e)⟩,
        if_pos ⟨h, fun e he => absurd he (Finset.notMem_empty e)⟩, hw]
    · rw [if_neg (fun h' => h ((hm x).mp h'.1)), if_neg (fun h' => h h'.1), mul_zero]
  have h1 : (∑ x, F x) = ω ^ K * ∑ x, F x := by
    rw [Finset.mul_sum, ← Equiv.sum_comp σ F]
    exact Finset.sum_congr rfl (fun x _ => hFs x)
  have h2 : (1 - ω ^ K) * ∑ x, F x = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hωK))

theorem nb_merge (c : Fin n → ℕ) (u w : Fin n) : nb c ≤ nb (merge c u w) + 1 := by
  unfold nb
  refine le_trans (Finset.card_le_card (t := insert (c u) (univ.image (merge c u w))) ?_)
    (Finset.card_insert_le _ _)
  intro k hk
  obtain ⟨a, -, rfl⟩ := mem_image.mp hk
  by_cases h : c a = c u
  · rw [h]; exact mem_insert_self _ _
  · apply mem_insert_of_mem
    exact mem_image.mpr ⟨a, mem_univ a, by unfold merge; rw [if_neg h]⟩

theorem Zlem (s : Fin n) (hq : 2 ≤ q) (ω : ℂ) (hω : IsPrimitiveRoot ω q)
    (ch : Fin n → ℕ) (hch : ∀ v, v ≠ s → ch v = 1) :
    ∀ (E : Finset (Fin n × Fin n)) (c : Fin n → ℕ), (n + q - 1) / q + E.card < nb c →
      T (fun x : Fin n → Fin q => ∏ v, ω ^ (ch v * (x v).val)) c E = 0 := by
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro c hc
    rw [card_empty, add_zero] at hc
    obtain ⟨v0, hv0, hnd⟩ := exists_unbal c s (by omega) hc
    exact shift_zero c s v0 hq ω hω ch hch hv0 hnd
  | @insert e E he ih =>
    intro c hc
    rw [card_insert_of_notMem he] at hc
    have := nb_merge c e.1 e.2
    rw [T_insert, ih c (by omega), ih _ (by omega), sub_self]

theorem T_comp (φ : ℂ →ₗ[ℚ] ℚ) (g : (Fin n → Fin q) → ℂ) (c : Fin n → ℕ)
    (E : Finset (Fin n × Fin n)) : T (fun x => φ (g x)) c E = φ (T g c E) := by
  unfold T
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem count_mono (c : Fin n → ℕ) :
    (univ.filter (fun x : Fin n → Fin q => mono c x)).card = q ^ nb c := by
  rw [← Fintype.card_subtype]
  have e : {x : Fin n → Fin q // mono c x} ≃ (↥(univ.image c) → Fin q) :=
    { toFun := fun x k => x.1 (mem_image.mp k.2).choose
      invFun := fun y => ⟨fun v => y ⟨c v, mem_image_of_mem c (mem_univ v)⟩, by
        intro u v huv
        simp only [huv]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext v
        simp only
        exact x.2 _ _ (mem_image.mp (mem_image_of_mem c (mem_univ v))).choose_spec.2
      right_inv := by
        intro y
        funext k
        simp only
        congr 1
        exact Subtype.ext (mem_image.mp k.2).choose_spec.2 }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rfl

end weight

section part2
variable {n q : ℕ}

theorem T_link {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (d : Fin n → ℕ) :
    (∑ x, if (∀ u v, link d u v → x u ≠ x v) then g x else 0) =
      T g (fun v => v.val) (univ.filter (fun uv : Fin n × Fin n => link d uv.1 uv.2)) := by
  unfold T
  apply Finset.sum_congr rfl
  intro x _
  have key : (∀ u v, link d u v → x u ≠ x v) ↔ (mono (fun v : Fin n => v.val) x ∧
      ∀ e ∈ univ.filter (fun uv : Fin n × Fin n => link d uv.1 uv.2), x e.1 ≠ x e.2) := by
    constructor
    · intro H
      refine ⟨fun u v h => by rw [Fin.ext h], fun e he => H e.1 e.2 ?_⟩
      exact (mem_filter.mp he).2
    · intro H u v h
      exact H.2 (u, v) (mem_filter.mpr ⟨mem_univ _, h⟩)
  by_cases h : (∀ u v, link d u v → x u ≠ x v)
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]

theorem score_glue {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (G : SimpleGraph (Fin n))
    (P : (Fin n → Fin q) → Prop) (inst : DecidablePred P) (ft : Fintype (Fin n → Fin q))
    (hP : ∀ x, P x ↔ ∀ u v, G.Adj u v → x u ≠ x v)
    (E : Finset (Fin n × Fin n)) (hE : ∀ uv, uv ∈ E ↔ uv.1.val < uv.2.val ∧ G.Adj uv.1 uv.2) :
    ((@Finset.univ _ ft).filter P).sum g = T g (fun v => v.val) E := by
  obtain rfl : ft = Pi.instFintype := Subsingleton.elim _ _
  rw [Finset.sum_filter]
  unfold T
  apply Finset.sum_congr rfl
  intro x _
  have key : P x ↔ (mono (fun v : Fin n => v.val) x ∧ ∀ e ∈ E, x e.1 ≠ x e.2) := by
    rw [hP]
    constructor
    · intro H
      exact ⟨fun u v h => by rw [Fin.ext h], fun e he => H e.1 e.2 ((hE e).mp he).2⟩
    · intro H u v h
      rcases lt_trichotomy u v with h' | h' | h'
      · exact H.2 (u, v) ((hE (u, v)).mpr ⟨h', h⟩)
      · exact absurd h (by rw [h']; exact G.irrefl)
      · exact fun he => H.2 (v, u) ((hE (v, u)).mpr ⟨h', h.symm⟩) he.symm
  by_cases h : P x
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]

theorem score_Gamma_glue {R : Type*} [AddCommGroup R] (g : (Fin n → Fin q) → R) (c : Fin n → ℕ)
    (P : (Fin n → Fin q) → Prop) (inst : DecidablePred P) (ft : Fintype (Fin n → Fin q))
    (hP : ∀ x, P x ↔ ∀ u v, (SimpleGraph.fromRel (link c)).Adj u v → x u ≠ x v) :
    ((@Finset.univ _ ft).filter P).sum g =
      ∑ x ∈ (@Finset.univ _ Pi.instFintype), if (∀ u v, link c u v → x u ≠ x v) then g x else 0 := by
  obtain rfl : ft = Pi.instFintype := Subsingleton.elim _ _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have key : P x ↔ ∀ u v, link c u v → x u ≠ x v := by
    rw [hP]
    constructor
    · intro H u v h
      exact H u v ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨ne_of_lt h.1, Or.inl h⟩)
    · intro H u v h
      rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with h' | h'
      · exact H u v h'
      · exact fun he => H v u h' he.symm
  by_cases h : P x
  · rw [if_pos h, if_pos (key.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (key.mpr h'))]

theorem filter_card_inst {α : Type*} [Fintype α] (P : α → Prop) (i1 i2 : DecidablePred P) :
    (@Finset.filter α P i1 univ).card = (@Finset.filter α P i2 univ).card := by
  congr

theorem small_cg (hq : 0 < q) : small (fun v : Fin n => v.val / q) q := by
  intro w
  calc (univ.filter (fun v : Fin n => v.val / q = w.val / q)).card ≤ (range q).card := by
        apply card_le_card_of_injOn (fun v : Fin n => v.val % q)
        · intro a _
          exact mem_range.mpr (Nat.mod_lt _ hq)
        · intro a ha b hb hab
          simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at ha hb
          apply Fin.ext
          rw [← Nat.div_add_mod a.val q, ← Nat.div_add_mod b.val q, ha, hb]
          simp only at hab
          rw [hab]
    _ = q := card_range q

theorem nb_cg (hn : 0 < n) (hq : 0 < q) : nb (fun v : Fin n => v.val / q) = (n + q - 1) / q := by
  unfold nb
  have : univ.image (fun v : Fin n => v.val / q) = range ((n - 1) / q + 1) := by
    ext k
    simp only [mem_image, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    · intro hk
      have h1 : k * q ≤ (n - 1) / q * q := Nat.mul_le_mul_right q (Nat.lt_succ_iff.mp hk)
      have h2 : (n - 1) / q * q ≤ n - 1 := Nat.div_mul_le_self (n - 1) q
      exact ⟨⟨k * q, by omega⟩, Nat.mul_div_cancel k hq⟩
  rw [this, card_range, show n + q - 1 = (n - 1) + q by omega, Nat.add_div_right _ hq]

theorem fib_full (hq : 0 < q) (k : ℕ) (hk : (k + 1) * q ≤ n) :
    (univ.filter (fun v : Fin n => v.val / q = k)).card = q := by
  have : (univ.filter (fun v : Fin n => v.val / q = k)).map Fin.valEmbedding = Ico (k * q) (k * q + q) := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 := Nat.div_add_mod a.val q
      have h2 := Nat.mod_lt a.val hq
      rw [ha, mul_comm q k] at h1
      generalize k * q = Y at h1 ⊢
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      have hk' : k * q + q ≤ n := by rw [add_mul, one_mul] at hk; exact hk
      refine ⟨⟨m, by omega⟩, Nat.div_eq_of_lt_le h1 (by rw [add_mul, one_mul]; exact h2), rfl⟩
  rw [← card_map, this, Nat.card_Ico]
  omega

theorem part2 (hn : 0 < n) (hq : 2 ≤ q) : ∃ f : (Fin n → Fin q) → ℚ,
    (∀ E : Finset (Fin n × Fin n), E.card < n - (n + q - 1) / q → T f (fun v => v.val) E = 0) ∧
    (∑ x, if (∀ u v, link (fun v : Fin n => v.val / q) u v → x u ≠ x v) then f x else 0) =
      (-1 : ℚ) ^ (n - (n + q - 1) / q) * (q : ℚ) ^ ((n + q - 1) / q) := by
  have hq0 : 0 < q := by omega
  set B := (n + q - 1) / q with hB
  set cg : Fin n → ℕ := fun v => v.val / q with hcg
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have hφr : ∀ r : ℚ, φ (algebraMap ℚ ℂ r) = r := fun r => LinearMap.congr_fun hφ r
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / q) with hωdef
  have hω : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q (by omega)
  let s : Fin n := ⟨n - 1, by omega⟩
  set F := (univ.filter (fun v => cg v = cg s)).card with hF
  let ch : Fin n → ℕ := fun v => if v = s then q * n + 1 - F else 1
  have hch : ∀ v, v ≠ s → ch v = 1 := fun v hv => if_neg hv
  set w : (Fin n → Fin q) → ℂ := fun x => ∏ v, ω ^ (ch v * (x v).val) with hwdef
  have hZ := Zlem s hq ω hω ch hch
  have hnbid : nb (fun v : Fin n => v.val) = n := by
    unfold nb
    rw [card_image_of_injective _ Fin.val_injective, card_univ, Fintype.card_fin]
  have hZ0 : ∀ E : Finset (Fin n × Fin n), E.card < n - B → T w (fun v => v.val) E = 0 :=
    fun E hE => hZ E _ (by rw [hnbid]; omega)
  refine ⟨fun x => φ (w x), fun E hE => by rw [T_comp, hZ0 E hE, map_zero], ?_⟩
  have hY : ∀ k, k ≤ n → ∀ d : Fin n → ℕ,
      (univ.filter (fun uv : Fin n × Fin n => link d uv.1 uv.2)).card < n - B → Mk w d k = 0 := by
    intro k
    induction k with
    | zero => intro _ d hd; rw [Mk_zero, T_link]; exact hZ0 _ hd
    | succ k ih =>
      intro hk d hd
      by_cases h : ∃ p, link d p ⟨k, by omega⟩
      · obtain ⟨p, hp⟩ := h
        have hsub : (univ.filter (fun uv : Fin n × Fin n => link (cut d ⟨k, by omega⟩) uv.1 uv.2)).card
            ≤ (univ.filter (fun uv : Fin n × Fin n => link d uv.1 uv.2)).card := by
          apply card_le_card
          intro uv huv
          rw [mem_filter] at huv ⊢
          exact ⟨mem_univ _, ((link_cut d _ _ _).mp huv.2).1⟩
        rw [Mk_succ_link w d k ⟨k, by omega⟩ rfl p hp, ih (by omega) _ (by omega),
          ih (by omega) d hd, sub_self]
      · rw [Mk_succ_nolink w d k ⟨k, by omega⟩ rfl (fun p hp => h ⟨p, hp⟩), ih (by omega) d hd]
  have hlinks : (univ.filter (fun uv : Fin n × Fin n => link cg uv.1 uv.2)).card = n - B := by
    rw [card_links, nb_cg hn hq0]
  have hS : ∀ k, k ≤ n → Mk w cg k = (-1 : ℂ) ^
      (univ.filter (fun v : Fin n => v.val < k ∧ ∃ p, link cg p v)).card * Mk w cg 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (univ.filter (fun v : Fin n => v.val < 0 ∧ ∃ p, link cg p v)) = ∅ := by
        ext v; simp
      rw [this, card_empty, pow_zero, one_mul]
    | succ k ih =>
      intro hk
      set kv : Fin n := ⟨k, by omega⟩ with hkv
      by_cases h : ∃ p, link cg p kv
      · obtain ⟨p, hp⟩ := h
        have hlt : (univ.filter (fun uv : Fin n × Fin n => link (cut cg kv) uv.1 uv.2)).card
            < n - B := by
          rw [← hlinks]
          apply card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(p, kv), mem_filter.mpr ⟨mem_univ _, hp⟩, ?_⟩
            intro h'
            exact ((link_cut cg kv p kv).mp (mem_filter.mp h').2).2 rfl
          · intro uv huv
            rw [mem_filter] at huv ⊢
            exact ⟨mem_univ _, ((link_cut cg kv _ _).mp huv.2).1⟩
        have hfe : univ.filter (fun v : Fin n => v.val < k + 1 ∧ ∃ p, link cg p v) =
            insert kv (univ.filter (fun v : Fin n => v.val < k ∧ ∃ p, link cg p v)) := by
          ext v
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            rcases Nat.lt_or_ge v.val k with h3 | h3
            · exact Or.inr ⟨h3, h2⟩
            · left; exact Fin.ext (by rw [hkv]; simp only; omega)
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨by rw [hkv]; simp only; omega, p, hp⟩
            · exact ⟨by omega, h2⟩
        have hnm : kv ∉ univ.filter (fun v : Fin n => v.val < k ∧ ∃ p, link cg p v) := by
          rw [mem_filter]; rintro ⟨-, h1, -⟩; rw [hkv] at h1; simp only at h1; omega
        rw [Mk_succ_link w cg k kv rfl p hp, hY k (by omega) _ hlt, ih (by omega), hfe,
          card_insert_of_notMem hnm, pow_succ]
        ring
      · have hfe : univ.filter (fun v : Fin n => v.val < k + 1 ∧ ∃ p, link cg p v) =
            univ.filter (fun v : Fin n => v.val < k ∧ ∃ p, link cg p v) := by
          apply filter_congr
          intro v _
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            rcases Nat.lt_or_ge v.val k with h3 | h3
            · exact h3
            · exfalso
              obtain ⟨p, hp⟩ := h2
              have : v = kv := Fin.ext (by rw [hkv]; simp only; omega)
              rw [this] at hp
              exact h ⟨p, hp⟩
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [Mk_succ_nolink w cg k kv rfl (fun p hp => h ⟨p, hp⟩), ih (by omega), hfe]
  have hfin : (univ.filter (fun v : Fin n => v.val < n ∧ ∃ p, link cg p v)).card = n - B := by
    rw [← hlinks]
    symm
    apply Finset.card_bij (fun uv _ => uv.2)
    · intro uv huv
      rw [mem_filter] at huv ⊢
      exact ⟨mem_univ _, uv.2.isLt, uv.1, huv.2⟩
    · intro a ha b hb hab
      rw [mem_filter] at ha hb
      have hb' : link cg b.1 a.2 := by rw [hab]; exact hb.2
      exact Prod.ext (link_unique cg a.1 b.1 a.2 ha.2 hb') hab
    · intro v hv
      rw [mem_filter] at hv
      obtain ⟨-, -, p, hp⟩ := hv
      exact ⟨(p, v), mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  have hsmall := small_cg (n := n) hq0
  have hsmem : s ∈ univ.filter (fun v => cg v = cg s) := by simp
  have hF1 : 1 ≤ F := card_pos.mpr ⟨s, hsmem⟩
  have hFq : F ≤ q := hsmall s
  have hqn : q ≤ q * n := Nat.le_mul_of_pos_right q hn
  have hw1 : ∀ x, mono cg x → w x = 1 := by
    intro x hx
    simp only [hwdef]
    rw [← Finset.prod_fiberwise_of_maps_to (g := cg) (t := univ.image cg)
      (fun v _ => mem_image_of_mem cg (mem_univ v))]
    apply prod_eq_one
    intro k hk
    obtain ⟨v0, -, rfl⟩ := mem_image.mp hk
    have hterm : ∀ v ∈ univ.filter (fun v => cg v = cg v0),
        ω ^ (ch v * (x v).val) = (ω ^ (x v0).val) ^ ch v := by
      intro v hv
      rw [hx v v0 (mem_filter.mp hv).2, ← pow_mul, mul_comm]
    rw [prod_congr rfl hterm, prod_pow_eq_pow_sum]
    have hdvd : q ∣ ∑ v ∈ univ.filter (fun v => cg v = cg v0), ch v := by
      by_cases hk0 : cg v0 = cg s
      · have hfib : univ.filter (fun v => cg v = cg v0) = univ.filter (fun v => cg v = cg s) := by
          rw [hk0]
        rw [hfib, ← add_sum_erase _ _ hsmem]
        have hrest : ∑ v ∈ (univ.filter (fun v => cg v = cg s)).erase s, ch v =
            ∑ v ∈ (univ.filter (fun v => cg v = cg s)).erase s, 1 :=
          sum_congr rfl (fun v hv => hch v (ne_of_mem_erase hv))
        rw [hrest, sum_const, card_erase_of_mem hsmem, smul_eq_mul, mul_one]
        have hchs : ch s = q * n + 1 - F := if_pos rfl
        rw [hchs, ← hF]
        refine ⟨n, ?_⟩
        generalize q * n = Q at hqn ⊢
        omega
      · have hlt : cg v0 < cg s := by
          apply lt_of_le_of_ne _ hk0
          exact Nat.div_le_div_right (show v0.val ≤ n - 1 by omega)
        have hfull := fib_full (n := n) hq0 (cg v0) (by
          have h1 : (cg v0 + 1) * q ≤ cg s * q := Nat.mul_le_mul_right q hlt
          have h2 : cg s * q ≤ n - 1 := Nat.div_mul_le_self (n - 1) q
          omega)
        have hall : ∑ v ∈ univ.filter (fun v => cg v = cg v0), ch v =
            ∑ v ∈ univ.filter (fun v => cg v = cg v0), 1 := by
          apply sum_congr rfl
          intro v hv
          apply hch
          intro hvs
          rw [hvs] at hv
          exact hk0 (mem_filter.mp hv).2.symm
        rw [hall, sum_const, smul_eq_mul, mul_one]
        rw [show univ.filter (fun v => cg v = cg v0) = univ.filter (fun v : Fin n => v.val / q = cg v0)
          from rfl, hfull]
    obtain ⟨m, hm⟩ := hdvd
    have hq1 : (ω ^ (x v0).val) ^ q = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    rw [hm, pow_mul, hq1, one_pow]
  have hTq : T w cg ∅ = (q : ℂ) ^ B := by
    unfold T
    have : ∀ x, (if mono cg x ∧ ∀ e ∈ (∅ : Finset (Fin n × Fin n)), x e.1 ≠ x e.2 then w x else 0)
        = if mono cg x then (1 : ℂ) else 0 := by
      intro x
      by_cases h : mono cg x
      · rw [if_pos ⟨h, fun e he => absurd he (Finset.notMem_empty e)⟩, if_pos h, hw1 x h]
      · rw [if_neg (fun h' => h h'.1), if_neg h]
    rw [sum_congr rfl (fun x _ => this x), Finset.sum_boole, count_mono, nb_cg hn hq0]
    push_cast
    rfl
  have hM0 : Mk w cg 0 = (-1 : ℂ) ^ (n - B) * (q : ℂ) ^ B := by
    have h1 := hS n le_rfl
    rw [hfin, Mk_n, hTq] at h1
    rw [h1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hsum : (∑ x, if (∀ u v, link cg u v → x u ≠ x v) then φ (w x) else 0) =
      φ (∑ x, if (∀ u v, link cg u v → x u ≠ x v) then w x else 0) := by
    rw [map_sum]
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp
  show (∑ x, if (∀ u v, link cg u v → x u ≠ x v) then φ (w x) else 0) = _
  rw [hsum, ← Mk_zero, hM0]
  have : ((-1 : ℂ) ^ (n - B) * (q : ℂ) ^ B) = algebraMap ℚ ℂ ((-1 : ℚ) ^ (n - B) * (q : ℚ) ^ B) := by
    simp
  rw [this, hφr]

end part2

end PEqualNP.Outside.L_lib_3238_aux

set_option maxHeartbeats 1000000 in
open PEqualNP.Outside.L_lib_3238_aux Finset in
theorem PEqualNP.Outside.L_lib_3238 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 0 < n → 2 ≤ q →
  let V := Fin n
  let W := V → Fin q
  let blocks := (n+q-1)/q
  let budget := n-blocks
  let edges := fun (G : SimpleGraph V) =>
    ((Finset.univ : Finset (V × V)).filter
      (fun uv => uv.1.val < uv.2.val ∧ G.Adj uv.1 uv.2)).card
  let score := fun (f : W → ℚ) (G : SimpleGraph V) =>
    ((Finset.univ : Finset W).filter (fun x => ∀ u v, G.Adj u v → x u ≠ x v)).sum f
  let paths := fun (G : SimpleGraph V) =>
    ∃ parts : List (List V), parts.flatten.Nodup ∧
      (∀ u : V, u ∈ parts.flatten) ∧ (∀ p ∈ parts, p.length ≤ q) ∧
      ∀ u v, G.Adj u v ↔ ∃ p ∈ parts,
        (u,v) ∈ p.zip p.tail ∨ (v,u) ∈ p.zip p.tail
  (∀ e : Nat, (∀ f : W → ℚ,
    (∀ G : SimpleGraph V, paths G → edges G ≤ e → score f G = 0) →
      ∀ G : SimpleGraph V, score f G = 0) ↔ budget ≤ e) ∧
  ∃ f : W → ℚ, (∀ G : SimpleGraph V, edges G < budget → score f G = 0) ∧
    ∃ P : SimpleGraph V, paths P ∧ edges P = budget ∧
      score f P = (-1 : ℚ)^budget * (q : ℚ)^blocks := by
  intro n q hn hq V W blocks budget edges score paths
  have hq0 : 0 < q := by omega
  obtain ⟨f2, hf2E, hf2P⟩ := part2 (n := n) (q := q) hn hq
  classical
  have hscore : ∀ (g : W → ℚ) (G : SimpleGraph V), score g G = T g (fun v => v.val)
      ((Finset.univ : Finset (V × V)).filter (fun uv => uv.1.val < uv.2.val ∧ G.Adj uv.1 uv.2)) :=
    fun g G => score_glue g G _ _ _ (fun x => Iff.rfl) _
      (fun uv => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
  have hedge : ∀ G : SimpleGraph V, edges G = ((Finset.univ : Finset (V × V)).filter
      (fun uv => uv.1.val < uv.2.val ∧ G.Adj uv.1 uv.2)).card :=
    fun G => filter_card_inst _ _ _
  have hGe : ∀ c : Fin n → ℕ, edges (SimpleGraph.fromRel (link c)) = n - nb c :=
    fun c => edges_Gamma c _ _ (fun uv => Iff.rfl)
  have hPpaths : paths (SimpleGraph.fromRel (link (fun v : Fin n => v.val / q))) :=
    paths_Gamma _ (small_cg hq0)
  have hPedges : edges (SimpleGraph.fromRel (link (fun v : Fin n => v.val / q))) = budget := by
    rw [hGe, nb_cg hn hq0]
  have hpart2 : (∀ G : SimpleGraph V, edges G < budget → score f2 G = 0) ∧
      ∃ P : SimpleGraph V, paths P ∧ edges P = budget ∧
        score f2 P = (-1 : ℚ)^budget * (q : ℚ)^blocks := by
    refine ⟨fun G hG => ?_, SimpleGraph.fromRel (link (fun v : Fin n => v.val / q)), hPpaths,
      hPedges, (score_Gamma_glue f2 _ _ _ _ (fun x => Iff.rfl)).trans hf2P⟩
    rw [hscore]
    exact hf2E _ (by rw [← hedge]; exact hG)
  refine ⟨fun e => ⟨fun H => ?_, fun he f hf G => ?_⟩, f2, hpart2⟩
  · by_contra hlt
    have hlt' : e < budget := not_le.mp hlt
    have h := H f2 (fun G _ hG => hpart2.1 G (lt_of_le_of_lt hG hlt'))
      (SimpleGraph.fromRel (link (fun v : Fin n => v.val / q)))
    have h' := (score_Gamma_glue f2 _ _ _ _ (fun x => Iff.rfl)).symm.trans h
    rw [hf2P] at h'
    have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hqne) h'
  · rw [hscore]
    refine T_all f (core f (base f ?_)) _ _
    intro c hc
    have he' : n - (n + q - 1) / q ≤ e := he
    have hnb := nb_ge c hq0 hc
    have h := hf (SimpleGraph.fromRel (link c)) (paths_Gamma c hc) (by rw [hGe]; omega)
    exact (score_Gamma_glue f c _ _ _ (fun x => Iff.rfl)).symm.trans h
