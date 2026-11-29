import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_697

open Finset Classical

theorem carry_bound (n : ℕ) : ∀ (s : Multiset ℕ), s.card = n → ∀ t : ℕ,
    2 ^ t ∣ (s.map (fun b => 2 ^ b)).sum → ∀ a ∈ s, t ≤ a + n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs t hdvd a ha
  obtain ⟨m, hm, hmin⟩ := s.toFinset.exists_min_image id ⟨a, Multiset.mem_toFinset.mpr ha⟩
  rw [Multiset.mem_toFinset] at hm
  simp only [id, Multiset.mem_toFinset] at hmin
  have hma := hmin a ha
  have hn : 1 ≤ n := by rw [← hs]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha⟩
  suffices t ≤ m + n - 1 by omega
  by_cases htm : t ≤ m
  · omega
  push Not at htm
  have hsplit := Multiset.filter_add_not (fun x => x = m) s
  rw [Multiset.filter_eq' s m] at hsplit
  have hrest : 2 ^ (m+1) ∣ ((s.filter (fun x => ¬ x = m)).map (fun b => 2 ^ b)).sum := by
    apply Multiset.dvd_sum
    intro y hy
    rw [Multiset.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [Multiset.mem_filter] at hx
    have : m < x := lt_of_le_of_ne (hmin x hx.1) (Ne.symm hx.2)
    exact pow_dvd_pow 2 this
  have htot : 2 ^ (m+1) ∣ (s.map (fun b => 2 ^ b)).sum := (pow_dvd_pow 2 htm).trans hdvd
  rw [← hsplit, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
    Multiset.sum_replicate, smul_eq_mul] at htot
  have hc : 2 ^ (m+1) ∣ Multiset.count m s * 2 ^ m := (Nat.dvd_add_left hrest).mp htot
  rw [pow_succ, mul_comm (2^m) 2] at hc
  have hc2 : 2 ∣ Multiset.count m s := Nat.dvd_of_mul_dvd_mul_right (by positivity) hc
  have hc1 : 1 ≤ Multiset.count m s := Multiset.one_le_count_iff_mem.mpr hm
  have hc2' : 2 ≤ Multiset.count m s := by obtain ⟨k, hk⟩ := hc2; omega
  have hm' : m ∈ s.erase m := by
    rw [← Multiset.one_le_count_iff_mem, Multiset.count_erase_self]; omega
  have hs_eq : s = m ::ₘ m ::ₘ ((s.erase m).erase m) := by
    rw [Multiset.cons_erase hm', Multiset.cons_erase hm]
  have hcard' : ((m+1) ::ₘ ((s.erase m).erase m)).card = n - 1 := by
    have := congrArg Multiset.card hs_eq
    simp only [Multiset.card_cons] at this ⊢; omega
  have hsum' : (((m+1) ::ₘ ((s.erase m).erase m)).map (fun b => 2^b)).sum
      = (s.map (fun b => 2^b)).sum := by
    conv_rhs => rw [hs_eq]
    simp only [Multiset.map_cons, Multiset.sum_cons, pow_succ]; ring
  have := ih (n-1) (by omega) _ hcard' t (hsum' ▸ hdvd) (m+1) (Multiset.mem_cons_self _ _)
  omega

theorem prod_eq {ι : Type*} [Fintype ι] (ch : ι → ℕ) (h : ι → ℕ) (hch : ∀ t, ch t ≤ 2)
    (h0 : ∀ t, ch t = 0 → h t = 0) :
    (∏ t, ch t ^ h t) * 2 ^ (∑ t ∈ univ.filter (fun u => ch u = 1), h t) = 2 ^ (∑ t, h t) := by
  have e1 : ∀ t, ch t ^ h t = 2 ^ (if ch t = 2 then h t else 0) := by
    intro t
    obtain hc | hc | hc : ch t = 0 ∨ ch t = 1 ∨ ch t = 2 := by have := hch t; omega
    · simp [hc, h0 t hc]
    · simp [hc]
    · simp [hc]
  rw [Finset.prod_congr rfl (fun t _ => e1 t), Finset.prod_pow_eq_pow_sum, Finset.sum_filter,
    ← pow_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  obtain hc | hc | hc : ch t = 0 ∨ ch t = 1 ∨ ch t = 2 := by have := hch t; omega
  · simp [hc, h0 t hc]
  · simp [hc]
  · simp [hc]

def fib {α ι : Type*} [Fintype ι] (ok : α → Prop) [DecidablePred ok] (ch : ι → α → ℕ)
    (h : ι → ℕ) (w : α) : ℕ :=
  if ok w then ∏ t, ch t w ^ h t else 0

theorem live_iff {α ι : Type*} [Fintype ι] (ok : α → Prop) [DecidablePred ok]
    (ch : ι → α → ℕ) (h : ι → ℕ) (w : α) :
    0 < fib ok ch h w ↔ ok w ∧ ∀ t, ch t w = 0 → h t = 0 := by
  unfold fib
  split_ifs with hok
  · simp only [Nat.pos_iff_ne_zero, Finset.prod_ne_zero_iff, mem_univ, true_implies,
      ne_eq, pow_eq_zero_iff', not_and, not_not, hok, true_and]
  · simp [hok]

theorem live_depth_bound {α ι : Type*} [Fintype α] [Fintype ι] (c d : ℕ) (ok : α → Prop) [DecidablePred ok]
    (ch : ι → α → ℕ) (hch : ∀ t w, ch t w ≤ 2) (h : ι → ℕ)
    (hdiv : 2 ^ (c + ∑ t, h t) ∣ (∑ w, fib ok ch h w) * 2 ^ d) :
    ∀ w, 0 < fib ok ch h w →
      c + ∑ t ∈ univ.filter (fun u => ch u w = 1), h t
        ≤ d + (univ.filter (fun w => 0 < fib ok ch h w)).card - 1 := by
  intro w0 hw0
  set S := univ.filter (fun w => 0 < fib ok ch h w) with hS
  set W := c + ∑ t, h t with hW
  let e : α → ℕ := fun w => c + ∑ t ∈ univ.filter (fun u => ch u w = 1), h t
  have he_le : ∀ w, e w ≤ W := by
    intro w
    have : ∑ t ∈ univ.filter (fun u => ch u w = 1), h t ≤ ∑ t, h t :=
      Finset.sum_le_sum_of_subset (filter_subset _ _)
    simp only [e, hW]; omega
  have hfib : ∀ w ∈ S, fib ok ch h w = 2 ^ (W - e w) := by
    intro w hw
    rw [hS, mem_filter, live_iff] at hw
    have hp := prod_eq (fun t => ch t w) h (fun t => hch t w) hw.2.2
    have hfw : fib ok ch h w = ∏ t, ch t w ^ h t := by simp [fib, hw.2.1]
    apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (e w))
    rw [← pow_add, Nat.sub_add_cancel (he_le w), hfw, hW]
    simp only [e, pow_add]
    rw [← hp]; ring
  have hsum : (∑ w, fib ok ch h w) * 2 ^ d = ∑ w ∈ S, 2 ^ (W - e w + d) := by
    rw [Finset.sum_mul, ← Finset.sum_filter_of_ne (p := fun w => 0 < fib ok ch h w)
      (fun x _ hx => Nat.pos_of_ne_zero (left_ne_zero_of_mul hx))]
    apply Finset.sum_congr rfl
    intro w hw
    rw [hfib w hw, pow_add]
  rw [hsum, Finset.sum_eq_multiset_sum] at hdiv
  have hdiv' : 2 ^ W ∣ ((S.val.map (fun w => W - e w + d)).map (fun b => 2 ^ b)).sum := by
    rw [Multiset.map_map]; exact hdiv
  have hw0S : w0 ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, hw0⟩
  have hk := carry_bound S.card (S.val.map (fun w => W - e w + d)) (by simp) W hdiv'
    (W - e w0 + d) (Multiset.mem_map_of_mem _ hw0S)
  have h1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨w0, hw0S⟩
  have := he_le w0
  show e w0 ≤ d + S.card - 1
  omega

theorem crop_fiber {α ι : Type*} [Fintype α] [Fintype ι] (c d : ℕ) (ok : α → Prop) [DecidablePred ok]
    (ch : ι → α → ℕ) (hch : ∀ t w, ch t w ≤ 2) (hcard : Fintype.card α ≤ 2 ^ c) (h : ι → ℕ)
    (hdiv : 2 ^ (c + ∑ t, h t) ∣ (∑ w, fib ok ch h w) * 2 ^ d) :
    ∀ w, fib ok ch (fun t => min (h t) (d + 2 ^ c)) w * 2 ^ (c + ∑ t, h t)
      = fib ok ch h w * 2 ^ (c + ∑ t, min (h t) (d + 2 ^ c)) := by
  intro w
  have hB : 1 ≤ d + 2 ^ c := by have := Nat.one_le_two_pow (n := c); omega
  by_cases hok : ok w
  swap
  · simp [fib, hok]
  by_cases hz : ∃ t, ch t w = 0 ∧ h t ≠ 0
  · obtain ⟨t, ht0, hth⟩ := hz
    have e1 : fib ok ch h w = 0 := by
      simp only [fib, hok, ite_true]
      exact Finset.prod_eq_zero (mem_univ t) (by rw [ht0]; exact zero_pow hth)
    have e2 : fib ok ch (fun t => min (h t) (d + 2 ^ c)) w = 0 := by
      simp only [fib, hok, ite_true]
      exact Finset.prod_eq_zero (mem_univ t) (by rw [ht0]; exact zero_pow (by omega))
    rw [e1, e2]; simp
  push Not at hz
  have hlive : 0 < fib ok ch h w := (live_iff ok ch h w).mpr ⟨hok, hz⟩
  have h1 := live_depth_bound c d ok ch hch h hdiv w hlive
  have hL : (univ.filter (fun w => 0 < fib ok ch h w)).card ≤ 2 ^ c :=
    (Finset.card_le_univ _).trans hcard
  have hsmall : ∀ t ∈ univ.filter (fun u => ch u w = 1), min (h t) (d + 2 ^ c) = h t := by
    intro t ht
    have : h t ≤ ∑ t ∈ univ.filter (fun u => ch u w = 1), h t :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht
    omega
  have hS1 : ∑ t ∈ univ.filter (fun u => ch u w = 1), min (h t) (d + 2 ^ c)
      = ∑ t ∈ univ.filter (fun u => ch u w = 1), h t := Finset.sum_congr rfl hsmall
  have hz' : ∀ t, ch t w = 0 → min (h t) (d + 2 ^ c) = 0 := by
    intro t ht; rw [hz t ht]; simp
  have ph := prod_eq (fun t => ch t w) h (fun t => hch t w) hz
  have pc := prod_eq (fun t => ch t w) (fun t => min (h t) (d + 2 ^ c)) (fun t => hch t w) hz'
  rw [hS1] at pc
  simp only [fib, hok, ite_true]
  apply Nat.eq_of_mul_eq_mul_right
    (pow_pos two_pos (∑ t ∈ univ.filter (fun u => ch u w = 1), h t))
  calc (∏ t, ch t w ^ min (h t) (d + 2 ^ c)) * 2 ^ (c + ∑ t, h t)
        * 2 ^ (∑ t ∈ univ.filter (fun u => ch u w = 1), h t)
      = ((∏ t, ch t w ^ min (h t) (d + 2 ^ c))
          * 2 ^ (∑ t ∈ univ.filter (fun u => ch u w = 1), h t)) * 2 ^ (c + ∑ t, h t) := by ring
    _ = 2 ^ (∑ t, min (h t) (d + 2 ^ c)) * 2 ^ (c + ∑ t, h t) := by rw [pc]
    _ = 2 ^ (∑ t, h t) * 2 ^ (c + ∑ t, min (h t) (d + 2 ^ c)) := by ring
    _ = ((∏ t, ch t w ^ h t) * 2 ^ (∑ t ∈ univ.filter (fun u => ch u w = 1), h t))
          * 2 ^ (c + ∑ t, min (h t) (d + 2 ^ c)) := by rw [ph]
    _ = _ := by ring

abbrev ClV (V : Type) := (V × Bool) × (V × Bool)

noncomputable def satV {V : Type} (A : Finset (ClV V)) (x : V → Bool) : Prop :=
  ∀ c ∈ A, x c.1.1 ≠ c.1.2 ∨ x c.2.1 ≠ c.2.2

abbrev Ty (k : ℕ) := Finset ((Fin k × Bool) × Bool)

noncomputable def allow {k : ℕ} (T : Ty k) (σ : Fin k → Bool) : Finset Bool :=
  univ.filter (fun b => ∀ p ∈ T, p.2 = b → σ p.1.1 ≠ p.1.2)

noncomputable def pcOf {V : Type} {k : ℕ} (ι : Fin k → V) (A : Finset (ClV V)) : Finset (ClV (Fin k)) :=
  univ.filter (fun c => ((ι c.1.1, c.1.2), (ι c.2.1, c.2.2)) ∈ A)

noncomputable def typOf {V : Type} {k : ℕ} (ι : Fin k → V) (A : Finset (ClV V)) (y : V) : Ty k :=
  univ.filter (fun p => ((ι p.1.1, p.1.2), (y, p.2)) ∈ A ∨ ((y, p.2), (ι p.1.1, p.1.2)) ∈ A)

theorem fiber_eq {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (ι : Fin k → V) (hι : Function.Injective ι)
    (A : Finset (ClV V))
    (hcov : ∀ c ∈ A, (c.1.1 = c.2.1 ∧ c.1.2 ≠ c.2.2) ∨ c.1.1 ∈ Set.range ι ∨
      c.2.1 ∈ Set.range ι)
    (σ : Fin k → Bool) (x : V → Bool) :
    (satV A x ∧ x ∘ ι = σ) ↔ (satV (pcOf ι A) σ ∧
      ∀ v, x v ∈ (if h : v ∈ Set.range ι then ({σ (Classical.choose h)} : Finset Bool)
        else allow (typOf ι A v) σ)) := by
  constructor
  · rintro ⟨hs, rfl⟩
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [pcOf, mem_filter, mem_univ, true_and] at hc
      exact hs _ hc
    · intro v
      split_ifs with hv
      · rw [mem_singleton, Function.comp_apply, Classical.choose_spec hv]
      · simp only [allow, mem_filter, mem_univ, true_and]
        intro p hp hpv
        simp only [typOf, mem_filter, mem_univ, true_and] at hp
        rcases hp with hp | hp
        · rcases hs _ hp with h | h
          · exact h
          · exact absurd hpv.symm h
        · rcases hs _ hp with h | h
          · exact absurd hpv.symm h
          · exact h
  · rintro ⟨hp, hx⟩
    have hxι : x ∘ ι = σ := by
      funext u
      have h0 : ι u ∈ Set.range ι := ⟨u, rfl⟩
      have := hx (ι u)
      rw [dite_eq_left h0, mem_singleton] at this
      rw [Function.comp_apply, this, hι (Classical.choose_spec h0)]
    refine ⟨?_, hxι⟩
    intro c hc
    have hxu : ∀ u, x (ι u) = σ u := fun u => congrFun hxι u
    by_cases h1 : c.1.1 ∈ Set.range ι <;> by_cases h2 : c.2.1 ∈ Set.range ι
    · obtain ⟨u, hu⟩ := h1
      obtain ⟨w, hw⟩ := h2
      have hm : ((u, c.1.2), (w, c.2.2)) ∈ pcOf ι A := by
        simp only [pcOf, mem_filter, mem_univ, true_and, hu, hw]
        exact hc
      have := hp _ hm
      rw [← hu, ← hw, hxu, hxu]
      exact this
    · obtain ⟨u, hu⟩ := h1
      have hm : ((u, c.1.2), c.2.2) ∈ typOf ι A c.2.1 := by
        simp only [typOf, mem_filter, mem_univ, true_and, hu]
        left
        exact hc
      have hal := hx c.2.1
      rw [dite_eq_right h2] at hal
      simp only [allow, mem_filter, mem_univ, true_and] at hal
      by_cases hx2 : x c.2.1 = c.2.2
      · left
        have := hal _ hm hx2.symm
        rw [← hu, hxu]
        exact this
      · right
        exact hx2
    · obtain ⟨w, hw⟩ := h2
      have hm : ((w, c.2.2), c.1.2) ∈ typOf ι A c.1.1 := by
        simp only [typOf, mem_filter, mem_univ, true_and, hw]
        right
        exact hc
      have hal := hx c.1.1
      rw [dite_eq_right h1] at hal
      simp only [allow, mem_filter, mem_univ, true_and] at hal
      by_cases hx1 : x c.1.1 = c.1.2
      · right
        have := hal _ hm hx1.symm
        rw [← hw, hxu]
        exact this
      · left
        exact hx1
    · rcases hcov c hc with ⟨he, hne⟩ | h | h
      · by_contra hh
        simp only [not_or, not_not] at hh
        apply hne
        rw [← hh.1, ← hh.2, he]
      · exact absurd h h1
      · exact absurd h h2

theorem core {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (ι : Fin k → V) (hι : Function.Injective ι)
    (A : Finset (ClV V))
    (hcov : ∀ c ∈ A, (c.1.1 = c.2.1 ∧ c.1.2 ≠ c.2.2) ∨ c.1.1 ∈ Set.range ι ∨
      c.2.1 ∈ Set.range ι) :
    (univ.filter (satV A)).card = ∑ σ : Fin k → Bool, if satV (pcOf ι A) σ then
      ∏ y ∈ univ.filter (fun y => y ∉ Set.range ι), (allow (typOf ι A y) σ).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun x => x ∘ ι) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro σ _
  have hfib : (univ.filter (satV A)).filter (fun x => x ∘ ι = σ) =
      if satV (pcOf ι A) σ then Fintype.piFinset (fun v => if h : v ∈ Set.range ι then
        ({σ (Classical.choose h)} : Finset Bool) else allow (typOf ι A v) σ) else ∅ := by
    ext x
    rw [mem_filter, mem_filter]
    have := fiber_eq ι hι A hcov σ x
    split_ifs with hP
    · rw [Fintype.mem_piFinset]
      simp only [mem_univ, true_and]
      rw [this]
      simp only [hP, true_and]
    · simp only [mem_univ, true_and]
      rw [this]
      simp [hP]
  rw [hfib]
  split_ifs with hP
  · rw [Fintype.card_piFinset, ← prod_filter_mul_prod_filter_not univ (fun v => v ∈ Set.range ι)]
    rw [prod_eq_one (fun v hv => by simp only [mem_filter] at hv; simp [hv.2]), one_mul]
    apply prod_congr rfl
    intro v hv
    simp only [mem_filter] at hv
    simp [hv.2]
  · simp

theorem group_prod {V : Type} {k : ℕ} {M : Type} [CommMonoid M] (Y : Finset V) (typ : V → Ty k)
    (f : Ty k → M) :
    ∏ y ∈ Y, f (typ y) = ∏ T, f T ^ (Y.filter (fun y => typ y = T)).card := by
  rw [← prod_fiberwise Y typ (fun y => f (typ y))]
  apply prod_congr rfl
  intro T _
  rw [prod_congr rfl (g := fun _ => f T) (fun y hy => by rw [(mem_filter.1 hy).2]), prod_const]

def choices {k : ℕ} (T : Ty k) (w : Fin k → Bool) : ℕ :=
  (univ.filter (fun b : Bool => ∀ e ∈ T, w e.1.1 ≠ e.1.2 ∨ b ≠ e.2)).card

theorem allow_count {k : ℕ} (T : Ty k) (w : Fin k → Bool) : (allow T w).card = choices T w := by
  unfold allow choices
  congr 1
  ext b
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h p hp
    by_cases he : b = p.2
    · exact Or.inl (h p hp he.symm)
    · exact Or.inr he
  · intro h p hp he
    exact (h p hp).resolve_right (fun nh => nh he.symm)

abbrev width {k : ℕ} (h : Ty k → ℕ) := k + ∑ t, h t

noncomputable def score {k : ℕ} (D : Finset (ClV (Fin k))) (h : Ty k → ℕ) :=
  ∑ w, fib (satV D) choices h w

theorem count_profile {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
    (ι : Fin k → V) (hι : Function.Injective ι) (A : Finset (ClV V))
    (hcov : ∀ c ∈ A, (c.1.1 = c.2.1 ∧ c.1.2 ≠ c.2.2) ∨ c.1.1 ∈ Set.range ι ∨
      c.2.1 ∈ Set.range ι) :
    ∃ (D : Finset (ClV (Fin k))) (h : Ty k → ℕ),
      (univ.filter (satV A)).card = score D h ∧ Fintype.card V = width h := by
  let Y := univ.filter (fun y => y ∉ Set.range ι)
  refine ⟨pcOf ι A, fun T => (Y.filter (fun y => typOf ι A y = T)).card, ?_, ?_⟩
  · rw [core ι hι A hcov]
    apply sum_congr rfl
    intro w _
    simp only [fib]
    split_ifs
    · simp_rw [allow_count]
      exact group_prod Y (typOf ι A) (fun T => choices T w)
    · rfl
  · unfold width
    rw [← card_eq_sum_card_fiberwise (f := typOf ι A) (fun _ _ => mem_univ _)]
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (fun y => y ∈ Set.range ι)]
    congr 1
    have : univ.filter (fun y => y ∈ Set.range ι) = univ.image ι := by
      ext y
      simp
    rw [this, card_image_of_injective _ hι, card_univ, Fintype.card_fin]

abbrev Cl (n : ℕ) := ClV (Fin n)

noncomputable def taut {n : ℕ} (c : Cl n) : Prop := c.1.1 = c.2.1 ∧ c.1.2 ≠ c.2.2

noncomputable def cover {n : ℕ} (A : Finset (Cl n)) (C : Finset (Fin n)) : Prop :=
  ∀ c ∈ A, taut c ∨ c.1.1 ∈ C ∨ c.2.1 ∈ C

noncomputable def dj {n : ℕ} (a b : Cl n) : Prop :=
  b.1.1 ≠ a.1.1 ∧ b.1.1 ≠ a.2.1 ∧ b.2.1 ≠ a.1.1 ∧ b.2.1 ≠ a.2.1

noncomputable def upd {n : ℕ} (c : Cl n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update (Function.update x c.1.1 c.1.2) c.2.1 c.2.2

theorem step {n : ℕ} (P : Finset (Cl n)) (c : Cl n) (hc : ¬ taut c)
    (hd : ∀ a ∈ P, dj a c) :
    4 * (univ.filter (satV (insert c P))).card ≤ 3 * (univ.filter (satV P)).card := by
  classical
  set s := univ.filter (satV P) with hs
  have hsplit := card_filter_add_card_filter_not
    (s := s) (fun x => x c.1.1 = c.1.2 ∧ x c.2.1 = c.2.2)
  have hins : univ.filter (satV (insert c P)) =
      s.filter (fun x => ¬ (x c.1.1 = c.1.2 ∧ x c.2.1 = c.2.2)) := by
    ext x
    simp only [hs, mem_filter, mem_univ, true_and, satV, mem_insert, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun ⟨e1, e2⟩ => by rcases h1 with h | h <;> contradiction⟩
    · rintro ⟨h2, h1⟩
      refine ⟨?_, h2⟩
      by_contra hh
      push Not at hh
      exact h1 hh
  have hinj : (s.filter (fun x => ¬ (x c.1.1 = c.1.2 ∧ x c.2.1 = c.2.2))).card ≤
      ((s.filter (fun x => x c.1.1 = c.1.2 ∧ x c.2.1 = c.2.2)) ×ˢ
        ((univ : Finset (Bool × Bool)).erase (c.1.2, c.2.2))).card := by
    apply card_le_card_of_injOn (fun x => (upd c x, (x c.1.1, x c.2.1)))
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq, hs, mem_filter, mem_univ, true_and] at hx
      simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, hs, mem_univ, true_and,
        mem_erase, ne_eq, and_true]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro a ha
        have h := hd a ha
        obtain ⟨d1, d2, d3, d4⟩ := h
        have e1 : upd c x a.1.1 = x a.1.1 := by
          unfold upd
          rw [Function.update_of_ne (Ne.symm d3), Function.update_of_ne (Ne.symm d1)]
        have e2 : upd c x a.2.1 = x a.2.1 := by
          unfold upd
          rw [Function.update_of_ne (Ne.symm d4), Function.update_of_ne (Ne.symm d2)]
        rw [e1, e2]
        exact hx.1 a ha
      · unfold upd
        by_cases h : c.1.1 = c.2.1
        · have : c.1.2 = c.2.2 := by
            by_contra hh; exact hc ⟨h, hh⟩
          rw [h, Function.update_self, this]
        · rw [Function.update_of_ne h, Function.update_self]
      · unfold upd
        rw [Function.update_self]
      · intro h
        apply hx.2
        exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext i
      by_cases hi1 : i = c.1.1
      · rw [hi1, h2]
      by_cases hi2 : i = c.2.1
      · rw [hi2, h3]
      have := congrFun h1 i
      unfold upd at this
      rwa [Function.update_of_ne hi2, Function.update_of_ne hi1,
        Function.update_of_ne hi2, Function.update_of_ne hi1] at this
  rw [card_product, card_erase_of_mem (mem_univ _), card_univ] at hinj
  simp only [Fintype.card_prod, Fintype.card_bool] at hinj
  rw [hins]
  omega

theorem pack_bound {n : ℕ} (P : Finset (Cl n)) (h1 : ∀ a ∈ P, ¬ taut a)
    (h2 : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → dj a b) :
    4 ^ P.card * (univ.filter (satV P)).card ≤ 3 ^ P.card * 2 ^ n := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [card_empty, pow_zero, one_mul]
    calc _ ≤ Fintype.card (Fin n → Bool) := card_le_univ _
      _ = 2 ^ n := by simp
  | insert c P hcP ih =>
    have ih' := ih (fun a ha => h1 a (mem_insert_of_mem ha))
      (fun a ha b hb hab => h2 a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
    have hs := step P c (h1 c (mem_insert_self c P))
      (fun a ha => h2 a (mem_insert_of_mem ha) c (mem_insert_self c P)
        (fun h => hcP (h ▸ ha)))
    rw [card_insert_of_notMem hcP, pow_succ, pow_succ]
    calc 4 ^ P.card * 4 * (univ.filter (satV (insert c P))).card
        = 4 ^ P.card * (4 * (univ.filter (satV (insert c P))).card) := by ring
      _ ≤ 4 ^ P.card * (3 * (univ.filter (satV P)).card) := Nat.mul_le_mul_left _ hs
      _ = 3 * (4 ^ P.card * (univ.filter (satV P)).card) := by ring
      _ ≤ 3 * (3 ^ P.card * 2 ^ n) := Nat.mul_le_mul_left _ ih'
      _ = 3 ^ P.card * 3 * 2 ^ n := by ring

theorem pow_ineq (a q : ℕ) : 2 ^ a * 3 ^ (3 * a + 3 + q) < 4 ^ (3 * a + 3 + q) := by
  have h1 : 2 ^ a * 27 ^ (a + 1) < 64 ^ (a + 1) := by
    induction a with
    | zero => norm_num
    | succ a ih =>
      calc 2 ^ (a + 1) * 27 ^ (a + 1 + 1) = 54 * (2 ^ a * 27 ^ (a + 1)) := by ring
        _ < 54 * 64 ^ (a + 1) := by omega
        _ ≤ 64 ^ (a + 1 + 1) := by rw [pow_succ 64 (a + 1)]; omega
  have h3 : 3 ^ q ≤ 4 ^ q := Nat.pow_le_pow_left (by norm_num) q
  have e1 : 3 ^ (3 * a + 3 + q) = 27 ^ (a + 1) * 3 ^ q := by
    rw [show 3 * a + 3 + q = 3 * (a + 1) + q by ring, pow_add, pow_mul]
    norm_num
  have e2 : 4 ^ (3 * a + 3 + q) = 64 ^ (a + 1) * 4 ^ q := by
    rw [show 3 * a + 3 + q = 3 * (a + 1) + q by ring, pow_add, pow_mul]
    norm_num
  calc 2 ^ a * 3 ^ (3 * a + 3 + q) = (2 ^ a * 27 ^ (a + 1)) * 3 ^ q := by rw [e1]; ring
    _ < 64 ^ (a + 1) * 3 ^ q := mul_lt_mul_of_pos_right h1 (by positivity)
    _ ≤ 64 ^ (a + 1) * 4 ^ q := Nat.mul_le_mul_left _ h3
    _ = _ := by rw [e2]

theorem cover_bound (a n : ℕ) (A : Finset (Cl n))
    (hA : 2 ^ n ≤ 2 ^ a * (univ.filter (satV A)).card) :
    ∃ C : Finset (Fin n), C.card ≤ 6 * a + 4 ∧ cover A C := by
  classical
  set Fam := A.powerset.filter (fun P => (∀ a ∈ P, ¬ taut a) ∧
    ∀ a ∈ P, ∀ b ∈ P, a ≠ b → dj a b) with hFam
  have hne : Fam.Nonempty := ⟨∅, by simp [hFam]⟩
  obtain ⟨P, hP, hmax⟩ := exists_max_image Fam card hne
  simp only [hFam, mem_filter, mem_powerset] at hP
  obtain ⟨hPA, hP1, hP2⟩ := hP
  set C := P.biUnion (fun a => ({a.1.1, a.2.1} : Finset (Fin n))) with hC
  have hPk : P.card ≤ 3 * a + 2 := by
    by_contra hh
    have hb := pack_bound P hP1 hP2
    have hmono : (univ.filter (satV A)).card ≤ (univ.filter (satV P)).card :=
      card_le_card (fun z hz => by
        simp only [mem_filter, mem_univ, true_and] at hz ⊢
        exact fun c hc => hz c (hPA hc))
    obtain ⟨q, hq⟩ : ∃ q, P.card = 3 * a + 3 + q := ⟨P.card - (3 * a + 3), by omega⟩
    have hpi := pow_ineq a q
    rw [← hq] at hpi
    have h1 : 4 ^ P.card * 2 ^ n ≤ 2 ^ a * 3 ^ P.card * 2 ^ n := by
      calc 4 ^ P.card * 2 ^ n ≤ 4 ^ P.card * (2 ^ a * (univ.filter (satV A)).card) :=
            Nat.mul_le_mul_left _ hA
        _ ≤ 4 ^ P.card * (2 ^ a * (univ.filter (satV P)).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
        _ = 2 ^ a * (4 ^ P.card * (univ.filter (satV P)).card) := by ring
        _ ≤ 2 ^ a * (3 ^ P.card * 2 ^ n) := Nat.mul_le_mul_left _ hb
        _ = 2 ^ a * 3 ^ P.card * 2 ^ n := by ring
    have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
    exact absurd h2 (not_le.2 hpi)
  refine ⟨C, ?_, ?_⟩
  · calc C.card ≤ ∑ a ∈ P, ({a.1.1, a.2.1} : Finset (Fin n)).card := card_biUnion_le
      _ ≤ ∑ a ∈ P, 2 := sum_le_sum (fun a _ => card_le_two)
      _ = 2 * P.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 6 * a + 4 := by omega
  · intro cl hcl
    by_cases ht : taut cl
    · exact Or.inl ht
    right
    by_contra hh
    simp only [not_or] at hh
    obtain ⟨h1, h2⟩ := hh
    have hclP : cl ∉ P := by
      intro hm
      apply h1
      rw [hC, mem_biUnion]
      exact ⟨cl, hm, by simp⟩
    have hmem : ∀ a ∈ P, a.1.1 ∈ C ∧ a.2.1 ∈ C := by
      intro a ha
      rw [hC]
      exact ⟨mem_biUnion.2 ⟨a, ha, by simp⟩, mem_biUnion.2 ⟨a, ha, by simp⟩⟩
    have hin : insert cl P ∈ Fam := by
      simp only [hFam, mem_filter, mem_powerset]
      refine ⟨insert_subset hcl hPA, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.1 ha with h | h
        · exact h ▸ ht
        · exact hP1 a h
      · intro a ha b hb hab
        rcases mem_insert.1 ha with h | h <;> rcases mem_insert.1 hb with h' | h'
        · exact absurd (h.trans h'.symm) hab
        · subst h
          obtain ⟨m1, m2⟩ := hmem b h'
          exact ⟨fun e => h1 (e ▸ m1), fun e => h2 (e ▸ m1), fun e => h1 (e ▸ m2),
            fun e => h2 (e ▸ m2)⟩
        · subst h'
          obtain ⟨m1, m2⟩ := hmem a h
          exact ⟨fun e => h1 (e.symm ▸ m1), fun e => h1 (e.symm ▸ m2),
            fun e => h2 (e.symm ▸ m1), fun e => h2 (e.symm ▸ m2)⟩
        · exact hP2 a h b h' hab
    have := hmax _ hin
    rw [card_insert_of_notMem hclP] at this
    omega

noncomputable def liftV {k : ℕ} {Z : Type} (c : ClV (Fin k)) : ClV (Fin k ⊕ Z) :=
  ((Sum.inl c.1.1, c.1.2), (Sum.inl c.2.1, c.2.2))

noncomputable def realV (k : ℕ) (P : Finset (ClV (Fin k))) (m : Ty k → ℕ) :
    Finset (ClV (Fin k ⊕ (Σ T : Ty k, Fin (m T)))) :=
  P.image liftV ∪ (univ : Finset (Σ T : Ty k, Fin (m T))).biUnion
    (fun z => z.1.image (fun p => ((Sum.inl p.1.1, p.1.2), (Sum.inr z, p.2))))

theorem real_pc (k : ℕ) (P : Finset (ClV (Fin k))) (m : Ty k → ℕ) :
    pcOf Sum.inl (realV k P m) = P := by
  ext c
  simp only [pcOf, realV, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_biUnion]
  constructor
  · rintro (⟨c', hc', he⟩ | ⟨z, p, -, he⟩)
    · have : c' = c := by
        have e1 := congrArg (fun q => q.1.1) he
        have e2 := congrArg (fun q => q.1.2) he
        have e3 := congrArg (fun q => q.2.1) he
        have e4 := congrArg (fun q => q.2.2) he
        simp only [liftV, Sum.inl.injEq] at e1 e2 e3 e4
        exact Prod.ext (Prod.ext e1 e2) (Prod.ext e3 e4)
      exact this ▸ hc'
    · have e3 := congrArg (fun q => q.2.1) he
      simp at e3
  · intro hc
    exact Or.inl ⟨c, hc, rfl⟩

theorem real_typ (k : ℕ) (P : Finset (ClV (Fin k))) (m : Ty k → ℕ)
    (z : Σ T : Ty k, Fin (m T)) : typOf Sum.inl (realV k P m) (Sum.inr z) = z.1 := by
  ext p
  simp only [typOf, realV, mem_filter, mem_univ, true_and, mem_union, mem_image, mem_biUnion]
  constructor
  · rintro ((⟨c', -, he⟩ | ⟨z', p', hp', he⟩) | (⟨c', -, he⟩ | ⟨z', p', -, he⟩))
    · have e3 := congrArg (fun q => q.2.1) he
      simp [liftV] at e3
    · have e1 := congrArg (fun q => q.1.1) he
      have e2 := congrArg (fun q => q.1.2) he
      have e3 := congrArg (fun q => q.2.1) he
      have e4 := congrArg (fun q => q.2.2) he
      simp only [Sum.inl.injEq, Sum.inr.injEq] at e1 e2 e3 e4
      subst e3
      have : p' = p := Prod.ext (Prod.ext e1 e2) e4
      exact this ▸ hp'
    · have e1 := congrArg (fun q => q.1.1) he
      simp [liftV] at e1
    · have e1 := congrArg (fun q => q.1.1) he
      simp at e1
  · intro hp
    exact Or.inl (Or.inr ⟨z, p, hp, rfl⟩)

noncomputable def renC {V W : Type} (e : V ≃ W) (c : ClV V) : ClV W := ((e c.1.1, c.1.2), (e c.2.1, c.2.2))

theorem rename_mass {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (e : V ≃ W) (A : Finset (ClV V)) :
    (univ.filter (satV (A.image (renC e)))).card = (univ.filter (satV A)).card := by
  let E : (W → Bool) ≃ (V → Bool) :=
    { toFun := fun x => x ∘ e
      invFun := fun y => y ∘ e.symm
      left_inv := fun x => by funext w; simp
      right_inv := fun y => by funext v; simp }
  apply card_equiv E
  intro x
  simp only [mem_filter, mem_univ, true_and, satV]
  constructor
  · intro hx c hc
    exact hx (renC e c) (mem_image_of_mem _ hc)
  · intro hy c hc
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
    exact hy c' hc'

theorem realize (k : ℕ) (P : Finset (ClV (Fin k))) (m : Ty k → ℕ) :
    ∃ (A : Finset (ClV (Fin (width m)))), (univ.filter (satV A)).card = score P m := by
  have hcard : Fintype.card (Fin k ⊕ (Σ T : Ty k, Fin (m T))) = k + ∑ T, m T := by
    simp [Fintype.card_sigma]
  have hcov : ∀ c ∈ realV k P m, (c.1.1 = c.2.1 ∧ c.1.2 ≠ c.2.2) ∨
      c.1.1 ∈ Set.range (Sum.inl : Fin k → Fin k ⊕ (Σ T : Ty k, Fin (m T))) ∨
      c.2.1 ∈ Set.range (Sum.inl : Fin k → Fin k ⊕ (Σ T : Ty k, Fin (m T))) := by
    intro c hc
    simp only [realV, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at hc
    rcases hc with ⟨c', _, rfl⟩ | ⟨z, p, _, rfl⟩
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  have hcore := core (Sum.inl : Fin k → Fin k ⊕ (Σ T : Ty k, Fin (m T))) Sum.inl_injective
    (realV k P m) hcov
  rw [real_pc] at hcore
  have hY : univ.filter (fun y : Fin k ⊕ (Σ T : Ty k, Fin (m T)) =>
      y ∉ Set.range (Sum.inl : Fin k → Fin k ⊕ (Σ T : Ty k, Fin (m T)))) =
      univ.map Function.Embedding.inr := by
    ext y
    rcases y with u | z <;> simp
  have hprod : ∀ σ : Fin k → Bool, ∏ y ∈ univ.filter (fun y : Fin k ⊕ (Σ T : Ty k, Fin (m T)) =>
      y ∉ Set.range (Sum.inl : Fin k → Fin k ⊕ (Σ T : Ty k, Fin (m T)))),
      (allow (typOf Sum.inl (realV k P m) y) σ).card = ∏ T, (allow T σ).card ^ m T := by
    intro σ
    rw [hY, prod_map]
    simp only [Function.Embedding.inr_apply, real_typ]
    rw [Fintype.prod_sigma]
    simp
  have hcore' : (univ.filter (satV (realV k P m))).card = ∑ σ : Fin k → Bool,
      if satV P σ then ∏ T, (allow T σ).card ^ m T else 0 := by
    rw [hcore]
    apply sum_congr rfl
    intro σ _
    split_ifs
    · convert hprod σ
    · rfl
  let e := (Fintype.equivFin (Fin k ⊕ (Σ T : Ty k, Fin (m T)))).trans (finCongr hcard)
  refine ⟨(realV k P m).image (renC e), ?_⟩
  rw [rename_mass e (realV k P m), hcore']
  simp only [score, fib, allow_count]

theorem pad_count (n c : ℕ) (A : Finset (Cl n)) :
    (univ.filter (satV (A.image (liftV (Z := Fin c))))).card =
      (univ.filter (satV A)).card * 2 ^ c := by
  let E := Equiv.sumArrowEquivProdArrow (Fin n) (Fin c) Bool
  have eqcount : (univ.filter (satV (A.image (liftV (Z := Fin c))))).card =
      ((univ.filter (satV A)) ×ˢ (univ : Finset (Fin c → Bool))).card := by
    apply card_equiv E
    intro x
    simp only [mem_filter, mem_univ, true_and, mem_product, and_true, satV, forall_mem_image]
    rfl
  simpa using eqcount

theorem exact_cover_profile (a n : ℕ) (A : Finset (Cl n))
    (hdense : 2 ^ n ≤ 2 ^ a * (univ.filter (satV A)).card) :
    let c := 6 * (a + 1)
    ∃ (D : Finset (Cl c)) (h : Ty c → ℕ),
      score D h = (univ.filter (satV A)).card * 2 ^ c ∧ width h = n + c := by
  intro c
  obtain ⟨C, hsize, hcov⟩ := cover_bound a n A hdense
  let V := Fin n ⊕ Fin c
  let K : Finset V := C.map Function.Embedding.inl
  have hK : K.card ≤ c := by simpa [K] using (show C.card ≤ c by dsimp [c]; omega)
  have hV : c ≤ Fintype.card V := by simp [V]
  obtain ⟨S, hsub, hSc⟩ := exists_superset_card_eq hK hV
  let e : S ≃ Fin c := S.equivFin.trans (finCongr hSc)
  let ι : Fin c → V := fun i => (e.symm i : V)
  have hinj : Function.Injective ι := fun _ _ h => e.symm.injective (Subtype.ext h)
  have mem_range {v : Fin n} (hv : v ∈ C) : Sum.inl v ∈ Set.range ι := by
    have hvK : (Sum.inl v : V) ∈ K := mem_map_of_mem _ hv
    exact ⟨e ⟨Sum.inl v, hsub hvK⟩, by simp [ι]⟩
  let A' := A.image (liftV (Z := Fin c))
  have hc : ∀ q ∈ A', (q.1.1 = q.2.1 ∧ q.1.2 ≠ q.2.2) ∨ q.1.1 ∈ Set.range ι ∨
      q.2.1 ∈ Set.range ι := by
    intro q hq
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    rcases hcov b hb with ht | hl | hr
    · exact Or.inl ⟨congrArg Sum.inl ht.1, ht.2⟩
    · exact Or.inr (Or.inl (mem_range hl))
    · exact Or.inr (Or.inr (mem_range hr))
  obtain ⟨D, h, hcount, hwidth⟩ := count_profile ι hinj A' hc
  refine ⟨D, h, hcount.symm.trans (pad_count n c A), ?_⟩
  simpa [V] using hwidth.symm

theorem choices_le {k : ℕ} (t : Ty k) (w : Fin k → Bool) : choices t w ≤ 2 :=
  (card_filter_le _ _).trans (by simp)

theorem score_le {k : ℕ} (D : Finset (Cl k)) (h : Ty k → ℕ) : score D h ≤ 2 ^ width h := by
  obtain ⟨A, hA⟩ := realize k D h
  rw [← hA]
  exact (card_le_univ _).trans (by simp)

theorem crop_hit {c d r : ℕ} (D : Finset (Cl c)) (h : Ty c → ℕ)
    (hit : score D h * 2 ^ d = r * 2 ^ width h) :
    let g := fun t => min (h t) (d + 2 ^ c)
    score D g * 2 ^ d = r * 2 ^ width g := by
  intro g
  have hdvd : 2 ^ width h ∣ score D h * 2 ^ d := ⟨r, hit.trans (Nat.mul_comm _ _)⟩
  have hf := crop_fiber c d (satV D) choices choices_le (by simp) h hdvd
  have hscale : score D g * 2 ^ width h = score D h * 2 ^ width g := by
    unfold score
    rw [sum_mul, sum_mul]
    exact sum_congr rfl (fun w _ => hf w)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (width h))
  calc score D g * 2 ^ d * 2 ^ width h = score D g * 2 ^ width h * 2 ^ d := by ring
    _ = score D h * 2 ^ d * 2 ^ width g := by rw [hscale]; ring
    _ = r * 2 ^ width g * 2 ^ width h := by rw [hit]; ring

theorem bounded_hit {a d r : ℕ} (hr : 2 ^ d ≤ r * 2 ^ a) (n : ℕ) (A : Finset (Cl n))
    (heq : (univ.filter (satV A)).card * 2 ^ d = r * 2 ^ n) :
    let c := 6 * (a + 1)
    ∃ (D : Finset (Cl c)) (f : Ty c → Fin (d + 2 ^ c + 1)),
      score D (fun t => (f t).val) * 2 ^ d = r * 2 ^ width (fun t => (f t).val) := by
  intro c
  have hdense : 2 ^ n ≤ 2 ^ a * (univ.filter (satV A)).card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos two_pos d)
    calc 2 ^ n * 2 ^ d ≤ 2 ^ n * (r * 2 ^ a) := Nat.mul_le_mul_left _ hr
      _ = (r * 2 ^ n) * 2 ^ a := by ring
      _ = 2 ^ a * (univ.filter (satV A)).card * 2 ^ d := by rw [← heq]; ring
  obtain ⟨D, h, hs, hw⟩ := exact_cover_profile a n A hdense
  have hu : score D h * 2 ^ d = r * 2 ^ width h := by
    rw [hs, hw, pow_add]
    calc _ = ((univ.filter (satV A)).card * 2 ^ d) * 2 ^ c := by ring
      _ = _ := by rw [heq]; ring
  refine ⟨D, fun t => ⟨min (h t) (d + 2 ^ c), Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_⟩
  exact crop_hit D h hu

theorem type_count (c : ℕ) : Fintype.card (Ty c) = 2 ^ (4 * c) := by
  simp only [Ty, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring_nf

theorem profile_count (c B : ℕ) :
    Fintype.card (Finset (Cl c) × (Ty c → Fin (B + 1))) =
      2 ^ ((2 * c) ^ 2) * (B + 1) ^ (2 ^ (4 * c)) := by
  rw [Fintype.card_prod, Fintype.card_fun, type_count, Fintype.card_fin]
  simp only [Fintype.card_finset, Cl, ClV, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring_nf

theorem width_le {c B : ℕ} (f : Ty c → Fin (B + 1)) :
    width (fun t => (f t).val) ≤ c + B * 2 ^ (4 * c) := by
  apply Nat.add_le_add_left
  calc ∑ t, (f t).val ≤ ∑ _ : Ty c, B := sum_le_sum (fun t _ => Nat.lt_succ_iff.mp (f t).isLt)
    _ = B * 2 ^ (4 * c) := by rw [sum_const, card_univ, type_count, nsmul_eq_mul, Nat.mul_comm]; rfl

def formulaMass (n : ℕ) (A : Finset (Cl n)) : ℕ :=
  (univ.filter (fun w : Fin n → Bool => ∀ e ∈ A,
    w e.1.1 ≠ e.1.2 ∨ w e.2.1 ≠ e.2.2)).card

theorem mass_eq (n : ℕ) (A : Finset (Cl n)) :
    formulaMass n A = (univ.filter (satV A)).card := by
  unfold formulaMass
  congr 1
  ext w
  simp only [mem_filter, satV]

def profileScore {c : ℕ} (D : Finset (Cl c)) (h : Ty c → ℕ) : ℕ :=
  ∑ w : Fin c → Bool, if ∀ e ∈ D, w e.1.1 ≠ e.1.2 ∨ w e.2.1 ≠ e.2.2 then
    ∏ t, (choices t w) ^ h t else 0

theorem score_eq {c : ℕ} (D : Finset (Cl c)) (h : Ty c → ℕ) :
    profileScore D h = score D h := by
  apply sum_congr rfl
  intro w _
  unfold fib satV
  congr 1

theorem hits_iff (a d r : ℕ) (hr : 2 ^ d ≤ r * 2 ^ a) :
    let c := 6 * (a + 1)
    let P := Finset (Cl c) × (Ty c → Fin (d + 2 ^ c + 1))
    (∃ p : P, profileScore p.1 (fun t => (p.2 t).val) * 2 ^ d = r * 2 ^ width (fun t => (p.2 t).val)) ↔
      ∃ (n : ℕ) (A : Finset (Cl n)), formulaMass n A * 2 ^ d = r * 2 ^ n := by
  intro c P
  constructor
  · rintro ⟨⟨D, f⟩, hp⟩
    let h := fun t => (f t).val
    obtain ⟨A, hA⟩ := realize c D h
    refine ⟨width h, A, ?_⟩
    rw [mass_eq, hA, ← score_eq]
    exact hp
  · rintro ⟨n, A, hA⟩
    rw [mass_eq] at hA
    obtain ⟨D, f, hf⟩ := bounded_hit hr n A hA
    refine ⟨⟨D, f⟩, ?_⟩
    rw [score_eq]
    exact hf

end PEqualNP.Outside.L_lib_697

theorem PEqualNP.Outside.L_lib_697 : (let W := fun k : ℕ => Fin k → Bool
let Lit := fun k : ℕ => Fin k × Bool
let F := fun k : ℕ => Finset (Lit k × Lit k)
let mass := fun (n : ℕ) (A : F n) =>
  (Finset.univ.filter (fun z : W n => ∀ e ∈ A,
    z e.1.1 ≠ e.1.2 ∨ z e.2.1 ≠ e.2.2)).card
∀ a d r : ℕ, 2 ^ d ≤ r * 2 ^ a →
  let c := 6 * (a + 1)
  let T := Finset (Lit c × Bool)
  let choices := fun (t : T) (w : W c) =>
    (Finset.univ.filter (fun b : Bool => ∀ edge ∈ t,
      w edge.1.1 ≠ edge.1.2 ∨ b ≠ edge.2)).card
  let width := fun h : T → ℕ => c + ∑ t, h t
  let fiber := fun (D : F c) (h : T → ℕ) (w : W c) =>
    if ∀ e ∈ D, w e.1.1 ≠ e.1.2 ∨ w e.2.1 ≠ e.2.2 then
      ∏ t, (choices t w) ^ (h t)
    else 0
  let score := fun (D : F c) (h : T → ℕ) => ∑ w, fiber D h w
  let B := d + 2 ^ c
  let P := F c × (T → Fin (B + 1))
  let profiles := (Finset.univ : Finset P)
  let hit := fun p : P =>
    let h := fun t : T => (p.2 t).val
    score p.1 h * 2 ^ d = r * 2 ^ (width h)
  (decide ((profiles.filter hit).Nonempty) = true ↔
    ∃ (n : ℕ) (A : F n), mass n A * 2 ^ d = r * 2 ^ n) ∧
  profiles.card = 2 ^ ((2 * c) ^ 2) * (B + 1) ^ (2 ^ (4 * c)) ∧
  ∀ p : P,
    let h := fun t : T => (p.2 t).val
    width h ≤ c + B * 2 ^ (4 * c) ∧ score p.1 h ≤ 2 ^ (width h)) := by
  intro W Lit F mass a d r hr c T choices width fiber score B P profiles hit
  refine ⟨?_, PEqualNP.Outside.L_lib_697.profile_count c B, ?_⟩
  · rw [decide_eq_true_eq]
    have h := PEqualNP.Outside.L_lib_697.hits_iff a d r hr
    exact (show (profiles.filter hit).Nonempty ↔ ∃ p : P, hit p from
      ⟨fun ⟨p, hp⟩ => ⟨p, (Finset.mem_filter.mp hp).2⟩,
       fun ⟨p, hp⟩ => ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩⟩).trans h
  · rintro ⟨D, f⟩ h
    refine ⟨PEqualNP.Outside.L_lib_697.width_le f, ?_⟩
    exact (PEqualNP.Outside.L_lib_697.score_eq D h).le.trans (PEqualNP.Outside.L_lib_697.score_le D h)
