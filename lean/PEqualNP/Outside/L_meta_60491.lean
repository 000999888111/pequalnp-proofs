import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_60491.CN
open Classical

def psi (h : ℕ) : ℕ → ℤ := fun s => ((max s (h-1-s) : ℕ) : ℤ)

theorem toDiff (h : ℕ) : (∑ s ∈ Finset.range (h+1), (-1:ℤ)^(h-s) * ((h.choose s : ℕ) : ℤ) * ((max s (h-1-s) : ℕ) : ℤ)) = (fwdDiff 1)^[h] (psi h) 0 := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro s _
  simp [psi, smul_eq_mul]

theorem two (f : ℕ → ℤ) (s : ℕ) : (fwdDiff 1)^[2] f s = f (s+2) - 2 * f (s+1) + f s := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fwdDiff]
  ring_nf

theorem gOdd (p : ℕ) : (fwdDiff 1)^[2] (psi (2*p+3)) = fun s => if s = p then 2 else 0 := by
  funext s
  rw [two]
  simp only [psi, Nat.cast_max]
  split_ifs with hs <;> omega

theorem gEven (p : ℕ) : (fwdDiff 1)^[2] (psi (2*p+4)) = fun s => (if s = p then 1 else 0) + (if s = p+1 then 1 else 0) := by
  funext s
  rw [two]
  simp only [psi, Nat.cast_max]
  split_ifs with h1 h2 <;> omega

theorem cOdd (p : ℕ) : (fwdDiff 1)^[2*p+3] (psi (2*p+3)) 0 = (-1:ℤ)^(p+1) * ((2*p+1).choose p : ℤ) * 2 := by
  rw [show 2*p+3 = (2*p+1) + 2 by ring, Function.iterate_add_apply, ← show 2*p+3 = (2*p+1) + 2 by ring, gOdd,
    fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, zero_add, mul_ite, mul_zero, nsmul_eq_mul, Nat.cast_id, mul_one]
  rw [Finset.sum_ite_eq' (Finset.range (2*p+1+1)) p]
  rw [if_pos (by simp; omega), show 2*p+1-p = p+1 by omega]

theorem cEven (p : ℕ) : (fwdDiff 1)^[2*p+4] (psi (2*p+4)) 0 = (-1:ℤ)^(p+2) * ((2*p+2).choose p : ℤ) + (-1:ℤ)^(p+1) * ((2*p+2).choose (p+1) : ℤ) := by
  rw [show 2*p+4 = (2*p+2) + 2 by ring, Function.iterate_add_apply, ← show 2*p+4 = (2*p+2) + 2 by ring, gEven,
    fwdDiff_iter_eq_sum_shift]
  simp only [smul_eq_mul, zero_add, mul_add, mul_ite, mul_zero, mul_one, nsmul_eq_mul, Nat.cast_id, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' (Finset.range (2*p+2+1)) p, Finset.sum_ite_eq' (Finset.range (2*p+2+1)) (p+1)]
  rw [if_pos (by simp; omega), if_pos (by simp; omega), show 2*p+2-p = p+2 by omega, show 2*p+2-(p+1) = p+1 by omega]

theorem chooseLt (p : ℕ) : (2*p+2).choose p < (2*p+2).choose (p+1) := by
  have e := Nat.choose_succ_right_eq (2*p+2) p
  have pos : 0 < (2*p+2).choose (p+1) := Nat.choose_pos (by omega)
  rw [show 2*p+2-p = p+2 by omega] at e
  by_contra hc
  push_neg at hc
  nlinarith

theorem cNe (h : ℕ) (hh : 1 ≤ h) : (∑ s ∈ Finset.range (h+1), (-1:ℤ)^(h-s) * ((h.choose s : ℕ) : ℤ) * ((max s (h-1-s) : ℕ) : ℤ)) ≠ 0 := by
  rw [toDiff]
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' h
  · rcases q with _ | _ | p
    · omega
    · simp [psi, fwdDiff, Function.iterate_succ]
    · rw [show 2*(p+2) = 2*p+4 by ring, cEven]
      have hl := chooseLt p
      rw [pow_succ]
      intro e
      have : ((2*p+2).choose (p+1) : ℤ) = ((2*p+2).choose p : ℤ) := by
        rcases neg_one_pow_eq_or ℤ (p+1) with h1 | h1 <;> rw [h1] at e <;> linarith
      exact absurd (by exact_mod_cast this) (ne_of_gt hl)
  · rcases q with _ | p
    · simp [psi, fwdDiff]
    · rw [show 2*(p+1)+1 = 2*p+3 by ring, cOdd]
      have : 0 < (2*p+1).choose p := Nat.choose_pos (by omega)
      have hz : ((2*p+1).choose p : ℤ) ≠ 0 := by exact_mod_cast this.ne'
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hz) (by norm_num)

end PEqualNP.Outside.L_meta_60491.CN
namespace PEqualNP.Outside.L_meta_60491.BX

open Classical

def G {K : ℕ} (ν : Finset (Fin K) → ℤ) (R' U : Finset (Fin K)) : ℤ :=
  ∑ S ∈ Finset.univ.filter (fun S => S ∩ R' = U), ν S

theorem G_split {K : ℕ} (ν : Finset (Fin K) → ℤ) {R' U : Finset (Fin K)} {u : Fin K}
    (hu : u ∈ R') (hU : u ∉ U) : G ν (R'.erase u) U = G ν R' U + G ν R' (insert u U) := by
  unfold G
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.inter_erase]
  by_cases hS : u ∈ S ∩ R'
  · have h1 : S ∩ R' ≠ U := fun h => hU (h ▸ hS)
    have h2 : (S ∩ R').erase u = U ↔ S ∩ R' = insert u U := by
      constructor
      · intro h
        rw [← h, Finset.insert_erase hS]
      · intro h
        rw [h, Finset.erase_insert hU]
    rw [if_neg h1, zero_add]
    exact if_congr h2 rfl rfl
  · have h1 : S ∩ R' ≠ insert u U := fun h => hS (h ▸ Finset.mem_insert_self u U)
    rw [Finset.erase_eq_of_notMem hS, if_neg h1, add_zero]

theorem G_self {K : ℕ} (ν : Finset (Fin K) → ℤ) (T : Finset (Fin K)) :
    G ν T T = ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), ν S := by
  unfold G
  rw [Finset.filter_congr (fun S _ => Finset.inter_eq_right)]

theorem G_zero {K : ℕ} (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K))
    (h0 : ∀ T, T ⊂ H → G ν T T = 0) :
    ∀ n : ℕ, ∀ R' U : Finset (Fin K), R' ⊂ H → U ⊆ R' → (R' \ U).card = n → G ν R' U = 0 := by
  intro n
  induction n with
  | zero =>
    intro R' U hR hU hc
    have : U = R' :=
      Finset.Subset.antisymm hU (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc))
    subst this
    exact h0 _ hR
  | succ n ih =>
    intro R' U hR hU hc
    obtain ⟨u, hu⟩ : (R' \ U).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hu
    have e := G_split ν hu.1 hu.2
    have z1 : G ν (R'.erase u) U = 0 := by
      apply ih _ _ ((Finset.erase_subset u R').trans_ssubset hR)
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hu.2 (h ▸ hx), hU hx⟩
      · rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu)]
        omega
    have z2 : G ν R' (insert u U) = 0 := by
      apply ih _ _ hR (Finset.insert_subset hu.1 hU)
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu)]
      omega
    linarith

theorem G_cls {K : ℕ} (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K))
    (h0 : ∀ T, T ⊂ H → G ν T T = 0) :
    ∀ n : ℕ, ∀ U : Finset (Fin K), U ⊆ H → (H \ U).card = n → G ν H U = (-1)^n * G ν H H := by
  intro n
  induction n with
  | zero =>
    intro U hU hc
    have : U = H :=
      Finset.Subset.antisymm hU (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc))
    subst this
    simp
  | succ n ih =>
    intro U hU hc
    obtain ⟨u, hu⟩ : (H \ U).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hu
    have e := G_split ν hu.1 hu.2
    have z1 : G ν (H.erase u) U = 0 := by
      apply G_zero ν H h0 _ _ _ (Finset.erase_ssubset hu.1)
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun h => hu.2 (h ▸ hx), hU hx⟩
      · rfl
    have i1 := ih (insert u U) (Finset.insert_subset hu.1 hU) (by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hu)]
      omega)
    have : G ν H U = - G ν H (insert u U) := by linarith
    rw [this, i1, pow_succ]
    ring

theorem boxOf {K r : ℕ} (δ : Finset (Fin K) → ℤ) (hcard : ∀ S, δ S ≠ 0 → S.card = r)
    (hstr : ∀ T : Finset (Fin K), T.card < r → ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), δ S = 0)
    (R : Finset (Fin K)) (hR : δ R ≠ 0) :
    2^r ≤ (Finset.univ.filter (fun S => δ S ≠ 0)).card ∧
    ((Finset.univ.filter (fun S => δ S ≠ 0)).card = 2^r → ∃ e : (Fin r × Bool) ↪ Fin K,
      Finset.univ.filter (fun S => δ S ≠ 0) = Finset.univ.image (fun s : Fin r → Bool => Finset.univ.image (fun i : Fin r => e (i, s i)))) := by
  set supp := Finset.univ.filter (fun S => δ S ≠ 0) with hsupp
  have memSupp : ∀ S, S ∈ supp ↔ δ S ≠ 0 := fun S => by simp [supp]
  have hRc := hcard R hR
  have key : ∀ S0, δ S0 ≠ 0 → ∀ U ⊆ S0, ∃ S, δ S ≠ 0 ∧ S ∩ S0 = U := by
    intro S0 h0 U hU
    have c0 := hcard S0 h0
    have hz : ∀ T, T ⊂ S0 → G δ T T = 0 := fun T hT => by
      rw [G_self]
      exact hstr T (c0 ▸ Finset.card_lt_card hT)
    have hs : G δ S0 S0 = δ S0 := by
      rw [G_self]
      apply Finset.sum_eq_single_of_mem S0 (by simp)
      intro S hS hne
      by_contra hd
      have sub : S0 ⊆ S := (Finset.mem_filter.mp hS).2
      exact hne (Finset.eq_of_subset_of_card_le sub (by rw [hcard S hd, c0])).symm
    have hc := G_cls δ S0 hz _ U hU rfl
    have hne : G δ S0 U ≠ 0 := by
      rw [hc, hs]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
    obtain ⟨S, hS, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨S, hv, (Finset.mem_filter.mp hS).2⟩
  have imgEq : ∀ S0, δ S0 ≠ 0 → supp.image (fun S => S ∩ S0) = S0.powerset := by
    intro S0 h0
    apply Finset.Subset.antisymm
    · intro U hU
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro U hU
      obtain ⟨S, hS, e⟩ := key S0 h0 U (Finset.mem_powerset.mp hU)
      exact Finset.mem_image.mpr ⟨S, (memSupp S).mpr hS, e⟩
  refine ⟨?_, ?_⟩
  · calc 2^r = R.powerset.card := by rw [Finset.card_powerset, hRc]
      _ = (supp.image (fun S => S ∩ R)).card := by rw [imgEq R hR]
      _ ≤ supp.card := Finset.card_image_le
  intro hc
  have inj : ∀ S0, δ S0 ≠ 0 → ∀ S1 S2, δ S1 ≠ 0 → δ S2 ≠ 0 → S1 ∩ S0 = S2 ∩ S0 → S1 = S2 := by
    intro S0 h0 S1 S2 h1 h2 e
    have hi : (supp.image (fun S => S ∩ S0)).card = supp.card := by
      rw [imgEq S0 h0, Finset.card_powerset, hcard S0 h0, hc]
    exact Finset.card_image_iff.mp hi (Finset.mem_coe.mpr ((memSupp S1).mpr h1))
      (Finset.mem_coe.mpr ((memSupp S2).mpr h2)) e
  have exY : ∀ u, ∃ v, u ∈ R → v ∉ R ∧ δ (insert v (R.erase u)) ≠ 0 := by
    intro u
    by_cases hu : u ∈ R
    · obtain ⟨S, hS, e⟩ := key R hR (R.erase u) (Finset.erase_subset u R)
      have cS := hcard S hS
      have pos : 0 < R.card := Finset.card_pos.mpr ⟨u, hu⟩
      have c1 : (S \ R).card = 1 := by
        have := Finset.card_inter_add_card_sdiff S R
        rw [e, Finset.card_erase_of_mem hu, cS] at this
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp c1
      have hvS : v ∈ S \ R := by
        rw [hv]
        exact Finset.mem_singleton_self v
      refine ⟨v, fun _ => ⟨(Finset.mem_sdiff.mp hvS).2, ?_⟩⟩
      have : insert v (R.erase u) = S := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_insert.mp hx with h | h
          · rw [h]
            exact (Finset.mem_sdiff.mp hvS).1
          · have : x ∈ S ∩ R := by
              rw [e]
              exact h
            exact (Finset.mem_inter.mp this).1
        · intro hx
          by_cases hxR : x ∈ R
          · apply Finset.mem_insert_of_mem
            rw [← e]
            exact Finset.mem_inter.mpr ⟨hx, hxR⟩
          · have : x ∈ S \ R := Finset.mem_sdiff.mpr ⟨hx, hxR⟩
            rw [hv] at this
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp this))
      rw [this]
      exact hS
    · exact ⟨u, fun h => absurd h hu⟩
  choose y hy using exY
  have cover : ∀ S, δ S ≠ 0 → ∀ u ∈ R, u ∉ S → y u ∈ S := by
    intro S hS u hu huS
    by_contra hyS
    have hSu := (hy u hu).2
    have hvR := (hy u hu).1
    have e : R ∩ S = insert (y u) (R.erase u) ∩ S := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr ⟨fun h => huS (h ▸ h2), h1⟩, h2⟩
      · rintro ⟨h1 | ⟨_, h1⟩, h2⟩
        · exact absurd (h1 ▸ h2) hyS
        · exact ⟨h1, h2⟩
    have := inj S hS R _ hR hSu e
    apply hvR
    rw [this]
    exact Finset.mem_insert_self _ _
  have yinj : ∀ u ∈ R, ∀ u' ∈ R, y u = y u' → u = u' := by
    intro u hu u' hu' e
    by_contra hne
    obtain ⟨S, hS, hSR⟩ := key R hR ((R.erase u).erase u')
      ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    have memS : ∀ x ∈ R, (x ∈ S ↔ x ≠ u ∧ x ≠ u') := by
      intro x hx
      have : x ∈ S ∩ R ↔ x ∈ (R.erase u).erase u' := by rw [hSR]
      simp only [Finset.mem_inter, Finset.mem_erase] at this
      tauto
    have huS : u ∉ S := fun h => ((memS u hu).mp h).1 rfl
    have hvS : y u ∈ S := cover S hS u hu huS
    have hvR := (hy u hu).1
    have h1 := (hy u hu).2
    have h2 := (hy u' hu').2
    rw [← e] at h2
    have eq : S ∩ insert (y u) (R.erase u) = insert (y u) (R.erase u') ∩ insert (y u) (R.erase u) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      by_cases hxv : x = y u
      · rw [hxv]
        simp [hvS]
      · by_cases hxR : x ∈ R
        · have := memS x hxR
          simp only [hxv, false_or]
          tauto
        · simp [hxv, hxR]
    have := inj _ h1 S _ hS h2 eq
    apply huS
    rw [this]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hu⟩)
  have shape : ∀ S, δ S ≠ 0 → S = (S ∩ R) ∪ (R \ S).image y := by
    intro S hS
    have hdisj : Disjoint (S ∩ R) ((R \ S).image y) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
      exact (hy u (Finset.mem_sdiff.mp hu).1).1 (Finset.mem_inter.mp h1).2
    have hinj : Set.InjOn y ↑(R \ S) := by
      intro a ha b hb e
      exact yinj a (Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)).1 b
        (Finset.mem_sdiff.mp (Finset.mem_coe.mp hb)).1 e
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact (Finset.mem_inter.mp h).1
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        have := Finset.mem_sdiff.mp hu
        exact cover S hS u this.1 this.2
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, hcard S hS,
        Finset.inter_comm]
      have := Finset.card_inter_add_card_sdiff R S
      omega
  set f := R.orderEmbOfFin hRc with hf
  have fmem : ∀ i, f i ∈ R := fun i => Finset.orderEmbOfFin_mem R hRc i
  have memR : ∀ x ∈ R, ∃ i, f i = x := by
    intro x hx
    have : x ∈ Set.range f := by
      rw [hf, Finset.range_orderEmbOfFin]
      exact hx
    exact this
  let e : Fin r × Bool → Fin K := fun p => cond p.2 (f p.1) (y (f p.1))
  have einj : Function.Injective e := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases b <;> cases c <;> simp only [e, Bool.cond_true, Bool.cond_false] at h
    · rw [f.injective (yinj _ (fmem i) _ (fmem j) h)]
    · exact absurd (by rw [h]; exact fmem j) (hy _ (fmem i)).1
    · exact absurd (by rw [← h]; exact fmem i) (hy _ (fmem j)).1
    · rw [f.injective h]
  refine ⟨⟨e, einj⟩, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro S hS
    have hS' : δ S ≠ 0 := (memSupp S).mp hS
    rw [Finset.mem_image]
    refine ⟨fun i => decide (f i ∈ S), Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, e]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : f i ∈ S
      · simp [h]
      · simp only [h, decide_false, Bool.cond_false]
        exact cover S hS' _ (fmem i) h
    · intro hx
      rw [shape S hS'] at hx
      rcases Finset.mem_union.mp hx with h | h
      · obtain ⟨i, hi⟩ := memR x (Finset.mem_inter.mp h).2
        have : f i ∈ S := by
          rw [hi]
          exact (Finset.mem_inter.mp h).1
        exact ⟨i, by simp only [this, decide_true, Bool.cond_true]; exact hi⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨i, rfl⟩ := memR u (Finset.mem_sdiff.mp hu).1
        have : f i ∉ S := (Finset.mem_sdiff.mp hu).2
        exact ⟨i, by simp [this]⟩
  · rw [hc]
    calc _ ≤ (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_image_le
      _ = 2^r := by simp

end PEqualNP.Outside.L_meta_60491.BX
namespace PEqualNP.Outside.L_meta_60491

open Classical

def pm {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u))

theorem pairSum {n : ℕ} {β : Type} [AddCommMonoid β] (f : Finset (Fin n) → β) (X : Finset (Fin n))
    (j : Fin n) (hj : j ∈ X) :
    ∑ u ∈ X.powerset, f u = ∑ v ∈ (X.erase j).powerset, (f v + f (insert j v)) := by
  conv_lhs => rw [← Finset.insert_erase hj]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase j X), Finset.sum_add_distrib]

theorem notIn {n : ℕ} {X : Finset (Fin n)} {j : Fin n} {v : Finset (Fin n)}
    (hv : v ∈ (X.erase j).powerset) : j ∉ v := fun h => by
  simpa using (Finset.mem_powerset.mp hv) h

theorem decMem {n : ℕ} (i : Fin n) (x : Finset (Fin n)) :
    @decide (i ∈ x) (Classical.propDecidable (i ∈ x)) = decide (i ∈ x) :=
  decide_eq_decide.mpr Iff.rfl

noncomputable def Lst {n : ℕ} (S : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
  let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  (raw ∪ S.image neg).toList

theorem pmEq {n : ℕ} (c : Finset (Fin n) → ℕ) (j : Fin n) :
    ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter
      (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ Finset.univ.filter (fun u => 0 < c u)),
      min (c u) (c (u ∪ {j})) = pm c j := by
  have e : ∀ u : Finset (Fin n), u ∪ {j} = insert j u := fun u => by
    rw [Finset.union_comm, ← Finset.insert_eq]
  unfold pm
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.univ.filter (fun u => 0 < c u)).filter
      (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ Finset.univ.filter (fun u => 0 < c u)))]
  · apply Finset.sum_congr rfl
    intro u _
    rw [e]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hu
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hu.2.1 (h ▸ hx), Finset.mem_univ x⟩
  · intro u hu hnot
    have hj : j ∉ u := notIn hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right, e,
      not_and] at hnot
    by_cases h0 : 0 < c u
    · have := hnot h0 hj
      have : c (insert j u) = 0 := by omega
      rw [this, Nat.min_zero]
    · have : c u = 0 := by omega
      rw [this, Nat.zero_min]

theorem gapLower {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) (P : Finset (Fin n) → Prop) {_ : DecidablePred P}
    (hP : ∀ u, i ∉ u → P u ∨ P (insert i u)) :
    pm c i ≤ ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter P, c u := by
  have hA : ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter P, c u =
      ∑ u ∈ Finset.univ.filter P, c u := by
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    · intro u hu hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hnot
      by_contra h0
      exact hnot (Nat.pos_of_ne_zero h0) hu
  rw [hA]
  unfold pm
  let pick := fun u : Finset (Fin n) => if P u then u else insert i u
  have le1 : ∀ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u)) ≤ c (pick u) := by
    intro u _
    simp only [pick]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have inj : Set.InjOn pick ((Finset.univ.erase i).powerset : Set (Finset (Fin n))) := by
    intro u hu v hv h
    have hu' : i ∉ u := notIn hu
    have hv' : i ∉ v := notIn hv
    simp only [pick] at h
    split_ifs at h with h1 h2 h2
    · exact h
    · exact absurd (h ▸ Finset.mem_insert_self i v) hu'
    · exact absurd (h.symm ▸ Finset.mem_insert_self i u) hv'
    · rw [← Finset.erase_insert hu', h, Finset.erase_insert hv']
  have sub : (Finset.univ.erase i).powerset.image pick ⊆ Finset.univ.filter P := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hu' : i ∉ u := notIn hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pick]
    split_ifs with h
    · exact h
    · exact (hP u hu').resolve_left h
  calc ∑ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u))
      ≤ ∑ u ∈ (Finset.univ.erase i).powerset, c (pick u) := Finset.sum_le_sum le1
    _ = ∑ w ∈ (Finset.univ.erase i).powerset.image pick, c w := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

def Circ {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (Z : Finset (Finset (Fin n))) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lst S).length C ∧
    C.output < (Lst S).length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < (Lst S).length + C.size,
      ∀ u ∈ Z, (C.wires ((Lst S).map (fun g => g u))).getD j false = !(@decide (i ∈ u) (Classical.propDecidable _))

theorem keepsCirc {n : ℕ} (Z : Finset (Finset (Fin n))) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ Z, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p) ↔
    ∀ S p, Circ S p Z ↔ (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p := by
  refine forall_congr' fun S => forall_congr' fun p => iff_congr ?_ Iff.rfl
  constructor
  · rintro ⟨C, h1, h2, h3, h4, h5⟩
    exact ⟨C, h1, h2, h3, h4, fun i => h5 _ (by simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨i, rfl⟩)⟩
  · rintro ⟨C, h1, h2, h3, h4, h5⟩
    refine ⟨C, h1, h2, h3, h4, ?_⟩
    intro f hf
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hf
    obtain ⟨i, rfl⟩ := hf
    exact h5 i

theorem circEq {n : ℕ} {Z Z' : Finset (Finset (Fin n))} {X : Finset (Fin n) → ℕ → Prop}
    (h : ∀ x, x ∈ Z ↔ x ∈ Z') (k : ∀ S p, Circ S p Z ↔ X S p) : ∀ S p, Circ S p Z' ↔ X S p := by
  rw [← Finset.ext h]
  exact k

theorem validIff (n : ℕ) (w : Finset (Fin n) → ℕ) (D : ℕ) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let W := Finset (Fin n)
    let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
    let neg := fun (i : Fin n) (x : W) => !(bit i x)
    let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
    let need := Finset.univ.image neg
    let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
          ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
      (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))) ↔ ∀ j, D ≤ pm w j := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · constructor
    · intro _ j
      exact Nat.zero_le _
    · intro _ _ _ _ _ _ _ lost hl
      exact absurd hl (Nat.not_lt_zero _)
  have hb : ∀ S : Finset (Fin n), ((({fun _ => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
      Finset.univ.image (fun i u => decide (i ∈ u)) ∪ S.image (fun i u => decide (i ∉ u))).toList) = Lst S := by
    intro S
    simp only [Lst]
    congr 1
    ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, decMem, decide_not]
  have crit := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp)
    (by intro V; simp) (Finset.univ.filter (fun u => 0 < w u)) w (D - 1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  dsimp only at crit
  have hblk : ∀ j : Fin n, Finset.univ.filter (fun i : Fin n => id i = j) = {j} := fun j => by
    ext; simp
  simp only [hblk] at crit
  refine Iff.trans (b := ∀ lost : Finset (Fin n) → ℕ, (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ D - 1 →
    ∀ S p, Circ S p ((Finset.univ.filter (fun u => 0 < w u)).filter (fun u => lost u < w u)) ↔
      (∀ i : Fin n, i ∈ S) ∧ n - S.card ≤ p) ?_ ?_
  · constructor
    · intro h lf hl
      let lost' := fun u : Finset (Fin n) => if 0 < w u then lf u else 0
      have hs : ∑ x, lost' x < D := by
        have e : ∑ x, lost' x = (Finset.univ.filter (fun u => 0 < w u)).sum lf := by
          rw [Finset.sum_filter]
        omega
      refine circEq ?_ ((keepsCirc _).mp (h lost' hs))
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lost']
      by_cases h0 : 0 < w x
      · simp only [h0, if_true, true_and]
      · simp only [h0, if_false, false_and]
    · intro h
      have key : ∀ lost : Finset (Fin n) → ℕ, (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ ∑ x, lost x :=
        fun lost => Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      intro _ _ _ _ _ _ lost hl
      refine (keepsCirc _).mpr ?_
      have hs : (Finset.univ.filter (fun u => 0 < w u)).sum lost ≤ D - 1 := by
        exact (key lost).trans (Nat.le_sub_one_of_lt hl)
      refine circEq ?_ (h lost hs)
      intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨by omega, h⟩
  refine Iff.trans ?_ (Iff.trans crit ?_)
  · refine forall_congr' fun lf => imp_congr_right fun _ => forall_congr' fun S =>
      forall_congr' fun p => iff_congr ?_ ?_
    · unfold Circ
      simp only [Finset.image_empty, Finset.union_empty, decMem]
      rw [hb S]
      simp only [Finset.image_image, Function.comp_def, Finset.forall_mem_image, Finset.mem_univ,
        forall_const]
    · simp only [id, Finset.card_empty, mul_zero, add_zero]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun j => ⟨j, h1 j, rfl⟩, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => ?_, h2⟩
        obtain ⟨i, hi, rfl⟩ := h1 j
        exact hi
  · constructor
    · intro h i
      have := h.1 i
      rw [pmEq] at this
      omega
    · intro h
      refine ⟨fun j => by rw [pmEq]; have := h j; omega, ?_, ?_⟩
      · intro f hf g hg hne
        simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
          true_and] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨j, rfl⟩ := hg
        have hij : i ≠ j := fun e => hne (e ▸ rfl)
        refine lt_of_lt_of_le ?_ (gapLower w i _ ?_)
        · have := h i
          omega
        · intro u hu
          by_cases hj : j ∈ u
          · left
            simp [hu, hj]
          · right
            simp [hj, Ne.symm hij]
      · intro f hf g hg
        simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hf hg
        obtain ⟨i, rfl⟩ := hf
        refine lt_of_lt_of_le ?_ (gapLower w i _ ?_)
        · have := h i
          omega
        · intro u hu
          rcases hg with (rfl | rfl) | ⟨j, rfl⟩
          · left
            simp [hu]
          · right
            simp
          · by_cases hj : j ∈ u
            · right
              simp [hj]
            · left
              simp [hu, hj]

theorem pmLe {n : ℕ} (w : Finset (Fin n) → ℕ) (b j : Fin n) (N : ℕ)
    (hN : ∀ x, b ∉ x → w x + w (insert b x) = N) : pm w b ≤ pm w j := by
  by_cases hjb : j = b
  · subst hjb
    exact le_refl _
  unfold pm
  rw [pairSum _ (Finset.univ.erase b) j (Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ _⟩),
    pairSum _ (Finset.univ.erase j) b (Finset.mem_erase.mpr ⟨Ne.symm hjb, Finset.mem_univ _⟩),
    Finset.erase_right_comm]
  apply Finset.sum_le_sum
  intro v hv
  have hbv : b ∉ v := fun h => by simpa using (Finset.mem_powerset.mp hv) h
  have e1 := hN v hbv
  have e2 := hN (insert j v) (by simp [hbv, Ne.symm hjb])
  rw [Finset.insert_comm j b v]
  generalize w v = a at *
  generalize w (insert b v) = a1 at *
  generalize w (insert j v) = c at *
  generalize w (insert b (insert j v)) = c1 at *
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem pmPool {n P : ℕ} (b : Fin n) (row : Fin P ≃ {x : Finset (Fin n) // b ∉ x})
    (w : Finset (Fin n) → ℕ) (a a' : Fin P → ℕ) (N D : ℕ)
    (hlo : ∀ j, w (row j).val = a j) (hhi : ∀ j, w (insert b (row j).val) = a' j)
    (hsum : ∀ j, a j + a' j = N) :
    (∀ j, D ≤ pm w j) ↔ D ≤ ∑ j, min (a j) (a' j) := by
  have hN : ∀ x, b ∉ x → w x + w (insert b x) = N := by
    intro x hx
    have h1 := hlo (row.symm ⟨x, hx⟩)
    have h2 := hhi (row.symm ⟨x, hx⟩)
    have h3 := hsum (row.symm ⟨x, hx⟩)
    simp only [Equiv.apply_symm_apply] at h1 h2
    omega
  have himg : Finset.univ.image (fun j => (row j).val) = (Finset.univ.erase b).powerset := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      apply Finset.mem_powerset.mpr
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => (row j).property (e ▸ hy), Finset.mem_univ _⟩
    · intro hv
      have hb : b ∉ v := notIn hv
      exact ⟨row.symm ⟨v, hb⟩, by simp⟩
  have e : pm w b = ∑ j, min (a j) (a' j) := by
    unfold pm
    rw [← himg, Finset.sum_image (fun j _ k _ h => row.injective (Subtype.ext h))]
    simp only [hlo, hhi]
  constructor
  · intro h
    exact e ▸ h b
  · intro h j
    exact (e ▸ h).trans (pmLe w b j N hN)

theorem iccFilter (M N : ℕ) (h : M ≤ N) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ d, p d ↔ d ≤ M) :
    ((Finset.Icc 1 N).filter p).card = M := by
  have e : (Finset.Icc 1 N).filter p = Finset.Icc 1 M := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, hp]
    omega
  rw [e, Nat.card_Icc]
  omega

theorem minSumLe {P K : ℕ} (a a' : Fin P → ℕ) (h : ∀ j, a j ≤ K) : ∑ j, min (a j) (a' j) ≤ K * P := by
  calc ∑ j, min (a j) (a' j) ≤ ∑ _j : Fin P, K := Finset.sum_le_sum (fun j _ => (min_le_left _ _).trans (h j))
    _ = K * P := by simp [mul_comm]

theorem scoreCore [∀ Q : Prop, Decidable Q] (n : ℕ) (b : Fin n)
    (row : Fin (2^(n-1)) ≃ {x : Finset (Fin n) // b ∉ x}) (K : ℕ)
    (F : Fin (2^(n-1)) → Finset (Fin K)) (H : Finset (Fin K))
    (valid : ℕ → (Finset (Fin n) → ℕ) → Prop) (hv : ∀ D w, valid D w ↔ ∀ j, D ≤ pm w j) :
    let lo := fun j : Fin (2^(n-1)) => (row j).val
    let hi := fun j : Fin (2^(n-1)) => insert b (lo j)
    let block := fun c : Finset (Fin (2^(n-1))) => c.image lo ∪ (Finset.univ \ c).image hi
    let C := fun i : Fin K => Finset.univ.filter (fun j : Fin (2^(n-1)) => i ∈ F j)
    let w := fun x : Finset (Fin n) => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
    ((Finset.Icc 1 (K*2^(n-1))).filter (fun d => valid d w)).card =
      ∑ j, min (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ F j)).card
        (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card := by
  intro lo hi block C w
  have memLo : ∀ j c, lo j ∈ block c ↔ j ∈ c := by
    intro j c
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · have : k = j := row.injective (Subtype.ext e)
        exact this ▸ hk
      · have hb : b ∈ hi k := by simp [hi]
        rw [e] at hb
        exact absurd hb (row j).property
    · intro h
      exact Or.inl ⟨j, h, rfl⟩
  have memHi : ∀ j c, hi j ∈ block c ↔ j ∉ c := by
    intro j c
    simp only [block, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨k, hk, e⟩ | ⟨k, hk, e⟩)
      · have hb : b ∈ hi j := by simp [hi]
        rw [← e] at hb
        exact absurd hb (row k).property
      · have : lo k = lo j := by
          ext y
          have hk' := (row k).property
          have hj' := (row j).property
          have hy' := congrArg (fun z => y ∈ z) e
          simp only [hi, Finset.mem_insert, eq_iff_iff] at hy'
          by_cases hy : y = b
          · subst hy
            exact ⟨fun h => absurd h hk', fun h => absurd h hj'⟩
          · simpa [hy] using hy'
        have : k = j := row.injective (Subtype.ext this)
        exact this ▸ hk
    · intro h
      exact Or.inr ⟨j, h, rfl⟩
  have hlo : ∀ j, w (row j).val = (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ F j)).card := by
    intro j
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [memLo j (C i)]
    simp [C]
  have hhi : ∀ j, w (insert b (row j).val) = (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card := by
    intro j
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro i _
    rw [memHi j (C i)]
    simp [C]
  have hsum : ∀ j, (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ F j)).card +
      (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card = (Finset.univ.filter (fun i : Fin K => i ∉ H)).card := by
    intro j
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact h2.2 h1.2
  have hhi' : ∀ j, w (@insert _ _ (@Finset.instInsert _ (instDecidableEqFin n)) b (row j).val) =
      (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ F j)).card := by
    intro j
    refine Eq.trans ?_ (hhi j)
    congr 1
    ext y
    simp
  have key := fun D => pmPool b row w _ _ _ D hlo hhi' hsum
  apply iccFilter
  · apply minSumLe
    intro j
    exact (Finset.card_filter_le _ _).trans (by simp)
  · intro d
    rw [hv]
    exact key d

section Core
variable {P K : ℕ}

def psi (h s : ℕ) : ℕ := max s (h-1-s)

def val (X H : Finset (Fin K)) : ℕ :=
  min (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ X)).card (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ X)).card

def sc (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) : ℕ := ∑ j, val (F j) H

def cnt (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (S : Finset (Fin K)) : ℕ := (A.filter (fun j => F j = S)).card

def nu (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (S : Finset (Fin K)) : ℤ := (cnt A F S : ℤ) - cnt A G S

def sh (ν : Finset (Fin K) → ℤ) (T : Finset (Fin K)) : ℤ := ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), ν S

def gcl (ν : Finset (Fin K) → ℤ) (H U : Finset (Fin K)) : ℤ := ∑ S ∈ Finset.univ.filter (fun S => S ∩ H = U), ν S

def cc (h : ℕ) : ℤ := ∑ s ∈ Finset.range (h+1), (-1:ℤ)^(h-s) * ((h.choose s : ℕ) : ℤ) * ((max s (h-1-s) : ℕ) : ℤ)

def isBank (k : ℕ) (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) : Prop :=
  (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅

theorem arVal (k K h s u : ℕ) (hK : K = 2*k+1) (hs : s ≤ k) (hu : u + s = h + k) (huK : u ≤ K) :
    ((min (k - s) (K - u) : ℕ) : ℤ) = (k : ℤ) - ((max s (h-1-s) : ℕ) : ℤ) := by
  omega

theorem valForm (k : ℕ) (hK : K = 2*k+1) (X H : Finset (Fin K)) (hX : X.card = k) :
    (val X H : ℤ) = (k : ℤ) - (psi H.card (X ∩ H).card : ℤ) := by
  have e1 : Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∈ X) = X \ H := by
    ext i; simp [and_comm]
  have e2 : Finset.univ.filter (fun i : Fin K => i ∉ H ∧ i ∉ X) = Finset.univ \ (H ∪ X) := by
    ext i; simp
  have c1 : (X \ H).card + (X ∩ H).card = X.card := Finset.card_sdiff_add_card_inter X H
  have c2 : (Finset.univ \ (H ∪ X)).card = K - (H ∪ X).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have c3 : (H ∪ X).card + (H ∩ X).card = H.card + X.card := Finset.card_union_add_card_inter H X
  have c4 : (H ∪ X).card ≤ K := by
    have := Finset.card_le_univ (H ∪ X); simpa using this
  have c5 : H ∩ X = X ∩ H := Finset.inter_comm H X
  have c6 : (X ∩ H).card ≤ k := hX ▸ Finset.card_le_card Finset.inter_subset_left
  unfold val psi
  rw [e1, e2, c2]
  have hsd : (X \ H).card = k - (X ∩ H).card := by omega
  rw [hsd]
  rw [c5] at c3
  exact arVal k K H.card (X ∩ H).card (H ∪ X).card hK c6 (by omega) c4

theorem val0 (H : Finset (Fin K)) : val (∅ : Finset (Fin K)) H = 0 := by
  unfold val; simp

theorem fiber (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (f : Finset (Fin K) → ℤ) :
    ∑ j ∈ A, f (F j) = ∑ S, (cnt A F S : ℤ) * f S := by
  rw [← Finset.sum_fiberwise' A F f]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

theorem fiberDiff (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (f : Finset (Fin K) → ℤ) :
    ∑ j ∈ A, f (F j) - ∑ j ∈ A, f (G j) = ∑ S, nu A F G S * f S := by
  rw [fiber, fiber, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  unfold nu
  ring

theorem shNu (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) (T : Finset (Fin K)) :
    sh (nu A F G) T = ((A.filter (fun j => T ⊆ F j)).card : ℤ) - (A.filter (fun j => T ⊆ G j)).card := by
  unfold sh
  rw [Finset.sum_filter]
  rw [show (∑ S, if T ⊆ S then nu A F G S else 0) = ∑ S, nu A F G S * (if T ⊆ S then (1:ℤ) else 0) from by
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> simp]
  rw [← fiberDiff]
  simp [Finset.sum_boole]

theorem shEmpty (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K)) :
    sh (nu A F G) ∅ = 0 := by
  rw [shNu]
  simp

theorem scZ (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) (hF : isBank k A F)
    (H : Finset (Fin K)) :
    (sc F H : ℤ) = ∑ j ∈ A, ((k : ℤ) - (psi H.card (F j ∩ H).card : ℤ)) := by
  unfold sc
  push_cast
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · apply Finset.sum_congr rfl
    intro j hj
    exact valForm k hK (F j) H (hF.1 j hj)
  · intro j _ hj
    rw [hF.2 j hj, val0]
    rfl

theorem regroup (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K)) (φ : Finset (Fin K) → ℤ) :
    ∑ S, ν S * φ (S ∩ H) = ∑ U ∈ H.powerset, gcl ν H U * φ U := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := H.powerset) (g := fun S => S ∩ H)
    (fun S _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
  apply Finset.sum_congr rfl
  intro U _
  unfold gcl
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S hS
  simp only [Finset.mem_filter] at hS
  rw [hS.2]

theorem gclSplit (ν : Finset (Fin K) → ℤ) (R U : Finset (Fin K)) (u : Fin K) (hu : u ∈ R) (huU : u ∉ U)
    (hUR : U ⊆ R) : gcl ν (R.erase u) U = gcl ν R U + gcl ν R (insert u U) := by
  unfold gcl
  rw [← Finset.sum_union]
  · apply Finset.sum_congr
    · ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        by_cases hS : u ∈ S
        · right
          ext x
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hx : x = u
            · left; exact hx
            · right; rw [← h]; simp [h1, h2, hx]
          · rintro (hx | hx)
            · rw [hx]; exact ⟨hS, hu⟩
            · have : x ∈ S ∩ R.erase u := h ▸ hx
              simp at this
              exact ⟨this.1, this.2.2⟩
        · left
          ext x
          simp only [Finset.mem_inter]
          constructor
          · rintro ⟨h1, h2⟩
            have hx : x ≠ u := fun e => hS (e ▸ h1)
            rw [← h]; simp [h1, h2, hx]
          · intro hx
            have : x ∈ S ∩ R.erase u := h ▸ hx
            simp at this
            exact ⟨this.1, this.2.2⟩
      · rintro (h | h)
        · rw [← h]
          ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            refine ⟨h1, ?_, h3⟩
            intro hxu
            rw [hxu] at h1 h3
            have : u ∈ S ∩ R := Finset.mem_inter.mpr ⟨h1, h3⟩
            rw [h] at this
            exact huU this
        · ext x
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have : x ∈ S ∩ R := Finset.mem_inter.mpr ⟨h1, h3⟩
            rw [h] at this
            rcases Finset.mem_insert.mp this with e | e
            · exact absurd e h2
            · exact e
          · intro hx
            have : x ∈ insert u U := Finset.mem_insert_of_mem hx
            rw [← h] at this
            simp only [Finset.mem_inter] at this
            exact ⟨this.1, fun e => huU (e ▸ hx), this.2⟩
    · intro _ _; rfl
  · rw [Finset.disjoint_filter]
    intro S _ h1 h2
    have : u ∈ S ∩ R := by rw [h2]; exact Finset.mem_insert_self u U
    rw [h1] at this
    exact huU this

theorem gclTop (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K)) : gcl ν H H = sh ν H := by
  unfold gcl sh
  apply Finset.sum_congr
  · ext S; simp [Finset.inter_eq_right]
  · intro _ _; rfl

theorem gclZero (ν : Finset (Fin K) → ℤ) : ∀ (m : ℕ) (R U : Finset (Fin K)), (R \ U).card = m →
    (∀ T ⊆ R, sh ν T = 0) → U ⊆ R → gcl ν R U = 0 := by
  intro m
  induction m with
  | zero =>
    intro R U hm hz hUR
    have : R = U := by
      apply Finset.Subset.antisymm _ hUR
      intro x hx
      by_contra hxU
      have : x ∈ R \ U := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      rw [Finset.card_eq_zero.mp hm] at this
      exact absurd this (Finset.notMem_empty x)
    subst this
    rw [gclTop]
    exact hz R (Finset.Subset.refl R)
  | succ m ih =>
    intro R U hm hz hUR
    obtain ⟨u, hu⟩ : (R \ U).Nonempty := Finset.card_pos.mp (by omega)
    have hu1 := (Finset.mem_sdiff.mp hu).1
    have hu2 := (Finset.mem_sdiff.mp hu).2
    have split := gclSplit ν R U u hu1 hu2 hUR
    have a1 : gcl ν (R.erase u) U = 0 := by
      apply ih
      · have : (R.erase u) \ U = (R \ U).erase u := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem hu, hm]; rfl
      · intro T hT; exact hz T (hT.trans (Finset.erase_subset u R))
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hu2 (e ▸ hx), hUR hx⟩
    have a2 : gcl ν R (insert u U) = 0 := by
      apply ih
      · have : R \ insert u U = (R \ U).erase u := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [this, Finset.card_erase_of_mem hu, hm]; rfl
      · exact hz
      · exact Finset.insert_subset hu1 hUR
    rw [a1, a2] at split
    omega

theorem cls (ν : Finset (Fin K) → ℤ) (H : Finset (Fin K)) (hz : ∀ T ⊂ H, sh ν T = 0) :
    ∀ (m : ℕ) (U : Finset (Fin K)), (H \ U).card = m → U ⊆ H → gcl ν H U = (-1:ℤ)^m * sh ν H := by
  intro m
  induction m with
  | zero =>
    intro U hm hUH
    have : H = U := by
      apply Finset.Subset.antisymm _ hUH
      intro x hx
      by_contra hxU
      have : x ∈ H \ U := Finset.mem_sdiff.mpr ⟨hx, hxU⟩
      rw [Finset.card_eq_zero.mp hm] at this
      exact absurd this (Finset.notMem_empty x)
    subst this
    rw [gclTop]
    ring
  | succ m ih =>
    intro U hm hUH
    obtain ⟨u, hu⟩ : (H \ U).Nonempty := Finset.card_pos.mp (by omega)
    have hu1 := (Finset.mem_sdiff.mp hu).1
    have hu2 := (Finset.mem_sdiff.mp hu).2
    have split := gclSplit ν H U u hu1 hu2 hUH
    have a1 : gcl ν (H.erase u) U = 0 := by
      apply gclZero ν _ (H.erase u) U rfl
      · intro T hT
        apply hz T
        exact Finset.ssubset_of_subset_of_ssubset hT (Finset.erase_ssubset hu1)
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hu2 (e ▸ hx), hUH hx⟩
    have a2 : gcl ν H (insert u U) = (-1:ℤ)^m * sh ν H := by
      apply ih
      · have : H \ insert u U = (H \ U).erase u := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        rw [this, Finset.card_erase_of_mem hu, hm]; rfl
      · exact Finset.insert_subset hu1 hUH
    rw [a1, a2] at split
    rw [pow_succ]
    linarith

theorem diffMain (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (H : Finset (Fin K))
    (hz : ∀ T ⊂ H, sh (nu A F G) T = 0) :
    (sc F H : ℤ) - sc G H = -(sh (nu A F G) H * cc H.card) := by
  rw [scZ k hK A F hF, scZ k hK A G hG]
  have e : ∑ j ∈ A, ((k : ℤ) - (psi H.card (F j ∩ H).card : ℤ)) - ∑ j ∈ A, ((k : ℤ) - (psi H.card (G j ∩ H).card : ℤ))
      = -(∑ j ∈ A, (psi H.card (F j ∩ H).card : ℤ) - ∑ j ∈ A, (psi H.card (G j ∩ H).card : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring
  rw [e, fiberDiff A F G (fun S => (psi H.card (S ∩ H).card : ℤ))]
  rw [regroup (nu A F G) H (fun U => (psi H.card U.card : ℤ))]
  congr 1
  have e2 : ∀ U ∈ H.powerset, gcl (nu A F G) H U * (psi H.card U.card : ℤ) =
      sh (nu A F G) H * ((-1:ℤ)^(H.card - U.card) * (psi H.card U.card : ℤ)) := by
    intro U hU
    have hUH := Finset.mem_powerset.mp hU
    rw [cls (nu A F G) H hz (H.card - U.card) U (Finset.card_sdiff_of_subset hUH) hUH]
    ring
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_powerset_apply_card (fun m => (-1:ℤ)^(H.card - m) * (psi H.card m : ℤ))]
  unfold cc psi
  apply Finset.sum_congr rfl
  intro s _
  rw [nsmul_eq_mul]
  ring

end Core

section CoreD
variable {P K : ℕ}

theorem ccNe (h : ℕ) (hh : 1 ≤ h) : cc h ≠ 0 := CN.cNe h hh

theorem castEq (a b : ℕ) (h : (a : ℤ) - b = 0) : a = b := by omega

theorem strength (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ)
    (hb : ∀ H : Finset (Fin K), H.card < r → sc F H = sc G H) :
    ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0 := by
  intro T
  induction' hT : T.card using Nat.strong_induction_on with m ih generalizing T
  intro hm
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · have : T = ∅ := Finset.card_eq_zero.mp (hT.trans h0)
    subst this
    exact shEmpty A F G
  · have hz : ∀ T' ⊂ T, sh (nu A F G) T' = 0 := by
      intro T' hT'
      have hc := Finset.card_lt_card hT'
      exact ih T'.card (hT ▸ hc) T' rfl (by omega)
    have d := diffMain k hK A F G hF hG T hz
    rw [hb T (hT ▸ hm), sub_self] at d
    have hc := ccNe T.card (by omega)
    have : sh (nu A F G) T * cc T.card = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hc

theorem beforeOf (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0) :
    ∀ H : Finset (Fin K), H.card < r → sc F H = sc G H := by
  intro H hH
  have d := diffMain k hK A F G hF hG H (fun T hT => hz T ((Finset.card_lt_card hT).trans hH))
  rw [hz H hH, zero_mul, neg_zero] at d
  exact castEq _ _ d

theorem topIff (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ) (hr : 1 ≤ r)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0)
    (H : Finset (Fin K)) (hH : H.card = r) :
    sc F H = sc G H ↔ sh (nu A F G) H = 0 := by
  have d := diffMain k hK A F G hF hG H (fun T hT => hz T (hH ▸ Finset.card_lt_card hT))
  have hc := ccNe H.card (by omega)
  constructor
  · intro e
    rw [e, sub_self] at d
    have : sh (nu A F G) H * cc H.card = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hc
  · intro e
    rw [e, zero_mul, neg_zero] at d
    exact castEq _ _ d

theorem nuSupp (k : ℕ) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (S : Finset (Fin K)) (h : nu A F G S ≠ 0) : S.card = k := by
  unfold nu cnt at h
  by_cases h1 : (A.filter (fun j => F j = S)).Nonempty
  · obtain ⟨j, hj⟩ := h1
    simp only [Finset.mem_filter] at hj
    rw [← hj.2]
    exact hF.1 j hj.1
  · by_cases h2 : (A.filter (fun j => G j = S)).Nonempty
    · obtain ⟨j, hj⟩ := h2
      simp only [Finset.mem_filter] at hj
      rw [← hj.2]
      exact hG.1 j hj.1
    · rw [Finset.not_nonempty_iff_eq_empty] at h1 h2
      rw [h1, h2] at h
      simp at h

theorem countSub (T S' : Finset (Fin K)) (r : ℕ) (hT : T ⊆ S') (hTr : T.card ≤ r) :
    (Finset.univ.filter (fun S : Finset (Fin K) => T ⊆ S ∧ S.card = r ∧ S ⊆ S')).card =
      ((S' \ T).powersetCard (r - T.card)).card := by
  apply Finset.card_nbij' (fun S => S \ T) (fun U => U ∪ T)
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hS
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff hS.2.2 (Finset.Subset.refl T), ?_⟩
    rw [Finset.card_sdiff_of_subset hS.1, hS.2.1]
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have hdis : Disjoint U T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (Finset.mem_sdiff.mp (hU.1 hx)).2 hxT
    refine ⟨Finset.subset_union_right, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hU.2]
      omega
    · exact Finset.union_subset (hU.1.trans Finset.sdiff_subset) hT
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hS
    exact Finset.sdiff_union_of_subset hS.1
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hU
    have hdis : Disjoint U T := by
      rw [Finset.disjoint_left]
      intro x hx hxT
      exact (Finset.mem_sdiff.mp (hU.1 hx)).2 hxT
    exact Finset.union_sdiff_cancel_right hdis

def dl (ν : Finset (Fin K) → ℤ) (r : ℕ) (S : Finset (Fin K)) : ℤ := if S.card = r then sh ν S else 0

theorem dlStr (k r : ℕ) (ν : Finset (Fin K) → ℤ) (hν : ∀ S, ν S ≠ 0 → S.card = k)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh ν T = 0) :
    ∀ T : Finset (Fin K), T.card < r → ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), dl ν r S = 0 := by
  intro T hT
  have e1 : ∀ S', ((Finset.univ.filter (fun S : Finset (Fin K) => T ⊆ S ∧ S.card = r ∧ S ⊆ S')).card : ℤ) * ν S' =
      (((k - T.card).choose (r - T.card) : ℕ) : ℤ) * (if T ⊆ S' then ν S' else 0) := by
    intro S'
    by_cases h0 : ν S' = 0
    · simp [h0]
    · have hk := hν S' h0
      by_cases hTS : T ⊆ S'
      · rw [if_pos hTS, countSub T S' r hTS hT.le, Finset.card_powersetCard, Finset.card_sdiff_of_subset hTS, hk]
      · rw [if_neg hTS, mul_zero]
        have : Finset.univ.filter (fun S : Finset (Fin K) => T ⊆ S ∧ S.card = r ∧ S ⊆ S') = ∅ := by
          apply Finset.filter_false_of_mem
          intro S _ hS
          exact hTS (hS.1.trans hS.2.2)
        rw [this]
        simp
  calc ∑ S ∈ Finset.univ.filter (fun S => T ⊆ S), dl ν r S
      = ∑ S, ∑ S', (if (T ⊆ S ∧ S.card = r ∧ S ⊆ S') then ν S' else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro S _
        unfold dl sh
        rw [Finset.sum_filter]
        by_cases h1 : T ⊆ S <;> by_cases h2 : S.card = r <;> simp [h1, h2]
    _ = ∑ S', ∑ S, (if (T ⊆ S ∧ S.card = r ∧ S ⊆ S') then ν S' else 0) := Finset.sum_comm
    _ = ∑ S', ((Finset.univ.filter (fun S : Finset (Fin K) => T ⊆ S ∧ S.card = r ∧ S ⊆ S')).card : ℤ) * ν S' := by
        apply Finset.sum_congr rfl
        intro S' _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ S', (((k - T.card).choose (r - T.card) : ℕ) : ℤ) * (if T ⊆ S' then ν S' else 0) :=
        Finset.sum_congr rfl (fun S' _ => e1 S')
    _ = 0 := by
        rw [← Finset.mul_sum, ← Finset.sum_filter]
        have := hz T hT
        unfold sh at this
        rw [this, mul_zero]

def tog {α : Type} [DecidableEq α] (a : α) (U : Finset α) : Finset α := if a ∈ U then U.erase a else insert a U

theorem togTog {α : Type} [DecidableEq α] (a : α) (U : Finset α) : tog a (tog a U) = U := by
  unfold tog
  by_cases h : a ∈ U
  · simp [h, Finset.insert_erase h]
  · simp [h, Finset.erase_insert h]

theorem togSub {α : Type} [DecidableEq α] (X : Finset α) (a : α) (ha : a ∈ X) (U : Finset α) (hU : U ⊆ X) :
    tog a U ⊆ X := by
  unfold tog
  split_ifs
  · exact (Finset.erase_subset a U).trans hU
  · exact Finset.insert_subset ha hU

theorem togCard {α : Type} [DecidableEq α] (a : α) (U : Finset α) :
    (a ∈ U ∧ (tog a U).card + 1 = U.card) ∨ (a ∉ U ∧ (tog a U).card = U.card + 1) := by
  unfold tog
  by_cases h : a ∈ U
  · left; rw [if_pos h]; exact ⟨h, Finset.card_erase_add_one h⟩
  · right; rw [if_neg h]; exact ⟨h, Finset.card_insert_of_notMem h⟩

theorem halfQ {α : Type} [DecidableEq α] (X : Finset α) (a : α) (ha : a ∈ X) (Q : Finset α → Prop)
    [DecidablePred Q] (hQ : ∀ U ⊆ X, Q (tog a U) ↔ ¬ Q U) :
    (X.powerset.filter Q).card = 2^(X.card - 1) := by
  have c1 : (X.powerset.filter Q).card = (X.powerset.filter (fun U => ¬ Q U)).card := by
    apply Finset.card_nbij' (tog a) (tog a)
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hU ⊢
      exact ⟨togSub X a ha U hU.1, fun h => ((hQ U hU.1).mp h) hU.2⟩
    · intro U hU
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hU ⊢
      refine ⟨togSub X a ha U hU.1, ?_⟩
      exact (hQ U hU.1).mpr hU.2
    · intro U _; exact togTog a U
    · intro U _; exact togTog a U
  have c2 := Finset.card_filter_add_card_filter_not (s := X.powerset) Q
  rw [Finset.card_powerset] at c2
  have hn : 1 ≤ X.card := Finset.card_pos.mpr ⟨a, ha⟩
  have c3 : 2^X.card = 2 * 2^(X.card - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem bigA (k : ℕ) (hK : K = 2*k+1) (A : Finset (Fin P)) (F G : Fin P → Finset (Fin K))
    (hF : isBank k A F) (hG : isBank k A G) (r : ℕ) (hr : 1 ≤ r)
    (hz : ∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0)
    (H : Finset (Fin K)) (hH : H.card = r) (hne : sh (nu A F G) H ≠ 0) : 2^(r-1) ≤ A.card := by
  set d := sh (nu A F G) H with hd
  obtain ⟨a, ha⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
  let Q := fun U : Finset (Fin K) => 0 < (-1:ℤ)^(H.card - U.card) * d
  have hQ : ∀ U ⊆ H, Q (tog a U) ↔ ¬ Q U := by
    intro U hU
    have hsub := togSub H a ha U hU
    have hcU := Finset.card_le_card hU
    have hct := Finset.card_le_card hsub
    have flip : (-1:ℤ)^(H.card - (tog a U).card) = -((-1:ℤ)^(H.card - U.card)) := by
      rcases togCard a U with ⟨_, h⟩ | ⟨_, h⟩
      · rw [show H.card - (tog a U).card = (H.card - U.card) + 1 by omega, pow_succ]; ring
      · rw [show H.card - U.card = (H.card - (tog a U).card) + 1 by omega, pow_succ]; ring
    have hx : (-1:ℤ)^(H.card - U.card) * d ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hne
    simp only [Q, flip]
    constructor
    · intro h1 h2; linarith
    · intro h1
      have : (-1:ℤ)^(H.card - U.card) * d < 0 := lt_of_le_of_ne (not_lt.mp h1) hx
      linarith
  have hcard : (H.powerset.filter Q).card = 2^(r-1) := by rw [halfQ H a ha Q hQ, hH]
  have hsub : H.powerset.filter Q ⊆ A.image (fun j => F j ∩ H) := by
    intro U hU
    simp only [Finset.mem_filter, Finset.mem_powerset] at hU
    have hU' := hU.2
    simp only [Q] at hU'
    have g := cls (nu A F G) H (fun T hT => hz T (hH ▸ Finset.card_lt_card hT)) (H.card - U.card) U
      (Finset.card_sdiff_of_subset hU.1) hU.1
    rw [← hd] at g
    rw [← g] at hU'
    unfold gcl at hU'
    obtain ⟨S, hS, hpos⟩ : ∃ S ∈ Finset.univ.filter (fun S : Finset (Fin K) => S ∩ H = U), 0 < nu A F G S := by
      by_contra hc
      push_neg at hc
      have := Finset.sum_nonpos hc
      linarith
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hcnt : 0 < cnt A F S := by
      unfold nu at hpos
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcnt
    simp only [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, by rw [hj.2, hS]⟩
  calc 2^(r-1) = (H.powerset.filter Q).card := hcard.symm
    _ ≤ (A.image (fun j => F j ∩ H)).card := Finset.card_le_card hsub
    _ ≤ A.card := Finset.card_image_le

end CoreD

section Build
variable {P K : ℕ}

def boxE {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) : Finset (Finset (Fin K)) :=
  Finset.univ.image (fun s : Fin r → Bool => Finset.univ.image (fun i : Fin r => e (i, s i)))

def Tv {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (V : Finset (Fin r)) : Finset (Fin K) :=
  Finset.univ.image (fun i : Fin r => e (i, decide (i ∈ V)))

def ind (T Y : Finset (Fin K)) : ℤ := if T ⊆ Y then 1 else 0

def Dd {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z T : Finset (Fin K)) : ℤ :=
  ∑ V : Finset (Fin r), (-1:ℤ)^V.card * ind T (Tv e V ∪ Z)

theorem tvCard {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (s : Fin r → Bool) :
    (Finset.univ.image (fun i : Fin r => e (i, s i))).card = r := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j h
    have := e.injective h
    simp only [Prod.mk.injEq] at this
    exact this.1

theorem memX {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (V : Finset (Fin r)) (x : Fin K) :
    x ∈ Tv e V ∪ Z ↔ x ∈ Z ∨ ∃ i, e (i, decide (i ∈ V)) = x := by
  unfold Tv
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem eInX {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z)
    (V : Finset (Fin r)) (i : Fin r) (b : Bool) : e (i, b) ∈ Tv e V ∪ Z ↔ b = decide (i ∈ V) := by
  rw [memX]
  constructor
  · rintro (h | ⟨j, hj⟩)
    · exact absurd h (hZ _)
    · have := e.injective hj
      simp only [Prod.mk.injEq] at this
      rw [← this.1]; exact this.2.symm
  · intro h
    right
    exact ⟨i, by rw [h]⟩

theorem togMem {r : ℕ} (i j : Fin r) (hij : j ≠ i) (V : Finset (Fin r)) : (j ∈ tog i V ↔ j ∈ V) := by
  unfold tog
  split_ifs
  · simp [Finset.mem_erase, hij]
  · simp [Finset.mem_insert, hij]

theorem indTog {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z T : Finset (Fin K)) (i : Fin r)
    (h1 : e (i, true) ∉ T) (h0 : e (i, false) ∉ T) (V : Finset (Fin r)) :
    ind T (Tv e (tog i V) ∪ Z) = ind T (Tv e V ∪ Z) := by
  have key : ∀ W : Finset (Fin r), T ⊆ Tv e W ∪ Z → T ⊆ Tv e (tog i W) ∪ Z := by
    intro W hW x hx
    have hxW := hW hx
    rw [memX] at hxW ⊢
    rcases hxW with h | ⟨j, hj⟩
    · left; exact h
    · right
      have hji : j ≠ i := by
        rintro rfl
        cases hb : decide (j ∈ W)
        · rw [hb] at hj; exact h0 (hj ▸ hx)
        · rw [hb] at hj; exact h1 (hj ▸ hx)
      refine ⟨j, ?_⟩
      rw [← hj]
      congr 2
      exact decide_eq_decide.mpr (togMem i j hji W)
  unfold ind
  by_cases h : T ⊆ Tv e V ∪ Z
  · rw [if_pos (key V h), if_pos h]
  · have : ¬ T ⊆ Tv e (tog i V) ∪ Z := fun h' => h (by have := key _ h'; rwa [togTog] at this)
    rw [if_neg this, if_neg h]

theorem ddZero {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z T : Finset (Fin K)) (i : Fin r)
    (h1 : e (i, true) ∉ T) (h0 : e (i, false) ∉ T) : Dd e Z T = 0 := by
  have hs : Dd e Z T = -Dd e Z T := by
    unfold Dd
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' (tog i) (tog i)
    · intro V _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro V _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro V _; exact togTog i V
    · intro V _; exact togTog i V
    · intro V _
      rw [indTog e Z T i h1 h0 V]
      rcases togCard i V with ⟨_, h⟩ | ⟨_, h⟩
      · rw [← h, pow_succ]; ring
      · rw [h, pow_succ]; ring
  linarith

theorem untouched {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (T : Finset (Fin K)) (hT : T.card < r) :
    ∃ i, e (i, true) ∉ T ∧ e (i, false) ∉ T := by
  by_contra hc
  push_neg at hc
  have hb : ∀ i, ∃ b, e (i, b) ∈ T := by
    intro i
    by_cases h : e (i, true) ∈ T
    · exact ⟨true, h⟩
    · exact ⟨false, hc i h⟩
  choose s hs using hb
  have hsub : Finset.univ.image (fun i : Fin r => e (i, s i)) ⊆ T := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hs i
  have := Finset.card_le_card hsub
  rw [tvCard] at this
  omega

theorem ddBox {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z)
    (H : Finset (Fin K)) (hH : H.card = r) (hne : Dd e Z H ≠ 0) : H ∈ boxE e := by
  have hall : ∀ i, ∃ b, e (i, b) ∈ H := by
    intro i
    by_contra hc
    push_neg at hc
    exact hne (ddZero e Z H i (hc true) (hc false))
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin r), H ⊆ Tv e V ∪ Z := by
    by_contra hc
    push_neg at hc
    apply hne
    unfold Dd
    apply Finset.sum_eq_zero
    intro V _
    unfold ind
    rw [if_neg (hc V), mul_zero]
  have hT : Tv e V ⊆ H := by
    intro x hx
    unfold Tv at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb⟩ := hall i
    have := (eInX e Z hZ V i b).mp (hV hb)
    rw [← this]; exact hb
  have heq : Tv e V = H := Finset.eq_of_subset_of_card_le hT (by unfold Tv; rw [tvCard, hH])
  unfold boxE
  rw [Finset.mem_image]
  exact ⟨fun i => decide (i ∈ V), Finset.mem_univ _, heq⟩

theorem ddH0 {r : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z) :
    Dd e Z (Tv e ∅) = 1 := by
  unfold Dd
  rw [Finset.sum_eq_single (∅ : Finset (Fin r))]
  · unfold ind
    rw [if_pos Finset.subset_union_left]
    simp
  · intro V _ hV
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hV
    have : ¬ Tv e ∅ ⊆ Tv e V ∪ Z := by
      intro h
      have hx : e (i, false) ∈ Tv e ∅ := by
        unfold Tv
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp⟩
      have := (eInX e Z hZ V i false).mp (h hx)
      simp [hi] at this
    unfold ind
    rw [if_neg this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem xCard {r k : ℕ} (e : (Fin r × Bool) ↪ Fin K) (Z : Finset (Fin K)) (hZ : ∀ p, e p ∉ Z)
    (hZc : Z.card = k - r) (hrk : r ≤ k) (V : Finset (Fin r)) : (Tv e V ∪ Z).card = k := by
  rw [Finset.card_union_of_disjoint]
  · unfold Tv; rw [tvCard, hZc]; omega
  · rw [Finset.disjoint_left]
    intro x hx hxZ
    unfold Tv at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hZ _ hxZ

theorem evCard (r : ℕ) (hr : 1 ≤ r) :
    ((Finset.univ : Finset (Finset (Fin r))).filter (fun V => Even V.card)).card = 2^(r-1) := by
  have a0 : (⟨0, by omega⟩ : Fin r) ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ _
  have h := halfQ (Finset.univ : Finset (Fin r)) ⟨0, by omega⟩ a0 (fun V => Even V.card) (by
    intro U _
    rcases togCard (⟨0, by omega⟩ : Fin r) U with ⟨_, h⟩ | ⟨_, h⟩
    · rw [← h, Nat.even_add_one, not_not]
    · rw [h, Nat.even_add_one])
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

theorem sumSplitSign {r : ℕ} (g : Finset (Fin r) → ℤ) :
    ∑ V : Finset (Fin r), (-1:ℤ)^V.card * g V =
      ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => Even V.card), g V -
      ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), g V := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun V : Finset (Fin r) => Even V.card)]
  have e1 : ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => Even V.card), (-1:ℤ)^V.card * g V =
      ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => Even V.card), g V := by
    apply Finset.sum_congr rfl
    intro V hV
    simp only [Finset.mem_filter] at hV
    rw [hV.2.neg_one_pow, one_mul]
  have e2 : ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), (-1:ℤ)^V.card * g V =
      -∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), g V := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro V hV
    simp only [Finset.mem_filter] at hV
    rw [(Nat.not_even_iff_odd.mp hV.2).neg_one_pow]
    ring
  rw [e1, e2]
  ring

theorem build (k r : ℕ) (hK : K = 2*k+1) (hr : 1 ≤ r) (hrk : r ≤ k) (e : (Fin r × Bool) ↪ Fin K)
    (A : Finset (Fin P)) (hA : 2^(r-1) ≤ A.card) :
    ∃ F G : Fin P → Finset (Fin K), isBank k A F ∧ isBank k A G ∧
      (∀ T : Finset (Fin K), T.card < r → sh (nu A F G) T = 0) ∧
      (∀ H : Finset (Fin K), H.card = r → sh (nu A F G) H ≠ 0 → H ∈ boxE e) ∧
      sh (nu A F G) (Tv e ∅) ≠ 0 := by
  obtain ⟨Z, hZs, hZc⟩ : ∃ Z ⊆ Finset.univ \ Finset.univ.image e, Z.card = k - r := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    omega
  have hZ : ∀ p, e p ∉ Z := by
    intro p hp
    have := hZs hp
    simp at this
  set Ev := (Finset.univ : Finset (Finset (Fin r))).filter (fun V => Even V.card) with hEv
  have hEvc := evCard r hr
  obtain ⟨A', hA's, hA'c⟩ := Finset.exists_subset_card_eq hA
  have hcardEq : Fintype.card A' = Fintype.card Ev := by
    rw [Fintype.card_coe, Fintype.card_coe, hA'c, ← hEvc]
  let β : A' ≃ Ev := Fintype.equivOfCardEq hcardEq
  let a0 : Fin r := ⟨0, by omega⟩
  let X := fun V : Finset (Fin r) => Tv e V ∪ Z
  let F := fun j : Fin P => if h : j ∈ A' then X (β ⟨j, h⟩).1 else if j ∈ A then X ∅ else ∅
  let G := fun j : Fin P => if h : j ∈ A' then X (tog a0 (β ⟨j, h⟩).1) else if j ∈ A then X ∅ else ∅
  have hFb : isBank k A F := by
    constructor
    · intro j hj
      simp only [F]
      split_ifs
      · exact xCard e Z hZ hZc hrk _
      · exact xCard e Z hZ hZc hrk _
    · intro j hj
      simp only [F]
      have : j ∉ A' := fun h => hj (hA's h)
      rw [dif_neg this, if_neg hj]
  have hGb : isBank k A G := by
    constructor
    · intro j hj
      simp only [G]
      split_ifs
      · exact xCard e Z hZ hZc hrk _
      · exact xCard e Z hZ hZc hrk _
    · intro j hj
      simp only [G]
      have : j ∉ A' := fun h => hj (hA's h)
      rw [dif_neg this, if_neg hj]
  have hsh : ∀ T, sh (nu A F G) T = Dd e Z T := by
    intro T
    rw [shNu, Finset.card_filter, Finset.card_filter]
    push_cast
    rw [← Finset.sum_sdiff hA's, ← Finset.sum_sdiff hA's (f := fun j => if T ⊆ G j then (1:ℤ) else 0)]
    have rest : ∑ j ∈ A \ A', (if T ⊆ F j then (1:ℤ) else 0) = ∑ j ∈ A \ A', (if T ⊆ G j then (1:ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h1 : j ∉ A' := (Finset.mem_sdiff.mp hj).2
      simp only [F, G, dif_neg h1]
    rw [rest]
    have mainF : ∑ j ∈ A', (if T ⊆ F j then (1:ℤ) else 0) = ∑ V ∈ Ev, ind T (X V) := by
      rw [← Finset.sum_coe_sort A', ← Finset.sum_coe_sort Ev]
      rw [← Equiv.sum_comp β (fun V => ind T (X V.1))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [F, dif_pos j.2]
      rfl
    have mainG : ∑ j ∈ A', (if T ⊆ G j then (1:ℤ) else 0) = ∑ V ∈ Ev, ind T (X (tog a0 V)) := by
      rw [← Finset.sum_coe_sort A', ← Finset.sum_coe_sort Ev]
      rw [← Equiv.sum_comp β (fun V => ind T (X (tog a0 V.1)))]
      apply Finset.sum_congr rfl
      intro j _
      simp only [G, dif_pos j.2]
      rfl
    have odd : ∑ V ∈ Ev, ind T (X (tog a0 V)) =
        ∑ V ∈ Finset.univ.filter (fun V : Finset (Fin r) => ¬ Even V.card), ind T (X V) := by
      apply Finset.sum_nbij' (tog a0) (tog a0)
      · intro V hV
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Ev] at hV ⊢
        rcases togCard a0 V with ⟨_, h⟩ | ⟨_, h⟩
        · rw [← h, Nat.even_add_one] at hV; exact hV
        · rw [h, Nat.even_add_one, not_not]; exact hV
      · intro V hV
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Ev] at hV ⊢
        rcases togCard a0 V with ⟨_, h⟩ | ⟨_, h⟩
        · rw [← h, Nat.even_add_one, not_not] at hV; exact hV
        · rw [h, Nat.even_add_one]; exact hV
      · intro V _; exact togTog a0 V
      · intro V _; exact togTog a0 V
      · intro V _; rfl
    have : ∀ (x y z : ℤ), (z + x) - (z + y) = x - y := by intros; ring
    rw [this, mainF, mainG, odd]
    unfold Dd
    rw [sumSplitSign]
  refine ⟨F, G, hFb, hGb, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨i, h1, h0⟩ := untouched e T hT
    rw [hsh]
    exact ddZero e Z T i h1 h0
  · intro H hH hne
    rw [hsh] at hne
    exact ddBox e Z hZ H hH hne
  · rw [hsh, ddH0 e Z hZ]
    norm_num

end Build

section Final
variable {P K : ℕ}

def hitsC (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K))) : ℕ :=
  (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card

def errC (F : Fin P → Finset (Fin K)) (Q : List (Finset (Fin K))) (y : Fin Q.length → ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin Q.length => sc F (Q.get j) ≠ y j)).card

def befC (r : ℕ) (F G : Fin P → Finset (Fin K)) : Prop := ∀ H : Finset (Fin K), H.card < r → sc F H = sc G H

def recC (k r : ℕ) (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (t : ℕ) : Prop :=
  ∀ F G : Fin P → Finset (Fin K), isBank k A F → isBank k A G → befC r F G → ∀ y : Fin Q.length → ℕ,
    errC F Q y ≤ t → errC G Q y ≤ t → ∀ H ∈ (Finset.univ : Finset (Fin K)).powersetCard r, sc F H = sc G H

theorem hitsLow (r a : ℕ) (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K)))
    (hV : V ⊆ (Finset.univ : Finset (Fin K)).powersetCard r)
    (ha : ∀ H ∈ (Finset.univ : Finset (Fin K)).powersetCard r, a ≤ hitsC Q {H}) :
    a * V.card ≤ hitsC Q V := by
  have e : hitsC Q V = ∑ H ∈ V, hitsC Q {H} := by
    unfold hitsC
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j => Q.get j) (t := V)]
    · apply Finset.sum_congr rfl
      intro H hH
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨h ▸ hH, h⟩
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
  rw [e, mul_comm]
  have := Finset.card_nsmul_le_sum V (fun H => hitsC Q {H}) a (fun H hH => ha H (hV hH))
  simpa using this

theorem arF1 (a t m : ℕ) (h1 : 2*t < a*(m+1)) (h2 : a*(m+1) ≤ t + t) : False := by omega

theorem arF2 (t c c1 : ℕ) (hc : c ≤ 2*t) (h1 : c1 = min t c) : c - c1 ≤ t ∧ c1 ≤ t ∧ c1 ≤ c := by omega

theorem coreMain (k r : ℕ) (hK : K = 2*k+1) (hr : 1 ≤ r) (hrk : r ≤ k)
    (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (a t : ℕ) (ha : 0 < a)
    (hQ : ∀ H ∈ Q, H ∈ (Finset.univ : Finset (Fin K)).powersetCard r)
    (hhit : ∀ H ∈ (Finset.univ : Finset (Fin K)).powersetCard r, a ≤ hitsC Q {H})
    (hta : 2*t < a*(2^r+1)) :
    recC k r A Q t ↔ A.card < 2^(r-1) ∨ ∀ e : (Fin r × Bool) ↪ Fin K, 2*t < hitsC Q (boxE e) := by
  have hQc : ∀ j : Fin Q.length, (Q.get j).card = r := by
    intro j
    have := hQ (Q.get j) (List.get_mem Q j)
    exact (Finset.mem_powersetCard.mp this).2
  constructor
  · intro hrec
    by_contra hcon
    push_neg at hcon
    obtain ⟨hA, e, he⟩ := hcon
    obtain ⟨F, G, hF, hG, hz, hin, hne0⟩ := build k r hK hr hrk e A hA
    have hbef : befC r F G := beforeOf k hK A F G hF hG r hz
    set J := Finset.univ.filter (fun j : Fin Q.length => sc F (Q.get j) ≠ sc G (Q.get j)) with hJ
    have hJb : J.card ≤ 2*t := by
      refine le_trans (Finset.card_le_card ?_) he
      intro j hj
      simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply hin _ (hQc j)
      intro h0
      exact hj ((topIff k hK A F G hF hG r hr hz _ (hQc j)).mpr h0)
    obtain ⟨J1, hJ1s, hJ1c⟩ := Finset.exists_subset_card_eq (show min t J.card ≤ J.card from min_le_right _ _)
    have ar := arF2 t J.card J1.card hJb hJ1c
    let y := fun j : Fin Q.length => if j ∈ J1 then sc G (Q.get j) else sc F (Q.get j)
    have hyF : errC F Q y ≤ t := by
      refine le_trans (Finset.card_le_card ?_) ar.2.1
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hj
      by_contra hc
      rw [if_neg hc] at hj
      exact hj rfl
    have hyG : errC G Q y ≤ t := by
      refine le_trans (Finset.card_le_card (t := J \ J1) ?_) ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y] at hj
        by_cases hc : j ∈ J1
        · rw [if_pos hc] at hj; exact absurd rfl hj
        · rw [if_neg hc] at hj
          refine Finset.mem_sdiff.mpr ⟨?_, hc⟩
          simp only [hJ, Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h => hj h.symm
      · rw [Finset.card_sdiff_of_subset hJ1s]; exact ar.1
    have hH0 : Tv e ∅ ∈ (Finset.univ : Finset (Fin K)).powersetCard r := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by unfold Tv; exact tvCard e _⟩
    have := hrec F G hF hG hbef y hyF hyG _ hH0
    exact hne0 ((topIff k hK A F G hF hG r hr hz _ (Finset.mem_powersetCard.mp hH0).2).mp this)
  · intro hdisj F G hF hG hbef y hyF hyG H hH
    by_contra hne
    have hz := strength k hK A F G hF hG r hbef
    have hHc := (Finset.mem_powersetCard.mp hH).2
    have hsh : sh (nu A F G) H ≠ 0 := fun h0 => hne ((topIff k hK A F G hF hG r hr hz H hHc).mpr h0)
    rcases hdisj with hA | hbox
    · have := bigA k hK A F G hF hG r hr hz H hHc hsh
      omega
    · set δ := dl (nu A F G) r with hδ
      have hδc : ∀ S, δ S ≠ 0 → S.card = r := by
        intro S hS
        simp only [hδ, dl] at hS
        by_contra hc
        rw [if_neg hc] at hS
        exact hS rfl
      have hδs := dlStr k r (nu A F G) (nuSupp k A F G hF hG) hz
      have hδH : δ H ≠ 0 := by simp only [hδ, dl, if_pos hHc]; exact hsh
      obtain ⟨b1, b2⟩ := BX.boxOf δ hδc hδs H hδH
      set supp := Finset.univ.filter (fun S => δ S ≠ 0) with hsupp
      have hsuppE : supp ⊆ (Finset.univ : Finset (Fin K)).powersetCard r := by
        intro S hS
        simp only [hsupp, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hδc S hS⟩
      have hhs : hitsC Q supp ≤ t + t := by
        unfold hitsC
        refine le_trans (Finset.card_le_card (t := (Finset.univ.filter (fun j : Fin Q.length => sc F (Q.get j) ≠ y j)) ∪
          (Finset.univ.filter (fun j : Fin Q.length => sc G (Q.get j) ≠ y j))) ?_) ?_
        · intro j hj
          simp only [hsupp, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have h1 : sh (nu A F G) (Q.get j) ≠ 0 := by
            simp only [hδ, dl, if_pos (hQc j)] at hj; exact hj
          have h2 : sc F (Q.get j) ≠ sc G (Q.get j) := fun h => h1 ((topIff k hK A F G hF hG r hr hz _ (hQc j)).mp h)
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra hc
          push_neg at hc
          exact h2 (hc.1.trans hc.2.symm)
        · exact (Finset.card_union_le _ _).trans (Nat.add_le_add hyF hyG)
      have hlow := hitsLow r a Q supp hsuppE hhit
      by_cases hc : supp.card = 2^r
      · obtain ⟨e, he⟩ := b2 hc
        have := hbox e
        have hb : boxE e = supp := by unfold boxE; exact he.symm
        rw [hb] at this
        omega
      · have hge : 2^r + 1 ≤ supp.card := by omega
        have := Nat.mul_le_mul_left a hge
        exact arF1 a t (2^r) hta (this.trans (hlow.trans hhs))

end Final
end PEqualNP.Outside.L_meta_60491

theorem PEqualNP.Outside.L_meta_60491 : ∀ n : Nat,
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : W) => !(bit i x)
  let raw : Finset (W → Bool) := {fun _ => false,fun _ => true} ∪ Finset.univ.image bit
  let need := Finset.univ.image neg
  let keeps := fun A : Finset W => ∀ (S : W) (p : Nat),
    let L := (raw ∪ S.image neg).toList
    (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
      C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ f ∈ need, ∃ j < L.length+C.size,
        ∀ x ∈ A, (C.wires (L.map (fun g => g x))).getD j false = f x) ↔
    (∀ i : Fin n, i ∈ S) ∧ n-S.card ≤ p
  let valid := fun (D : Nat) (w : W → Nat) =>
    ∀ lost : W → Nat, (∑ x, lost x) < D →
      keeps (Finset.univ.filter (fun x => lost x < w x))

  ∀ b : Fin n,
    let P := 2^(n-1)
    ∀ row : Fin P ≃ {x : W // b ∉ x},
      let lo := fun j : Fin P => (row j).val
      let hi := fun j : Fin P => insert b (lo j)
      let block := fun c : Finset (Fin P) => c.image lo ∪ (Finset.univ \ c).image hi
      ∀ k r : Nat, 1 ≤ r → r ≤ k →
        let K := 2*k+1
        let E := (Finset.univ : Finset (Fin K)).powersetCard r
        let bank := fun (A : Finset (Fin P)) (F : Fin P → Finset (Fin K)) =>
          (∀ j ∈ A, (F j).card = k) ∧ ∀ j : Fin P, j ∉ A → F j = ∅
        let score := fun (F : Fin P → Finset (Fin K)) (H : Finset (Fin K)) =>
          let C := fun i : Fin K => Finset.univ.filter (fun j : Fin P => i ∈ F j)
          let w := fun x : W => (Finset.univ.filter (fun i : Fin K => i ∉ H ∧ x ∈ block (C i))).card
          ((Finset.Icc 1 (K*P)).filter (fun d => valid d w)).card
        let before := fun (F G : Fin P → Finset (Fin K)) =>
          ∀ H : Finset (Fin K), H.card < r → score F H = score G H
        let box := fun e : (Fin r × Bool) ↪ Fin K =>
          Finset.univ.image (fun s : Fin r → Bool =>
            Finset.univ.image (fun i : Fin r => e (i, s i)))
        let hits := fun (Q : List (Finset (Fin K))) (V : Finset (Finset (Fin K))) =>
          (Finset.univ.filter (fun j : Fin Q.length => Q.get j ∈ V)).card
        let errors := fun (F : Fin P → Finset (Fin K)) (Q : List (Finset (Fin K)))
            (y : Fin Q.length → Nat) =>
          (Finset.univ.filter (fun j : Fin Q.length => score F (Q.get j) ≠ y j)).card
        let recovers := fun (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (t : Nat) =>
          ∀ F G, bank A F → bank A G → before F G → ∀ y : Fin Q.length → Nat,
            errors F Q y ≤ t → errors G Q y ≤ t → ∀ H ∈ E, score F H = score G H
        ∀ (A : Finset (Fin P)) (Q : List (Finset (Fin K))) (a t : Nat),
          0 < a → (∀ H ∈ Q, H ∈ E) → (∀ H ∈ E, a ≤ hits Q {H}) →
          2*t < a*(2^r+1) →
            (recovers A Q t ↔ A.card < 2^(r-1) ∨
              ∀ e : (Fin r × Bool) ↪ Fin K, 2*t < hits Q (box e)) := by
  intro n W bit neg raw need keeps valid b P row lo hi block k r hr hrk K E bank score before box hits errors recovers A Q a t ha hQ hhit hta
  have hvalid : ∀ D w, valid D w ↔ ∀ j, D ≤ PEqualNP.Outside.L_meta_60491.pm w j := fun D w => PEqualNP.Outside.L_meta_60491.validIff n w D
  have hscore : ∀ F H, score F H = PEqualNP.Outside.L_meta_60491.sc F H := by
    intro F H
    have h1 := @PEqualNP.Outside.L_meta_60491.scoreCore Classical.propDecidable n b row K F H valid hvalid
    refine h1.trans ?_
    unfold PEqualNP.Outside.L_meta_60491.sc PEqualNP.Outside.L_meta_60491.val
    congr!
  have hhits : ∀ V, hits Q V = PEqualNP.Outside.L_meta_60491.hitsC Q V := by
    intro V
    unfold PEqualNP.Outside.L_meta_60491.hitsC
    congr!
  have herr : ∀ F y, errors F Q y = PEqualNP.Outside.L_meta_60491.errC F Q y := by
    intro F y
    unfold PEqualNP.Outside.L_meta_60491.errC
    simp only [errors, hscore]
  have hbox : ∀ e, box e = PEqualNP.Outside.L_meta_60491.boxE e := by
    intro e
    unfold PEqualNP.Outside.L_meta_60491.boxE
    congr!
  have hrec : recovers A Q t ↔ PEqualNP.Outside.L_meta_60491.recC k r A Q t := by
    unfold PEqualNP.Outside.L_meta_60491.recC PEqualNP.Outside.L_meta_60491.befC PEqualNP.Outside.L_meta_60491.isBank
    simp only [recovers, bank, before, hscore, herr, E]
  rw [hrec]
  simp only [hbox, hhits]
  exact PEqualNP.Outside.L_meta_60491.coreMain k r rfl hr hrk A Q a t ha hQ (fun H hH => (hhits {H}) ▸ hhit H hH) hta
