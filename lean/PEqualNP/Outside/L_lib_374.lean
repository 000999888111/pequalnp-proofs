import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_374

lemma z2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

lemma back (m : ℕ) (S : Finset (Fin m → ZMod 2)) (hodd : Odd S.card) (hsum : S.sum id = 0)
    (a : Fin m → ZMod 2) : ∃ v ∈ S, dotProduct a v = 0 := by
  by_contra hne
  push Not at hne
  have h1 : ∀ v ∈ S, dotProduct a v = 1 := fun v hv => (z2 _).resolve_left (hne v hv)
  have h2 : dotProduct a (∑ v ∈ S, id v) = ∑ v ∈ S, dotProduct a (id v) := dotProduct_sum a S id
  rw [hsum, dotProduct_zero] at h2
  have h4 : ∑ v ∈ S, dotProduct a (id v) = ∑ v ∈ S, (1 : ZMod 2) :=
    Finset.sum_congr rfl h1
  rw [h4, Finset.sum_const, nsmul_one, ZMod.natCast_eq_one_iff_odd.2 hodd] at h2
  exact zero_ne_one h2

lemma fwd (m : ℕ) (V : Finset (Fin m → ZMod 2))
    (h : ∀ a : Fin m → ZMod 2, ∃ v ∈ V, dotProduct a v = 0) :
    ∃ S : Finset (Fin m → ZMod 2), S ⊆ V ∧ Odd S.card ∧ S.card ≤ m + 1 ∧ S.sum id = 0 := by
  classical
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_linearIndependent (ZMod 2)
    ((fun v : Fin m → ZMod 2 => ((1 : ZMod 2), v)) '' (V : Set (Fin m → ZMod 2)))
  have hfin : b.Finite := (V.finite_toSet.image _).subset hb1
  have hmem : ((1 : ZMod 2), (0 : Fin m → ZMod 2)) ∈ Submodule.span (ZMod 2) b := by
    by_contra hnot
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hker : ∀ v ∈ V, f ((1 : ZMod 2), v) = 0 := by
      intro v hv
      have h1 : f ((1 : ZMod 2), v) ∈ (Submodule.span (ZMod 2) b).map f :=
        Submodule.mem_map_of_mem (by
          rw [hb2]
          exact Submodule.subset_span ⟨v, hv, rfl⟩)
      rw [hf2] at h1
      exact (Submodule.mem_bot _).1 h1
    have hf10 : f ((1 : ZMod 2), (0 : Fin m → ZMod 2)) = 1 := (z2 _).resolve_left hf1
    obtain ⟨v, hv, hv0⟩ := h (fun i =>
      (f.comp (LinearMap.inr (ZMod 2) (ZMod 2) (Fin m → ZMod 2))) (fun j => if i = j then 1 else 0))
    have h2 := hker v hv
    have h4 : (f.comp (LinearMap.inr (ZMod 2) (ZMod 2) (Fin m → ZMod 2))) v = 0 := by
      rw [LinearMap.pi_apply_eq_sum_univ]
      refine Eq.trans ?_ hv0
      simp only [dotProduct, smul_eq_mul]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    have e : ((1 : ZMod 2), v) = ((1 : ZMod 2), (0 : Fin m → ZMod 2))
        + (LinearMap.inr (ZMod 2) (ZMod 2) (Fin m → ZMod 2)) v := by simp
    rw [LinearMap.comp_apply] at h4
    rw [e, map_add, h4, add_zero, hf10] at h2
    exact one_ne_zero h2
  rw [← hfin.coe_toFinset] at hmem
  obtain ⟨c, hc1, hc2⟩ := Submodule.mem_span_finset.1 hmem
  have hT : ∑ x ∈ hfin.toFinset.filter (fun x => c x ≠ 0), x
      = ((1 : ZMod 2), (0 : Fin m → ZMod 2)) := by
    rw [← hc2, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rcases z2 (c x) with h0 | h0
    · simp [h0]
    · simp [h0]
  have hel : ∀ x ∈ hfin.toFinset.filter (fun x => c x ≠ 0), x.1 = 1 ∧ x.2 ∈ V := by
    intro x hx
    have hxb : x ∈ b := hfin.mem_toFinset.1 (Finset.mem_filter.1 hx).1
    obtain ⟨v, hv, rfl⟩ := hb1 hxb
    exact ⟨rfl, hv⟩
  have hinj : ∀ x ∈ hfin.toFinset.filter (fun x => c x ≠ 0),
      ∀ y ∈ hfin.toFinset.filter (fun x => c x ≠ 0), x.2 = y.2 → x = y := by
    intro x hx y hy hxy
    exact Prod.ext ((hel x hx).1.trans (hel y hy).1.symm) hxy
  refine ⟨(hfin.toFinset.filter (fun x => c x ≠ 0)).image Prod.snd, ?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    exact (hel x hx).2
  · rw [Finset.card_image_of_injOn hinj]
    have h5 := congrArg (AddMonoidHom.fst (ZMod 2) (Fin m → ZMod 2)) hT
    rw [map_sum] at h5
    simp only [AddMonoidHom.coe_fst] at h5
    rw [Finset.sum_congr rfl (fun x hx => (hel x hx).1), Finset.sum_const, nsmul_one] at h5
    exact ZMod.natCast_eq_one_iff_odd.1 h5
  · rw [Finset.card_image_of_injOn hinj]
    haveI := hfin.fintype
    have h1 := finrank_span_set_eq_card (R := ZMod 2) (s := b) hb3
    have h2 : hfin.toFinset = b.toFinset := by
      ext x
      simp
    have h3 := Submodule.finrank_le (Submodule.span (ZMod 2) b)
    have hfr : Module.finrank (ZMod 2) (ZMod 2 × (Fin m → ZMod 2)) = m + 1 := by
      simp [add_comm]
    have h6 := Finset.card_filter_le hfin.toFinset (fun x => c x ≠ 0)
    have h7 : hfin.toFinset.card = b.toFinset.card := by rw [h2]
    omega
  · rw [Finset.sum_image hinj]
    have h5 := congrArg (AddMonoidHom.snd (ZMod 2) (Fin m → ZMod 2)) hT
    rw [map_sum] at h5
    simpa only [AddMonoidHom.coe_snd, id] using h5

def chi (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

lemma chi_add : ∀ u v : ZMod 2, chi (u + v) = chi u * chi v := by decide

lemma chi_add1 : ∀ u : ZMod 2, chi (u + 1) = -chi u := by decide

lemma chi_ne : ∀ u v : ZMod 2, u ≠ v → chi u = -chi v := by decide

lemma chi_ne0 : ∀ u : ZMod 2, chi u ≠ 0 := by decide

lemma ite_chi : ∀ u v : ZMod 2, (if u = v then (1 : ℤ) else -1) = chi u * chi v := by decide

lemma add0 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide

lemma orth (n : ℕ) (z : Fin n → ZMod 2) (hz : z ≠ 0) :
    ∑ t : Fin n → ZMod 2, chi (dotProduct t z) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  have hi1 : z i = 1 := (z2 _).resolve_left hi
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ZMod 2, dotProduct p z = 1 :=
    ⟨Pi.single i 1, by rw [single_dotProduct, one_mul, hi1]⟩
  have h1 : ∑ t : Fin n → ZMod 2, chi (dotProduct (t + p) z)
      = ∑ t : Fin n → ZMod 2, chi (dotProduct t z) :=
    Fintype.sum_equiv (Equiv.addRight p) _ _ (fun t => rfl)
  have h2 : ∀ t : Fin n → ZMod 2,
      chi (dotProduct (t + p) z) = -chi (dotProduct t z) := by
    intro t
    rw [add_dotProduct, hp, chi_add1]
  rw [Finset.sum_congr rfl (fun t _ => h2 t), Finset.sum_neg_distrib] at h1
  omega

lemma inv (n : ℕ) (s : (Fin n → ZMod 2) → ℤ) (y : Fin n → ZMod 2) :
    ∑ t : Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, s x * chi (dotProduct t x))
      * chi (dotProduct t y) = 2 ^ n * s y := by
  have h1 : ∀ x : Fin n → ZMod 2,
      ∑ t : Fin n → ZMod 2, chi (dotProduct t x) * chi (dotProduct t y)
        = if x = y then 2 ^ n else 0 := by
    intro x
    have h2 : ∀ t : Fin n → ZMod 2,
        chi (dotProduct t x) * chi (dotProduct t y) = chi (dotProduct t (x + y)) := by
      intro t
      rw [dotProduct_add, chi_add]
    rw [Finset.sum_congr rfl (fun t _ => h2 t)]
    split_ifs with hxy
    · subst hxy
      have hxx : x + x = 0 := by
        ext i
        exact CharTwo.add_self_eq_zero (x i)
      have h3 : ∀ t : Fin n → ZMod 2, chi (dotProduct t (x + x)) = 1 := by
        intro t
        rw [hxx, dotProduct_zero]
        rfl
      rw [Finset.sum_congr rfl (fun t _ => h3 t)]
      simp
    · apply orth
      intro h0
      apply hxy
      ext i
      exact add0 _ _ (congrFun h0 i)
  calc ∑ t : Fin n → ZMod 2, (∑ x : Fin n → ZMod 2, s x * chi (dotProduct t x))
        * chi (dotProduct t y)
      = ∑ t : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2,
          s x * (chi (dotProduct t x) * chi (dotProduct t y)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = ∑ x : Fin n → ZMod 2, ∑ t : Fin n → ZMod 2,
          s x * (chi (dotProduct t x) * chi (dotProduct t y)) := Finset.sum_comm
    _ = ∑ x : Fin n → ZMod 2, s x * (if x = y then 2 ^ n else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum, h1]
    _ = 2 ^ n * s y := by
        simp [mul_comm]

lemma A (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (d t : Fin n → ZMod 2)
    (hno : ∀ x, f (x + d) ≠ f x) (htd : dotProduct t d = 0) :
    (∑ x : Fin n → ZMod 2, if f x = dotProduct t x then (1 : ℤ) else -1) = 0 := by
  rw [Finset.sum_congr rfl (fun x _ => ite_chi (f x) (dotProduct t x))]
  have h1 : ∑ x : Fin n → ZMod 2, chi (f x) * chi (dotProduct t x)
      = ∑ x : Fin n → ZMod 2, chi (f (x + d)) * chi (dotProduct t (x + d)) :=
    (Equiv.sum_comp (Equiv.addRight d) (fun x => chi (f x) * chi (dotProduct t x))).symm
  have h2 : ∀ x : Fin n → ZMod 2, chi (f (x + d)) * chi (dotProduct t (x + d))
      = -(chi (f x) * chi (dotProduct t x)) := by
    intro x
    rw [dotProduct_add, htd, add_zero, chi_ne _ _ (hno x)]
    ring
  rw [Finset.sum_congr rfl (fun x _ => h2 x), Finset.sum_neg_distrib] at h1
  omega

lemma B (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) (d : Fin n → ZMod 2)
    (hW : ∀ t : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, if f x = dotProduct t x then (1 : ℤ) else -1) ≠ 0 →
        dotProduct t d ≠ 0) (y : Fin n → ZMod 2) : f (y + d) ≠ f y := by
  have hc : ∀ t : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, if f x = dotProduct t x then (1 : ℤ) else -1)
        = ∑ x : Fin n → ZMod 2, chi (f x) * chi (dotProduct t x) :=
    fun t => Finset.sum_congr rfl (fun x _ => ite_chi _ _)
  have h1 : ∀ t : Fin n → ZMod 2,
      (∑ x : Fin n → ZMod 2, chi (f x) * chi (dotProduct t x)) * chi (dotProduct t (y + d))
        = -((∑ x : Fin n → ZMod 2, chi (f x) * chi (dotProduct t x))
          * chi (dotProduct t y)) := by
    intro t
    by_cases h0 : (∑ x : Fin n → ZMod 2, chi (f x) * chi (dotProduct t x)) = 0
    · rw [h0]
      simp
    · have h3 := hW t (by
        rw [hc]
        exact h0)
      have h4 : dotProduct t d = 1 := (z2 _).resolve_left h3
      rw [dotProduct_add, h4, chi_add1]
      ring
  have i1 := inv n (fun x => chi (f x)) (y + d)
  have i2 := inv n (fun x => chi (f x)) y
  beta_reduce at i1 i2
  rw [Finset.sum_congr rfl (fun t _ => h1 t), Finset.sum_neg_distrib, i2] at i1
  intro heq
  rw [heq] at i1
  have hp : (2 : ℤ) ^ n ≠ 0 := by positivity
  have h5 : (2 : ℤ) ^ n * chi (f y) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h | h
  · exact hp h
  · exact chi_ne0 _ h

theorem main : ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
  (∀ d : Fin n → ZMod 2, ∃ x : Fin n → ZMod 2, f (x + d) = f x) ↔
    ∃ S : Finset (Fin n → ZMod 2), Odd S.card ∧ S.card ≤ n + 1 ∧
      S.sum id = 0 ∧ ∀ t ∈ S,
        (∑ x : Fin n → ZMod 2, if f x = dotProduct t x then (1 : ℤ) else -1) ≠ 0 := by
  intro n f
  classical
  constructor
  · intro H
    have hV : ∀ a : Fin n → ZMod 2, ∃ v ∈ Finset.univ.filter (fun t : Fin n → ZMod 2 =>
        (∑ x : Fin n → ZMod 2, if f x = dotProduct t x then (1 : ℤ) else -1) ≠ 0),
        dotProduct a v = 0 := by
      intro a
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := H a
      refine B n f a (fun t ht => ?_) x hx
      rw [dotProduct_comm]
      exact hne t (Finset.mem_filter.2 ⟨Finset.mem_univ t, ht⟩)
    obtain ⟨S, hS1, hS2, hS3, hS4⟩ := fwd n _ hV
    exact ⟨S, hS2, hS3, hS4, fun t ht => (Finset.mem_filter.1 (hS1 ht)).2⟩
  · rintro ⟨S, hodd, -, hsum, hS⟩ d
    obtain ⟨v, hv, h0⟩ := back n S hodd hsum d
    by_contra hno
    push Not at hno
    rw [dotProduct_comm] at h0
    exact hS v hv (A n f d v hno h0)

end PEqualNP.Outside.L_lib_374

theorem PEqualNP.Outside.L_lib_374 : ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ZMod 2),
  (∀ d : Fin n → ZMod 2, ∃ x : Fin n → ZMod 2, f (x + d) = f x) ↔
    ∃ S : Finset (Fin n → ZMod 2), Odd S.card ∧ S.card ≤ n + 1 ∧
      S.sum id = 0 ∧ ∀ t ∈ S,
        (∑ x : Fin n → ZMod 2, if f x = dotProduct t x then (1 : ℤ) else -1) ≠ 0 :=
  PEqualNP.Outside.L_lib_374.main
