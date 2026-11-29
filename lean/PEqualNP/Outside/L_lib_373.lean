import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_373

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

theorem main : ∀ (m : ℕ) (V : Finset (Fin m → ZMod 2)),
  (∀ a : Fin m → ZMod 2, ∃ v ∈ V, dotProduct a v = 0) ↔
    ∃ S : Finset (Fin m → ZMod 2), S ⊆ V ∧ Odd S.card ∧
      S.card ≤ m + 1 ∧ S.sum id = 0 := by
  intro m V
  constructor
  · exact fwd m V
  · rintro ⟨S, hSV, hodd, -, hsum⟩ a
    obtain ⟨v, hv, h0⟩ := back m S hodd hsum a
    exact ⟨v, hSV hv, h0⟩

end PEqualNP.Outside.L_lib_373

theorem PEqualNP.Outside.L_lib_373 : ∀ (m : ℕ) (V : Finset (Fin m → ZMod 2)),
  (∀ a : Fin m → ZMod 2, ∃ v ∈ V, dotProduct a v = 0) ↔
    ∃ S : Finset (Fin m → ZMod 2), S ⊆ V ∧ Odd S.card ∧
      S.card ≤ m + 1 ∧ S.sum id = 0 :=
  PEqualNP.Outside.L_lib_373.main
