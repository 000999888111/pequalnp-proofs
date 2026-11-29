import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_1831
theorem pa_sum_symmDiff {α β : Type*} [DecidableEq α] [AddCommGroup β] (h2 : ∀ b : β, b + b = 0)
    (f : α → β) (A B : Finset α) :
    ∑ x ∈ symmDiff A B, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h3 : ∑ x ∈ A ∪ B, f x = ∑ x ∈ symmDiff A B, f x + ∑ x ∈ A ∩ B, f x := by
    rw [symmDiff_eq_sup_sdiff_inf]
    exact (Finset.sum_sdiff Finset.inter_subset_union).symm
  rw [← h1, h3, add_assoc, h2, add_zero]
theorem pa_card_symmDiff_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card ≤ A.card + B.card :=
  (Finset.card_le_card (symmDiff_le_sup (a := A) (b := B))).trans (Finset.card_union_le _ _)
theorem pa_arith (k s t N : ℕ) (h1 : 2*t+2 ≤ k) (h2 : k-2 ≤ s) (h3 : 2^(k-2) * N ≤ 2^s * k) :
    N ≤ (2*t+2)*2^(s-2*t) := by
  obtain ⟨r, rfl⟩ : ∃ r, s = (k-2) + r := ⟨s - (k-2), by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = 2*t+2+m := ⟨k - (2*t+2), by omega⟩
  have e1 : 2*t+2+m-2 = 2*t+m := by omega
  have e2 : 2*t+m+r-2*t = m+r := by omega
  rw [e1] at h3
  rw [e1, e2]
  have hp : 0 < 2^(2*t+m) := by positivity
  have h4 : N ≤ 2^r * (2*t+2+m) := by
    have : 2^(2*t+m) * N ≤ 2^(2*t+m) * (2^r * (2*t+2+m)) := by
      calc 2^(2*t+m) * N ≤ 2^(2*t+m+r) * (2*t+2+m) := h3
        _ = _ := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left this hp
  have h5 : m + 1 ≤ 2^m := Nat.lt_two_pow_self
  have h6 : 2*t+2+m ≤ (2*t+2) * 2^m := by nlinarith
  calc N ≤ 2^r * (2*t+2+m) := h4
    _ ≤ 2^r * ((2*t+2) * 2^m) := Nat.mul_le_mul_left _ h6
    _ = (2*t+2) * 2^(m+r) := by rw [pow_add]; ring
theorem pa_pairs {α : Type*} [DecidableEq α] (R : Finset α) (𝓟 : Finset (Finset α))
    (h4 : 4 ≤ R.card) (hP : ∀ p ∈ 𝓟, p ⊆ R ∧ p.card = 2)
    (hI : ∀ p ∈ 𝓟, ∀ q ∈ 𝓟, (p ∩ q).Nonempty) : 𝓟.card + 1 ≤ R.card := by
  rcases 𝓟.eq_empty_or_nonempty with he | ⟨p0, hp0⟩
  · rw [he, Finset.card_empty]; omega
  by_cases hstar : ∃ a, ∀ p ∈ 𝓟, a ∈ p
  · obtain ⟨a, ha⟩ := hstar
    have haR : a ∈ R := (hP p0 hp0).1 (ha p0 hp0)
    have hc : 𝓟.card ≤ ((R.erase a).powersetCard 1).card := by
      apply Finset.card_le_card_of_injOn (fun p => p.erase a)
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_powersetCard] at hp ⊢
        refine ⟨Finset.erase_subset_erase a (hP p hp).1, ?_⟩
        rw [Finset.card_erase_of_mem (ha p hp), (hP p hp).2]
      · intro p hp q hq hpq
        simp only at hpq
        rw [← Finset.insert_erase (ha p hp), ← Finset.insert_erase (ha q hq), hpq]
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem haR, Nat.choose_one_right] at hc
    omega
  · push Not at hstar
    obtain ⟨a, b, hab, hp0e⟩ := Finset.card_eq_two.1 (hP p0 hp0).2
    obtain ⟨p1, hp1, hap1⟩ := hstar a
    obtain ⟨p2, hp2, hbp2⟩ := hstar b
    have hb1 : b ∈ p1 := by
      obtain ⟨z, hz⟩ := hI p0 hp0 p1 hp1
      rw [Finset.mem_inter, hp0e, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with h | h
      · exact absurd (h ▸ hz.2) hap1
      · exact h ▸ hz.2
    have ha2 : a ∈ p2 := by
      obtain ⟨z, hz⟩ := hI p0 hp0 p2 hp2
      rw [Finset.mem_inter, hp0e, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with h | h
      · exact h ▸ hz.2
      · exact absurd (h ▸ hz.2) hbp2
    obtain ⟨c, hc⟩ := hI p1 hp1 p2 hp2
    rw [Finset.mem_inter] at hc
    have hca : c ≠ a := fun h => hap1 (h ▸ hc.1)
    have hcb : c ≠ b := fun h => hbp2 (h ▸ hc.2)
    have hp1e : p1 = {b, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact h ▸ hb1
        · exact h ▸ hc.1
      · rw [(hP p1 hp1).2, Finset.card_pair (Ne.symm hcb)]
    have hp2e : p2 = {a, c} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact h ▸ ha2
        · exact h ▸ hc.2
      · rw [(hP p2 hp2).2, Finset.card_pair (Ne.symm hca)]
    have hsub : 𝓟 ⊆ ({a, b, c} : Finset α).powersetCard 2 := by
      intro q hq
      rw [Finset.mem_powersetCard]
      refine ⟨?_, (hP q hq).2⟩
      intro z hz
      by_contra hz'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
      have hq1 : (q.erase z).card = 1 := by
        rw [Finset.card_erase_of_mem hz, (hP q hq).2]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hq1
      have hmem : ∀ x ∈ q, x = z ∨ x = w := by
        intro x hx
        by_cases hxz : x = z
        · exact Or.inl hxz
        · right
          have : x ∈ q.erase z := Finset.mem_erase.2 ⟨hxz, hx⟩
          rw [hw, Finset.mem_singleton] at this
          exact this
      have key : ∀ p ∈ 𝓟, z ∉ p → w ∈ p := by
        intro p hp hzp
        obtain ⟨x, hx⟩ := hI q hq p hp
        rw [Finset.mem_inter] at hx
        rcases hmem x hx.1 with h | h
        · exact absurd (h ▸ hx.2) hzp
        · exact h ▸ hx.2
      have k0 := key p0 hp0 (by rw [hp0e]; simp [hz'.1, hz'.2.1])
      have k1 := key p1 hp1 (by rw [hp1e]; simp [hz'.2.1, hz'.2.2])
      have k2 := key p2 hp2 (by rw [hp2e]; simp [hz'.1, hz'.2.2])
      rw [hp0e] at k0
      rw [hp1e] at k1
      rw [hp2e] at k2
      simp only [Finset.mem_insert, Finset.mem_singleton] at k0 k1 k2
      rcases k0 with h | h <;> rcases k1 with h' | h' <;> subst h <;> simp_all
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_powersetCard] at hcard
    have h3 : ({a, b, c} : Finset α).card ≤ 3 := Finset.card_le_three
    have : (({a, b, c} : Finset α).card).choose 2 ≤ 3 := by
      interval_cases h : ({a, b, c} : Finset α).card <;> simp [Nat.choose]
    omega
theorem pa_dual {n s : ℕ} (g : Fin n → (Fin s → ZMod 2) × ZMod 2) (hg : ∀ x, (g x).2 = 1)
    (u : Fin n → ZMod 2)
    (h : ∀ R : Finset (Fin n), ∑ x ∈ R, g x = 0 → ∑ x ∈ R, u x = 0) :
    ∃ (β : Fin s → ZMod 2) (b : ZMod 2), ∀ x, u x = ∑ i, β i * (g x).1 i + b := by
  let w : Option (Fin s) → Fin n → ZMod 2 := fun i x =>
    match i with
    | none => 1
    | some j => (g x).1 j
  let lin : (Fin n → ZMod 2) → (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := fun ww =>
    { toFun := fun c => ∑ x, c x * ww x
      map_add' := by intro a b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.mul_sum, mul_assoc] }
  have hlin : ∀ ww c, lin ww c = ∑ x, c x * ww x := fun _ _ => rfl
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hconv : ∀ (c : Fin n → ZMod 2) (f : Fin n → ZMod 2),
      ∑ x, c x * f x = ∑ x ∈ Finset.univ.filter (fun x => c x = 1), f x := by
    intro c f
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rcases hz2 (c x) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hker : ⨅ i, LinearMap.ker (lin (w i)) ≤ LinearMap.ker (lin u) := by
    intro c hc
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hlin] at hc ⊢
    rw [hconv]
    apply h
    apply Prod.ext
    · funext j
      have := hc (some j)
      rw [hconv] at this
      simpa [Prod.fst_sum, Finset.sum_apply, w] using this
    · have := hc none
      rw [hconv] at this
      simpa [Prod.snd_sum, hg, w] using this
  obtain ⟨β', hβ'⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1
    (mem_span_of_iInf_ker_le_ker hker)
  refine ⟨fun j => β' (some j), β' none, ?_⟩
  intro x
  have := LinearMap.congr_fun hβ' (Pi.single x 1)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, hlin,
    smul_eq_mul] at this
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at this
  rw [← this, Fintype.sum_option]
  simp [w, add_comm]
theorem pa_Wsub {α : Type*} [DecidableEq α] (R0 p p' Y Y' : Finset α)
    (hp : p ⊆ R0) (hp' : p' ⊆ R0) (hd : p ∩ p' = ∅) :
    symmDiff R0 (symmDiff (symmDiff Y p) (symmDiff Y' p')) ⊆
      symmDiff Y Y' ∪ (R0 \ (p ∪ p')) := by
  intro z hz
  have e1 : z ∈ p → z ∈ R0 := fun h => hp h
  have e2 : z ∈ p' → z ∈ R0 := fun h => hp' h
  have e3 : ¬ (z ∈ p ∧ z ∈ p') := fun h => by
    have : z ∈ p ∩ p' := Finset.mem_inter.2 h
    rw [hd] at this; simp at this
  simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff] at hz ⊢
  by_cases h1 : z ∈ R0 <;> by_cases h2 : z ∈ p <;> by_cases h3 : z ∈ p' <;>
    by_cases h4 : z ∈ Y <;> by_cases h5 : z ∈ Y' <;>
    simp only [h1, h2, h3, h4, h5, true_or, or_true, true_and, and_true, not_true,
      not_false_eq_true, false_and, and_false, false_or, or_false] at hz e1 e2 e3 ⊢ <;>
    simp_all
theorem pa_pair_sd {α : Type*} [DecidableEq α] (a b y0 : α) :
    (symmDiff ({a, y0} : Finset α) {b, y0}).card ≤ 2 := by
  have : symmDiff ({a, y0} : Finset α) {b, y0} ⊆ {a, b} := by
    intro z hz
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  exact (Finset.card_le_card this).trans Finset.card_le_two
set_option maxHeartbeats 4000000 in
theorem pa_core {α : Type*} [Fintype α] [DecidableEq α] {s t : ℕ} (ht : 2 ≤ t)
    (g : α → (Fin s → ZMod 2) × ZMod 2) (hg : ∀ x, (g x).2 = 1) (u : α → ZMod 2)
    (hsmall : ∀ R : Finset α, ∑ x ∈ R, g x = 0 → R.card ≤ 2*t → ∑ x ∈ R, u x = 0)
    (hcase : s < 2*t ∨ (2*t+2) * 2^(s-2*t) < (Finset.univ.image (fun x => (g x).1)).card) :
    ∀ R : Finset α, ∑ x ∈ R, g x = 0 → ∑ x ∈ R, u x = 0 := by
  have hz : ∀ z : ZMod 2, z + z = 0 := fun z => by fin_cases z <;> rfl
  have h2 : ∀ a : (Fin s → ZMod 2) × ZMod 2, a + a = 0 := by
    intro a; apply Prod.ext
    · funext i; exact hz _
    · exact hz _
  have h2v : ∀ a : Fin s → ZMod 2, a + a = 0 := fun a => by funext i; exact hz _
  have hS : ∀ A B : Finset α, ∑ x ∈ symmDiff A B, g x = ∑ x ∈ A, g x + ∑ x ∈ B, g x :=
    pa_sum_symmDiff h2 g
  have hSu : ∀ A B : Finset α, ∑ x ∈ symmDiff A B, u x = ∑ x ∈ A, u x + ∑ x ∈ B, u x :=
    pa_sum_symmDiff hz u
  have hsnd : ∀ R : Finset α, (∑ x ∈ R, g x).2 = (R.card : ZMod 2) := by
    intro R; rw [Prod.snd_sum]; simp [hg]
  have hsubU : ∀ A B C : Finset α, A ⊆ C → B ⊆ C → symmDiff A B ⊆ C :=
    fun A B C hA hB => le_trans symmDiff_le_sup (Finset.union_subset hA hB)
  by_contra hne
  push Not at hne
  have hex : ∃ k, ∃ R : Finset α, R.card = k ∧ ∑ x ∈ R, g x = 0 ∧ ∑ x ∈ R, u x ≠ 0 := by
    obtain ⟨R, h1, h2⟩ := hne; exact ⟨_, R, rfl, h1, h2⟩
  obtain ⟨R0, hk, hR0g, hR0u⟩ := Nat.find_spec hex
  have hmin : ∀ R : Finset α, ∑ x ∈ R, g x = 0 → ∑ x ∈ R, u x ≠ 0 → Nat.find hex ≤ R.card :=
    fun R h1 h2 => Nat.find_min' hex ⟨R, rfl, h1, h2⟩
  obtain ⟨k, hkd⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  rw [← hkd] at hk hmin
  have hsplit : ∀ A : Finset α, ∑ x ∈ A, g x = 0 → k ≤ A.card ∨ k ≤ (symmDiff R0 A).card := by
    intro A hA
    by_contra hc
    push Not at hc
    have hAu : ∑ x ∈ A, u x = 0 := by
      by_contra hh; exact absurd (hmin A hA hh) (by omega)
    have hBu : ∑ x ∈ symmDiff R0 A, u x = 0 := by
      by_contra hh
      exact absurd (hmin _ (by rw [hS, hR0g, hA, add_zero]) hh) (by omega)
    rw [hSu, hAu, add_zero] at hBu
    exact hR0u hBu
  have hcirc : ∀ T ⊆ R0, ∑ x ∈ T, g x = 0 → T = ∅ ∨ T = R0 := by
    intro T hT hTg
    have hTc := Finset.card_le_card hT
    rcases hsplit T hTg with h | h
    · right; exact Finset.eq_of_subset_of_card_le hT (by omega)
    · left
      rw [symmDiff_of_ge hT, Finset.card_sdiff_of_subset hT] at h
      exact Finset.card_eq_zero.1 (by omega)
  have hkeven : 2 ∣ k := by
    have := hsnd R0
    rw [hR0g, Prod.snd_zero, hk] at this
    exact (ZMod.natCast_eq_zero_iff k 2).1 this.symm
  have hk2t : 2*t+2 ≤ k := by
    have : 2*t < k := by
      by_contra hh; exact hR0u (hsmall R0 hR0g (by omega))
    omega
  obtain ⟨x0, hx0, x1, hx1, hx01⟩ := Finset.one_lt_card.1 (show 1 < R0.card by omega)
  obtain ⟨B, hB⟩ : ∃ B : Finset α, B = (R0.erase x0).erase x1 := ⟨_, rfl⟩
  have hBc : B.card = k - 2 := by
    rw [hB, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hx01, hx1⟩),
      Finset.card_erase_of_mem hx0]; omega
  have hx0B : x0 ∉ B := by simp [hB]
  have hBR : B ⊆ R0.erase x1 := by
    intro z hz; rw [hB] at hz; simp only [Finset.mem_erase] at hz ⊢; tauto
  let ε : Finset α → Finset α := fun T => if Even T.card then T else insert x0 T
  have hε1 : ∀ T ⊆ B, ε T ⊆ R0.erase x1 := by
    intro T hT; simp only [ε]; split_ifs
    · exact hT.trans hBR
    · exact Finset.insert_subset (Finset.mem_erase.2 ⟨hx01, hx0⟩) (hT.trans hBR)
  have hε2 : ∀ T ⊆ B, ((ε T).card : ZMod 2) = 0 := by
    intro T hT; simp only [ε]; split_ifs with he
    · exact (ZMod.natCast_eq_zero_iff_even).2 he
    · rw [Finset.card_insert_of_notMem (fun h => hx0B (hT h))]
      exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.even_add_one.2 he)
  have hε3 : ∀ T ⊆ B, (ε T).erase x0 = T := by
    intro T hT; simp only [ε]; split_ifs
    · exact Finset.erase_eq_of_notMem (fun h => hx0B (hT h))
    · exact Finset.erase_insert (fun h => hx0B (hT h))
  let D : Finset α → Fin s → ZMod 2 := fun T => (∑ x ∈ ε T, g x).1
  have hGs : ∀ T ⊆ B, ∑ x ∈ ε T, g x = (D T, 0) := by
    intro T hT; apply Prod.ext
    · rfl
    · rw [hsnd]; exact hε2 T hT
  have hinj : ∀ T ⊆ B, ∀ T' ⊆ B, D T = D T' → T = T' := by
    intro T hT T' hT' hD
    have hrel : ∑ x ∈ symmDiff (ε T) (ε T'), g x = 0 := by
      rw [hS, hGs T hT, hGs T' hT', hD]; exact h2 _
    have hsub : symmDiff (ε T) (ε T') ⊆ R0.erase x1 := hsubU _ _ _ (hε1 T hT) (hε1 T' hT')
    rcases hcirc _ (hsub.trans (Finset.erase_subset _ _)) hrel with h | h
    · have : ε T = ε T' := symmDiff_eq_bot.1 (by rw [Finset.bot_eq_empty]; exact h)
      rw [← hε3 T hT, ← hε3 T' hT', this]
    · exfalso
      have : x1 ∈ R0.erase x1 := hsub (h ▸ hx1)
      simp at this
  have hpow : 2^(k-2) ≤ 2^s := by
    have := Finset.card_le_card_of_injOn D (s := B.powerset) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (by
      intro T hT T' hT' h
      exact hinj T (Finset.mem_powerset.1 (Finset.mem_coe.1 hT)) T'
        (Finset.mem_powerset.1 (Finset.mem_coe.1 hT')) h)
    rw [Finset.card_powerset, hBc, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin] at this
    exact this
  have hks : k - 2 ≤ s := (Nat.pow_le_pow_iff_right (by norm_num)).1 hpow
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin s → ZMod 2), I = Finset.univ.image (fun x => (g x).1) :=
    ⟨_, rfl⟩
  let Q : (Fin s → ZMod 2) → Finset (Finset α) := fun v0 =>
    B.powerset.filter (fun T => v0 + D T ∈ I)
  have hpair : ∀ y y' : α, ∀ E : Finset α, E ⊆ R0 → (g y).1 ≠ (g y').1 →
      ∑ x ∈ E, g x = g y + g y' →
      ∃ π ⊆ R0, π.card = 2 ∧ ∑ x ∈ π, g x = g y + g y' := by
    intro y y' E hE hne hEs
    have hyy : y ≠ y' := fun h => hne (by rw [h])
    have hY : ∑ x ∈ ({y, y'} : Finset α), g x = g y + g y' := Finset.sum_pair hyy
    have hYc : ({y, y'} : Finset α).card = 2 := Finset.card_pair hyy
    have hEc := Finset.card_le_card hE
    have hfin : ∀ π ⊆ R0, π.card ≤ 2 → ∑ x ∈ π, g x = g y + g y' →
        ∃ π ⊆ R0, π.card = 2 ∧ ∑ x ∈ π, g x = g y + g y' := by
      intro π hπ hπc hπs
      refine ⟨π, hπ, ?_, hπs⟩
      have hev : 2 ∣ π.card := by
        have := hsnd π
        rw [hπs, Prod.snd_add, hg, hg] at this
        exact (ZMod.natCast_eq_zero_iff _ 2).1 (this.symm.trans (hz 1))
      have hne0 : π.card ≠ 0 := by
        intro h0
        rw [Finset.card_eq_zero.1 h0, Finset.sum_empty] at hπs
        apply hne
        have : g y = g y' := by
          calc g y = g y + (g y' + g y') := by rw [h2, add_zero]
            _ = (g y + g y') + g y' := by rw [add_assoc]
            _ = g y' := by rw [← hπs, zero_add]
        rw [this]
      omega
    rcases hsplit (symmDiff {y, y'} E) (by rw [hS, hY, hEs]; exact h2 _) with h | h
    · have h' := pa_card_symmDiff_le ({y, y'} : Finset α) E
      apply hfin (symmDiff R0 E)
      · rw [symmDiff_of_ge hE]; exact Finset.sdiff_subset
      · rw [symmDiff_of_ge hE, Finset.card_sdiff_of_subset hE]; omega
      · rw [hS, hR0g, zero_add, hEs]
    · rw [symmDiff_left_comm, symmDiff_of_ge hE] at h
      have h' := pa_card_symmDiff_le ({y, y'} : Finset α) (R0 \ E)
      rw [Finset.card_sdiff_of_subset hE] at h'
      exact hfin E hE (by omega) hEs
  have hQ : ∀ v0, (Q v0).card ≤ k := by
    intro v0
    rcases (Q v0).eq_empty_or_nonempty with he | ⟨T0, hT0⟩
    · rw [he, Finset.card_empty]; omega
    have hmemQ : ∀ T ∈ Q v0, T ⊆ B ∧ ∃ y, (g y).1 = v0 + D T := by
      intro T hT
      simp only [Q, Finset.mem_filter, Finset.mem_powerset, hI, Finset.mem_image,
        Finset.mem_univ, true_and] at hT
      exact ⟨hT.1, hT.2⟩
    obtain ⟨hT0B, y0, hy0⟩ := hmemQ T0 hT0
    have hclaim : ∀ T ∈ (Q v0).erase T0, ∃ y : α, ∃ π : Finset α, (g y).1 = v0 + D T ∧
        y ≠ y0 ∧ π ⊆ R0 ∧ π.card = 2 ∧ ∑ x ∈ π, g x = g y + g y0 := by
      intro T hT
      obtain ⟨hTne, hTQ⟩ := Finset.mem_erase.1 hT
      obtain ⟨hTB, y, hy⟩ := hmemQ T hTQ
      have hne : (g y).1 ≠ (g y0).1 := by
        intro h; apply hTne; apply hinj T hTB T0 hT0B
        rw [hy, hy0] at h; exact add_left_cancel h
      have hEsub : symmDiff (ε T) (ε T0) ⊆ R0 :=
        hsubU _ _ _ ((hε1 T hTB).trans (Finset.erase_subset _ _))
          ((hε1 T0 hT0B).trans (Finset.erase_subset _ _))
      have hEs : ∑ x ∈ symmDiff (ε T) (ε T0), g x = g y + g y0 := by
        rw [hS, hGs T hTB, hGs T0 hT0B]
        apply Prod.ext
        · simp only [Prod.fst_add]
          rw [hy, hy0, show v0 + D T + (v0 + D T0) = (v0 + v0) + (D T + D T0) by abel, h2v,
            zero_add]
        · simp only [Prod.snd_add, hg]; exact (hz 0).trans (hz 1).symm
      obtain ⟨π, hπ, hπc, hπs⟩ := hpair y y0 _ hEsub hne hEs
      exact ⟨y, π, hy, fun h => hne (by rw [h]), hπ, hπc, hπs⟩
    have : Nonempty α := ⟨y0⟩
    choose! fy fπ hf using hclaim
    have hπinj : Set.InjOn fπ ↑((Q v0).erase T0) := by
      intro T hT T' hT' heq
      have hT := Finset.mem_coe.1 hT
      have hT' := Finset.mem_coe.1 hT'
      obtain ⟨hy, -, -, -, hs⟩ := hf T hT
      obtain ⟨hy', -, -, -, hs'⟩ := hf T' hT'
      have hTB := (hmemQ T (Finset.mem_of_mem_erase hT)).1
      have hT'B := (hmemQ T' (Finset.mem_of_mem_erase hT')).1
      apply hinj T hTB T' hT'B
      have hgg : g (fy T) = g (fy T') := by
        have := hs.symm.trans ((congrArg (fun p => ∑ x ∈ p, g x) heq).trans hs')
        exact add_right_cancel this
      have := congrArg Prod.fst hgg
      rw [hy, hy'] at this
      exact add_left_cancel this
    have hπI : ∀ T ∈ (Q v0).erase T0, ∀ T' ∈ (Q v0).erase T0, (fπ T ∩ fπ T').Nonempty := by
      intro T hT T' hT'
      obtain ⟨hy, hyne, hπ, hπc, hs⟩ := hf T hT
      by_cases hTT : T = T'
      · subst hTT; rw [Finset.inter_self]; exact Finset.card_pos.1 (by omega)
      obtain ⟨hy', hyne', hπ', hπc', hs'⟩ := hf T' hT'
      by_contra hdis
      rw [Finset.not_nonempty_iff_eq_empty] at hdis
      have hsm : ∀ yy : α, ∀ π : Finset α, yy ≠ y0 → π.card = 2 →
          ∑ x ∈ π, g x = g yy + g y0 →
          ∑ x ∈ symmDiff {yy, y0} π, g x = 0 ∧ ∑ x ∈ symmDiff {yy, y0} π, u x = 0 := by
        intro yy π hyy hc hs
        have hg0 : ∑ x ∈ symmDiff {yy, y0} π, g x = 0 := by
          rw [hS, hs, Finset.sum_pair hyy]; exact h2 _
        refine ⟨hg0, hsmall _ hg0 ?_⟩
        have := pa_card_symmDiff_le ({yy, y0} : Finset α) π
        rw [Finset.card_pair hyy, hc] at this
        omega
      obtain ⟨hZg, hZu⟩ := hsm (fy T) (fπ T) hyne hπc hs
      obtain ⟨hZg', hZu'⟩ := hsm (fy T') (fπ T') hyne' hπc' hs'
      have hWg : ∑ x ∈ symmDiff R0 (symmDiff (symmDiff {fy T, y0} (fπ T))
          (symmDiff {fy T', y0} (fπ T'))), g x = 0 := by
        rw [hS, hS, hR0g, hZg, hZg']; simp
      have hWu : ∑ x ∈ symmDiff R0 (symmDiff (symmDiff {fy T, y0} (fπ T))
          (symmDiff {fy T', y0} (fπ T'))), u x ≠ 0 := by
        rw [hSu, hSu, hZu, hZu', add_zero, add_zero]; exact hR0u
      have hkW := hmin _ hWg hWu
      have hWsub := pa_Wsub R0 _ _ ({fy T, y0} : Finset α) ({fy T', y0} : Finset α) hπ hπ' hdis
      have hc1 := Finset.card_le_card hWsub
      have hc2 := Finset.card_union_le (symmDiff ({fy T, y0} : Finset α) {fy T', y0})
        (R0 \ (fπ T ∪ fπ T'))
      have hc3 := pa_pair_sd (fy T) (fy T') y0
      have hU : (fπ T ∪ fπ T').card = 4 := by
        have := Finset.card_union_add_card_inter (fπ T) (fπ T')
        rw [hdis, Finset.card_empty] at this; omega
      have hc4 : (R0 \ (fπ T ∪ fπ T')).card = k - 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hπ hπ'), hU, hk]
      omega
    have hP := pa_pairs R0 (((Q v0).erase T0).image fπ) (by omega) (by
        intro p hp
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hp
        exact ⟨(hf T hT).2.2.1, (hf T hT).2.2.2.1⟩) (by
        intro p hp q hq
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hp
        obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hq
        exact hπI T hT T' hT')
    rw [Finset.card_image_of_injOn hπinj, Finset.card_erase_of_mem hT0] at hP
    have := Finset.card_pos.2 ⟨T0, hT0⟩
    omega
  have hdc : ∑ v0 : Fin s → ZMod 2, (Q v0).card = 2^(k-2) * I.card := by
    have e1 : ∀ v0, (Q v0).card = ∑ T ∈ B.powerset, if v0 + D T ∈ I then 1 else 0 := by
      intro v0; simp only [Q]; rw [Finset.card_filter]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ T ∈ B.powerset,
        (∑ v0 : Fin s → ZMod 2, if v0 + D T ∈ I then 1 else 0) = I.card := by
      intro T _
      rw [Fintype.sum_equiv (Equiv.addRight (D T)) (fun v0 => if v0 + D T ∈ I then 1 else 0)
        (fun w => if w ∈ I then 1 else 0) (fun _ => rfl)]
      simp
    rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_powerset, hBc, smul_eq_mul]
  have hle : ∑ v0 : Fin s → ZMod 2, (Q v0).card ≤ 2^s * k := by
    calc ∑ v0 : Fin s → ZMod 2, (Q v0).card ≤ ∑ _v0 : Fin s → ZMod 2, k :=
          Finset.sum_le_sum (fun v0 _ => hQ v0)
      _ = 2^s * k := by simp [Finset.sum_const, Finset.card_univ, ZMod.card]
  rw [hdc] at hle
  rcases hcase with hc | hc
  · omega
  · have := pa_arith k s t I.card hk2t hks hle
    rw [← hI] at hc; omega
theorem pa_cond {α : Type*} [Fintype α] {dα : DecidableEq α} (σ : Equiv.Perm α)
    (P U V : Finset α) (hV : ∀ x, x ∈ V ↔ ¬((x ∈ P) ↔ (σ x ∈ P))) :
    ((U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2 ↔
      ((U ∩ V).card : ZMod 2) = 0) := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have e1 : ((U.image (fun x => σ x)) ∩ P).card = (U.filter (fun x => σ x ∈ P)).card := by
    rw [← Finset.filter_mem_eq_inter, Finset.filter_image,
      Finset.card_image_of_injective _ σ.injective]
  have e2 : (U ∩ P).card = (U.filter (fun x => x ∈ P)).card := by
    rw [Finset.filter_mem_eq_inter]
  have e3 : (U ∩ V).card = (U.filter (fun x => x ∈ V)).card := by
    rw [Finset.filter_mem_eq_inter]
  rw [e1, e2, e3, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  push_cast
  have key : ∑ x ∈ U, (if x ∈ P then (1 : ZMod 2) else 0) + ∑ x ∈ U, (if σ x ∈ P then 1 else 0)
      = ∑ x ∈ U, (if x ∈ V then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have := hV x
    by_cases h1 : x ∈ P <;> by_cases h2 : σ x ∈ P <;> simp [h1, h2] at this ⊢ <;>
      (try simp [this]) <;> (try decide)
  rw [← key]
  generalize ∑ x ∈ U, (if x ∈ P then (1 : ZMod 2) else 0) = a
  generalize ∑ x ∈ U, (if σ x ∈ P then (1 : ZMod 2) else 0) = b
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
theorem pa_runs {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (P V : Finset α)
    (hV : ∀ x, x ∈ V ↔ ¬((x ∈ P) ↔ (σ x ∈ P)))
    {dp : DecidablePred (fun x => x ∉ P ∧ σ x ∈ P)} :
    2 * (Finset.univ.filter (fun x => x ∉ P ∧ σ x ∈ P)).card = V.card := by
  let A := Finset.univ.filter (fun x => σ x ∈ P)
  have hA : A.card = P.card := by
    have : A = P.map σ.symm.toEmbedding := by
      ext x; simp [A, Finset.mem_map_equiv]
    rw [this, Finset.card_map]
  have e1 : (Finset.univ.filter (fun x => x ∉ P ∧ σ x ∈ P)).card = (A \ P).card := by
    congr 1; ext x; simp [A]; tauto
  have e2 : V = (A \ P) ∪ (P \ A) := by
    ext x; simp only [A, hV x, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]; tauto
  have hd : Disjoint (A \ P) (P \ A) := disjoint_sdiff_sdiff
  have e3 : (A \ P).card = (P \ A).card := Finset.card_sdiff_comm hA
  rw [e1, e2, Finset.card_union_of_disjoint hd, e3]; ring
theorem pa_bd {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 0 < n)
    (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y) (V : Finset (Fin n)) (hV : Even V.card) :
    ∃ P : Finset (Fin n), ∀ x, x ∈ V ↔ ¬((x ∈ P) ↔ (σ x ∈ P)) := by
  classical
  let x0 : Fin n := ⟨0, hn⟩
  let ι : Fin n → ℕ := fun y => Nat.find (htr x0 y)
  have i1 : ∀ y, (σ^[ι y]) x0 = y := fun y => Nat.find_spec (htr x0 y)
  have i3 : ∀ y j, (σ^[j]) x0 = y → ι y ≤ j := fun y j h => Nat.find_min' (htr x0 y) h
  have i2 : ∀ y z, ι y = ι z → y = z := fun y z h => by rw [← i1 y, ← i1 z, h]
  have i0 : ι x0 = 0 := Nat.le_zero.1 (i3 x0 0 rfl)
  have i4 : ∀ x, σ x ≠ x0 → ι (σ x) = ι x + 1 := by
    intro x hx
    have hle : ι (σ x) ≤ ι x + 1 := i3 _ _ (by rw [Function.iterate_succ_apply', i1])
    obtain ⟨j, hj⟩ : ∃ j, ι (σ x) = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (fun h0 => hx (by rw [← i1 (σ x), h0]; rfl))
    have : (σ^[j]) x0 = x := by
      have := i1 (σ x); rw [hj, Function.iterate_succ_apply'] at this; exact σ.injective this
    have := i3 x j this
    omega
  have i5 : ∀ x, σ x = x0 → ∀ z, z ≠ x → ι z < ι x := by
    intro x hx z hz
    by_contra hc
    push Not at hc
    have hlt : ι x < ι z := lt_of_le_of_ne hc (fun h => hz (i2 _ _ h).symm)
    obtain ⟨m, hm⟩ : ∃ m, ι z = m + (ι x + 1) := ⟨ι z - (ι x + 1), by omega⟩
    have : (σ^[m]) x0 = z := by
      have := i1 z
      rw [hm, Function.iterate_add_apply, Function.iterate_succ_apply', i1 x, hx] at this
      exact this
    have := i3 z m this
    omega
  let cnt : Fin n → ℕ := fun y => (V.filter (fun z => ι z < ι y)).card
  refine ⟨Finset.univ.filter (fun y => Odd (cnt y)), ?_⟩
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : σ x = x0
  · have c0 : cnt (σ x) = 0 := by
      simp only [cnt, hx, i0]; simp
    have c1 : V.filter (fun z => ι z < ι x) = V.erase x := by
      ext z; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hzV, hlt⟩; exact ⟨fun h => by rw [h] at hlt; omega, hzV⟩
      · rintro ⟨hzx, hzV⟩; exact ⟨hzV, i5 x hx z hzx⟩
    rw [c0]
    simp only [cnt, c1]
    by_cases hxV : x ∈ V
    · rw [Finset.card_erase_of_mem hxV]
      have : Odd (V.card - 1) := by
        obtain ⟨r, hr⟩ := hV
        have : 0 < V.card := Finset.card_pos.2 ⟨x, hxV⟩
        exact ⟨r - 1, by omega⟩
      simp [hxV, this]
    · rw [Finset.erase_eq_of_notMem hxV]
      simp [hxV, Nat.not_odd_iff_even.2 hV]
  · have c2 : cnt (σ x) = cnt x + (if x ∈ V then 1 else 0) := by
      simp only [cnt, i4 x hx]
      have : V.filter (fun z => ι z < ι x + 1) = if x ∈ V then
          insert x (V.filter (fun z => ι z < ι x)) else V.filter (fun z => ι z < ι x) := by
        ext z
        split_ifs with hxV
        · simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hzV, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
            · exact Or.inr ⟨hzV, h⟩
            · exact Or.inl (i2 _ _ h)
          · rintro (h | ⟨hzV, h⟩)
            · rw [h]; exact ⟨hxV, by omega⟩
            · exact ⟨hzV, by omega⟩
        · simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hzV, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | h
            · exact ⟨hzV, h⟩
            · exact absurd (by rw [← i2 _ _ h]; exact hzV) hxV
          · rintro ⟨hzV, h⟩; exact ⟨hzV, by omega⟩
      rw [this]; split_ifs with hxV
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [c2]
    by_cases hxV : x ∈ V
    · simp only [hxV, if_true, Nat.odd_add_one]; tauto
    · simp [hxV]
theorem pa_main (s t : ℕ) (ht : 2 ≤ t) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (F : Fin n → Finset (Fin s)) (hn : 0 < n) (htr : ∀ x y : Fin n, ∃ j : ℕ, (σ^[j]) x = y)
    (hcase : s < 2*t ∨ (2*t+2) * 2^(s-2*t) < (Finset.univ.image F).card) :
    ∃ (h : ℕ) (P : Fin h → Finset (Fin n)), (∀ U : Finset (Fin n),
      (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
        ∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1) ∧
      ∀ j, (if P j = Finset.univ then 1 else
        (Finset.univ.filter (fun x : Fin n => x ∉ P j ∧ σ x ∈ P j)).card) ≤ t := by
  classical
  let vF : Fin n → Fin s → ZMod 2 := fun x i => if i ∈ F x then 1 else 0
  let g : Fin n → (Fin s → ZMod 2) × ZMod 2 := fun x => (vF x, 1)
  have hg : ∀ x, (g x).2 = 1 := fun _ => rfl
  let sm : Finset (Fin n) → Prop := fun V => ∑ x ∈ V, g x = 0 ∧ V.card ≤ 2*t
  have hsnd : ∀ R : Finset (Fin n), (∑ x ∈ R, g x).2 = (R.card : ZMod 2) := by
    intro R; rw [Prod.snd_sum]; simp [hg]
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hex : ∀ V : Finset (Fin n), ∃ P : Finset (Fin n),
      ∀ x, (sm V ∧ x ∈ V) ↔ ¬((x ∈ P) ↔ (σ x ∈ P)) := by
    intro V
    by_cases hV : sm V
    · obtain ⟨P, hP⟩ := pa_bd σ hn htr V (by
        have := hsnd V; rw [hV.1, Prod.snd_zero] at this
        exact ZMod.natCast_eq_zero_iff_even.1 this.symm)
      exact ⟨P, fun x => by rw [← hP x]; tauto⟩
    · exact ⟨∅, fun x => by simp [hV]⟩
  choose Pof hPof using hex
  have hbd : ∀ V x, x ∈ (if sm V then V else ∅) ↔ ¬((x ∈ Pof V) ↔ (σ x ∈ Pof V)) := by
    intro V x; rw [← hPof V x]; split_ifs with h <;> simp [h]
  let e := Fintype.equivFin (Finset (Fin n))
  refine ⟨Fintype.card (Finset (Fin n)), fun j => Pof (e.symm j), ?_, ?_⟩
  · intro U
    let u : Fin n → ZMod 2 := fun x => if x ∈ U then 1 else 0
    have hcu : ∀ V : Finset (Fin n), ((U ∩ V).card : ZMod 2) = ∑ x ∈ V, u x := by
      intro V; simp only [u]; rw [Finset.sum_boole]; congr 2; ext x; simp [and_comm]
    have hcond : ∀ V, ((U ∩ Pof V).card % 2 = ((U.image (fun x => σ x)) ∩ Pof V).card % 2) ↔
        (sm V → ∑ x ∈ V, u x = 0) := by
      intro V
      rw [pa_cond σ (Pof V) U (if sm V then V else ∅) (hbd V), hcu]
      split_ifs with h
      · simp [h]
      · simp [h]
    have hall : (∀ j, (U ∩ Pof (e.symm j)).card % 2 =
        ((U.image (fun x => σ x)) ∩ Pof (e.symm j)).card % 2) ↔
        ∀ V, sm V → ∑ x ∈ V, u x = 0 := by
      constructor
      · intro h V hV
        have := h (e V)
        rw [Equiv.symm_apply_apply] at this
        exact (hcond V).1 this hV
      · intro h j; exact (hcond _).2 (h _)
    simp only
    rw [hall]
    have haff : ∀ (β : Fin s → ZMod 2) (b : ZMod 2), (∀ x, u x = ∑ i, β i * vF x i + b) →
        ∀ R, ∑ x ∈ R, g x = 0 → ∑ x ∈ R, u x = 0 := by
      intro β b hu R hR
      have h1 : ∑ x ∈ R, vF x = 0 := by
        have := congrArg Prod.fst hR; simpa [g, Prod.fst_sum] using this
      have h2 : (R.card : ZMod 2) = 0 := by rw [← hsnd, hR]; rfl
      simp only [hu]
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, h2,
        zero_mul, add_zero]
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum]
      have : ∑ x ∈ R, vF x i = 0 := by
        have := congrFun h1 i; simpa [Finset.sum_apply] using this
      rw [this, mul_zero]
    have hinner : ∀ (a : Finset (Fin s)) x,
        ((F x ∩ a).card : ZMod 2) = ∑ i, (if i ∈ a then 1 else 0) * vF x i := by
      intro a x
      have : ∀ i, (if i ∈ a then (1 : ZMod 2) else 0) * vF x i =
          if i ∈ F x ∩ a then 1 else 0 := by
        intro i; simp only [vF, Finset.mem_inter]; split_ifs <;> simp_all
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_boole]
      congr 2; ext i; simp
    have hmod : ∀ (c : ℕ) (b : ZMod 2), ((c + ZMod.val b) % 2 = 1) ↔
        ((c : ZMod 2) + b = 1) := by
      intro c b
      have : ((c : ZMod 2) + b) = ((c + ZMod.val b : ℕ) : ZMod 2) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [this]
      constructor
      · intro h; rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h]
      · intro h
        have := (ZMod.natCast_eq_natCast_iff' _ 1 2).1 (h.trans Nat.cast_one.symm)
        simpa using this
    have hU : ∀ x (z : ZMod 2), (x ∈ U ↔ z = 1) ↔ u x = z := by
      intro x z
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      by_cases hx : x ∈ U <;> rcases hz2 z with hz | hz <;> simp [u, hx, hz, h10, h10.symm]
    constructor
    · intro h
      have himg : (Finset.univ.image (fun x => (g x).1)).card = (Finset.univ.image F).card := by
        let toV : Finset (Fin s) → Fin s → ZMod 2 := fun A i => if i ∈ A then 1 else 0
        have htoV : Function.Injective toV := by
          intro A B hAB
          ext i
          have := congrFun hAB i
          simp only [toV] at this
          by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB] at this ⊢
        have : Finset.univ.image (fun x => (g x).1) = (Finset.univ.image F).image toV := by
          rw [Finset.image_image]; rfl
        rw [this, Finset.card_image_of_injective _ htoV]
      have core := pa_core ht g hg u (fun R hR hc => h R ⟨hR, hc⟩) (by rw [himg]; exact hcase)
      obtain ⟨β, b, hβ⟩ := pa_dual g hg u core
      refine ⟨Finset.univ.filter (fun i => β i = 1), b, ?_⟩
      intro x
      change x ∈ U ↔ ((F x ∩ Finset.univ.filter (fun i => β i = 1)).card + ZMod.val b) % 2 = 1
      rw [hmod, hinner, hU, hβ x]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hz2 (β i) with h0 | h1
      · rw [h0]; simp [g]
      · rw [h1]; simp [g]
    · rintro ⟨a, b, hab⟩ V hV
      apply haff (fun i => if i ∈ a then 1 else 0) b _ V hV.1
      intro x
      have := hab x
      change x ∈ U ↔ ((F x ∩ a).card + ZMod.val (n := 2) b) % 2 = 1 at this
      rw [hmod (F x ∩ a).card b, hinner, hU] at this
      exact this
  · intro j
    have h2 : 2 * (Finset.univ.filter (fun x : Fin n => x ∉ Pof (e.symm j) ∧
        σ x ∈ Pof (e.symm j))).card = (if sm (e.symm j) then e.symm j else ∅).card :=
      pa_runs σ _ _ (hbd (e.symm j))
    have h3 : (if sm (e.symm j) then e.symm j else ∅).card ≤ 2 * t := by
      split_ifs with h
      · exact h.2
      · simp
    simp only
    split_ifs
    · omega
    · omega
theorem partA :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ s t : Nat, 2 ≤ t →
  let Word := Finset (Fin s)
  let bound := (2*t+2) * 2^(s-2*t)
  let runs := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (p : Finset (Fin n)) =>
    if p = Finset.univ then 1 else (Finset.univ.filter (fun x : Fin n => x ∉ p ∧ σ x ∈ p)).card
  let exactOn := fun (n h : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word)
      (P : Fin h → Finset (Fin n)) => ∀ U : Finset (Fin n),
    (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
  let feasible := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word) =>
    ∃ (h : Nat) (P : Fin h → Finset (Fin n)), exactOn n h σ F P ∧ ∀ j, runs n σ (P j) ≤ t
  ∀ (n : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word), 0 < n →
    (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    (s < 2*t ∨ bound < (Finset.univ.image F).card) → feasible n σ F := by
  intro s t ht
  dsimp only
  intro n σ F hn htr hcase
  have hc : s < 2*t ∨ (2*t+2) * 2^(s-2*t) < (Finset.univ.image F).card := by
    convert hcase using 4
  have := pa_main s t ht n σ F hn htr hc
  convert this
theorem pb_enum {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) :
    ∃ (π : Fin n → ℕ) (E : ℕ → Fin n), (∀ x, π x < n) ∧ (∀ x, E (π x) = x) ∧
      (∀ k, k < n → π (E k) = k) ∧ (∀ x, π (σ x) = (π x + 1) % n) := by
  set x0 : Fin n := ⟨0, hn⟩
  have hper : x0 ∈ Function.periodicPts σ := by
    obtain ⟨j, hj⟩ := hσ (σ x0) x0
    refine ⟨j+1, Nat.succ_pos _, ?_⟩
    show σ^[j+1] x0 = x0
    rw [Function.iterate_succ_apply]; exact hj
  have hp0 : 0 < Function.minimalPeriod σ x0 := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := σ) (x := x0)
  have hpn : Function.minimalPeriod σ x0 = n := by
    apply le_antisymm
    · have : (Finset.range (Function.minimalPeriod σ x0)).card ≤ (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_le_card_of_injOn (fun k => σ^[k] x0)
        · intro k _; exact Finset.mem_coe.2 (Finset.mem_univ _)
        · intro a ha b hb hab
          exact hinj (by simpa using ha) (by simpa using hb) hab
      simpa using this
    · have : (Finset.univ : Finset (Fin n)) ⊆ (Finset.range (Function.minimalPeriod σ x0)).image (fun k => σ^[k] x0) := by
        intro y _
        obtain ⟨j, hj⟩ := hσ x0 y
        rw [Finset.mem_image]
        exact ⟨j % Function.minimalPeriod σ x0, Finset.mem_range.2 (Nat.mod_lt _ hp0), by
          rw [Function.iterate_mod_minimalPeriod_eq]; exact hj⟩
      have h2 := Finset.card_le_card this
      have h3 := Finset.card_image_le (s := Finset.range (Function.minimalPeriod σ x0)) (f := fun k => σ^[k] x0)
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at h2 h3
      omega
  have hmod : ∀ j, σ^[j % n] x0 = σ^[j] x0 := by
    intro j
    have h := Function.iterate_mod_minimalPeriod_eq (f := σ) (x := x0) (n := j)
    rwa [hpn] at h
  have hinj' : ∀ a b, a < n → b < n → σ^[a] x0 = σ^[b] x0 → a = b := by
    intro a b ha hb hab
    exact hinj (show a ∈ Set.Iio _ by rw [hpn]; exact ha) (show b ∈ Set.Iio _ by rw [hpn]; exact hb) hab
  refine ⟨fun x => Nat.find (hσ x0 x) % n, fun k => σ^[k] x0, fun x => Nat.mod_lt _ hn, ?_, ?_, ?_⟩
  · intro x
    show σ^[Nat.find (hσ x0 x) % n] x0 = x
    rw [hmod]; exact Nat.find_spec (hσ x0 x)
  · intro k hk
    show Nat.find (hσ x0 (σ^[k] x0)) % n = k
    apply hinj' _ _ (Nat.mod_lt _ hn) hk
    rw [hmod]; exact Nat.find_spec (hσ x0 (σ^[k] x0))
  · intro x
    show Nat.find (hσ x0 (σ x)) % n = (Nat.find (hσ x0 x) % n + 1) % n
    apply hinj' _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    rw [hmod, hmod, Nat.find_spec (hσ x0 (σ x)), Function.iterate_succ_apply', hmod,
      Nat.find_spec (hσ x0 x)]
theorem pb_test {n : ℕ} (σ : Equiv.Perm (Fin n)) (P U : Finset (Fin n)) :
    ((U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2 ↔
      (U.filter (fun x => ¬ (x ∈ P ↔ σ x ∈ P))).card % 2 = 0) := by
  have h1 : (U.image (fun x => σ x)) ∩ P = (U.filter (fun x => σ x ∈ P)).image (fun x => σ x) := by
    ext y; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hy⟩
  rw [h1, Finset.card_image_of_injective _ σ.injective]
  have h2 : U ∩ P = U.filter (fun x => x ∈ P) := by ext; simp
  rw [h2]
  have a1 := Finset.card_filter_add_card_filter_not (s := U.filter (fun x => x ∈ P)) (fun x => σ x ∈ P)
  have a2 := Finset.card_filter_add_card_filter_not (s := U.filter (fun x => σ x ∈ P)) (fun x => x ∈ P)
  have a3 := Finset.card_filter_add_card_filter_not (s := U.filter (fun x => ¬ (x ∈ P ↔ σ x ∈ P))) (fun x => x ∈ P)
  simp only [Finset.filter_filter] at a1 a2 a3
  have e1 : U.filter (fun x => (¬(x ∈ P ↔ σ x ∈ P)) ∧ x ∈ P) = U.filter (fun x => x ∈ P ∧ ¬ σ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  have e2 : U.filter (fun x => (¬(x ∈ P ↔ σ x ∈ P)) ∧ ¬ x ∈ P) = U.filter (fun x => σ x ∈ P ∧ ¬ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  have e3 : U.filter (fun x => σ x ∈ P ∧ x ∈ P) = U.filter (fun x => x ∈ P ∧ σ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  rw [e1, e2] at a3; rw [e3] at a2
  omega
theorem pb_bd {n : ℕ} (σ : Equiv.Perm (Fin n)) (P : Finset (Fin n)) :
    (Finset.univ.filter (fun x => ¬ (x ∈ P ↔ σ x ∈ P))).card =
      2 * (Finset.univ.filter (fun x : Fin n => x ∉ P ∧ σ x ∈ P)).card := by
  have hs : (Finset.univ.filter (fun x => σ x ∈ P)).card = P.card := by
    have : Finset.univ.filter (fun x => σ x ∈ P) = P.image (fun y => σ.symm y) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨σ x, h, by simp⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [this, Finset.card_image_of_injective _ σ.symm.injective]
  have a1 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun x => x ∈ P)) (fun x => σ x ∈ P)
  have a2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun x => σ x ∈ P)) (fun x => x ∈ P)
  have a3 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun x => ¬ (x ∈ P ↔ σ x ∈ P))) (fun x => x ∈ P)
  simp only [Finset.filter_filter] at a1 a2 a3
  have e1 : Finset.univ.filter (fun x => (¬(x ∈ P ↔ σ x ∈ P)) ∧ x ∈ P) = Finset.univ.filter (fun x => x ∈ P ∧ ¬ σ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  have e2 : Finset.univ.filter (fun x => (¬(x ∈ P ↔ σ x ∈ P)) ∧ ¬ x ∈ P) = Finset.univ.filter (fun x => x ∉ P ∧ σ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  have e3 : Finset.univ.filter (fun x => σ x ∈ P ∧ x ∈ P) = Finset.univ.filter (fun x => x ∈ P ∧ σ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  have e4 : Finset.univ.filter (fun x => σ x ∈ P ∧ ¬ x ∈ P) = Finset.univ.filter (fun x => x ∉ P ∧ σ x ∈ P) :=
    Finset.filter_congr (by intro x _; tauto)
  have e5 : Finset.univ.filter (fun x => x ∈ P) = P := by ext; simp
  rw [e1, e2] at a3; rw [e3, e4] at a2; rw [e5] at a1
  omega
theorem pb_real {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Fin n → ℕ) (E : ℕ → Fin n)
    (hπ : ∀ x, π x < n) (hE : ∀ x, E (π x) = x) (hπE : ∀ k, k < n → π (E k) = k)
    (hσ : ∀ x, π (σ x) = (π x + 1) % n) (hn : 0 < n) (D : Finset ℕ) (hD : ∀ d ∈ D, d < n)
    (hev : D.card % 2 = 0) :
    ∃ P : Finset (Fin n), (∀ U : Finset (Fin n), ((U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2 ↔
      (D.filter (fun d => E d ∈ U)).card % 2 = 0)) ∧
      (if P = Finset.univ then 1 else (Finset.univ.filter (fun x : Fin n => x ∉ P ∧ σ x ∈ P)).card) * 2 = D.card := by
  let c : ℕ → ℕ := fun k => (D.filter (fun d => d < k)).card
  have hc0 : c 0 = 0 := by simp [c]
  have hcs : ∀ k, c (k+1) = c k + if k ∈ D then 1 else 0 := by
    intro k
    simp only [c]
    have : D.filter (fun d => d < k + 1) = D.filter (fun d => d < k) ∪ D.filter (fun d => d = k) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_union]; constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_or_ge d k with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    rw [this, Finset.card_union_of_disjoint]
    · congr 1
      rw [Finset.filter_eq']
      split_ifs <;> simp
    · rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
  have hcn : c n = D.card := by
    simp only [c]; congr 1; exact Finset.filter_true_of_mem (fun d hd => hD d hd)
  let P : Finset (Fin n) := Finset.univ.filter (fun x => c (π x) % 2 = 1)
  have hkey : ∀ x, (¬ (x ∈ P ↔ σ x ∈ P)) ↔ π x ∈ D := by
    intro x
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hσ]
    have h1 := hπ x
    rcases Nat.lt_or_ge (π x + 1) n with h | h
    · rw [Nat.mod_eq_of_lt h, hcs]
      split_ifs with hh <;> simp only [hh, iff_true, iff_false, Nat.add_zero, not_not]
      generalize c (π x) = m; omega
    · have e : π x + 1 = n := by omega
      rw [e, Nat.mod_self, hc0]
      have := hcs (π x); rw [e, hcn] at this
      split_ifs at this with hh <;> simp only [hh, iff_true, iff_false] <;> omega
  have hcard : (Finset.univ.filter (fun x => ¬ (x ∈ P ↔ σ x ∈ P))).card = D.card := by
    rw [Finset.filter_congr (fun x _ => hkey x)]
    have : Finset.univ.filter (fun x => π x ∈ D) = D.image E := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨π x, h, hE x⟩
      · rintro ⟨d, hd, rfl⟩; rwa [hπE d (hD d hd)]
    rw [this, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have := congrArg π hab
    rwa [hπE a (hD a ha), hπE b (hD b hb)] at this
  refine ⟨P, ?_, ?_⟩
  · intro U
    rw [pb_test σ P U]
    rw [Finset.filter_congr (fun x _ => hkey x)]
    have : U.filter (fun x => π x ∈ D) = (D.filter (fun d => E d ∈ U)).image E := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨π x, ⟨h, by rwa [hE x]⟩, hE x⟩
      · rintro ⟨d, ⟨hd, hu⟩, rfl⟩; exact ⟨hu, by rwa [hπE d (hD d hd)]⟩
    rw [this, Finset.card_image_of_injOn]
    intro a ha b hb hab
    have := congrArg π hab
    have ha' := (Finset.mem_filter.1 ha).1
    have hb' := (Finset.mem_filter.1 hb).1
    rwa [hπE a (hD a ha'), hπE b (hD b hb')] at this
  · have hne : P ≠ Finset.univ := by
      intro h
      have : E 0 ∈ P := by rw [h]; exact Finset.mem_univ _
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, hπE 0 hn, hc0] at this
      omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ← hcard, pb_bd]; ring
def pb_C (s t i : ℕ) : Finset (Fin s) :=
  Finset.univ.filter (fun c : Fin s => c.val < 2*t ∧ (i = c.val + 1 ∨ i = 2*t+1))
def pb_V (s t w : ℕ) : Finset (Fin s) :=
  Finset.univ.filter (fun c : Fin s => 2*t ≤ c.val ∧ w.testBit (c.val - 2*t) = true)
def pb_G (s t k : ℕ) : Finset (Fin s) :=
  if k < (2*t+2) * 2^(s-2*t) then pb_C s t (k % (2*t+2)) ∪ pb_V s t (k / (2*t+2)) else ∅
theorem pb_mem_C {s t i : ℕ} (c : Fin s) :
    c ∈ pb_C s t i ↔ c.val < 2*t ∧ (i = c.val + 1 ∨ i = 2*t+1) := by
  simp [pb_C]
theorem pb_mem_V {s t w : ℕ} (c : Fin s) :
    c ∈ pb_V s t w ↔ 2*t ≤ c.val ∧ w.testBit (c.val - 2*t) = true := by
  simp [pb_V]
theorem pb_cardU {s t i w : ℕ} (a : Finset (Fin s)) :
    ((pb_C s t i ∪ pb_V s t w) ∩ a).card = (pb_C s t i ∩ a).card + (pb_V s t w ∩ a).card := by
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro c h1 h2
  rw [Finset.mem_inter, pb_mem_C] at h1
  rw [Finset.mem_inter, pb_mem_V] at h2
  omega
theorem pb_C0 {s t : ℕ} : pb_C s t 0 = ∅ := by
  ext c; simp only [pb_mem_C, Finset.notMem_empty, iff_false]; omega
theorem pb_V0 {s t : ℕ} : pb_V s t 0 = ∅ := by
  ext c; simp [pb_V]
theorem pb_Gs {s t k : ℕ} (hk : k < (2*t+2) * 2^(s-2*t)) :
    pb_G s t k = pb_C s t (k % (2*t+2)) ∪ pb_V s t (k / (2*t+2)) := by
  simp only [pb_G, hk, ↓reduceIte]
theorem pb_Gi {s t i : ℕ} (hi : i < 2*t+2) : pb_G s t i = pb_C s t i := by
  have : i < (2*t+2) * 2^(s-2*t) := lt_of_lt_of_le hi (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  rw [pb_Gs this, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi, pb_V0, Finset.union_empty]
theorem pb_Gw {s t w : ℕ} (hw : w < 2^(s-2*t)) : pb_G s t (w * (2*t+2)) = pb_V s t w := by
  have : w * (2*t+2) < (2*t+2) * 2^(s-2*t) := by rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hw (by omega)
  rw [pb_Gs this, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega), pb_C0, Finset.empty_union]
theorem pb_bit {β w' j : ℕ} (h : w' < 2^β) :
    (2^β + w').testBit j = (decide (β = j) || w'.testBit j) ∧ ¬ (β = j ∧ w'.testBit j = true) := by
  rcases lt_trichotomy j β with hj | hj | hj
  · rw [Nat.testBit_two_pow_add_gt hj]
    simp [show β ≠ j by omega]
  · subst hj
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
    simp
  · have h1 : 2^β + w' < 2^j := by
      have : 2^(β+1) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
      rw [pow_succ] at this; omega
    have h2 : w' < 2^j := by omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    simp [show β ≠ j by omega]
theorem pb_Vsplit {s t β w' : ℕ} (h : w' < 2^β) (a : Finset (Fin s)) :
    (pb_V s t (2^β + w') ∩ a).card = (pb_V s t (2^β) ∩ a).card + (pb_V s t w' ∩ a).card := by
  have e : pb_V s t (2^β + w') = pb_V s t (2^β) ∪ pb_V s t w' := by
    ext c
    simp only [Finset.mem_union, pb_mem_V, (pb_bit (j := c.val - 2*t) h).1, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq]
    tauto
  rw [e, Finset.union_inter_distrib_right, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro c h1 h2
  rw [Finset.mem_inter, pb_mem_V, Nat.testBit_two_pow, decide_eq_true_eq] at h1
  rw [Finset.mem_inter, pb_mem_V] at h2
  exact (pb_bit (j := c.val - 2*t) h).2 ⟨h1.1.2, h2.1.2⟩
def pb_bp (s t : ℕ) (c : Fin s) : ℕ := if c.val < 2*t then c.val + 1 else 2^(c.val - 2*t) * (2*t+2)
theorem pb_Gbp {s t : ℕ} (hs : 2*t ≤ s) (c : Fin s) : pb_G s t (pb_bp s t c) = {c} := by
  unfold pb_bp
  split_ifs with hc
  · rw [pb_Gi (by omega)]
    ext c'; simp only [pb_mem_C, Finset.mem_singleton, Fin.ext_iff]; omega
  · have hj : 2^(c.val - 2*t) < 2^(s-2*t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [pb_Gw hj]
    ext c'; simp only [pb_mem_V, Finset.mem_singleton, Fin.ext_iff, Nat.testBit_two_pow, decide_eq_true_eq]
    omega
theorem pb_bp_lt {s t : ℕ} (hs : 2*t ≤ s) (c : Fin s) : 1 ≤ pb_bp s t c ∧ pb_bp s t c < (2*t+2) * 2^(s-2*t) := by
  unfold pb_bp
  split_ifs with hc
  · constructor
    · omega
    · have := Nat.le_mul_of_pos_right (2*t+2) (Nat.two_pow_pos (s-2*t)); omega
  · have hj : 2^(c.val - 2*t) < 2^(s-2*t) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := Nat.two_pow_pos (c.val - 2*t)
    constructor
    · nlinarith
    · rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hj (by omega)
theorem pb_bp_inj {s t : ℕ} (c c' : Fin s) (h : pb_bp s t c = pb_bp s t c') : c = c' := by
  unfold pb_bp at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2
  · omega
  · have := Nat.one_le_two_pow (n := c'.val - 2*t)
    have : 2*t+2 ≤ 2^(c'.val - 2*t) * (2*t+2) := by nlinarith
    omega
  · have := Nat.one_le_two_pow (n := c.val - 2*t)
    have : 2*t+2 ≤ 2^(c.val - 2*t) * (2*t+2) := by nlinarith
    omega
  · have e := Nat.eq_of_mul_eq_mul_right (by omega) h
    have := Nat.pow_right_injective (le_refl 2) e
    omega
theorem pb_circ {s t : ℕ} (a : Finset (Fin s)) :
    (∑ d ∈ Finset.range (2*t+2), (pb_G s t d ∩ a).card) % 2 = 0 := by
  rw [Finset.sum_congr rfl (fun d hd => by rw [pb_Gi (Finset.mem_range.1 hd)])]
  have e1 : ∀ d, (pb_C s t d ∩ a).card = ∑ c ∈ a, if (c.val < 2*t ∧ (d = c.val + 1 ∨ d = 2*t+1)) then 1 else 0 := by
    intro d
    rw [← Finset.card_filter]
    congr 1; ext c; simp only [Finset.mem_inter, pb_mem_C, Finset.mem_filter]; tauto
  rw [Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_comm]
  have e2 : ∀ c ∈ a, (∑ d ∈ Finset.range (2*t+2), if (c.val < 2*t ∧ (d = c.val + 1 ∨ d = 2*t+1)) then 1 else 0)
      = 2 * (if c.val < 2*t then 1 else 0) := by
    intro c _
    rw [← Finset.card_filter]
    split_ifs with hc
    · rw [show (Finset.range (2*t+2)).filter (fun d => c.val < 2*t ∧ (d = c.val + 1 ∨ d = 2*t+1))
          = {c.val + 1, 2*t+1} by
          ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]; omega]
      rw [Finset.card_pair (by omega)]
    · rw [Finset.card_eq_zero]; ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; omega
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]; simp
theorem pb_Ginj {s t : ℕ} (hs : 2*t ≤ s) (ht : 1 ≤ t) {k k' : ℕ} (hk : k < (2*t+2) * 2^(s-2*t))
    (hk' : k' < (2*t+2) * 2^(s-2*t)) (h : pb_G s t k = pb_G s t k') : k = k' := by
  rw [pb_Gs hk, pb_Gs hk'] at h
  have hm : ∀ c : Fin s, c ∈ pb_C s t (k % (2*t+2)) ∪ pb_V s t (k / (2*t+2)) ↔
      c ∈ pb_C s t (k' % (2*t+2)) ∪ pb_V s t (k' / (2*t+2)) := fun c => by rw [h]
  have hlow : ∀ v, v < 2*t → ((k % (2*t+2) = v + 1 ∨ k % (2*t+2) = 2*t+1) ↔
      (k' % (2*t+2) = v + 1 ∨ k' % (2*t+2) = 2*t+1)) := by
    intro v hv
    have := hm ⟨v, by omega⟩
    simp only [Finset.mem_union, pb_mem_C, pb_mem_V] at this
    constructor
    · intro h1
      rcases this.1 (Or.inl ⟨hv, h1⟩) with h2 | h2
      · exact h2.2
      · omega
    · intro h1
      rcases this.2 (Or.inl ⟨hv, h1⟩) with h2 | h2
      · exact h2.2
      · omega
  have hi : k % (2*t+2) = k' % (2*t+2) := by
    have m1 := Nat.mod_lt k (show 2*t+2 > 0 by omega)
    have m2 := Nat.mod_lt k' (show 2*t+2 > 0 by omega)
    have a0 := hlow 0 (by omega)
    have a1 := hlow 1 (by omega)
    by_cases q1 : 1 ≤ k % (2*t+2) ∧ k % (2*t+2) ≤ 2*t
    · have a2 := hlow (k % (2*t+2) - 1) (by omega)
      by_cases q2 : 1 ≤ k' % (2*t+2) ∧ k' % (2*t+2) ≤ 2*t
      · have a3 := hlow (k' % (2*t+2) - 1) (by omega)
        omega
      · omega
    · by_cases q2 : 1 ≤ k' % (2*t+2) ∧ k' % (2*t+2) ≤ 2*t
      · have a3 := hlow (k' % (2*t+2) - 1) (by omega)
        omega
      · omega
  have hw1 : k / (2*t+2) < 2^(s-2*t) := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm]; exact hk
  have hw2 : k' / (2*t+2) < 2^(s-2*t) := by rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm]; exact hk'
  have hw : k / (2*t+2) = k' / (2*t+2) := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < s - 2*t
    · have := hm ⟨2*t + j, by omega⟩
      simp only [Finset.mem_union, pb_mem_C, pb_mem_V, show 2*t + j - 2*t = j by omega] at this
      have e1 : ¬ (2*t + j < 2*t) := by omega
      simp only [e1, false_and, false_or, le_add_iff_nonneg_right, zero_le, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · have p : 2^(s-2*t) ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
  have d1 := Nat.div_add_mod k (2*t+2)
  have d2 := Nat.div_add_mod k' (2*t+2)
  rw [← d1, ← d2, hi, hw]
def pb_fib (s t k : ℕ) : ℕ := if k < (2*t+2) * 2^(s-2*t) then k % (2*t+2) else 0
theorem pb_lowmem {s t : ℕ} (k : ℕ) (c : Fin s) (hc : c.val < 2*t) :
    c ∈ pb_G s t k ↔ (pb_fib s t k = c.val + 1 ∨ pb_fib s t k = 2*t+1) := by
  unfold pb_G pb_fib
  split_ifs with h
  · simp only [Finset.mem_union, pb_mem_C, pb_mem_V, show ¬ (2*t ≤ c.val) by omega, false_and, or_false,
      hc, true_and]
  · simp
theorem pb_fib_lt {s t : ℕ} (k : ℕ) : pb_fib s t k < 2*t+2 := by
  unfold pb_fib; split_ifs
  · exact Nat.mod_lt _ (by omega)
  · omega
def pb_Rel (s t : ℕ) (D : Finset ℕ) : Prop :=
  D.card % 2 = 0 ∧ ∀ a : Finset (Fin s), (∑ d ∈ D, (pb_G s t d ∩ a).card) % 2 = 0
theorem pb_rel_aff {s t : ℕ} {D : Finset ℕ} (h : pb_Rel s t D) (a : Finset (Fin s)) (b : ℕ) :
    (D.filter (fun d => ((pb_G s t d ∩ a).card + b) % 2 = 1)).card % 2 = 0 := by
  rw [Finset.card_filter]
  have : ∀ d ∈ D, (if ((pb_G s t d ∩ a).card + b) % 2 = 1 then 1 else 0) = ((pb_G s t d ∩ a).card + b) % 2 := by
    intro d _; split_ifs with h1 <;> omega
  rw [Finset.sum_congr rfl this, ← Finset.sum_nat_mod, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  obtain ⟨h1, h2⟩ := h
  have := h2 a
  rw [Nat.add_mod, this, Nat.mul_mod, h1]; simp
theorem pb_rel4 {s t p q r z : ℕ} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ z) (h4 : q ≠ r) (h5 : q ≠ z) (h6 : r ≠ z)
    (h : ∀ a : Finset (Fin s), ((pb_G s t p ∩ a).card + (pb_G s t q ∩ a).card + (pb_G s t r ∩ a).card +
      (pb_G s t z ∩ a).card) % 2 = 0) : pb_Rel s t {p, q, r, z} := by
  have n1 : p ∉ ({q, r, z} : Finset ℕ) := by simp [h1, h2, h3]
  have n2 : q ∉ ({r, z} : Finset ℕ) := by simp [h4, h5]
  constructor
  · rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair h6]
  · intro a
    rw [Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_pair h6]
    have := h a; omega
theorem pb_G0 {s t : ℕ} : pb_G s t 0 = ∅ := by rw [pb_Gi (by omega), pb_C0]
def pb_D (s t k : ℕ) : Finset ℕ :=
  if (2*t+2) * 2^(s-2*t) ≤ k then {k, 0}
  else if k / (2*t+2) = 0 then Finset.range (2*t+2)
  else if k % (2*t+2) ≠ 0 then {k, k - k % (2*t+2), k % (2*t+2), 0}
  else {k, (k/(2*t+2) - 2^(Nat.log 2 (k/(2*t+2)))) * (2*t+2), 2^(Nat.log 2 (k/(2*t+2))) * (2*t+2), 0}
def pb_B (s t : ℕ) : Finset ℕ := insert 0 (Finset.univ.image (pb_bp s t))
theorem pb_card4 (p q r z : ℕ) : ({p, q, r, z} : Finset ℕ).card ≤ 4 := by
  have a1 := Finset.card_insert_le p ({q, r, z} : Finset ℕ)
  have a2 := Finset.card_insert_le q ({r, z} : Finset ℕ)
  have a3 := Finset.card_insert_le r ({z} : Finset ℕ)
  simp only [Finset.card_singleton] at a3
  omega
theorem pb_Dprop {s t : ℕ} (hs : 2*t ≤ s) (ht : 2 ≤ t) (k : ℕ) (hk : k ∉ pb_B s t) :
    k ∈ pb_D s t k ∧ (∀ d ∈ pb_D s t k, d ≤ k) ∧ pb_Rel s t (pb_D s t k) ∧
      (k ≠ 2*t+1 → (pb_D s t k).card ≤ 4) ∧ (k = 2*t+1 → (pb_D s t k).card = 2*t+2) := by
  have hk0 : k ≠ 0 := fun h => hk (by rw [h]; exact Finset.mem_insert_self _ _)
  have hkb : ∀ c : Fin s, pb_bp s t c ≠ k := fun c h => hk (by
    rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hT : 0 < 2*t+2 := by omega
  have hNT : 2*t+2 ≤ (2*t+2) * 2^(s-2*t) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have dm := Nat.div_add_mod' k (2*t+2)
  have mlt := Nat.mod_lt k hT
  have mle := Nat.mod_le k (2*t+2)
  unfold pb_D
  split_ifs with hA hB hC
  · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
    · have hG : pb_G s t k = ∅ := by simp only [pb_G, show ¬ k < (2*t+2) * 2^(s-2*t) by omega, ↓reduceIte]
      constructor
      · rw [Finset.card_pair hk0]
      · intro a; rw [Finset.sum_pair hk0, hG, pb_G0]; simp
    · intro _; have := Finset.card_insert_le k ({0} : Finset ℕ); simp only [Finset.card_singleton] at this; omega
    · intro h; omega
  · have hkT : k < 2*t+2 := by rw [hB] at dm; omega
    have hk21 : k = 2*t+1 := by
      by_contra hne
      exact hkb ⟨k - 1, by omega⟩ (by unfold pb_bp; simp only [show k - 1 < 2*t by omega, ↓reduceIte]; omega)
    refine ⟨Finset.mem_range.2 hkT, ?_, ?_, ?_, ?_⟩
    · intro d hd; have := Finset.mem_range.1 hd; omega
    · exact ⟨by rw [Finset.card_range]; omega, fun a => pb_circ a⟩
    · intro h; exact absurd hk21 h
    · intro _; rw [Finset.card_range]
  · have hkN : k < (2*t+2) * 2^(s-2*t) := by omega
    have hw1 : k / (2*t+2) < 2^(s-2*t) := by rw [Nat.div_lt_iff_lt_mul hT, mul_comm]; exact hkN
    have hwT : 2*t+2 ≤ k / (2*t+2) * (2*t+2) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hB)
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
    · have e1 : k - k % (2*t+2) = k / (2*t+2) * (2*t+2) := by omega
      apply pb_rel4 (by omega) (by omega) hk0 (by omega) (by omega) (by omega)
      intro a
      rw [pb_Gs hkN, e1, pb_Gw hw1, pb_Gi mlt, pb_G0, pb_cardU]; simp; omega
    · intro _; exact pb_card4 _ _ _ _
    · intro h; omega
  · have hkN : k < (2*t+2) * 2^(s-2*t) := by omega
    have hw1 : k / (2*t+2) < 2^(s-2*t) := by rw [Nat.div_lt_iff_lt_mul hT, mul_comm]; exact hkN
    have hC' : k % (2*t+2) = 0 := by omega
    have hw0 : k / (2*t+2) ≠ 0 := hB
    have p1 : 2^(Nat.log 2 (k / (2*t+2))) ≤ k / (2*t+2) := Nat.pow_log_le_self 2 hw0
    have p2 : k / (2*t+2) < 2^(Nat.log 2 (k / (2*t+2))+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    rw [pow_succ] at p2
    have hkw : k = k / (2*t+2) * (2*t+2) := by omega
    generalize k / (2*t+2) = w at *
    generalize Nat.log 2 w = β at *
    have hpos := Nat.two_pow_pos β
    have hw' : w - 2^β ≠ 0 := by
      intro h0
      have hβm : β < s - 2*t := by
        have : 2^β < 2^(s-2*t) := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      exact hkb ⟨2*t + β, by omega⟩ (by
        unfold pb_bp; simp only [show ¬ (2*t + β < 2*t) by omega, ↓reduceIte, show 2*t + β - 2*t = β by omega]
        rw [show 2^β = w by omega]; omega)
    have m1 : (w - 2^β) * (2*t+2) < w * (2*t+2) := Nat.mul_lt_mul_of_pos_right (by omega) hT
    have m2 : 2^β * (2*t+2) < w * (2*t+2) := Nat.mul_lt_mul_of_pos_right (by omega) hT
    have m3 : (w - 2^β) * (2*t+2) ≠ 2^β * (2*t+2) := fun h => by
      have := Nat.eq_of_mul_eq_mul_right hT h; omega
    have m4 : 0 < (w - 2^β) * (2*t+2) := Nat.mul_pos (by omega) hT
    have m5 : 0 < 2^β * (2*t+2) := Nat.mul_pos hpos hT
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact le_refl _
      · rw [hkw]; exact m1.le
      · rw [hkw]; exact m2.le
      · exact Nat.zero_le _
    · apply pb_rel4 (by omega) (by omega) hk0 m3 (by omega) (by omega)
      intro a
      have hlt : w - 2^β < 2^β := by omega
      have hs1 : w - 2^β < 2^(s-2*t) := by omega
      have hs2 : 2^β < 2^(s-2*t) := by omega
      rw [hkw, pb_Gw hw1, pb_Gw hs1, pb_Gw hs2, pb_G0,
        show pb_V s t w = pb_V s t (2^β + (w - 2^β)) by congr 1; omega, pb_Vsplit hlt,
        Finset.empty_inter, Finset.card_empty]
      omega
    · intro _; exact pb_card4 _ _ _ _
    · intro h; have := Nat.le_mul_of_pos_left (2*t+2) hpos; omega
theorem pb_Bcard {s t : ℕ} (hs : 2*t ≤ s) : (pb_B s t).card = s + 1 ∧
    ∀ k ∈ pb_B s t, k < (2*t+2) * 2^(s-2*t) := by
  have h0 : 0 ∉ Finset.univ.image (pb_bp s t) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro c h; have := (pb_bp_lt hs c).1; omega
  constructor
  · rw [pb_B, Finset.card_insert_of_notMem h0, Finset.card_image_of_injective _ (fun c c' h => pb_bp_inj c c' h)]
    simp
  · intro k hk
    rw [pb_B, Finset.mem_insert, Finset.mem_image] at hk
    rcases hk with h | ⟨c, _, rfl⟩
    · subst h; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    · exact (pb_bp_lt hs c).2
theorem pb_step {D : Finset ℕ} {k : ℕ} (hk : k ∈ D) (Q1 Q2 : ℕ → Prop) [DecidablePred Q1] [DecidablePred Q2]
    (h1 : (D.filter Q1).card % 2 = 0) (h2 : (D.filter Q2).card % 2 = 0)
    (hoth : ∀ d ∈ D, d ≠ k → (Q1 d ↔ Q2 d)) : Q1 k ↔ Q2 k := by
  rw [← Finset.insert_erase hk, Finset.filter_insert] at h1 h2
  have e : (D.erase k).filter Q1 = (D.erase k).filter Q2 :=
    Finset.filter_congr (fun d hd => hoth d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd))
  rw [e] at h1
  have hnot : k ∉ (D.erase k).filter Q2 := by simp
  by_cases q1 : Q1 k <;> by_cases q2 : Q2 k <;>
    simp only [q1, q2, ↓reduceIte, Finset.card_insert_of_notMem hnot] at h1 h2 <;> simp only [q1, q2] <;> omega
theorem pb_count {α : Type} [DecidableEq α] (t : ℕ) (Dx : Finset α) (f : α → ℕ) (hf : ∀ x, f x < 2*t+2)
    (hD : Dx.card ≤ 2*t) (hev : Dx.card % 2 = 0)
    (hv : ∀ v, v < 2*t → (Dx.filter (fun x => f x = v + 1 ∨ f x = 2*t+1)).card % 2 = 0) :
    (Dx.filter (fun x => f x = 0)).card % 2 = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = (Dx.filter (fun x => f x = i)).card := ⟨_, fun _ => rfl⟩
  have hsum : Dx.card = ∑ i ∈ Finset.range (2*t+2), N i := by
    rw [Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_range.2 (hf x))]
    simp only [hN]
  have hv' : ∀ v, v < 2*t → (N (v+1) + N (2*t+1)) % 2 = 0 := by
    intro v hv0
    have := hv v hv0
    rw [Finset.filter_or, Finset.card_union_of_disjoint] at this
    · rw [hN, hN]; exact this
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hsum
  have hpar : (∑ v ∈ Finset.range (2*t), N (v+1)) % 2 = 0 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun v hv0 => show N (v+1) % 2 = N (2*t+1) % 2 by
      have := hv' v (Finset.mem_range.1 hv0); omega)]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [Nat.mul_mod]; simp
  by_contra hodd
  have h0 : N 0 % 2 = 1 := by rw [hN]; omega
  have hT : N (2*t+1) % 2 = 1 := by omega
  have hall : ∀ i ∈ Finset.range (2*t+2), 1 ≤ N i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; omega
    · by_cases h2 : i = 2*t+1
      · subst h2; omega
      · have := hv' (i-1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this
        omega
  have := Finset.card_nsmul_le_sum (Finset.range (2*t+2)) N 1 hall
  rw [Finset.card_range, smul_eq_mul, mul_one, Finset.sum_range_succ, Finset.sum_range_succ'] at this
  omega
theorem pb_sing {s : ℕ} (c : Fin s) (a : Finset (Fin s)) : ({c} ∩ a).card = if c ∈ a then 1 else 0 := by
  by_cases h : c ∈ a
  · rw [Finset.singleton_inter_of_mem h]; simp [h]
  · rw [Finset.singleton_inter_of_notMem h]; simp [h]
theorem pb_std : ∀ s t : Nat, 2 ≤ t →
  let Word := Finset (Fin s)
  let bound := (2*t+2) * 2^(s-2*t)
  let runs := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (p : Finset (Fin n)) =>
    if p = Finset.univ then 1 else (Finset.univ.filter (fun x : Fin n => x ∉ p ∧ σ x ∈ p)).card
  let exactOn := fun (n h : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word)
      (P : Fin h → Finset (Fin n)) => ∀ U : Finset (Fin n),
    (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
  let feasible := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word) =>
    ∃ (h : Nat) (P : Fin h → Finset (Fin n)), exactOn n h σ F P ∧ ∀ j, runs n σ (P j) ≤ t
  2*t ≤ s → ∀ n : Nat, bound ≤ n → ∀ σ : Equiv.Perm (Fin n),
    (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    ∃ F : Fin n → Word, (Finset.univ.image F).card = bound ∧ ¬ feasible n σ F ∧
      ∃ P : Fin (n-s-1) → Finset (Fin n), exactOn n (n-s-1) σ F P ∧
        ∃ j, runs n σ (P j) = t+1 ∧ ∀ i, i ≠ j → runs n σ (P i) ≤ 2 := by
  intro s t ht
  dsimp only
  intro hs n hn σ hσ
  have hN0 : 0 < (2*t+2) * 2^(s-2*t) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hn0 : 0 < n := by omega
  obtain ⟨π, E, hπ, hE, hπE, hσ'⟩ := pb_enum hn0 σ hσ
  have haff : ∀ (D : Finset ℕ), pb_Rel s t D → (∀ d ∈ D, d < n) → ∀ (U : Finset (Fin n))
      (a : Finset (Fin s)) (b : Fin 2), (∀ x, x ∈ U ↔ ((pb_G s t (π x) ∩ a).card + b.val) % 2 = 1) →
      (D.filter (fun d => E d ∈ U)).card % 2 = 0 := by
    intro D hD hDn U a b hU
    rw [Finset.filter_congr (fun d hd => by rw [hU, hπE d (hDn d hd)])]
    exact pb_rel_aff hD a b.val
  refine ⟨fun x => pb_G s t (π x), ?_, ?_, ?_⟩
  · have e : Finset.univ.image (fun x => pb_G s t (π x)) =
        (Finset.range ((2*t+2) * 2^(s-2*t))).image (pb_G s t) := by
      ext W; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases h : π x < (2*t+2) * 2^(s-2*t)
        · exact ⟨π x, h, rfl⟩
        · exact ⟨0, hN0, by rw [pb_G0]; simp only [pb_G, h, ↓reduceIte]⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨E k, by rw [hπE k (by omega)]⟩
    rw [e, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' h
    exact pb_Ginj hs (by omega) (Finset.mem_range.1 (Finset.mem_coe.1 hk))
      (Finset.mem_range.1 (Finset.mem_coe.1 hk')) h
  · rintro ⟨h, P, hex, hruns⟩
    have hpass : ∀ j, ((Finset.univ.filter (fun x => pb_fib s t (π x) = 0)) ∩ P j).card % 2 =
        (((Finset.univ.filter (fun x => pb_fib s t (π x) = 0)).image (fun x => σ x)) ∩ P j).card % 2 := by
      intro j
      rw [pb_test]
      have hall : ∀ U : Finset (Fin n), (∃ (a : Finset (Fin s)) (b : Fin 2), ∀ x,
          x ∈ U ↔ ((pb_G s t (π x) ∩ a).card + b.val) % 2 = 1) →
          (U.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).card % 2 = 0 := by
        intro U hU
        rw [← pb_test]; exact (hex U).2 hU j
      have hbd := pb_bd σ (P j)
      have hr := hruns j
      have hDle : (Finset.univ.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).card ≤ 2*t := by
        rw [hbd]
        split_ifs at hr with hP
        · rw [hP]; simp
        · omega
      have hev : (Finset.univ.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).card % 2 = 0 :=
        hall Finset.univ ⟨∅, 1, fun x => by simp⟩
      have hv : ∀ v, v < 2*t → ((Finset.univ.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).filter
          (fun x => pb_fib s t (π x) = v + 1 ∨ pb_fib s t (π x) = 2*t+1)).card % 2 = 0 := by
        intro v hv
        have := hall (Finset.univ.filter (fun x => (⟨v, by omega⟩ : Fin s) ∈ pb_G s t (π x)))
          ⟨{⟨v, by omega⟩}, 0, fun x => by
            rw [Finset.inter_comm, pb_sing]
            split_ifs with hh <;> simp [hh]⟩
        have e : (Finset.univ.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).filter
            (fun x => pb_fib s t (π x) = v + 1 ∨ pb_fib s t (π x) = 2*t+1) =
            (Finset.univ.filter (fun x => (⟨v, by omega⟩ : Fin s) ∈ pb_G s t (π x))).filter
              (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [pb_lowmem (π x) ⟨v, by omega⟩ hv]
          tauto
        rw [e]; exact this
      have := pb_count t _ (fun x => pb_fib s t (π x)) (fun x => pb_fib_lt _) hDle hev hv
      have e : (Finset.univ.filter (fun x => pb_fib s t (π x) = 0)).filter
          (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j)) =
          (Finset.univ.filter (fun x => ¬ (x ∈ P j ↔ σ x ∈ P j))).filter
          (fun x => pb_fib s t (π x) = 0) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [e]; exact this
    obtain ⟨a, b, hab⟩ := (hex _).1 hpass
    have hc := pb_rel_aff (s := s) (t := t) (D := Finset.range (2*t+2))
      ⟨by rw [Finset.card_range]; omega, fun a => pb_circ a⟩ a b.val
    have e : (Finset.range (2*t+2)).filter (fun d => ((pb_G s t d ∩ a).card + b.val) % 2 = 1) =
        (Finset.range (2*t+2)).filter (fun d => d = 0) := by
      apply Finset.filter_congr
      intro d hd
      have hd' := Finset.mem_range.1 hd
      have hdn : d < n := by
        have := Nat.le_mul_of_pos_right (2*t+2) (Nat.two_pow_pos (s-2*t)); omega
      have := hab (E d)
      simp only [hπE d hdn, Finset.mem_filter, Finset.mem_univ, true_and] at this
      rw [← this]
      unfold pb_fib
      have : d < (2*t+2) * 2^(s-2*t) := by
        have := Nat.le_mul_of_pos_right (2*t+2) (Nat.two_pow_pos (s-2*t)); omega
      simp only [this, ↓reduceIte, Nat.mod_eq_of_lt hd']
    rw [e, Finset.filter_eq'] at hc
    simp at hc
  · set NB := (Finset.range n).filter (fun k => k ∉ pb_B s t) with hNB
    have hB := pb_Bcard hs
    have hNBc : NB.card = n - s - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun k => k ∉ pb_B s t)
      have h2 : (Finset.range n).filter (fun k => ¬ (k ∉ pb_B s t)) = pb_B s t := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, not_not]; constructor
        · exact fun h => h.2
        · intro h; exact ⟨by have := hB.2 k h; omega, h⟩
      rw [h2, hB.1, Finset.card_range] at h1
      have h3 : NB.card + (s + 1) = n := h1
      omega
    have hNBmem : ∀ k, k ∈ NB ↔ k < n ∧ k ∉ pb_B s t := fun k => by simp [hNB]
    have hreal : ∀ k ∈ NB, ∃ P : Finset (Fin n), (∀ U : Finset (Fin n),
        ((U ∩ P).card % 2 = ((U.image (fun x => σ x)) ∩ P).card % 2 ↔
        ((pb_D s t k).filter (fun d => E d ∈ U)).card % 2 = 0)) ∧
        (if P = Finset.univ then 1 else (Finset.univ.filter (fun x : Fin n => x ∉ P ∧ σ x ∈ P)).card) * 2
          = (pb_D s t k).card := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := (hNBmem k).1 hk
      obtain ⟨_, hle, hrel, _, _⟩ := pb_Dprop hs ht k hk2
      exact pb_real σ π E hπ hE hπE hσ' hn0 (pb_D s t k) (fun d hd => by have := hle d hd; omega) hrel.1
    choose! Pk hPk using hreal
    have hidx : ∀ j : Fin (n-s-1), (NB.equivFin.symm (Fin.cast hNBc.symm j)).val ∈ NB :=
      fun j => (NB.equivFin.symm _).property
    have hidx_inj : ∀ i j : Fin (n-s-1), (NB.equivFin.symm (Fin.cast hNBc.symm i)).val =
        (NB.equivFin.symm (Fin.cast hNBc.symm j)).val → i = j := by
      intro i j h
      have h1 := NB.equivFin.symm.injective (Subtype.ext h)
      exact Fin.cast_injective _ h1
    have hidx_surj : ∀ k ∈ NB, ∃ j : Fin (n-s-1), (NB.equivFin.symm (Fin.cast hNBc.symm j)).val = k := by
      intro k hk
      refine ⟨Fin.cast hNBc (NB.equivFin ⟨k, hk⟩), ?_⟩
      simp
    refine ⟨fun j => Pk (NB.equivFin.symm (Fin.cast hNBc.symm j)).val, ?_, ?_⟩
    · intro U
      constructor
      · intro hU
        let b : Fin 2 := if E 0 ∈ U then 1 else 0
        let a : Finset (Fin s) := Finset.univ.filter (fun c => ¬ (E (pb_bp s t c) ∈ U ↔ E 0 ∈ U))
        have claim : ∀ k, k < n → (E k ∈ U ↔ ((pb_G s t k ∩ a).card + b.val) % 2 = 1) := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
          intro hk
          by_cases hkB : k ∈ pb_B s t
          · rw [pb_B, Finset.mem_insert, Finset.mem_image] at hkB
            rcases hkB with rfl | ⟨c, _, rfl⟩
            · rw [pb_G0]
              by_cases h0 : E 0 ∈ U <;> simp [b, h0]
            · rw [pb_Gbp hs c, pb_sing]
              by_cases h1 : E (pb_bp s t c) ∈ U <;> by_cases h0 : E 0 ∈ U <;> simp [a, b, h0, h1]
          · have hkNB : k ∈ NB := (hNBmem k).2 ⟨hk, hkB⟩
            obtain ⟨j, hj⟩ := hidx_surj k hkNB
            have htest := ((hPk k hkNB).1 U).1 (by have := hU j; simp only [hj] at this; exact this)
            obtain ⟨hkD, hle, hrel, _, _⟩ := pb_Dprop hs ht k hkB
            exact pb_step hkD (fun d => E d ∈ U) (fun d => ((pb_G s t d ∩ a).card + b.val) % 2 = 1) htest
              (pb_rel_aff hrel a b.val)
              (fun d hd hne => ih d (lt_of_le_of_ne (hle d hd) hne) (by have := hle d hd; omega))
        refine ⟨a, b, fun x => ?_⟩
        have := claim (π x) (hπ x)
        rw [hE x] at this
        exact this
      · rintro ⟨a, b, hab⟩ j
        rw [((hPk _ (hidx j)).1 U)]
        obtain ⟨hk1, hk2⟩ := (hNBmem _).1 (hidx j)
        obtain ⟨_, hle, hrel, _, _⟩ := pb_Dprop hs ht _ hk2
        exact haff _ hrel (fun d hd => by have := hle d hd; omega) U a b hab
    · have h21 : 2*t+1 ∈ NB := by
        rw [hNBmem]
        refine ⟨by have := Nat.le_mul_of_pos_right (2*t+2) (Nat.two_pow_pos (s-2*t)); omega, ?_⟩
        rw [pb_B, Finset.mem_insert, Finset.mem_image]
        rintro (h | ⟨c, _, hc⟩)
        · omega
        · unfold pb_bp at hc
          split_ifs at hc with h
          · omega
          · have := Nat.le_mul_of_pos_left (2*t+2) (Nat.two_pow_pos (c.val - 2*t)); omega
      obtain ⟨j0, hj0⟩ := hidx_surj _ h21
      refine ⟨j0, ?_, ?_⟩
      · have h1 := (hPk _ (hidx j0)).2
        have hc := (pb_Dprop hs ht (2*t+1) ((hNBmem _).1 h21).2).2.2.2.2 rfl
        rw [hj0, hc] at h1
        simp only [hj0]
        omega
      · intro i hi
        have hne : (NB.equivFin.symm (Fin.cast hNBc.symm i)).val ≠ 2*t+1 :=
          fun h => hi (hidx_inj _ _ (h.trans hj0.symm))
        have h1 := (hPk _ (hidx i)).2
        have hc := (pb_Dprop hs ht _ ((hNBmem _).1 (hidx i)).2).2.2.2.1 hne
        beta_reduce
        omega
theorem partB :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ s t : Nat, 2 ≤ t →
  let Word := Finset (Fin s)
  let bound := (2*t+2) * 2^(s-2*t)
  let runs := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (p : Finset (Fin n)) =>
    if p = Finset.univ then 1 else (Finset.univ.filter (fun x : Fin n => x ∉ p ∧ σ x ∈ p)).card
  let exactOn := fun (n h : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word)
      (P : Fin h → Finset (Fin n)) => ∀ U : Finset (Fin n),
    (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
  let feasible := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word) =>
    ∃ (h : Nat) (P : Fin h → Finset (Fin n)), exactOn n h σ F P ∧ ∀ j, runs n σ (P j) ≤ t
  2*t ≤ s → ∀ n : Nat, bound ≤ n → ∀ σ : Equiv.Perm (Fin n),
    (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    ∃ F : Fin n → Word, (Finset.univ.image F).card = bound ∧ ¬ feasible n σ F ∧
      ∃ P : Fin (n-s-1) → Finset (Fin n), exactOn n (n-s-1) σ F P ∧
        ∃ j, runs n σ (P j) = t+1 ∧ ∀ i, i ≠ j → runs n σ (P i) ≤ 2 := by
  intro s t ht
  have h := pb_std s t ht
  dsimp only at h ⊢
  convert h
end PEqualNP.Outside.L_lib_1831
theorem PEqualNP.Outside.L_lib_1831 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ s t : Nat, 2 ≤ t →
  let Word := Finset (Fin s)
  let bound := (2*t+2) * 2^(s-2*t)
  let runs := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (p : Finset (Fin n)) =>
    if p = Finset.univ then 1 else (Finset.univ.filter (fun x : Fin n => x ∉ p ∧ σ x ∈ p)).card
  let exactOn := fun (n h : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word)
      (P : Fin h → Finset (Fin n)) => ∀ U : Finset (Fin n),
    (∀ j, (U ∩ P j).card % 2 = ((U.image (fun x => σ x)) ∩ P j).card % 2) ↔
      ∃ (a : Word) (b : Fin 2), ∀ x, x ∈ U ↔ ((F x ∩ a).card + b.val) % 2 = 1
  let feasible := fun (n : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word) =>
    ∃ (h : Nat) (P : Fin h → Finset (Fin n)), exactOn n h σ F P ∧ ∀ j, runs n σ (P j) ≤ t
  (∀ (n : Nat) (σ : Equiv.Perm (Fin n)) (F : Fin n → Word), 0 < n →
    (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    (s < 2*t ∨ bound < (Finset.univ.image F).card) → feasible n σ F) ∧
  (2*t ≤ s → ∀ n : Nat, bound ≤ n → ∀ σ : Equiv.Perm (Fin n),
    (∀ x y : Fin n, ∃ j : Nat, (σ^[j]) x = y) →
    ∃ F : Fin n → Word, (Finset.univ.image F).card = bound ∧ ¬ feasible n σ F ∧
      ∃ P : Fin (n-s-1) → Finset (Fin n), exactOn n (n-s-1) σ F P ∧
        ∃ j, runs n σ (P j) = t+1 ∧ ∀ i, i ≠ j → runs n σ (P i) ≤ 2) := by
  intro s t ht
  exact ⟨PEqualNP.Outside.L_lib_1831.partA s t ht, PEqualNP.Outside.L_lib_1831.partB s t ht⟩
