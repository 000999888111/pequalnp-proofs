import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_480_aux

section LowerBound

private lemma orbit_mem_of_pow {n : Nat} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∀ k : Nat, (τ ^ k) i ∈ (Finset.range n).image (fun m => (τ ^ m) i) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < n
    · exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
    · have hlt : (Finset.univ : Finset (Fin n)).card < (Finset.range (n + 1)).card := by
        simp
      have hmaps : ∀ m ∈ Finset.range (n + 1), (τ ^ m) i ∈ (Finset.univ : Finset (Fin n)) :=
        fun _ _ => Finset.mem_univ _
      obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
      rw [Finset.mem_range] at ha hb
      wlog hlt_ab : a < b generalizing a b
      · exact this b hb a ha hab.symm heq.symm (by omega)
      have hpow : (τ ^ (b - a)) i = i := by
        have h1 : (τ ^ a) ((τ ^ (b - a)) i) = (τ ^ a) i := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt_ab), heq]
        exact (τ ^ a).injective h1
      have hsub : k - (b - a) < k := by omega
      have heqk : (τ ^ k) i = (τ ^ (k - (b - a))) i := by
        calc (τ ^ k) i = (τ ^ (k - (b - a) + (b - a))) i := by rw [Nat.sub_add_cancel (by omega)]
          _ = (τ ^ (k - (b - a))) ((τ ^ (b - a)) i) := by rw [pow_add, Equiv.Perm.mul_apply]
          _ = (τ ^ (k - (b - a))) i := by rw [hpow]
      rw [heqk]
      exact ih (k - (b - a)) hsub

private lemma orbit_eq_orbit_apply {n : Nat} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.range n).image (fun m => (τ ^ m) (τ i)) =
    (Finset.range n).image (fun m => (τ ^ m) i) := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨m, _, rfl⟩
    have h1 : (τ ^ m) (τ i) = (τ ^ (m + 1)) i := by
      rw [pow_succ, Equiv.Perm.mul_apply]
    rw [h1]
    exact orbit_mem_of_pow τ i (m + 1)
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨m, hm, rfl⟩
    cases m with
    | zero =>
      have hlt : (Finset.univ : Finset (Fin n)).card < (Finset.range (n + 1)).card := by simp
      have hmaps : ∀ t ∈ Finset.range (n + 1), (τ ^ t) i ∈ (Finset.univ : Finset (Fin n)) :=
        fun _ _ => Finset.mem_univ _
      obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
      rw [Finset.mem_range] at ha hb
      have hpos : ∃ d, 0 < d ∧ (τ ^ d) i = i := by
        by_cases hlt_ab : a < b
        · refine ⟨b - a, by omega, ?_⟩
          apply (τ ^ a).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt_ab), heq]
        · refine ⟨a - b, by omega, ?_⟩
          apply (τ ^ b).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega), heq.symm]
      obtain ⟨d, hd, hpow⟩ := hpos
      have h1 : (τ ^ 0) i = (τ ^ (d - 1)) (τ i) := by
        simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hd, hpow]
      rw [h1]
      exact orbit_mem_of_pow τ (τ i) (d - 1)
    | succ m =>
      have h1 : (τ ^ (m + 1)) i = (τ ^ m) (τ i) := by
        rw [pow_succ, Equiv.Perm.mul_apply]
      rw [h1]
      exact orbit_mem_of_pow τ (τ i) m

private lemma perm_between_card {n : Nat} (σmin σmax : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ i, σ i = σmin i ∨ σ i = σmax i)).card ≤ 2 ^ (n / 2) := by
  classical
  cases n with
  | zero =>
    have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) =>
        ∀ i, σ i = σmin i ∨ σ i = σmax i)).card ≤ Fintype.card (Equiv.Perm (Fin 0)) :=
      Finset.card_le_univ _
    simp
  | succ m =>
    let n := m + 1
    set τ : Equiv.Perm (Fin n) := σmin⁻¹ * σmax
    let orb : Fin n → Finset (Fin n) := fun i => (Finset.range n).image (fun k => (τ ^ k) i)
    have horb_ne : ∀ i : Fin n, (orb i).Nonempty := fun i =>
      ⟨i, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩⟩
    let rep : Fin n → Fin n := fun i => (orb i).min' (horb_ne i)
    have hrep_step : ∀ i : Fin n, rep (τ i) = rep i := by
      intro i
      dsimp only [rep, orb]
      congr 1
      exact orbit_eq_orbit_apply τ i
    have hrep_pow : ∀ (k : Nat) (i : Fin n), rep ((τ ^ k) i) = rep i := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [pow_succ, Equiv.Perm.mul_apply, ih, hrep_step]
    have hrep_mem : ∀ i : Fin n, rep i ∈ orb i := fun i => Finset.min'_mem _ _
    have hrep_idem : ∀ i : Fin n, rep (rep i) = rep i := by
      intro i
      rcases Finset.mem_image.1 (hrep_mem i) with ⟨k, _, hk⟩
      conv_lhs => rw [← hk]
      exact hrep_pow k i
    have horb_eq_of_mem : ∀ {i j : Fin n}, j ∈ orb i → orb j = orb i := by
      intro i j hj
      rcases Finset.mem_image.1 hj with ⟨k, hk, rfl⟩
      clear hk hj
      induction k with
      | zero => simp [orb]
      | succ k ih =>
        rw [pow_succ, Equiv.Perm.mul_apply]
        have hstep := orbit_eq_orbit_apply τ ((τ ^ k) i)
        have h1 : (τ ^ k) (τ i) = τ ((τ ^ k) i) := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
        rw [h1]
        exact hstep.trans ih
    let R : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => τ i ≠ i)).image rep
    have hR_ne : ∀ r ∈ R, τ r ≠ r := by
      intro r hr
      rcases Finset.mem_image.1 hr with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi
      intro hfix
      have hfix_pow : ∀ k : Nat, (τ ^ k) (rep i) = rep i := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      have hi_mem : i ∈ orb (rep i) := by
        rw [horb_eq_of_mem (hrep_mem i)]
        exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
      rcases Finset.mem_image.1 hi_mem with ⟨k, _, hk⟩
      rw [hfix_pow k] at hk
      exact hi.2 (hk ▸ hfix)
    have hR_rep : ∀ r ∈ R, rep r = r := by
      intro r hr
      rcases Finset.mem_image.1 hr with ⟨i, _, rfl⟩
      exact hrep_idem i
    have hdisj : Disjoint R (R.image τ) := by
      rw [Finset.disjoint_left]
      intro x hxR hxT
      rcases Finset.mem_image.1 hxT with ⟨y, hyR, rfl⟩
      have h1 : rep y = rep (τ y) := (hrep_step y).symm
      rw [hR_rep y hyR, hR_rep (τ y) hxR] at h1
      exact hR_ne y hyR h1.symm
    have hR_card : 2 * R.card ≤ n := by
      have h1 : (R ∪ R.image τ).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective R τ.injective,
        Fintype.card_fin] at h1
      omega
    have hR_half : R.card ≤ n / 2 := by omega
    set F := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      ∀ i, σ i = σmin i ∨ σ i = σmax i)
    have hprop_step : ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ F →
        ∀ i : Fin n, τ i ≠ i → σ i = σmax i → σ (τ i) = σmax (τ i) := by
      intro σ hσ i hne hi
      rw [Finset.mem_filter] at hσ
      have hmin_eq : σmin (τ i) = σmax i := by simp [τ]
      have hne_val : σ (τ i) ≠ σmin (τ i) := by
        rw [hmin_eq, ← hi]
        exact fun h => hne (σ.injective h)
      rcases hσ.2 (τ i) with h | h
      · exact absurd h hne_val
      · exact h
    have hprop_pow : ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ F →
        ∀ (k : Nat) (i : Fin n), τ i ≠ i → σ i = σmax i → σ ((τ ^ k) i) = σmax ((τ ^ k) i) := by
      intro σ hσ k
      induction k with
      | zero => intro i _ hi; simpa using hi
      | succ k ih =>
        intro i hne hi
        have hstep_ne : τ ((τ ^ k) i) ≠ (τ ^ k) i := by
          intro heq
          have h1 : (τ ^ k) (τ i) = (τ ^ k) i := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
            exact heq
          exact hne ((τ ^ k).injective h1)
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hprop_step hσ ((τ ^ k) i) hstep_ne (ih i hne hi)
    have hprop_rep : ∀ {σ : Equiv.Perm (Fin n)}, σ ∈ F →
        ∀ i : Fin n, τ i ≠ i → (σ i = σmax i ↔ σ (rep i) = σmax (rep i)) := by
      intro σ hσ i hne
      constructor
      · intro hi
        rcases Finset.mem_image.1 (hrep_mem i) with ⟨k, _, hk⟩
        rw [← hk]
        exact hprop_pow hσ k i hne hi
      · intro hri
        have hrep_ne : τ (rep i) ≠ rep i := hR_ne (rep i) (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
        have hi_mem : i ∈ orb (rep i) := by
          rw [horb_eq_of_mem (hrep_mem i)]
          exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp⟩
        rcases Finset.mem_image.1 hi_mem with ⟨k, _, hk⟩
        rw [← hk]
        exact hprop_pow hσ k (rep i) hrep_ne hri
    let φ : Equiv.Perm (Fin n) → (R → Bool) :=
      fun σ r => decide (σ r.1 = σmax r.1)
    have hinj : Set.InjOn φ F := by
      intro σ1 h1 σ2 h2 heq
      rw [Finset.mem_coe] at h1 h2
      ext i
      by_cases hfix : τ i = i
      · have hsm : σmin i = σmax i := by
          have := congrArg σmin hfix
          simpa [τ] using this.symm
        rw [Finset.mem_filter] at h1 h2
        rcases h1.2 i with h1i | h1i <;> rcases h2.2 i with h2i | h2i <;> simp_all
      · have hr_mem : rep i ∈ R :=
          Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfix⟩, rfl⟩
        have hfeq := congrFun heq ⟨rep i, hr_mem⟩
        simp only [φ, decide_eq_decide] at hfeq
        have hiff : σ1 i = σmax i ↔ σ2 i = σmax i :=
          (hprop_rep h1 i hfix).trans (hfeq.trans (hprop_rep h2 i hfix).symm)
        rw [Finset.mem_filter] at h1 h2
        rcases h1.2 i with h1i | h1i <;> rcases h2.2 i with h2i | h2i
        · rw [h1i, h2i]
        · rw [hiff.2 h2i, h2i]
        · rw [h1i, hiff.1 h1i]
        · rw [h1i, h2i]
    have hcard_le : F.card ≤ Fintype.card (R → Bool) := by
      calc F.card = (F.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (R → Bool) := Finset.card_le_univ _
    have h2 : Fintype.card (R → Bool) = 2 ^ R.card := by simp
    have hF : F.card ≤ 2 ^ (n / 2) :=
      calc F.card ≤ 2 ^ R.card := h2 ▸ hcard_le
        _ ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by omega) hR_half
    exact hF

private lemma lower_bound_dir (n d : Nat)
    (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin n → Fin n → Fin N) (D S : Finset (Fin N))
    (hD : D.card ≤ d)
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hleg : ∀ X : Finset (Fin n × Fin n),
      (∃ σ : Equiv.Perm (Fin n), ∀ i j, (i, j) ∈ X ↔ σ i = j) ↔
      ∃ C : Finset (Fin N), (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
        ∀ i j, ((i, j) ∈ X ↔ p i j ∈ C)) :
    n.factorial ≤ 2 ^ (d + n / 2) := by
  classical
  let cov : Finset (Fin N) → Prop := fun C => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let isMin : Finset (Fin N) → Prop := fun C => cov C ∧ ∀ B, cov B → C.sum w ≤ B.sum w
  have hexCov : ∀ σ : Equiv.Perm (Fin n),
      ∃ C : Finset (Fin N), isMin C ∧ ∀ i j, σ i = j ↔ p i j ∈ C := by
    intro σ
    let X : Finset (Fin n × Fin n) := Finset.univ.filter (fun x => σ x.1 = x.2)
    have hX : ∃ σ' : Equiv.Perm (Fin n), ∀ i j, (i, j) ∈ X ↔ σ' i = j :=
      ⟨σ, fun i j => by simp [X]⟩
    obtain ⟨C, hc, hmin, hp⟩ := (hleg X).1 hX
    exact ⟨C, ⟨hc, hmin⟩, fun i j => by simpa [X] using hp i j⟩
  let covOf : Equiv.Perm (Fin n) → Finset (Fin N) := fun σ => Classical.choose (hexCov σ)
  have hcovOf_min : ∀ σ, isMin (covOf σ) := fun σ => (Classical.choose_spec (hexCov σ)).1
  have hcovOf_port : ∀ σ i j, σ i = j ↔ p i j ∈ covOf σ :=
    fun σ => (Classical.choose_spec (hexCov σ)).2
  let meetS : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
    fun A C1 C2 => Finset.univ.filter (fun v =>
      if v ∈ D then v ∈ A else if v ∈ S then (v ∈ C1 ∧ v ∈ C2) else (v ∈ C1 ∨ v ∈ C2))
  let joinS : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
    fun A C1 C2 => Finset.univ.filter (fun v =>
      if v ∈ D then v ∈ A else if v ∈ S then (v ∈ C1 ∨ v ∈ C2) else (v ∈ C1 ∧ v ∈ C2))
  have hmj_min : ∀ A C1 C2, isMin C1 → isMin C2 → C1 ∩ D = A → C2 ∩ D = A →
      isMin (meetS A C1 C2) ∧ isMin (joinS A C1 C2) ∧
      meetS A C1 C2 ∩ D = A ∧ joinS A C1 C2 ∩ D = A := by
    intro A C1 C2 h1 h2 hA1 hA2
    have hAD : ∀ v ∈ A, v ∈ D := fun v hv => (Finset.mem_inter.1 (hA1 ▸ hv)).2
    have hC1D : ∀ v ∈ D, v ∈ C1 ↔ v ∈ A := by
      intro v hv; rw [← hA1, Finset.mem_inter]; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
    have hC2D : ∀ v ∈ D, v ∈ C2 ↔ v ∈ A := by
      intro v hv; rw [← hA2, Finset.mem_inter]; exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
    have hcovM : cov (meetS A C1 C2) := by
      intro e he
      have he1 := h1.1 e he
      have he2 := h2.1 e he
      simp only [meetS, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd1 : e.1 ∈ D
      · by_cases ha1 : e.1 ∈ A
        · left; simp [hd1, ha1]
        · right
          have h1e1 : e.1 ∉ C1 := by rwa [hC1D e.1 hd1]
          have h2e1 : e.1 ∉ C2 := by rwa [hC2D e.1 hd1]
          have hv1 : e.2 ∈ C1 := he1.resolve_left h1e1
          have hv2 : e.2 ∈ C2 := he2.resolve_left h2e1
          by_cases hd2 : e.2 ∈ D
          · simp [hd2, (hC1D e.2 hd2).1 hv1]
          · by_cases hs2 : e.2 ∈ S <;> simp [hd2, hs2, hv1, hv2]
      · by_cases hd2 : e.2 ∈ D
        · by_cases ha2 : e.2 ∈ A
          · right; simp [hd2, ha2]
          · left
            have h1e2 : e.2 ∉ C1 := by rwa [hC1D e.2 hd2]
            have h2e2 : e.2 ∉ C2 := by rwa [hC2D e.2 hd2]
            have hv1 : e.1 ∈ C1 := he1.resolve_right h1e2
            have hv2 : e.1 ∈ C2 := he2.resolve_right h2e2
            by_cases hs1 : e.1 ∈ S <;> simp [hd1, hs1, hv1, hv2]
        · have hb := hbip e he hd1 hd2
          by_cases hs1 : e.1 ∈ S
          · have hs2 : e.2 ∉ S := hb.1 hs1
            simp only [hd1, hd2, hs1, hs2, ite_false, ite_true]
            tauto
          · have hs2 : e.2 ∈ S := by
              by_contra hns2; exact hs1 (hb.2 hns2)
            simp only [hd1, hd2, hs1, hs2, ite_false, ite_true]
            tauto
    have hcovJ : cov (joinS A C1 C2) := by
      intro e he
      have he1 := h1.1 e he
      have he2 := h2.1 e he
      simp only [joinS, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd1 : e.1 ∈ D
      · by_cases ha1 : e.1 ∈ A
        · left; simp [hd1, ha1]
        · right
          have h1e1 : e.1 ∉ C1 := by rwa [hC1D e.1 hd1]
          have h2e1 : e.1 ∉ C2 := by rwa [hC2D e.1 hd1]
          have hv1 : e.2 ∈ C1 := he1.resolve_left h1e1
          have hv2 : e.2 ∈ C2 := he2.resolve_left h2e1
          by_cases hd2 : e.2 ∈ D
          · simp [hd2, (hC1D e.2 hd2).1 hv1]
          · by_cases hs2 : e.2 ∈ S <;> simp [hd2, hs2, hv1, hv2]
      · by_cases hd2 : e.2 ∈ D
        · by_cases ha2 : e.2 ∈ A
          · right; simp [hd2, ha2]
          · left
            have h1e2 : e.2 ∉ C1 := by rwa [hC1D e.2 hd2]
            have h2e2 : e.2 ∉ C2 := by rwa [hC2D e.2 hd2]
            have hv1 : e.1 ∈ C1 := he1.resolve_right h1e2
            have hv2 : e.1 ∈ C2 := he2.resolve_right h2e2
            by_cases hs1 : e.1 ∈ S <;> simp [hd1, hs1, hv1, hv2]
        · have hb := hbip e he hd1 hd2
          by_cases hs1 : e.1 ∈ S
          · have hs2 : e.2 ∉ S := hb.1 hs1
            simp only [hd1, hd2, hs1, hs2, ite_false, ite_true]
            tauto
          · have hs2 : e.2 ∈ S := by
              by_contra hns2; exact hs1 (hb.2 hns2)
            simp only [hd1, hd2, hs1, hs2, ite_false, ite_true]
            tauto
    have hsum : (meetS A C1 C2).sum w + (joinS A C1 C2).sum w = C1.sum w + C2.sum w := by
      have hrew : ∀ X : Finset (Fin N), X.sum w = ∑ v : Fin N, if v ∈ X then w v else 0 := by
        intro X; rw [← Finset.sum_filter]; simp
      rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      simp only [meetS, joinS, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd : v ∈ D
      · by_cases hA : v ∈ A <;> simp [hd, hA, hC1D v hd, hC2D v hd]
      · by_cases hs : v ∈ S <;> by_cases h1v : v ∈ C1 <;> by_cases h2v : v ∈ C2 <;>
          simp [hd, hs, h1v, h2v]
    have hMle : (meetS A C1 C2).sum w ≤ C1.sum w := by
      have h1M := h1.2 (meetS A C1 C2) hcovM
      have h2J := h2.2 (joinS A C1 C2) hcovJ
      have h12 : C1.sum w = C2.sum w := le_antisymm (h1.2 C2 h2.1) (h2.2 C1 h1.1)
      omega
    have hJle : (joinS A C1 C2).sum w ≤ C1.sum w := by
      have h1M := h1.2 (meetS A C1 C2) hcovM
      have h2J := h2.2 (joinS A C1 C2) hcovJ
      have h12 : C1.sum w = C2.sum w := le_antisymm (h1.2 C2 h2.1) (h2.2 C1 h1.1)
      omega
    refine ⟨⟨hcovM, fun B hB => le_trans hMle (h1.2 B hB)⟩,
      ⟨hcovJ, fun B hB => le_trans hJle (h1.2 B hB)⟩, ?_, ?_⟩
    · ext v; simp only [Finset.mem_inter, meetS, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd : v ∈ D
      · simp [hd]
      · simp [hd, show v ∉ A from fun hv => hd (hAD v hv)]
    · ext v; simp only [Finset.mem_inter, joinS, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hd : v ∈ D
      · simp [hd]
      · simp [hd, show v ∉ A from fun hv => hd (hAD v hv)]
  have hfib_card : ∀ A : Finset (Fin N),
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => covOf σ ∩ D = A)).card ≤ 2 ^ (n / 2) := by
    intro A
    set FA := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => covOf σ ∩ D = A)
    by_cases hne : FA.Nonempty
    · have hexExt : ∀ F : Finset (Equiv.Perm (Fin n)), F.Nonempty → (∀ σ ∈ F, covOf σ ∩ D = A) →
          ∃ Cmin Cmax : Finset (Fin N),
            isMin Cmin ∧ Cmin ∩ D = A ∧ isMin Cmax ∧ Cmax ∩ D = A ∧
            ∀ σ ∈ F, ∀ v, v ∉ D →
              (v ∈ S → v ∈ covOf σ → v ∈ Cmax) ∧
              (v ∉ S → v ∈ covOf σ → v ∈ Cmin) := by
        intro F
        induction F using Finset.induction with
        | empty => intro h; exact absurd h Finset.not_nonempty_empty
        | insert σ F' hnot ih =>
          intro _ hFA
          by_cases hF' : F'.Nonempty
          · obtain ⟨Cmin', Cmax', hmin', hADmin', hmax', hADmax', hdom'⟩ :=
              ih hF' (fun τ hτ => hFA τ (Finset.mem_insert_of_mem hτ))
            have hAσ : covOf σ ∩ D = A := hFA σ (Finset.mem_insert_self _ _)
            have hM := hmj_min A (covOf σ) Cmin' (hcovOf_min σ) hmin' hAσ hADmin'
            have hJ := hmj_min A (covOf σ) Cmax' (hcovOf_min σ) hmax' hAσ hADmax'
            refine ⟨meetS A (covOf σ) Cmin', joinS A (covOf σ) Cmax',
              hM.1, hM.2.2.1, hJ.2.1, hJ.2.2.2, ?_⟩
            intro τ hτ v hvD
            rcases Finset.mem_insert.1 hτ with rfl | hτ'
            · constructor
              · intro hvS hvC; simp [joinS, hvD, hvS, hvC]
              · intro hvS hvC; simp [meetS, hvD, hvS, hvC]
            · constructor
              · intro hvS hvC
                simp [joinS, hvD, hvS, (hdom' τ hτ' v hvD).1 hvS hvC]
              · intro hvS hvC
                simp [meetS, hvD, hvS, (hdom' τ hτ' v hvD).2 hvS hvC]
          · rw [Finset.not_nonempty_iff_eq_empty] at hF'
            subst hF'
            refine ⟨covOf σ, covOf σ, hcovOf_min σ, hFA σ (Finset.mem_insert_self _ _),
              hcovOf_min σ, hFA σ (Finset.mem_insert_self _ _), ?_⟩
            intro τ hτ v _
            rw [Finset.mem_singleton.1 hτ]
            exact ⟨fun _ h => h, fun _ h => h⟩
      obtain ⟨Cmin, Cmax, hmin, hADmin, hmax, hADmax, hdom⟩ :=
        hexExt FA hne (fun σ hσ => (Finset.mem_filter.1 hσ).2)
      let Xmin : Finset (Fin n × Fin n) := Finset.univ.filter (fun x => p x.1 x.2 ∈ Cmin)
      let Xmax : Finset (Fin n × Fin n) := Finset.univ.filter (fun x => p x.1 x.2 ∈ Cmax)
      obtain ⟨σmin, hσmin⟩ := (hleg Xmin).2 ⟨Cmin, hmin.1, hmin.2, fun i j => by simp [Xmin]⟩
      obtain ⟨σmax, hσmax⟩ := (hleg Xmax).2 ⟨Cmax, hmax.1, hmax.2, fun i j => by simp [Xmax]⟩
      have hsub : FA ⊆ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          ∀ i, σ i = σmin i ∨ σ i = σmax i) := by
        intro σ hσ
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        have hmem : p i (σ i) ∈ covOf σ := (hcovOf_port σ i (σ i)).1 rfl
        by_cases hDmem : p i (σ i) ∈ D
        · left
          have hA : p i (σ i) ∈ A := by
            rw [← (Finset.mem_filter.1 hσ).2, Finset.mem_inter]
            exact ⟨hmem, hDmem⟩
          have hCmin : p i (σ i) ∈ Cmin := (Finset.mem_inter.1 (hADmin.symm ▸ hA)).1
          exact ((hσmin i (σ i)).1 (by simp [Xmin, hCmin])).symm
        · by_cases hSmem : p i (σ i) ∈ S
          · right
            have hCmax : p i (σ i) ∈ Cmax := (hdom σ hσ (p i (σ i)) hDmem).1 hSmem hmem
            exact ((hσmax i (σ i)).1 (by simp [Xmax, hCmax])).symm
          · left
            have hCmin : p i (σ i) ∈ Cmin := (hdom σ hσ (p i (σ i)) hDmem).2 hSmem hmem
            exact ((hσmin i (σ i)).1 (by simp [Xmin, hCmin])).symm
      exact le_trans (Finset.card_le_card hsub) (perm_between_card σmin σmax)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hpart : Fintype.card (Equiv.Perm (Fin n)) =
      ∑ A ∈ D.powerset, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => covOf σ ∩ D = A)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => covOf σ ∩ D)
      (s := Finset.univ) (t := D.powerset) (fun σ _ => Finset.mem_powerset.2 Finset.inter_subset_right)
    exact h1
  have hfact : n.factorial = Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hfact, hpart]
  calc ∑ A ∈ D.powerset, (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => covOf σ ∩ D = A)).card
      ≤ ∑ _A ∈ D.powerset, 2 ^ (n / 2) := Finset.sum_le_sum (fun A _ => hfib_card A)
    _ = D.powerset.card * 2 ^ (n / 2) := by simp
    _ = 2 ^ D.card * 2 ^ (n / 2) := by rw [Finset.card_powerset]
    _ = 2 ^ (D.card + n / 2) := (Nat.pow_add 2 D.card (n / 2)).symm
    _ ≤ 2 ^ (d + n / 2) := Nat.pow_le_pow_right (by omega) (by omega)

end LowerBound

section BinomialAndGreedy

private lemma choose_log_concave_step (q u v : Nat) (h : u + 2 ≤ v) :
    q.choose u * q.choose v ≤ q.choose (u + 1) * q.choose (v - 1) := by
  by_cases hv : v ≤ q
  · obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have hv' : v' < q := by omega
    have hpos : 0 < (u + 1) * (q - v') := by
      apply Nat.mul_pos <;> omega
    apply Nat.le_of_mul_le_mul_left _ hpos
    have h1 : (u + 1) * q.choose (u + 1) = (q - u) * q.choose u := by
      have := Nat.choose_succ_right_eq q u
      linarith
    have h2 : (q - v') * q.choose v' = (v' + 1) * q.choose (v' + 1) := by
      have := Nat.choose_succ_right_eq q v'
      linarith
    have hlhs : (u + 1) * (q - v') * (q.choose (u + 1) * q.choose v') =
        (q - u) * (v' + 1) * (q.choose u * q.choose (v' + 1)) := by
      calc (u + 1) * (q - v') * (q.choose (u + 1) * q.choose v')
          = ((u + 1) * q.choose (u + 1)) * ((q - v') * q.choose v') := by ring
        _ = ((q - u) * q.choose u) * ((v' + 1) * q.choose (v' + 1)) := by rw [h1, h2]
        _ = (q - u) * (v' + 1) * (q.choose u * q.choose (v' + 1)) := by ring
    have hcoef : (u + 1) * (q - v') ≤ (q - u) * (v' + 1) := by
      calc (u + 1) * (q - v') = (q - v') * (u + 1) := Nat.mul_comm _ _
        _ ≤ (q - u) * (v' + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hstep : (u + 1) * (q - v') * (q.choose u * q.choose (v' + 1)) ≤
        (q - u) * (v' + 1) * (q.choose u * q.choose (v' + 1)) :=
      Nat.mul_le_mul_right _ hcoef
    simpa [Nat.add_sub_cancel] using hstep.trans_eq hlhs.symm
  · rw [Nat.choose_eq_zero_of_lt (by omega : q < v), Nat.mul_zero]
    exact Nat.zero_le _

private lemma choose_mul_le_middle (q u v : Nat) :
    q.choose u * q.choose v ≤ q.choose ((u + v) / 2) * q.choose ((u + v + 1) / 2) := by
  suffices ∀ d u v, u ≤ v → v - u = d →
      q.choose u * q.choose v ≤ q.choose ((u + v) / 2) * q.choose ((u + v + 1) / 2) by
    by_cases huv : u ≤ v
    · exact this (v - u) u v huv rfl
    · rw [Nat.mul_comm (q.choose u), Nat.add_comm u v]
      exact this (u - v) v u (by omega) rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u v huv hd
    by_cases h2 : u + 2 ≤ v
    · have hstep := choose_log_concave_step q u v h2
      have hih := ih (v - 1 - (u + 1)) (by omega) (u + 1) (v - 1) (by omega) rfl
      have hs1 : (u + 1 + (v - 1)) / 2 = (u + v) / 2 := by congr 1; omega
      have hs2 : (u + 1 + (v - 1) + 1) / 2 = (u + v + 1) / 2 := by congr 1; omega
      rw [hs1, hs2] at hih
      exact hstep.trans hih
    · have heq1 : (u + v) / 2 = u := by omega
      have heq2 : (u + v + 1) / 2 = v := by omega
      rw [heq1, heq2]

private lemma sum_div2_le_two_mul (f : Nat → Nat) (q c : Nat) (hc : c ≤ q + 1) :
    ∑ j ∈ Finset.range (q + 1), f ((j + c) / 2) ≤ 2 * ∑ k ∈ Finset.range (q + 1), f k := by
  have hmaps : ∀ j ∈ Finset.range (q + 1), (j + c) / 2 ∈ Finset.range (q + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hconst : ∑ j ∈ (Finset.range (q + 1)).filter (fun j => (j + c) / 2 = k), f ((j + c) / 2) =
      ((Finset.range (q + 1)).filter (fun j => (j + c) / 2 = k)).card * f k := by
    rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2])]
    simp
  rw [hconst]
  have hcard : ((Finset.range (q + 1)).filter (fun j => (j + c) / 2 = k)).card ≤ 2 := by
    have hsub : (Finset.range (q + 1)).filter (fun j => (j + c) / 2 = k) ⊆
        {2 * k - c, 2 * k + 1 - c} := by
      intro j hj
      rw [Finset.mem_filter] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  exact Nat.mul_le_mul_right (f k) hcard

private lemma two_pow_mul_W_le (q : Nat) :
    2 ^ q * (q.factorial ^ 2 * q.choose (q / 2)) ≤ 2 * (2 * q).factorial := by
  have hvand : ∑ k ∈ Finset.range (q + 1), q.choose k ^ 2 = (2 * q).choose q := by
    have h1 := Nat.add_choose_eq q q q
    rw [← two_mul] at h1
    rw [h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => q.choose a * q.choose b)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.choose_symm (by omega), sq]
  have hchoose_ineq : 2 ^ q * q.choose (q / 2) ≤ 2 * (2 * q).choose q := by
    suffices 2 * (2 ^ q * q.choose (q / 2)) ≤ 4 * (2 * q).choose q by omega
    rw [← Nat.sum_range_choose q, Finset.sum_mul, Finset.mul_sum]
    have hpt : ∀ j ∈ Finset.range (q + 1),
        2 * (q.choose j * q.choose (q / 2)) ≤
        q.choose ((j + q / 2) / 2) ^ 2 + q.choose ((j + q / 2 + 1) / 2) ^ 2 := by
      intro j _
      have hm := choose_mul_le_middle q j (q / 2)
      set a := q.choose ((j + q / 2) / 2)
      set b := q.choose ((j + q / 2 + 1) / 2)
      have ham : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
        zify
        nlinarith [sq_nonneg ((a : Int) - (b : Int))]
      omega
    calc ∑ j ∈ Finset.range (q + 1), 2 * (q.choose j * q.choose (q / 2))
        ≤ ∑ j ∈ Finset.range (q + 1),
            (q.choose ((j + q / 2) / 2) ^ 2 + q.choose ((j + q / 2 + 1) / 2) ^ 2) :=
          Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.range (q + 1), q.choose ((j + q / 2) / 2) ^ 2) +
          (∑ j ∈ Finset.range (q + 1), q.choose ((j + (q / 2 + 1)) / 2) ^ 2) := by
          simp only [Finset.sum_add_distrib, Nat.add_assoc]
      _ ≤ 2 * (∑ k ∈ Finset.range (q + 1), q.choose k ^ 2) +
          2 * (∑ k ∈ Finset.range (q + 1), q.choose k ^ 2) :=
          Nat.add_le_add (sum_div2_le_two_mul (fun k => q.choose k ^ 2) q (q / 2) (by omega))
            (sum_div2_le_two_mul (fun k => q.choose k ^ 2) q (q / 2 + 1) (by omega))
      _ = 4 * (2 * q).choose q := by rw [hvand]; ring
  have hfact : (2 * q).choose q * q.factorial ^ 2 = (2 * q).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * q) (k := q) (by omega)
    have hs : 2 * q - q = q := by omega
    rw [hs] at h
    calc (2 * q).choose q * q.factorial ^ 2
        = (2 * q).choose q * q.factorial * q.factorial := by ring
      _ = (2 * q).factorial := h
  calc 2 ^ q * (q.factorial ^ 2 * q.choose (q / 2))
      = (2 ^ q * q.choose (q / 2)) * q.factorial ^ 2 := by ring
    _ ≤ (2 * (2 * q).choose q) * q.factorial ^ 2 := Nat.mul_le_mul_right _ hchoose_ineq
    _ = 2 * ((2 * q).choose q * q.factorial ^ 2) := by ring
    _ = 2 * (2 * q).factorial := by rw [hfact]

private def harm (m : Nat) : ℚ :=
  ∑ i ∈ Finset.range m, (1 : ℚ) / (i + 1 : ℚ)

private lemma harm_le_of_step {a b m : Nat} (hba : b ≤ a) (ham : a ≤ m) :
    ((a - b : Nat) : ℚ) / (m : ℚ) + harm b ≤ harm a := by
  by_cases hm : m = 0
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0]
  · have hsplit : harm a = harm b + ∑ i ∈ Finset.Ico b a, (1 : ℚ) / (i + 1 : ℚ) := by
      simp only [harm]
      rw [← Finset.sum_range_add_sum_Ico _ hba]
    rw [hsplit]
    have hterm : ((a - b : Nat) : ℚ) / (m : ℚ) ≤ ∑ i ∈ Finset.Ico b a, (1 : ℚ) / (i + 1 : ℚ) := by
      have hcard : ((Finset.Ico b a).card : ℚ) = ((a - b : Nat) : ℚ) := by simp
      calc ((a - b : Nat) : ℚ) / (m : ℚ)
          = ∑ _i ∈ Finset.Ico b a, (1 : ℚ) / (m : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div]
        _ ≤ ∑ i ∈ Finset.Ico b a, (1 : ℚ) / (i + 1 : ℚ) := by
            apply Finset.sum_le_sum
            intro i hi
            rw [Finset.mem_Ico] at hi
            apply one_div_le_one_div_of_le
            · positivity
            · exact_mod_cast (by omega : i + 1 ≤ m)
    linarith

private lemma harm_mono {a b : Nat} (h : a ≤ b) : harm a ≤ harm b := by
  have := harm_le_of_step (a := b) (b := a) (m := b) h le_rfl
  have h0 : (0 : ℚ) ≤ ((b - a : Nat) : ℚ) / (b : ℚ) := by positivity
  linarith

private lemma harm_two_pow_le (k : Nat) : harm (2 ^ k) ≤ (k + 1 : ℚ) := by
  induction k with
  | zero =>
    simp [harm]
  | succ k ih =>
    have hsplit : harm (2 ^ (k + 1)) = harm (2 ^ k) +
        ∑ i ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat), (1 : ℚ) / ((i : ℚ) + 1) := by
      simp only [harm]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ k))]
    rw [hsplit]
    have hblk : ∑ i ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat), (1 : ℚ) / ((i : ℚ) + 1) ≤ 1 := by
      have hle : ∑ i ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat), (1 : ℚ) / ((i : ℚ) + 1) ≤
          ∑ _i ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat), (1 : ℚ) / ((2 ^ k : Nat) : ℚ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_Ico] at hi
        apply one_div_le_one_div_of_le
        · positivity
        · exact_mod_cast (by omega : 2 ^ k ≤ i + 1)
      have hcard : (Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat)).card = 2 ^ k := by
        rw [Nat.card_Ico, Nat.pow_succ]; omega
      have hpos : ((2 ^ k : Nat) : ℚ) ≠ 0 := by positivity
      calc ∑ i ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat), (1 : ℚ) / ((i : ℚ) + 1)
          ≤ ∑ _i ∈ Finset.Ico (2 ^ k : Nat) (2 ^ (k + 1) : Nat), (1 : ℚ) / ((2 ^ k : Nat) : ℚ) := hle
        _ = ((2 ^ k : Nat) : ℚ) * ((1 : ℚ) / ((2 ^ k : Nat) : ℚ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ = 1 := by field_simp [hpos]
    push_cast
    linarith

private lemma greedy_set_cover {U ι : Type*} [Fintype U] [DecidableEq U] [Fintype ι] [DecidableEq ι]
    (S : ι → Finset U) (K : Nat) (μ : ι → ℚ) (W : ℚ)
    (hK : ∀ a : ι, (S a).card ≤ K)
    (hμ0 : ∀ a : ι, 0 ≤ μ a)
    (hW : ∑ a : ι, μ a = W)
    (hcov : ∀ x : U, (1 : ℚ) ≤ ∑ a ∈ Finset.univ.filter (fun a => x ∈ S a), μ a) :
    ∃ G : Finset ι, (∀ x : U, ∃ a ∈ G, x ∈ S a) ∧ (G.card : ℚ) ≤ harm K * W := by
  have hex_step : ∀ x : U, ∃ a : ι, x ∈ S a := by
    intro x
    by_contra hnone
    push_neg at hnone
    have hf : Finset.univ.filter (fun a : ι => x ∈ S a) = ∅ := by
      ext a; simp [hnone a]
    have h1 := hcov x
    rw [hf, Finset.sum_empty] at h1
    linarith
  have hind : ∀ m : Nat, ∀ R : Finset U, R.card = m →
      ∃ (G : Finset ι) (c : U → ℚ),
        (∀ x ∈ R, ∃ a ∈ G, x ∈ S a) ∧
        (∀ x, x ∉ R → c x = 0) ∧
        (∀ x, 0 ≤ c x) ∧
        (G.card : ℚ) ≤ ∑ x ∈ R, c x ∧
        (∀ a : ι, ∑ x ∈ S a ∩ R, c x ≤ harm (S a ∩ R).card) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro R hRm
      by_cases hRne : R.Nonempty
      · obtain ⟨x0, hx0⟩ := hRne
        obtain ⟨a0, ha0⟩ := hex_step x0
        have hιne : (Finset.univ : Finset ι).Nonempty := ⟨a0, Finset.mem_univ _⟩
        obtain ⟨astar, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
          (fun a => (S a ∩ R).card) hιne
        have hpos : 0 < (S astar ∩ R).card := by
          have h1 : 0 < (S a0 ∩ R).card := Finset.card_pos.2 ⟨x0, Finset.mem_inter.2 ⟨ha0, hx0⟩⟩
          exact lt_of_lt_of_le h1 (hmax a0 (Finset.mem_univ _))
        set R' := R \ S astar
        have hR'lt : R'.card < m := by
          rw [← hRm]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
          rw [Finset.mem_inter] at hy
          have : y ∈ R' := heq ▸ hy.2
          exact (Finset.mem_sdiff.1 this).2 hy.1
        obtain ⟨G', c', hG'cov, hc'0, hc'pos, hG'card, hG'harm⟩ := ih R'.card hR'lt R' rfl
        let G := insert astar G'
        let c : U → ℚ := fun x => if x ∈ S astar ∩ R then (1 : ℚ) / ((S astar ∩ R).card : ℚ) else c' x
        refine ⟨G, c, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          by_cases hxS : x ∈ S astar
          · exact ⟨astar, Finset.mem_insert_self _ _, hxS⟩
          · obtain ⟨a, ha, hxa⟩ := hG'cov x (Finset.mem_sdiff.2 ⟨hx, hxS⟩)
            exact ⟨a, Finset.mem_insert_of_mem ha, hxa⟩
        · intro x hxR
          have h1 : x ∉ S astar ∩ R := fun h => hxR (Finset.mem_inter.1 h).2
          have h2 : x ∉ R' := fun h => hxR (Finset.mem_sdiff.1 h).1
          simp only [c, h1, ite_false]
          exact hc'0 x h2
        · intro x
          dsimp only [c]
          split_ifs
          · positivity
          · exact hc'pos x
        · have hdisj : Disjoint (S astar ∩ R) R' := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).1
          have hunion : (S astar ∩ R) ∪ R' = R := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, R']
            tauto
          have hsumR : ∑ x ∈ R, c x = 1 + ∑ x ∈ R', c' x := by
            rw [← hunion, Finset.sum_union hdisj]
            have hs1 : ∑ x ∈ S astar ∩ R, c x = 1 := by
              have hs1' : ∑ x ∈ S astar ∩ R, c x =
                  ∑ _x ∈ S astar ∩ R, (1 : ℚ) / ((S astar ∩ R).card : ℚ) :=
                Finset.sum_congr rfl (fun x hx => by simp only [c, hx, ite_true])
              rw [hs1', Finset.sum_const, nsmul_eq_mul]
              have hne0 : ((S astar ∩ R).card : ℚ) ≠ 0 := by positivity
              field_simp [hne0]
            have hs2 : ∑ x ∈ R', c x = ∑ x ∈ R', c' x := by
              apply Finset.sum_congr rfl
              intro x hx
              have hnot : x ∉ S astar ∩ R := fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 h).1
              simp only [c, hnot, ite_false]
            rw [hs1, hs2]
          have hGc : (G.card : ℚ) ≤ (G'.card : ℚ) + 1 := by
            have := Finset.card_insert_le astar G'
            exact_mod_cast this
          linarith
        · intro a
          have hdisj : Disjoint (S a ∩ (S astar ∩ R)) (S a ∩ R') := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2).2
              (Finset.mem_inter.1 (Finset.mem_inter.1 hx1).2).1
          have hunion : (S a ∩ (S astar ∩ R)) ∪ (S a ∩ R') = S a ∩ R := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, R']
            tauto
          have hcard_eq : (S a ∩ (S astar ∩ R)).card + (S a ∩ R').card = (S a ∩ R).card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hle_b : (S a ∩ R').card ≤ (S a ∩ R).card := by omega
          have hle_m : (S a ∩ R).card ≤ (S astar ∩ R).card := hmax a (Finset.mem_univ _)
          have hsum_a : ∑ x ∈ S a ∩ R, c x =
              (((S a ∩ R).card - (S a ∩ R').card : Nat) : ℚ) / ((S astar ∩ R).card : ℚ) +
              ∑ x ∈ S a ∩ R', c' x := by
            rw [← hunion, Finset.sum_union hdisj]
            have hs1 : ∑ x ∈ S a ∩ (S astar ∩ R), c x =
                (((S a ∩ R).card - (S a ∩ R').card : Nat) : ℚ) / ((S astar ∩ R).card : ℚ) := by
              have hs1' : ∑ x ∈ S a ∩ (S astar ∩ R), c x =
                  ∑ _x ∈ S a ∩ (S astar ∩ R), (1 : ℚ) / ((S astar ∩ R).card : ℚ) :=
                Finset.sum_congr rfl (fun x hx => by simp only [c, (Finset.mem_inter.1 hx).2, ite_true])
              rw [hs1', Finset.sum_const, nsmul_eq_mul, mul_one_div]
              congr 2
              omega
            have hs2 : ∑ x ∈ S a ∩ R', c x = ∑ x ∈ S a ∩ R', c' x := by
              apply Finset.sum_congr rfl
              intro x hx
              have hnot : x ∉ S astar ∩ R :=
                fun h => (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).2 (Finset.mem_inter.1 h).1
              simp only [c, hnot, ite_false]
            rw [hs1, hs2, hunion]
          rw [hsum_a]
          have hstep := harm_le_of_step hle_b hle_m
          have hih := hG'harm a
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hRne
        subst hRne
        refine ⟨∅, fun _ => 0, by simp, by simp, by intro _; rfl, by simp, ?_⟩
        intro a; simp [harm]
  obtain ⟨G, c, hGcov, _, hcpos, hGcard, hGharm⟩ := hind (Finset.univ : Finset U).card Finset.univ rfl
  refine ⟨G, fun x => hGcov x (Finset.mem_univ _), ?_⟩
  have h1 : ∑ x : U, c x ≤ ∑ x : U, c x * ∑ a ∈ Finset.univ.filter (fun a => x ∈ S a), μ a := by
    apply Finset.sum_le_sum
    intro x _
    calc c x = c x * 1 := (mul_one _).symm
      _ ≤ c x * ∑ a ∈ Finset.univ.filter (fun a => x ∈ S a), μ a :=
        mul_le_mul_of_nonneg_left (hcov x) (hcpos x)
  have hswap : ∑ x : U, c x * ∑ a ∈ Finset.univ.filter (fun a => x ∈ S a), μ a =
      ∑ a : ι, μ a * ∑ x ∈ S a, c x := by
    calc ∑ x : U, c x * ∑ a ∈ Finset.univ.filter (fun a => x ∈ S a), μ a
        = ∑ x : U, ∑ a : ι, if x ∈ S a then c x * μ a else 0 := by
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ a : ι, ∑ x : U, if x ∈ S a then c x * μ a else 0 := Finset.sum_comm
      _ = ∑ a : ι, μ a * ∑ x ∈ S a, c x := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hf : Finset.univ.filter (fun x : U => x ∈ S a) = S a := by ext x; simp
          rw [hf]
          apply Finset.sum_congr rfl; intro x _; ring
  have h2 : ∑ a : ι, μ a * ∑ x ∈ S a, c x ≤ harm K * W := by
    rw [← hW, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have ha := hGharm a
    rw [Finset.inter_univ] at ha
    have hha : ∑ x ∈ S a, c x ≤ harm K := ha.trans (harm_mono (hK a))
    calc μ a * ∑ x ∈ S a, c x ≤ μ a * harm K := mul_le_mul_of_nonneg_left hha (hμ0 a)
      _ = harm K * μ a := mul_comm _ _
  linarith

end BinomialAndGreedy

section CubicalMulticover

private abbrev Triple (q : Nat) := Equiv.Perm (Fin q) × Equiv.Perm (Fin q) × Equiv.Perm (Fin q)

private def evalEvenFun {q : Nat} (T : Triple q) (b : Fin q → Bool) (i : Fin (2 * q)) : Fin (2 * q) :=
  if hi : i.val < q then
    let r : Fin q := ⟨i.val, hi⟩
    if b r then ⟨(T.2.1 r).val, by omega⟩
    else ⟨q + (T.2.2 r).val, by omega⟩
  else
    let r : Fin q := T.1.symm ⟨i.val - q, by omega⟩
    if b r then ⟨q + (T.2.2 r).val, by omega⟩
    else ⟨(T.2.1 r).val, by omega⟩

private def evalEvenInv {q : Nat} (T : Triple q) (b : Fin q → Bool) (j : Fin (2 * q)) : Fin (2 * q) :=
  if hj : j.val < q then
    let r : Fin q := T.2.1.symm ⟨j.val, hj⟩
    if b r then ⟨r.val, by omega⟩
    else ⟨q + (T.1 r).val, by omega⟩
  else
    let r : Fin q := T.2.2.symm ⟨j.val - q, by omega⟩
    if b r then ⟨q + (T.1 r).val, by omega⟩
    else ⟨r.val, by omega⟩

private def evalEven {q : Nat} (T : Triple q) (b : Fin q → Bool) : Equiv.Perm (Fin (2 * q)) where
  toFun := evalEvenFun T b
  invFun := evalEvenInv T b
  left_inv i := by
    by_cases hi : i.val < q
    · set r : Fin q := ⟨i.val, hi⟩
      cases hbr : b r with
      | true =>
        have h1 : evalEvenFun T b i = ⟨(T.2.1 r).val, by omega⟩ := by
          simp [evalEvenFun, hi, r, hbr]
        rw [h1]
        have hlt : (T.2.1 r).val < q := (T.2.1 r).isLt
        ext; simp [evalEvenInv, hlt, hbr, r]
      | false =>
        have h1 : evalEvenFun T b i = ⟨q + (T.2.2 r).val, by omega⟩ := by
          simp [evalEvenFun, hi, r, hbr]
        rw [h1]
        have hge : ¬ q + (T.2.2 r).val < q := by omega
        have hsub : (⟨q + (T.2.2 r).val - q, by omega⟩ : Fin q) = T.2.2 r := by ext; simp
        ext; simp [evalEvenInv, hge, hsub, hbr, r]
    · set t : Fin q := ⟨i.val - q, by omega⟩
      set r : Fin q := T.1.symm t
      have hfr : (T.1 r).val = i.val - q := by simp [r, t]
      cases hbr : b r with
      | true =>
        have h1 : evalEvenFun T b i = ⟨q + (T.2.2 r).val, by omega⟩ := by
          simp [evalEvenFun, hi, r, t, hbr]
        rw [h1]
        have hge : ¬ q + (T.2.2 r).val < q := by omega
        have hsub : (⟨q + (T.2.2 r).val - q, by omega⟩ : Fin q) = T.2.2 r := by ext; simp
        ext; simp [evalEvenInv, hge, hsub, hbr, hfr]; omega
      | false =>
        have h1 : evalEvenFun T b i = ⟨(T.2.1 r).val, by omega⟩ := by
          simp [evalEvenFun, hi, r, t, hbr]
        rw [h1]
        have hlt : (T.2.1 r).val < q := (T.2.1 r).isLt
        ext; simp [evalEvenInv, hlt, hbr, hfr]; omega
  right_inv j := by
    by_cases hj : j.val < q
    · set c : Fin q := ⟨j.val, hj⟩
      set r : Fin q := T.2.1.symm c
      have hgr : (T.2.1 r).val = j.val := by simp [r, c]
      cases hbr : b r with
      | true =>
        have h1 : evalEvenInv T b j = ⟨r.val, by omega⟩ := by
          simp [evalEvenInv, hj, r, c, hbr]
        rw [h1]
        have hlt : r.val < q := r.isLt
        ext; simp [evalEvenFun, hlt, hbr, hgr]
      | false =>
        have h1 : evalEvenInv T b j = ⟨q + (T.1 r).val, by omega⟩ := by
          simp [evalEvenInv, hj, r, c, hbr]
        rw [h1]
        have hge : ¬ q + (T.1 r).val < q := by omega
        have hsub : (⟨q + (T.1 r).val - q, by omega⟩ : Fin q) = T.1 r := by ext; simp
        ext; simp [evalEvenFun, hge, hsub, hbr, hgr]
    · set c : Fin q := ⟨j.val - q, by omega⟩
      set r : Fin q := T.2.2.symm c
      have hhr : (T.2.2 r).val = j.val - q := by simp [r, c]
      cases hbr : b r with
      | true =>
        have h1 : evalEvenInv T b j = ⟨q + (T.1 r).val, by omega⟩ := by
          simp [evalEvenInv, hj, r, c, hbr]
        rw [h1]
        have hge : ¬ q + (T.1 r).val < q := by omega
        have hsub : (⟨q + (T.1 r).val - q, by omega⟩ : Fin q) = T.1 r := by ext; simp
        ext; simp [evalEvenFun, hge, hsub, hbr, hhr]; omega
      | false =>
        have h1 : evalEvenInv T b j = ⟨r.val, by omega⟩ := by
          simp [evalEvenInv, hj, r, c, hbr]
        rw [h1]
        have hlt : r.val < q := r.isLt
        ext; simp [evalEvenFun, hlt, hbr, hhr]; omega

private def cubeEven {q : Nat} (T : Triple q) : Finset (Equiv.Perm (Fin (2 * q))) :=
  Finset.univ.image (evalEven T)

private lemma cubeEven_card_le {q : Nat} (T : Triple q) : (cubeEven T).card ≤ 2 ^ q := by
  calc (cubeEven T).card ≤ (Finset.univ : Finset (Fin q → Bool)).card := Finset.card_image_le
    _ = 2 ^ q := by simp

private lemma cubeEven_degree_ge {q : Nat} (σ : Equiv.Perm (Fin (2 * q))) :
    ∃ j ≤ q, j.factorial * (q - j).factorial ≤
      (Finset.univ.filter (fun T : Triple q => σ ∈ cubeEven T)).card := by
  classical
  let S0 : Finset (Fin q) := Finset.univ.filter (fun r : Fin q => (σ ⟨r.val, by omega⟩).val < q)
  let T0 : Finset (Fin q) := Finset.univ.filter (fun t : Fin q => q ≤ (σ ⟨q + t.val, by omega⟩).val)
  let T1 : Finset (Fin q) := Finset.univ.filter (fun t : Fin q => (σ ⟨q + t.val, by omega⟩).val < q)
  have hT_card : S0.card = T0.card := by
    let lo : Finset (Fin (2 * q)) := Finset.univ.filter (fun i => (σ i).val < q)
    have hlo_card : lo.card = q := by
      have h1 : lo.image σ = Finset.univ.filter (fun j : Fin (2 * q) => j.val < q) := by
        ext j
        simp only [Finset.mem_image, lo, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj; exact ⟨σ.symm j, by simpa using hj, by simp⟩
      have h2 : (Finset.univ.filter (fun j : Fin (2 * q) => j.val < q)).card = q := by
        let emb : Fin q → Fin (2 * q) := fun r => ⟨r.val, by omega⟩
        have hbi : (Finset.univ.filter (fun j : Fin (2 * q) => j.val < q)) =
            (Finset.univ : Finset (Fin q)).image emb := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
          · rintro ⟨r, rfl⟩; exact r.isLt
        rw [hbi, Finset.card_image_of_injective (Finset.univ : Finset (Fin q))
          (fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h))]
        simp
      rw [← Finset.card_image_of_injective lo σ.injective, h1, h2]
    have hlo_split : lo.card = S0.card + T1.card := by
      let f0 : Fin q → Fin (2 * q) := fun r => ⟨r.val, by omega⟩
      let f1 : Fin q → Fin (2 * q) := fun t => ⟨q + t.val, by omega⟩
      have hdisj : Disjoint (S0.image f0) (T1.image f1) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.1 hx0 with ⟨r, _, rfl⟩
        rcases Finset.mem_image.1 hx1 with ⟨t, _, heq⟩
        have := congrArg Fin.val heq
        simp only [f0, f1] at this
        omega
      have hunion : S0.image f0 ∪ T1.image f1 = lo := by
        ext i
        simp only [Finset.mem_union, Finset.mem_image, S0, T1, lo, Finset.mem_filter,
          Finset.mem_univ, true_and, f0, f1]
        constructor
        · rintro (⟨r, hr, rfl⟩ | ⟨t, ht, rfl⟩)
          · exact hr
          · exact ht
        · intro hi
          have hilt := i.isLt
          by_cases hlt : i.val < q
          · left; exact ⟨⟨i.val, hlt⟩, hi, rfl⟩
          · right
            refine ⟨⟨i.val - q, by omega⟩, ?_, ?_⟩
            · have heq : (⟨q + (i.val - q), by omega⟩ : Fin (2 * q)) = i := by ext; dsimp only; omega
              rwa [heq]
            · ext; dsimp only; omega
      have hf0_inj : Function.Injective f0 := fun a b h => Fin.ext (by simpa [f0] using congrArg Fin.val h)
      have hf1_inj : Function.Injective f1 := fun a b h => by
        have := congrArg Fin.val h; simp only [f1] at this; exact Fin.ext (by omega)
      rw [← hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S0 hf0_inj,
        Finset.card_image_of_injective T1 hf1_inj]
    have hT01 : T0.card + T1.card = q := by
      have hdisj : Disjoint T0 T1 := by
        rw [Finset.disjoint_left]; intro t ht0 ht1
        simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at ht0 ht1
        omega
      have hun : T0 ∪ T1 = Finset.univ := by
        ext t; simp only [Finset.mem_union, T0, T1, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; omega
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    omega
  have hj_le : S0.card ≤ q := by
    calc S0.card ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_le_univ _
      _ = q := by simp
  refine ⟨S0.card, hj_le, ?_⟩
  have hcomp_card : (S0ᶜ : Finset (Fin q)).card = (T0ᶜ : Finset (Fin q)).card := by
    simp [Finset.card_compl, hT_card]
  have heq0 : Fintype.card S0 = Fintype.card T0 := by simp [hT_card]
  have heq1 : Fintype.card (S0ᶜ : Finset (Fin q)) = Fintype.card (T0ᶜ : Finset (Fin q)) := by
    simp only [Fintype.card_coe, hcomp_card]
  let e0 : S0 ≃ T0 := Fintype.equivOfCardEq heq0
  let e1 : (S0ᶜ : Finset (Fin q)) ≃ (T0ᶜ : Finset (Fin q)) := Fintype.equivOfCardEq heq1
  let mkF : Equiv.Perm S0 × Equiv.Perm (S0ᶜ : Finset (Fin q)) → Equiv.Perm (Fin q) :=
    fun ⟨π0, π1⟩ =>
      { toFun := fun r =>
          if hr : r ∈ S0 then (e0 (π0 ⟨r, hr⟩)).1
          else (e1 (π1 ⟨r, Finset.mem_compl.2 hr⟩)).1
        invFun := fun t =>
          if ht : t ∈ T0 then (π0.symm (e0.symm ⟨t, ht⟩)).1
          else (π1.symm (e1.symm ⟨t, Finset.mem_compl.2 ht⟩)).1
        left_inv := fun r => by
          dsimp only
          by_cases hr : r ∈ S0
          · have hmem : (e0 (π0 ⟨r, hr⟩)).1 ∈ T0 := (e0 (π0 ⟨r, hr⟩)).2
            simp [hr, hmem]
          · have hmem : (e1 (π1 ⟨r, Finset.mem_compl.2 hr⟩)).1 ∉ T0 :=
              Finset.mem_compl.1 (e1 (π1 ⟨r, Finset.mem_compl.2 hr⟩)).2
            simp [hr, hmem]
        right_inv := fun t => by
          dsimp only
          by_cases ht : t ∈ T0
          · have hmem : (π0.symm (e0.symm ⟨t, ht⟩)).1 ∈ S0 := (π0.symm (e0.symm ⟨t, ht⟩)).2
            simp [ht, hmem]
          · have hmem : (π1.symm (e1.symm ⟨t, Finset.mem_compl.2 ht⟩)).1 ∉ S0 :=
              Finset.mem_compl.1 (π1.symm (e1.symm ⟨t, Finset.mem_compl.2 ht⟩)).2
            simp [ht, hmem] }
  have hmkF_inj : Function.Injective mkF := by
    intro ⟨π0, π1⟩ ⟨π0', π1'⟩ h
    apply Prod.ext
    · ext r
      have := congrArg (fun f : Equiv.Perm (Fin q) => f r.1) h
      simp only [mkF, Equiv.coe_fn_mk, r.2, dite_true] at this
      have he := Subtype.ext this
      exact congrArg (fun x : S0 => x.1.val) (e0.injective he)
    · ext r
      have hnr : r.1 ∉ S0 := Finset.mem_compl.1 r.2
      have := congrArg (fun f : Equiv.Perm (Fin q) => f r.1) h
      simp only [mkF, Equiv.coe_fn_mk, hnr, dite_false] at this
      have he := Subtype.ext this
      exact congrArg (fun x : (S0ᶜ : Finset (Fin q)) => x.1.val) (e1.injective he)
  have hmkF_mem : ∀ p : Equiv.Perm S0 × Equiv.Perm (S0ᶜ : Finset (Fin q)),
      ∀ r : Fin q, r ∈ S0 ↔ mkF p r ∈ T0 := by
    intro ⟨π0, π1⟩ r
    by_cases hr : r ∈ S0
    · simp only [mkF, Equiv.coe_fn_mk, hr, dite_true, true_iff]
      exact (e0 (π0 ⟨r, hr⟩)).2
    · simp only [mkF, Equiv.coe_fn_mk, hr, dite_false, false_iff]
      exact Finset.mem_compl.1 (e1 (π1 ⟨r, Finset.mem_compl.2 hr⟩)).2
  have hexGH : ∀ f : Equiv.Perm (Fin q), (∀ r, r ∈ S0 ↔ f r ∈ T0) →
      ∃ g h : Equiv.Perm (Fin q), σ ∈ cubeEven (f, g, h) := by
    intro f hf
    let gFun : Fin q → Fin q := fun r =>
      if hr : r ∈ S0 then ⟨(σ ⟨r.val, by omega⟩).val, (Finset.mem_filter.1 hr).2⟩
      else ⟨(σ ⟨q + (f r).val, by omega⟩).val, by
        have hnt : f r ∉ T0 := fun h => hr ((hf r).2 h)
        simp only [T0, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnt
        exact hnt⟩
    have hg_inj : Function.Injective gFun := by
      intro r1 r2 heq
      have hv := congrArg Fin.val heq
      by_cases h1 : r1 ∈ S0 <;> by_cases h2 : r2 ∈ S0
      · simp only [gFun, h1, h2, dite_true] at hv
        have hσ : (⟨r1.val, by omega⟩ : Fin (2 * q)) = ⟨r2.val, by omega⟩ := σ.injective (Fin.ext hv)
        exact Fin.ext (by simpa using congrArg Fin.val hσ)
      · simp only [gFun, h1, h2, dite_true, dite_false] at hv
        have hσ := congrArg Fin.val (σ.injective (Fin.ext hv))
        dsimp only at hσ; omega
      · simp only [gFun, h1, h2, dite_true, dite_false] at hv
        have hσ := congrArg Fin.val (σ.injective (Fin.ext hv))
        dsimp only at hσ; omega
      · simp only [gFun, h1, h2, dite_false] at hv
        have hσ := congrArg Fin.val (σ.injective (Fin.ext hv))
        dsimp only at hσ
        exact f.injective (Fin.ext (by omega))
    let hFun : Fin q → Fin q := fun r =>
      if hr : r ∈ S0 then ⟨(σ ⟨q + (f r).val, by omega⟩).val - q, by omega⟩
      else ⟨(σ ⟨r.val, by omega⟩).val - q, by omega⟩
    have hh_inj : Function.Injective hFun := by
      intro r1 r2 heq
      have hv := congrArg Fin.val heq
      by_cases h1 : r1 ∈ S0 <;> by_cases h2 : r2 ∈ S0
      · simp only [hFun, h1, h2, dite_true] at hv
        have ha : q ≤ (σ ⟨q + (f r1).val, by omega⟩).val := (Finset.mem_filter.1 ((hf r1).1 h1)).2
        have hb : q ≤ (σ ⟨q + (f r2).val, by omega⟩).val := (Finset.mem_filter.1 ((hf r2).1 h2)).2
        have hveq : (σ ⟨q + (f r1).val, by omega⟩).val = (σ ⟨q + (f r2).val, by omega⟩).val := by omega
        have hσ := congrArg Fin.val (σ.injective (Fin.ext hveq))
        dsimp only at hσ
        exact f.injective (Fin.ext (by omega))
      · simp only [hFun, h1, h2, dite_true, dite_false] at hv
        have ha : q ≤ (σ ⟨q + (f r1).val, by omega⟩).val := (Finset.mem_filter.1 ((hf r1).1 h1)).2
        have hb : q ≤ (σ ⟨r2.val, by omega⟩).val := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h2; exact h2
        have hveq : (σ ⟨q + (f r1).val, by omega⟩).val = (σ ⟨r2.val, by omega⟩).val := by omega
        have hσ := congrArg Fin.val (σ.injective (Fin.ext hveq))
        dsimp only at hσ; omega
      · simp only [hFun, h1, h2, dite_true, dite_false] at hv
        have ha : q ≤ (σ ⟨r1.val, by omega⟩).val := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1; exact h1
        have hb : q ≤ (σ ⟨q + (f r2).val, by omega⟩).val := (Finset.mem_filter.1 ((hf r2).1 h2)).2
        have hveq : (σ ⟨r1.val, by omega⟩).val = (σ ⟨q + (f r2).val, by omega⟩).val := by omega
        have hσ := congrArg Fin.val (σ.injective (Fin.ext hveq))
        dsimp only at hσ; omega
      · simp only [hFun, h1, h2, dite_false] at hv
        have ha : q ≤ (σ ⟨r1.val, by omega⟩).val := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1; exact h1
        have hb : q ≤ (σ ⟨r2.val, by omega⟩).val := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h2; exact h2
        have hveq : (σ ⟨r1.val, by omega⟩).val = (σ ⟨r2.val, by omega⟩).val := by omega
        have hσ : (⟨r1.val, by omega⟩ : Fin (2 * q)) = ⟨r2.val, by omega⟩ := σ.injective (Fin.ext hveq)
        exact Fin.ext (by simpa using congrArg Fin.val hσ)
    let g : Equiv.Perm (Fin q) := Equiv.ofBijective gFun (Finite.injective_iff_bijective.1 hg_inj)
    let h : Equiv.Perm (Fin q) := Equiv.ofBijective hFun (Finite.injective_iff_bijective.1 hh_inj)
    refine ⟨g, h, Finset.mem_image.2 ⟨fun r => decide (r ∈ S0), Finset.mem_univ _, ?_⟩⟩
    ext i
    dsimp only [evalEven, evalEvenFun, Equiv.coe_fn_mk]
    by_cases hi : i.val < q
    · simp only [hi, dite_true]
      by_cases hr : (⟨i.val, hi⟩ : Fin q) ∈ S0
      · simp [hr, g, gFun]
      · have hge : q ≤ (σ i).val := by
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
          exact hr
        have hi' : (⟨i.val, by omega⟩ : Fin (2 * q)) = i := Fin.ext rfl
        simp only [hr, decide_false, Bool.false_eq_true, ite_false, h, Equiv.ofBijective_apply,
          hFun, dite_false, hi']
        omega
    · simp only [hi, dite_false]
      have hi_eq : (⟨q + (f (f.symm ⟨i.val - q, by omega⟩)).val, by omega⟩ : Fin (2 * q)) = i := by
        ext; dsimp only; rw [Equiv.apply_symm_apply]; dsimp only; omega
      by_cases hr : f.symm ⟨i.val - q, by omega⟩ ∈ S0
      · have hge : q ≤ (σ ⟨q + (f (f.symm ⟨i.val - q, by omega⟩)).val, by omega⟩).val :=
          (Finset.mem_filter.1 ((hf _).1 hr)).2
        have hge' : q ≤ (σ i).val := hi_eq ▸ hge
        simp only [hr, decide_true, ite_true, h, Equiv.ofBijective_apply, hFun, dite_true]
        rw [hi_eq]; omega
      · simp only [hr, decide_false, Bool.false_eq_true, ite_false, g, Equiv.ofBijective_apply,
          gFun, dite_false]
        rw [hi_eq]
  let φ : Equiv.Perm S0 × Equiv.Perm (S0ᶜ : Finset (Fin q)) → Triple q := fun p =>
    let f := mkF p
    let g := Classical.choose (hexGH f (hmkF_mem p))
    let h := Classical.choose (Classical.choose_spec (hexGH f (hmkF_mem p)))
    (f, g, h)
  have hφ_inj : Function.Injective φ := fun p1 p2 heq => hmkF_inj (congrArg Prod.fst heq)
  have hφ_mem : ∀ p, φ p ∈ Finset.univ.filter (fun T : Triple q => σ ∈ cubeEven T) := by
    intro p
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    exact Classical.choose_spec (Classical.choose_spec (hexGH (mkF p) (hmkF_mem p)))
  have hcard : Fintype.card (Equiv.Perm S0 × Equiv.Perm (S0ᶜ : Finset (Fin q))) =
      S0.card.factorial * (q - S0.card).factorial := by
    rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  rw [← hcard]
  calc Fintype.card (Equiv.Perm S0 × Equiv.Perm (S0ᶜ : Finset (Fin q)))
      = (Finset.univ.image φ).card := by rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ]
    _ ≤ (Finset.univ.filter (fun T : Triple q => σ ∈ cubeEven T)).card :=
        Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.1 hx with ⟨p, _, rfl⟩
          exact hφ_mem p)

private structure CubeSpec (n : Nat) where
  T : Triple ((n + 1) / 2)
  hodd : ∀ h1 : n % 2 = 1,
    T.2.2 (T.1.symm ⟨(n + 1) / 2 - 1, by omega⟩) = ⟨(n + 1) / 2 - 1, by omega⟩

private def evalCube {n : Nat} (hn : 1 ≤ n) (C : CubeSpec n) (b : Fin (n / 2) → Bool) :
    Equiv.Perm (Fin n) :=
  let q := (n + 1) / 2
  let k := n / 2
  let bFull : Fin q → Bool := fun r =>
    if hr : (C.T.1 r).val < k then b ⟨(C.T.1 r).val, hr⟩ else true
  let σE := evalEven C.T bFull
  have hlt : ∀ i : Fin n, (σE ⟨i.val, by omega⟩).val < n := by
    intro i
    by_cases heven : n % 2 = 0
    · have h2q : 2 * q = n := by omega
      have := (σE ⟨i.val, by omega⟩).isLt
      omega
    · have hodd1 : n % 2 = 1 := by omega
      have hlast : σE ⟨2 * q - 1, by omega⟩ = ⟨2 * q - 1, by omega⟩ := by
        have hge : ¬ (2 * q - 1 < (n + 1) / 2) := by omega
        simp only [σE, evalEven, Equiv.coe_fn_mk, evalEvenFun, hge, dite_false]
        have hsub : (⟨2 * q - 1 - (n + 1) / 2, by omega⟩ : Fin ((n + 1) / 2)) =
            ⟨(n + 1) / 2 - 1, by omega⟩ := by ext; dsimp only; omega
        have hb : bFull (C.T.1.symm ⟨(n + 1) / 2 - 1, by omega⟩) = true := by
          dsimp only [bFull]
          split_ifs with hlt
          · rw [Equiv.apply_symm_apply] at hlt; dsimp only at hlt; omega
          · rfl
        simp only [hsub, hb, ite_true, C.hodd hodd1]
        ext; dsimp only; omega
      have hne : (⟨i.val, by omega⟩ : Fin (2 * q)) ≠ ⟨2 * q - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hne' : σE ⟨i.val, by omega⟩ ≠ ⟨2 * q - 1, by omega⟩ := by
        rw [← hlast]; exact fun h => hne (σE.injective h)
      have hv : (σE ⟨i.val, by omega⟩).val ≠ 2 * q - 1 := fun h => hne' (Fin.ext h)
      have := (σE ⟨i.val, by omega⟩).isLt
      omega
  have hlt_inv : ∀ j : Fin n, (σE.symm ⟨j.val, by omega⟩).val < n := by
    intro j
    by_cases heven : n % 2 = 0
    · have := (σE.symm ⟨j.val, by omega⟩).isLt; omega
    · have hodd1 : n % 2 = 1 := by omega
      have hlast : σE ⟨2 * q - 1, by omega⟩ = ⟨2 * q - 1, by omega⟩ := by
        have hge : ¬ (2 * q - 1 < (n + 1) / 2) := by omega
        simp only [σE, evalEven, Equiv.coe_fn_mk, evalEvenFun, hge, dite_false]
        have hsub : (⟨2 * q - 1 - (n + 1) / 2, by omega⟩ : Fin ((n + 1) / 2)) =
            ⟨(n + 1) / 2 - 1, by omega⟩ := by ext; dsimp only; omega
        have hb : bFull (C.T.1.symm ⟨(n + 1) / 2 - 1, by omega⟩) = true := by
          dsimp only [bFull]
          split_ifs with hlt
          · rw [Equiv.apply_symm_apply] at hlt; dsimp only at hlt; omega
          · rfl
        simp only [hsub, hb, ite_true, C.hodd hodd1]
        ext; dsimp only; omega
      have hlast_inv : σE.symm ⟨2 * q - 1, by omega⟩ = ⟨2 * q - 1, by omega⟩ := by
        apply σE.injective; rw [Equiv.apply_symm_apply, hlast]
      have hne : (⟨j.val, by omega⟩ : Fin (2 * q)) ≠ ⟨2 * q - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hne' : σE.symm ⟨j.val, by omega⟩ ≠ ⟨2 * q - 1, by omega⟩ := by
        rw [← hlast_inv]; exact fun h => hne (σE.symm.injective h)
      have hv : (σE.symm ⟨j.val, by omega⟩).val ≠ 2 * q - 1 := fun h => hne' (Fin.ext h)
      have := (σE.symm ⟨j.val, by omega⟩).isLt
      omega
  { toFun := fun i => ⟨(σE ⟨i.val, by omega⟩).val, hlt i⟩
    invFun := fun j => ⟨(σE.symm ⟨j.val, by omega⟩).val, hlt_inv j⟩
    left_inv := fun i => by ext; dsimp only; simp
    right_inv := fun j => by ext; dsimp only; simp }

private lemma exists_cube_cover {n d : Nat} (hn : 1 ≤ n)
    (hbound : (n + 2) * n.factorial ≤ 2 ^ (d + n / 2)) :
    ∃ assign : Finset (Fin d) → CubeSpec n,
      ∀ σ : Equiv.Perm (Fin n), ∃ (A : Finset (Fin d)) (b : Fin (n / 2) → Bool),
        σ = evalCube hn (assign A) b := by
  classical
  set q := (n + 1) / 2
  set k := n / 2
  have hq_pos : 1 ≤ q := by omega
  let W_nat : Nat := q.factorial ^ 2 * q.choose (q / 2)
  have h2W : 2 ^ q * W_nat ≤ 2 * (2 * q).factorial := two_pow_mul_W_le q
  have hex_list : ∃ (G : Finset (CubeSpec n)),
      G.card ≤ 2 ^ d ∧
      ∀ σ : Equiv.Perm (Fin n), ∃ C ∈ G, ∃ b : Fin k → Bool, σ = evalCube hn C b := by
    by_cases heven : n % 2 = 0
    · have h2q : n = 2 * q := by omega
      have hk : k = q := by omega
      let S : Triple q → Finset (Equiv.Perm (Fin n)) := fun T =>
        Finset.univ.image (fun b : Fin k → Bool =>
          evalCube hn ⟨T, fun h1 => absurd h1 (by omega)⟩ b)
      have hS_card : ∀ T, (S T).card ≤ 2 ^ q := by
        intro T
        calc (S T).card ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
          _ = 2 ^ k := by simp
          _ = 2 ^ q := by rw [hk]
      let μ : Triple q → ℚ := fun _ => (q.choose (q / 2) : ℚ) / (q.factorial : ℚ)
      have hμ0 : ∀ T, 0 ≤ μ T := fun _ => by positivity
      have hW_sum : ∑ T : Triple q, μ T = (W_nat : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcardT : Fintype.card (Triple q) = q.factorial ^ 3 := by
          simp [Triple, Fintype.card_perm, pow_three]
        rw [hcardT]
        have hqf : (q.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
        dsimp only [μ, W_nat]
        push_cast
        field_simp [hqf]
      have hcov : ∀ σ : Equiv.Perm (Fin n),
          (1 : ℚ) ≤ ∑ T ∈ Finset.univ.filter (fun T => σ ∈ S T), μ T := by
        intro σ
        let eN : Fin n ≃ Fin (2 * q) := Fin.castOrderIso h2q |>.toEquiv
        let σE : Equiv.Perm (Fin (2 * q)) := eN.symm.trans (σ.trans eN)
        obtain ⟨j, hjq, hdeg⟩ := cubeEven_degree_ge σE
        have hsub : Finset.univ.filter (fun T : Triple q => σE ∈ cubeEven T) ⊆
            Finset.univ.filter (fun T : Triple q => σ ∈ S T) := by
          intro T hT
          rw [Finset.mem_filter] at hT ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_image.1 hT.2 with ⟨bE, _, hbE⟩
          refine Finset.mem_image.2 ⟨fun m => bE (T.1.symm ⟨m.val, by omega⟩), Finset.mem_univ _, ?_⟩
          ext i
          have h1 : (evalCube hn ⟨T, fun h1 => absurd h1 (by omega)⟩
              (fun m => bE (T.1.symm ⟨m.val, by omega⟩)) i).val =
              (evalEven T bE ⟨i.val, by omega⟩).val := by
            have hb_eq : (fun r : Fin q =>
                if hr : (T.1 r).val < k then bE (T.1.symm ⟨(T.1 r).val, by omega⟩) else true) = bE := by
              ext r
              have hrlt : (T.1 r).val < k := by rw [hk]; exact (T.1 r).isLt
              simp only [hrlt, dite_true]
              have hfin : (⟨(T.1 r).val, by omega⟩ : Fin q) = T.1 r := Fin.ext rfl
              rw [hfin, Equiv.symm_apply_apply]
            dsimp only [evalCube, Equiv.coe_fn_mk]
            rw [hb_eq]
          rw [h1, hbE]
          simp [σE, eN]
        have hcard_ge : j.factorial * (q - j).factorial ≤
            (Finset.univ.filter (fun T : Triple q => σ ∈ S T)).card :=
          hdeg.trans (Finset.card_le_card hsub)
        rw [Finset.sum_const, nsmul_eq_mul]
        have hqf : (0 : ℚ) < (q.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos q
        rw [mul_div_assoc', one_le_div hqf]
        have hfact_eq : q.choose j * (j.factorial * (q - j).factorial) = q.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial hjq
          linarith
        have hcm : q.choose j ≤ q.choose (q / 2) := Nat.choose_le_middle j q
        have hnat : q.factorial ≤
            (Finset.univ.filter (fun T : Triple q => σ ∈ S T)).card * q.choose (q / 2) := by
          calc q.factorial = (j.factorial * (q - j).factorial) * q.choose j := by linarith
            _ ≤ (Finset.univ.filter (fun T : Triple q => σ ∈ S T)).card * q.choose (q / 2) :=
              Nat.mul_le_mul hcard_ge hcm
        exact_mod_cast hnat
      obtain ⟨GT, hGTcov, hGTcard⟩ := greedy_set_cover S (2 ^ q) μ (W_nat : ℚ)
        hS_card hμ0 hW_sum hcov
      have hGT_nat : GT.card ≤ (q + 1) * W_nat := by
        have hH := harm_two_pow_le q
        have hWnn : (0 : ℚ) ≤ (W_nat : ℚ) := by positivity
        have hle : (GT.card : ℚ) ≤ ((q + 1 : Nat) : ℚ) * (W_nat : ℚ) := by
          calc (GT.card : ℚ) ≤ harm (2 ^ q) * (W_nat : ℚ) := hGTcard
            _ ≤ ((q + 1 : Nat) : ℚ) * (W_nat : ℚ) := by
              push_cast; exact mul_le_mul_of_nonneg_right hH hWnn
        exact_mod_cast hle
      have hGT_2d : GT.card ≤ 2 ^ d := by
        have hmul : 2 ^ q * GT.card ≤ 2 ^ q * 2 ^ d := by
          calc 2 ^ q * GT.card ≤ 2 ^ q * ((q + 1) * W_nat) := Nat.mul_le_mul_left _ hGT_nat
            _ = (q + 1) * (2 ^ q * W_nat) := by ring
            _ ≤ (q + 1) * (2 * (2 * q).factorial) := Nat.mul_le_mul_left _ h2W
            _ = (2 * q + 2) * (2 * q).factorial := by ring
            _ = (n + 2) * n.factorial := by rw [← h2q]
            _ ≤ 2 ^ (d + k) := hbound
            _ = 2 ^ q * 2 ^ d := by rw [hk, Nat.pow_add, Nat.mul_comm]
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      let embed : Triple q → CubeSpec n := fun T => ⟨T, fun h1 => absurd h1 (by omega)⟩
      refine ⟨GT.image embed, (Finset.card_image_le).trans hGT_2d, ?_⟩
      intro σ
      obtain ⟨T, hT, hσ⟩ := hGTcov σ
      rcases Finset.mem_image.1 hσ with ⟨b, _, rfl⟩
      exact ⟨embed T, Finset.mem_image_of_mem embed hT, b, rfl⟩
    · have hodd1 : n % 2 = 1 := by omega
      have h2q : n + 1 = 2 * q := by omega
      have hk : k = q - 1 := by omega
      let lastQ : Fin q := ⟨q - 1, by omega⟩
      let OddT := { T : Triple q // T.2.2 (T.1.symm lastQ) = lastQ }
      let toSpec : OddT → CubeSpec n := fun T => ⟨T.1, fun _ => T.2⟩
      let S : OddT → Finset (Equiv.Perm (Fin n)) := fun T =>
        Finset.univ.image (fun b : Fin k → Bool => evalCube hn (toSpec T) b)
      have hS_card : ∀ T, (S T).card ≤ 2 ^ (q - 1) := by
        intro T
        calc (S T).card ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
          _ = 2 ^ k := by simp
          _ = 2 ^ (q - 1) := by rw [hk]
      let μ : OddT → ℚ := fun _ => (q.choose (q / 2) : ℚ) / (q.factorial : ℚ)
      have hμ0 : ∀ T, 0 ≤ μ T := fun _ => by positivity
      have hcardOdd : Fintype.card OddT = q.factorial * q.factorial * (q - 1).factorial := by
        have hfib : Fintype.card OddT =
            ∑ fg : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
              (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h (fg.1.symm lastQ) = lastQ)).card := by
          rw [Fintype.card_subtype]
          let proj : Triple q → Equiv.Perm (Fin q) × Equiv.Perm (Fin q) := fun T => (T.1, T.2.1)
          rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl
          intro ⟨f0, g0⟩ _
          have heq : ((Finset.univ.filter (fun T : Triple q => T.2.2 (T.1.symm lastQ) = lastQ)).filter
              (fun T => proj T = (f0, g0))) =
              (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h (f0.symm lastQ) = lastQ)).image
                (fun h => (f0, g0, h)) := by
            ext ⟨f, g, h⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, proj,
              Prod.mk.injEq]
            constructor
            · rintro ⟨hh, rfl, rfl⟩; exact ⟨h, hh, rfl, rfl, rfl⟩
            · rintro ⟨h', hh', h1, h2, h3⟩; subst h1; subst h2; subst h3; exact ⟨hh', rfl, rfl⟩
          rw [heq, Finset.card_image_of_injective _ (fun a b hab => by
            injection hab with _ h2; injection h2)]
        have hinner : ∀ x : Fin q,
            (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h x = lastQ)).card = (q - 1).factorial := by
          intro x
          have h1 : (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h x = lastQ)).card =
              (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h lastQ = lastQ)).card := by
            let sw : Equiv.Perm (Fin q) := Equiv.swap x lastQ
            have hbi : (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h x = lastQ)) =
                (Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h lastQ = lastQ)).image
                  (fun h => h * sw) := by
              ext h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hh
                refine ⟨h * sw, ?_, by simp [sw, mul_assoc]⟩
                simp [sw, hh]
              · rintro ⟨h', hh', rfl⟩
                simp [sw, hh']
            rw [hbi, Finset.card_image_of_injective _ (mul_left_injective sw)]
          rw [h1]
          let eSub : { y : Fin q // y ≠ lastQ } ≃ Fin (q - 1) :=
            { toFun := fun y => ⟨y.1.val, by
                have hne : y.1.val ≠ q - 1 := fun h => y.2 (Fin.ext h)
                have := y.1.isLt; omega⟩
              invFun := fun z => ⟨⟨z.val, by omega⟩, fun h => by
                have := congrArg Fin.val h; dsimp only [lastQ] at this; omega⟩
              left_inv := fun y => by ext; rfl
              right_inv := fun z => by ext; rfl }
          let toP : Equiv.Perm (Fin (q - 1)) → Equiv.Perm (Fin q) := fun π =>
            { toFun := fun y => if hy : y = lastQ then lastQ else (eSub.symm (π (eSub ⟨y, hy⟩))).1
              invFun := fun y => if hy : y = lastQ then lastQ else (eSub.symm (π.symm (eSub ⟨y, hy⟩))).1
              left_inv := fun y => by
                dsimp only
                by_cases hy : y = lastQ
                · simp [hy]
                · have hne : (eSub.symm (π (eSub ⟨y, hy⟩))).1 ≠ lastQ := (eSub.symm _).2
                  simp [hy, hne]
              right_inv := fun y => by
                dsimp only
                by_cases hy : y = lastQ
                · simp [hy]
                · have hne : (eSub.symm (π.symm (eSub ⟨y, hy⟩))).1 ≠ lastQ := (eSub.symm _).2
                  simp [hy, hne] }
          have htoP_inj : Function.Injective toP := by
            intro π1 π2 heq
            ext z
            have hz : (eSub.symm z).1 ≠ lastQ := (eSub.symm z).2
            have := congrArg (fun f : Equiv.Perm (Fin q) => f (eSub.symm z).1) heq
            simp only [toP, Equiv.coe_fn_mk, hz, dite_false] at this
            have hsub := Subtype.ext this
            have h2 := eSub.symm.injective hsub
            simpa using congrArg Fin.val h2
          have htoP_im : Finset.univ.image toP =
              Finset.univ.filter (fun h : Equiv.Perm (Fin q) => h lastQ = lastQ) := by
            ext h
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
            constructor
            · rintro ⟨π, rfl⟩; simp [toP]
            · intro hh
              let π : Equiv.Perm (Fin (q - 1)) :=
                { toFun := fun z => eSub ⟨h (eSub.symm z).1, fun he => (eSub.symm z).2 (h.injective (he.trans hh.symm))⟩
                  invFun := fun z => eSub ⟨h.symm (eSub.symm z).1, fun he =>
                    (eSub.symm z).2 (h.symm.injective (he.trans (by apply h.injective; simp [hh])))⟩
                  left_inv := fun z => by
                    dsimp only
                    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
                    exact eSub.apply_symm_apply z
                  right_inv := fun z => by
                    dsimp only
                    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
                    exact eSub.apply_symm_apply z }
              refine ⟨π, ?_⟩
              ext y
              by_cases hy : y = lastQ
              · simp [toP, hy, hh]
              · simp [toP, π, hy]
          rw [← htoP_im, Finset.card_image_of_injective _ htoP_inj, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin]
        rw [hfib]
        simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
          Fintype.card_fin, smul_eq_mul]
      have hW_sum : ∑ T : OddT, μ T = (W_nat : ℚ) / (q : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardOdd]
        have hqf : (q.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hqfac : q * (q - 1).factorial = q.factorial := by
          have h1 : (q - 1 + 1) * (q - 1).factorial = (q - 1 + 1).factorial := Nat.factorial_succ (q - 1)
          have h2 : q - 1 + 1 = q := by omega
          rwa [h2] at h1
        have hqfacQ : (q : ℚ) * ((q - 1).factorial : ℚ) = (q.factorial : ℚ) := by exact_mod_cast hqfac
        dsimp only [μ, W_nat]
        push_cast
        field_simp [hqf, hq0]
        nlinarith [hqfacQ]
      have hcov : ∀ σ : Equiv.Perm (Fin n),
          (1 : ℚ) ≤ ∑ T ∈ Finset.univ.filter (fun T : OddT => σ ∈ S T), μ T := by
        intro σ
        let σE : Equiv.Perm (Fin (2 * q)) :=
          { toFun := fun i =>
              if hi : i.val < n then ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ else ⟨2 * q - 1, by omega⟩
            invFun := fun j =>
              if hj : j.val < n then ⟨(σ.symm ⟨j.val, hj⟩).val, by omega⟩ else ⟨2 * q - 1, by omega⟩
            left_inv := fun i => by
              dsimp only
              by_cases hi : i.val < n
              · simp [hi, (σ ⟨i.val, hi⟩).isLt]
              · have hge : ¬ (2 * q - 1 < n) := by omega
                ext; simp [hi, hge]; omega
            right_inv := fun j => by
              dsimp only
              by_cases hj : j.val < n
              · simp [hj, (σ.symm ⟨j.val, hj⟩).isLt]
              · have hge : ¬ (2 * q - 1 < n) := by omega
                ext; simp [hj, hge]; omega }
        obtain ⟨j, hjq, hdeg⟩ := cubeEven_degree_ge σE
        have hmemOdd : ∀ T : Triple q, σE ∈ cubeEven T →
            ∃ hT : T.2.2 (T.1.symm lastQ) = lastQ, σ ∈ S ⟨T, hT⟩ := by
          intro T hT
          rcases Finset.mem_image.1 hT with ⟨bE, _, hbE⟩
          have hlast_eq : evalEven T bE ⟨2 * q - 1, by omega⟩ = ⟨2 * q - 1, by omega⟩ := by
            rw [hbE]
            dsimp only [σE, Equiv.coe_fn_mk]
            have hge : ¬ (2 * q - 1 < n) := by omega
            simp [hge]
          have hge_q : ¬ (2 * q - 1 < q) := by omega
          have hsub : (⟨2 * q - 1 - q, by omega⟩ : Fin q) = lastQ := by ext; dsimp only [lastQ]; omega
          have hval_last := congrArg Fin.val hlast_eq
          dsimp only [evalEven, evalEvenFun, Equiv.coe_fn_mk] at hval_last
          simp only [hge_q, dite_false, hsub] at hval_last
          have hb_true : bE (T.1.symm lastQ) = true := by
            cases hbv : bE (T.1.symm lastQ) with
            | true => rfl
            | false =>
              simp only [hbv, Bool.false_eq_true, ite_false] at hval_last
              have := (T.2.1 (T.1.symm lastQ)).isLt
              omega
          simp only [hb_true, ite_true] at hval_last
          have hhlast : T.2.2 (T.1.symm lastQ) = lastQ := by
            ext; dsimp only [lastQ] at hval_last ⊢; omega
          refine ⟨hhlast, Finset.mem_image.2 ⟨fun m => bE (T.1.symm ⟨m.val, by omega⟩), Finset.mem_univ _, ?_⟩⟩
          ext i
          have h1 : (evalCube hn (toSpec ⟨T, hhlast⟩) (fun m => bE (T.1.symm ⟨m.val, by omega⟩)) i).val =
              (evalEven T bE ⟨i.val, by omega⟩).val := by
            have hb_eq : (fun r : Fin q =>
                if hr : (T.1 r).val < k then bE (T.1.symm ⟨(T.1 r).val, by omega⟩) else true) = bE := by
              ext r
              by_cases hrlt : (T.1 r).val < k
              · simp only [hrlt, dite_true]
                have hfin : (⟨(T.1 r).val, by omega⟩ : Fin q) = T.1 r := Fin.ext rfl
                rw [hfin, Equiv.symm_apply_apply]
              · simp only [hrlt, dite_false]
                have hreq : T.1 r = lastQ := by ext; dsimp only [lastQ]; have := (T.1 r).isLt; omega
                have hr2 : r = T.1.symm lastQ := by rw [← hreq, Equiv.symm_apply_apply]
                rw [hr2, hb_true]
            dsimp only [evalCube, toSpec, Equiv.coe_fn_mk]
            rw [hb_eq]
          rw [h1, hbE]
          simp [σE, i.isLt]
        have hcard_ge : j.factorial * (q - j).factorial ≤
            (Finset.univ.filter (fun T : OddT => σ ∈ S T)).card := by
          have hsub : Finset.univ.filter (fun T : Triple q => σE ∈ cubeEven T) ⊆
              (Finset.univ.filter (fun T : OddT => σ ∈ S T)).image Subtype.val := by
            intro T hT
            rw [Finset.mem_filter] at hT
            obtain ⟨hh, hS⟩ := hmemOdd T hT.2
            exact Finset.mem_image.2 ⟨⟨T, hh⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩, rfl⟩
          calc j.factorial * (q - j).factorial
              ≤ (Finset.univ.filter (fun T : Triple q => σE ∈ cubeEven T)).card := hdeg
            _ ≤ ((Finset.univ.filter (fun T : OddT => σ ∈ S T)).image Subtype.val).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter (fun T : OddT => σ ∈ S T)).card := Finset.card_image_le
        rw [Finset.sum_const, nsmul_eq_mul]
        have hqf : (0 : ℚ) < (q.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos q
        rw [mul_div_assoc', one_le_div hqf]
        have hfact_eq : q.choose j * (j.factorial * (q - j).factorial) = q.factorial := by
          have := Nat.choose_mul_factorial_mul_factorial hjq
          linarith
        have hcm : q.choose j ≤ q.choose (q / 2) := Nat.choose_le_middle j q
        have hnat : q.factorial ≤
            (Finset.univ.filter (fun T : OddT => σ ∈ S T)).card * q.choose (q / 2) := by
          calc q.factorial = (j.factorial * (q - j).factorial) * q.choose j := by linarith
            _ ≤ (Finset.univ.filter (fun T : OddT => σ ∈ S T)).card * q.choose (q / 2) :=
              Nat.mul_le_mul hcard_ge hcm
        exact_mod_cast hnat
      obtain ⟨GT, hGTcov, hGTcard⟩ := greedy_set_cover S (2 ^ (q - 1)) μ ((W_nat : ℚ) / (q : ℚ))
        hS_card hμ0 hW_sum hcov
      have hGT_nat : GT.card ≤ W_nat := by
        have hH := harm_two_pow_le (q - 1)
        have hqeq : ((q - 1 : Nat) : ℚ) + 1 = (q : ℚ) := by
          exact_mod_cast (by omega : q - 1 + 1 = q)
        rw [hqeq] at hH
        have hWnn : (0 : ℚ) ≤ (W_nat : ℚ) / (q : ℚ) := by positivity
        have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have hle : (GT.card : ℚ) ≤ (W_nat : ℚ) := by
          calc (GT.card : ℚ) ≤ harm (2 ^ (q - 1)) * ((W_nat : ℚ) / (q : ℚ)) := hGTcard
            _ ≤ (q : ℚ) * ((W_nat : ℚ) / (q : ℚ)) := mul_le_mul_of_nonneg_right hH hWnn
            _ = (W_nat : ℚ) := by field_simp [hq0]
        exact_mod_cast hle
      have hGT_2d : GT.card ≤ 2 ^ d := by
        have h2q_fact : (2 * q).factorial = 2 * q * n.factorial := by
          have : 2 * q = n + 1 := by omega
          rw [this, Nat.factorial_succ]
        have hmul : 2 ^ q * GT.card ≤ 2 ^ q * 2 ^ d := by
          calc 2 ^ q * GT.card ≤ 2 ^ q * W_nat := Nat.mul_le_mul_left _ hGT_nat
            _ ≤ 2 * (2 * q).factorial := h2W
            _ = 4 * q * n.factorial := by rw [h2q_fact]; ring
            _ ≤ (2 * (n + 2)) * n.factorial := Nat.mul_le_mul_right _ (by omega)
            _ = 2 * ((n + 2) * n.factorial) := by ring
            _ ≤ 2 * 2 ^ (d + k) := Nat.mul_le_mul_left 2 hbound
            _ = 2 ^ q * 2 ^ d := by
              have hq1 : q = k + 1 := by omega
              rw [hq1, Nat.pow_succ, Nat.pow_add]; ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
      refine ⟨GT.image toSpec, (Finset.card_image_le).trans hGT_2d, ?_⟩
      intro σ
      obtain ⟨T, hT, hσ⟩ := hGTcov σ
      rcases Finset.mem_image.1 hσ with ⟨b, _, rfl⟩
      exact ⟨toSpec T, Finset.mem_image_of_mem toSpec hT, b, rfl⟩
  obtain ⟨G, hGcard, hGcov⟩ := hex_list
  have hGne : G.Nonempty := by
    obtain ⟨C, hC, _⟩ := hGcov (Equiv.refl (Fin n))
    exact ⟨C, hC⟩
  obtain ⟨C0, hC0⟩ := hGne
  let eA : Finset (Fin d) ≃ Fin (2 ^ d) :=
    (Fintype.equivFin (Finset (Fin d))).trans (Fin.castOrderIso (by simp)).toEquiv
  let eG : Fin G.card ≃ G := (Fin.castOrderIso (Fintype.card_coe G).symm).toEquiv.trans (Fintype.equivFin G).symm
  let assign : Finset (Fin d) → CubeSpec n := fun A =>
    if h : (eA A).val < G.card then (eG ⟨(eA A).val, h⟩).1 else C0
  refine ⟨assign, fun σ => ?_⟩
  obtain ⟨C, hC, b, hσ⟩ := hGcov σ
  let idx : Fin G.card := eG.symm ⟨C, hC⟩
  let A : Finset (Fin d) := eA.symm ⟨idx.val, lt_of_lt_of_le idx.isLt hGcard⟩
  refine ⟨A, b, ?_⟩
  have hA : assign A = C := by
    dsimp only [assign]
    have heA : (eA A).val = idx.val := by simp [A]
    have hlt : (eA A).val < G.card := heA ▸ idx.isLt
    simp only [hlt, dite_true]
    have hfin : (⟨(eA A).val, hlt⟩ : Fin G.card) = idx := Fin.ext heA
    rw [hfin]
    simp [idx]
  rw [hA]
  exact hσ

end CubicalMulticover

section HostConstruction

private inductive CellRole (k : Nat)
  | fixed1
  | fixed0
  | diagTrue (m : Fin k)
  | diagFalse (m : Fin k)
  deriving DecidableEq

private def inL {n : Nat} (i j : Fin n) : Bool :=
  let q := (n + 1) / 2
  decide (i.val < q) == decide (j.val < q)

private def cellRole {n : Nat} (hn : 1 ≤ n) (C : CubeSpec n) (i j : Fin n) : CellRole (n / 2) :=
  let q := (n + 1) / 2
  let k := n / 2
  if hi : i.val < q then
    let r : Fin q := ⟨i.val, hi⟩
    if hrk : (C.T.1 r).val < k then
      let m : Fin k := ⟨(C.T.1 r).val, hrk⟩
      if hj : j.val < q then
        if j.val = (C.T.2.1 r).val then CellRole.diagTrue m else CellRole.fixed0
      else
        if j.val = q + (C.T.2.2 r).val then CellRole.diagFalse m else CellRole.fixed0
    else
      if j.val = (C.T.2.1 r).val then CellRole.fixed1 else CellRole.fixed0
  else
    let m : Fin k := ⟨i.val - q, by omega⟩
    let r : Fin q := C.T.1.symm ⟨m.val, by omega⟩
    if hj : j.val < q then
      if j.val = (C.T.2.1 r).val then CellRole.diagFalse m else CellRole.fixed0
    else
      if j.val = q + (C.T.2.2 r).val then CellRole.diagTrue m else CellRole.fixed0

private lemma evalCube_val {n : Nat} (hn : 1 ≤ n) (C : CubeSpec n) (b : Fin (n / 2) → Bool)
    (i : Fin n) :
    (evalCube hn C b i).val =
      (evalEvenFun C.T
        (fun r => if hr : (C.T.1 r).val < n / 2 then b ⟨(C.T.1 r).val, hr⟩ else true)
        ⟨i.val, by omega⟩).val := rfl

private lemma cellRole_spec {n : Nat} (hn : 1 ≤ n) (C : CubeSpec n) (b : Fin (n / 2) → Bool)
    (i j : Fin n) :
    (cellRole hn C i j = CellRole.fixed1 → inL i j = true ∧ evalCube hn C b i = j) ∧
    (cellRole hn C i j = CellRole.fixed0 → evalCube hn C b i ≠ j) ∧
    (∀ m, cellRole hn C i j = CellRole.diagTrue m →
      inL i j = true ∧ (evalCube hn C b i = j ↔ b m = true)) ∧
    (∀ m, cellRole hn C i j = CellRole.diagFalse m →
      inL i j = false ∧ (evalCube hn C b i = j ↔ b m = false)) := by
  simp only [ne_eq, Fin.ext_iff, evalCube_val]
  dsimp only [cellRole, evalEvenFun, inL]
  by_cases hi : i.val < (n + 1) / 2
  · simp only [hi, dite_true]
    by_cases hrk : (C.T.1 ⟨i.val, hi⟩).val < n / 2
    · simp only [hrk, dite_true]
      let m : Fin (n / 2) := ⟨(C.T.1 ⟨i.val, hi⟩).val, hrk⟩
      by_cases hj : j.val < (n + 1) / 2
      · simp only [hj, dite_true]
        by_cases hjeq : j.val = (C.T.2.1 ⟨i.val, hi⟩).val
        · simp only [eq_true hjeq, ite_true]
          refine ⟨(fun h => by cases h), (fun h => by cases h), ?_, (fun _ h => by cases h)⟩
          intro m' hm'
          cases hm'
          refine ⟨by simp [hi, hj], ?_⟩
          cases hbm : b m with
          | true => simp [m, hbm, hjeq]
          | false => simp only [m, hbm, Bool.false_eq_true, ite_false, iff_false]; omega
        · simp only [eq_false hjeq, ite_false]
          refine ⟨(fun h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          intro _
          cases hbm : b m with
          | true => simp only [m, hbm, ite_true]; exact fun h => hjeq h.symm
          | false => simp only [m, hbm, Bool.false_eq_true, ite_false]; omega
      · simp only [hj, dite_false]
        by_cases hjeq : j.val = (n + 1) / 2 + (C.T.2.2 ⟨i.val, hi⟩).val
        · simp only [eq_true hjeq, ite_true]
          refine ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h), ?_⟩
          intro m' hm'
          cases hm'
          refine ⟨by simp [hi, hj], ?_⟩
          have hrlt := (C.T.2.1 ⟨i.val, hi⟩).isLt
          cases hbm : b m with
          | true => simp only [m, hbm, ite_true, Bool.true_eq_false, iff_false]; omega
          | false => simp [m, hbm, hjeq]
        · simp only [eq_false hjeq, ite_false]
          refine ⟨(fun h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          intro _
          have hrlt := (C.T.2.1 ⟨i.val, hi⟩).isLt
          cases hbm : b m with
          | true => simp only [m, hbm, ite_true]; omega
          | false => simp only [m, hbm, Bool.false_eq_true, ite_false]; exact fun h => hjeq h.symm
    · simp only [hrk, dite_false, ite_true]
      by_cases hjeq : j.val = (C.T.2.1 ⟨i.val, hi⟩).val
      · simp only [eq_true hjeq, ite_true]
        refine ⟨?_, (fun h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro _
        have hjlt : j.val < (n + 1) / 2 := hjeq ▸ (C.T.2.1 ⟨i.val, hi⟩).isLt
        exact ⟨by simp [hjlt], hjeq.symm⟩
      · simp only [eq_false hjeq, ite_false]
        refine ⟨(fun h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro _ heq
        exact hjeq heq.symm
  · simp only [hi, dite_false]
    let m : Fin (n / 2) := ⟨i.val - (n + 1) / 2, by omega⟩
    have hrk : (C.T.1 (C.T.1.symm ⟨i.val - (n + 1) / 2, by omega⟩)).val < n / 2 := by
      rw [Equiv.apply_symm_apply]; dsimp only; omega
    have hm_eq : (⟨(C.T.1 (C.T.1.symm ⟨i.val - (n + 1) / 2, by omega⟩)).val, hrk⟩ : Fin (n / 2)) = m := by
      ext; dsimp only [m]; rw [Equiv.apply_symm_apply]
    simp only [hrk, dite_true, hm_eq]
    by_cases hj : j.val < (n + 1) / 2
    · simp only [hj, dite_true]
      by_cases hjeq : j.val = (C.T.2.1 (C.T.1.symm ⟨i.val - (n + 1) / 2, by omega⟩)).val
      · simp only [eq_true hjeq, ite_true]
        refine ⟨(fun h => by cases h), (fun h => by cases h), (fun _ h => by cases h), ?_⟩
        intro m' hm'
        cases hm'
        refine ⟨by simp [hi, hj], ?_⟩
        cases hbm : b m with
        | true => simp only [m, hbm, ite_true, Bool.true_eq_false, iff_false]; omega
        | false => simp [m, hbm, hjeq]
      · simp only [eq_false hjeq, ite_false]
        refine ⟨(fun h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro _
        cases hbm : b m with
        | true => simp only [m, hbm, ite_true]; omega
        | false => simp only [m, hbm, Bool.false_eq_true, ite_false]; exact fun h => hjeq h.symm
    · simp only [hj, dite_false]
      by_cases hjeq : j.val = (n + 1) / 2 + (C.T.2.2 (C.T.1.symm ⟨i.val - (n + 1) / 2, by omega⟩)).val
      · simp only [eq_true hjeq, ite_true]
        refine ⟨(fun h => by cases h), (fun h => by cases h), ?_, (fun _ h => by cases h)⟩
        intro m' hm'
        cases hm'
        refine ⟨by simp [hi, hj], ?_⟩
        have hrlt := (C.T.2.1 (C.T.1.symm ⟨i.val - (n + 1) / 2, by omega⟩)).isLt
        cases hbm : b m with
        | true => simp [m, hbm, hjeq]
        | false => simp only [m, hbm, Bool.false_eq_true, ite_false, iff_false]; omega
      · simp only [eq_false hjeq, ite_false]
        refine ⟨(fun h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        intro _
        have hrlt := (C.T.2.1 (C.T.1.symm ⟨i.val - (n + 1) / 2, by omega⟩)).isLt
        cases hbm : b m with
        | true => simp only [m, hbm, ite_true]; exact fun h => hjeq h.symm
        | false => simp only [m, hbm, Bool.false_eq_true, ite_false]; omega

private abbrev Vert (n d : Nat) :=
  (Fin n × Fin n × Bool) ⊕
  (Fin d) ⊕ (Fin d) ⊕ (Fin d) ⊕
  (Fin (n / 2)) ⊕ (Fin (n / 2)) ⊕
  (Finset (Fin d)) ⊕ (Finset (Fin d)) ⊕
  (Finset (Fin d) × Fin (n / 2)) ⊕ (Finset (Fin d) × Fin (n / 2))

private def vPort {n d : Nat} (i j : Fin n) (pol : Bool) : Vert n d := Sum.inl (i, j, pol)
private def vSel {n d : Nat} (t : Fin d) : Vert n d := Sum.inr (Sum.inl t)
private def vNegL {n d : Nat} (t : Fin d) : Vert n d := Sum.inr (Sum.inr (Sum.inl t))
private def vNegR {n d : Nat} (t : Fin d) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))
private def vBitU {n d : Nat} (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m))))
private def vBitV {n d : Nat} (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))))
private def vGR {n d : Nat} (A : Finset (Fin d)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A))))))
private def vGL {n d : Nat} (A : Finset (Fin d)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A)))))))
private def vHR {n d : Nat} (A : Finset (Fin d)) (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, m)))))))))
private def vHL {n d : Nat} (A : Finset (Fin d)) (m : Fin (n / 2)) : Vert n d := Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A, m)))))))))

private def isDVert {n d : Nat} : Vert n d → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

private def isSVert {n d : Nat} : Vert n d → Bool
  | Sum.inl (i, j, pol) => if pol then inL i j else !inL i j
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (Sum.inl _)) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))))) => true
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))))))) => false
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr _)))))))) => true

private def wBig (n d : Nat) : Nat :=
  2 ^ d * (2 + 2 * (n / 2)) + 1

private def wVert {n d : Nat} : Vert n d → Nat
  | Sum.inl _ => wBig n d
  | Sum.inr (Sum.inl _) => 2 * wBig n d
  | Sum.inr (Sum.inr (Sum.inl _)) => wBig n d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => wBig n d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => wBig n d
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => wBig n d
  | _ => 1

private def dirEdge {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (u v : Vert n d) : Prop :=
  (∃ i j, u = vPort i j true ∧ v = vPort i j false) ∨
  (∃ t, u = vSel t ∧ (v = vNegL t ∨ v = vNegR t)) ∨
  (∃ m, u = vBitU m ∧ v = vBitV m) ∨
  (∃ A, u = vGR A ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegL t) ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.fixed1 ∧ v = vPort i j true) ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.fixed0 ∧ inL i j = false ∧ v = vPort i j false))) ∨
  (∃ A, u = vGL A ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegR t) ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.fixed0 ∧ inL i j = true ∧ v = vPort i j false))) ∨
  (∃ A m, u = vHR A m ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegL t) ∨
    v = vBitU m ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.diagTrue m ∧ v = vPort i j true) ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.diagFalse m ∧ v = vPort i j false))) ∨
  (∃ A m, u = vHL A m ∧ (
    (∃ t ∈ A, v = vSel t) ∨
    (∃ t, t ∉ A ∧ v = vNegR t) ∨
    v = vBitV m ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.diagTrue m ∧ v = vPort i j false) ∨
    (∃ i j, cellRole hn (assign A) i j = CellRole.diagFalse m ∧ v = vPort i j true)))

private lemma dirEdge_bip {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    {u v : Vert n d} (h : dirEdge hn assign u v) (hu : isDVert u = false) (hv : isDVert v = false) :
    isSVert u ≠ isSVert v := by
  let b0 : Fin (n / 2) → Bool := fun _ => false
  rcases h with ⟨i, j, rfl, rfl⟩ | ⟨t, rfl, rfl | rfl⟩ | ⟨m, rfl, rfl⟩ |
    ⟨A, rfl, h⟩ | ⟨A, rfl, h⟩ | ⟨A, m, rfl, h⟩ | ⟨A, m, rfl, h⟩
  · simp [vPort, isSVert]
  · simp [vSel, isDVert] at hu
  · simp [vSel, isDVert] at hu
  · simp [vBitU, vBitV, isSVert]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨i, j, hr, rfl⟩ | ⟨i, j, _, hin, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vGR, vNegL, isSVert]
    · have hin := ((cellRole_spec hn (assign A) b0 i j).1 hr).1
      simp [vGR, vPort, isSVert, hin]
    · simp [vGR, vPort, isSVert, hin]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | ⟨i, j, _, hin, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vGL, vNegR, isSVert]
    · simp [vGL, vPort, isSVert, hin]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vHR, vNegL, isSVert]
    · simp [vHR, vBitU, isSVert]
    · have hin := ((cellRole_spec hn (assign A) b0 i j).2.2.1 m hr).1
      simp [vHR, vPort, isSVert, hin]
    · have hin := ((cellRole_spec hn (assign A) b0 i j).2.2.2 m hr).1
      simp [vHR, vPort, isSVert, hin]
  · rcases h with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
    · simp [vSel, isDVert] at hv
    · simp [vHL, vNegR, isSVert]
    · simp [vHL, vBitV, isSVert]
    · have hin := ((cellRole_spec hn (assign A) b0 i j).2.2.1 m hr).1
      simp [vHL, vPort, isSVert, hin]
    · have hin := ((cellRole_spec hn (assign A) b0 i j).2.2.2 m hr).1
      simp [vHL, vPort, isSVert, hin]

private lemma dirEdge_ne {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    {u v : Vert n d} (h : dirEdge hn assign u v) : u ≠ v := by
  by_cases hu : isDVert u = false
  · by_cases hv : isDVert v = false
    · intro heq; subst heq; exact dirEdge_bip hn assign h hu hv rfl
    · intro heq; subst heq; exact hv hu
  · intro heq; subst heq
    rcases h with ⟨_, _, h1, _⟩ | ⟨t, h1, h2 | h2⟩ | ⟨_, h1, _⟩ |
      ⟨_, h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    · simp [h1, vPort, isDVert] at hu
    · rw [h1] at h2; cases h2
    · rw [h1] at h2; cases h2
    · simp [h1, vBitU, isDVert] at hu
    · simp [h1, vGR, isDVert] at hu
    · simp [h1, vGL, isDVert] at hu
    · simp [h1, vHR, isDVert] at hu
    · simp [h1, vHL, isDVert] at hu

section HostProofs

open Classical

private lemma sum_vert_decomp {n d : Nat} (C : Finset (Vert n d)) :
    C.sum wVert =
      (∑ ij : Fin n × Fin n,
        ((if vPort ij.1 ij.2 true ∈ C then wBig n d else 0) +
         (if vPort ij.1 ij.2 false ∈ C then wBig n d else 0))) +
      (∑ t : Fin d,
        ((if vSel t ∈ C then 2 * wBig n d else 0) +
         (if vNegL t ∈ C then wBig n d else 0) +
         (if vNegR t ∈ C then wBig n d else 0))) +
      (∑ m : Fin (n / 2),
        ((if vBitU m ∈ C then wBig n d else 0) +
         (if vBitV m ∈ C then wBig n d else 0))) +
      (∑ A : Finset (Fin d),
        ((if vGR A ∈ C then 1 else 0) + (if vGL A ∈ C then 1 else 0))) +
      (∑ A : Finset (Fin d), ∑ m : Fin (n / 2),
        ((if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0))) := by
  have h1 : C.sum wVert = ∑ v : Vert n d, if v ∈ C then wVert v else 0 := by
    rw [← Finset.sum_filter]; simp
  rw [h1]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    vPort, vSel, vNegL, vNegR, vBitU, vBitV, vGR, vGL, vHR, vHL, wVert,
    Finset.sum_add_distrib, add_assoc]
  convert rfl <;> exact if_congr Iff.rfl rfl rfl

private def covV {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (C : Finset (Vert n d)) : Prop :=
  ∀ u v, dirEdge hn assign u v → u ∈ C ∨ v ∈ C

private def minWeight (n d : Nat) : Nat :=
  (n * n + 2 * d + n / 2) * wBig n d + (2 ^ d * (2 + 2 * (n / 2)) - (2 + n / 2))

private noncomputable def mkC {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (A : Finset (Fin d)) (b : Fin (n / 2) → Bool) : Finset (Vert n d) :=
  let σ := evalCube hn (assign A) b
  Finset.univ.filter (fun v : Vert n d =>
    match v with
    | Sum.inl (i, j, pol) => if pol then σ i = j else σ i ≠ j
    | Sum.inr (Sum.inl t) => t ∈ A
    | Sum.inr (Sum.inr (Sum.inl t)) => t ∉ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => t ∉ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m)))) => b m = true
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl m))))) => b m = false
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A0)))))) => A0 ≠ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A0))))))) => A0 ≠ A
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A0, m))))))))) =>
        A0 ≠ A ∨ b m = false
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A0, m))))))))) =>
        A0 ≠ A ∨ b m = true)

private lemma mkC_cov {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (A : Finset (Fin d)) (b : Fin (n / 2) → Bool) :
    covV hn assign (mkC hn assign A b) := by
  intro u v huv
  rcases huv with ⟨i, j, rfl, rfl⟩ | ⟨t, rfl, rfl | rfl⟩ | ⟨m, rfl, rfl⟩ |
    ⟨A0, rfl, h⟩ | ⟨A0, rfl, h⟩ | ⟨A0, m, rfl, h⟩ | ⟨A0, m, rfl, h⟩
  · simp [mkC, vPort]; tauto
  · simp [mkC, vSel, vNegL]; tauto
  · simp [mkC, vSel, vNegR]; tauto
  · simp [mkC, vBitU, vBitV]
  · by_cases hA : A0 = A
    · subst hA; right
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, _, rfl⟩
      · simp [mkC, vSel, ht]
      · simp [mkC, vNegL, ht]
      · simp [mkC, vPort, ((cellRole_spec hn (assign A0) b i j).1 hr).2]
      · simp [mkC, vPort, (cellRole_spec hn (assign A0) b i j).2.1 hr]
    · left; simp [mkC, vGR, hA]
  · by_cases hA : A0 = A
    · subst hA; right
      rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨i, j, hr, _, rfl⟩
      · simp [mkC, vSel, ht]
      · simp [mkC, vNegR, ht]
      · simp [mkC, vPort, (cellRole_spec hn (assign A0) b i j).2.1 hr]
    · left; simp [mkC, vGL, hA]
  · by_cases hA : A0 = A
    · subst hA
      cases hbm : b m with
      | false => left; simp [mkC, vHR, hbm]
      | true =>
        right
        rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
        · simp [mkC, vSel, ht]
        · simp [mkC, vNegL, ht]
        · simp [mkC, vBitU, hbm]
        · simp [mkC, vPort, ((cellRole_spec hn (assign A0) b i j).2.2.1 m hr).2, hbm]
        · simp [mkC, vPort, ((cellRole_spec hn (assign A0) b i j).2.2.2 m hr).2, hbm]
    · left; simp [mkC, vHR, hA]
  · by_cases hA : A0 = A
    · subst hA
      cases hbm : b m with
      | true => left; simp [mkC, vHL, hbm]
      | false =>
        right
        rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | ⟨i, j, hr, rfl⟩ | ⟨i, j, hr, rfl⟩
        · simp [mkC, vSel, ht]
        · simp [mkC, vNegR, ht]
        · simp [mkC, vBitV, hbm]
        · simp [mkC, vPort, ((cellRole_spec hn (assign A0) b i j).2.2.1 m hr).2, hbm]
        · simp [mkC, vPort, ((cellRole_spec hn (assign A0) b i j).2.2.2 m hr).2, hbm]
    · left; simp [mkC, vHL, hA]

private lemma mkC_sum {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (A : Finset (Fin d)) (b : Fin (n / 2) → Bool) :
    (mkC hn assign A b).sum wVert = minWeight n d := by
  let k := n / 2
  let W := wBig n d
  rw [sum_vert_decomp]
  have hp : (∑ ij : Fin n × Fin n,
      ((if vPort ij.1 ij.2 true ∈ mkC hn assign A b then W else 0) +
       (if vPort ij.1 ij.2 false ∈ mkC hn assign A b then W else 0))) = n * n * W := by
    have h1 : ∀ ij : Fin n × Fin n,
        (if vPort ij.1 ij.2 true ∈ mkC hn assign A b then W else 0) +
        (if vPort ij.1 ij.2 false ∈ mkC hn assign A b then W else 0) = W := by
      intro ij; simp only [mkC, vPort, Finset.mem_filter, Finset.mem_univ, true_and, ite_true,
        Bool.false_eq_true, ite_false]
      by_cases h : evalCube hn (assign A) b ij.1 = ij.2 <;> simp [h]
    simp [h1, Finset.sum_const]
  have hs : (∑ t : Fin d,
      ((if vSel t ∈ mkC hn assign A b then 2 * W else 0) +
       (if vNegL t ∈ mkC hn assign A b then W else 0) +
       (if vNegR t ∈ mkC hn assign A b then W else 0))) = 2 * d * W := by
    have h1 : ∀ t : Fin d,
        (if vSel t ∈ mkC hn assign A b then 2 * W else 0) +
        (if vNegL t ∈ mkC hn assign A b then W else 0) +
        (if vNegR t ∈ mkC hn assign A b then W else 0) = 2 * W := by
      intro t; simp only [mkC, vSel, vNegL, vNegR, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : t ∈ A <;> simp [h] <;> ring
    simp [h1, Finset.sum_const]; ring
  have hb : (∑ m : Fin k,
      ((if vBitU m ∈ mkC hn assign A b then W else 0) +
       (if vBitV m ∈ mkC hn assign A b then W else 0))) = k * W := by
    have h1 : ∀ m : Fin k,
        (if vBitU m ∈ mkC hn assign A b then W else 0) +
        (if vBitV m ∈ mkC hn assign A b then W else 0) = W := by
      intro m; simp only [mkC, vBitU, vBitV, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b m <;> simp
    simp [h1, Finset.sum_const]
  have hg : (∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ mkC hn assign A b then 1 else 0) +
       (if vGL A0 ∈ mkC hn assign A b then 1 else 0))) = 2 * 2 ^ d - 2 := by
    have h1 : ∀ A0 : Finset (Fin d),
        (if vGR A0 ∈ mkC hn assign A b then 1 else 0) +
        (if vGL A0 ∈ mkC hn assign A b then 1 else 0) = if A0 = A then 0 else 2 := by
      intro A0; simp only [mkC, vGR, vGL, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : A0 = A <;> simp [h]
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hc : (Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A)).card = 2 ^ d - 1 := by
      have : Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A) = Finset.univ.erase A := by
        ext A0; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ]
      simp
    rw [hc]
    have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hh : (∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ mkC hn assign A b then 1 else 0) +
       (if vHL A0 m ∈ mkC hn assign A b then 1 else 0))) = 2 * k * 2 ^ d - k := by
    have h1 : ∀ A0 : Finset (Fin d),
        (∑ m : Fin k, ((if vHR A0 m ∈ mkC hn assign A b then 1 else 0) +
                       (if vHL A0 m ∈ mkC hn assign A b then 1 else 0))) =
        if A0 = A then k else 2 * k := by
      intro A0
      by_cases h : A0 = A
      · subst h
        have h2 : ∀ m : Fin k,
            (if vHR A0 m ∈ mkC hn assign A0 b then 1 else 0) +
            (if vHL A0 m ∈ mkC hn assign A0 b then 1 else 0) = 1 := by
          intro m; simp only [mkC, vHR, vHL, Finset.mem_filter, Finset.mem_univ, true_and]
          cases b m <;> simp
        simp [h2]
      · have h2 : ∀ m : Fin k,
            (if vHR A0 m ∈ mkC hn assign A b then 1 else 0) +
            (if vHL A0 m ∈ mkC hn assign A b then 1 else 0) = 2 := by
          intro m; simp [mkC, vHR, vHL, h]
        simp [h, h2]; ring
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hc1 : (Finset.univ.filter (fun A0 : Finset (Fin d) => A0 = A)).card = 1 := by
      rw [Finset.filter_eq']; simp
    have hc2 : (Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A)).card = 2 ^ d - 1 := by
      have : Finset.univ.filter (fun A0 : Finset (Fin d) => ¬ A0 = A) = Finset.univ.erase A := by
        ext A0; simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ A), Finset.card_univ]
      simp
    rw [hc1, hc2]
    have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have : 2 * k * 2 ^ d = 2 * k + (2 ^ d - 1) * (2 * k) := by
      calc 2 * k * 2 ^ d = 2 * k * (1 + (2 ^ d - 1)) := by congr 1; omega
        _ = 2 * k + (2 ^ d - 1) * (2 * k) := by ring
    omega
  change (∑ ij : Fin n × Fin n,
      ((if vPort ij.1 ij.2 true ∈ mkC hn assign A b then W else 0) +
       (if vPort ij.1 ij.2 false ∈ mkC hn assign A b then W else 0))) +
    (∑ t : Fin d,
      ((if vSel t ∈ mkC hn assign A b then 2 * W else 0) +
       (if vNegL t ∈ mkC hn assign A b then W else 0) +
       (if vNegR t ∈ mkC hn assign A b then W else 0))) +
    (∑ m : Fin k,
      ((if vBitU m ∈ mkC hn assign A b then W else 0) +
       (if vBitV m ∈ mkC hn assign A b then W else 0))) +
    (∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ mkC hn assign A b then 1 else 0) +
       (if vGL A0 ∈ mkC hn assign A b then 1 else 0))) +
    (∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ mkC hn assign A b then 1 else 0) +
       (if vHL A0 m ∈ mkC hn assign A b then 1 else 0))) =
    (n * n + 2 * d + k) * W + (2 ^ d * (2 + 2 * k) - (2 + k))
  rw [hp, hs, hb, hg, hh]
  have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d : 2 ≤ 2 * 2 ^ d := by omega
  have h2kd : k ≤ 2 * k * 2 ^ d := by nlinarith
  have hLt : 2 ^ d * (2 + 2 * k) = 2 * 2 ^ d + 2 * k * 2 ^ d := by ring
  have hW_eq : (n * n + 2 * d + k) * W = n * n * W + 2 * d * W + k * W := by ring
  omega

private lemma cov_lb_tight {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (C : Finset (Vert n d)) (hC : covV hn assign C)
    (hP_eq : ∀ ij : Fin n × Fin n,
      (if vPort ij.1 ij.2 true ∈ C then wBig n d else 0) +
      (if vPort ij.1 ij.2 false ∈ C then wBig n d else 0) = wBig n d)
    (hS_eq : ∀ t : Fin d,
      (if vSel t ∈ C then 2 * wBig n d else 0) +
      (if vNegL t ∈ C then wBig n d else 0) +
      (if vNegR t ∈ C then wBig n d else 0) = 2 * wBig n d)
    (hB_eq : ∀ m : Fin (n / 2),
      (if vBitU m ∈ C then wBig n d else 0) +
      (if vBitV m ∈ C then wBig n d else 0) = wBig n d) :
    minWeight n d ≤ C.sum wVert ∧
    (C.sum wVert ≤ minWeight n d → ∃ (A : Finset (Fin d)) (b : Fin (n / 2) → Bool),
      ∀ i j : Fin n, vPort i j true ∈ C ↔ evalCube hn (assign A) b i = j) := by
  let k := n / 2
  let W := wBig n d
  have hWpos : 0 < W := by dsimp only [W, wBig]; omega
  let A : Finset (Fin d) := Finset.univ.filter (fun t => vSel t ∈ C)
  let b : Fin k → Bool := fun m => decide (vBitU m ∈ C)
  have hport_xor : ∀ i j, vPort i j false ∈ C ↔ vPort i j true ∉ C := by
    intro i j
    have hpe := hP_eq (i, j)
    by_cases h1 : vPort i j true ∈ C <;> by_cases h2 : vPort i j false ∈ C <;>
      simp only [h1, h2, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hpe ⊢ <;> omega
  have hnegL_iff : ∀ t : Fin d, vNegL t ∈ C ↔ t ∉ A := by
    intro t
    have hse := hS_eq t
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : vSel t ∈ C <;> by_cases h2 : vNegL t ∈ C <;> by_cases h3 : vNegR t ∈ C <;>
      simp only [h1, h2, h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hse ⊢ <;> omega
  have hnegR_iff : ∀ t : Fin d, vNegR t ∈ C ↔ t ∉ A := by
    intro t
    have hse := hS_eq t
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : vSel t ∈ C <;> by_cases h2 : vNegL t ∈ C <;> by_cases h3 : vNegR t ∈ C <;>
      simp only [h1, h2, h3, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hse ⊢ <;> omega
  have hbitV_iff : ∀ m : Fin k, vBitV m ∈ C ↔ b m = false := by
    intro m
    have hbe := hB_eq m
    simp only [b, decide_eq_false_iff_not]
    by_cases h1 : vBitU m ∈ C <;> by_cases h2 : vBitV m ∈ C <;>
      simp only [h1, h2, ite_true, ite_false, not_true_eq_false, not_false_eq_true] at hbe ⊢ <;> omega
  have hA0_ne : ∀ A0 : Finset (Fin d), A0 ≠ A →
      vGR A0 ∈ C ∧ vGL A0 ∈ C ∧ ∀ m : Fin k, vHR A0 m ∈ C ∧ vHL A0 m ∈ C := by
    intro A0 hne
    have hex : (∃ t ∈ A0, t ∉ A) ∨ (∃ t ∈ A, t ∉ A0) := by
      by_contra hall
      apply hne
      apply Finset.Subset.antisymm
      · intro t ht; by_contra hnA; exact hall (Or.inl ⟨t, ht, hnA⟩)
      · intro t ht; by_contra hnA0; exact hall (Or.inr ⟨t, ht, hnA0⟩)
    rcases hex with ⟨t, htA0, hntA⟩ | ⟨t, htA, hntA0⟩
    · have hnsel : vSel t ∉ C := by simpa [A, Finset.mem_filter] using hntA
      refine ⟨(hC (vGR A0) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inl ⟨t, htA0, rfl⟩⟩))))).resolve_right hnsel,
        (hC (vGL A0) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inl ⟨t, htA0, rfl⟩⟩)))))).resolve_right hnsel,
        fun m => ⟨(hC (vHR A0 m) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, m, rfl, Or.inl ⟨t, htA0, rfl⟩⟩))))))).resolve_right hnsel,
          (hC (vHL A0 m) (vSel t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A0, m, rfl, Or.inl ⟨t, htA0, rfl⟩⟩))))))).resolve_right hnsel⟩⟩
    · have hnL : vNegL t ∉ C := by rw [hnegL_iff]; simp [htA]
      have hnR : vNegR t ∉ C := by rw [hnegR_iff]; simp [htA]
      refine ⟨(hC (vGR A0) (vNegL t) (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩))))).resolve_right hnL,
        (hC (vGL A0) (vNegR t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩)))))).resolve_right hnR,
        fun m => ⟨(hC (vHR A0 m) (vNegL t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A0, m, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩))))))).resolve_right hnL,
          (hC (vHL A0 m) (vNegR t) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A0, m, rfl, Or.inr (Or.inl ⟨t, hntA0, rfl⟩)⟩))))))).resolve_right hnR⟩⟩
  have hAm_ge : ∀ m : Fin k,
      1 ≤ (if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0) := by
    intro m
    cases hbm : b m with
    | true =>
      have hnv : vBitV m ∉ C := by rw [hbitV_iff]; simp [hbm]
      have hHL : vHL A m ∈ C :=
        (hC (vHL A m) (vBitV m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnv
      simp [hHL]
    | false =>
      have hnu : vBitU m ∉ C := by simp only [b, decide_eq_false_iff_not] at hbm; exact hbm
      have hHR : vHR A m ∈ C :=
        (hC (vHR A m) (vBitU m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnu
      simp [hHR]
  have hrestG : ∑ A0 ∈ Finset.univ.erase A,
      ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0)) = 2 * 2 ^ d - 2 := by
    have h1 : ∀ A0 ∈ Finset.univ.erase A,
        (if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0) = 2 := by
      intro A0 hA0
      have := hA0_ne A0 (Finset.mem_erase.1 hA0).1
      simp [this.1, this.2.1]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    simp only [Fintype.card_finset, Fintype.card_fin, smul_eq_mul]
    have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  have hrestH : ∑ A0 ∈ Finset.univ.erase A, ∑ m : Fin k,
      ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0)) =
      (2 ^ d - 1) * (2 * k) := by
    have h1 : ∀ A0 ∈ Finset.univ.erase A,
        (∑ m : Fin k, ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0))) = 2 * k := by
      intro A0 hA0
      have hne := (hA0_ne A0 (Finset.mem_erase.1 hA0).1).2.2
      have h2 : ∀ m : Fin k,
          (if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0) = 2 := by
        intro m; simp [(hne m).1, (hne m).2]
      simp [h2]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
    simp [Fintype.card_finset, Fintype.card_fin]
  have hg_ge : 2 * 2 ^ d - 2 ≤ ∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestG]; omega
  have hA_term : k ≤ ∑ m : Fin k,
      ((if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0)) := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hAm_ge m)
    simpa using this
  have h1p : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2k_eq : 2 * k * 2 ^ d = 2 * k + (2 ^ d - 1) * (2 * k) := by
    calc 2 * k * 2 ^ d = 2 * k * (1 + (2 ^ d - 1)) := by congr 1; omega
      _ = 2 * k + (2 ^ d - 1) * (2 * k) := by ring
  have hh_ge : 2 * k * 2 ^ d - k ≤ ∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestH]; omega
  have hCsum : C.sum wVert = (n * n + 2 * d + k) * W +
      (∑ A0 : Finset (Fin d), ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0))) +
      (∑ A0 : Finset (Fin d), ∑ m : Fin k, ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0))) := by
    rw [sum_vert_decomp]
    have h1 : (∑ ij : Fin n × Fin n,
        ((if vPort ij.1 ij.2 true ∈ C then wBig n d else 0) +
         (if vPort ij.1 ij.2 false ∈ C then wBig n d else 0))) = n * n * W := by
      simp only [hP_eq, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        smul_eq_mul]; rfl
    have h2 : (∑ t : Fin d,
        ((if vSel t ∈ C then 2 * wBig n d else 0) +
         (if vNegL t ∈ C then wBig n d else 0) +
         (if vNegR t ∈ C then wBig n d else 0))) = 2 * d * W := by
      simp only [hS_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      dsimp only [W]; ring
    have h3 : (∑ m : Fin (n / 2),
        ((if vBitU m ∈ C then wBig n d else 0) +
         (if vBitV m ∈ C then wBig n d else 0))) = k * W := by
      simp only [hB_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl
    rw [h1, h2, h3]
    ring
  have h2d : 2 ≤ 2 * 2 ^ d := by omega
  have h2kd : k ≤ 2 * k * 2 ^ d := by nlinarith
  have hLt : 2 ^ d * (2 + 2 * k) = 2 * 2 ^ d + 2 * k * 2 ^ d := by ring
  have hmin_eq : minWeight n d = (n * n + 2 * d + k) * W + (2 ^ d * (2 + 2 * k) - (2 + k)) := rfl
  refine ⟨by rw [hmin_eq]; omega, ?_⟩
  intro hCle
  have hg_eq : ∑ A0 : Finset (Fin d),
      ((if vGR A0 ∈ C then 1 else 0) + (if vGL A0 ∈ C then 1 else 0)) = 2 * 2 ^ d - 2 := by
    rw [hmin_eq] at hCle; omega
  have hh_eq : ∑ A0 : Finset (Fin d), ∑ m : Fin k,
      ((if vHR A0 m ∈ C then 1 else 0) + (if vHL A0 m ∈ C then 1 else 0)) = 2 * k * 2 ^ d - k := by
    rw [hmin_eq] at hCle; omega
  have hGR_out : vGR A ∉ C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestG] at hg_eq
    intro hmem; simp [hmem] at hg_eq
  have hGL_out : vGL A ∉ C := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestG] at hg_eq
    intro hmem; simp [hmem] at hg_eq
  have hHm_out : ∀ m : Fin k,
      (if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0) = 1 := by
    have hA_eq : ∑ m : Fin k,
        ((if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0)) = k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A), hrestH] at hh_eq; omega
    intro m
    by_contra hne
    have hgt : 2 ≤ (if vHR A m ∈ C then 1 else 0) + (if vHL A m ∈ C then 1 else 0) := by
      have := hAm_ge m; omega
    have h1 := Finset.sum_le_sum (s := Finset.univ.erase m) (fun x _ => hAm_ge x)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hA_eq
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ m))
    omega
  refine ⟨A, b, fun i j => ?_⟩
  have hspec := cellRole_spec hn (assign A) b i j
  cases hr : cellRole hn (assign A) i j with
  | fixed1 =>
    have h1 := (hspec.1 hr).2
    have hp := (hC (vGR A) (vPort i j true)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr (Or.inl ⟨i, j, hr, rfl⟩))⟩))))).resolve_left hGR_out
    simp [h1, hp]
  | fixed0 =>
    have h0 := hspec.2.1 hr
    have hpf : vPort i j false ∈ C := by
      cases hin : inL i j with
      | false =>
        exact (hC (vGR A) (vPort i j false)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr (Or.inr ⟨i, j, hr, hin, rfl⟩))⟩))))).resolve_left hGR_out
      | true =>
        exact (hC (vGL A) (vPort i j false)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, rfl, Or.inr (Or.inr ⟨i, j, hr, hin, rfl⟩)⟩)))))).resolve_left hGL_out
    have hnp : vPort i j true ∉ C := (hport_xor i j).1 hpf
    simp [h0, hnp]
  | diagTrue m =>
    have hd := (hspec.2.2.1 m hr).2
    cases hbm : b m with
    | true =>
      have hnv : vBitV m ∉ C := by rw [hbitV_iff]; simp [hbm]
      have hHL_in : vHL A m ∈ C :=
        (hC (vHL A m) (vBitV m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnv
      have hHR_out : vHR A m ∉ C := by
        have := hHm_out m; simp [hHL_in] at this; exact this
      have hp := (hC (vHR A m) (vPort i j true)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHR_out
      simp [hd, hbm, hp]
    | false =>
      have hnu : vBitU m ∉ C := by simp only [b, decide_eq_false_iff_not] at hbm; exact hbm
      have hHR_in : vHR A m ∈ C :=
        (hC (vHR A m) (vBitU m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnu
      have hHL_out : vHL A m ∉ C := by
        have := hHm_out m; simp [hHR_in] at this; exact this
      have hpf := (hC (vHL A m) (vPort i j false)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHL_out
      have hnp : vPort i j true ∉ C := (hport_xor i j).1 hpf
      simp [hd, hbm, hnp]
  | diagFalse m =>
    have hd := (hspec.2.2.2 m hr).2
    cases hbm : b m with
    | true =>
      have hnv : vBitV m ∉ C := by rw [hbitV_iff]; simp [hbm]
      have hHL_in : vHL A m ∈ C :=
        (hC (vHL A m) (vBitV m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnv
      have hHR_out : vHR A m ∉ C := by
        have := hHm_out m; simp [hHL_in] at this; exact this
      have hpf := (hC (vHR A m) (vPort i j false)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHR_out
      have hnp : vPort i j true ∉ C := (hport_xor i j).1 hpf
      simp [hd, hbm, hnp]
    | false =>
      have hnu : vBitU m ∉ C := by simp only [b, decide_eq_false_iff_not] at hbm; exact hbm
      have hHR_in : vHR A m ∈ C :=
        (hC (vHR A m) (vBitU m) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨A, m, rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))))).resolve_right hnu
      have hHL_out : vHL A m ∉ C := by
        have := hHm_out m; simp [hHR_in] at this; exact this
      have hp := (hC (vHL A m) (vPort i j true)
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, m, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hr, rfl⟩)))⟩))))))).resolve_left hHL_out
      simp [hd, hbm, hp]

private lemma cov_lb {n d : Nat} (hn : 1 ≤ n) (assign : Finset (Fin d) → CubeSpec n)
    (C : Finset (Vert n d)) (hC : covV hn assign C) :
    minWeight n d ≤ C.sum wVert ∧
    (C.sum wVert ≤ minWeight n d → ∃ (A : Finset (Fin d)) (b : Fin (n / 2) → Bool),
      ∀ i j : Fin n, vPort i j true ∈ C ↔ evalCube hn (assign A) b i = j) := by
  let k := n / 2
  let W := wBig n d
  have hWpos : 0 < W := by dsimp only [W, wBig]; omega
  have hP_ge : ∀ ij : Fin n × Fin n,
      W ≤ (if vPort ij.1 ij.2 true ∈ C then W else 0) +
          (if vPort ij.1 ij.2 false ∈ C then W else 0) := by
    intro ij
    have he := hC (vPort ij.1 ij.2 true) (vPort ij.1 ij.2 false) (Or.inl ⟨ij.1, ij.2, rfl, rfl⟩)
    rcases he with h | h <;> simp [h]
  have hS_ge : ∀ t : Fin d,
      2 * W ≤ (if vSel t ∈ C then 2 * W else 0) +
              (if vNegL t ∈ C then W else 0) +
              (if vNegR t ∈ C then W else 0) := by
    intro t
    have h1 := hC (vSel t) (vNegL t) (Or.inr (Or.inl ⟨t, rfl, Or.inl rfl⟩))
    have h2 := hC (vSel t) (vNegR t) (Or.inr (Or.inl ⟨t, rfl, Or.inr rfl⟩))
    by_cases hs : vSel t ∈ C
    · simp only [hs, ite_true]; omega
    · have hl := h1.resolve_left hs
      have hr := h2.resolve_left hs
      simp only [hs, hl, hr, ite_true, ite_false]; omega
  have hB_ge : ∀ m : Fin k,
      W ≤ (if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0) := by
    intro m
    have he := hC (vBitU m) (vBitV m) (Or.inr (Or.inr (Or.inl ⟨m, rfl, rfl⟩)))
    rcases he with h | h <;> simp [h]
  let sP := ∑ ij : Fin n × Fin n,
    ((if vPort ij.1 ij.2 true ∈ C then W else 0) + (if vPort ij.1 ij.2 false ∈ C then W else 0))
  let sS := ∑ t : Fin d,
    ((if vSel t ∈ C then 2 * W else 0) + (if vNegL t ∈ C then W else 0) + (if vNegR t ∈ C then W else 0))
  let sB := ∑ m : Fin k,
    ((if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0))
  have hsP_ge : n * n * W ≤ sP := by
    have hp := Finset.sum_le_sum (s := Finset.univ) (fun ij _ => hP_ge ij)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul] at hp
    exact hp
  have hsS_ge : 2 * d * W ≤ sS := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hS_ge t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    have hmul : 2 * d * W = d * (2 * W) := by ring
    rw [hmul]
    exact hs
  have hsB_ge : k * W ≤ sB := by
    have hb := Finset.sum_le_sum (s := Finset.univ) (fun m _ => hB_ge m)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
    exact hb
  by_cases htight : sP + sS + sB = (n * n + 2 * d + k) * W
  · have hP_eq : ∀ ij : Fin n × Fin n,
        (if vPort ij.1 ij.2 true ∈ C then W else 0) +
        (if vPort ij.1 ij.2 false ∈ C then W else 0) = W := by
      intro ij
      by_contra hne
      have hgt : 2 * W ≤ (if vPort ij.1 ij.2 true ∈ C then W else 0) +
          (if vPort ij.1 ij.2 false ∈ C then W else 0) := by
        have hge := hP_ge ij
        by_cases h1 : vPort ij.1 ij.2 true ∈ C <;> by_cases h2 : vPort ij.1 ij.2 false ∈ C <;>
          simp only [h1, h2, ite_true, ite_false] at hge hne ⊢ <;> omega
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase ij) (fun x _ => hP_ge x)
      have hsp : sP = ((if vPort ij.1 ij.2 true ∈ C then W else 0) +
          (if vPort ij.1 ij.2 false ∈ C then W else 0)) +
          ∑ x ∈ Finset.univ.erase ij, ((if vPort x.1 x.2 true ∈ C then W else 0) +
            (if vPort x.1 x.2 false ∈ C then W else 0)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ ij)).symm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h1
      have hn2 : 1 ≤ n * n := by nlinarith
      have h2 : (n * n - 1) * W + 2 * W = n * n * W + W := by zify [hn2]; ring
      nlinarith
    have hS_eq : ∀ t : Fin d,
        (if vSel t ∈ C then 2 * W else 0) +
        (if vNegL t ∈ C then W else 0) +
        (if vNegR t ∈ C then W else 0) = 2 * W := by
      intro t
      by_contra hne
      have hgt : 3 * W ≤ (if vSel t ∈ C then 2 * W else 0) +
          (if vNegL t ∈ C then W else 0) + (if vNegR t ∈ C then W else 0) := by
        have hge := hS_ge t
        by_cases h1 : vSel t ∈ C <;> by_cases h2 : vNegL t ∈ C <;> by_cases h3 : vNegR t ∈ C <;>
          simp only [h1, h2, h3, ite_true, ite_false] at hge hne ⊢ <;> omega
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase t) (fun x _ => hS_ge x)
      have hss : sS = ((if vSel t ∈ C then 2 * W else 0) + (if vNegL t ∈ C then W else 0) +
          (if vNegR t ∈ C then W else 0)) +
          ∑ x ∈ Finset.univ.erase t, ((if vSel x ∈ C then 2 * W else 0) +
            (if vNegL x ∈ C then W else 0) + (if vNegR x ∈ C then W else 0)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ t)).symm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 => Fin.elim0 (hd0 ▸ t))
      have h2 : (d - 1) * (2 * W) + 3 * W = 2 * d * W + W := by zify [hd1]; ring
      nlinarith
    have hB_eq : ∀ m : Fin k,
        (if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0) = W := by
      intro m
      by_contra hne
      have hgt : 2 * W ≤ (if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0) := by
        have hge := hB_ge m
        by_cases h1 : vBitU m ∈ C <;> by_cases h2 : vBitV m ∈ C <;>
          simp only [h1, h2, ite_true, ite_false] at hge hne ⊢ <;> omega
      have h1 := Finset.sum_le_sum (s := Finset.univ.erase m) (fun x _ => hB_ge x)
      have hsb : sB = ((if vBitU m ∈ C then W else 0) + (if vBitV m ∈ C then W else 0)) +
          ∑ x ∈ Finset.univ.erase m, ((if vBitU x ∈ C then W else 0) +
            (if vBitV x ∈ C then W else 0)) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ m)).symm
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ m))
      have h2 : (k - 1) * W + 2 * W = k * W + W := by zify [hk1]; ring
      nlinarith
    exact cov_lb_tight hn assign C hC hP_eq hS_eq hB_eq
  · have hdvd : W ∣ (sP + sS + sB) := by
      apply dvd_add
      · apply dvd_add
        · apply Finset.dvd_sum; intro ij _; apply dvd_add <;> split_ifs <;> simp
        · apply Finset.dvd_sum; intro t _
          apply dvd_add
          · apply dvd_add <;> split_ifs <;> simp
          · split_ifs <;> simp
      · apply Finset.dvd_sum; intro m _; apply dvd_add <;> split_ifs <;> simp
    obtain ⟨q0, hq0⟩ := hdvd
    have hge : (n * n + 2 * d + k) * W ≤ sP + sS + sB := by nlinarith
    rw [hq0] at hge htight
    have hqle : n * n + 2 * d + k ≤ q0 := Nat.le_of_mul_le_mul_right (by linarith) hWpos
    have hqne : q0 ≠ n * n + 2 * d + k := fun h => htight (by rw [h, Nat.mul_comm])
    have hq1 : n * n + 2 * d + k + 1 ≤ q0 := by omega
    have hgt : (n * n + 2 * d + k + 1) * W ≤ sP + sS + sB := by
      rw [hq0, Nat.mul_comm W q0]
      exact Nat.mul_le_mul_right W hq1
    have hCsum : sP + sS + sB ≤ C.sum wVert := by
      rw [sum_vert_decomp]
      dsimp only [sP, sS, sB, W, k]
      omega
    have hW_eq : (n * n + 2 * d + k + 1) * W = (n * n + 2 * d + k) * W + W := by ring
    have hmin_eq : minWeight n d = (n * n + 2 * d + k) * W + (2 ^ d * (2 + 2 * k) - (2 + k)) := rfl
    have hW_def : W = 2 ^ d * (2 + 2 * k) + 1 := rfl
    have hstrict : minWeight n d < C.sum wVert := by
      rw [hmin_eq]
      omega
    exact ⟨le_of_lt hstrict, fun hle => absurd hle (not_le_of_gt hstrict)⟩

private lemma upper_bound_dir (n d : Nat) (hbound : (n + 2) * n.factorial ≤ 2 ^ (d + n / 2)) :
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Fin n → Fin n → Fin N) (D S : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      ∀ X : Finset (Fin n × Fin n),
        let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        (∃ σ : Equiv.Perm (Fin n), ∀ i j, (i, j) ∈ X ↔ σ i = j) ↔
        ∃ C, cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧
          ∀ i j, ((i, j) ∈ X ↔ p i j ∈ C) := by
  cases n with
  | zero =>
    refine ⟨0, ∅, Fin.elim0, fun i => Fin.elim0 i, ∅, ∅, by simp, by simp, by simp, ?_⟩
    intro X
    constructor
    · intro _
      refine ⟨∅, by simp, by simp, fun i => Fin.elim0 i⟩
    · intro _
      exact ⟨Equiv.refl (Fin 0), fun i => Fin.elim0 i⟩
  | succ m0 =>
    set n := m0 + 1
    have hn : 1 ≤ n := by omega
    obtain ⟨assign, hassign⟩ := exists_cube_cover hn hbound
    let N := Fintype.card (Vert n d)
    let eV : Vert n d ≃ Fin N := Fintype.equivFin (Vert n d)
    let G : Finset (Fin N × Fin N) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun xy =>
        xy.1 < xy.2 ∧ (dirEdge hn assign (eV.symm xy.1) (eV.symm xy.2) ∨
          dirEdge hn assign (eV.symm xy.2) (eV.symm xy.1)))
    let w : Fin N → Nat := fun x => wVert (eV.symm x)
    let p : Fin n → Fin n → Fin N := fun i j => eV (vPort i j true)
    let D : Finset (Fin N) := Finset.univ.filter (fun x => isDVert (eV.symm x) = true)
    let S : Finset (Fin N) := Finset.univ.filter (fun x => isSVert (eV.symm x) = true)
    have hD_card : D.card ≤ d := by
      have hDeq : D = Finset.univ.image (fun t : Fin d => eV (vSel t)) := by
        ext x
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx
          rcases h : eV.symm x with a | t | b | c | e1 | e2 | e3 | e4 | e5 | e6 <;>
            simp [h, isDVert] at hx
          exact ⟨t, by simp [vSel, ← h]⟩
        · rintro ⟨t, rfl⟩
          simp [vSel, isDVert]
      rw [hDeq, Finset.card_image_of_injective _ (fun a b h => by
        have := eV.injective h; simp [vSel] at this; exact this)]
      simp
    have hG_lt : ∀ e ∈ G, e.1 < e.2 := fun e he => (Finset.mem_filter.1 he).2.1
    have hG_bip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S) := by
      intro e he h1 h2
      have hd1 : isDVert (eV.symm e.1) = false := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at h1; exact h1
      have hd2 : isDVert (eV.symm e.2) = false := by
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at h2; exact h2
      have hne : isSVert (eV.symm e.1) ≠ isSVert (eV.symm e.2) := by
        rcases (Finset.mem_filter.1 he).2.2 with hdir | hdir
        · exact dirEdge_bip hn assign hdir hd1 hd2
        · exact (dirEdge_bip hn assign hdir hd2 hd1).symm
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h1s : isSVert (eV.symm e.1) <;> cases h2s : isSVert (eV.symm e.2) <;> simp_all
    have hcov_iff : ∀ C : Finset (Fin N),
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ↔ covV hn assign (C.map eV.symm.toEmbedding) := by
      intro C
      constructor
      · intro hC u v huv
        have hne : eV u ≠ eV v := fun h => dirEdge_ne hn assign huv (eV.injective h)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have he : (eV u, eV v) ∈ G := by
            simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
              true_and]
            exact ⟨hlt, Or.inl (by simpa using huv)⟩
          rcases hC (eV u, eV v) he with h | h
          · left; exact Finset.mem_map.2 ⟨eV u, h, by simp⟩
          · right; exact Finset.mem_map.2 ⟨eV v, h, by simp⟩
        · have he : (eV v, eV u) ∈ G := by
            simp only [G, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
              true_and]
            exact ⟨hgt, Or.inr (by simpa using huv)⟩
          rcases hC (eV v, eV u) he with h | h
          · right; exact Finset.mem_map.2 ⟨eV v, h, by simp⟩
          · left; exact Finset.mem_map.2 ⟨eV u, h, by simp⟩
      · intro hC e he
        rcases (Finset.mem_filter.1 he).2.2 with hdir | hdir
        · rcases hC _ _ hdir with h | h
          · left; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
          · right; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
        · rcases hC _ _ hdir with h | h
          · right; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
          · left; rcases Finset.mem_map.1 h with ⟨x, hx, heq⟩; simpa [eV.symm.injective heq] using hx
    have hsum_eq : ∀ C : Finset (Fin N), C.sum w = (C.map eV.symm.toEmbedding).sum wVert := by
      intro C; rw [Finset.sum_map]; rfl
    refine ⟨N, G, w, p, D, S, hD_card, hG_lt, hG_bip, ?_⟩
    intro X
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨A, b, rfl⟩ := hassign σ
      let C : Finset (Fin N) := (mkC hn assign A b).map eV.toEmbedding
      have hmapC : C.map eV.symm.toEmbedding = mkC hn assign A b := by
        ext v; simp [C]
      refine ⟨C, (hcov_iff C).2 (by rw [hmapC]; exact mkC_cov hn assign A b), ?_, ?_⟩
      · intro B hB
        rw [hsum_eq C, hmapC, mkC_sum hn assign A b, hsum_eq B]
        exact (cov_lb hn assign _ ((hcov_iff B).1 hB)).1
      · intro i j
        rw [hσ i j]
        simp [C, mkC, p, vPort]
    · rintro ⟨C, hCcov, hCmin, hCport⟩
      have hCV : covV hn assign (C.map eV.symm.toEmbedding) := (hcov_iff C).1 hCcov
      have hCle : (C.map eV.symm.toEmbedding).sum wVert ≤ minWeight n d := by
        let B0 : Finset (Fin N) := (mkC hn assign ∅ (fun _ => false)).map eV.toEmbedding
        have hB0 : B0.map eV.symm.toEmbedding = mkC hn assign ∅ (fun _ => false) := by ext v; simp [B0]
        have hB0cov : ∀ e ∈ G, e.1 ∈ B0 ∨ e.2 ∈ B0 :=
          (hcov_iff B0).2 (by rw [hB0]; exact mkC_cov hn assign ∅ (fun _ => false))
        have hle := hCmin B0 hB0cov
        rw [hsum_eq C, hsum_eq B0, hB0, mkC_sum] at hle
        exact hle
      obtain ⟨A, b, hport⟩ := (cov_lb hn assign _ hCV).2 hCle
      refine ⟨evalCube hn (assign A) b, fun i j => ?_⟩
      rw [hCport i j, ← hport i j]
      simp [p]

end HostProofs

end HostConstruction

end PEqualNP.Outside.L_pcx_480_aux

theorem PEqualNP.Outside.L_pcx_480 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n d : Nat,
  let V := Fin n
  let legal := fun (X : Finset (V × V)) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  let host := ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V → V → Fin N) (D S : Finset (Fin N)),
    D.card ≤ d ∧ (∀ e ∈ G, e.1 < e.2) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
    ∀ X : Finset (V × V),
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      legal X ↔ ∃ C, cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧
        ∀ i j, ((i,j) ∈ X ↔ p i j ∈ C)
  (host → n.factorial ≤ 2^(d + n / 2)) ∧
  ((n+2) * n.factorial ≤ 2^(d + n / 2) → host)) := by
  intro n d
  refine ⟨?_, ?_⟩
  · rintro ⟨N, G, w, p, D, S, hD, _, hbip, hleg⟩
    exact PEqualNP.Outside.L_pcx_480_aux.lower_bound_dir n d N G w p D S hD hbip hleg
  · intro hbound
    exact PEqualNP.Outside.L_pcx_480_aux.upper_bound_dir n d hbound
