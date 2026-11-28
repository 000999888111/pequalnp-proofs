import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1566


theorem lib1566_threshold {α : Type*} (s : Finset α) (r : α → ℤ) (f : α → ℤ)
    (hanti : ∀ a ∈ s, ∀ b ∈ s, r a ≤ r b → f b ≤ f a)
    (hzero : ∑ a ∈ s, f a = 0) (hweighted : 0 ≤ ∑ a ∈ s, r a * f a) :
    ∀ a ∈ s, f a ≤ 0 := by
  classical
  intro x hx
  by_contra! hx'
  let p := s.filter (fun a => 0 < f a)
  have hxp : x ∈ p := Finset.mem_filter.mpr ⟨hx, hx'⟩
  obtain ⟨y, hy, hmax⟩ := p.exists_max_image r ⟨x,hxp⟩
  obtain ⟨hys, hyp⟩ := Finset.mem_filter.mp hy
  let c := 2 * r y + 1
  have hpos : 0 < ∑ a ∈ s, (c - 2 * r a) * f a := by
    apply Finset.sum_pos'
    · intro a ha
      by_cases hf : 0 < f a
      · have hr := hmax a (Finset.mem_filter.mpr ⟨ha,hf⟩)
        exact mul_nonneg (by dsimp [c]; omega) (le_of_lt hf)
      · by_cases hz : f a = 0
        · simp [hz]
        · have hr : r y < r a := by
            by_contra! hh
            have hh' := hanti a ha y hys hh
            omega
          exact mul_nonneg_of_nonpos_of_nonpos (by dsimp [c]; omega) (by omega)
    · exact ⟨y,hys,by simpa [c] using hyp⟩
  have heq : (∑ a ∈ s, (c - 2 * r a) * f a) =
      c * (∑ a ∈ s, f a) - 2 * (∑ a ∈ s, r a * f a) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  rw [heq, hzero, mul_zero] at hpos
  omega

noncomputable def lib1566_q {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Finset (Fin n)) : ℤ :=
  ∑ e : Equiv.Perm (Fin n), f (a.map e.toEmbedding)

theorem lib1566_qperm {n : ℕ} (f : Finset (Fin n) → ℤ) (a : Finset (Fin n))
    (p : Equiv.Perm (Fin n)) : lib1566_q f (a.map p.toEmbedding) = lib1566_q f a := by
  classical
  unfold lib1566_q
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ (fun e => by rw [Finset.map_map]; rfl)

theorem lib1566_qanti {n : ℕ} (f : Finset (Fin n) → ℤ)
    (hf : ∀ a b, a ⊆ b → f b ≤ f a) {a b : Finset (Fin n)} (hab : a.card ≤ b.card) :
    lib1566_q f b ≤ lib1566_q f a := by
  classical
  obtain ⟨d, hdb, hda⟩ := Finset.exists_subset_card_eq hab
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq a d hda.symm
  rw [← lib1566_qperm f a p, hp]
  exact Finset.sum_le_sum (fun e _ => hf _ _ (Finset.map_subset_map.mpr hdb))

theorem lib1566_qsum {n : ℕ} (f : Finset (Fin n) → ℤ)
    (r : Finset (Fin n) → ℤ) (s : Finset (Finset (Fin n)))
    (hs : ∀ e : Equiv.Perm (Fin n), ∀ a, a ∈ s ↔ a.map e.toEmbedding ∈ s)
    (hr : ∀ e : Equiv.Perm (Fin n), ∀ a, r (a.map e.toEmbedding) = r a) :
    (∑ a ∈ s, r a * lib1566_q f a) = ∑ _e : Equiv.Perm (Fin n), ∑ a ∈ s, r a * f a := by
  classical
  simp only [lib1566_q, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  exact Finset.sum_equiv e.finsetCongr (hs e) (fun a ha => by
    rw [Equiv.finsetCongr_apply, hr])



def lib1566_t (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun a => a.card + 2 ≤ n)

theorem lib1566_co_iff {n : ℕ} (i : Fin n) (a : Finset (Fin n)) :
    a ⊆ (Finset.univ.erase i) ↔ i ∉ a := by
  constructor
  · intro h hi
    exact Finset.notMem_erase i _ (h hi)
  · intro h x hx
    exact Finset.mem_erase.mpr ⟨fun hxi => h (hxi ▸ hx), Finset.mem_univ _⟩

theorem lib1566_co_card {n : ℕ} (i : Fin n) :
    (Finset.univ.erase i).card = n - 1 := by simp

theorem lib1566_omit {n : ℕ} (i : Fin n) :
    Finset.univ.filter (fun a : Finset (Fin n) => i ∉ a) = (Finset.univ.erase i).powerset := by
  ext a
  simp [lib1566_co_iff]

theorem lib1566_topmem {n : ℕ} (hn : 3 ≤ n) (a : Finset (Fin n)) :
    a ∉ lib1566_t n ↔ a = Finset.univ ∨ ∃ i, a = Finset.univ.erase i := by
  classical
  simp only [lib1566_t, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    by_cases ha : a = Finset.univ
    · exact Or.inl ha
    · have hss : a ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,ha⟩
      have hlt := Finset.card_lt_card hss
      simp only [Finset.card_univ,Fintype.card_fin] at hlt
      obtain ⟨i,hi⟩ : ∃ i : Fin n, i ∉ a := by
        by_contra! hh
        exact ha (Finset.eq_univ_of_forall hh)
      refine Or.inr ⟨i,Finset.eq_of_subset_of_card_le ((lib1566_co_iff i a).mpr hi) ?_⟩
      rw [lib1566_co_card]
      omega
  · rintro (rfl | ⟨i,rfl⟩)
    · simp
    · rw [lib1566_co_card]
      omega

theorem lib1566_t_card (n : ℕ) (hn : 3 ≤ n) : (lib1566_t n).card = 2^n-(n+1) := by
  classical
  let U : Finset (Fin n) := Finset.univ
  have he : (lib1566_t n)ᶜ = insert U (U.image (fun i => U.erase i)) := by
    ext a
    simp only [Finset.mem_compl,lib1566_topmem hn,Finset.mem_insert,Finset.mem_image]
    simp [U,eq_comm]
  have hnu : U ∉ U.image (fun i => U.erase i) := by
    intro hm
    obtain ⟨i,hi,hi'⟩ := Finset.mem_image.mp hm
    have hit : i ∈ U := Finset.mem_univ _
    exact Finset.notMem_erase i U (hi'.symm ▸ hit)
  have hc : ((lib1566_t n)ᶜ).card = n+1 := by
    rw [he, Finset.card_insert_of_notMem hnu, Finset.card_image_of_injOn (Finset.erase_injOn U)]
    simp [U]
  have h := Finset.card_add_card_compl (lib1566_t n)
  rw [hc,Fintype.card_finset,Fintype.card_fin] at h
  omega

theorem lib1566_t_omit {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((lib1566_t n).filter (fun a => i ∉ a)).card = 2^(n-1)-1 := by
  classical
  let U : Finset (Fin n) := Finset.univ.erase i
  have he : (lib1566_t n).filter (fun a => i ∉ a) = (U.powerset).erase U := by
    ext a
    simp only [lib1566_t, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Finset.mem_powerset]
    constructor
    · rintro ⟨h,hi⟩
      refine ⟨?_,(lib1566_co_iff i a).mpr hi⟩
      intro hu
      have hh := lib1566_co_card i
      rw [hu] at h
      change (Finset.univ.erase i).card + 2 ≤ n at h
      omega
    · rintro ⟨hne,hs⟩
      have hh := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
      have hU : U.card = n-1 := lib1566_co_card i
      exact ⟨by omega,(lib1566_co_iff i a).mp hs⟩
  rw [he,Finset.card_erase_of_mem (Finset.mem_powerset_self U),Finset.card_powerset]
  rw [show U.card = n-1 from lib1566_co_card i]

theorem lib1566_t_in {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ((lib1566_t n).filter (fun a => i ∈ a)).card = 2^(n-1)-n := by
  have h := Finset.card_filter_add_card_filter_not (s:=lib1566_t n) (fun a => i ∈ a)
  rw [lib1566_t_card n hn,lib1566_t_omit hn i] at h
  have hp : 2 ^ n = 2^(n-1) * 2 := by
    conv_lhs => rw [show n = (n-1)+1 by omega,pow_succ]
  have hp' : 0 < 2^(n-1) := pow_pos (by decide) _
  omega

theorem lib1566_vanish {n : ℕ} (hn : 3 ≤ n) (w : Finset (Fin n) → ℕ)
    (hw : ∀ A B, A ⊆ B → w B ≤ w A)
    (ht : ∑ A, w A = 2^n-(n+1))
    (hm : ∀ i, 2^(n-1)-n ≤ (Finset.univ.filter (fun a : Finset (Fin n) => i ∈ a)).sum w) :
    ∀ A ∉ lib1566_t n, w A = 0 := by
  classical
  have hc (i : Fin n) : w (Finset.univ.erase i) = 0 := by
    by_contra! hc
    let U : Finset (Fin n) := Finset.univ.erase i
    have hh : U.powerset.card ≤ U.powerset.sum w := by
      calc
        U.powerset.card = ∑ _a ∈ U.powerset, 1 := by simp
        _ ≤ ∑ a ∈ U.powerset, w a := Finset.sum_le_sum (fun a ha => by
          have := hw a U (Finset.mem_powerset.mp ha)
          change w U ≠ 0 at hc
          omega)
    rw [Finset.card_powerset, show U.card = n-1 from lib1566_co_card i] at hh
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Finset (Fin n) => i ∈ a) w
    rw [lib1566_omit i,ht] at hs
    have hp : 2 ^ n = 2^(n-1)*2 := by
      conv_lhs => rw [show n = (n-1)+1 by omega,pow_succ]
    have hpos : 0 < 2^(n-1) := pow_pos (by decide) _
    have := hm i
    change 2^(n-1) ≤ ((Finset.univ.erase i).powerset.sum w) at hh
    have hmin := Nat.add_le_add (hm i) hh
    rw [hs] at hmin
    omega
  intro A hA
  rcases (lib1566_topmem hn A).mp hA with rfl | ⟨i,rfl⟩
  · let i : Fin n := ⟨0,by omega⟩
    exact Nat.eq_zero_of_le_zero ((hw (Finset.univ.erase i) Finset.univ (Finset.subset_univ _)).trans (hc i).le)
  · exact hc i

theorem lib1566_inc {n : ℕ} (s : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℤ) :
    (∑ a ∈ s, (a.card : ℤ) * f a) = ∑ i : Fin n, (s.filter (fun a => i ∈ a)).sum f := by
  classical
  have h (a : Finset (Fin n)) : (a.card : ℤ) * f a =
      ∑ i : Fin n, (if i ∈ a then f a else 0) := by
    rw [← Finset.sum_filter]
    have he : Finset.univ.filter (fun i => i ∈ a) = a := by ext; simp
    rw [he]
    simp
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_filter]

end PEqualNP.Outside.L_lib_1566

open PEqualNP.Outside.L_lib_1566 in
theorem PEqualNP.Outside.L_lib_1566 :
∀ (n : Nat), 3 ≤ n →
  let W := Finset (Fin n)
  ∀ w : W → Nat, (∀ A B : W, A ⊆ B → w B ≤ w A) →
    (∑ A : W, w A) = 2^n - (n+1) →
    (∀ i : Fin n, 2^(n-1)-n ≤ (Finset.univ.filter (fun A : W => i ∈ A)).sum w) →
    ∀ A : W, w A ≤ 1
:= by
  classical
  intro n hn
  dsimp only
  intro w hw ht hm
  let T := lib1566_t n
  let f : Finset (Fin n) → ℤ := fun a => (w a : ℤ) - 1
  have hvan := lib1566_vanish hn w hw ht hm
  have hsum : ∑ a ∈ T, w a = T.card := by
    rw [show T.card = 2^n-(n+1) from lib1566_t_card n hn, ← ht]
    exact Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => hvan _ ha)
  have hsum' : ∑ a ∈ T, f a = 0 := by
    have hh : (∑ a ∈ T, (w a : ℤ)) = (T.card : ℤ) := by exact_mod_cast hsum
    simp [f,Finset.sum_sub_distrib,hh]
  have hmar (i : Fin n) : (T.filter (fun a => i ∈ a)).card ≤
      (T.filter (fun a => i ∈ a)).sum w := by
    have he : (T.filter (fun a => i ∈ a)).sum w =
        (Finset.univ.filter (fun a : Finset (Fin n) => i ∈ a)).sum w := by
      apply Finset.sum_subset
      · intro a ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
      · intro a ha hnot
        exact hvan _ (fun ht' => hnot (Finset.mem_filter.mpr ⟨ht',(Finset.mem_filter.mp ha).2⟩))
    rw [he,show (T.filter (fun a => i ∈ a)).card = 2^(n-1)-n from lib1566_t_in hn i]
    exact hm i
  have hweighted : 0 ≤ ∑ a ∈ T, (a.card : ℤ) * f a := by
    rw [lib1566_inc]
    apply Finset.sum_nonneg
    intro i _
    have hhi : ((T.filter (fun a => i ∈ a)).card : ℤ) ≤
        ∑ a ∈ T.filter (fun a => i ∈ a), (w a : ℤ) := by exact_mod_cast hmar i
    simp [f, Finset.sum_sub_distrib]
    exact hhi
  have hTperm (p : Equiv.Perm (Fin n)) (a : Finset (Fin n)) :
      a ∈ T ↔ a.map p.toEmbedding ∈ T := by simp [T,lib1566_t]
  have hqzero : ∑ a ∈ T, lib1566_q f a = 0 := by
    have he := lib1566_qsum f (fun _ => 1) T hTperm (fun _ _ => rfl)
    simpa [hsum'] using he
  have hqw : 0 ≤ ∑ a ∈ T, (a.card : ℤ) * lib1566_q f a := by
    rw [lib1566_qsum f (fun a => (a.card : ℤ)) T hTperm (fun _ _ => by simp)]
    exact Finset.sum_nonneg (fun _ _ => hweighted)
  have hanti : ∀ a b, a ⊆ b → f b ≤ f a := by
    intro a b hab
    have hh := hw _ _ hab
    dsimp [f]
    omega
  have hz := lib1566_threshold T (fun a => (a.card : ℤ)) (lib1566_q f)
    (fun a _ b _ hab => lib1566_qanti f hanti (by exact_mod_cast hab)) hqzero hqw
  have hem : (∅ : Finset (Fin n)) ∈ T := by simp [T,lib1566_t]; omega
  have he := hz ∅ hem
  have hroot : f ∅ ≤ 0 := by
    by_contra! hp
    have hplus : 0 < lib1566_q f ∅ := by
      apply Finset.sum_pos
      · intro p _
        simpa using hp
      · exact Finset.univ_nonempty
    omega
  intro a
  have hh := hw ∅ a (Finset.empty_subset _)
  dsimp [f] at hroot
  omega
