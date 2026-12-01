import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123650__k11

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def live : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live k s ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        ∃ rest : Finset α, s = insert a (insert b rest) ∧ live k (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest : Finset α, s = insert a rest ∧ live k (insert z rest))

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem compress {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ s ⊆ av, live bop uop goal k s := by
  induction k generalizing av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr (Or.inl ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a rest
        have hs : s ⊆ av := Finset.insert_subset ha hrest
        refine ⟨s, hs, Or.inr (Or.inr ⟨a, by simp [s], z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩)⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, _, b, _, _, z, _, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := ih tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega

theorem first_live {k : ℕ} {s : Finset α} (h : live bop uop goal (k + 1) s) :
    s = {goal} ∨
    (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live bop uop goal k (insert z rest)) ∨
    (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
      ∃ rest : Finset α, s = insert a rest ∧ live bop uop goal k (insert z rest)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step | ustep
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩ | ⟨a, ha, z, hz, hn, r, hs, tail⟩
      · exact Or.inl done
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, hn, r, hs, Or.inl tail⟩)
    · exact Or.inr (Or.inl step)
    · exact Or.inr (Or.inr ustep)

theorem live_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, _, rest, rfl, tail⟩ | ⟨a, ha, z, hz, _, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, ha, huop a w hz hD⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem live_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live bop uop goal k s) (hc : s.card = k + 1) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, _, z, hz, hout, rest, rfl, tail⟩ | ⟨a, _, z, _, hout, rest, rfl, tail⟩
    · have := live_card skip; omega
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a (insert b rest)
      have h2 := Finset.card_insert_le b rest
      have hcard' : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      obtain ⟨w, hw, hD⟩ := ih tail hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a rest; omega


theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem live_goal_zero (k : ℕ) : live bop uop goal k {goal} := by
  induction k with
  | zero => rfl
  | succ k ih => exact Or.inl ih

inductive liveT (bop : α → α → Finset α) (uop : α → Finset α) (goal : α) : List α → Finset α → Prop
  | stop : liveT bop uop goal [] {goal}
  | bi {a b z : α} {s rest : Finset α} {zs : List α} :
      a ∈ s → b ∈ s → a ≠ b → z ∈ bop a b → z ∉ s → s = insert a (insert b rest) →
      liveT bop uop goal zs (insert z rest) → liveT bop uop goal (z :: zs) s
  | un {a z : α} {s rest : Finset α} {zs : List α} :
      a ∈ s → z ∈ uop a → z ∉ s → s = insert a rest →
      liveT bop uop goal zs (insert z rest) → liveT bop uop goal (z :: zs) s

theorem live_to_liveT {k : ℕ} {s : Finset α} (h : live bop uop goal k s) :
    ∃ zs, zs.length ≤ k ∧ liveT bop uop goal zs s := by
  induction k generalizing s with
  | zero => exact ⟨[], le_rfl, h ▸ liveT.stop⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
    · obtain ⟨zs, hl, ht⟩ := ih skip
      exact ⟨zs, by omega, ht⟩
    · obtain ⟨zs, hl, ht⟩ := ih tail
      exact ⟨z :: zs, by simp; omega, liveT.bi ha hb hab hz hout hs ht⟩
    · obtain ⟨zs, hl, ht⟩ := ih tail
      exact ⟨z :: zs, by simp; omega, liveT.un ha hz hout hs ht⟩

theorem liveT_to_live {zs : List α} {s : Finset α} (h : liveT bop uop goal zs s) :
    live bop uop goal zs.length s := by
  induction h with
  | stop => rfl
  | bi ha hb hab hz hout hs _ ih =>
    exact Or.inr (Or.inl ⟨_, ha, _, hb, hab, _, hz, hout, _, hs, ih⟩)
  | un ha hz hout hs _ ih =>
    exact Or.inr (Or.inr ⟨_, ha, _, hz, hout, _, hs, ih⟩)

theorem liveT_to_build {zs : List α} {s : Finset α} (h : liveT bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction h with
  | stop => exact Finset.mem_singleton_self goal
  | @bi a b z s rest _ ha hb hab hz _ hs _ ih =>
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx])
    exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_subset ih hsub⟩)
  | @un a z s rest _ ha hz _ hs _ ih =>
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx])
    exact Or.inr (Or.inr ⟨a, ha, z, hz, build_subset ih hsub⟩)

lemma not_mem_of_min_bi {a b z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hz1 : z1 ∈ bop a b)
    (hs1 : s = insert a (insert b rest1))
    (hsub_r2 : rest2 ⊆ insert z1 rest1)
    (ht2 : liveT bop uop goal tl (insert z2 rest2))
    (hmin : ∀ zs' s', s' ⊆ s → liveT bop uop goal zs' s' → tl.length + 2 ≤ zs'.length) :
    z2 ∉ s := by
  intro hz2s
  have hsub : insert z2 rest2 ⊆ insert z1 s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_insert_of_mem hz2s
    · rcases Finset.mem_insert.mp (hsub_r2 hx2) with rfl | hxr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hs1]; simp [hxr])
  have hb1 : build bop uop goal (tl.length + 1) s :=
    Or.inr (Or.inl ⟨a, ha, b, hb, hab, z1, hz1, build_subset (liveT_to_build ht2) hsub⟩)
  obtain ⟨s', hs', hl'⟩ := compress hb1
  obtain ⟨zs', hlen', ht'⟩ := live_to_liveT hl'
  have := hmin zs' s' hs' ht'; omega

lemma not_mem_of_min_un {a z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hz1 : z1 ∈ uop a)
    (hs1 : s = insert a rest1)
    (hsub_r2 : rest2 ⊆ insert z1 rest1)
    (ht2 : liveT bop uop goal tl (insert z2 rest2))
    (hmin : ∀ zs' s', s' ⊆ s → liveT bop uop goal zs' s' → tl.length + 2 ≤ zs'.length) :
    z2 ∉ s := by
  intro hz2s
  have hsub : insert z2 rest2 ⊆ insert z1 s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_insert_of_mem hz2s
    · rcases Finset.mem_insert.mp (hsub_r2 hx2) with rfl | hxr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hs1]; simp [hxr])
  have hb1 : build bop uop goal (tl.length + 1) s :=
    Or.inr (Or.inr ⟨a, ha, z1, hz1, build_subset (liveT_to_build ht2) hsub⟩)
  obtain ⟨s', hs', hl'⟩ := compress hb1
  obtain ⟨zs', hlen', ht'⟩ := live_to_liveT hl'
  have := hmin zs' s' hs' ht'; omega

lemma swap_bi_bi {a b c d z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hz1 : z1 ∈ bop a b) (hout1 : z1 ∉ s)
    (hs1 : s = insert a (insert b rest1))
    (hcd : c ≠ d) (hz2 : z2 ∈ bop c d) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c (insert d rest2))
    (hnc : c ≠ z1) (hnd : d ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : liveT bop uop goal tl (insert z2 rest2)) :
    liveT bop uop goal (z2 :: z1 :: tl) s := by
  have hz1_r2 : z1 ∈ rest2 := by
    have hm : z1 ∈ insert c (insert d rest2) := hs2 ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h
    · exact absurd h.symm hnc
    · exact absurd h.symm hnd
    · exact h
  have hne : z1 ≠ z2 := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
  let R := rest2.erase z1
  have hR_sub : R ⊆ rest1 := by
    intro x hx; have hx' := Finset.mem_erase.mp hx
    have hx1 : x ∈ insert z1 rest1 := by rw [hs2]; simp [hx'.2]
    exact (Finset.mem_insert.mp hx1).resolve_left hx'.1
  have hc_r1 : c ∈ rest1 := by
    have : c ∈ insert z1 rest1 := by rw [hs2]; simp
    exact (Finset.mem_insert.mp this).resolve_left hnc
  have hd_r1 : d ∈ rest1 := by
    have : d ∈ insert z1 rest1 := by rw [hs2]; simp
    exact (Finset.mem_insert.mp this).resolve_left hnd
  have hc_s : c ∈ s := by rw [hs1]; simp [hc_r1]
  have hd_s : d ∈ s := by rw [hs1]; simp [hd_r1]
  have hs_eq : s = insert c (insert d (insert a (insert b R))) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, R]
    constructor
    · intro hx; rw [hs1] at hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxr
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hx1 : x ∈ insert c (insert d rest2) := hs2 ▸ Finset.mem_insert_of_mem hxr
        simp only [Finset.mem_insert] at hx1
        have hxz1 : x ≠ z1 := fun he => hout1 (he ▸ (by rw [hs1]; simp [hxr]))
        rcases hx1 with rfl | rfl | hxr2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxz1, hxr2⟩)))
    · rintro (rfl | rfl | rfl | rfl | ⟨hxz1, hxr2⟩)
      · exact hc_s
      · exact hd_s
      · exact ha
      · exact hb
      · rw [hs1]; simp [hR_sub (Finset.mem_erase.mpr ⟨hxz1, hxr2⟩)]
  have hs1'_eq : insert z2 (insert a (insert b R)) = insert a (insert b (insert z2 R)) := by
    ext x; simp only [Finset.mem_insert]; tauto
  have hz1_out' : z1 ∉ insert z2 (insert a (insert b R)) := by
    intro hm; simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h | h
    · exact hne h
    · exact hout1 (h ▸ ha)
    · exact hout1 (h ▸ hb)
    · exact (Finset.mem_erase.mp h).1 rfl
  have hs2'_eq : insert z1 (insert z2 R) = insert z2 rest2 := by
    rw [Finset.insert_comm, Finset.insert_erase hz1_r2]
  exact liveT.bi hc_s hd_s hcd hz2 hz2s hs_eq
    (liveT.bi (by simp) (by simp) hab hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

lemma swap_bi_un {a b c z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) (hz1 : z1 ∈ bop a b) (hout1 : z1 ∉ s)
    (hs1 : s = insert a (insert b rest1))
    (hz2 : z2 ∈ uop c) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c rest2)
    (hnc : c ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : liveT bop uop goal tl (insert z2 rest2)) :
    liveT bop uop goal (z2 :: z1 :: tl) s := by
  have hz1_r2 : z1 ∈ rest2 := by
    have hm : z1 ∈ insert c rest2 := hs2 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_left hnc.symm
  have hne : z1 ≠ z2 := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
  let R := rest2.erase z1
  have hR_sub : R ⊆ rest1 := by
    intro x hx; have hx' := Finset.mem_erase.mp hx
    have hx1 : x ∈ insert z1 rest1 := by rw [hs2]; simp [hx'.2]
    exact (Finset.mem_insert.mp hx1).resolve_left hx'.1
  have hc_r1 : c ∈ rest1 := by
    have : c ∈ insert z1 rest1 := by rw [hs2]; simp
    exact (Finset.mem_insert.mp this).resolve_left hnc
  have hc_s : c ∈ s := by rw [hs1]; simp [hc_r1]
  have hs_eq : s = insert c (insert a (insert b R)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, R]
    constructor
    · intro hx; rw [hs1] at hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxr
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hx1 : x ∈ insert c rest2 := hs2 ▸ Finset.mem_insert_of_mem hxr
        simp only [Finset.mem_insert] at hx1
        have hxz1 : x ≠ z1 := fun he => hout1 (he ▸ (by rw [hs1]; simp [hxr]))
        rcases hx1 with rfl | hxr2
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inr ⟨hxz1, hxr2⟩))
    · rintro (rfl | rfl | rfl | ⟨hxz1, hxr2⟩)
      · exact hc_s
      · exact ha
      · exact hb
      · rw [hs1]; simp [hR_sub (Finset.mem_erase.mpr ⟨hxz1, hxr2⟩)]
  have hs1'_eq : insert z2 (insert a (insert b R)) = insert a (insert b (insert z2 R)) := by
    ext x; simp only [Finset.mem_insert]; tauto
  have hz1_out' : z1 ∉ insert z2 (insert a (insert b R)) := by
    intro hm; simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h | h
    · exact hne h
    · exact hout1 (h ▸ ha)
    · exact hout1 (h ▸ hb)
    · exact (Finset.mem_erase.mp h).1 rfl
  have hs2'_eq : insert z1 (insert z2 R) = insert z2 rest2 := by
    rw [Finset.insert_comm, Finset.insert_erase hz1_r2]
  exact liveT.un hc_s hz2 hz2s hs_eq
    (liveT.bi (by simp) (by simp) hab hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

lemma swap_un_bi {a c d z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hz1 : z1 ∈ uop a) (hout1 : z1 ∉ s)
    (hs1 : s = insert a rest1)
    (hcd : c ≠ d) (hz2 : z2 ∈ bop c d) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c (insert d rest2))
    (hnc : c ≠ z1) (hnd : d ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : liveT bop uop goal tl (insert z2 rest2)) :
    liveT bop uop goal (z2 :: z1 :: tl) s := by
  have hz1_r2 : z1 ∈ rest2 := by
    have hm : z1 ∈ insert c (insert d rest2) := hs2 ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h
    · exact absurd h.symm hnc
    · exact absurd h.symm hnd
    · exact h
  have hne : z1 ≠ z2 := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
  let R := rest2.erase z1
  have hR_sub : R ⊆ rest1 := by
    intro x hx; have hx' := Finset.mem_erase.mp hx
    have hx1 : x ∈ insert z1 rest1 := by rw [hs2]; simp [hx'.2]
    exact (Finset.mem_insert.mp hx1).resolve_left hx'.1
  have hc_r1 : c ∈ rest1 := by
    have : c ∈ insert z1 rest1 := by rw [hs2]; simp
    exact (Finset.mem_insert.mp this).resolve_left hnc
  have hd_r1 : d ∈ rest1 := by
    have : d ∈ insert z1 rest1 := by rw [hs2]; simp
    exact (Finset.mem_insert.mp this).resolve_left hnd
  have hc_s : c ∈ s := by rw [hs1]; simp [hc_r1]
  have hd_s : d ∈ s := by rw [hs1]; simp [hd_r1]
  have hs_eq : s = insert c (insert d (insert a R)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, R]
    constructor
    · intro hx; rw [hs1] at hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hxr
      · exact Or.inr (Or.inr (Or.inl rfl))
      · have hx1 : x ∈ insert c (insert d rest2) := hs2 ▸ Finset.mem_insert_of_mem hxr
        simp only [Finset.mem_insert] at hx1
        have hxz1 : x ≠ z1 := fun he => hout1 (he ▸ (by rw [hs1]; simp [hxr]))
        rcases hx1 with rfl | rfl | hxr2
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨hxz1, hxr2⟩))
    · rintro (rfl | rfl | rfl | ⟨hxz1, hxr2⟩)
      · exact hc_s
      · exact hd_s
      · exact ha
      · rw [hs1]; simp [hR_sub (Finset.mem_erase.mpr ⟨hxz1, hxr2⟩)]
  have hs1'_eq : insert z2 (insert a R) = insert a (insert z2 R) := by
    ext x; simp only [Finset.mem_insert]; tauto
  have hz1_out' : z1 ∉ insert z2 (insert a R) := by
    intro hm; simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h
    · exact hne h
    · exact hout1 (h ▸ ha)
    · exact (Finset.mem_erase.mp h).1 rfl
  have hs2'_eq : insert z1 (insert z2 R) = insert z2 rest2 := by
    rw [Finset.insert_comm, Finset.insert_erase hz1_r2]
  exact liveT.bi hc_s hd_s hcd hz2 hz2s hs_eq
    (liveT.un (by simp) hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

lemma swap_un_un {a c z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hz1 : z1 ∈ uop a) (hout1 : z1 ∉ s)
    (hs1 : s = insert a rest1)
    (hz2 : z2 ∈ uop c) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c rest2)
    (hnc : c ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : liveT bop uop goal tl (insert z2 rest2)) :
    liveT bop uop goal (z2 :: z1 :: tl) s := by
  have hz1_r2 : z1 ∈ rest2 := by
    have hm : z1 ∈ insert c rest2 := hs2 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hm).resolve_left hnc.symm
  have hne : z1 ≠ z2 := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
  let R := rest2.erase z1
  have hR_sub : R ⊆ rest1 := by
    intro x hx; have hx' := Finset.mem_erase.mp hx
    have hx1 : x ∈ insert z1 rest1 := by rw [hs2]; simp [hx'.2]
    exact (Finset.mem_insert.mp hx1).resolve_left hx'.1
  have hc_r1 : c ∈ rest1 := by
    have : c ∈ insert z1 rest1 := by rw [hs2]; simp
    exact (Finset.mem_insert.mp this).resolve_left hnc
  have hc_s : c ∈ s := by rw [hs1]; simp [hc_r1]
  have hs_eq : s = insert c (insert a R) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_erase, R]
    constructor
    · intro hx; rw [hs1] at hx; simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hxr
      · exact Or.inr (Or.inl rfl)
      · have hx1 : x ∈ insert c rest2 := hs2 ▸ Finset.mem_insert_of_mem hxr
        simp only [Finset.mem_insert] at hx1
        have hxz1 : x ≠ z1 := fun he => hout1 (he ▸ (by rw [hs1]; simp [hxr]))
        rcases hx1 with rfl | hxr2
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hxz1, hxr2⟩)
    · rintro (rfl | rfl | ⟨hxz1, hxr2⟩)
      · exact hc_s
      · exact ha
      · rw [hs1]; simp [hR_sub (Finset.mem_erase.mpr ⟨hxz1, hxr2⟩)]
  have hs1'_eq : insert z2 (insert a R) = insert a (insert z2 R) := by
    ext x; simp only [Finset.mem_insert]; tauto
  have hz1_out' : z1 ∉ insert z2 (insert a R) := by
    intro hm; simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h
    · exact hne h
    · exact hout1 (h ▸ ha)
    · exact (Finset.mem_erase.mp h).1 rfl
  have hs2'_eq : insert z1 (insert z2 R) = insert z2 rest2 := by
    rw [Finset.insert_comm, Finset.insert_erase hz1_r2]
  exact liveT.un hc_s hz2 hz2s hs_eq
    (liveT.un (by simp) hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

theorem exists_min_lex (P : List ℕ → Prop) : ∀ (m : ℕ),
    (∃ zs, zs.length = m ∧ P zs) →
    ∃ zs, zs.length = m ∧ P zs ∧
      ∀ zs', zs'.length = m → P zs' → ¬ List.Lex (· < ·) zs' zs := by
  intro m; induction m generalizing P with
  | zero =>
    rintro ⟨zs, hlen, hp⟩
    have hz : zs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hz
    refine ⟨[], rfl, hp, fun zs' hlen' _ hlex => ?_⟩
    have hz' : zs' = [] := List.eq_nil_of_length_eq_zero hlen'
    subst hz'; cases hlex
  | succ m ih =>
    intro hex
    classical
    have hex_hd : ∃ z : ℕ, ∃ tl : List ℕ, tl.length = m ∧ P (z :: tl) := by
      obtain ⟨zs, hlen, hp⟩ := hex
      cases zs with
      | nil => simp at hlen
      | cons z tl => exact ⟨z, tl, by simpa using hlen, hp⟩
    let z0 := Nat.find hex_hd
    have hz0_spec : ∃ tl : List ℕ, tl.length = m ∧ P (z0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl0_len, htl0_p, htl0_min⟩ := ih (fun tl => P (z0 :: tl)) hz0_spec
    refine ⟨z0 :: tl0, by simp [htl0_len], htl0_p, fun zs' hlen' hp' hlex => ?_⟩
    cases zs' with
    | nil => simp at hlen'
    | cons z' tl' =>
      cases hlex with
      | rel hlt =>
        exact Nat.find_min hex_hd hlt ⟨tl', by simpa using hlen', hp'⟩
      | cons hlex' =>
        exact htl0_min tl' (by simpa using hlen') hp' hlex'

def liveCanon (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, _, s => s = {goal}
  | k + 1, prev, s =>
      s = {goal} ∨
      (∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ bop a b, z ∉ s ∧
        (prev = 0 ∨ a = prev ∨ b = prev ∨ prev < z) ∧
        ∃ rest : Finset ℕ, s = insert a (insert b rest) ∧ liveCanon bop uop goal k z (insert z rest)) ∨
      (∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        (prev = 0 ∨ a = prev ∨ prev < z) ∧
        ∃ rest : Finset ℕ, s = insert a rest ∧ liveCanon bop uop goal k z (insert z rest))

theorem liveCanon_to_live {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ}
    {k prev : ℕ} {s : Finset ℕ} (h : liveCanon bop uop goal k prev s) : live bop uop goal k s := by
  induction k generalizing prev s with
  | zero => exact h
  | succ k ih =>
    rcases h with rfl | ⟨a, ha, b, hb, hab, z, hz, hout, _, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, _, rest, hs, tail⟩
    · exact live_goal_zero (k + 1)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, hout, rest, hs, ih tail⟩)

theorem liveT_min_to_canon {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ} :
    ∀ (zs : List ℕ) (k prev : ℕ) (s : Finset ℕ),
      zs.length ≤ k →
      liveT bop uop goal zs s →
      (∀ zs' s', s' ⊆ s → liveT bop uop goal zs' s' → zs.length ≤ zs'.length) →
      (∀ zs', zs'.length = zs.length → liveT bop uop goal zs' s → ¬ List.Lex (· < ·) zs' zs) →
      (∀ a b z rest tl, zs = z :: tl → a ∈ s → b ∈ s → a ≠ b → z ∈ bop a b → z ∉ s →
        s = insert a (insert b rest) → liveT bop uop goal tl (insert z rest) →
        prev = 0 ∨ a = prev ∨ b = prev ∨ prev < z) →
      (∀ a z rest tl, zs = z :: tl → a ∈ s → z ∈ uop a → z ∉ s →
        s = insert a rest → liveT bop uop goal tl (insert z rest) →
        prev = 0 ∨ a = prev ∨ prev < z) →
      liveCanon bop uop goal k prev s := by
  intro zs; induction zs with
  | nil =>
    intro k prev s _ ht _ _ _ _
    cases ht
    cases k with
    | zero => rfl
    | succ k => exact Or.inl rfl
  | cons z tl ih =>
    intro k prev s hlen ht hmin_len hmin_lex hbi_ok hun_ok
    cases k with
    | zero => simp at hlen
    | succ k =>
      cases ht with
      | @bi a b _ _ rest _ ha hb hab hz hout hs tail =>
        have hord := hbi_ok a b z rest tl rfl ha hb hab hz hout hs tail
        have hmin_len' : ∀ zs' s', s' ⊆ insert z rest → liveT bop uop goal zs' s' → tl.length ≤ zs'.length := by
          intro zs' s' hs' ht'
          have hsub : s' ⊆ insert z s := hs'.trans (Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx]))
          have hb1 : build bop uop goal (zs'.length + 1) s :=
            Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_subset (liveT_to_build ht') hsub⟩)
          obtain ⟨s'', hs'', hl''⟩ := compress hb1
          obtain ⟨zs'', hlen'', ht''⟩ := live_to_liveT hl''
          have := hmin_len zs'' s'' hs'' ht''; simp at this; omega
        have hmin_lex' : ∀ zs', zs'.length = tl.length → liveT bop uop goal zs' (insert z rest) → ¬ List.Lex (· < ·) zs' tl := by
          intro zs' hlen' ht' hlex'
          exact hmin_lex (z :: zs') (by simp [hlen']) (liveT.bi ha hb hab hz hout hs ht') (List.Lex.cons hlex')
        have hbi_ok' : ∀ c d z2 rest2 tl2, tl = z2 :: tl2 → c ∈ insert z rest → d ∈ insert z rest → c ≠ d →
            z2 ∈ bop c d → z2 ∉ insert z rest → insert z rest = insert c (insert d rest2) →
            liveT bop uop goal tl2 (insert z2 rest2) → z = 0 ∨ c = z ∨ d = z ∨ z < z2 := by
          intro c d z2 rest2 tl2 htl hc hd hcd hz2 hout2 hs2 tail2
          subst htl
          by_cases hcz : c = z
          · exact Or.inr (Or.inl hcz)
          by_cases hdz : d = z
          · exact Or.inr (Or.inr (Or.inl hdz))
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr (Or.inr hlt))
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min_bi ha hb hab hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap_bi_bi ha hb hab hz hout hs hcd hz2 hout2 hs2 hcz hdz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        have hun_ok' : ∀ c z2 rest2 tl2, tl = z2 :: tl2 → c ∈ insert z rest → z2 ∈ uop c →
            z2 ∉ insert z rest → insert z rest = insert c rest2 →
            liveT bop uop goal tl2 (insert z2 rest2) → z = 0 ∨ c = z ∨ z < z2 := by
          intro c z2 rest2 tl2 htl hc hz2 hout2 hs2 tail2
          subst htl
          by_cases hcz : c = z
          · exact Or.inr (Or.inl hcz)
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr hlt)
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min_bi ha hb hab hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap_bi_un ha hb hab hz hout hs hz2 hout2 hs2 hcz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, hord, rest, hs,
          ih k z (insert z rest) (by simpa using hlen) tail hmin_len' hmin_lex' hbi_ok' hun_ok'⟩)
      | @un a _ _ rest _ ha hz hout hs tail =>
        have hord := hun_ok a z rest tl rfl ha hz hout hs tail
        have hmin_len' : ∀ zs' s', s' ⊆ insert z rest → liveT bop uop goal zs' s' → tl.length ≤ zs'.length := by
          intro zs' s' hs' ht'
          have hsub : s' ⊆ insert z s := hs'.trans (Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx]))
          have hb1 : build bop uop goal (zs'.length + 1) s :=
            Or.inr (Or.inr ⟨a, ha, z, hz, build_subset (liveT_to_build ht') hsub⟩)
          obtain ⟨s'', hs'', hl''⟩ := compress hb1
          obtain ⟨zs'', hlen'', ht''⟩ := live_to_liveT hl''
          have := hmin_len zs'' s'' hs'' ht''; simp at this; omega
        have hmin_lex' : ∀ zs', zs'.length = tl.length → liveT bop uop goal zs' (insert z rest) → ¬ List.Lex (· < ·) zs' tl := by
          intro zs' hlen' ht' hlex'
          exact hmin_lex (z :: zs') (by simp [hlen']) (liveT.un ha hz hout hs ht') (List.Lex.cons hlex')
        have hbi_ok' : ∀ c d z2 rest2 tl2, tl = z2 :: tl2 → c ∈ insert z rest → d ∈ insert z rest → c ≠ d →
            z2 ∈ bop c d → z2 ∉ insert z rest → insert z rest = insert c (insert d rest2) →
            liveT bop uop goal tl2 (insert z2 rest2) → z = 0 ∨ c = z ∨ d = z ∨ z < z2 := by
          intro c d z2 rest2 tl2 htl hc hd hcd hz2 hout2 hs2 tail2
          subst htl
          by_cases hcz : c = z
          · exact Or.inr (Or.inl hcz)
          by_cases hdz : d = z
          · exact Or.inr (Or.inr (Or.inl hdz))
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr (Or.inr hlt))
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min_un ha hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap_un_bi ha hz hout hs hcd hz2 hout2 hs2 hcz hdz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        have hun_ok' : ∀ c z2 rest2 tl2, tl = z2 :: tl2 → c ∈ insert z rest → z2 ∈ uop c →
            z2 ∉ insert z rest → insert z rest = insert c rest2 →
            liveT bop uop goal tl2 (insert z2 rest2) → z = 0 ∨ c = z ∨ z < z2 := by
          intro c z2 rest2 tl2 htl hc hz2 hout2 hs2 tail2
          subst htl
          by_cases hcz : c = z
          · exact Or.inr (Or.inl hcz)
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr hlt)
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min_un ha hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap_un_un ha hz hout hs hz2 hout2 hs2 hcz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        exact Or.inr (Or.inr ⟨a, ha, z, hz, hout, hord, rest, hs,
          ih k z (insert z rest) (by simpa using hlen) tail hmin_len' hmin_lex' hbi_ok' hun_ok'⟩)

theorem build_to_liveCanon {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ}
    {k : ℕ} {av : Finset ℕ} (h : build bop uop goal k av) :
    ∃ s ⊆ av, liveCanon bop uop goal k 0 s := by
  classical
  have hex_m : ∃ m, ∃ s ⊆ av, ∃ zs, zs.length = m ∧ liveT bop uop goal zs s := by
    obtain ⟨s, hs, hl⟩ := compress h
    obtain ⟨zs, _, ht⟩ := live_to_liveT hl
    exact ⟨zs.length, s, hs, zs, rfl, ht⟩
  let m := Nat.find hex_m
  have hm_spec : ∃ s ⊆ av, ∃ zs, zs.length = m ∧ liveT bop uop goal zs s := Nat.find_spec hex_m
  have hm_le : m ≤ k := by
    obtain ⟨s, hs, hl⟩ := compress h
    obtain ⟨zs, hlen, ht⟩ := live_to_liveT hl
    exact (Nat.find_min' hex_m ⟨s, hs, zs, rfl, ht⟩).trans hlen
  obtain ⟨s0, hs0_sub, zs0, hzs0_len, hzs0_t⟩ := hm_spec
  obtain ⟨zs, hzs_len, hzs_t, hzs_min⟩ := exists_min_lex (fun z => liveT bop uop goal z s0) m ⟨zs0, hzs0_len, hzs0_t⟩
  refine ⟨s0, hs0_sub, liveT_min_to_canon zs k 0 s0 (hzs_len ▸ hm_le) hzs_t ?_ (fun zs' hl ht => hzs_min zs' (hl.trans hzs_len) ht)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl rfl)
    (fun _ _ _ _ _ _ _ _ _ _ => Or.inl rfl)⟩
  intro zs' s' hs' ht'
  rw [hzs_len]
  exact Nat.find_min' hex_m ⟨s', hs'.trans hs0_sub, zs', rfl, ht'⟩

end Live

section Lists

def ins (w : ℕ) : List ℕ → List ℕ
  | [] => [w]
  | x :: xs => if Nat.ble w x = true then w :: x :: xs else x :: ins w xs

theorem ins_perm (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold ins
    by_cases h : Nat.ble w x = true
    · simp [h]
    · simp only [h]
      exact (ih.cons x).trans (.swap _ _ _)

theorem ins_toFinset (w : ℕ) (l : List ℕ) : (ins w l).toFinset = insert w l.toFinset := by
  ext x; simp [(ins_perm w l).mem_iff]

theorem ins_nodup {w : ℕ} {l : List ℕ} (hw : w ∉ l) (hn : l.Nodup) : (ins w l).Nodup :=
  (ins_perm w l).nodup_iff.mpr (List.nodup_cons.mpr ⟨hw, hn⟩)

theorem mem_ins {w x : ℕ} {l : List ℕ} : x ∈ ins w l ↔ x = w ∨ x ∈ l := by
  simpa using (ins_perm w l).mem_iff (a := x)

theorem ins_length (w : ℕ) (l : List ℕ) : (ins w l).length = l.length + 1 := by
  simpa using (ins_perm w l).length_eq

def sortL : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (sortL xs)

theorem sortL_perm (l : List ℕ) : (sortL l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons x xs ih => exact (ins_perm x (sortL xs)).trans (ih.cons x)

theorem sortL_toFinset (l : List ℕ) : (sortL l).toFinset = l.toFinset := by
  ext x; simp [(sortL_perm l).mem_iff]

theorem sortL_nodup {l : List ℕ} (hn : l.Nodup) : (sortL l).Nodup :=
  (sortL_perm l).nodup_iff.mpr hn

theorem singleton_list {goal : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

end Lists

section FastP

def P : ℕ := 52
def M60 : ℕ := 4503599627370495
def P60 : ℕ := 4503599627370496
def M2 : ℕ := 20282409603651670423947251286015
def NGOAL : ℕ := 20282409603651665920347623915520
def NT : Bool := true
def rows2P : List (Fin 5 × Fin 5) := [(0,0),(0,0),(0,0),(0,1),(0,1),(0,1),(1,1),(1,1),(1,1),(1,2),(1,2),(1,2),(2,0),(2,0),(2,1),(2,1),(2,2),(2,2),(3,3),(3,3),(3,3),(3,3),(4,0),(4,0),(4,0),(4,3),(4,3),(4,3),(0,0),(0,0),(2,0),(2,0),(4,0),(4,0),(0,1),(0,1),(1,1),(1,1),(2,1),(2,1),(1,2),(1,2),(1,2),(2,2),(2,2),(2,2),(3,3),(3,3),(3,3),(4,3),(4,3),(4,3),(0,2),(0,3),(0,4),(0,2),(0,3),(0,4),(1,0),(1,3),(1,4),(1,0),(1,3),(1,4),(2,3),(2,4),(2,3),(2,4),(2,3),(2,4),(3,0),(3,1),(3,2),(3,4),(4,1),(4,2),(4,4),(4,1),(4,2),(4,4),(1,0),(3,0),(1,0),(3,0),(1,0),(3,0),(3,1),(4,1),(3,1),(4,1),(3,1),(4,1),(0,2),(3,2),(4,2),(0,2),(3,2),(4,2),(0,3),(1,3),(2,3),(0,3),(1,3),(2,3)]
def T_SPEC : List ((Fin 5 × Fin 5) × ℕ) := [((0,0),0x30000007),((0,1),0xc00000038),((1,1),0x30000001c0),((1,2),0x70000000e00),((2,0),0xc0003000),((2,1),0xc00000c000),((2,2),0x380000030000),((3,3),0x1c000003c0000),((4,0),0x301c00000),((4,3),0xe00000e000000)]
def F_SPEC : List ((Fin 5 × Fin 5) × ℕ) := [((0,2),0x90000000009),((0,3),0x2400000000012),((0,4),0x24),((1,0),0x150000240),((1,3),0x4800000000480),((1,4),0x900),((2,3),0x9000000015000),((2,4),0x2a000),((3,0),0x2a0040000),((3,1),0x5400080000),((3,2),0x120000100000),((3,4),0x200000),((4,1),0xa802400000),((4,2),0x240004800000),((4,4),0x9000000)]
def T_MASKS : List ℕ := [0x30000007,0xc00000038,0x30000001c0,0x70000000e00,0xc0003000,0xc00000c000,0x380000030000,0x1c000003c0000,0x301c00000,0xe00000e000000]
def F_MASKS : List ℕ := [0x90000000009,0x2400000000012,0x24,0x150000240,0x4800000000480,0x900,0x9000000015000,0x2a000,0x2a0040000,0x5400080000,0x120000100000,0x200000,0xa802400000,0x240004800000,0x9000000]
lemma hT_masks_eq : T_MASKS = T_SPEC.map Prod.snd := by decide +kernel
lemma hF_masks_eq : F_MASKS = F_SPEC.map Prod.snd := by decide +kernel
lemma hrows2P_len : rows2P.length = 2 * P := by decide +kernel
lemma hT_spec : T_SPEC.all (fun p => (List.range P).all (fun r => !p.2.testBit r || (rows2P.getD r ((0 : Fin 5), (0 : Fin 5)) == p.1))) = true := by decide +kernel
lemma hF_spec : F_SPEC.all (fun p => (List.range P).all (fun r => !p.2.testBit r || (rows2P.getD (P + r) ((0 : Fin 5), (0 : Fin 5)) == p.1))) = true := by decide +kernel

lemma hM60_def : M60 = 2 ^ P - 1 := by decide +kernel
lemma hP60_def : P60 = 2 ^ P := by decide +kernel
lemma hM2_def : M2 = 2 ^ (2 * P) - 1 := by decide +kernel
lemma hNGOAL_def : M2 ^^^ M60 = NGOAL := by decide +kernel
lemma hM60_proper : M60 ≠ 0 ∧ M60 ≠ M2 := by decide +kernel

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma testBit_M60 (r : ℕ) : M60.testBit r = decide (r < P) := by
  rw [hM60_def, Nat.testBit_two_pow_sub_one]

lemma testBit_M2 (r : ℕ) : M2.testBit r = decide (r < 2 * P) := by
  rw [hM2_def, Nat.testBit_two_pow_sub_one]

def bopP (a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2)
def uopP (a : ℕ) : Finset ℕ := if NT then ({M2 ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M2) else ∅

theorem bopP_comm (a b : ℕ) : bopP a b = bopP b a := by
  simp [bopP, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def nneg (x : ℕ) : ℕ := Nat.xor M2 x

def nsep0 (x : ℕ) : ℕ :=
  Nat.land (Nat.mod x P60) (Nat.xor M60 (Nat.mod (Nat.shiftRight x P) P60))

def nsepA (x : ℕ) : ℕ :=
  Nat.land (Nat.xor M60 (Nat.mod x P60)) (Nat.mod (Nat.shiftRight x P) P60)

def nsep1 (x : ℕ) : ℕ :=
  Nat.xor (Nat.mod x P60) (Nat.mod (Nat.shiftRight x P) P60)

def nsep (d : Bool) (x : ℕ) : ℕ := Bool.rec (nsep0 x) (nsep1 x) d

def ncuts (d : Bool) (ws : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (nsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : ℕ) (ws : List ℕ) : ncuts d (w :: ws) = (nsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List ℕ) :
    ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_nsep0 (x r : ℕ) :
    (nsep0 x).testBit r = (decide (r < P) && (x.testBit r && !(x.testBit (P + r)))) := by
  unfold nsep0
  rw [land_eq, mod_eq, xor_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_mod_two_pow, Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsepA (x r : ℕ) :
    (nsepA x).testBit r = (decide (r < P) && (!(x.testBit r) && x.testBit (P + r))) := by
  unfold nsepA
  rw [land_eq, xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_land,
      Nat.testBit_xor, testBit_M60, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_nsep1 (x r : ℕ) :
    (nsep1 x).testBit r = (decide (r < P) && (x.testBit r != x.testBit (P + r))) := by
  unfold nsep1
  rw [xor_eq, mod_eq, mod_eq, shr_eq, hP60_def, Nat.testBit_xor,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : r < P <;> simp [h]

theorem testBit_ncuts (d : Bool) (ws : List ℕ) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (nsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def len (ws : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem len_eq (ws : List ℕ) : len ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change len _ + 1 = _ + 1; rw [ih]

def memN (w : ℕ) (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => Bool.rec ih true (Nat.beq w x)) ws

theorem memN_eq (w : ℕ) (ws : List ℕ) : memN w ws = ws.contains w := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memN w xs) true (Nat.beq w x) = _
    rw [brec, ih, List.contains_cons]
    have hq : Nat.beq w x = (w == x) := rfl
    rw [hq]; cases w == x <;> simp

def isFresh (w : ℕ) (ws : List ℕ) : Bool :=
  Bool.rec (Bool.rec (Bool.rec true false (memN w ws)) false (Nat.beq w M2)) false (Nat.beq w 0)

def orB (x y : Bool) : Bool := Bool.rec y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def frc (w : ℕ) (k : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frc_eq (w : ℕ) (k : ℕ → Bool) : frc w k = k w := by cases w <;> rfl

def frcT {α : Type} (w : ℕ) (k : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (k Nat.zero) (fun m _ => k (Nat.succ m)) w
theorem frcT_eq {α : Type} (w : ℕ) (k : ℕ → α) : frcT w k = k w := by cases w <;> rfl

def disjPairGo (ws : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) M60)
    (fun w tl ih =>
      frcT (nsep0 w) (fun w0 =>
      frcT (nsepA w) (fun wA =>
      frcT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec
          (frc (Nat.lor r0 w0) (fun r1 =>
           frc (Nat.lor sA wA) (fun s1 =>
             Bool.rec
               (Bool.rec
                 (orB
                   (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                   (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
                 (Bool.rec false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
                 (Nat.beq s1 sA))
               (Bool.rec false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) M60)))))
    ws

def disjPair (ws : List ℕ) : Bool :=
  Bool.rec (disjPairGo ws 0 0) true (Nat.beq (ncuts false ws) M60)

def isGoal (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a M60) (fun _ _ _ => false) t) ws

theorem isGoal_eq (ws : List ℕ) : isGoal ws = (ws == [M60]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoal]; rfl
    | cons _ _ => simp [isGoal]

def reach1 (ws : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a M60) (Bool.rec false (Nat.beq a NGOAL) NT))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60))
        (fun _ _ _ => false) t2)
      t)
    ws

def revK (xs acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun acc => k acc) (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List ℕ) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def insK (w : ℕ) (l : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun k => k [w])
    (fun x xs ih k => Bool.rec (ih (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x)) l k
theorem insK_eq (w : ℕ) (l : List ℕ) : ∀ k, insK w l k = k (ins w l) := by
  induction l with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro k
    change Bool.rec (motive := fun _ => Bool) (insK w xs (fun l2 => k (x :: l2))) (k (w :: x :: xs)) (Nat.ble w x) = _
    rw [brec, ih]; by_cases h : Nat.ble w x = true <;> simp [ins, h]

def call (next : List ℕ → Bool) (c : List ℕ) : Bool := Bool.rec false true (next c)
theorem call_eq (next : List ℕ → Bool) (c : List ℕ) : call next c = next c := by
  unfold call; cases next c <;> rfl


def callChk (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) : Bool :=
  Bool.rec
    (Bool.rec (call next c) (Bool.rec false (call next c) (disjPair c)) chkS)
    (Bool.rec false (call next c) (Nat.beq (ncuts false c) M60))
    chkT

def maskOf (ms : List ℕ) (u : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun m _ ih =>
      Bool.rec (Nat.add (Nat.mul 2 ih) 1) (Nat.mul 2 ih) (Nat.beq (Nat.land u m) 0))
    ms

def lcaConflict (tm fm : ℕ) (acc : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun p _ ih =>
      Bool.rec (Bool.rec true ih (Nat.beq (Nat.land fm p.2) 0)) ih (Nat.beq (Nat.land tm p.1) 0))
    acc

def okLcaCheck (U : ℕ) (ns : List ℕ) (acc : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → Bool) (fun _ => true)
    (fun s _ ih acc =>
      frc (Nat.land s U) (fun u =>
        Bool.rec
          (frc (maskOf T_MASKS u) (fun tm =>
          frc (maskOf F_MASKS u) (fun fm =>
            Bool.rec (ih ((tm, fm) :: acc)) false (lcaConflict tm fm acc))))
          (ih acc)
          (Nat.beq u 0)))
    ns acc

def okLcaGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns =>
      frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
        Bool.rec (okLcaCheck U ns []) true (Nat.beq U 0)))
    (fun w _ ih z1 z2 ns =>
      frc (nsep0 w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okLca (ws : List ℕ) : Bool := okLcaGo ws 0 0 []

def okOrd1 (prev a w : ℕ) : Bool :=
  orB (Nat.beq prev 0) (orB (Nat.beq a prev) (Nat.ble (Nat.succ prev) w))

def okOrd2 (prev a b w : ℕ) : Bool :=
  orB (Nat.beq prev 0) (orB (Nat.beq a prev) (orB (Nat.beq b prev) (Nat.ble (Nat.succ prev) w)))

lemma okOrd1_true {prev a w : ℕ} (h : prev = 0 ∨ a = prev ∨ prev < w) : okOrd1 prev a w = true := by
  simp only [okOrd1, orB_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]; omega

lemma okOrd2_true {prev a b w : ℕ} (h : prev = 0 ∨ a = prev ∨ b = prev ∨ prev < w) : okOrd2 prev a b w = true := by
  simp only [okOrd2, orB_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]; omega

def uOne (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) : Bool :=
  frc (nneg a) (fun w2 =>
    Bool.rec false
      (Bool.rec false
        (revK pre post (fun r =>
          orB
            (Bool.rec false
              (Bool.rec false (insK w2 r (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (next w2) c))
                (Nat.beq (Nat.lor (nsep d w2) base) M60))
              (Nat.ble sz maxNext))
            (Bool.rec false
              (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) (next w2) c)))
              (Nat.ble (Nat.succ sz) maxNext))))
        (isFresh w2 ws))
      (okOrd1 prev a w2))

def uAux (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (uOne d maxNext sz prev next ws a (Nat.lor preCut (ncuts d post)) pre post))
    rest pre preCut

def uScan (d : Bool) (maxNext prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ) : Bool :=
  uAux d maxNext (len ws) prev next ws ws [] 0

def bOne (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (Bool.rec false
        (revK mid post (fun m => revK pre m (fun r =>
          orB
            (Bool.rec false
              (Bool.rec false (insK w2 r (fun c => callChk false (Bool.rec false (Nat.beq sz maxNext) d) (next w2) c))
                (Nat.beq (Nat.lor (nsep d w2) base) M60))
              (Nat.ble (Nat.sub sz 1) maxNext))
          (orB
            (Bool.rec false
              (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (next w2) c)))
                (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sa) M60))
              (Nat.ble sz maxNext))
          (orB
            (Bool.rec false
              (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => callChk (Bool.rec false (Nat.beq sz maxNext) d) (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (next w2) c)))
                (Nat.beq (Nat.lor (Nat.lor (nsep d w2) base) sb) M60))
              (Nat.ble sz maxNext))
            (Bool.rec false
              (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => callChk (Bool.rec false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) (next w2) c))))
              (Nat.ble (Nat.succ sz) maxNext)))))))
        (isFresh w2 ws))
      (okOrd2 prev a b w2))

def bPair (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) : Bool :=
  orB (bOne d maxNext sz prev next ws a b sa sb base pre mid post (Nat.land a b))
      (bOne d maxNext sz prev next ws a b sa sb base pre mid post (Nat.lor a b))

def innerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) (rest mid : List ℕ) (midCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid midCut =>
      Bool.rec (ih (b :: mid) (Nat.lor midCut (nsep d b))) true
        (P a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post))
    rest mid midCut

def outerAux (d : Bool) (P : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool)
    (ws pre : List ℕ) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      Bool.rec (ih (a :: pre) (Nat.lor preCut (nsep d a))) true
        (innerAux d P a (nsep d a) pre preCut rest [] 0))
    ws pre preCut

def bScan (d : Bool) (maxNext prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ) : Bool :=
  outerAux d (bPair d maxNext (len ws) prev next ws) ws [] 0

def stepF (k1 : ℕ) (next : ℕ → List ℕ → Bool) (prev : ℕ) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let isCap := Nat.beq sz cap
  let tight := Bool.rec true isCap NT
  orB (isGoal ws)
    (Bool.rec
      (orB (bScan true (Nat.succ k1) prev next ws)
           (uScan true (Nat.succ k1) prev next ws))
      (Bool.rec false
        (Bool.rec (bScan false (Nat.succ k1) prev next ws)
          (Bool.rec false (bScan false (Nat.succ k1) prev next ws) (okLca ws))
          isCap)
        (Nat.beq (ncuts false ws) M60))
      tight)

def nopt1 : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool)
    (fun _ ws => reach1 ws)
    (fun k ih prev ws => stepF (Nat.succ k) ih prev ws)

def nopt : ℕ → ℕ → List ℕ → Bool
  | 0, _, ws => isGoal ws
  | k + 1, prev, ws => nopt1 k prev ws

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

def keepChkP (w : ℕ) (chkT chkS : Bool) (c : List ℕ) : List (ℕ × List ℕ) :=
  (keepChk chkT chkS c).map (fun l => (w, l))

theorem callChk_eq (chkT chkS : Bool) (next : List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS next c = (keepChk chkT chkS c).any next := by
  unfold callChk keepChk; simp only [brec, call_eq]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

theorem callChk_eq_P (w : ℕ) (chkT chkS : Bool) (next : ℕ → List ℕ → Bool) (c : List ℕ) :
    callChk chkT chkS (next w) c = (keepChkP w chkT chkS c).any (fun p => next p.1 p.2) := by
  rw [callChk_eq, keepChkP, List.any_map]; rfl

def kidsBOne (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) (a b sa sb base : ℕ) (r : List ℕ) (w : ℕ) : List (ℕ × List ℕ) :=
  if okOrd2 prev a b w && isFresh w ws then
    (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChkP w false (d && Nat.beq sz maxNext) (ins w r) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sa) M60 then keepChkP w (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins a r)) else []) ++
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (Nat.lor (nsep d w) base) sb) M60 then keepChkP w (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w (ins b r)) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChkP w (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a (ins b r))) else [])
  else []

def innerKids (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | b :: post, mid, midCut =>
      let sb := nsep d b
      let base := Nat.lor (Nat.lor preCut midCut) (ncuts d post)
      let r := rOf pre mid post
      kidsBOne d maxNext sz prev ws a b sa sb base r (Nat.land a b) ++
      kidsBOne d maxNext sz prev ws a b sa sb base r (Nat.lor a b) ++
      innerKids d maxNext sz prev ws a sa pre preCut post (b :: mid) (Nat.lor midCut sb)

def outerKids (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | a :: rest, pre, preCut =>
      let sa := nsep d a
      innerKids d maxNext sz prev ws a sa pre preCut rest [] 0 ++
      outerKids d maxNext sz prev ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) (a base : ℕ) (r : List ℕ) : List (ℕ × List ℕ) :=
  let w := nneg a
  if okOrd1 prev a w && isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep d w) base) M60 then keepChkP w (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) (ins w r) else []) ++
    (if Nat.ble (Nat.succ sz) maxNext then keepChkP w (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) (ins w (ins a r)) else [])
  else []

def uKids (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | a :: post, pre, preCut =>
      kidsUOne d maxNext sz prev ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post) ++
      uKids d maxNext sz prev ws post (a :: pre) (Nat.lor preCut (nsep d a))

def kidsL (k1 prev : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let isCap := Nat.beq sz cap
  if !NT || isCap then
    if Nat.beq (ncuts false ws) M60 && (!isCap || okLca ws) then
      outerKids false (Nat.succ k1) sz prev ws ws [] 0
    else []
  else
    outerKids true (Nat.succ k1) sz prev ws ws [] 0 ++ uKids true (Nat.succ k1) sz prev ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (ℕ × List ℕ) := L.flatMap (kidsL k1 0)

theorem bOne_eq (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOne d maxNext sz prev next ws a b sa sb base pre mid post w =
      (kidsBOne d maxNext sz prev ws a b sa sb base (rOf pre mid post) w).any (fun p => next p.1 p.2) := by
  unfold bOne kidsBOne rOf
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq_P]
  cases okOrd2 prev a b w
  · simp
  · cases isFresh w ws
    · simp
    · simp only [Bool.true_and, ↓reduceIte, List.any_append]
      cases d <;>
      (cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep _ w) base) M60 <;>
       cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sa) M60 <;>
       cases Nat.beq (Nat.lor (Nat.lor (nsep _ w) base) sb) M60 <;>
       cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc])

theorem innerAux_eq (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ rest mid midCut,
      innerAux d (bPair d maxNext sz prev next ws) a sa pre preCut rest mid midCut =
        (innerKids d maxNext sz prev ws a sa pre preCut rest mid midCut).any (fun p => next p.1 p.2) := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid midCut
    change Bool.rec (motive := fun _ => Bool)
      (innerAux d (bPair d maxNext sz prev next ws) a sa pre preCut post (b :: mid) (Nat.lor midCut (nsep d b))) true
      (bPair d maxNext sz prev next ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) pre mid post) = _
    rw [brec, ih]; simp only [innerKids, bPair, orB_eq, bOne_eq, List.any_append]
    cases (kidsBOne d maxNext sz prev ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.land a b)).any (fun p => next p.1 p.2) <;>
    cases (kidsBOne d maxNext sz prev ws a b sa (nsep d b) (Nat.lor (Nat.lor preCut midCut) (ncuts d post)) (rOf pre mid post) (Nat.lor a b)).any (fun p => next p.1 p.2) <;> simp

theorem outerAux_eq (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      outerAux d (bPair d maxNext sz prev next ws) rem pre preCut =
        (outerKids d maxNext sz prev ws rem pre preCut).any (fun p => next p.1 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (outerAux d (bPair d maxNext sz prev next ws) rest (a :: pre) (Nat.lor preCut (nsep d a))) true
      (innerAux d (bPair d maxNext sz prev next ws) a (nsep d a) pre preCut rest [] 0) = _
    rw [brec, ih, innerAux_eq]; simp only [outerKids, List.any_append]
    cases (innerKids d maxNext sz prev ws a (nsep d a) pre preCut rest [] 0).any (fun p => next p.1 p.2) <;> simp

theorem uOne_eq (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a base : ℕ) (pre post : List ℕ) :
    uOne d maxNext sz prev next ws a base pre post =
      (kidsUOne d maxNext sz prev ws a base (pre.reverse ++ post)).any (fun p => next p.1 p.2) := by
  unfold uOne kidsUOne
  simp only [brec, frc_eq, revK_eq, insK_eq, orB_eq, callChk_eq_P]
  cases okOrd1 prev a (nneg a)
  · simp
  · cases isFresh (nneg a) ws
    · simp
    · simp only [Bool.true_and, ↓reduceIte, List.any_append]
      cases d <;>
      (cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (nsep _ (nneg a)) base) M60 <;>
       cases Nat.ble (Nat.succ sz) maxNext <;> simp)

theorem uAux_eq (d : Bool) (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ) :
    ∀ rem pre preCut,
      uAux d maxNext sz prev next ws rem pre preCut =
        (uKids d maxNext sz prev ws rem pre preCut).any (fun p => next p.1 p.2) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux d maxNext sz prev next ws post (a :: pre) (Nat.lor preCut (nsep d a))) true
      (uOne d maxNext sz prev next ws a (Nat.lor preCut (ncuts d post)) pre post) = _
    rw [brec, ih, uOne_eq]; simp only [uKids, List.any_append]
    cases (kidsUOne d maxNext sz prev ws a (Nat.lor preCut (ncuts d post)) (pre.reverse ++ post)).any (fun p => next p.1 p.2) <;> simp

theorem stepF_eq (k1 : ℕ) (next : ℕ → List ℕ → Bool) (prev : ℕ) (ws : List ℕ) :
    stepF k1 next prev ws = ((ws == [M60]) || (kidsL k1 prev ws).any (fun p => next p.1 p.2)) := by
  dsimp only [stepF, kidsL, bScan, uScan]
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, orB_eq, outerAux_eq, uAux_eq]
  cases NT <;> cases Nat.beq (len ws) (Nat.succ (Nat.succ k1)) <;>
    cases Nat.beq (ncuts false ws) M60 <;> cases okLca ws <;> simp

theorem expand_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand (k + 1) L).all (fun p => !nopt (k + 1) p.1 p.2) = true) :
    L.all (fun ws => !nopt (k + 2) 0 ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !stepF (k + 1) (nopt (k + 1)) 0 ws = true
  rw [stepF_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL (k + 1) 0 ws).any (fun p => nopt (k + 1) p.1 p.2)
  · rfl
  · exfalso
    obtain ⟨p, hp, hnp⟩ := List.any_eq_true.mp h
    have hm : p ∈ expand (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, hp⟩
    have := List.all_eq_true.mp h2 p hm
    simp [hnp] at this

lemma bopP_sep (r : ℕ) (_hr : r < P) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r ≠ z.testBit (P + r)) :
    a.testBit r ≠ a.testBit (P + r) ∨ b.testBit r ≠ b.testBit (P + r) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma uopP_sep (r : ℕ) (hr : r < P) (a z : ℕ) (hz : z ∈ uopP a)
    (hd : z.testBit r ≠ z.testBit (P + r)) : a.testBit r ≠ a.testBit (P + r) := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    have hr1 : r < 2 * P := by omega
    have hr2 : P + r < 2 * P := by omega
    revert hd; simp only [Nat.testBit_xor, testBit_M2, hr1, hr2, decide_true]
    cases a.testBit r <;> cases a.testBit (P + r) <;> simp
  · simp at hz

lemma bopP_mon (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = true ∧ z.testBit (P + r) = false) :
    (a.testBit r = true ∧ a.testBit (P + r) = false) ∨ (b.testBit r = true ∧ b.testBit (P + r) = false) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma bopP_anti (r : ℕ) (a b z : ℕ) (hz : z ∈ bopP a b)
    (hd : z.testBit r = false ∧ z.testBit (P + r) = true) :
    (a.testBit r = false ∧ a.testBit (P + r) = true) ∨ (b.testBit r = false ∧ b.testBit (P + r) = true) := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp

lemma ncuts1_of_live {k : ℕ} {ws : List ℕ} (h : live bopP uopP M60 k ws.toFinset) :
    ncuts true ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r ≠ M60.testBit (P + r) := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r ≠ w.testBit (P + r)) hgd
      (bopP_sep r hr) (uopP_sep r hr) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep1 w).testBit r = true; rw [testBit_nsep1]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep1 w).testBit r = true at hw; rw [testBit_nsep1] at hw; simp [hr] at hw

lemma ncuts0_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : NT = false ∨ ws.length = k + 1) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    rcases hc with hnt | hc
    · obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) (by intro a z hz; simp [uopP, hnt] at hz) h
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
    · obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
        hgd (bopP_mon r) h (by rw [List.toFinset_card_of_nodup hn, hc])
      refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
      change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

theorem live_slack1_split : ∀ k (s : Finset ℕ), live bopP uopP M60 k s → s.card = k →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r < P, (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true) := by
  intro k; induction k with
  | zero => intro s h hc; change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hc
    have hgd : ∀ r < P, M60.testBit r = true ∧ M60.testBit (P + r) = false := fun r hr => by
      rw [testBit_M60, testBit_M60]; simp [hr]
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩ | ⟨a, ha, z, hz, hout, rest, rfl, tail⟩
    · refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) skip hc
      exact Or.inl ⟨w, hw, by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ k := by
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨insert a (insert b rest), ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopP_mon r a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
          · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
        · exact Or.inl ⟨w, by simp [hw'], by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) tail ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz; rw [testBit_nsep0] at hw0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hw0
                rcases bopP_mon r a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, by rw [testBit_nsep0]; simp [hr, h1.1, h1.2]⟩
                · exact Or.inl ⟨b, by simp, by rw [testBit_nsep0]; simp [hr, h2.1, h2.2]⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => by simp [hu]),
              Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz; rw [testBit_nsepA] at hwA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hwA
                  rcases bopP_anti r a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, by rw [testBit_nsepA]; simp [hr, h1.1, h1.2]⟩
                  · exact Or.inr ⟨b, by simp, by rw [testBit_nsepA]; simp [hr, h2.1, h2.2]⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => by simp [hu]), hSrest.trans (fun u hu => by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have htcard := live_card tail; rw [Finset.card_insert_of_notMem hzr] at htcard
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hc; omega
      have hsc : (insert a rest).card = rest.card + 1 := Finset.card_insert_of_notMem ha_nr
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hzeq : z = M2 ^^^ a := by
        unfold uopP at hz; split at hz
        · exact (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
        · simp at hz
      refine ⟨rest, {a}, fun u hu => by simp [hu], Finset.singleton_subset_iff.mpr (by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) (hgd r hr) (bopP_mon r) tail ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq] at hd
        have hr1 : r < 2 * P := by omega
        have hr2 : P + r < 2 * P := by omega
        rw [Nat.testBit_xor, testBit_M2, Nat.testBit_xor, testBit_M2] at hd
        simp only [hr1, hr2, decide_true] at hd
        rw [testBit_nsepA]; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
        cases ha1 : a.testBit r <;> cases ha2 : a.testBit (P + r) <;> simp_all
      · exact Or.inl ⟨w, hw', by rw [testBit_nsep0]; simp [hr, hd.1, hd.2]⟩

lemma suf_eq_M60 (rest : List ℕ) (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ rest.toFinset) (hS : S ⊆ rest.toFinset)
    (hcov : ∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true))
    (hhi : ∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) M60 = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hR hu), ?_⟩
      rw [testBit_nsep0] at hu0; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hu0
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, hu0.1, hu0.2]
    · right; rw [List.any_eq_true]; refine ⟨u, List.mem_toFinset.mp (hS hu), ?_⟩
      rw [testBit_nsepA] at huA; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at huA
      change (nsep1 u).testBit r = true; rw [testBit_nsep1]; simp [hr, huA.1, huA.2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (nsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (nsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hq
        change (nsep1 u).testBit r = true at hu; rw [testBit_nsep1] at hu; simp [hr] at hu
    simp [h1, h2, h3]

lemma disjPairGo_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) M60 = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd R S r0 sA hR hS hdisj hcov hhi
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    change (frcT (nsep0 w) (fun w0 => frcT (nsepA w) (fun wA => frcT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (frc (Nat.lor r0 w0) (fun r1 => frc (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60)))
          (Bool.rec false (disjPairGo rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) M60))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) M60))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) M60))))) r0 sA = true
    simp only [frcT_eq, frc_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) M60 = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, P ≤ r → (Nat.lor r0 (nsep0 w)).testBit r = false ∧ sA.testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsep0]
        simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, P ≤ r → r0.testBit r = false ∧ (Nat.lor sA (nsepA w)).testBit r = false := by
        intro r hr
        have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < P := by omega
        rw [lor_eq, Nat.testBit_lor, testBit_nsepA]
        simp [h1, h2, hlt]
      have hcov_R : w ∉ S → ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S, (nsepA u).testBit r = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
        · right; right; right; exact ⟨u, hu, huA⟩
      have hcov_S : w ∉ R → ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
          (∃ u ∈ R, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu0⟩
        · by_cases huw : u = w
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 (nsep0 w)) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 (nsep0 w) = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r < P, r0.testBit r = true ∨ (Nat.lor sA (nsepA w)).testBit r = true ∨
            (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, hu0]; simp
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
          · by_cases huw : u = w
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, huA]; simp
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
        have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hrest_nd (R.erase w) (S.erase w) r0 (Nat.lor sA (nsepA w))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (nsepA w)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (nsepA w) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r < P, (Nat.lor r0 (nsep0 w)).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w, (nsep0 u).testBit r = true) ∨ (∃ u ∈ S.erase w, (nsepA u).testBit r = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, hu0]; simp
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩
            · by_cases huw : u = w
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, huA]; simp
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩
          have hsuf := suf_eq_M60 rest (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hrest_nd (R.erase w) (S.erase w) (Nat.lor r0 (nsep0 w)) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w ∈ S
          · right
            have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_M60 rest R (S.erase w) r0 (Nat.lor sA (nsepA w)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd R (S.erase w) r0 (Nat.lor sA (nsepA w))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ rest.toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_M60 rest (R.erase w) S (Nat.lor r0 (nsep0 w)) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hrest_nd (R.erase w) S (Nat.lor r0 (nsep0 w)) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) M60 = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
    exact disjPairGo_of_split ws hn R S 0 0 hR hS hdisj (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma hNGOAL_inv (x : ℕ) (hx : M2 ^^^ x = M60) : x = NGOAL := by
  rw [← hNGOAL_def, ← hx, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

lemma reach1_complete {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 1 ws.toFinset) : reach1 ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
  · have := singleton_list hn h0; subst this; simp [reach1, orB_eq]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a, b} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    have hlen : ws.length = 2 := by rw [← List.toFinset_card_of_nodup hn, hs', Finset.card_pair hab]
    match ws, hlen, hs' with
    | [x, y], _, hs' =>
      have hxy_fs : ({x, y} : Finset ℕ) = {a, b} := by simpa using hs'
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        have hy : y ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        have hne : x ≠ y := by simpa using (List.nodup_cons.mp hn).1
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact absurd rfl hne | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hz.1 with he | he <;> simp [reach1, orB_eq, ← he]
      · rcases hz.1 with he | he
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [Nat.and_comm, ← he]
        · simp only [reach1, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [Nat.or_comm, ← he]
  · change insert z rest = {M60} at tail
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card tail
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have tail' : ({z} : Finset ℕ) = {M60} := by simpa using tail
    have hs' : ws.toFinset = {a} := by simpa using hs
    have hzg : z = M60 := Finset.singleton_injective tail'
    subst hzg
    unfold uopP at hz; split at hz
    · rename_i hnt
      simp only [Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = NGOAL := hNGOAL_inv a hz.1.symm
      subst hae
      have := singleton_list hn hs'; subst this; simp [reach1, orB_eq, hnt]
    · simp at hz


def consistent (w : ℕ) : Prop :=
  (∀ r1 r2, r1 < P → r2 < P → rows2P.getD r1 ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD r2 ((0 : Fin 5), (0 : Fin 5)) → w.testBit r1 = w.testBit r2) ∧
  (∀ r1 r2, r1 < P → r2 < P → rows2P.getD (P + r1) ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD (P + r2) ((0 : Fin 5), (0 : Fin 5)) → w.testBit (P + r1) = w.testBit (P + r2))

lemma consistent_bopP {a b z : ℕ} (ha : consistent a) (hb : consistent b) (hz : z ∈ bopP a b) : consistent z := by
  simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl
  · exact ⟨fun r1 r2 h1 h2 heq => by simp [ha.1 r1 r2 h1 h2 heq, hb.1 r1 r2 h1 h2 heq],
           fun r1 r2 h1 h2 heq => by simp [ha.2 r1 r2 h1 h2 heq, hb.2 r1 r2 h1 h2 heq]⟩
  · exact ⟨fun r1 r2 h1 h2 heq => by simp [ha.1 r1 r2 h1 h2 heq, hb.1 r1 r2 h1 h2 heq],
           fun r1 r2 h1 h2 heq => by simp [ha.2 r1 r2 h1 h2 heq, hb.2 r1 r2 h1 h2 heq]⟩

lemma consistent_uopP {a z : ℕ} (ha : consistent a) (hz : z ∈ uopP a) : consistent z := by
  unfold uopP at hz; split at hz
  · simp only [Finset.mem_filter, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl, _⟩
    exact ⟨fun r1 r2 h1 h2 heq => by
             have hr1 : r1 < 2 * P := by omega
             have hr2 : r2 < 2 * P := by omega
             simp [Nat.testBit_xor, testBit_M2, hr1, hr2, ha.1 r1 r2 h1 h2 heq],
           fun r1 r2 h1 h2 heq => by
             have hr1 : P + r1 < 2 * P := by omega
             have hr2 : P + r2 < 2 * P := by omega
             simp [Nat.testBit_xor, testBit_M2, hr1, hr2, ha.2 r1 r2 h1 h2 heq]⟩
  · simp at hz

lemma exists_testBit_of_ne_zero {x : ℕ} (hx : x ≠ 0) : ∃ r, x.testBit r = true := by
  by_contra h
  apply hx; apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.zero_testBit]
  cases hr : x.testBit r
  · rfl
  · exact absurd ⟨r, hr⟩ h

lemma testBit_two_mul_add (n : ℕ) (b : Bool) (i : ℕ) :
    (2 * n + b.toNat).testBit i = match i with | 0 => b | i + 1 => n.testBit i := by
  cases i with
  | zero => simp only [Nat.testBit_zero]; cases b <;> simp
  | succ i =>
    rw [Nat.testBit_add_one]; congr 1; cases b
    · simp
    · simp; omega

lemma land_maskOf_ne_zero : ∀ (ms : List ℕ) (u1 u2 : ℕ),
    Nat.land (maskOf ms u1) (maskOf ms u2) ≠ 0 →
    ∃ m ∈ ms, Nat.land u1 m ≠ 0 ∧ Nat.land u2 m ≠ 0 := by
  intro ms; induction ms with
  | nil => intro u1 u2 h; simp [maskOf] at h
  | cons m rest ih =>
    intro u1 u2 h
    obtain ⟨r, hr⟩ := exists_testBit_of_ne_zero h
    rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hr
    have hm1 : maskOf (m :: rest) u1 = 2 * maskOf rest u1 + (!(Nat.beq (Nat.land u1 m) 0)).toNat := by
      change Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.mul 2 (maskOf rest u1)) 1) (Nat.mul 2 (maskOf rest u1)) (Nat.beq (Nat.land u1 m) 0) = _
      cases Nat.beq (Nat.land u1 m) 0 <;> rfl
    have hm2 : maskOf (m :: rest) u2 = 2 * maskOf rest u2 + (!(Nat.beq (Nat.land u2 m) 0)).toNat := by
      change Bool.rec (motive := fun _ => ℕ) (Nat.add (Nat.mul 2 (maskOf rest u2)) 1) (Nat.mul 2 (maskOf rest u2)) (Nat.beq (Nat.land u2 m) 0) = _
      cases Nat.beq (Nat.land u2 m) 0 <;> rfl
    rw [hm1, hm2, testBit_two_mul_add, testBit_two_mul_add] at hr
    cases r with
    | zero =>
      simp only [Bool.not_eq_true'] at hr
      refine ⟨m, by simp, ?_, ?_⟩
      · intro h0; rw [land_eq] at h0; simp [h0] at hr
      · intro h0; rw [land_eq] at h0; simp [h0] at hr
    | succ r =>
      dsimp only at hr
      have hne : Nat.land (maskOf rest u1) (maskOf rest u2) ≠ 0 := by
        intro h0
        have := congrArg (fun x => x.testBit r) h0
        rw [land_eq, Nat.testBit_land, hr.1, hr.2] at this
        simp at this
      obtain ⟨m', hm', hu1, hu2⟩ := ih u1 u2 hne
      exact ⟨m', by simp [hm'], hu1, hu2⟩

lemma lcaConflict_true {tm fm : ℕ} : ∀ (acc : List (ℕ × ℕ)),
    lcaConflict tm fm acc = true →
    ∃ p ∈ acc, Nat.land tm p.1 ≠ 0 ∧ Nat.land fm p.2 ≠ 0 := by
  intro acc; induction acc with
  | nil => intro h; simp [lcaConflict] at h
  | cons p rest ih =>
    intro h
    change Bool.rec (Bool.rec true (lcaConflict tm fm rest) (Nat.beq (Nat.land fm p.2) 0))
      (lcaConflict tm fm rest) (Nat.beq (Nat.land tm p.1) 0) = true at h
    rw [brec, brec] at h
    by_cases h1 : Nat.beq (Nat.land tm p.1) 0 = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨q, hq, hq1, hq2⟩ := ih h
      exact ⟨q, by simp [hq], hq1, hq2⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h2 : Nat.beq (Nat.land fm p.2) 0 = true
      · simp only [h2, ↓reduceIte] at h
        obtain ⟨q, hq, hq1, hq2⟩ := ih h
        exact ⟨q, by simp [hq], hq1, hq2⟩
      · refine ⟨p, by simp, ?_, ?_⟩
        · intro h0; exact h1 (Nat.beq_eq.mpr h0)
        · intro h0; exact h2 (Nat.beq_eq.mpr h0)

lemma okLcaCheck_sound (U : ℕ) : ∀ (l : List ℕ) (seen : Finset ℕ) (acc : List (ℕ × ℕ)),
    l.Nodup → Disjoint l.toFinset seen →
    (∀ p ∈ acc, ∃ w ∈ seen, p.1 = maskOf T_MASKS (Nat.land (nsep0 w) U) ∧ p.2 = maskOf F_MASKS (Nat.land (nsep0 w) U)) →
    okLcaCheck U (l.map nsep0) acc = false →
    ∃ w1 ∈ l.toFinset ∪ seen, ∃ w2 ∈ l.toFinset ∪ seen, w1 ≠ w2 ∧
      Nat.land (maskOf T_MASKS (Nat.land (nsep0 w1) U)) (maskOf T_MASKS (Nat.land (nsep0 w2) U)) ≠ 0 ∧
      Nat.land (maskOf F_MASKS (Nat.land (nsep0 w1) U)) (maskOf F_MASKS (Nat.land (nsep0 w2) U)) ≠ 0 := by
  intro l; induction l with
  | nil => intro _ _ _ _ _ h; simp [okLcaCheck] at h
  | cons w rest ih =>
    intro seen acc hnd hdisj hacc h
    obtain ⟨hw_nr, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hw_ns : w ∉ seen := Finset.disjoint_left.mp hdisj (by simp)
    have hdisj' : Disjoint rest.toFinset (insert w seen) := by
      rw [Finset.disjoint_right]; intro x hx hx'
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hw_nr (List.mem_toFinset.mp hx')
      · exact Finset.disjoint_right.mp hdisj hxs (by simp [List.mem_toFinset.mp hx'])
    have hunion : rest.toFinset ∪ insert w seen = (w :: rest).toFinset ∪ seen := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    change frc (Nat.land (nsep0 w) U) (fun u =>
      Bool.rec
        (frc (maskOf T_MASKS u) (fun tm =>
        frc (maskOf F_MASKS u) (fun fm =>
          Bool.rec (okLcaCheck U (rest.map nsep0) ((tm, fm) :: acc)) false (lcaConflict tm fm acc))))
        (okLcaCheck U (rest.map nsep0) acc)
        (Nat.beq u 0)) = false at h
    simp only [frc_eq, brec] at h
    by_cases hu0 : Nat.beq (Nat.land (nsep0 w) U) 0 = true
    · simp only [hu0, ↓reduceIte] at h
      obtain ⟨w1, hw1, w2, hw2, hne, h1, h2⟩ := ih (insert w seen) acc hrest_nd hdisj'
        (fun p hp => let ⟨x, hx, he⟩ := hacc p hp; ⟨x, Finset.mem_insert_of_mem hx, he⟩) h
      exact ⟨w1, hunion ▸ hw1, w2, hunion ▸ hw2, hne, h1, h2⟩
    · simp only [hu0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hconf : lcaConflict (maskOf T_MASKS (Nat.land (nsep0 w) U)) (maskOf F_MASKS (Nat.land (nsep0 w) U)) acc = true
      · obtain ⟨p, hp, hp1, hp2⟩ := lcaConflict_true acc hconf
        obtain ⟨w2, hw2, he1, he2⟩ := hacc p hp
        rw [he1] at hp1; rw [he2] at hp2
        exact ⟨w, by simp, w2, Finset.mem_union_right _ hw2, fun he => hw_ns (he ▸ hw2), hp1, hp2⟩
      · simp only [hconf, Bool.false_eq_true, ↓reduceIte] at h
        have hacc' : ∀ p ∈ (maskOf T_MASKS (Nat.land (nsep0 w) U), maskOf F_MASKS (Nat.land (nsep0 w) U)) :: acc,
            ∃ x ∈ insert w seen, p.1 = maskOf T_MASKS (Nat.land (nsep0 x) U) ∧ p.2 = maskOf F_MASKS (Nat.land (nsep0 x) U) := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨w, Finset.mem_insert_self _ _, rfl, rfl⟩
          · obtain ⟨x, hx, he⟩ := hacc p hp'; exact ⟨x, Finset.mem_insert_of_mem hx, he⟩
        obtain ⟨w1, hw1, w2, hw2, hne, h1, h2⟩ := ih (insert w seen) _ hrest_nd hdisj' hacc' h
        exact ⟨w1, hunion ▸ hw1, w2, hunion ▸ hw2, hne, h1, h2⟩

lemma lca_no_conflict : ∀ k (s : Finset ℕ),
    live bopP uopP M60 k s → s.card = k + 1 → (∀ w ∈ s, consistent w) →
    ∀ w1 ∈ s, ∀ w2 ∈ s, w1 ≠ w2 →
    ∀ r1 r2 r3 r4, r1 < P → r2 < P → r3 < P → r4 < P →
      rows2P.getD r1 ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD r2 ((0 : Fin 5), (0 : Fin 5)) →
      rows2P.getD (P + r3) ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD (P + r4) ((0 : Fin 5), (0 : Fin 5)) →
      (nsep0 w1).testBit r1 = true → (∀ u ∈ s, u ≠ w1 → (nsep0 u).testBit r1 = false) →
      (nsep0 w2).testBit r2 = true → (∀ u ∈ s, u ≠ w2 → (nsep0 u).testBit r2 = false) →
      (nsep0 w1).testBit r3 = true → (∀ u ∈ s, u ≠ w1 → (nsep0 u).testBit r3 = false) →
      (nsep0 w2).testBit r4 = true → (∀ u ∈ s, u ≠ w2 → (nsep0 u).testBit r4 = false) →
      False := by
  intro k; induction k with
  | zero =>
    intro s h _ _ w1 hw1 w2 hw2 hne
    change s = {M60} at h; subst h
    simp only [Finset.mem_singleton] at hw1 hw2
    exact False.elim (hne (hw1.trans hw2.symm))
  | succ k ih =>
    intro s h hcard hcons w1 hw1 w2 hw2 hne r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34
      h1u h1o h2u h2o h3u h3o h4u h4o
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, _, z, _, hout, rest, hs, tail⟩
    · have := live_card skip; omega
    · subst hs
      have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht_le := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht_le
      have ha_nr : a ∉ rest := by
        intro hm; rw [Finset.insert_comm, Finset.insert_eq_of_mem hm] at hcard
        have := Finset.card_insert_le b rest; omega
      have hb_nr : b ∉ rest := by
        intro hm; rw [Finset.insert_eq_of_mem hm] at hcard
        have := Finset.card_insert_le a rest; omega
      have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
      have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      have hcons' : ∀ w ∈ insert z rest, consistent w := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwr
        · exact consistent_bopP (hcons a ha) (hcons b hb) hz
        · exact hcons w (by simp [hwr])
      have hz_cov : ∀ r < P, (∀ u ∈ rest, (nsep0 u).testBit r = false) → (nsep0 z).testBit r = true := by
        intro r hr hrest0
        have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
        obtain ⟨w, hw, hd⟩ := live_tight (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) hgd (bopP_mon r) tail ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hwr
        · rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
        · have h0 := hrest0 w hwr; rw [testBit_nsep0] at h0; simp [hr, hd.1, hd.2] at h0
      have hz_no : ∀ r < P, (nsep0 a).testBit r = false → (nsep0 b).testBit r = false → (nsep0 z).testBit r = false := by
        intro r hr ha0 hb0
        cases hzb : (nsep0 z).testBit r
        · rfl
        · exfalso; rw [testBit_nsep0] at hzb; simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hzb
          rcases bopP_mon r a b z hz hzb with h1 | h2
          · rw [testBit_nsep0] at ha0; simp [hr, h1.1, h1.2] at ha0
          · rw [testBit_nsep0] at hb0; simp [hr, h2.1, h2.2] at hb0
      have pair_ab : ∀ x y, x ∈ insert a (insert b rest) → y ∈ insert a (insert b rest) →
          ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
          ∀ q1 q2 q3 q4, q1 < P → q2 < P → q3 < P → q4 < P →
            rows2P.getD q1 ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD q2 ((0 : Fin 5), (0 : Fin 5)) →
            rows2P.getD (P + q3) ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD (P + q4) ((0 : Fin 5), (0 : Fin 5)) →
            (nsep0 x).testBit q1 = true → (∀ u ∈ insert a (insert b rest), u ≠ x → (nsep0 u).testBit q1 = false) →
            (nsep0 y).testBit q2 = true → (∀ u ∈ insert a (insert b rest), u ≠ y → (nsep0 u).testBit q2 = false) →
            (nsep0 x).testBit q3 = true → (∀ u ∈ insert a (insert b rest), u ≠ x → (nsep0 u).testBit q3 = false) →
            (nsep0 y).testBit q4 = true → (∀ u ∈ insert a (insert b rest), u ≠ y → (nsep0 u).testBit q4 = false) →
            False := by
        intro x y hx hy hxy q1 q2 q3 q4 hq1 hq2 hq3 hq4 hqt hqf hx1 hx1o hy2 hy2o hx3 hx3o hy4 hy4o
        have hxne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
        have hzxy : z ∈ bopP x y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hz; exact bopP_comm y x ▸ hz
        have hnrx : ∀ u ∈ rest, u ≠ x := by rintro u hu rfl; rcases hxy with ⟨rfl, _⟩ | ⟨rfl, _⟩; exact ha_nr hu; exact hb_nr hu
        have hnry : ∀ u ∈ rest, u ≠ y := by rintro u hu rfl; rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hb_nr hu; exact ha_nr hu
        have hz2 : (nsep0 z).testBit q2 = true := hz_cov q2 hq2 (fun u hu => hy2o u (by simp [hu]) (hnry u hu))
        have hz4 : (nsep0 z).testBit q4 = true := hz_cov q4 hq4 (fun u hu => hy4o u (by simp [hu]) (hnry u hu))
        rw [testBit_nsep0] at hx1 hx3 hz2 hz4
        simp only [hq1, hq2, hq3, hq4, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hx1 hx3 hz2 hz4
        simp only [bopP, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hzxy
        rcases hzxy.1 with rfl | rfl
        · have hzt := hz4.1; rw [Nat.testBit_land, Bool.and_eq_true] at hzt
          have hxf : x.testBit (P + q4) = false := ((hcons x hx).2 q3 q4 hq3 hq4 hqf) ▸ hx3.2
          have hx_sep4 : (nsep0 x).testBit q4 = true := by rw [testBit_nsep0]; simp [hq4, hzt.1, hxf]
          have := hy4o x hx hxne; rw [hx_sep4] at this; exact Bool.noConfusion this
        · have hzf := hz2.2; rw [Nat.testBit_lor, Bool.or_eq_false_iff] at hzf
          have hxt : x.testBit q2 = true := ((hcons x hx).1 q1 q2 hq1 hq2 hqt) ▸ hx1.1
          have hx_sep2 : (nsep0 x).testBit q2 = true := by rw [testBit_nsep0]; simp [hq2, hxt, hzf.1]
          have := hy2o x hx hxne; rw [hx_sep2] at this; exact Bool.noConfusion this
      have one_ab : ∀ x y, (x = a ∨ x = b) → y ∈ rest →
          ∀ q1 q2 q3 q4, q1 < P → q2 < P → q3 < P → q4 < P →
            rows2P.getD q1 ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD q2 ((0 : Fin 5), (0 : Fin 5)) →
            rows2P.getD (P + q3) ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD (P + q4) ((0 : Fin 5), (0 : Fin 5)) →
            (nsep0 x).testBit q1 = true → (∀ u ∈ insert a (insert b rest), u ≠ x → (nsep0 u).testBit q1 = false) →
            (nsep0 y).testBit q2 = true → (∀ u ∈ insert a (insert b rest), u ≠ y → (nsep0 u).testBit q2 = false) →
            (nsep0 x).testBit q3 = true → (∀ u ∈ insert a (insert b rest), u ≠ x → (nsep0 u).testBit q3 = false) →
            (nsep0 y).testBit q4 = true → (∀ u ∈ insert a (insert b rest), u ≠ y → (nsep0 u).testBit q4 = false) →
            False := by
        intro x y hx hy q1 q2 q3 q4 hq1 hq2 hq3 hq4 hqt hqf _ hx1o hy2 hy2o _ hx3o hy4 hy4o
        have hnrx : ∀ u ∈ rest, u ≠ x := by rintro u hu rfl; rcases hx with rfl | rfl; exact ha_nr hu; exact hb_nr hu
        have hya : a ≠ y := fun h => ha_nr (h ▸ hy)
        have hyb : b ≠ y := fun h => hb_nr (h ▸ hy)
        have hzy : z ≠ y := fun h => hzr (h ▸ hy)
        have hz1 : (nsep0 z).testBit q1 = true := hz_cov q1 hq1 (fun u hu => hx1o u (by simp [hu]) (hnrx u hu))
        have hz3 : (nsep0 z).testBit q3 = true := hz_cov q3 hq3 (fun u hu => hx3o u (by simp [hu]) (hnrx u hu))
        have hz2 : (nsep0 z).testBit q2 = false := hz_no q2 hq2 (hy2o a ha hya) (hy2o b hb hyb)
        have hz4 : (nsep0 z).testBit q4 = false := hz_no q4 hq4 (hy4o a ha hya) (hy4o b hb hyb)
        exact ih (insert z rest) tail ht_eq hcons' z (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) hzy
          q1 q2 q3 q4 hq1 hq2 hq3 hq4 hqt hqf hz1
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx1o u (by simp [hur]) (hnrx u hur))
          hy2
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz2; exact hy2o u (by simp [hur]) hun)
          hz3
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx3o u (by simp [hur]) (hnrx u hur))
          hy4
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz4; exact hy4o u (by simp [hur]) hun)
      simp only [Finset.mem_insert] at hw1 hw2
      rcases hw1 with hw1a | hw1b | hw1r <;> rcases hw2 with hw2a | hw2b | hw2r
      · exact hne (hw1a.trans hw2a.symm)
      · exact pair_ab w1 w2 (hw1a ▸ ha) (hw2b ▸ hb) (Or.inl ⟨hw1a, hw2b⟩) r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u h1o h2u h2o h3u h3o h4u h4o
      · exact one_ab w1 w2 (Or.inl hw1a) hw2r r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u h1o h2u h2o h3u h3o h4u h4o
      · exact pair_ab w1 w2 (hw1b ▸ hb) (hw2a ▸ ha) (Or.inr ⟨hw1b, hw2a⟩) r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u h1o h2u h2o h3u h3o h4u h4o
      · exact hne (hw1b.trans hw2b.symm)
      · exact one_ab w1 w2 (Or.inr hw1b) hw2r r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u h1o h2u h2o h3u h3o h4u h4o
      · exact one_ab w2 w1 (Or.inl hw2a) hw1r r2 r1 r4 r3 hr2 hr1 hr4 hr3 ht12.symm hf34.symm h2u h2o h1u h1o h4u h4o h3u h3o
      · exact one_ab w2 w1 (Or.inr hw2b) hw1r r2 r1 r4 r3 hr2 hr1 hr4 hr3 ht12.symm hf34.symm h2u h2o h1u h1o h4u h4o h3u h3o
      · have h1a : a ≠ w1 := fun h => ha_nr (h ▸ hw1r)
        have h1b : b ≠ w1 := fun h => hb_nr (h ▸ hw1r)
        have h2a : a ≠ w2 := fun h => ha_nr (h ▸ hw2r)
        have h2b : b ≠ w2 := fun h => hb_nr (h ▸ hw2r)
        exact ih (insert z rest) tail ht_eq hcons' w1 (Finset.mem_insert_of_mem hw1r) w2 (Finset.mem_insert_of_mem hw2r) hne
          r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no r1 hr1 (h1o a ha h1a) (h1o b hb h1b); exact h1o u (by simp [hur]) hun)
          h2u
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no r2 hr2 (h2o a ha h2a) (h2o b hb h2b); exact h2o u (by simp [hur]) hun)
          h3u
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no r3 hr3 (h3o a ha h1a) (h3o b hb h1b); exact h3o u (by simp [hur]) hun)
          h4u
          (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no r4 hr4 (h4o a ha h2a) (h4o b hb h2b); exact h4o u (by simp [hur]) hun)
    · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      have ht_le := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht_le
      have := Finset.card_insert_le a rest; rw [hs] at hcard; omega

lemma hT_masks_same {m : ℕ} (hm : m ∈ T_MASKS) {r1 r2 : ℕ} (h1 : r1 < P) (h2 : r2 < P)
    (hb1 : m.testBit r1 = true) (hb2 : m.testBit r2 = true) :
    rows2P.getD r1 ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD r2 ((0 : Fin 5), (0 : Fin 5)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hT_masks_eq ▸ hm)
  have hall := List.all_eq_true.mp hT_spec p hp
  have h1' := List.all_eq_true.mp hall r1 (List.mem_range.mpr h1)
  have h2' := List.all_eq_true.mp hall r2 (List.mem_range.mpr h2)
  simp only [hb1, hb2, Bool.not_true, Bool.false_or, beq_iff_eq] at h1' h2'
  exact h1'.trans h2'.symm

lemma hF_masks_same {m : ℕ} (hm : m ∈ F_MASKS) {r1 r2 : ℕ} (h1 : r1 < P) (h2 : r2 < P)
    (hb1 : m.testBit r1 = true) (hb2 : m.testBit r2 = true) :
    rows2P.getD (P + r1) ((0 : Fin 5), (0 : Fin 5)) = rows2P.getD (P + r2) ((0 : Fin 5), (0 : Fin 5)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hF_masks_eq ▸ hm)
  have hall := List.all_eq_true.mp hF_spec p hp
  have h1' := List.all_eq_true.mp hall r1 (List.mem_range.mpr h1)
  have h2' := List.all_eq_true.mp hall r2 (List.mem_range.mpr h2)
  simp only [hb1, hb2, Bool.not_true, Bool.false_or, beq_iff_eq] at h1' h2'
  exact h1'.trans h2'.symm

lemma okLcaGo_sound {k : ℕ} {s : Finset ℕ} (hlive : live bopP uopP M60 k s) (hcard : s.card = k + 1)
    (hcons : ∀ w ∈ s, consistent w) :
    ∀ (ws seen : List ℕ) (z1 z2 : ℕ),
      (ws ++ seen).Nodup → (ws ++ seen).toFinset = s →
      (∀ r, z1.testBit r = true ↔ ∃ w ∈ seen, (nsep0 w).testBit r = true) →
      (∀ r, (∃ w1 ∈ seen, ∃ w2 ∈ seen, w1 ≠ w2 ∧ (nsep0 w1).testBit r = true ∧ (nsep0 w2).testBit r = true) → z2.testBit r = true) →
      okLcaGo ws z1 z2 (seen.map nsep0) = true := by
  intro ws; induction ws with
  | nil =>
    intro seen z1 z2 hnd hfs hz1 hz2
    simp only [List.nil_append] at hnd hfs
    change frc (Nat.land z1 (Nat.xor M60 z2)) (fun U => Bool.rec (okLcaCheck U (seen.map nsep0) []) true (Nat.beq U 0)) = true
    simp only [frc_eq, brec]
    by_cases hU0 : Nat.beq (Nat.land z1 (Nat.xor M60 z2)) 0 = true
    · simp only [hU0, ↓reduceIte]
    · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
      cases hchk : okLcaCheck (Nat.land z1 (Nat.xor M60 z2)) (seen.map nsep0) []
      · exfalso
        let U := Nat.land z1 (Nat.xor M60 z2)
        obtain ⟨w1, hw1, w2, hw2, hne, htm, hfm⟩ := okLcaCheck_sound U seen ∅ [] hnd (Finset.disjoint_empty_right _) (by simp) hchk
        simp only [Finset.union_empty, hfs] at hw1 hw2
        obtain ⟨mt, hmt, ht1, ht2⟩ := land_maskOf_ne_zero T_MASKS _ _ htm
        obtain ⟨mf, hmf, hf1, hf2⟩ := land_maskOf_ne_zero F_MASKS _ _ hfm
        obtain ⟨r1, hbr1⟩ := exists_testBit_of_ne_zero ht1
        obtain ⟨r2, hbr2⟩ := exists_testBit_of_ne_zero ht2
        obtain ⟨r3, hbr3⟩ := exists_testBit_of_ne_zero hf1
        obtain ⟨r4, hbr4⟩ := exists_testBit_of_ne_zero hf2
        simp only [land_eq, Nat.testBit_land, Bool.and_eq_true] at hbr1 hbr2 hbr3 hbr4
        have hU_info : ∀ {r w}, U.testBit r = true → w ∈ s → (nsep0 w).testBit r = true →
            r < P ∧ ∀ u ∈ s, u ≠ w → (nsep0 u).testBit r = false := by
          intro r w hUr hws hwr
          have hUr' : z1.testBit r = true ∧ M60.testBit r ≠ z2.testBit r := by
            simp only [U, land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, Bool.and_eq_true, bne_iff_ne] at hUr
            exact hUr
          have hlt : r < P := by
            rw [testBit_nsep0] at hwr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwr; exact hwr.1
          have hz2f : z2.testBit r = false := by
            have hm1 : M60.testBit r = true := by rw [testBit_M60]; simp [hlt]
            cases hz2b : z2.testBit r
            · rfl
            · exact absurd (hm1.trans hz2b.symm) hUr'.2
          refine ⟨hlt, fun u hu hun => ?_⟩
          cases hub : (nsep0 u).testBit r
          · rfl
          · exfalso
            have hz2t := hz2 r ⟨u, List.mem_toFinset.mp (hfs.symm ▸ hu), w, List.mem_toFinset.mp (hfs.symm ▸ hws), hun, hub, hwr⟩
            rw [hz2t] at hz2f; exact Bool.noConfusion hz2f
        obtain ⟨hr1, h1o⟩ := hU_info hbr1.1.2 hw1 hbr1.1.1
        obtain ⟨hr2, h2o⟩ := hU_info hbr2.1.2 hw2 hbr2.1.1
        obtain ⟨hr3, h3o⟩ := hU_info hbr3.1.2 hw1 hbr3.1.1
        obtain ⟨hr4, h4o⟩ := hU_info hbr4.1.2 hw2 hbr4.1.1
        exact lca_no_conflict k s hlive hcard hcons w1 hw1 w2 hw2 hne r1 r2 r3 r4 hr1 hr2 hr3 hr4
          (hT_masks_same hmt hr1 hr2 hbr1.2 hbr2.2) (hF_masks_same hmf hr3 hr4 hbr3.2 hbr4.2)
          hbr1.1.1 h1o hbr2.1.1 h2o hbr3.1.1 h3o hbr4.1.1 h4o
      · rfl
  | cons w rest ih =>
    intro seen z1 z2 hnd hfs hz1 hz2
    change frc (nsep0 w) (fun sw => frc (Nat.lor z2 (Nat.land z1 sw)) (fun z2' =>
      frc (Nat.lor z1 sw) (fun z1' => okLcaGo rest z1' z2' (sw :: seen.map nsep0)))) = true
    simp only [frc_eq]
    have hperm : (rest ++ (w :: seen)).Perm (w :: rest ++ seen) := List.perm_middle
    have hnd' : (rest ++ (w :: seen)).Nodup := hperm.nodup_iff.mpr hnd
    have hfs' : (rest ++ (w :: seen)).toFinset = s := by rw [← hfs]; ext x; simp
    have hz1' : ∀ r, (Nat.lor z1 (nsep0 w)).testBit r = true ↔ ∃ u ∈ w :: seen, (nsep0 u).testBit r = true := by
      intro r; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true, hz1]
      constructor
      · rintro (⟨u, hu, h⟩ | h)
        · exact ⟨u, List.mem_cons_of_mem _ hu, h⟩
        · exact ⟨w, by simp, h⟩
      · rintro ⟨u, hu, h⟩
        rcases List.mem_cons.mp hu with rfl | hus
        · exact Or.inr h
        · exact Or.inl ⟨u, hus, h⟩
    have hz2' : ∀ r, (∃ w1 ∈ w :: seen, ∃ w2 ∈ w :: seen, w1 ≠ w2 ∧ (nsep0 w1).testBit r = true ∧ (nsep0 w2).testBit r = true) →
        (Nat.lor z2 (Nat.land z1 (nsep0 w))).testBit r = true := by
      rintro r ⟨w1, hw1, w2, hw2, hne, h1, h2⟩
      rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
      rcases List.mem_cons.mp hw1 with rfl | hw1s <;> rcases List.mem_cons.mp hw2 with rfl | hw2s
      · exact absurd rfl hne
      · exact Or.inr ⟨(hz1 r).mpr ⟨w2, hw2s, h2⟩, h1⟩
      · exact Or.inr ⟨(hz1 r).mpr ⟨w1, hw1s, h1⟩, h2⟩
      · exact Or.inl (hz2 r ⟨w1, hw1s, w2, hw2s, hne, h1, h2⟩)
    exact ih (w :: seen) (Nat.lor z1 (nsep0 w)) (Nat.lor z2 (Nat.land z1 (nsep0 w))) hnd' hfs' hz1' hz2'

lemma okLca_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ w ∈ ws, consistent w)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k + 1) : okLca ws = true := by
  exact okLcaGo_sound h (by rw [List.toFinset_card_of_nodup hn, hc])
    (fun w hw => hcons w (List.mem_toFinset.mp hw)) ws [] 0 0
    (by simpa using hn) (by simp) (by simp) (by simp)

lemma split_two {ws : List ℕ} {a b : ℕ} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

lemma isFresh_true {w : ℕ} {ws : List ℕ} (h0 : w ≠ 0) (h1 : w ≠ M2) (hm : w ∉ ws) :
    isFresh w ws = true := by
  unfold isFresh; simp only [brec, memN_eq]
  have hb0 : Nat.beq w 0 = false := by
    cases h : Nat.beq w 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq w M2 = false := by
    cases h : Nat.beq w M2
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]

lemma ncuts_ins (d : Bool) (w : ℕ) (l : List ℕ) : ncuts d (ins w l) = nsep d w ||| ncuts d l := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_lor, testBit_ncuts]
  cases h : (nsep d w).testBit r
  · simp only [Bool.false_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]
  · simp only [Bool.true_or]; apply Bool.eq_iff_iff.mpr; simp [(ins_perm w l).mem_iff, h]


lemma mem_innerKids_app {d : Bool} {maxNext sz prev a b : ℕ} {ws pre : List ℕ} {preCut : ℕ} :
    ∀ (l1 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : ℕ × List ℕ),
      (c ∈ kidsBOne d maxNext sz prev ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz prev ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor preCut (Nat.lor accCut (ncuts d l1))) (ncuts d post))
            (rOf pre (l1.reverse ++ acc) post) (Nat.lor a b)) →
      c ∈ innerKids d maxNext sz prev ws a (nsep d a) pre preCut (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, innerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, innerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_outerKids_app {d : Bool} {maxNext sz prev a b : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (l1 post : List ℕ) (c : ℕ × List ℕ),
      (c ∈ kidsBOne d maxNext sz prev ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.land a b) ∨
       c ∈ kidsBOne d maxNext sz prev ws a b (nsep d a) (nsep d b)
            (Nat.lor (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
            (rOf (l0.reverse ++ acc) l1.reverse post) (Nat.lor a b)) →
      c ∈ outerKids d maxNext sz prev ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, outerKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_innerKids_app l1 [] 0 post c (by simpa [lor_eq, Nat.zero_or] using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, outerKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_uKids_app {d : Bool} {maxNext sz prev a : ℕ} {ws : List ℕ} :
    ∀ (l0 acc : List ℕ) (accCut : ℕ) (post : List ℕ) (c : ℕ × List ℕ),
      c ∈ kidsUOne d maxNext sz prev ws a (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d post))
            ((l0.reverse ++ acc).reverse ++ post) →
      c ∈ uKids d maxNext sz prev ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, uKids, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    exact Or.inl hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, uKids, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (nsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

theorem step_kidsL {k prev : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ w ∈ ws, consistent w)
    (h : liveCanon bopP uopP M60 (k + 2) prev ws.toFinset) (hng : ws ≠ [M60]) :
    ∃ p ∈ kidsL (k + 1) prev ws, p.2.Nodup ∧ (∀ w ∈ p.2, consistent w) ∧
      liveCanon bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
  have hlive := liveCanon_to_live h
  rcases h with done | ⟨a, ha, b, hb, hab, z, hz, hout, hord, rest, hs, tail⟩ |
      ⟨a, ha, z, hz, hout, hord, rest, hs, tail⟩
  · exact absurd (singleton_list hn done) hng
  · have hlive_t := liveCanon_to_live tail
    have hcard := live_card hlive; rw [List.toFinset_card_of_nodup hn] at hcard
    have htcard := live_card hlive_t
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hzp : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hzp.1 hzp.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have hcons_z : consistent z := consistent_bopP (hcons a (List.mem_toFinset.mp ha)) (hcons b (List.mem_toFinset.mp hb)) hz
    have go : ∀ {d : Bool} {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        okOrd2 prev a b z = true →
        (∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts d c = M60) →
        ∃ p ∈ outerKids d (k + 2) ws.length prev ws ws [] 0,
          p.2.Nodup ∧ (∀ w ∈ p.2, consistent w) ∧ liveCanon bopP uopP M60 (k + 1) p.1 p.2.toFinset := by
      intro d a b l0 l1 post hws hset hz' hord' hcut_c
      let r := l0 ++ (l1 ++ post)
      have hperm : ws.Perm (a :: b :: r) := by
        rw [hws]
        have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
        have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ (l1 ++ post))) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
        exact p1.trans (p2.cons a)
      have habr := hperm.nodup_iff.mp hn
      have hr_nd : r.Nodup := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2
      have ha_nr : a ∉ r := fun hm => (List.nodup_cons.mp habr).1 (List.mem_cons_of_mem _ hm)
      have hb_nr : b ∉ r := (List.nodup_cons.mp (List.nodup_cons.mp habr).2).1
      have hab' : a ≠ b := fun he => (List.nodup_cons.mp habr).1 (by simp [he])
      have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
        simp [r, ncuts_append, Nat.or_assoc]
      have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a ∧ v ≠ b := by
        intro v
        have hbase : ws.toFinset = insert a (insert b r.toFinset) := by ext x; simp [hperm.mem_iff]
        have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b rest) := by rw [← hbase, ← hset]
        simp only [Finset.mem_insert, List.mem_toFinset] at he
        constructor
        · intro hv
          have hne1 : v ≠ a := fun h => ha_nr (h ▸ hv)
          have hne2 : v ≠ b := fun h => hb_nr (h ▸ hv)
          rcases he.mp (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact ⟨hr, hne1, hne2⟩
        · rintro ⟨hv, hne1, hne2⟩
          rcases he.mpr (Or.inr (Or.inr hv)) with h1 | h2 | hr
          · exact absurd h1 hne1
          · exact absurd h2 hne2
          · exact hr
      have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
          ((kept = r ∧ ws.length - 1 ≤ k + 2) ∨
           (kept = ins a r ∧ ws.length ≤ k + 2) ∨
           (kept = ins b r ∧ ws.length ≤ k + 2) ∨
           (kept = ins a (ins b r) ∧ ws.length + 1 ≤ k + 2)) := by
        by_cases ha' : a ∈ rest <;> by_cases hb' : b ∈ rest
        · have hnd : (ins a (ins b r)).Nodup := ins_nodup (by simp [mem_ins, hab', ha_nr]) (ins_nodup hb_nr hr_nd)
          have hfs : (ins a (ins b r)).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 2 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length, ins_length]
          exact ⟨ins a (ins b r), hnd, hfs, Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))⟩
        · have hnd : (ins a r).Nodup := ins_nodup ha_nr hr_nd
          have hfs : (ins a r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins a r, hnd, hfs, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
        · have hnd : (ins b r).Nodup := ins_nodup hb_nr hr_nd
          have hfs : (ins b r).toFinset = rest := by
            ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
          exact ⟨ins b r, hnd, hfs, Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))⟩
        · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all,
            Or.inl ⟨rfl, by omega⟩⟩
      obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
      have hz_nk : z ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
      let c := ins z kept
      have hnc : c.Nodup := ins_nodup hz_nk hnk
      have hfc : c.toFinset = insert z rest := by rw [ins_toFinset, hfk]
      have hcons_c : ∀ w ∈ c, consistent w := by
        intro w hw
        have hwm : w ∈ insert z rest := hfc ▸ List.mem_toFinset.mpr hw
        rcases Finset.mem_insert.mp hwm with rfl | hwr
        · exact hcons_z
        · exact hcons w (List.mem_toFinset.mp (hset.symm ▸ by simp [hwr]))
      have hcanon_c : liveCanon bopP uopP M60 (k + 1) z c.toFinset := hfc ▸ tail
      have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := liveCanon_to_live hcanon_c
      have hcut : ncuts d c = M60 := hcut_c c hnc hfc
      have hmem_chk : ∀ chkT chkS : Bool,
          (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
          (z, c) ∈ keepChkP z chkT chkS c := by
        intro chkT chkS hT hS; unfold keepChkP keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
        · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
      have hbin : (z, c) ∈ kidsBOne d (k + 2) ws.length prev ws a b (nsep d a) (nsep d b) (ncuts d r) r z := by
        unfold kidsBOne
        simp only [hord', hfr, Bool.true_and, ↓reduceIte, List.mem_append]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep d z ||| ncuts d r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep d z) (ncuts d r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk false (d && Nat.beq ws.length (k + 2)) (by simp) (fun h => by
            have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
            simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d a = M60 := by
            have hc' : nsep d z ||| (nsep d a ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · have hq : (nsep d z ||| ncuts d r) ||| nsep d b = M60 := by
            have hc' : nsep d z ||| (nsep d b ||| ncuts d r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep d z).testBit i <;> cases (ncuts d r).testBit i <;> cases (nsep d b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep d z) (ncuts d r)) (nsep d b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq ws.length (k + 2)) (d && Nat.beq (Nat.succ ws.length) (k + 2))
            (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, ↓reduceIte]
          exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 2)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
            (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
            (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      have hmem : (z, c) ∈ outerKids d (k + 2) ws.length prev ws ws [] 0 := by
        have htmp : (z, c) ∈ outerKids d (k + 2) ws.length prev ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app l0 [] 0 l1 post (z, c)
          have hrEq : rOf (l0.reverse ++ []) l1.reverse post = r := by simp [rOf, r]
          rw [hrEq, hbase_cut, land_eq, lor_eq]
          have hzop := (Finset.mem_filter.mp hz').1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
          rcases hzop with rfl | rfl
          · exact Or.inl hbin
          · exact Or.inr hbin
        rwa [← hws] at htmp
      exact ⟨(z, c), hmem, hnc, hcons_c, hcanon_c⟩
    have hord_ab : okOrd2 prev a b z = true := okOrd2_true hord
    have hord_ba : okOrd2 prev b a z = true := okOrd2_true (by rcases hord with h1 | h2 | h3 | h4; exact Or.inl h1; exact Or.inr (Or.inr (Or.inl h2)); exact Or.inr (Or.inl h3); exact Or.inr (Or.inr (Or.inr h4)))
    dsimp only [kidsL]; simp only [len_eq]
    split_ifs with htight hcut0
    · simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have hcut_child : ∀ (c : List ℕ), c.Nodup → c.toFinset = insert z rest → ncuts false c = M60 := by
        intro c hnc hfc
        have hlc : live bopP uopP M60 (k + 1) c.toFinset := hfc ▸ hlive_t
        rcases htight with hnt | hlen
        · exact ncuts0_of_live hnc hlc (Or.inl hnt)
        · have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.toFinset_card_of_nodup hn, hs]
            have h1 := Finset.card_insert_le a (insert b rest)
            have h2 := Finset.card_insert_le b rest; omega
          have hclen : c.length = k + 2 := by
            rw [← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hnc hlc (Or.inr hclen)
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · exact go hws hs hz hord_ab hcut_child
      · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hord_ba hcut_child
    · exfalso
      simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at htight
      have h0 := ncuts0_of_live hn hlive htight
      have hokl : (!(Nat.beq ws.length (Nat.succ (Nat.succ (k + 1)))) || okLca ws) = true := by
        cases hcap : Nat.beq ws.length (Nat.succ (Nat.succ (k + 1)))
        · simp
        · simp only [Bool.not_true, Bool.false_or]
          exact okLca_of_live hn hcons hlive (Nat.beq_eq.mp hcap)
      simp [h0, hokl] at hcut0
    · obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨p, hp, hnc, hcc, hlc⟩ := go hws hs hz hord_ab (fun _ _ hfc => ncuts1_of_live (hfc ▸ hlive_t))
        exact ⟨p, List.mem_append_left _ hp, hnc, hcc, hlc⟩
      · obtain ⟨p, hp, hnc, hcc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hord_ba (fun _ _ hfc => ncuts1_of_live (hfc ▸ hlive_t))
        exact ⟨p, List.mem_append_left _ hp, hnc, hcc, hlc⟩
  · have hlive_t := liveCanon_to_live tail
    have hnt : NT = true := by
      unfold uopP at hz; split at hz
      · assumption
      · simp at hz
    have hz_eq : z = M2 ^^^ a ∧ z ≠ 0 ∧ z ≠ M2 := by
      unfold uopP at hz; simp only [hnt, ↓reduceIte, Finset.mem_filter, Finset.mem_singleton] at hz; exact hz
    rcases hz_eq with ⟨rfl, hz0, hz1⟩
    have htcard := live_card hlive_t
    have hzr : M2 ^^^ a ∉ rest := fun hm => hout (by rw [hs]; exact Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hws_le : ws.length ≤ k + 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs]; have := Finset.card_insert_le a rest; omega
    have hfr : isFresh (M2 ^^^ a) ws = true := isFresh_true hz0 hz1 (fun hm => hout (List.mem_toFinset.mpr hm))
    have hord_u : okOrd1 prev a (M2 ^^^ a) = true := okOrd1_true hord
    have hcons_z : consistent (M2 ^^^ a) := consistent_uopP (hcons a (List.mem_toFinset.mp ha)) hz
    obtain ⟨l0, post, hws⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
    let r := l0 ++ post
    have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
    have har := hperm.nodup_iff.mp hn
    have ha_nr : a ∉ r := (List.nodup_cons.mp har).1
    have hr_nd : r.Nodup := (List.nodup_cons.mp har).2
    have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
    have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by simp [r, ncuts_append]
    have henne : ∀ v, v ∈ r ↔ v ∈ rest ∧ v ≠ a := by
      intro v
      have hbase : ws.toFinset = insert a r.toFinset := by ext x; simp [hperm.mem_iff]
      have he : (v ∈ insert a r.toFinset) ↔ v ∈ insert a rest := by rw [← hbase, ← hs]
      simp only [Finset.mem_insert, List.mem_toFinset] at he
      constructor
      · intro hv; have hne : v ≠ a := fun h => ha_nr (h ▸ hv)
        rcases he.mp (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact ⟨hr, hne⟩
      · rintro ⟨hv, hne⟩
        rcases he.mpr (Or.inr hv) with h1 | hr
        · exact absurd h1 hne
        · exact hr
    have hchoose : ∃ kept : List ℕ, kept.Nodup ∧ kept.toFinset = rest ∧
        (kept = r ∨ (ws.length + 1 ≤ k + 2 ∧ kept = ins a r)) := by
      by_cases ha' : a ∈ rest
      · have hnd := ins_nodup ha_nr hr_nd
        have hfs : (ins a r).toFinset = rest := by
          ext v; simp [ins_toFinset, henne]; by_cases h1 : v = a <;> simp_all
        have hrcard : rest.card = r.length + 1 := by rw [← hfs, List.toFinset_card_of_nodup hnd, ins_length]
        exact ⟨ins a r, hnd, hfs, Or.inr ⟨by omega, rfl⟩⟩
      · exact ⟨r, hr_nd, by ext v; simp [henne]; by_cases h1 : v = a <;> simp_all, Or.inl rfl⟩
    obtain ⟨kept, hnk, hfk, hform⟩ := hchoose
    have hz_nk : M2 ^^^ a ∉ kept := fun hm => hzr (hfk ▸ List.mem_toFinset.mpr hm)
    let c := ins (M2 ^^^ a) kept
    have hnc : c.Nodup := ins_nodup hz_nk hnk
    have hfc : c.toFinset = insert (M2 ^^^ a) rest := by rw [ins_toFinset, hfk]
    have hcons_c : ∀ w ∈ c, consistent w := by
      intro w hw
      have hwm : w ∈ insert (M2 ^^^ a) rest := hfc ▸ List.mem_toFinset.mpr hw
      rcases Finset.mem_insert.mp hwm with rfl | hwr
      · exact hcons_z
      · exact hcons w (List.mem_toFinset.mp (hs.symm ▸ by simp [hwr]))
    have hcanon_c : liveCanon bopP uopP M60 (k + 1) (M2 ^^^ a) c.toFinset := hfc ▸ tail
    have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := liveCanon_to_live hcanon_c
    have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
    have hmem_chk : ∀ chkT chkS : Bool,
        (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
        (M2 ^^^ a, c) ∈ keepChkP (M2 ^^^ a) chkT chkS c := by
      intro chkT chkS hT hS; unfold keepChkP keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
      · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
    have hun : (M2 ^^^ a, c) ∈ kidsUOne true (k + 2) ws.length prev ws a (ncuts true r) r := by
      unfold kidsUOne; rw [nneg, xor_eq]
      simp only [hord_u, hfr, Bool.true_and, ↓reduceIte, List.mem_append]
      rcases hform with rfl | ⟨hkeep, rfl⟩
      · have hq : nsep true (M2 ^^^ a) ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
        left
        have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep true (M2 ^^^ a)) (ncuts true r)) M60) = true := by
          simp [Nat.ble_eq, hws_le, hq]
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq ws.length (k + 2)) (true && Nat.beq (Nat.succ ws.length) (k + 2))
          (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
      · right
        have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hkeep
        simp only [hcond, ↓reduceIte]
        exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 2)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
          (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
          (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp [c, ins_length]; omega)
    have hmem_un : (M2 ^^^ a, c) ∈ uKids true (k + 2) ws.length prev ws ws [] 0 := by
      have htmp : (M2 ^^^ a, c) ∈ uKids true (k + 2) ws.length prev ws (l0 ++ (a :: post)) [] 0 := by
        apply mem_uKids_app l0 [] 0 post (M2 ^^^ a, c); rw [hbase_cut]; simpa [r] using hun
      rwa [← hws] at htmp
    dsimp only [kidsL]; simp only [len_eq, hnt, Bool.not_true, Bool.false_or]
    have hne_cap : Nat.beq ws.length (k + 3) = false := by
      cases hb : Nat.beq ws.length (k + 3)
      · rfl
      · have := Nat.beq_eq.mp hb; omega
    simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(M2 ^^^ a, c), List.mem_append_right _ hmem_un, hnc, hcons_c, hcanon_c⟩

theorem nopt_complete : ∀ k prev (ws : List ℕ), ws.Nodup → (∀ w ∈ ws, consistent w) →
    liveCanon bopP uopP M60 k prev ws.toFinset → nopt k prev ws = true := by
  intro k; induction k with
  | zero => intro _ ws hn _ h; simp [nopt, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun _ ws hn _ h => reach1_complete hn (liveCanon_to_live h)
    | succ k =>
      intro prev ws hn hcons h
      change stepF (k + 1) (nopt (k + 1)) prev ws = true
      rw [stepF_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨p, hp, hnc, hcc, hlc⟩ := step_kidsL hn hcons h hg
        exact ⟨p, hp, ih p.1 p.2 hnc hcc hlc⟩

end FastP


section CircP

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega


def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X2P : List (List Bool) := rows2P.map oneRow

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_lt2P {W : List (List Bool)} (hN : W.length = 2 * P) (i r : ℕ) (hr : 2 * P ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x &&& M2 = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_M2 {x : ℕ} (hx : ∀ r, 2 * P ≤ r → x.testBit r = false) : x ||| M2 = M2 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_M2]
  by_cases h : r < 2 * P <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
  (NT = false → g.op ≠ GateOp.not)

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < 2 * P → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (2 * P ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

def inAvail (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M2 ∨ x ∈ av

theorem gate_stepP {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = 2 * P) (av : Finset ℕ) (hinv : ∀ i, inAvail av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopP a b) ∨
        (∃ a ∈ av, z ∈ uopP a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen, hnt_g⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen hnt_g
  have hi := beh_lt2P hN
  have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
  have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_M2 (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_M2 (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = M2
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_M2 (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_M2 (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval],
          fun hr => by simp [hi i r hr, hi j r hr]⟩
    · have hnt_t : NT = true := by
        cases h : NT
        · exact absurd rfl (hnt_g h)
        · rfl
      refine ⟨M2 ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : M2 ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : M2 ^^^ beh W i = M2
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, by unfold uopP; simp only [hnt_t, ↓reduceIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildP (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build bopP uopP M60 gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)


lemma beh_X2P_consistent (i : ℕ) : consistent (beh X2P i) := by
  have hget : ∀ r, r < 2 * P → X2P.getD r [] = oneRow (rows2P.getD r ((0 : Fin 5), (0 : Fin 5))) := by
    intro r hr
    have hlt : r < rows2P.length := hrows2P_len.symm ▸ hr
    simp only [X2P, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  refine ⟨fun r1 r2 h1 h2 heq => ?_, fun r1 r2 h1 h2 heq => ?_⟩
  · rw [beh_testBit, beh_testBit, hget r1 (by omega), hget r2 (by omega), heq]
  · rw [beh_testBit, beh_testBit, hget (P + r1) (by omega), hget (P + r2) (by omega), heq]

def matA : Fin 5 → Fin 5 → Bool := fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706691 (5 * i.val + j.val)
def INP2P : List ℕ := [0x922a9240000000000000,0x3f004024000003f1c03007,0xfc02480000000fc0000c1f8,0x1256a03c00001c000003c0000,0x24a80fc00000e00030fc00000,0x3f000490000903f0000030e00,0x249000000003f0000c3000003f,0x4800150000fc00073000000fc0,0x900000003f000038c0c003f000,0xfc00000015492fc0000e3c0000]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (NT && !Nat.beq l.length (10 + 1)) l) M60 &&
    (if Nat.beq l.length (10 + 1) then okLca l else true) &&
    (if NT && Nat.beq l.length 10 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 10 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
lemma hINP2P_cov : (List.range 10).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hINP2P_sub : INP2P.all (fun w => (List.range 10).any (fun i => Nat.beq (beh X2P i) w)) = true := by decide +kernel
lemma hINP2P_cons : ∀ w ∈ INP2P, consistent w := by
  intro w hw
  have ha := List.all_eq_true.mp hINP2P_sub w hw
  obtain ⟨i, _, hi⟩ := List.any_eq_true.mp ha
  rw [← Nat.beq_eq.mp hi]
  exact beh_X2P_consistent i
lemma hGOAL_eq : enc (rows2P.map (fun p => matA p.1 p.2)) = M60 := by decide +kernel

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_seg0 : (ROOTS.take 5).all (fun l => !nopt 10 0 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_seg1 : ((ROOTS.drop 5).take 1).all (fun l => !nopt 10 0 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_seg2 : ((ROOTS.drop 6).take 10).all (fun l => !nopt 10 0 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_seg3 : ((ROOTS.drop 16).take 8).all (fun l => !nopt 10 0 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_seg4 : ((ROOTS.drop 24).take 11).all (fun l => !nopt 10 0 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_seg5 : ((ROOTS.drop 35).take 1).all (fun l => !nopt 10 0 l) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma rt_len : ROOTS.length ≤ 36 := by decide +kernel
lemma rt_tail6 : (ROOTS.drop 36).all (fun l => !nopt 10 0 l) = true := by
  rw [List.drop_eq_nil_of_le rt_len]; rfl
lemma rt_tail5 : (ROOTS.drop 35).all (fun l => !nopt 10 0 l) = true :=
  all_next ROOTS (fun l => !nopt 10 0 l) 35 1 rt_seg5 rt_tail6
lemma rt_tail4 : (ROOTS.drop 24).all (fun l => !nopt 10 0 l) = true :=
  all_next ROOTS (fun l => !nopt 10 0 l) 24 11 rt_seg4 rt_tail5
lemma rt_tail3 : (ROOTS.drop 16).all (fun l => !nopt 10 0 l) = true :=
  all_next ROOTS (fun l => !nopt 10 0 l) 16 8 rt_seg3 rt_tail4
lemma rt_tail2 : (ROOTS.drop 6).all (fun l => !nopt 10 0 l) = true :=
  all_next ROOTS (fun l => !nopt 10 0 l) 6 10 rt_seg2 rt_tail3
lemma rt_tail1 : (ROOTS.drop 5).all (fun l => !nopt 10 0 l) = true :=
  all_next ROOTS (fun l => !nopt 10 0 l) 5 1 rt_seg1 rt_tail2
lemma roots_ok : ROOTS.all (fun l => !nopt 10 0 l) = true :=
  all_first ROOTS (fun l => !nopt 10 0 l) 5 rt_seg0 rt_tail1
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → (∀ w ∈ l, consistent w) → ¬ liveCanon bopP uopP M60 10 0 l.toFinset := by
  intro l hl hnd hcons hcanon; have h1 := nopt_complete 10 0 l hnd hcons hcanon
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents matA C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP2P_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (List.mem_toFinset.mpr hmem))
    · exact Or.inl (beh_beyond hX2P_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X2P) C.output = M60 := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X2P; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildP C.gates hF 10 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S, hS, hcanon⟩ := build_to_liveCanon hb
  let l := INP2P.filter (fun x => decide (x ∈ S))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_cons : ∀ w ∈ l, consistent w := fun w hw => hINP2P_cons w (List.mem_filter.mp hw).1
  have hl_fs : l.toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS h), h⟩⟩
  have hcanon' : liveCanon bopP uopP M60 10 0 l.toFinset := hl_fs ▸ hcanon
  have hlive' : live bopP uopP M60 10 l.toFinset := liveCanon_to_live hcanon'
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hlive'
      rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨⟨hcard, ?_⟩, ?_⟩, ?_⟩
    · cases hnt : NT
      · simp only [Bool.false_and]; exact ncuts0_of_live hl_nd hlive' (Or.inl hnt)
      · cases hlen : Nat.beq l.length (10 + 1)
        · simp only [Bool.not_false, Bool.and_self]; exact ncuts1_of_live hlive'
        · simp only [Bool.not_true, Bool.and_false]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact okLca_of_live hl_nd hl_cons hlive' h
      · rfl
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h.2
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hl_cons hcanon'

end CircP

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 17]⟩], 20⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wit := by
  have all : ∀ k : Fin wit.gates.length,
      (PEqualNP.MetaComplexity.NestedCover.gateAt wit k.val).inputs.all
        (fun i => decide (i < 10 + k.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j, hj⟩) i hi)

theorem wit_size : wit.size ≤ 11 := by decide

set_option maxRecDepth 65536 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706691 (5 * i.val + j.val)) wit := by
  decide +kernel

theorem no_smaller : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706691 (5 * i.val + j.val)) C →
  11 ≤ C.size := by
  intro C hG _hrb hR
  exact Nat.succ_le_of_lt (Nat.lt_of_not_le fun hs =>
    PEqualNP.Outside.V_meta_123650__k11.refute_core C (fun g hg => ⟨(hG g hg).1, (hG g hg).2, by simp [PEqualNP.Outside.V_meta_123650__k11.NT]⟩) hs hR)

end PEqualNP.Outside.V_meta_123650__k11

theorem PEqualNP.Outside.V_meta_123650__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706691 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9706691 (5 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_123650__k11.wit, PEqualNP.Outside.V_meta_123650__k11.wit_basis, PEqualNP.Outside.V_meta_123650__k11.wit_back, PEqualNP.Outside.V_meta_123650__k11.wit_size, PEqualNP.Outside.V_meta_123650__k11.wit_rep⟩,
   PEqualNP.Outside.V_meta_123650__k11.no_smaller⟩
