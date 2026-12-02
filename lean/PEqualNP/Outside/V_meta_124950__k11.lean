import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_124950__k11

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

theorem live_mono_uop {uop1 uop2 : α → Finset α} (hu : ∀ a z, z ∈ uop1 a → z ∈ uop2 a) :
    ∀ {k : ℕ} {s : Finset α}, live bop uop1 goal k s → live bop uop2 goal k s := by
  intro k; induction k with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro s h
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, ha, z, hz, hout, rest, hs, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hu a z hz, hout, rest, hs, ih tail⟩)

def build1 (bop : α → α → Finset α) (uop : α → Finset α) (goal : α) : ℕ → Bool → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, b, av =>
      build1 bop uop goal k b av ∨
      (∃ a ∈ av, ∃ c ∈ av, a ≠ c ∧ ∃ z ∈ bop a c, build1 bop uop goal k b (insert z av)) ∨
      (b = true ∧ ∃ a ∈ av, ∃ z ∈ uop a, build1 bop uop goal k false (insert z av))

theorem build1_mono_k {k m : ℕ} {b : Bool} {av : Finset α} (h : build1 bop uop goal k b av) (hkm : k ≤ m) :
    build1 bop uop goal m b av := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build1_mono_b {k : ℕ} {b : Bool} {av : Finset α} (h : build1 bop uop goal k false av) :
    build1 bop uop goal k b av := by
  induction k generalizing av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, c, hc, hac, z, hz, tail⟩ | ⟨hft, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, ih tail⟩)
    · exact Bool.noConfusion hft

theorem build1_subset {k : ℕ} {b : Bool} {av1 av2 : Finset α} (h : build1 bop uop goal k b av1) (hsub : av1 ⊆ av2) :
    build1 bop uop goal k b av2 := by
  induction k generalizing av1 av2 b with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, c, hc, hac, z, hz, tail⟩ | ⟨hb, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, c, hsub hc, hac, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hb, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

def live1 (bop : α → α → Finset α) (uop : α → Finset α) (goal : α) : ℕ → Bool → Finset α → Prop
  | 0, _, s => s = {goal}
  | k + 1, b, s =>
      live1 bop uop goal k b s ∨
      (∃ a ∈ s, ∃ c ∈ s, a ≠ c ∧ ∃ z ∈ bop a c, z ∉ s ∧
        ∃ rest, s = insert a (insert c rest) ∧ live1 bop uop goal k b (insert z rest)) ∨
      (b = true ∧ ∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        ∃ rest, s = insert a rest ∧ live1 bop uop goal k false (insert z rest))

theorem live1_goal_zero (k : ℕ) (b : Bool) : live1 bop uop goal k b {goal} := by
  induction k with
  | zero => rfl
  | succ k ih => exact Or.inl ih

theorem live1_to_live {k : ℕ} {b : Bool} {s : Finset α} (h : live1 bop uop goal k b s) :
    live bop uop goal k s := by
  induction k generalizing b s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, c, hc, hac, z, hz, hout, rest, hs, tail⟩ | ⟨_, a, ha, z, hz, hout, rest, hs, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, hout, rest, hs, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, hout, rest, hs, ih tail⟩)

theorem live1_false_to_mono {k : ℕ} {s : Finset α} (h : live1 bop uop goal k false s) :
    live bop (fun _ => ∅) goal k s := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, c, hc, hac, z, hz, hout, rest, hs, tail⟩ | ⟨hft, _⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, hout, rest, hs, ih tail⟩)
    · exact Bool.noConfusion hft

theorem compress1 {k : ℕ} {b : Bool} {av : Finset α} (h : build1 bop uop goal k b av) :
    ∃ s, s ⊆ av ∧ live1 bop uop goal k b s := by
  induction k generalizing b av with
  | zero => exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, c, hc, hac, z, hz, tail⟩ | ⟨hb, a, ha, z, hz, tail⟩
    · obtain ⟨s, hs, hl⟩ := ih skip
      exact ⟨s, hs, Or.inl hl⟩
    · obtain ⟨s, hs, hl⟩ := ih tail
      by_cases hzs : z ∈ s
      · by_cases hza : z ∈ av
        · exact ⟨s, hs.trans (Finset.insert_subset hza (Finset.Subset.refl _)), Or.inl hl⟩
        · let rest := s.erase z
          have hsub_rest : rest ⊆ av := fun x hx =>
            (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
          let s' := insert a (insert c rest)
          have hs'_sub : s' ⊆ av := Finset.insert_subset ha (Finset.insert_subset hc hsub_rest)
          have hzs' : z ∉ s' := fun hm => hza (hs'_sub hm)
          have htail : live1 bop uop goal k b (insert z rest) := by rwa [Finset.insert_erase hzs]
          exact ⟨s', hs'_sub, Or.inr (Or.inl ⟨a, by simp [s'], c, by simp [s'], hac, z, hz, hzs', rest, rfl, htail⟩)⟩
      · exact ⟨s, fun x hx => (Finset.mem_insert.mp (hs hx)).resolve_left (fun he => hzs (he ▸ hx)), Or.inl hl⟩
    · obtain ⟨s, hs, hl⟩ := ih tail
      by_cases hzs : z ∈ s
      · by_cases hza : z ∈ av
        · exact ⟨s, hs.trans (Finset.insert_subset hza (Finset.Subset.refl _)),
            Or.inl (by
              have hmb : ∀ {m : ℕ} {t : Finset α}, live1 bop uop goal m false t → live1 bop uop goal m b t := by
                intro m; induction m with
                | zero => intro _ ht; exact ht
                | succ m ihm =>
                  intro t ht
                  rcases ht with sk | ⟨a1, ha1, c1, hc1, h1, z1, hz1, ho1, r1, hs1, tl1⟩ | ⟨hft, _⟩
                  · exact Or.inl (ihm sk)
                  · exact Or.inr (Or.inl ⟨a1, ha1, c1, hc1, h1, z1, hz1, ho1, r1, hs1, ihm tl1⟩)
                  · exact Bool.noConfusion hft
              exact hmb hl)⟩
        · let rest := s.erase z
          have hsub_rest : rest ⊆ av := fun x hx =>
            (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
          let s' := insert a rest
          have hs'_sub : s' ⊆ av := Finset.insert_subset ha hsub_rest
          have hzs' : z ∉ s' := fun hm => hza (hs'_sub hm)
          have htail : live1 bop uop goal k false (insert z rest) := by rwa [Finset.insert_erase hzs]
          exact ⟨s', hs'_sub, Or.inr (Or.inr ⟨hb, a, by simp [s'], z, hz, hzs', rest, rfl, htail⟩)⟩
      · have hmb : ∀ {m : ℕ} {t : Finset α}, live1 bop uop goal m false t → live1 bop uop goal m b t := by
          intro m; induction m with
          | zero => intro _ ht; exact ht
          | succ m ihm =>
            intro t ht
            rcases ht with sk | ⟨a1, ha1, c1, hc1, h1, z1, hz1, ho1, r1, hs1, tl1⟩ | ⟨hft, _⟩
            · exact Or.inl (ihm sk)
            · exact Or.inr (Or.inl ⟨a1, ha1, c1, hc1, h1, z1, hz1, ho1, r1, hs1, ihm tl1⟩)
            · exact Bool.noConfusion hft
        exact ⟨s, fun x hx => (Finset.mem_insert.mp (hs hx)).resolve_left (fun he => hzs (he ▸ hx)), Or.inl (hmb hl)⟩

inductive live1T (bop : α → α → Finset α) (uop : α → Finset α) (goal : α) : Bool → List α → Finset α → Prop
  | stop {b : Bool} : live1T bop uop goal b [] {goal}
  | bi {b : Bool} {a c z : α} {s rest : Finset α} {zs : List α} :
      a ∈ s → c ∈ s → a ≠ c → z ∈ bop a c → z ∉ s → s = insert a (insert c rest) →
      live1T bop uop goal b zs (insert z rest) → live1T bop uop goal b (z :: zs) s
  | un {a z : α} {s rest : Finset α} {zs : List α} :
      a ∈ s → z ∈ uop a → z ∉ s → s = insert a rest →
      live1T bop uop goal false zs (insert z rest) → live1T bop uop goal true (z :: zs) s

theorem live1_to_live1T {k : ℕ} {b : Bool} {s : Finset α} (h : live1 bop uop goal k b s) :
    ∃ zs, zs.length ≤ k ∧ live1T bop uop goal b zs s := by
  induction k generalizing b s with
  | zero => exact ⟨[], le_rfl, h ▸ live1T.stop⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, c, hc, hac, z, hz, hout, rest, hs, tail⟩ | ⟨rfl, a, ha, z, hz, hout, rest, hs, tail⟩
    · obtain ⟨zs, hl, ht⟩ := ih skip; exact ⟨zs, by omega, ht⟩
    · obtain ⟨zs, hl, ht⟩ := ih tail; exact ⟨z :: zs, by simp; omega, live1T.bi ha hc hac hz hout hs ht⟩
    · obtain ⟨zs, hl, ht⟩ := ih tail; exact ⟨z :: zs, by simp; omega, live1T.un ha hz hout hs ht⟩

theorem live1T_to_build1 {b : Bool} {zs : List α} {s : Finset α} (h : live1T bop uop goal b zs s) :
    build1 bop uop goal zs.length b s := by
  induction h with
  | stop => exact Finset.mem_singleton_self goal
  | @bi b a c z s rest _ ha hc hac hz _ hs _ ih =>
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx])
    exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, build1_subset ih hsub⟩)
  | @un a z s rest _ ha hz _ hs _ ih =>
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx])
    exact Or.inr (Or.inr ⟨rfl, a, ha, z, hz, build1_subset ih hsub⟩)

lemma not_mem_of_min1_bi {b : Bool} {a c z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hc : c ∈ s) (hac : a ≠ c) (hz1 : z1 ∈ bop a c)
    (hs1 : s = insert a (insert c rest1))
    (hsub_r2 : rest2 ⊆ insert z1 rest1)
    (ht2 : live1T bop uop goal b tl (insert z2 rest2))
    (hmin : ∀ zs' s', s' ⊆ s → live1T bop uop goal b zs' s' → tl.length + 2 ≤ zs'.length) :
    z2 ∉ s := by
  intro hz2s
  have hsub : insert z2 rest2 ⊆ insert z1 s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_insert_of_mem hz2s
    · rcases Finset.mem_insert.mp (hsub_r2 hx2) with rfl | hxr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hs1]; simp [hxr])
  have hb1 : build1 bop uop goal (tl.length + 1) b s :=
    Or.inr (Or.inl ⟨a, ha, c, hc, hac, z1, hz1, build1_subset (live1T_to_build1 ht2) hsub⟩)
  obtain ⟨s', hs', hl'⟩ := compress1 hb1
  obtain ⟨zs', hlen', ht'⟩ := live1_to_live1T hl'
  have := hmin zs' s' hs' ht'; omega

lemma not_mem_of_min1_bi_un {a c z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hc : c ∈ s) (hac : a ≠ c) (hz1 : z1 ∈ bop a c)
    (hs1 : s = insert a (insert c rest1))
    (hsub_r2 : rest2 ⊆ insert z1 rest1)
    (ht2 : live1T bop uop goal false tl (insert z2 rest2))
    (hmin : ∀ zs' s', s' ⊆ s → live1T bop uop goal true zs' s' → tl.length + 2 ≤ zs'.length) :
    z2 ∉ s := by
  intro hz2s
  have hsub : insert z2 rest2 ⊆ insert z1 s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_insert_of_mem hz2s
    · rcases Finset.mem_insert.mp (hsub_r2 hx2) with rfl | hxr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hs1]; simp [hxr])
  have hb1 : build1 bop uop goal (tl.length + 1) true s :=
    Or.inr (Or.inl ⟨a, ha, c, hc, hac, z1, hz1, build1_mono_b (build1_subset (live1T_to_build1 ht2) hsub)⟩)
  obtain ⟨s', hs', hl'⟩ := compress1 hb1
  obtain ⟨zs', hlen', ht'⟩ := live1_to_live1T hl'
  have := hmin zs' s' hs' ht'; omega

lemma not_mem_of_min1_un {a z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hz1 : z1 ∈ uop a)
    (hs1 : s = insert a rest1)
    (hsub_r2 : rest2 ⊆ insert z1 rest1)
    (ht2 : live1T bop uop goal false tl (insert z2 rest2))
    (hmin : ∀ zs' s', s' ⊆ s → live1T bop uop goal true zs' s' → tl.length + 2 ≤ zs'.length) :
    z2 ∉ s := by
  intro hz2s
  have hsub : insert z2 rest2 ⊆ insert z1 s := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact Finset.mem_insert_of_mem hz2s
    · rcases Finset.mem_insert.mp (hsub_r2 hx2) with rfl | hxr
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (by rw [hs1]; simp [hxr])
  have hb1 : build1 bop uop goal (tl.length + 1) true s :=
    Or.inr (Or.inr ⟨rfl, a, ha, z1, hz1, build1_subset (live1T_to_build1 ht2) hsub⟩)
  obtain ⟨s', hs', hl'⟩ := compress1 hb1
  obtain ⟨zs', hlen', ht'⟩ := live1_to_live1T hl'
  have := hmin zs' s' hs' ht'; omega

lemma swap1_bi_bi {b : Bool} {a b0 c d z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hb : b0 ∈ s) (hab : a ≠ b0) (hz1 : z1 ∈ bop a b0) (hout1 : z1 ∉ s)
    (hs1 : s = insert a (insert b0 rest1))
    (hcd : c ≠ d) (hz2 : z2 ∈ bop c d) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c (insert d rest2))
    (hnc : c ≠ z1) (hnd : d ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : live1T bop uop goal b tl (insert z2 rest2)) :
    live1T bop uop goal b (z2 :: z1 :: tl) s := by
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
  have hc_r1 : c ∈ rest1 := (Finset.mem_insert.mp (hs2 ▸ Finset.mem_insert_self _ _ : c ∈ insert z1 rest1)).resolve_left hnc
  have hd_r1 : d ∈ rest1 := (Finset.mem_insert.mp (by rw [hs2]; simp : d ∈ insert z1 rest1)).resolve_left hnd
  have hc_s : c ∈ s := by rw [hs1]; simp [hc_r1]
  have hd_s : d ∈ s := by rw [hs1]; simp [hd_r1]
  have hs_eq : s = insert c (insert d (insert a (insert b0 R))) := by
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
  have hs1'_eq : insert z2 (insert a (insert b0 R)) = insert a (insert b0 (insert z2 R)) := by
    ext x; simp only [Finset.mem_insert]; tauto
  have hz1_out' : z1 ∉ insert z2 (insert a (insert b0 R)) := by
    intro hm; simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h | h
    · exact hne h
    · exact hout1 (h ▸ ha)
    · exact hout1 (h ▸ hb)
    · exact (Finset.mem_erase.mp h).1 rfl
  have hs2'_eq : insert z1 (insert z2 R) = insert z2 rest2 := by
    rw [Finset.insert_comm, Finset.insert_erase hz1_r2]
  exact live1T.bi hc_s hd_s hcd hz2 hz2s hs_eq
    (live1T.bi (by simp) (by simp) hab hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

lemma swap1_bi_un {a b0 c z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hb : b0 ∈ s) (hab : a ≠ b0) (hz1 : z1 ∈ bop a b0) (hout1 : z1 ∉ s)
    (hs1 : s = insert a (insert b0 rest1))
    (hz2 : z2 ∈ uop c) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c rest2)
    (hnc : c ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : live1T bop uop goal false tl (insert z2 rest2)) :
    live1T bop uop goal true (z2 :: z1 :: tl) s := by
  have hz1_r2 : z1 ∈ rest2 := (Finset.mem_insert.mp (hs2 ▸ Finset.mem_insert_self _ _)).resolve_left hnc.symm
  have hne : z1 ≠ z2 := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
  let R := rest2.erase z1
  have hR_sub : R ⊆ rest1 := by
    intro x hx; have hx' := Finset.mem_erase.mp hx
    have hx1 : x ∈ insert z1 rest1 := by rw [hs2]; simp [hx'.2]
    exact (Finset.mem_insert.mp hx1).resolve_left hx'.1
  have hc_r1 : c ∈ rest1 := (Finset.mem_insert.mp (hs2 ▸ Finset.mem_insert_self _ _ : c ∈ insert z1 rest1)).resolve_left hnc
  have hc_s : c ∈ s := by rw [hs1]; simp [hc_r1]
  have hs_eq : s = insert c (insert a (insert b0 R)) := by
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
  have hs1'_eq : insert z2 (insert a (insert b0 R)) = insert a (insert b0 (insert z2 R)) := by
    ext x; simp only [Finset.mem_insert]; tauto
  have hz1_out' : z1 ∉ insert z2 (insert a (insert b0 R)) := by
    intro hm; simp only [Finset.mem_insert] at hm
    rcases hm with h | h | h | h
    · exact hne h
    · exact hout1 (h ▸ ha)
    · exact hout1 (h ▸ hb)
    · exact (Finset.mem_erase.mp h).1 rfl
  have hs2'_eq : insert z1 (insert z2 R) = insert z2 rest2 := by
    rw [Finset.insert_comm, Finset.insert_erase hz1_r2]
  exact live1T.un hc_s hz2 hz2s hs_eq
    (live1T.bi (by simp) (by simp) hab hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

lemma swap1_un_bi {a c d z1 z2 : α} {s rest1 rest2 : Finset α} {tl : List α}
    (ha : a ∈ s) (hz1 : z1 ∈ uop a) (hout1 : z1 ∉ s)
    (hs1 : s = insert a rest1)
    (hcd : c ≠ d) (hz2 : z2 ∈ bop c d) (hout2 : z2 ∉ insert z1 rest1)
    (hs2 : insert z1 rest1 = insert c (insert d rest2))
    (hnc : c ≠ z1) (hnd : d ≠ z1) (hz2s : z2 ∉ s)
    (ht2 : live1T bop uop goal false tl (insert z2 rest2)) :
    live1T bop uop goal true (z2 :: z1 :: tl) s := by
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
  have hc_r1 : c ∈ rest1 := (Finset.mem_insert.mp (hs2 ▸ Finset.mem_insert_self _ _ : c ∈ insert z1 rest1)).resolve_left hnc
  have hd_r1 : d ∈ rest1 := (Finset.mem_insert.mp (by rw [hs2]; simp : d ∈ insert z1 rest1)).resolve_left hnd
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
  exact live1T.bi hc_s hd_s hcd hz2 hz2s hs_eq
    (live1T.un (by simp) hz1 hz1_out' hs1'_eq (hs2'_eq ▸ ht2))

def live1Canon (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ) : ℕ → Bool → ℕ → Finset ℕ → Prop
  | 0, _, _, s => s = {goal}
  | k + 1, b, prev, s =>
      s = {goal} ∨
      (∃ a ∈ s, ∃ c ∈ s, a ≠ c ∧ ∃ z ∈ bop a c, z ∉ s ∧
        (prev = 0 ∨ a = prev ∨ c = prev ∨ prev < z) ∧
        ∃ rest : Finset ℕ, s = insert a (insert c rest) ∧ live1Canon bop uop goal k b z (insert z rest)) ∨
      (b = true ∧ ∃ a ∈ s, ∃ z ∈ uop a, z ∉ s ∧
        (prev = 0 ∨ a = prev ∨ prev < z) ∧
        ∃ rest : Finset ℕ, s = insert a rest ∧ live1Canon bop uop goal k false z (insert z rest))

theorem live1Canon_to_live1 {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ}
    {k prev : ℕ} {b : Bool} {s : Finset ℕ} (h : live1Canon bop uop goal k b prev s) : live1 bop uop goal k b s := by
  induction k generalizing b prev s with
  | zero => exact h
  | succ k ih =>
    rcases h with rfl | ⟨a, ha, c, hc, hac, z, hz, hout, _, rest, hs, tail⟩ | ⟨hb, a, ha, z, hz, hout, _, rest, hs, tail⟩
    · exact live1_goal_zero (k + 1) b
    · exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, hout, rest, hs, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hb, a, ha, z, hz, hout, rest, hs, ih tail⟩)

theorem live1Canon_false_to_mono {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ}
    {k prev : ℕ} {s : Finset ℕ} (h : live1Canon bop uop goal k false prev s) :
    liveCanon bop (fun _ => ∅) goal k prev s := by
  induction k generalizing prev s with
  | zero => exact h
  | succ k ih =>
    rcases h with rfl | ⟨a, ha, c, hc, hac, z, hz, hout, hord, rest, hs, tail⟩ | ⟨hft, _⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, hout, hord, rest, hs, ih tail⟩)
    · exact Bool.noConfusion hft

theorem live1Canon_tight_mono {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ} :
    ∀ {k prev : ℕ} {b : Bool} {s : Finset ℕ},
      live1Canon bop uop goal k b prev s → s.card = k + 1 →
      liveCanon bop (fun _ => ∅) goal k prev s := by
  intro k; induction k with
  | zero => intro _ _ _ h _; exact h
  | succ k ih =>
    intro prev b s h hc
    rcases h with rfl | ⟨a, ha, c, hc', hac, z, hz, hout, hord, rest, hs, tail⟩ | ⟨_, a, ha, z, hz, hout, _, rest, hs, tail⟩
    · simp at hc
    · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      have hrc : s.card ≤ rest.card + 2 := by
        rw [hs]; have h1 := Finset.card_insert_le a (insert c rest); have h2 := Finset.card_insert_le c rest; omega
      have htc := live_card (live1_to_live (live1Canon_to_live1 tail))
      rw [Finset.card_insert_of_notMem hzr] at htc
      have hteq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
      exact Or.inr (Or.inl ⟨a, ha, c, hc', hac, z, hz, hout, hord, rest, hs, ih tail hteq⟩)
    · have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      have hrc : s.card ≤ rest.card + 1 := by rw [hs]; exact Finset.card_insert_le a rest
      have htc := live_card (live1_to_live (live1Canon_to_live1 tail))
      rw [Finset.card_insert_of_notMem hzr] at htc
      omega

theorem live1T_min_to_canon {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ} :
    ∀ (zs : List ℕ) (b : Bool) (k prev : ℕ) (s : Finset ℕ),
      zs.length ≤ k →
      live1T bop uop goal b zs s →
      (∀ zs' s', s' ⊆ s → live1T bop uop goal b zs' s' → zs.length ≤ zs'.length) →
      (∀ zs', zs'.length = zs.length → live1T bop uop goal b zs' s → ¬ List.Lex (· < ·) zs' zs) →
      (∀ a c z rest tl, zs = z :: tl → a ∈ s → c ∈ s → a ≠ c → z ∈ bop a c → z ∉ s →
        s = insert a (insert c rest) → live1T bop uop goal b tl (insert z rest) →
        prev = 0 ∨ a = prev ∨ c = prev ∨ prev < z) →
      (∀ a z rest tl, b = true → zs = z :: tl → a ∈ s → z ∈ uop a → z ∉ s →
        s = insert a rest → live1T bop uop goal false tl (insert z rest) →
        prev = 0 ∨ a = prev ∨ prev < z) →
      live1Canon bop uop goal k b prev s := by
  intro zs; induction zs with
  | nil =>
    intro b k prev s _ ht _ _ _ _
    cases ht
    cases k with
    | zero => rfl
    | succ k => exact Or.inl rfl
  | cons z tl ih =>
    intro b k prev s hlen ht hmin_len hmin_lex hbi_ok hun_ok
    cases k with
    | zero => simp at hlen
    | succ k =>
      cases ht with
      | @bi _ a c _ _ rest _ ha hc hac hz hout hs tail =>
        have hord := hbi_ok a c z rest tl rfl ha hc hac hz hout hs tail
        have hmin_len' : ∀ zs' s', s' ⊆ insert z rest → live1T bop uop goal b zs' s' → tl.length ≤ zs'.length := by
          intro zs' s' hs' ht'
          have hsub : s' ⊆ insert z s := hs'.trans (Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx]))
          have hb1 : build1 bop uop goal (zs'.length + 1) b s :=
            Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, build1_subset (live1T_to_build1 ht') hsub⟩)
          obtain ⟨s'', hs'', hl''⟩ := compress1 hb1
          obtain ⟨zs'', hlen'', ht''⟩ := live1_to_live1T hl''
          have := hmin_len zs'' s'' hs'' ht''; simp at this; omega
        have hmin_lex' : ∀ zs', zs'.length = tl.length → live1T bop uop goal b zs' (insert z rest) → ¬ List.Lex (· < ·) zs' tl := by
          intro zs' hlen' ht' hlex'
          exact hmin_lex (z :: zs') (by simp [hlen']) (live1T.bi ha hc hac hz hout hs ht') (List.Lex.cons hlex')
        have hbi_ok' : ∀ c1 d1 z2 rest2 tl2, tl = z2 :: tl2 → c1 ∈ insert z rest → d1 ∈ insert z rest → c1 ≠ d1 →
            z2 ∈ bop c1 d1 → z2 ∉ insert z rest → insert z rest = insert c1 (insert d1 rest2) →
            live1T bop uop goal b tl2 (insert z2 rest2) → z = 0 ∨ c1 = z ∨ d1 = z ∨ z < z2 := by
          intro c1 d1 z2 rest2 tl2 htl hc1 hd1 hcd hz2 hout2 hs2 tail2
          subst htl
          by_cases hcz : c1 = z
          · exact Or.inr (Or.inl hcz)
          by_cases hdz : d1 = z
          · exact Or.inr (Or.inr (Or.inl hdz))
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr (Or.inr hlt))
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min1_bi ha hc hac hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap1_bi_bi ha hc hac hz hout hs hcd hz2 hout2 hs2 hcz hdz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        have hun_ok' : ∀ c1 z2 rest2 tl2, b = true → tl = z2 :: tl2 → c1 ∈ insert z rest → z2 ∈ uop c1 →
            z2 ∉ insert z rest → insert z rest = insert c1 rest2 →
            live1T bop uop goal false tl2 (insert z2 rest2) → z = 0 ∨ c1 = z ∨ z < z2 := by
          intro c1 z2 rest2 tl2 hbt htl hc1 hz2 hout2 hs2 tail2
          subst hbt; subst htl
          by_cases hcz : c1 = z
          · exact Or.inr (Or.inl hcz)
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr hlt)
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min1_bi_un ha hc hac hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap1_bi_un ha hc hac hz hout hs hz2 hout2 hs2 hcz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, hout, hord, rest, hs,
          ih b k z (insert z rest) (by simpa using hlen) tail hmin_len' hmin_lex' hbi_ok' hun_ok'⟩)
      | @un a _ _ rest _ ha hz hout hs tail =>
        have hord := hun_ok a z rest tl rfl rfl ha hz hout hs tail
        have hmin_len' : ∀ zs' s', s' ⊆ insert z rest → live1T bop uop goal false zs' s' → tl.length ≤ zs'.length := by
          intro zs' s' hs' ht'
          have hsub : s' ⊆ insert z s := hs'.trans (Finset.insert_subset_insert z (by rw [hs]; intro x hx; simp [hx]))
          have hb1 : build1 bop uop goal (zs'.length + 1) true s :=
            Or.inr (Or.inr ⟨rfl, a, ha, z, hz, build1_subset (live1T_to_build1 ht') hsub⟩)
          obtain ⟨s'', hs'', hl''⟩ := compress1 hb1
          obtain ⟨zs'', hlen'', ht''⟩ := live1_to_live1T hl''
          have := hmin_len zs'' s'' hs'' ht''; simp at this; omega
        have hmin_lex' : ∀ zs', zs'.length = tl.length → live1T bop uop goal false zs' (insert z rest) → ¬ List.Lex (· < ·) zs' tl := by
          intro zs' hlen' ht' hlex'
          exact hmin_lex (z :: zs') (by simp [hlen']) (live1T.un ha hz hout hs ht') (List.Lex.cons hlex')
        have hbi_ok' : ∀ c1 d1 z2 rest2 tl2, tl = z2 :: tl2 → c1 ∈ insert z rest → d1 ∈ insert z rest → c1 ≠ d1 →
            z2 ∈ bop c1 d1 → z2 ∉ insert z rest → insert z rest = insert c1 (insert d1 rest2) →
            live1T bop uop goal false tl2 (insert z2 rest2) → z = 0 ∨ c1 = z ∨ d1 = z ∨ z < z2 := by
          intro c1 d1 z2 rest2 tl2 htl hc1 hd1 hcd hz2 hout2 hs2 tail2
          subst htl
          by_cases hcz : c1 = z
          · exact Or.inr (Or.inl hcz)
          by_cases hdz : d1 = z
          · exact Or.inr (Or.inr (Or.inl hdz))
          by_cases hlt : z < z2
          · exact Or.inr (Or.inr (Or.inr hlt))
          exfalso
          have hne : z2 ≠ z := fun h => hout2 (h ▸ Finset.mem_insert_self _ _)
          have hlt2 : z2 < z := by omega
          have hr2_sub : rest2 ⊆ insert z rest := by rw [hs2]; intro x hx; simp [hx]
          have hz2s : z2 ∉ s := not_mem_of_min1_un ha hz hs hr2_sub tail2 (fun zs' s' hs' ht' => by have := hmin_len zs' s' hs' ht'; simp at this; omega)
          have hsw := swap1_un_bi ha hz hout hs hcd hz2 hout2 hs2 hcz hdz hz2s tail2
          exact hmin_lex (z2 :: z :: tl2) (by simp) hsw (List.Lex.rel hlt2)
        have hun_ok' : ∀ c1 z2 rest2 tl2, false = true → tl = z2 :: tl2 → c1 ∈ insert z rest → z2 ∈ uop c1 →
            z2 ∉ insert z rest → insert z rest = insert c1 rest2 →
            live1T bop uop goal false tl2 (insert z2 rest2) → z = 0 ∨ c1 = z ∨ z < z2 :=
          fun _ _ _ _ hft => Bool.noConfusion hft
        exact Or.inr (Or.inr ⟨rfl, a, ha, z, hz, hout, hord, rest, hs,
          ih false k z (insert z rest) (by simpa using hlen) tail hmin_len' hmin_lex' hbi_ok' hun_ok'⟩)

theorem build1_to_live1Canon {bop : ℕ → ℕ → Finset ℕ} {uop : ℕ → Finset ℕ} {goal : ℕ}
    {k : ℕ} {b : Bool} {av : Finset ℕ} (h : build1 bop uop goal k b av) :
    ∃ s, s ⊆ av ∧ live1Canon bop uop goal k b 0 s := by
  classical
  have hex : ∃ m, ∃ s, s ⊆ av ∧ ∃ zs, zs.length = m ∧ live1T bop uop goal b zs s := by
    obtain ⟨s, hs, hl⟩ := compress1 h
    obtain ⟨zs, _, ht⟩ := live1_to_live1T hl
    exact ⟨zs.length, s, hs, zs, rfl, ht⟩
  let m0 := Nat.find hex
  have hm0_le : m0 ≤ k := by
    obtain ⟨s, hs, hl⟩ := compress1 h
    obtain ⟨zs, hlen, ht⟩ := live1_to_live1T hl
    exact (Nat.find_min' hex ⟨s, hs, zs, rfl, ht⟩).trans hlen
  obtain ⟨s, hs, zs0, hlen0, ht0⟩ := Nat.find_spec hex
  obtain ⟨zs, hlen, ht, hlex⟩ := exists_min_lex (fun zs => live1T bop uop goal b zs s) m0 ⟨zs0, hlen0, ht0⟩
  have hmin_len : ∀ zs' s', s' ⊆ s → live1T bop uop goal b zs' s' → zs.length ≤ zs'.length := by
    intro zs' s' hs' ht'
    rw [hlen]; exact Nat.find_min' hex ⟨s', hs'.trans hs, zs', rfl, ht'⟩
  exact ⟨s, hs, live1T_min_to_canon zs b k 0 s (hlen ▸ hm0_le) ht hmin_len (fun zs' h => hlex zs' (h.trans hlen))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => Or.inl rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ => Or.inl rfl)⟩

theorem live1_project {β : Type} [DecidableEq β]
    {bop1 : α → α → Finset α} {uop1 : α → Finset α}
    {bop2 : β → β → Finset β} {uop2 : β → Finset β}
    {g1 : α} {g2 z0 z1 : β} (φ : α → β)
    (hgoal : φ g1 = g2) (hg2 : g2 ≠ z0 ∧ g2 ≠ z1) (hz01 : z0 ≠ z1)
    (hstep : ∀ a c z, z ∈ bop1 a c →
      φ z = z0 ∨ φ z = z1 ∨ φ z = φ a ∨ φ z = φ c ∨
      (φ a ≠ z0 ∧ φ a ≠ z1 ∧ φ c ≠ z0 ∧ φ c ≠ z1 ∧ φ a ≠ φ c ∧ φ z ∈ bop2 (φ a) (φ c)))
    (hzero_pres : ∀ a c z, z ∈ bop1 a c → φ a = z0 → φ c = z0 → φ z = z0)
    (hzero_one : ∀ a c z, z ∈ bop1 a c → φ a = z0 → φ z = z0 ∨ φ z = φ c)
    (hzero_two : ∀ a c z, z ∈ bop1 a c → φ c = z0 → φ z = z0 ∨ φ z = φ a)
    (hconst_b : ∀ a c z, z ∈ bop1 a c → (φ a = z0 ∨ φ a = z1) → (φ c = z0 ∨ φ c = z1) → φ z = z0 ∨ φ z = z1)
    (hustep : ∀ a z, z ∈ uop1 a →
      (φ a = z0 ∧ φ z = z1) ∨ (φ a = z1 ∧ φ z = z0) ∨
      (φ a ≠ z0 ∧ φ a ≠ z1 ∧ φ z ∈ uop2 (φ a))) :
    ∀ (k : ℕ) (b : Bool) (s : Finset α), live1 bop1 uop1 g1 k b s →
      build1 bop2 uop2 g2 (k - (s.filter (fun x => φ x = z0)).card) b
        ((s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1)) := by
  have hZ_le : ∀ (m : ℕ) (b : Bool) (s : Finset α), live1 bop1 uop1 g1 m b s →
      (s.filter (fun x => φ x = z0)).card ≤ m := by
    intro m b s hm
    have hsep : ∃ w ∈ s, φ w ≠ z0 ∧ φ w ≠ z1 :=
      live_separates (fun x => φ x ≠ z0 ∧ φ x ≠ z1) (hgoal.symm ▸ hg2)
        (fun a c z hz hnz => by
          by_cases ha : φ a = z0 ∨ φ a = z1
          · by_cases hc : φ c = z0 ∨ φ c = z1
            · rcases hconst_b a c z hz ha hc with h0 | h1
              · exact absurd h0 hnz.1
              · exact absurd h1 hnz.2
            · exact Or.inr (not_or.mp hc)
          · exact Or.inl (not_or.mp ha))
        (fun a z hz hnz => by
          rcases hustep a z hz with ⟨_, h1⟩ | ⟨_, h0⟩ | ⟨ha0, ha1, _⟩
          · exact absurd h1 hnz.2
          · exact absurd h0 hnz.1
          · exact ⟨ha0, ha1⟩)
        (live1_to_live hm)
    obtain ⟨w, hw, hwn, _⟩ := hsep
    have hss : s.filter (fun x => φ x = z0) ⊂ s := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨w, hw, by simp [hwn]⟩
    have hlt := Finset.card_lt_card hss
    have hcd := live_card (live1_to_live hm)
    omega
  intro k; induction k with
  | zero =>
    intro b s h
    change s = {g1} at h; subst h
    have hzf : (({g1} : Finset α).filter (fun x => φ x = z0)) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; exact hgoal.symm ▸ hg2.1
    rw [hzf, Finset.card_empty]
    change g2 ∈ (({g1} : Finset α).image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1)
    simp [hgoal, hg2.1, hg2.2]
  | succ k ih =>
    intro b s h
    rcases h with skip | ⟨a, ha, c, hc, _, z, hz, hout, rest, hs, tail⟩ | ⟨hb, a, ha, z, hz, hout, rest, hs, tail⟩
    · exact build1_mono_k (ih b s skip) (by omega)
    · have hih := ih b (insert z rest) tail
      have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      have hZ'_le := hZ_le k b (insert z rest) tail
      have hav_sub_same : (φ z = z0 ∨ φ z = z1 ∨ φ z = φ a ∨ φ z = φ c) →
          ((insert z rest).image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) ⊆
          (s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) := by
        intro hzc y hy
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert] at hy ⊢
        obtain ⟨⟨x, hx, rfl⟩, hy0, hy1⟩ := hy
        rcases hx with rfl | hxr
        · rcases hzc with h0 | h1 | hfa | hfc
          · exact absurd h0 hy0
          · exact absurd h1 hy1
          · exact ⟨⟨a, ha, hfa.symm⟩, hy0, hy1⟩
          · exact ⟨⟨c, hc, hfc.symm⟩, hy0, hy1⟩
        · exact ⟨⟨x, by rw [hs]; simp [hxr], rfl⟩, hy0, hy1⟩
      have hav_sub_ins :
          ((insert z rest).image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) ⊆
          insert (φ z) ((s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1)) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert] at hy ⊢
        obtain ⟨⟨x, hx, rfl⟩, hy0, hy1⟩ := hy
        rcases hx with rfl | hxr
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, by rw [hs]; simp [hxr], rfl⟩, hy0, hy1⟩
      by_cases ha0 : φ a = z0
      · by_cases hc0 : φ c = z0
        · have hz0 : φ z = z0 := hzero_pres a c z hz ha0 hc0
          have hsub := hav_sub_same (Or.inl hz0)
          have hZ_sub : s.filter (fun x => φ x = z0) ⊆ insert a (insert c (rest.filter (fun x => φ x = z0))) := by
            intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
            rcases hx.1 with rfl | rfl | hxr
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hxr, hx.2⟩)
          have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ (rest.filter (fun x => φ x = z0)).card + 2 := by
            have h1 := Finset.card_le_card hZ_sub
            have h2 := Finset.card_insert_le a (insert c (rest.filter (fun x => φ x = z0)))
            have h3 := Finset.card_insert_le c (rest.filter (fun x => φ x = z0))
            omega
          have hZ'_eq : (insert z rest).filter (fun x => φ x = z0) = insert z (rest.filter (fun x => φ x = z0)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hxr, hx0⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxr, hx0⟩
            · rintro (rfl | ⟨hxr, hx0⟩)
              · exact ⟨Or.inl rfl, hz0⟩
              · exact ⟨Or.inr hxr, hx0⟩
          have hZ'_c : ((insert z rest).filter (fun x => φ x = z0)).card = (rest.filter (fun x => φ x = z0)).card + 1 := by
            rw [hZ'_eq, Finset.card_insert_of_notMem (by simp [hzr])]
          exact build1_mono_k (build1_subset hih hsub) (by omega)
        · have hzc := hzero_one a c z hz ha0
          have hsub := hav_sub_same (by rcases hzc with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr h)))
          have hZ_sub : s.filter (fun x => φ x = z0) ⊆ insert a (rest.filter (fun x => φ x = z0)) := by
            intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
            rcases hx.1 with rfl | rfl | hxr
            · exact Or.inl rfl
            · exact absurd hx.2 hc0
            · exact Or.inr ⟨hxr, hx.2⟩
          have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ (rest.filter (fun x => φ x = z0)).card + 1 :=
            (Finset.card_le_card hZ_sub).trans (Finset.card_insert_le _ _)
          have hZr_le : (rest.filter (fun x => φ x = z0)).card ≤ ((insert z rest).filter (fun x => φ x = z0)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert z rest))
          exact build1_mono_k (build1_subset hih hsub) (by omega)
      · by_cases hc0 : φ c = z0
        · have hzc := hzero_two a c z hz hc0
          have hsub := hav_sub_same (by rcases hzc with h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))
          have hZ_sub : s.filter (fun x => φ x = z0) ⊆ insert c (rest.filter (fun x => φ x = z0)) := by
            intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
            rcases hx.1 with rfl | rfl | hxr
            · exact absurd hx.2 ha0
            · exact Or.inl rfl
            · exact Or.inr ⟨hxr, hx.2⟩
          have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ (rest.filter (fun x => φ x = z0)).card + 1 :=
            (Finset.card_le_card hZ_sub).trans (Finset.card_insert_le _ _)
          have hZr_le : (rest.filter (fun x => φ x = z0)).card ≤ ((insert z rest).filter (fun x => φ x = z0)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert z rest))
          exact build1_mono_k (build1_subset hih hsub) (by omega)
        · have hZ_sub : s.filter (fun x => φ x = z0) ⊆ (insert z rest).filter (fun x => φ x = z0) := by
            intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
            rcases hx.1 with rfl | rfl | hxr
            · exact absurd hx.2 ha0
            · exact absurd hx.2 hc0
            · exact ⟨Or.inr hxr, hx.2⟩
          have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ ((insert z rest).filter (fun x => φ x = z0)).card :=
            Finset.card_le_card hZ_sub
          rcases hstep a c z hz with h0 | h1 | hfa | hfc | ⟨ha0', ha1', hc0', hc1', hne', hzb⟩
          · exact build1_mono_k (build1_subset hih (hav_sub_same (Or.inl h0))) (by omega)
          · exact build1_mono_k (build1_subset hih (hav_sub_same (Or.inr (Or.inl h1)))) (by omega)
          · exact build1_mono_k (build1_subset hih (hav_sub_same (Or.inr (Or.inr (Or.inl hfa))))) (by omega)
          · exact build1_mono_k (build1_subset hih (hav_sub_same (Or.inr (Or.inr (Or.inr hfc))))) (by omega)
          · have hfa_mem : φ a ∈ (s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ ha, ha0', ha1'⟩
            have hfc_mem : φ c ∈ (s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ hc, hc0', hc1'⟩
            have hstep1 : build1 bop2 uop2 g2 ((k - ((insert z rest).filter (fun x => φ x = z0)).card) + 1) b
                ((s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1)) :=
              Or.inr (Or.inl ⟨φ a, hfa_mem, φ c, hfc_mem, hne', φ z, hzb, build1_subset hih hav_sub_ins⟩)
            exact build1_mono_k hstep1 (by omega)
    · have hih := ih false (insert z rest) tail
      have hZ'_le := hZ_le k false (insert z rest) tail
      have hav_sub_ins :
          ((insert z rest).image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) ⊆
          insert (φ z) ((s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1)) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert] at hy ⊢
        obtain ⟨⟨x, hx, rfl⟩, hy0, hy1⟩ := hy
        rcases hx with rfl | hxr
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨x, by rw [hs]; simp [hxr], rfl⟩, hy0, hy1⟩
      have hav_sub_const : (φ z = z0 ∨ φ z = z1) →
          ((insert z rest).image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) ⊆
          (s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) := by
        intro hzc y hy
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert] at hy ⊢
        obtain ⟨⟨x, hx, rfl⟩, hy0, hy1⟩ := hy
        rcases hx with rfl | hxr
        · rcases hzc with h0 | h1
          · exact absurd h0 hy0
          · exact absurd h1 hy1
        · exact ⟨⟨x, by rw [hs]; simp [hxr], rfl⟩, hy0, hy1⟩
      rcases hustep a z hz with ⟨ha0, hz1⟩ | ⟨ha1, hz0⟩ | ⟨ha0, ha1, hzu⟩
      · have hZ_sub : s.filter (fun x => φ x = z0) ⊆ insert a (rest.filter (fun x => φ x = z0)) := by
          intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
          rcases hx.1 with rfl | hxr
          · exact Or.inl rfl
          · exact Or.inr ⟨hxr, hx.2⟩
        have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ (rest.filter (fun x => φ x = z0)).card + 1 :=
          (Finset.card_le_card hZ_sub).trans (Finset.card_insert_le _ _)
        have hZr_le : (rest.filter (fun x => φ x = z0)).card ≤ ((insert z rest).filter (fun x => φ x = z0)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert z rest))
        exact build1_mono_k (build1_mono_b (build1_subset hih (hav_sub_const (Or.inr hz1)))) (by omega)
      · have hZ_sub : s.filter (fun x => φ x = z0) ⊆ (insert z rest).filter (fun x => φ x = z0) := by
          intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
          rcases hx.1 with rfl | hxr
          · exact absurd (hx.2.symm.trans ha1) hz01
          · exact ⟨Or.inr hxr, hx.2⟩
        have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ ((insert z rest).filter (fun x => φ x = z0)).card :=
          Finset.card_le_card hZ_sub
        exact build1_mono_k (build1_mono_b (build1_subset hih (hav_sub_const (Or.inl hz0)))) (by omega)
      · have hZ_sub : s.filter (fun x => φ x = z0) ⊆ (insert z rest).filter (fun x => φ x = z0) := by
          intro x hx; rw [hs] at hx; simp only [Finset.mem_filter, Finset.mem_insert] at hx ⊢
          rcases hx.1 with rfl | hxr
          · exact absurd hx.2 ha0
          · exact ⟨Or.inr hxr, hx.2⟩
        have hZ_c : (s.filter (fun x => φ x = z0)).card ≤ ((insert z rest).filter (fun x => φ x = z0)).card :=
          Finset.card_le_card hZ_sub
        have hfa_mem : φ a ∈ (s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem φ ha, ha0, ha1⟩
        have hstep1 : build1 bop2 uop2 g2 ((k - ((insert z rest).filter (fun x => φ x = z0)).card) + 1) b
            ((s.image φ).filter (fun y => y ≠ z0 ∧ y ≠ z1)) :=
          Or.inr (Or.inr ⟨hb, φ a, hfa_mem, φ z, hzu, build1_subset hih hav_sub_ins⟩)
        exact build1_mono_k hstep1 (by omega)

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

def P : ℕ := 260
def M60 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def P60 : ℕ := 0x100000000000000000000000000000000000000000000000000000000000000000
def M2 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def NGOAL : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000
def NT : Bool := true
def rows2P : List (Fin 6 × Fin 6) := [(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(1,5),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,3),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,4),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(2,5),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,2),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(3,5),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,0),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(4,5),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(5,4),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5),(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(2,1),(2,2),(3,0),(3,1),(3,3),(3,4),(4,1),(4,2),(4,3),(4,4),(5,0),(5,1),(5,2),(5,3),(5,5)]
def T_SPEC : List ((Fin 6 × Fin 6) × ℕ) := [((1,5),0x3ffffff),((2,0),0xffffffc000000),((2,3),0x3ffffff0000000000000),((2,4),0xffffffc0000000000000000000),((2,5),0x3ffffff00000000000000000000000000),((3,2),0xffffffc00000000000000000000000000000000),((3,5),0x3ffffff000000000000000000000000000000000000000),((4,0),0xffffffc000000000000000000000000000000000000000000000),((4,5),0x3ffffff0000000000000000000000000000000000000000000000000000),((5,4),0xffffffc0000000000000000000000000000000000000000000000000000000000)]
def F_SPEC : List ((Fin 6 × Fin 6) × ℕ) := [((0,0),0x40000010000004000001000000400000100000040000010000004000001),((0,1),0x80000020000008000002000000800000200000080000020000008000002),((0,2),0x100000040000010000004000001000000400000100000040000010000004),((0,3),0x200000080000020000008000002000000800000200000080000020000008),((0,4),0x400000100000040000010000004000001000000400000100000040000010),((0,5),0x800000200000080000020000008000002000000800000200000080000020),((1,0),0x1000000400000100000040000010000004000001000000400000100000040),((1,1),0x2000000800000200000080000020000008000002000000800000200000080),((1,2),0x4000001000000400000100000040000010000004000001000000400000100),((1,3),0x8000002000000800000200000080000020000008000002000000800000200),((1,4),0x10000004000001000000400000100000040000010000004000001000000400),((2,1),0x20000008000002000000800000200000080000020000008000002000000800),((2,2),0x40000010000004000001000000400000100000040000010000004000001000),((3,0),0x80000020000008000002000000800000200000080000020000008000002000),((3,1),0x100000040000010000004000001000000400000100000040000010000004000),((3,3),0x200000080000020000008000002000000800000200000080000020000008000),((3,4),0x400000100000040000010000004000001000000400000100000040000010000),((4,1),0x800000200000080000020000008000002000000800000200000080000020000),((4,2),0x1000000400000100000040000010000004000001000000400000100000040000),((4,3),0x2000000800000200000080000020000008000002000000800000200000080000),((4,4),0x4000001000000400000100000040000010000004000001000000400000100000),((5,0),0x8000002000000800000200000080000020000008000002000000800000200000),((5,1),0x10000004000001000000400000100000040000010000004000001000000400000),((5,2),0x20000008000002000000800000200000080000020000008000002000000800000),((5,3),0x40000010000004000001000000400000100000040000010000004000001000000),((5,5),0x80000020000008000002000000800000200000080000020000008000002000000)]
def T_MASKS : List ℕ := [0x3ffffff,0xffffffc000000,0x3ffffff0000000000000,0xffffffc0000000000000000000,0x3ffffff00000000000000000000000000,0xffffffc00000000000000000000000000000000,0x3ffffff000000000000000000000000000000000000000,0xffffffc000000000000000000000000000000000000000000000,0x3ffffff0000000000000000000000000000000000000000000000000000,0xffffffc0000000000000000000000000000000000000000000000000000000000]
def F_MASKS : List ℕ := [0x40000010000004000001000000400000100000040000010000004000001,0x80000020000008000002000000800000200000080000020000008000002,0x100000040000010000004000001000000400000100000040000010000004,0x200000080000020000008000002000000800000200000080000020000008,0x400000100000040000010000004000001000000400000100000040000010,0x800000200000080000020000008000002000000800000200000080000020,0x1000000400000100000040000010000004000001000000400000100000040,0x2000000800000200000080000020000008000002000000800000200000080,0x4000001000000400000100000040000010000004000001000000400000100,0x8000002000000800000200000080000020000008000002000000800000200,0x10000004000001000000400000100000040000010000004000001000000400,0x20000008000002000000800000200000080000020000008000002000000800,0x40000010000004000001000000400000100000040000010000004000001000,0x80000020000008000002000000800000200000080000020000008000002000,0x100000040000010000004000001000000400000100000040000010000004000,0x200000080000020000008000002000000800000200000080000020000008000,0x400000100000040000010000004000001000000400000100000040000010000,0x800000200000080000020000008000002000000800000200000080000020000,0x1000000400000100000040000010000004000001000000400000100000040000,0x2000000800000200000080000020000008000002000000800000200000080000,0x4000001000000400000100000040000010000004000001000000400000100000,0x8000002000000800000200000080000020000008000002000000800000200000,0x10000004000001000000400000100000040000010000004000001000000400000,0x20000008000002000000800000200000080000020000008000002000000800000,0x40000010000004000001000000400000100000040000010000004000001000000,0x80000020000008000002000000800000200000080000020000008000002000000]
lemma hT_masks_eq : T_MASKS = T_SPEC.map Prod.snd := by decide +kernel
lemma hF_masks_eq : F_MASKS = F_SPEC.map Prod.snd := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hrows2P_len : rows2P.length = 2 * P := by decide +kernel

def specListOk (p : (Fin 6 × Fin 6) × ℕ) : ℕ → List (Fin 6 × Fin 6) → Bool
  | _, [] => true
  | r, row :: rest => (!p.2.testBit r || (row == p.1)) && specListOk p (r + 1) rest

lemma specListOk_getD (p : (Fin 6 × Fin 6) × ℕ) :
    ∀ (l : List (Fin 6 × Fin 6)) (r k : ℕ),
      specListOk p r l = true → k < l.length →
      (!p.2.testBit (r + k) || (l.getD k ((0 : Fin 6), (0 : Fin 6)) == p.1)) = true := by
  intro l; induction l with
  | nil => intro _ _ _ hk; simp at hk
  | cons row rest ih =>
    intro r k hok hk
    simp only [specListOk, Bool.and_eq_true] at hok
    cases k with
    | zero => simpa using hok.1
    | succ k =>
      have hk' : k < rest.length := by simpa using hk
      have h1 := ih (r + 1) k hok.2 hk'
      have hadd : r + 1 + k = r + (k + 1) := by omega
      rw [hadd] at h1
      simpa using h1

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hT_spec_fast : T_SPEC.all (fun p => specListOk p 0 (rows2P.take P)) = true := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hF_spec_fast : F_SPEC.all (fun p => specListOk p 0 (rows2P.drop P)) = true := by decide +kernel

lemma hT_spec : T_SPEC.all (fun p => (List.range P).all (fun r => !p.2.testBit r || (rows2P.getD r ((0 : Fin 6), (0 : Fin 6)) == p.1))) = true := by
  rw [List.all_eq_true]; intro p hp
  rw [List.all_eq_true]; intro r hr
  have hrP : r < P := List.mem_range.mp hr
  have hok := List.all_eq_true.mp hT_spec_fast p hp
  have hlen : (rows2P.take P).length = P := by rw [List.length_take, hrows2P_len]; omega
  have h1 := specListOk_getD p (rows2P.take P) 0 r hok (hlen.symm ▸ hrP)
  have hgd : (rows2P.take P).getD r ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD r ((0 : Fin 6), (0 : Fin 6)) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hrP, ↓reduceIte]
  rw [Nat.zero_add, hgd] at h1
  exact h1

lemma hF_spec : F_SPEC.all (fun p => (List.range P).all (fun r => !p.2.testBit r || (rows2P.getD (P + r) ((0 : Fin 6), (0 : Fin 6)) == p.1))) = true := by
  rw [List.all_eq_true]; intro p hp
  rw [List.all_eq_true]; intro r hr
  have hrP : r < P := List.mem_range.mp hr
  have hok := List.all_eq_true.mp hF_spec_fast p hp
  have hlen : (rows2P.drop P).length = P := by rw [List.length_drop, hrows2P_len]; omega
  have h1 := specListOk_getD p (rows2P.drop P) 0 r hok (hlen.symm ▸ hrP)
  have hgd : (rows2P.drop P).getD r ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + r) ((0 : Fin 6), (0 : Fin 6)) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [Nat.zero_add, hgd] at h1
  exact h1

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

lemma exists_testBit_of_ne_zero {x : ℕ} (hx : x ≠ 0) : ∃ r, x.testBit r = true := by
  by_contra h
  apply hx; apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.zero_testBit]
  cases hr : x.testBit r
  · rfl
  · exact absurd ⟨r, hr⟩ h

def withSep {α : Type} (x : ℕ) (k : ℕ → ℕ → α) : α :=
  frcT (Nat.mod x P60) (fun lo =>
  frcT (Nat.mod (Nat.shiftRight x P) P60) (fun hi =>
  frcT (Nat.land lo (Nat.xor M60 hi)) (fun s0 =>
  frcT (Nat.land (Nat.xor M60 lo) hi) (fun sA => k s0 sA))))

theorem withSep_eq {α : Type} (x : ℕ) (k : ℕ → ℕ → α) :
    withSep x k = k (nsep0 x) (nsepA x) := by
  simp [withSep, frcT_eq, nsep0, nsepA]

lemma lor_nsep0_nsepA (x : ℕ) : Nat.lor (nsep0 x) (nsepA x) = nsep1 x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [lor_eq, Nat.testBit_lor, testBit_nsep0, testBit_nsepA, testBit_nsep1]
  by_cases h : r < P <;> cases x.testBit r <;> cases x.testBit (P + r) <;> simp [h]

lemma land_nsep0_nsepA (x : ℕ) : Nat.land (nsep0 x) (nsepA x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [land_eq, Nat.testBit_land, testBit_nsep0, testBit_nsepA, Nat.zero_testBit]
  by_cases h : r < P <;> cases x.testBit r <;> cases x.testBit (P + r) <;> simp [h]

lemma nsep0_nneg (x : ℕ) : nsep0 (nneg x) = nsepA x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_nsep0, testBit_nsepA, nneg, xor_eq, Nat.testBit_xor, Nat.testBit_xor, testBit_M2, testBit_M2]
  by_cases h : r < P
  · have h1 : r < 2 * P := by omega
    have h2 : P + r < 2 * P := by omega
    cases x.testBit r <;> cases x.testBit (P + r) <;> simp [h, h1, h2]
  · simp [h]

lemma nsepA_nneg (x : ℕ) : nsepA (nneg x) = nsep0 x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_nsepA, testBit_nsep0, nneg, xor_eq, Nat.testBit_xor, Nat.testBit_xor, testBit_M2, testBit_M2]
  by_cases h : r < P
  · have h1 : r < 2 * P := by omega
    have h2 : P + r < 2 * P := by omega
    cases x.testBit r <;> cases x.testBit (P + r) <;> simp [h, h1, h2]
  · simp [h]

lemma nsep1_nneg (x : ℕ) : nsep1 (nneg x) = nsep1 x := by
  rw [← lor_nsep0_nsepA, nsep0_nneg, nsepA_nneg, lor_eq, Nat.or_comm, ← lor_eq, lor_nsep0_nsepA]

lemma nsep0_hi (x r : ℕ) (hr : P ≤ r) : (nsep0 x).testBit r = false := by
  rw [testBit_nsep0]
  have h : ¬ r < P := by omega
  simp [h]

lemma nsepA_hi (x r : ℕ) (hr : P ≤ r) : (nsepA x).testBit r = false := by
  rw [testBit_nsepA]
  have h : ¬ r < P := by omega
  simp [h]

lemma nsep1_land_false {r a b : ℕ} (ha : (nsep1 a).testBit r = false) (hb : (nsep1 b).testBit r = false) :
    (nsep1 (Nat.land a b)).testBit r = false := by
  rw [testBit_nsep1] at ha hb ⊢
  by_cases h : r < P
  · simp only [h, decide_true, Bool.true_and, land_eq, Nat.testBit_land] at ha hb ⊢
    revert ha hb
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp
  · simp [h]

lemma nsep1_lor_false {r a b : ℕ} (ha : (nsep1 a).testBit r = false) (hb : (nsep1 b).testBit r = false) :
    (nsep1 (Nat.lor a b)).testBit r = false := by
  rw [testBit_nsep1] at ha hb ⊢
  by_cases h : r < P
  · simp only [h, decide_true, Bool.true_and, lor_eq, Nat.testBit_lor] at ha hb ⊢
    revert ha hb
    cases a.testBit r <;> cases a.testBit (P + r) <;> cases b.testBit r <;> cases b.testBit (P + r) <;> simp
  · simp [h]

def sepPair (w : ℕ) : ℕ × ℕ := (nsep0 w, nsepA w)

def goodPairs (ps : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ ps, Nat.land p.1 p.2 = 0 ∧ ∀ r, P ≤ r → p.1.testBit r = false ∧ p.2.testBit r = false

lemma goodPairs_map_sepPair (ws : List ℕ) : goodPairs (ws.map sepPair) := by
  intro p hp
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨land_nsep0_nsepA w, fun r hr => ⟨nsep0_hi w r hr, nsepA_hi w r hr⟩⟩

def disjExists : List (ℕ × ℕ) → ℕ → Prop
  | [], cov => cov = M60
  | p :: tl, cov => disjExists tl (Nat.lor cov p.1) ∨ disjExists tl (Nat.lor cov p.2)

lemma disjExists_perm {ps1 ps2 : List (ℕ × ℕ)} (hp : ps1.Perm ps2) :
    ∀ cov, disjExists ps1 cov ↔ disjExists ps2 cov := by
  induction hp with
  | nil => intro _; rfl
  | cons x _ ih =>
    intro cov; simp only [disjExists, ih]
  | swap x y l =>
    intro cov
    have hcomm : ∀ (a b c : ℕ), Nat.lor (Nat.lor a b) c = Nat.lor (Nat.lor a c) b := by
      intro a b c; simp only [lor_eq, Nat.or_assoc]; congr 1; exact Nat.or_comm b c
    simp only [disjExists, hcomm]; tauto
  | trans _ _ ih1 ih2 => intro cov; exact (ih1 cov).trans (ih2 cov)

lemma disjExists_swap (w0 wA : ℕ) (tl : List (ℕ × ℕ)) (cov : ℕ) :
    disjExists ((wA, w0) :: tl) cov ↔ disjExists ((w0, wA) :: tl) cov := by
  simp only [disjExists]; exact Or.comm

lemma lor_M60_of_hi {x : ℕ} (hx : ∀ r, P ≤ r → x.testBit r = false) : Nat.lor M60 x = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [lor_eq, Nat.testBit_lor, testBit_M60]
  by_cases h : r < P
  · simp [h]
  · simp [h, hx r (Nat.le_of_not_lt h)]

lemma disjExists_M60 : ∀ (ps : List (ℕ × ℕ)), goodPairs ps → disjExists ps M60 := by
  intro ps; induction ps with
  | nil => intro _; rfl
  | cons p tl ih =>
    intro hg
    have hp := hg p (by simp)
    have htl : goodPairs tl := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    left
    rw [lor_M60_of_hi (fun r hr => (hp.2 r hr).1)]
    exact ih htl

lemma disjExists_mono_cov : ∀ (ps : List (ℕ × ℕ)) (c1 c2 : ℕ),
    (∀ r, c1.testBit r = true → c2.testBit r = true) →
    (∀ r, P ≤ r → c2.testBit r = false) →
    disjExists ps c1 → disjExists ps c2 := by
  intro ps; induction ps with
  | nil =>
    intro c1 c2 hsub hhi h1
    change c1 = M60 at h1; subst h1
    change c2 = M60
    apply Nat.eq_of_testBit_eq; intro r
    rw [testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true]
      exact hsub r (by rw [testBit_M60]; simp [hr])
    · simp only [hr, decide_false]
      exact hhi r (Nat.le_of_not_lt hr)
  | cons p tl ih =>
    intro c1 c2 hsub hhi h1
    rcases h1 with h | h
    · left; refine ih _ _ (fun r hr => ?_) (fun r hr => ?_) h
      · rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hr ⊢
        rcases hr with hr1 | hr2
        · exact Or.inl (hsub r hr1)
        · exact Or.inr hr2
      · rw [lor_eq, Nat.testBit_lor, hhi r hr, Bool.false_or]
        have hhi1 : ∀ (q : List (ℕ × ℕ)) (c : ℕ), disjExists q c → ∀ k, P ≤ k → c.testBit k = false := by
          intro q; induction q with
          | nil => intro c hc k hk; change c = M60 at hc; subst hc; rw [testBit_M60]; simp; omega
          | cons a as iha =>
            intro c hc k hk
            rcases hc with hl | hr'
            · have := iha _ hl k hk; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_false_iff] at this; exact this.1
            · have := iha _ hr' k hk; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_false_iff] at this; exact this.1
        have := hhi1 tl _ h r hr
        rw [lor_eq, Nat.testBit_lor, Bool.or_eq_false_iff] at this
        exact this.2
    · right; refine ih _ _ (fun r hr => ?_) (fun r hr => ?_) h
      · rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hr ⊢
        rcases hr with hr1 | hr2
        · exact Or.inl (hsub r hr1)
        · exact Or.inr hr2
      · rw [lor_eq, Nat.testBit_lor, hhi r hr, Bool.false_or]
        have hhi1 : ∀ (q : List (ℕ × ℕ)) (c : ℕ), disjExists q c → ∀ k, P ≤ k → c.testBit k = false := by
          intro q; induction q with
          | nil => intro c hc k hk; change c = M60 at hc; subst hc; rw [testBit_M60]; simp; omega
          | cons a as iha =>
            intro c hc k hk
            rcases hc with hl | hr'
            · have := iha _ hl k hk; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_false_iff] at this; exact this.1
            · have := iha _ hr' k hk; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_false_iff] at this; exact this.1
        have := hhi1 tl _ h r hr
        rw [lor_eq, Nat.testBit_lor, Bool.or_eq_false_iff] at this
        exact this.2

def all0Of : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: tl => Nat.lor p.1 (all0Of tl)

def all1Of : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: tl => Nat.lor (Nat.lor p.1 p.2) (all1Of tl)

lemma testBit_all0Of (ps : List (ℕ × ℕ)) (r : ℕ) :
    (all0Of ps).testBit r = ps.any (fun p => p.1.testBit r) := by
  induction ps with
  | nil => simp [all0Of]
  | cons p tl ih => simp [all0Of, ih]

lemma testBit_all1Of (ps : List (ℕ × ℕ)) (r : ℕ) :
    (all1Of ps).testBit r = ps.any (fun p => p.1.testBit r || p.2.testBit r) := by
  induction ps with
  | nil => simp [all1Of]
  | cons p tl ih => simp [all1Of, ih]

lemma disjExists_of_all0 {ps : List (ℕ × ℕ)} {cov : ℕ} (h : Nat.lor cov (all0Of ps) = M60) :
    disjExists ps cov := by
  induction ps generalizing cov with
  | nil => simpa [disjExists, all0Of, lor_eq] using h
  | cons p tl ih =>
    left; apply ih
    simpa [all0Of, lor_eq, Nat.or_assoc] using h

lemma disjExists_all1_M60 : ∀ (ps : List (ℕ × ℕ)) (cov : ℕ),
    goodPairs ps → disjExists ps cov → Nat.lor cov (all1Of ps) = M60 := by
  intro ps; induction ps with
  | nil => intro cov _ h; simpa [disjExists, all1Of, lor_eq] using h
  | cons p tl ih =>
    intro cov hg h
    have hp := hg p (by simp)
    have htl : goodPairs tl := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have hhi_p : ∀ r, P ≤ r → (Nat.lor p.1 p.2).testBit r = false := fun r hr => by
      rw [lor_eq, Nat.testBit_lor, (hp.2 r hr).1, (hp.2 r hr).2]; rfl
    rcases h with h1 | h2
    · have ht := ih _ htl h1
      have heq : Nat.lor cov (all1Of (p :: tl)) = Nat.lor (Nat.lor (Nat.lor cov p.1) (all1Of tl)) p.2 := by
        simp only [all1Of, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
        simp only [Nat.testBit_lor]; cases cov.testBit r <;> cases p.1.testBit r <;> cases p.2.testBit r <;> cases (all1Of tl).testBit r <;> rfl
      rw [heq, ht, lor_M60_of_hi (fun r hr => (hp.2 r hr).2)]
    · have ht := ih _ htl h2
      have heq : Nat.lor cov (all1Of (p :: tl)) = Nat.lor (Nat.lor (Nat.lor cov p.2) (all1Of tl)) p.1 := by
        simp only [all1Of, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
        simp only [Nat.testBit_lor]; cases cov.testBit r <;> cases p.1.testBit r <;> cases p.2.testBit r <;> cases (all1Of tl).testBit r <;> rfl
      rw [heq, ht, lor_M60_of_hi (fun r hr => (hp.2 r hr).1)]

lemma disjExists_bit_cov : ∀ (ps : List (ℕ × ℕ)) (cov : ℕ),
    disjExists ps cov → ∀ r < P, cov.testBit r = true ∨ ∃ p ∈ ps, (Nat.lor p.1 p.2).testBit r = true := by
  intro ps; induction ps with
  | nil =>
    intro cov h r hr; change cov = M60 at h; subst h
    left; rw [testBit_M60]; simp [hr]
  | cons p tl ih =>
    intro cov h r hr
    rcases h with h1 | h2
    · rcases ih _ h1 r hr with hc | ⟨q, hq, hqb⟩
      · rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hc
        rcases hc with hc1 | hp1
        · exact Or.inl hc1
        · exact Or.inr ⟨p, by simp, by rw [lor_eq, Nat.testBit_lor, hp1]; simp⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqb⟩
    · rcases ih _ h2 r hr with hc | ⟨q, hq, hqb⟩
      · rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hc
        rcases hc with hc1 | hp2
        · exact Or.inl hc1
        · exact Or.inr ⟨p, by simp, by rw [lor_eq, Nat.testBit_lor, hp2]; simp⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqb⟩

def disjPass1 (ps : List (ℕ × ℕ)) (all0 z1 z2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun all0 z1 z2 => k all0 z1 z2)
    (fun p _ ih all0 z1 z2 =>
      frc (Nat.lor p.1 p.2) (fun s1 =>
      frc (Nat.lor all0 p.1) (fun all0' =>
      frc (Nat.lor z2 (Nat.land z1 s1)) (fun z2' =>
      frc (Nat.lor z1 s1) (fun z1' => ih all0' z1' z2')))))
    ps all0 z1 z2

def disjPass2 (U1 : ℕ) (ps : List (ℕ × ℕ)) (cov free1 : ℕ) (free : List (ℕ × ℕ × ℕ))
    (k : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool)
    (fun cov free1 free => k cov free1 free)
    (fun p _ ih cov free1 free =>
      let z0 := Nat.beq (Nat.land U1 p.1) 0
      let zA := Nat.beq (Nat.land U1 p.2) 0
      Bool.rec
        (Bool.rec false (ih (Nat.lor cov p.1) free1 free) zA)
        (Bool.rec
          (ih (Nat.lor cov p.2) free1 free)
          (frc (Nat.lor free1 (Nat.lor p.1 p.2)) (fun free1' =>
            ih cov free1' ((p.1, p.2, free1) :: free)))
          zA)
        z0)
    ps cov free1 free

def disjBack (free : List (ℕ × ℕ × ℕ)) (cov : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → Bool)
    (fun cov => Nat.beq cov M60)
    (fun t _ ih cov =>
      Bool.rec
        (frc (Nat.lor cov t.1) (fun c0 =>
         frc (Nat.lor cov t.2.1) (fun cA =>
         let sf := t.2.2
         Bool.rec
           (Bool.rec
             (orB
               (Bool.rec false (ih c0) (Nat.beq (Nat.lor c0 sf) M60))
               (Bool.rec false (ih cA) (Nat.beq (Nat.lor cA sf) M60)))
             (Bool.rec false (ih c0) (Nat.beq (Nat.lor c0 sf) M60))
             (Nat.beq cA cov))
           (Bool.rec false (ih cA) (Nat.beq (Nat.lor cA sf) M60))
           (Nat.beq c0 cov))))
        true (Nat.beq cov M60))
    free cov

def disjPairFast (ps : List (ℕ × ℕ)) : Bool :=
  disjPass1 ps 0 0 0 (fun all0 z1 z2 =>
    Bool.rec
      (Bool.rec false
        (frc (Nat.land z1 (Nat.xor M60 z2)) (fun U1 =>
          disjPass2 U1 ps 0 0 [] (fun cov free1 free =>
            Bool.rec
              (Bool.rec false (disjBack free cov) (Nat.beq (Nat.lor cov free1) M60))
              true (Nat.beq cov M60))))
        (Nat.beq z1 M60))
      true (Nat.beq all0 M60))

def disjPair (ws : List ℕ) : Bool := disjPairFast (ws.map sepPair)

def cnt1 (r : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  ps.countP (fun p => (Nat.lor p.1 p.2).testBit r)

lemma disjPass1_spec (ps : List (ℕ × ℕ)) (k : ℕ → ℕ → ℕ → Bool) :
    ∀ (all0 z1 z2 : ℕ) (acc : ℕ → ℕ),
      (∀ r, z1.testBit r = decide (1 ≤ acc r)) →
      (∀ r, z2.testBit r = decide (2 ≤ acc r)) →
      ∃ z1' z2',
        disjPass1 ps all0 z1 z2 k = k (Nat.lor all0 (all0Of ps)) z1' z2' ∧
        (∀ r, z1'.testBit r = decide (1 ≤ acc r + cnt1 r ps)) ∧
        (∀ r, z2'.testBit r = decide (2 ≤ acc r + cnt1 r ps)) := by
  induction ps with
  | nil =>
    intro all0 z1 z2 acc hz1 hz2
    refine ⟨z1, z2, ?_, ?_, ?_⟩
    · simp [disjPass1, all0Of]
    · intro r; simp [cnt1, hz1]
    · intro r; simp [cnt1, hz2]
  | cons p tl ih =>
    intro all0 z1 z2 acc hz1 hz2
    let s1 := Nat.lor p.1 p.2
    let acc' := fun r => acc r + (s1.testBit r).toNat
    have hz1' : ∀ r, (Nat.lor z1 s1).testBit r = decide (1 ≤ acc' r) := by
      intro r; rw [lor_eq, Nat.testBit_lor, hz1 r]
      cases hb : s1.testBit r <;> simp [acc', hb]
    have hz2' : ∀ r, (Nat.lor z2 (Nat.land z1 s1)).testBit r = decide (2 ≤ acc' r) := by
      intro r; rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, hz1 r, hz2 r]
      cases hb : s1.testBit r
      · simp [acc', hb]
      · simp only [acc', hb, Bool.toNat_true, Bool.and_true]
        cases acc r with | zero => simp | succ n => cases n <;> simp
    obtain ⟨z1f, z2f, heq, h1, h2⟩ := ih (Nat.lor all0 p.1) (Nat.lor z1 s1) (Nat.lor z2 (Nat.land z1 s1)) acc' hz1' hz2'
    refine ⟨z1f, z2f, ?_, ?_, ?_⟩
    · change frc s1 (fun s1v => frc (Nat.lor all0 p.1) (fun a' => frc (Nat.lor z2 (Nat.land z1 s1v)) (fun z2v =>
        frc (Nat.lor z1 s1v) (fun z1v => disjPass1 tl a' z1v z2v k)))) = _
      simp only [frc_eq]; rw [heq]
      congr 1; simp only [all0Of, lor_eq, Nat.or_assoc]
    · intro r
      have hc : cnt1 r (p :: tl) = (s1.testBit r).toNat + cnt1 r tl := by
        unfold cnt1; rw [List.countP_cons]
        change (tl.countP _) + (if s1.testBit r = true then 1 else 0) = (s1.testBit r).toNat + (tl.countP _)
        cases s1.testBit r <;> simp [Nat.add_comm]
      rw [h1 r, hc]; simp only [acc', Nat.add_assoc]
    · intro r
      have hc : cnt1 r (p :: tl) = (s1.testBit r).toNat + cnt1 r tl := by
        unfold cnt1; rw [List.countP_cons]
        change (tl.countP _) + (if s1.testBit r = true then 1 else 0) = (s1.testBit r).toNat + (tl.countP _)
        cases s1.testBit r <;> simp [Nat.add_comm]
      rw [h2 r, hc]; simp only [acc', Nat.add_assoc]

def sufValid : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | t :: tl => t.2.2 = all1Of (tl.map fun x => (x.1, x.2.1)) ∧ sufValid tl

lemma disjBack_iff : ∀ (free : List (ℕ × ℕ × ℕ)),
    goodPairs (free.map fun t => (t.1, t.2.1)) →
    sufValid free →
    ∀ (cov : ℕ), (∀ r, P ≤ r → cov.testBit r = false) →
      (disjBack free cov = true ↔ disjExists (free.map fun t => (t.1, t.2.1)) cov) := by
  intro free; induction free with
  | nil =>
    intro _ _ cov _
    simp [disjBack, disjExists]
  | cons t tl ih =>
    intro hg hts cov hcov_hi
    have ht_good := hg (t.1, t.2.1) (by simp)
    have htl_good : goodPairs (tl.map fun x => (x.1, x.2.1)) := fun q hq => hg q (List.mem_cons_of_mem _ hq)
    have hsf_eq : t.2.2 = all1Of (tl.map fun x => (x.1, x.2.1)) := hts.1
    have hih := ih htl_good hts.2
    have hhi0 : ∀ r, P ≤ r → (Nat.lor cov t.1).testBit r = false := fun r hr => by
      rw [lor_eq, Nat.testBit_lor, hcov_hi r hr, (ht_good.2 r hr).1]; rfl
    have hhiA : ∀ r, P ≤ r → (Nat.lor cov t.2.1).testBit r = false := fun r hr => by
      rw [lor_eq, Nat.testBit_lor, hcov_hi r hr, (ht_good.2 r hr).2]; rfl
    change Bool.rec
      (frc (Nat.lor cov t.1) (fun c0 => frc (Nat.lor cov t.2.1) (fun cA =>
        Bool.rec
          (Bool.rec
            (orB
              (Bool.rec false (disjBack tl c0) (Nat.beq (Nat.lor c0 t.2.2) M60))
              (Bool.rec false (disjBack tl cA) (Nat.beq (Nat.lor cA t.2.2) M60)))
            (Bool.rec false (disjBack tl c0) (Nat.beq (Nat.lor c0 t.2.2) M60))
            (Nat.beq cA cov))
          (Bool.rec false (disjBack tl cA) (Nat.beq (Nat.lor cA t.2.2) M60))
          (Nat.beq c0 cov))))
      true (Nat.beq cov M60) = true ↔ _
    simp only [frc_eq, brec, List.map_cons, disjExists]
    by_cases hdone : Nat.beq cov M60 = true
    · simp only [hdone, ↓reduceIte, true_iff]
      have hcm : cov = M60 := Nat.beq_eq.mp hdone
      subst hcm; exact disjExists_M60 ((t :: tl).map fun x => (x.1, x.2.1)) hg
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hbr0 : (if Nat.beq (Nat.lor (Nat.lor cov t.1) t.2.2) M60 = true then disjBack tl (Nat.lor cov t.1) else false) = true ↔
          disjExists (tl.map fun x => (x.1, x.2.1)) (Nat.lor cov t.1) := by
        by_cases hsf : Nat.beq (Nat.lor (Nat.lor cov t.1) t.2.2) M60 = true
        · simp only [hsf, ↓reduceIte]; exact hih _ hhi0
        · simp only [hsf, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro hex; exact hsf (Nat.beq_eq.mpr (hsf_eq ▸ disjExists_all1_M60 _ _ htl_good hex))
      have hbrA : (if Nat.beq (Nat.lor (Nat.lor cov t.2.1) t.2.2) M60 = true then disjBack tl (Nat.lor cov t.2.1) else false) = true ↔
          disjExists (tl.map fun x => (x.1, x.2.1)) (Nat.lor cov t.2.1) := by
        by_cases hsf : Nat.beq (Nat.lor (Nat.lor cov t.2.1) t.2.2) M60 = true
        · simp only [hsf, ↓reduceIte]; exact hih _ hhiA
        · simp only [hsf, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro hex; exact hsf (Nat.beq_eq.mpr (hsf_eq ▸ disjExists_all1_M60 _ _ htl_good hex))
      by_cases hc0 : Nat.beq (Nat.lor cov t.1) cov = true
      · simp only [hc0, ↓reduceIte, hbrA]
        have heq0 : Nat.lor cov t.1 = cov := Nat.beq_eq.mp hc0
        constructor
        · exact Or.inr
        · rintro (h | h)
          · rw [heq0] at h
            exact disjExists_mono_cov _ cov (Nat.lor cov t.2.1)
              (fun r hr => by rw [lor_eq, Nat.testBit_lor, hr]; rfl) hhiA h
          · exact h
      · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
        by_cases hcA : Nat.beq (Nat.lor cov t.2.1) cov = true
        · simp only [hcA, ↓reduceIte, hbr0]
          have heqA : Nat.lor cov t.2.1 = cov := Nat.beq_eq.mp hcA
          constructor
          · exact Or.inl
          · rintro (h | h)
            · exact h
            · rw [heqA] at h
              exact disjExists_mono_cov _ cov (Nat.lor cov t.1)
                (fun r hr => by rw [lor_eq, Nat.testBit_lor, hr]; rfl) hhi0 h
        · simp only [hcA, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true, hbr0, hbrA]

lemma disjPass2_spec (U1 : ℕ) (ps : List (ℕ × ℕ))
    (hU1 : ∀ r, U1.testBit r = true → r < P ∧ cnt1 r ps = 1)
    (k : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool)
    (hk : ∀ cov free1 free,
      goodPairs (free.map fun t => (t.1, t.2.1)) →
      free1 = all1Of (free.map fun t => (t.1, t.2.1)) →
      sufValid free →
      (∀ r, P ≤ r → cov.testBit r = false) →
      (k cov free1 free = true ↔ disjExists (free.map fun t => (t.1, t.2.1)) cov)) :
    ∀ (pre rem : List (ℕ × ℕ)) (cov free1 : ℕ) (free : List (ℕ × ℕ × ℕ)),
      ps = pre ++ rem →
      goodPairs ps →
      goodPairs (free.map fun t => (t.1, t.2.1)) →
      free1 = all1Of (free.map fun t => (t.1, t.2.1)) →
      sufValid free →
      (∀ r, P ≤ r → cov.testBit r = false) →
      (∀ r, cov.testBit r = true → ∃ q ∈ pre, (Nat.lor q.1 q.2).testBit r = true) →
      (∀ q ∈ free.map fun t => (t.1, t.2.1), q ∈ pre) →
      (disjExists ps 0 ↔ disjExists ((free.map fun t => (t.1, t.2.1)) ++ rem) cov) →
      (disjPass2 U1 rem cov free1 free k = true ↔ disjExists ps 0) := by
  intro pre rem; induction rem generalizing pre with
  | nil =>
    intro cov free1 free _ _ hfg hf1 hfts hcov_hi _ _ hiff
    simp only [List.append_nil] at hiff
    change k cov free1 free = true ↔ disjExists ps 0
    exact (hk cov free1 free hfg hf1 hfts hcov_hi).trans hiff.symm
  | cons p tl ih =>
    intro cov free1 free hps hg hfg hf1 hfts hcov_hi hcov_pre hfree_pre hiff
    have hp_mem : p ∈ ps := hps ▸ by simp
    have hp_good := hg p hp_mem
    have hno_other : ∀ r, U1.testBit r = true → (Nat.lor p.1 p.2).testBit r = true →
        r < P ∧ cov.testBit r = false ∧ ∀ q ∈ (free.map fun t => (t.1, t.2.1)) ++ tl, (Nat.lor q.1 q.2).testBit r = false := by
      intro r hUr hpr
      obtain ⟨hrP, hcnt⟩ := hU1 r hUr
      have hcnt_split : cnt1 r pre + ((Nat.lor p.1 p.2).testBit r).toNat + cnt1 r tl = 1 := by
        rw [← hcnt, hps]; unfold cnt1; rw [List.countP_append, List.countP_cons, hpr]; simp; omega
      rw [hpr] at hcnt_split; simp only [Bool.toNat_true] at hcnt_split
      have hpre0 : cnt1 r pre = 0 := by omega
      have htl0 : cnt1 r tl = 0 := by omega
      have hall_pre : ∀ q ∈ pre, (Nat.lor q.1 q.2).testBit r = false := by
        intro q hq; exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hpre0 q hq)
      have hall_tl : ∀ q ∈ tl, (Nat.lor q.1 q.2).testBit r = false := by
        intro q hq; exact Bool.eq_false_iff.mpr (List.countP_eq_zero.mp htl0 q hq)
      refine ⟨hrP, ?_, ?_⟩
      · cases hc : cov.testBit r
        · rfl
        · obtain ⟨q, hq, hqb⟩ := hcov_pre r hc
          rw [hall_pre q hq] at hqb; exact Bool.noConfusion hqb
      · intro q hq
        rcases List.mem_append.mp hq with hqf | hqt
        · exact hall_pre q (hfree_pre q hqf)
        · exact hall_tl q hqt
    have hperm_p : ((free.map fun t => (t.1, t.2.1)) ++ (p :: tl)).Perm (p :: ((free.map fun t => (t.1, t.2.1)) ++ tl)) :=
      List.perm_middle
    have hiff_p : disjExists ps 0 ↔
        (disjExists ((free.map fun t => (t.1, t.2.1)) ++ tl) (Nat.lor cov p.1) ∨
         disjExists ((free.map fun t => (t.1, t.2.1)) ++ tl) (Nat.lor cov p.2)) := by
      rw [hiff, disjExists_perm hperm_p]; rfl
    have hfail_p2 : Nat.beq (Nat.land U1 p.1) 0 = false →
        ¬ disjExists ((free.map fun t => (t.1, t.2.1)) ++ tl) (Nat.lor cov p.2) := by
      intro hne hex
      have hne0 : Nat.land U1 p.1 ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hne; exact Bool.noConfusion hne
      obtain ⟨r, hr⟩ := exists_testBit_of_ne_zero hne0
      rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hr
      obtain ⟨hrP, hcov_f, hrest_f⟩ := hno_other r hr.1 (by rw [lor_eq, Nat.testBit_lor, hr.2]; rfl)
      have hp2_f : p.2.testBit r = false := by
        have h0 := congrArg (fun x => x.testBit r) hp_good.1
        rw [land_eq, Nat.testBit_land, hr.2, Bool.true_and, Nat.zero_testBit] at h0; exact h0
      rcases disjExists_bit_cov _ _ hex r hrP with hc | ⟨q, hq, hqb⟩
      · rw [lor_eq, Nat.testBit_lor, hcov_f, hp2_f] at hc; exact Bool.noConfusion hc
      · rw [hrest_f q hq] at hqb; exact Bool.noConfusion hqb
    have hfail_p1 : Nat.beq (Nat.land U1 p.2) 0 = false →
        ¬ disjExists ((free.map fun t => (t.1, t.2.1)) ++ tl) (Nat.lor cov p.1) := by
      intro hne hex
      have hne0 : Nat.land U1 p.2 ≠ 0 := fun h => by rw [Nat.beq_eq.mpr h] at hne; exact Bool.noConfusion hne
      obtain ⟨r, hr⟩ := exists_testBit_of_ne_zero hne0
      rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hr
      obtain ⟨hrP, hcov_f, hrest_f⟩ := hno_other r hr.1 (by rw [lor_eq, Nat.testBit_lor, hr.2]; simp)
      have hp1_f : p.1.testBit r = false := by
        have h0 := congrArg (fun x => x.testBit r) hp_good.1
        rw [land_eq, Nat.testBit_land, hr.2, Bool.and_true, Nat.zero_testBit] at h0; exact h0
      rcases disjExists_bit_cov _ _ hex r hrP with hc | ⟨q, hq, hqb⟩
      · rw [lor_eq, Nat.testBit_lor, hcov_f, hp1_f] at hc; exact Bool.noConfusion hc
      · rw [hrest_f q hq] at hqb; exact Bool.noConfusion hqb
    have hps' : ps = (pre ++ [p]) ++ tl := by simp [hps]
    change Bool.rec
      (Bool.rec false (disjPass2 U1 tl (Nat.lor cov p.1) free1 free k) (Nat.beq (Nat.land U1 p.2) 0))
      (Bool.rec
        (disjPass2 U1 tl (Nat.lor cov p.2) free1 free k)
        (frc (Nat.lor free1 (Nat.lor p.1 p.2)) (fun free1' =>
          disjPass2 U1 tl cov free1' ((p.1, p.2, free1) :: free) k))
        (Nat.beq (Nat.land U1 p.2) 0))
      (Nat.beq (Nat.land U1 p.1) 0) = true ↔ disjExists ps 0
    simp only [brec, frc_eq]
    cases hz0 : Nat.beq (Nat.land U1 p.1) 0 <;> cases hzA : Nat.beq (Nat.land U1 p.2) 0
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro h; rcases hiff_p.mp h with h1 | h2
      · exact hfail_p1 hzA h1
      · exact hfail_p2 hz0 h2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hiff' : disjExists ps 0 ↔ disjExists ((free.map fun t => (t.1, t.2.1)) ++ tl) (Nat.lor cov p.1) := by
        rw [hiff_p]; exact ⟨fun h => h.resolve_right (hfail_p2 hz0), Or.inl⟩
      exact ih (pre ++ [p]) (Nat.lor cov p.1) free1 free hps' hg hfg hf1 hfts
        (fun r hr => by rw [lor_eq, Nat.testBit_lor, hcov_hi r hr, (hp_good.2 r hr).1]; rfl)
        (fun r hr => by
          rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hr
          rcases hr with hc | hp1
          · obtain ⟨q, hq, hqb⟩ := hcov_pre r hc; exact ⟨q, List.mem_append_left _ hq, hqb⟩
          · exact ⟨p, by simp, by rw [lor_eq, Nat.testBit_lor, hp1]; rfl⟩)
        (fun q hq => List.mem_append_left _ (hfree_pre q hq)) hiff'
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hiff' : disjExists ps 0 ↔ disjExists ((free.map fun t => (t.1, t.2.1)) ++ tl) (Nat.lor cov p.2) := by
        rw [hiff_p]; exact ⟨fun h => h.resolve_left (hfail_p1 hzA), Or.inr⟩
      exact ih (pre ++ [p]) (Nat.lor cov p.2) free1 free hps' hg hfg hf1 hfts
        (fun r hr => by rw [lor_eq, Nat.testBit_lor, hcov_hi r hr, (hp_good.2 r hr).2]; rfl)
        (fun r hr => by
          rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hr
          rcases hr with hc | hp2
          · obtain ⟨q, hq, hqb⟩ := hcov_pre r hc; exact ⟨q, List.mem_append_left _ hq, hqb⟩
          · exact ⟨p, by simp, by rw [lor_eq, Nat.testBit_lor, hp2]; simp⟩)
        (fun q hq => List.mem_append_left _ (hfree_pre q hq)) hiff'
    · simp only [↓reduceIte]
      have hfg' : goodPairs (((p.1, p.2, free1) :: free).map fun t => (t.1, t.2.1)) := by
        intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp_good
        · exact hfg q hq'
      have hf1' : Nat.lor free1 (Nat.lor p.1 p.2) = all1Of (((p.1, p.2, free1) :: free).map fun t => (t.1, t.2.1)) := by
        simp only [List.map_cons, all1Of, hf1, lor_eq, Nat.or_comm]
      have hfts' : sufValid ((p.1, p.2, free1) :: free) := ⟨hf1, hfts⟩
      have hiff' : disjExists ps 0 ↔ disjExists ((((p.1, p.2, free1) :: free).map fun t => (t.1, t.2.1)) ++ tl) cov := by
        rw [hiff]; exact disjExists_perm hperm_p cov
      exact ih (pre ++ [p]) cov (Nat.lor free1 (Nat.lor p.1 p.2)) ((p.1, p.2, free1) :: free) hps' hg hfg' hf1' hfts'
        hcov_hi (fun r hr => let ⟨q, hq, hb⟩ := hcov_pre r hr; ⟨q, List.mem_append_left _ hq, hb⟩)
        (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp
          · exact List.mem_append_left _ (hfree_pre q hq')) hiff'

theorem disjPairFast_iff {ps : List (ℕ × ℕ)} (hg : goodPairs ps) :
    disjPairFast ps = true ↔ disjExists ps 0 := by
  unfold disjPairFast
  obtain ⟨z1, z2, heq, hz1, hz2⟩ := disjPass1_spec ps _ 0 0 0 (fun _ => 0) (by simp) (by simp)
  rw [heq]; simp only [lor_eq, Nat.zero_or, brec, frc_eq]
  by_cases h0 : Nat.beq (all0Of ps) M60 = true
  · simp only [h0, ↓reduceIte, true_iff]
    exact disjExists_of_all0 (by simpa [lor_eq] using Nat.beq_eq.mp h0)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hz1_eq : z1 = all1Of ps := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [hz1 r, testBit_all1Of]; simp only [Nat.zero_add, cnt1]
      cases h : ps.any (fun p => p.1.testBit r || p.2.testBit r)
      · simp only [decide_eq_false_iff_not, Nat.not_le, Nat.lt_one_iff]
        rw [List.countP_eq_zero]; intro p hp
        have h' := List.any_eq_false.mp h p hp
        simp [h']
      · simp only [decide_eq_true_eq]
        obtain ⟨p, hp, hpb⟩ := List.any_eq_true.mp h
        have hpos : 0 < ps.countP (fun p => (Nat.lor p.1 p.2).testBit r) :=
          List.countP_pos_iff.mpr ⟨p, hp, by simpa [lor_eq] using hpb⟩
        omega
    by_cases hz1m : Nat.beq z1 M60 = true
    · simp only [hz1m, ↓reduceIte]
      have hU1 : ∀ r, (Nat.land z1 (Nat.xor M60 z2)).testBit r = true → r < P ∧ cnt1 r ps = 1 := by
        intro r hr
        rw [land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, testBit_M60, hz1 r, hz2 r] at hr
        simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hr
        have hlt : r < P := by
          by_contra hnl
          have hz1f : (all1Of ps).testBit r = false := by
            rw [testBit_all1Of]; rw [List.any_eq_false]; intro p hp
            have hhi := (hg p hp).2 r (Nat.le_of_not_lt hnl)
            simp [hhi.1, hhi.2]
          have hc0 : z1.testBit r = false := hz1_eq ▸ hz1f
          rw [hz1 r] at hc0; simp only [Nat.zero_add, decide_eq_false_iff_not] at hc0; omega
        have hlt2 : ¬ 2 ≤ cnt1 r ps := by
          intro h2; simp [hlt, h2] at hr
        exact ⟨hlt, by omega⟩
      have hk : ∀ cov free1 free,
          goodPairs (free.map fun t => (t.1, t.2.1)) →
          free1 = all1Of (free.map fun t => (t.1, t.2.1)) →
          sufValid free →
          (∀ r, P ≤ r → cov.testBit r = false) →
          ((if Nat.beq cov M60 = true then true
            else if Nat.beq (cov ||| free1) M60 = true then disjBack free cov else false) = true ↔
            disjExists (free.map fun t => (t.1, t.2.1)) cov) := by
        intro cov free1 free hfg hf1 hfts hcov_hi
        by_cases hdone : Nat.beq cov M60 = true
        · simp only [hdone, ↓reduceIte, true_iff]
          exact (Nat.beq_eq.mp hdone) ▸ disjExists_M60 _ hfg
        · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
          by_cases hcf : Nat.beq (cov ||| free1) M60 = true
          · simp only [hcf, ↓reduceIte]
            exact disjBack_iff free hfg hfts cov hcov_hi
          · simp only [hcf, Bool.false_eq_true, ↓reduceIte, false_iff]
            intro hex
            have hm := hf1 ▸ disjExists_all1_M60 _ _ hfg hex
            rw [lor_eq] at hm
            exact hcf (Nat.beq_eq.mpr hm)
      exact disjPass2_spec (Nat.land z1 (Nat.xor M60 z2)) ps hU1 _ hk [] ps 0 0 [] rfl hg
        (by intro _ h; simp at h) rfl trivial
        (by simp) (by simp) (by simp) (by rfl)
    · simp only [hz1m, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hex
      have := disjExists_all1_M60 ps 0 hg hex
      rw [lor_eq, Nat.zero_or, ← hz1_eq] at this
      exact hz1m (Nat.beq_eq.mpr this)

lemma disjPairFast_perm {ps1 ps2 : List (ℕ × ℕ)} (hg1 : goodPairs ps1) (hp : ps1.Perm ps2) :
    disjPairFast ps1 = disjPairFast ps2 := by
  have hg2 : goodPairs ps2 := fun p hm => hg1 p (hp.mem_iff.mpr hm)
  cases h1 : disjPairFast ps1 <;> cases h2 : disjPairFast ps2
  · rfl
  · exfalso; have := (disjPairFast_iff hg1).mpr ((disjExists_perm hp 0).mpr ((disjPairFast_iff hg2).mp h2)); rw [h1] at this; exact Bool.noConfusion this
  · exfalso; have := (disjPairFast_iff hg2).mpr ((disjExists_perm hp 0).mp ((disjPairFast_iff hg1).mp h1)); rw [h2] at this; exact Bool.noConfusion this
  · rfl

lemma disjExists_of_split : ∀ (ws : List ℕ), ws.Nodup →
    ∀ (R S : Finset ℕ) (cov : ℕ),
      R ⊆ ws.toFinset → S ⊆ ws.toFinset → Disjoint R S →
      (∀ r < P, cov.testBit r = true ∨
        (∃ w ∈ R, (nsep0 w).testBit r = true) ∨ (∃ w ∈ S, (nsepA w).testBit r = true)) →
      (∀ r, P ≤ r → cov.testBit r = false) →
      disjExists (ws.map sepPair) cov := by
  intro ws; induction ws with
  | nil =>
    intro _ R S cov hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change cov = M60
    apply Nat.eq_of_testBit_eq; intro r
    rw [testBit_M60]
    by_cases hr : r < P
    · simp only [hr, decide_true]
      rcases hcov r hr with h1 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact h1
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]; exact hhi r (Nat.le_of_not_lt hr)
  | cons w rest ih =>
    intro hnd R S cov hR hS hdisj hcov hhi
    obtain ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hsub_er : ∀ (A : Finset ℕ), A ⊆ (w :: rest).toFinset → A.erase w ⊆ rest.toFinset := by
      intro A hA u hu
      have hu' := Finset.mem_erase.mp hu
      exact List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hA hu'.2))).resolve_left hu'.1)
    by_cases hwS : w ∈ S
    · right
      have hwR : w ∉ R := Finset.disjoint_right.mp hdisj hwS
      have hR' : R ⊆ rest.toFinset := fun u hu =>
        List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
      exact ih hrest_nd R (S.erase w) (Nat.lor cov (nsepA w)) hR' (hsub_er S hS)
        (hdisj.mono_right (Finset.erase_subset _ _))
        (fun r hr => by
          rcases hcov r hr with h1 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · exact Or.inl (by rw [lor_eq, Nat.testBit_lor, h1]; rfl)
          · exact Or.inr (Or.inl ⟨u, hu, hu0⟩)
          · by_cases huw : u = w
            · subst huw; exact Or.inl (by rw [lor_eq, Nat.testBit_lor, huA]; simp)
            · exact Or.inr (Or.inr ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, huA⟩))
        (fun r hr => by rw [lor_eq, Nat.testBit_lor, hhi r hr, nsepA_hi w r hr]; rfl)
    · left
      have hS' : S ⊆ rest.toFinset := fun u hu =>
        List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
      exact ih hrest_nd (R.erase w) S (Nat.lor cov (nsep0 w)) (hsub_er R hR) hS'
        (hdisj.mono_left (Finset.erase_subset _ _))
        (fun r hr => by
          rcases hcov r hr with h1 | ⟨u, hu, hu0⟩ | ⟨u, hu, huA⟩
          · exact Or.inl (by rw [lor_eq, Nat.testBit_lor, h1]; rfl)
          · by_cases huw : u = w
            · subst huw; exact Or.inl (by rw [lor_eq, Nat.testBit_lor, hu0]; simp)
            · exact Or.inr (Or.inl ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu0⟩)
          · exact Or.inr (Or.inr ⟨u, hu, huA⟩))
        (fun r hr => by rw [lor_eq, Nat.testBit_lor, hhi r hr, nsep0_hi w r hr]; rfl)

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

def okLcaFrom (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
    Bool.rec (okLcaCheck U ns []) true (Nat.beq U 0))

def okLcaGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns => okLcaFrom z1 z2 ns)
    (fun w _ ih z1 z2 ns =>
      frc (nsep0 w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okLca (ws : List ℕ) : Bool := okLcaGo ws 0 0 []

def lcaMasks (U : ℕ) (ns : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun s _ ih =>
      frcT (Nat.land s U) (fun u =>
        Bool.rec
          (frcT (maskOf T_MASKS u) (fun tm =>
          frcT (maskOf F_MASKS u) (fun fm => (tm, fm) :: ih)))
          ih (Nat.beq u 0)))
    ns

def hasConf (p q : ℕ × ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq (Nat.land p.2 q.2) 0)) false (Nat.beq (Nat.land p.1 q.1) 0)

def adjRow (i : ℕ) (p : ℕ × ℕ) (ms : List (ℕ × ℕ)) (j bit : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 0)
    (fun q _ ih j bit =>
      frcT (ih (Nat.succ j) (Nat.mul 2 bit)) (fun rest =>
        Bool.rec (Bool.rec rest (Nat.lor bit rest) (hasConf p q)) rest (Nat.beq i j)))
    ms j bit

def buildAdj (ms all : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun p _ ih i => frcT (adjRow i p all 0 1) (fun r => r :: ih (Nat.succ i)))
    ms i

def nbsGo (adj : List ℕ) (S bit : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun a _ ih bit =>
      frcT (ih (Nat.mul 2 bit)) (fun rest =>
        Bool.rec (Nat.lor a rest) rest (Nat.beq (Nat.land S bit) 0)))
    adj bit

def bipComp (adj : List ℕ) (k : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, c0, c1 => k (Nat.lor c0 c1)
  | steps + 1, c0, c1 =>
    frc (Nat.lor c0 (nbsGo adj c1 1)) (fun c0' =>
    frc (Nat.lor c1 (nbsGo adj c0 1)) (fun c1' =>
      Bool.rec false
        (Bool.rec (bipComp adj k steps c0' c1') (k (Nat.lor c0' c1'))
          (Bool.rec false (Nat.beq c1' c1) (Nat.beq c0' c0)))
        (Nat.beq (Nat.land c0' c1') 0)))

def bipLoop (adj : List ℕ) (m : ℕ) (rem : List ℕ) (bit vis : ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun a _ ih bit vis =>
      Bool.rec
        (Bool.rec
          (ih (Nat.mul 2 bit) vis)
          (bipComp adj (fun comp => ih (Nat.mul 2 bit) (Nat.lor vis comp)) m bit 0)
          (Nat.beq (Nat.land vis bit) 0))
        (ih (Nat.mul 2 bit) vis)
        (Nat.beq a 0))
    rem bit vis

def okBipCheck (U : ℕ) (ns : List ℕ) : Bool :=
  let ms := lcaMasks U ns
  let adj := buildAdj ms ms 0
  bipLoop adj (len adj) adj 1 0

def okBipFrom (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  frc (Nat.land z1 (Nat.xor M60 z2)) (fun U =>
    Bool.rec (okBipCheck U ns) true (Nat.beq U 0))

def okBipGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun z1 z2 ns => okBipFrom z1 z2 ns)
    (fun w _ ih z1 z2 ns =>
      frc (nsep0 w) (fun s =>
      frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => ih z1' z2' (s :: ns)))))
    ws z1 z2 ns

def okBip (ws : List ℕ) : Bool := okBipGo ws 0 0 []

def z1Go : List ℕ → ℕ → ℕ
  | [], z1 => z1
  | w :: tl, z1 => z1Go tl (Nat.lor z1 (nsep0 w))

def z2Go : List ℕ → ℕ → ℕ → ℕ
  | [], _, z2 => z2
  | w :: tl, z1, z2 => z2Go tl (Nat.lor z1 (nsep0 w)) (Nat.lor z2 (Nat.land z1 (nsep0 w)))

def nsGo : List ℕ → List ℕ → List ℕ
  | [], ns => ns
  | w :: tl, ns => nsGo tl (nsep0 w :: ns)

lemma okLcaGo_eq (ws : List ℕ) : ∀ z1 z2 ns,
    okLcaGo ws z1 z2 ns = okLcaFrom (z1Go ws z1) (z2Go ws z1 z2) (nsGo ws ns) := by
  induction ws with
  | nil => intro _ _ _; rfl
  | cons w tl ih =>
    intro z1 z2 ns
    change frc (nsep0 w) (fun s => frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => okLcaGo tl z1' z2' (s :: ns)))) = _
    simp only [frc_eq]; exact ih _ _ _

lemma okBipGo_eq (ws : List ℕ) : ∀ z1 z2 ns,
    okBipGo ws z1 z2 ns = okBipFrom (z1Go ws z1) (z2Go ws z1 z2) (nsGo ws ns) := by
  induction ws with
  | nil => intro _ _ _; rfl
  | cons w tl ih =>
    intro z1 z2 ns
    change frc (nsep0 w) (fun s => frc (Nat.lor z2 (Nat.land z1 s)) (fun z2' =>
      frc (Nat.lor z1 s) (fun z1' => okBipGo tl z1' z2' (s :: ns)))) = _
    simp only [frc_eq]; exact ih _ _ _

def okOrd1 (prev a w : ℕ) : Bool :=
  orB (Nat.beq prev 0) (orB (Nat.beq a prev) (Nat.ble (Nat.succ prev) w))

def okOrd2 (prev a b w : ℕ) : Bool :=
  orB (Nat.beq prev 0) (orB (Nat.beq a prev) (orB (Nat.beq b prev) (Nat.ble (Nat.succ prev) w)))

lemma okOrd1_true {prev a w : ℕ} (h : prev = 0 ∨ a = prev ∨ prev < w) : okOrd1 prev a w = true := by
  simp only [okOrd1, orB_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]; omega

lemma okOrd2_true {prev a b w : ℕ} (h : prev = 0 ∨ a = prev ∨ b = prev ∨ prev < w) : okOrd2 prev a b w = true := by
  simp only [okOrd2, orB_eq, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]; omega

def rOf (pre mid post : List ℕ) : List ℕ := pre.reverse ++ (mid.reverse ++ post)

def keepChk (chkT chkS : Bool) (c : List ℕ) : List (List ℕ) :=
  if chkT then (if Nat.beq (ncuts false c) M60 then [c] else [])
  else if chkS then (if disjPair c then [c] else [])
  else [c]

def keepChkP (w : ℕ) (chkT chkS : Bool) (c : List ℕ) : List (ℕ × List ℕ) :=
  (keepChk chkT chkS c).map (fun l => (w, l))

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
  let maxNext := Nat.succ k1
  let isCap := Nat.beq sz cap
  if !NT || isCap then
    if Nat.beq (ncuts false ws) M60 && (!isCap || okLca ws) && (NT || !Nat.beq sz maxNext || okBip ws) then
      outerKids false maxNext sz prev ws ws [] 0
    else []
  else
    outerKids true maxNext sz prev ws ws [] 0 ++ uKids true maxNext sz prev ws ws [] 0

def expand (k1 : ℕ) (L : List (List ℕ)) : List (ℕ × List ℕ) := L.flatMap (kidsL k1 0)

structure ItemM where
  w : ℕ
  s0 : ℕ
  suf0 : ℕ

def mkItemsM : List ℕ → List ItemM
  | [] => []
  | w :: tl => ItemM.mk w (nsep0 w) (ncuts false tl) :: mkItemsM tl

def mapWM (xs : List ItemM) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun e _ ih => e.w :: ih) xs

lemma mapWM_mkItemsM (ws : List ℕ) : mapWM (mkItemsM ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih => change w :: mapWM (mkItemsM tl) = w :: tl; rw [ih]

def prepTightGo (ws : List ℕ) (z1 z2 : ℕ) (ns : List ℕ)
    (k : ℕ → ℕ → List ℕ → ℕ → List ItemM → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → (ℕ → ℕ → List ℕ → ℕ → List ItemM → Bool) → Bool)
    (fun z1 z2 ns k => k z1 z2 ns 0 [])
    (fun w _ ih z1 z2 ns k =>
      frc (nsep0 w) (fun sw =>
      frc (Nat.lor z2 (Nat.land z1 sw)) (fun z2' =>
      frc (Nat.lor z1 sw) (fun z1' =>
        ih z1' z2' (sw :: ns) (fun fz1 fz2 fns suf0 items =>
          k fz1 fz2 fns (Nat.lor sw suf0) (ItemM.mk w sw suf0 :: items))))))
    ws z1 z2 ns k

lemma prepTightGo_eq (ws : List ℕ) : ∀ z1 z2 ns k,
    prepTightGo ws z1 z2 ns k = k (z1Go ws z1) (z2Go ws z1 z2) (nsGo ws ns) (ncuts false ws) (mkItemsM ws) := by
  induction ws with
  | nil => intro _ _ _ _; rfl
  | cons w tl ih =>
    intro z1 z2 ns k
    change frc (nsep0 w) (fun sw => frc (Nat.lor z2 (Nat.land z1 sw)) (fun z2' =>
      frc (Nat.lor z1 sw) (fun z1' => prepTightGo tl z1' z2' (sw :: ns) (fun fz1 fz2 fns suf0 items =>
        k fz1 fz2 fns (Nat.lor sw suf0) (ItemM.mk w sw suf0 :: items))))) = _
    simp only [frc_eq]; rw [ih]; rfl

def bOneM (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base0 : ℕ) (pre mid : List ℕ) (post : List ItemM) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (Bool.rec false
        (frc (nsep0 w2) (fun sw =>
          let ok0 := Bool.rec false (Nat.beq (Nat.lor sw base0) M60) (Nat.ble (Nat.sub sz 1) maxNext)
          let ok1 := Bool.rec false (Nat.beq (Nat.lor (Nat.lor sw base0) sa) M60) (Nat.ble sz maxNext)
          let ok2 := Bool.rec false (Nat.beq (Nat.lor (Nat.lor sw base0) sb) M60) (Nat.ble sz maxNext)
          let ok3 := Nat.ble (Nat.succ sz) maxNext
          Bool.rec false
            (revK mid (mapWM post) (fun m => revK pre m (fun r =>
              orB (Bool.rec false (insK w2 r (fun c => call (next w2) c)) ok0)
              (orB (Bool.rec false (insK a r (fun r1 => insK w2 r1 (fun c => call (next w2) c))) ok1)
              (orB (Bool.rec false (insK b r (fun r1 => insK w2 r1 (fun c => call (next w2) c))) ok2)
                   (Bool.rec false (insK b r (fun r1 => insK a r1 (fun r2 => insK w2 r2 (fun c => call (next w2) c)))) ok3))))))
            (orB ok0 (orB ok1 (orB ok2 ok3)))))
        (isFresh w2 ws))
      (okOrd2 prev a b w2))

def innerM (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (pre0 : ℕ) (rest : List ItemM) (mid : List ℕ) (mid0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun eb post ih mid mid0 =>
      frc (Nat.lor (Nat.lor pre0 mid0) eb.suf0) (fun base0 =>
        Bool.rec
          (Bool.rec
            (ih (eb.w :: mid) (Nat.lor mid0 eb.s0))
            true
            (bOneM maxNext sz prev next ws a eb.w sa eb.s0 base0 pre mid post (Nat.lor a eb.w)))
          true
          (bOneM maxNext sz prev next ws a eb.w sa eb.s0 base0 pre mid post (Nat.land a eb.w))))
    rest mid mid0

def outerM (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (rest : List ItemM) (pre : List ℕ) (pre0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → Bool) (fun _ _ => false)
    (fun ea tail ih pre pre0 =>
      Bool.rec
        (ih (ea.w :: pre) (Nat.lor pre0 ea.s0))
        true
        (innerM maxNext sz prev next ws ea.w ea.s0 pre pre0 tail [] 0))
    rest pre pre0

lemma bOneM_eq (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a b sa sb base0 : ℕ) (pre mid post : List ℕ) (w : ℕ) :
    bOneM maxNext sz prev next ws a b sa sb base0 pre mid (mkItemsM post) w =
      (kidsBOne false maxNext sz prev ws a b sa sb base0 (rOf pre mid post) w).any (fun p => next p.1 p.2) := by
  unfold bOneM kidsBOne rOf
  dsimp only
  simp only [brec, frc_eq, mapWM_mkItemsM, revK_eq, insK_eq, orB_eq, call_eq, keepChkP, keepChk, Bool.false_and]
  cases okOrd2 prev a b w
  · simp
  · cases isFresh w ws
    · simp
    · simp only [Bool.true_and, ↓reduceIte, List.any_append]
      have hn : nsep false w = nsep0 w := rfl
      rw [hn]
      have hbr_eq2 : ∀ (c1 c2 : Bool), (if c1 = true then c2 else false) = (c1 && c2) := by
        intro c1 c2; cases c1 <;> cases c2 <;> rfl
      simp only [hbr_eq2]
      cases Nat.ble (Nat.sub sz 1) maxNext <;> cases Nat.beq (Nat.lor (nsep0 w) base0) M60 <;>
      cases Nat.ble sz maxNext <;> cases Nat.beq (Nat.lor (Nat.lor (nsep0 w) base0) sa) M60 <;>
      cases Nat.beq (Nat.lor (Nat.lor (nsep0 w) base0) sb) M60 <;>
      cases Nat.ble (Nat.succ sz) maxNext <;> simp [Bool.or_assoc]

lemma innerM_eq (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (a sa : ℕ) (pre : List ℕ) (pre0 : ℕ) :
    ∀ rest mid mid0,
      innerM maxNext sz prev next ws a sa pre pre0 (mkItemsM rest) mid mid0 =
        (innerKids false maxNext sz prev ws a sa pre pre0 rest mid mid0).any (fun p => next p.1 p.2) := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid mid0
    change frc (Nat.lor (Nat.lor pre0 mid0) (ncuts false post)) (fun base0 =>
      Bool.rec
        (Bool.rec (innerM maxNext sz prev next ws a sa pre pre0 (mkItemsM post) (b :: mid) (Nat.lor mid0 (nsep0 b))) true
          (bOneM maxNext sz prev next ws a b sa (nsep0 b) base0 pre mid (mkItemsM post) (Nat.lor a b)))
        true
        (bOneM maxNext sz prev next ws a b sa (nsep0 b) base0 pre mid (mkItemsM post) (Nat.land a b))) = _
    simp only [frc_eq, brec, ih, innerKids, List.any_append, bOneM_eq]
    have hn : nsep false b = nsep0 b := rfl
    rw [hn]
    cases (kidsBOne false maxNext sz prev ws a b sa (nsep0 b) (Nat.lor (Nat.lor pre0 mid0) (ncuts false post)) (rOf pre mid post) (Nat.land a b)).any (fun p => next p.1 p.2) <;>
    cases (kidsBOne false maxNext sz prev ws a b sa (nsep0 b) (Nat.lor (Nat.lor pre0 mid0) (ncuts false post)) (rOf pre mid post) (Nat.lor a b)).any (fun p => next p.1 p.2) <;> simp

lemma outerM_eq (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ) :
    ∀ rest pre pre0,
      outerM maxNext sz prev next ws (mkItemsM rest) pre pre0 =
        (outerKids false maxNext sz prev ws rest pre pre0).any (fun p => next p.1 p.2) := by
  intro rest; induction rest with
  | nil => intro _ _; rfl
  | cons a tail ih =>
    intro pre pre0
    change Bool.rec (motive := fun _ => Bool)
      (outerM maxNext sz prev next ws (mkItemsM tail) (a :: pre) (Nat.lor pre0 (nsep0 a))) true
      (innerM maxNext sz prev next ws a (nsep0 a) pre pre0 (mkItemsM tail) [] 0) = _
    simp only [brec, ih, innerM_eq, outerKids, List.any_append]
    have hn : nsep false a = nsep0 a := rfl
    rw [hn]
    cases (innerKids false maxNext sz prev ws a (nsep0 a) pre pre0 tail [] 0).any (fun p => next p.1 p.2) <;> simp

structure WireSep where
  w : ℕ
  s0 : ℕ
  sA : ℕ
  s1 : ℕ

structure ItemNT where
  w : ℕ
  s0 : ℕ
  sA : ℕ
  s1 : ℕ
  bad : Bool
  suf0 : ℕ
  suf1 : ℕ
  sufBad : Bool

def mkSepsNT : List ℕ → List WireSep
  | [] => []
  | w :: tl => WireSep.mk w (nsep0 w) (nsepA w) (nsep1 w) :: mkSepsNT tl

def isBadW (U1 s0 sA : ℕ) : Bool :=
  Bool.rec (Bool.rec true false (Nat.beq (Nat.land U1 sA) 0)) false (Nat.beq (Nat.land U1 s0) 0)

def mkItemsNT (U1 : ℕ) : List ℕ → List ItemNT
  | [] => []
  | w :: tl =>
      let tailItems := mkItemsNT U1 tl
      ItemNT.mk w (nsep0 w) (nsepA w) (nsep1 w)
        (isBadW U1 (nsep0 w) (nsepA w))
        (ncuts false tl) (ncuts true tl)
        (tl.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) :: tailItems

def prepSepNT (ws : List ℕ) (ws0 z1 z2 : ℕ)
    (k : ℕ → ℕ → ℕ → List WireSep → Bool) : Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → List WireSep → Bool) → Bool)
    (fun ws0 z1 z2 k => k ws0 z1 z2 [])
    (fun w _ ih ws0 z1 z2 k =>
      withSep w (fun s0 sA =>
      frc (Nat.lor s0 sA) (fun s1 =>
      frc (Nat.lor ws0 s0) (fun ws0' =>
      frc (Nat.lor z2 (Nat.land z1 s1)) (fun z2' =>
      frc (Nat.lor z1 s1) (fun z1' =>
        ih ws0' z1' z2' (fun fws0 fz1 fz2 seps =>
          k fws0 fz1 fz2 (WireSep.mk w s0 sA s1 :: seps))))))))
    ws ws0 z1 z2 k

def prepItemsNT (U1 : ℕ) (seps : List WireSep)
    (k : Bool → ℕ → ℕ → List ItemNT → Bool) : Bool :=
  List.rec (motive := fun _ => (Bool → ℕ → ℕ → List ItemNT → Bool) → Bool)
    (fun k => k false 0 0 [])
    (fun sp _ ih k =>
      ih (fun sBad s0 s1 items =>
        let b := isBadW U1 sp.s0 sp.sA
        k (orB b sBad) (Nat.lor sp.s0 s0) (Nat.lor sp.s1 s1)
          (ItemNT.mk sp.w sp.s0 sp.sA sp.s1 b s0 s1 sBad :: items)))
    seps k

lemma prepSepNT_spec (ws : List ℕ) :
    ∀ ws0 z1 z2 (acc : ℕ → ℕ) k,
      (∀ r, z1.testBit r = decide (1 ≤ acc r)) →
      (∀ r, z2.testBit r = decide (2 ≤ acc r)) →
      ∃ z1' z2',
        prepSepNT ws ws0 z1 z2 k = k (Nat.lor ws0 (ncuts false ws)) z1' z2' (mkSepsNT ws) ∧
        (∀ r, z1'.testBit r = decide (1 ≤ acc r + cnt1 r (ws.map sepPair))) ∧
        (∀ r, z2'.testBit r = decide (2 ≤ acc r + cnt1 r (ws.map sepPair))) := by
  induction ws with
  | nil =>
    intro ws0 z1 z2 acc k hz1 hz2
    refine ⟨z1, z2, ?_, ?_, ?_⟩
    · simp [prepSepNT, ncuts_nil, mkSepsNT]
    · intro r; simp [cnt1, hz1]
    · intro r; simp [cnt1, hz2]
  | cons w tl ih =>
    intro ws0 z1 z2 acc k hz1 hz2
    let s1 := nsep1 w
    let acc' := fun r => acc r + (s1.testBit r).toNat
    have hz1' : ∀ r, (Nat.lor z1 s1).testBit r = decide (1 ≤ acc' r) := by
      intro r; rw [lor_eq, Nat.testBit_lor, hz1 r]
      cases hb : s1.testBit r <;> simp [acc', hb]
    have hz2' : ∀ r, (Nat.lor z2 (Nat.land z1 s1)).testBit r = decide (2 ≤ acc' r) := by
      intro r; rw [lor_eq, land_eq, Nat.testBit_lor, Nat.testBit_land, hz1 r, hz2 r]
      cases hb : s1.testBit r
      · simp [acc', hb]
      · simp only [acc', hb, Bool.toNat_true, Bool.and_true]
        cases acc r with | zero => simp | succ n => cases n <;> simp
    obtain ⟨z1f, z2f, heq, h1, h2⟩ := ih (Nat.lor ws0 (nsep0 w)) (Nat.lor z1 s1) (Nat.lor z2 (Nat.land z1 s1)) acc'
      (fun fws0 fz1 fz2 seps => k fws0 fz1 fz2 (WireSep.mk w (nsep0 w) (nsepA w) s1 :: seps)) hz1' hz2'
    refine ⟨z1f, z2f, ?_, ?_, ?_⟩
    · change withSep w (fun s0v sAv => frc (Nat.lor s0v sAv) (fun s1v =>
        frc (Nat.lor ws0 s0v) (fun ws0' => frc (Nat.lor z2 (Nat.land z1 s1v)) (fun z2' =>
        frc (Nat.lor z1 s1v) (fun z1' => prepSepNT tl ws0' z1' z2' (fun fws0 fz1 fz2 seps =>
          k fws0 fz1 fz2 (WireSep.mk w s0v sAv s1v :: seps))))))) = _
      simp only [withSep_eq, frc_eq, lor_nsep0_nsepA]
      rw [heq]; congr 1
      simp only [ncuts_cons, lor_eq, Nat.or_assoc]; rfl
    · intro r
      have hc : cnt1 r ((w :: tl).map sepPair) = (s1.testBit r).toNat + cnt1 r (tl.map sepPair) := by
        unfold cnt1; simp only [List.map_cons, List.countP_cons, sepPair, lor_nsep0_nsepA]
        change ((tl.map sepPair).countP _) + (if s1.testBit r = true then 1 else 0) = (s1.testBit r).toNat + ((tl.map sepPair).countP _)
        cases s1.testBit r <;> simp [Nat.add_comm]
      rw [h1 r, hc]; simp only [acc', Nat.add_assoc]
    · intro r
      have hc : cnt1 r ((w :: tl).map sepPair) = (s1.testBit r).toNat + cnt1 r (tl.map sepPair) := by
        unfold cnt1; simp only [List.map_cons, List.countP_cons, sepPair, lor_nsep0_nsepA]
        change ((tl.map sepPair).countP _) + (if s1.testBit r = true then 1 else 0) = (s1.testBit r).toNat + ((tl.map sepPair).countP _)
        cases s1.testBit r <;> simp [Nat.add_comm]
      rw [h2 r, hc]; simp only [acc', Nat.add_assoc]

lemma prepItemsNT_eq (U1 : ℕ) (ws : List ℕ) : ∀ k,
    prepItemsNT U1 (mkSepsNT ws) k =
      k (ws.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (ncuts false ws) (ncuts true ws) (mkItemsNT U1 ws) := by
  induction ws with
  | nil => intro _; rfl
  | cons w tl ih =>
    intro k
    change prepItemsNT U1 (mkSepsNT tl) _ = _
    rw [ih]
    simp only [orB_eq, List.any_cons, ncuts_cons, mkItemsNT, lor_eq]
    rfl

def pushSepsNT (xs : List ItemNT) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ))
    (fun acc => acc) (fun e _ ih acc => ih ((e.s0, e.sA) :: acc)) xs acc

lemma pushSepsNT_eq (xs : List ItemNT) : ∀ acc,
    pushSepsNT xs acc = (xs.map (fun e => (e.s0, e.sA))).reverse ++ acc := by
  induction xs with
  | nil => intro _; rfl
  | cons e tl ih =>
    intro acc; change pushSepsNT tl ((e.s0, e.sA) :: acc) = _
    rw [ih]; simp

def revWNT (xs : List ItemNT) (acc : List ℕ) (k : List ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool)
    (fun acc => k acc) (fun e _ ih acc => ih (e.w :: acc)) xs acc

lemma revWNT_eq (xs : List ItemNT) : ∀ acc k,
    revWNT xs acc k = k ((xs.map ItemNT.w).reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons e tl ih => intro acc k; change revWNT tl (e.w :: acc) k = _; rw [ih]; simp

def mapWNT (xs : List ItemNT) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun e _ ih => e.w :: ih) xs

lemma mapWNT_eq (xs : List ItemNT) : mapWNT xs = xs.map ItemNT.w := by
  induction xs with
  | nil => rfl
  | cons e tl ih => change e.w :: mapWNT tl = e.w :: tl.map ItemNT.w; rw [ih]

lemma mkItemsNT_mapW (U1 : ℕ) (ws : List ℕ) : (mkItemsNT U1 ws).map ItemNT.w = ws := by
  induction ws with
  | nil => rfl
  | cons w tl ih => simp [mkItemsNT, ih]

lemma mkItemsNT_mapSep (U1 : ℕ) (ws : List ℕ) :
    (mkItemsNT U1 ws).map (fun e => (e.s0, e.sA)) = ws.map sepPair := by
  induction ws with
  | nil => rfl
  | cons w tl ih => simp [mkItemsNT, sepPair, ih]

lemma restBad_not_disjExists {U1 : ℕ} {ws rest extra : List ℕ}
    (hU1 : ∀ r, U1.testBit r = true → r < P ∧ cnt1 r (ws.map sepPair) = 1)
    {e : ℕ} (he_bad : isBadW U1 (nsep0 e) (nsepA e) = true)
    (he_in : e ∈ rest)
    (hsub : ∀ r, cnt1 r (rest.map sepPair) ≤ cnt1 r (ws.map sepPair))
    (hextra : ∀ r, U1.testBit r = true → (nsep1 e).testBit r = true →
      ∀ x ∈ extra, (nsep1 x).testBit r = false) :
    ¬ disjExists ((extra ++ rest).map sepPair) 0 := by
  intro hex
  unfold isBadW at he_bad; simp only [brec] at he_bad
  have hne0 : Nat.land U1 (nsep0 e) ≠ 0 := by
    intro h0; rw [Nat.beq_eq.mpr h0] at he_bad; simp at he_bad
  have hneA : Nat.land U1 (nsepA e) ≠ 0 := by
    intro h0; rw [Nat.beq_eq.mpr h0] at he_bad; simp at he_bad
  obtain ⟨r1, hr1⟩ := exists_testBit_of_ne_zero hne0
  obtain ⟨r2, hr2⟩ := exists_testBit_of_ne_zero hneA
  rw [land_eq, Nat.testBit_land, Bool.and_eq_true] at hr1 hr2
  have he1 : (nsep1 e).testBit r1 = true := by rw [← lor_nsep0_nsepA, lor_eq, Nat.testBit_lor, hr1.2]; rfl
  have he2 : (nsep1 e).testBit r2 = true := by rw [← lor_nsep0_nsepA, lor_eq, Nat.testBit_lor, hr2.2]; simp
  obtain ⟨hr1P, hcnt1⟩ := hU1 r1 hr1.1
  obtain ⟨hr2P, hcnt2⟩ := hU1 r2 hr2.1
  obtain ⟨l1, l2, hrest_eq⟩ := List.append_of_mem he_in
  have hperm : (extra ++ rest).Perm (e :: (extra ++ l1 ++ l2)) := by
    rw [hrest_eq]
    have p1 : (l1 ++ e :: l2).Perm (e :: (l1 ++ l2)) := List.perm_middle
    have p2 : (extra ++ (e :: (l1 ++ l2))).Perm (e :: (extra ++ (l1 ++ l2))) := List.perm_middle
    exact ((List.Perm.refl extra).append p1).trans (by rw [List.append_assoc]; exact p2)
  have hex' := (disjExists_perm (hperm.map sepPair) 0).mp hex
  have hno_l : ∀ r, U1.testBit r = true → (nsep1 e).testBit r = true →
      ∀ x ∈ l1 ++ l2, (nsep1 x).testBit r = false := by
    intro r hUr her x hx
    have hle := hsub r
    rw [hrest_eq, (hU1 r hUr).2] at hle
    have hce : cnt1 r ((l1 ++ e :: l2).map sepPair) =
        cnt1 r ((l1 ++ l2).map sepPair) + 1 := by
      have hp' : (l1 ++ e :: l2).Perm (e :: (l1 ++ l2)) := List.perm_middle
      unfold cnt1
      rw [(hp'.map sepPair).countP_eq, List.map_cons, List.countP_cons]
      simp only [sepPair, lor_nsep0_nsepA, her, ↓reduceIte]
    have hc0 : cnt1 r ((l1 ++ l2).map sepPair) = 0 := by omega
    have hx' := List.countP_eq_zero.mp hc0 (sepPair x) (List.mem_map_of_mem hx)
    simp only [sepPair, lor_nsep0_nsepA] at hx'
    exact Bool.eq_false_iff.mpr hx'
  have hno_all : ∀ r, U1.testBit r = true → (nsep1 e).testBit r = true →
      ∀ q ∈ (extra ++ l1 ++ l2).map sepPair, (Nat.lor q.1 q.2).testBit r = false := by
    intro r hUr her q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    simp only [sepPair, lor_nsep0_nsepA]
    rw [List.append_assoc] at hx
    rcases List.mem_append.mp hx with hxe | hxl
    · exact hextra r hUr her x hxe
    · exact hno_l r hUr her x hxl
  simp only [List.map_cons, disjExists, sepPair, lor_eq, Nat.zero_or] at hex'
  rcases hex' with h0 | hA
  · have h0f : (nsep0 e).testBit r2 = false := by
      have h := congrArg (fun x => x.testBit r2) (land_nsep0_nsepA e)
      rw [land_eq, Nat.testBit_land, hr2.2, Bool.and_true, Nat.zero_testBit] at h; exact h
    rcases disjExists_bit_cov _ _ h0 r2 hr2P with hc | ⟨q, hq, hqb⟩
    · rw [h0f] at hc; exact Bool.noConfusion hc
    · rw [hno_all r2 hr2.1 he2 q hq] at hqb; exact Bool.noConfusion hqb
  · have hAf : (nsepA e).testBit r1 = false := by
      have h := congrArg (fun x => x.testBit r1) (land_nsep0_nsepA e)
      rw [land_eq, Nat.testBit_land, hr1.2, Bool.true_and, Nat.zero_testBit] at h; exact h
    rcases disjExists_bit_cov _ _ hA r1 hr1P with hc | ⟨q, hq, hqb⟩
    · rw [hAf] at hc; exact Bool.noConfusion hc
    · rw [hno_all r1 hr1.1 he1 q hq] at hqb; exact Bool.noConfusion hqb

def bOneNT (maxNext sz prev ws0 : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (ia ib : ItemNT) (base0 base1 : ℕ) (restBad : Bool)
    (pre mid post : List ItemNT) (w : ℕ) : Bool :=
  frc w (fun w2 =>
    Bool.rec false
      (Bool.rec false
        (withSep w2 (fun sw0 swA =>
         frc (Nat.lor sw0 swA) (fun sw1 =>
          let ok0 :=
            Bool.rec false
              (Bool.rec false
                (Bool.rec true
                  (Bool.rec (disjPairFast ((sw0, swA) :: pushSepsNT pre (pushSepsNT mid (pushSepsNT post [])))) false restBad)
                  (Nat.beq sz maxNext))
                (Nat.beq (Nat.lor sw1 base1) M60))
              (Nat.ble (Nat.sub sz 1) maxNext)
          let ok1 :=
            Bool.rec false
              (Bool.rec false
                (Bool.rec
                  (Bool.rec true
                    (Bool.rec (disjPairFast ((sw0, swA) :: (ia.s0, ia.sA) :: pushSepsNT pre (pushSepsNT mid (pushSepsNT post [])))) false restBad)
                    (Nat.beq (Nat.succ sz) maxNext))
                  (Nat.beq (Nat.lor (Nat.lor sw0 base0) ia.s0) M60)
                  (Nat.beq sz maxNext))
                (Nat.beq (Nat.lor (Nat.lor sw1 base1) ia.s1) M60))
              (Nat.ble sz maxNext)
          let ok2 :=
            Bool.rec false
              (Bool.rec false
                (Bool.rec
                  (Bool.rec true
                    (Bool.rec (disjPairFast ((sw0, swA) :: (ib.s0, ib.sA) :: pushSepsNT pre (pushSepsNT mid (pushSepsNT post [])))) false restBad)
                    (Nat.beq (Nat.succ sz) maxNext))
                  (Nat.beq (Nat.lor (Nat.lor sw0 base0) ib.s0) M60)
                  (Nat.beq sz maxNext))
                (Nat.beq (Nat.lor (Nat.lor sw1 base1) ib.s1) M60))
              (Nat.ble sz maxNext)
          let ok3 :=
            Bool.rec false
              (Bool.rec
                (Bool.rec true
                  (Bool.rec (disjPairFast ((sw0, swA) :: (ia.s0, ia.sA) :: (ib.s0, ib.sA) :: pushSepsNT pre (pushSepsNT mid (pushSepsNT post [])))) false restBad)
                  (Nat.beq (Nat.succ (Nat.succ sz)) maxNext))
                (Nat.beq (Nat.lor ws0 sw0) M60)
                (Nat.beq (Nat.succ sz) maxNext))
              (Nat.ble (Nat.succ sz) maxNext)
          Bool.rec false
            (revWNT mid (mapWNT post) (fun m => revWNT pre m (fun r =>
              orB (Bool.rec false (insK w2 r (fun c => call (next w2) c)) ok0)
              (orB (Bool.rec false (insK ia.w r (fun r1 => insK w2 r1 (fun c => call (next w2) c))) ok1)
              (orB (Bool.rec false (insK ib.w r (fun r1 => insK w2 r1 (fun c => call (next w2) c))) ok2)
                   (Bool.rec false (insK ib.w r (fun r1 => insK ia.w r1 (fun r2 => insK w2 r2 (fun c => call (next w2) c)))) ok3))))))
            (orB ok0 (orB ok1 (orB ok2 ok3))))))
        (isFresh w2 ws))
      (okOrd2 prev ia.w ib.w w2))

def innerNT (maxNext sz prev ws0 : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (ia : ItemNT) (pre : List ItemNT) (pre0 pre1 : ℕ) (preBad : Bool)
    (rest mid : List ItemNT) (mid0 mid1 : ℕ) (midBad : Bool) : Bool :=
  List.rec (motive := fun _ => List ItemNT → ℕ → ℕ → Bool → Bool) (fun _ _ _ _ => false)
    (fun ib post ih mid mid0 mid1 midBad =>
      frc (Nat.lor (Nat.lor pre0 mid0) ib.suf0) (fun base0 =>
      frc (Nat.lor (Nat.lor pre1 mid1) ib.suf1) (fun base1 =>
      let rBad := orB (orB preBad midBad) ib.sufBad
      Bool.rec
        (Bool.rec
          (ih (ib :: mid) (Nat.lor mid0 ib.s0) (Nat.lor mid1 ib.s1) (orB midBad ib.bad))
          true
          (bOneNT maxNext sz prev ws0 next ws ia ib base0 base1 rBad pre mid post (Nat.lor ia.w ib.w)))
        true
        (bOneNT maxNext sz prev ws0 next ws ia ib base0 base1 rBad pre mid post (Nat.land ia.w ib.w)))))
    rest mid mid0 mid1 midBad

def outerNT (maxNext sz prev ws0 : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ItemNT) (pre0 pre1 : ℕ) (preBad : Bool) : Bool :=
  List.rec (motive := fun _ => List ItemNT → ℕ → ℕ → Bool → Bool) (fun _ _ _ _ => false)
    (fun ia tail ih pre pre0 pre1 preBad =>
      Bool.rec
        (ih (ia :: pre) (Nat.lor pre0 ia.s0) (Nat.lor pre1 ia.s1) (orB preBad ia.bad))
        true
        (innerNT maxNext sz prev ws0 next ws ia pre pre0 pre1 preBad tail [] 0 0 false))
    rest pre pre0 pre1 preBad

def reach1M (ws : List ℕ) : Bool :=
  match ws with
  | [x] => Nat.beq x M60
  | [a, b] => orB (Nat.beq (Nat.land a b) M60) (Nat.beq (Nat.lor a b) M60)
  | _ => false

def uOne1N (maxNext sz prev ws0 : ℕ) (nextM : ℕ → List ℕ → Bool) (ws : List ℕ)
    (ia : ItemNT) (base0 : ℕ) (pre post : List ItemNT) : Bool :=
  frc (nneg ia.w) (fun w2 =>
    Bool.rec false
      (Bool.rec false
        (let ok0 := Bool.rec false (Nat.beq (Nat.lor ia.sA base0) M60) (Nat.ble sz maxNext)
         let ok1 := Bool.rec false (Nat.beq (Nat.lor ws0 ia.sA) M60) (Nat.ble (Nat.succ sz) maxNext)
         Bool.rec false
           (revWNT pre (mapWNT post) (fun r =>
             orB (Bool.rec false (insK w2 r (fun c => call (nextM w2) c)) ok0)
                 (Bool.rec false (insK ia.w r (fun r1 => insK w2 r1 (fun c => call (nextM w2) c))) ok1)))
           (orB ok0 ok1))
        (isFresh w2 ws))
      (okOrd1 prev ia.w w2))

def uAux1N (maxNext sz prev ws0 : ℕ) (nextM : ℕ → List ℕ → Bool) (ws : List ℕ)
    (rest pre : List ItemNT) (pre0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List ItemNT → ℕ → Bool) (fun _ _ => false)
    (fun ia post ih pre pre0 =>
      frc (Nat.lor pre0 ia.suf0) (fun base0 =>
      Bool.rec
        (ih (ia :: pre) (Nat.lor pre0 ia.s0))
        true
        (uOne1N maxNext sz prev ws0 nextM ws ia base0 pre post)))
    rest pre pre0

def stepM (k1 : ℕ) (nextM : ℕ → List ℕ → Bool) (prev : ℕ) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let maxNext := Nat.succ k1
  let isCap := Nat.beq sz cap
  orB (isGoal ws)
    (prepTightGo ws 0 0 [] (fun z1 z2 ns ws0 items =>
      Bool.rec false
        (Bool.rec
          (Bool.rec
            (outerM maxNext sz prev nextM ws items [] 0)
            (Bool.rec false (outerM maxNext sz prev nextM ws items [] 0) (okBipFrom z1 z2 ns))
            (Nat.beq sz maxNext))
          (Bool.rec false (outerM maxNext sz prev nextM ws items [] 0) (okLcaFrom z1 z2 ns))
          isCap)
        (Nat.beq ws0 M60)))

def step1N (k1 : ℕ) (nextM next1N : ℕ → List ℕ → Bool) (prev : ℕ) (ws : List ℕ) : Bool :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let maxNext := Nat.succ k1
  let isCap := Nat.beq sz cap
  orB (isGoal ws)
    (Bool.rec
      (prepSepNT ws 0 0 0 (fun ws0 z1 z2 seps =>
        Bool.rec false
          (frc (Nat.land z1 (Nat.xor M60 z2)) (fun U1 =>
            prepItemsNT U1 seps (fun _ _ _ items =>
              orB
                (outerNT maxNext sz prev ws0 next1N ws items [] 0 0 false)
                (uAux1N maxNext sz prev ws0 nextM ws items [] 0))))
          (Nat.beq z1 M60)))
      (prepTightGo ws 0 0 [] (fun z1 z2 ns ws0 items =>
        Bool.rec false
          (Bool.rec false (outerM maxNext sz prev nextM ws items [] 0) (okLcaFrom z1 z2 ns))
          (Nat.beq ws0 M60)))
      isCap)

def noptM1 : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool)
    (fun _ ws => reach1M ws)
    (fun k ih prev ws => stepM (Nat.succ k) ih prev ws)

def noptM : ℕ → ℕ → List ℕ → Bool
  | 0, _, ws => isGoal ws
  | k + 1, prev, ws => noptM1 k prev ws

def nopt1N1 : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool)
    (fun _ ws => reach1 ws)
    (fun k ih prev ws => step1N (Nat.succ k) (noptM1 k) ih prev ws)

def nopt1N : ℕ → ℕ → List ℕ → Bool
  | 0, _, ws => isGoal ws
  | k + 1, prev, ws => nopt1N1 k prev ws

def kidsM (k1 prev : ℕ) (ws : List ℕ) : List (ℕ × List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let maxNext := Nat.succ k1
  let isCap := Nat.beq sz cap
  if Nat.beq (ncuts false ws) M60 && (!isCap || okLca ws) && (!Nat.beq sz maxNext || okBip ws) then
    outerKids false maxNext sz prev ws ws [] 0
  else []

def kidsU1NOne (maxNext sz prev : ℕ) (ws : List ℕ) (a base0 ws0 : ℕ) (r : List ℕ) : List (ℕ × List ℕ) :=
  let w := nneg a
  if okOrd1 prev a w && isFresh w ws then
    (if Nat.ble sz maxNext && Nat.beq (Nat.lor (nsep0 w) base0) M60 then [(w, ins w r)] else []) ++
    (if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.lor ws0 (nsep0 w)) M60 then [(w, ins w (ins a r))] else [])
  else []

def uKids1N (maxNext sz prev ws0 : ℕ) (ws : List ℕ) : List ℕ → List ℕ → ℕ → List (ℕ × List ℕ)
  | [], _, _ => []
  | a :: post, pre, pre0 =>
      kidsU1NOne maxNext sz prev ws a (Nat.lor pre0 (ncuts false post)) ws0 (pre.reverse ++ post) ++
      uKids1N maxNext sz prev ws0 ws post (a :: pre) (Nat.lor pre0 (nsep0 a))

def kids1N (k1 prev : ℕ) (ws : List ℕ) : List (Bool × ℕ × List ℕ) :=
  let sz := len ws
  let cap := Nat.succ (Nat.succ k1)
  let maxNext := Nat.succ k1
  let isCap := Nat.beq sz cap
  if isCap then
    if Nat.beq (ncuts false ws) M60 && okLca ws then
      (outerKids false maxNext sz prev ws ws [] 0).map (fun p => (false, p.1, p.2))
    else []
  else if Nat.beq (ncuts true ws) M60 then
    (outerKids true maxNext sz prev ws ws [] 0).map (fun p => (true, p.1, p.2)) ++
    (uKids1N maxNext sz prev (ncuts false ws) ws ws [] 0).map (fun p => (false, p.1, p.2))
  else []

def expand1N (k1 : ℕ) (L : List (List ℕ)) : List (Bool × ℕ × List ℕ) := L.flatMap (kids1N k1 0)

lemma ncuts_perm (d : Bool) {l1 l2 : List ℕ} (hp : l1.Perm l2) : ncuts d l1 = ncuts d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [ncuts_cons, ih]
  | swap x y l => simp only [ncuts_cons, ← Nat.or_assoc]; congr 1; exact Nat.or_comm _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma perm_ins (w : ℕ) (l : List ℕ) : (ins w l).Perm (w :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold ins; split
    · exact List.Perm.refl _
    · exact (ih.cons x).trans (List.Perm.swap _ _ _)

lemma disjPair_ins_perm (extra : List ℕ) (r : List ℕ) (c : List ℕ) (hp : c.Perm (extra ++ r)) :
    disjPairFast (extra.map sepPair ++ r.map sepPair) = disjPair c := by
  unfold disjPair
  rw [← List.map_append]
  exact disjPairFast_perm (goodPairs_map_sepPair _) (hp.symm.map sepPair)

lemma four_and_or (b0 b1 b2 b3 p0 p1 p2 p3 : Bool) :
    ((b0 || (b1 || (b2 || b3))) &&
      ((b0 && p0) || ((b1 && p1) || ((b2 && p2) || (b3 && p3))))) =
    ((((b0 && p0) || (b1 && p1)) || (b2 && p2)) || (b3 && p3)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [Bool.or_assoc]

lemma two_and_or (b0 b1 p0 p1 : Bool) :
    ((b0 || b1) && ((b0 && p0) || (b1 && p1))) = ((b0 && p0) || (b1 && p1)) := by
  cases b0 <;> cases b1 <;> simp

lemma keepChkP_any (w : ℕ) (chkT chkS : Bool) (c : List ℕ) (next : ℕ → List ℕ → Bool) :
    (keepChkP w chkT chkS c).any (fun p => next p.1 p.2) =
      ((if chkT = true then Nat.beq (ncuts false c) M60
        else if chkS = true then disjPair c else true) && next w c) := by
  unfold keepChkP keepChk
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) M60 <;> cases disjPair c <;> simp

lemma if_keepChkP_any (c : Bool) (w : ℕ) (chkT chkS : Bool) (l : List ℕ) (next : ℕ → List ℕ → Bool) :
    (if c = true then keepChkP w chkT chkS l else []).any (fun p => next p.1 p.2) =
      (c && (if chkT = true then Nat.beq (ncuts false l) M60
             else if chkS = true then disjPair l else true) && next w l) := by
  cases c <;> simp [keepChkP_any]

lemma bOneNT_eq {U1 : ℕ} (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (hU1 : ∀ r, U1.testBit r = true → r < P ∧ cnt1 r (ws.map sepPair) = 1)
    (pre mid : List ItemNT) (preW midW postW : List ℕ) (ia ib : ItemNT) (w : ℕ)
    (hw_op : w = Nat.land ia.w ib.w ∨ w = Nat.lor ia.w ib.w)
    (hpreW : pre.map ItemNT.w = preW) (hmidW : mid.map ItemNT.w = midW)
    (hpreSep : pre.map (fun e => (e.s0, e.sA)) = preW.map sepPair)
    (hmidSep : mid.map (fun e => (e.s0, e.sA)) = midW.map sepPair)
    (hia : ia.s0 = nsep0 ia.w ∧ ia.sA = nsepA ia.w ∧ ia.s1 = nsep1 ia.w)
    (hib : ib.s0 = nsep0 ib.w ∧ ib.sA = nsepA ib.w ∧ ib.s1 = nsep1 ib.w)
    (hws_perm : ws.Perm (ia.w :: ib.w :: rOf preW midW postW)) :
    bOneNT maxNext sz prev (ncuts false ws) next ws ia ib
      (ncuts false (rOf preW midW postW)) (ncuts true (rOf preW midW postW))
      (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)) ||
       midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)) ||
       postW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
      pre mid (mkItemsNT U1 postW) w =
      (kidsBOne true maxNext sz prev ws ia.w ib.w (nsep true ia.w) (nsep true ib.w)
        (ncuts true (rOf preW midW postW)) (rOf preW midW postW) w).any (fun p => next p.1 p.2) := by
  let r := rOf preW midW postW
  let restBad := preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)) ||
    midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)) ||
    postW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))
  let rSeps := pushSepsNT pre (pushSepsNT mid (pushSepsNT (mkItemsNT U1 postW) []))
  have hrSeps_perm : rSeps.Perm (r.map sepPair) := by
    simp only [rSeps, pushSepsNT_eq, hpreSep, hmidSep, mkItemsNT_mapSep, List.append_nil, r, rOf, List.map_append, List.map_reverse]
    have p3 : (postW.map sepPair).reverse.Perm (postW.map sepPair) := List.reverse_perm _
    exact ((List.Perm.refl _).append ((List.Perm.refl _).append p3))
  have hbad_disj : ∀ (extra c : List ℕ),
      (∀ x ∈ extra, x = w ∨ x = ia.w ∨ x = ib.w) → c.Perm (extra ++ r) →
      (if restBad = true then false else disjPairFast (extra.map sepPair ++ rSeps)) = disjPair c := by
    intro extra c hex_in hc_perm
    have hdp_eq : disjPairFast (extra.map sepPair ++ rSeps) = disjPair c := by
      have hp1 : (extra.map sepPair ++ rSeps).Perm (extra.map sepPair ++ r.map sepPair) :=
        (List.Perm.refl _).append hrSeps_perm
      have hg1 : goodPairs (extra.map sepPair ++ rSeps) := by
        intro p hp
        exact goodPairs_map_sepPair (extra ++ r) p (by rw [List.map_append]; exact hp1.mem_iff.mp hp)
      rw [disjPairFast_perm hg1 hp1]
      exact disjPair_ins_perm extra r c hc_perm
    cases hrb : restBad
    · simp only [Bool.false_eq_true, ↓reduceIte, hdp_eq]
    · simp only [↓reduceIte]
      have hex_e : ∃ e ∈ r, isBadW U1 (nsep0 e) (nsepA e) = true := by
        simp only [restBad, Bool.or_eq_true, List.any_eq_true] at hrb
        rcases hrb with (⟨e, he, hb⟩ | ⟨e, he, hb⟩) | ⟨e, he, hb⟩
        · exact ⟨e, by simp [r, rOf, he], hb⟩
        · exact ⟨e, by simp [r, rOf, he], hb⟩
        · exact ⟨e, by simp [r, rOf, he], hb⟩
      obtain ⟨e, he_in, he_bad⟩ := hex_e
      have hcnt_ws : ∀ k, cnt1 k (ws.map sepPair) =
          ((nsep1 ia.w).testBit k).toNat + (((nsep1 ib.w).testBit k).toNat + cnt1 k (r.map sepPair)) := by
        intro k; unfold cnt1
        have hws_perm' : ws.Perm (ia.w :: ib.w :: r) := hws_perm
        rw [(hws_perm'.map sepPair).countP_eq, List.map_cons, List.map_cons, List.countP_cons, List.countP_cons]
        simp only [sepPair, lor_nsep0_nsepA]
        cases (nsep1 ia.w).testBit k <;> cases (nsep1 ib.w).testBit k <;> simp <;> omega
      have hsub : ∀ k, cnt1 k (r.map sepPair) ≤ cnt1 k (ws.map sepPair) := fun k => by
        rw [hcnt_ws k]; omega
      have hextra : ∀ k, U1.testBit k = true → (nsep1 e).testBit k = true →
          ∀ x ∈ extra, (nsep1 x).testBit k = false := by
        intro k hUk hek x hx
        have hc1 := (hU1 k hUk).2
        have hcr_pos : 1 ≤ cnt1 k (r.map sepPair) := by
          unfold cnt1
          have hpos : 0 < (r.map sepPair).countP (fun p => (Nat.lor p.1 p.2).testBit k) :=
            List.countP_pos_iff.mpr ⟨sepPair e, List.mem_map_of_mem he_in, by dsimp only [sepPair]; rw [lor_nsep0_nsepA]; exact hek⟩
          omega
        rw [hcnt_ws k] at hc1
        have hia0 : (nsep1 ia.w).testBit k = false := by
          cases h : (nsep1 ia.w).testBit k
          · rfl
          · rw [h] at hc1; simp at hc1; omega
        have hib0 : (nsep1 ib.w).testBit k = false := by
          cases h : (nsep1 ib.w).testBit k
          · rfl
          · rw [h] at hc1; simp at hc1; omega
        rcases hex_in x hx with rfl | rfl | rfl
        · rcases hw_op with rfl | rfl
          · exact nsep1_land_false hia0 hib0
          · exact nsep1_lor_false hia0 hib0
        · exact hia0
        · exact hib0
      have hnot := restBad_not_disjExists hU1 he_bad he_in hsub hextra
      cases hdc : disjPair c
      · rfl
      · exfalso
        have hex_c := (disjPairFast_iff (goodPairs_map_sepPair c)).mp hdc
        exact hnot ((disjExists_perm (hc_perm.map sepPair) 0).mp hex_c)
  have hp0 : (ins w r).Perm ([w] ++ r) := perm_ins w r
  have hp1 : (ins w (ins ia.w r)).Perm ([w, ia.w] ++ r) :=
    (perm_ins w _).trans ((perm_ins ia.w r).cons w)
  have hp2 : (ins w (ins ib.w r)).Perm ([w, ib.w] ++ r) :=
    (perm_ins w _).trans ((perm_ins ib.w r).cons w)
  have hp3 : (ins w (ins ia.w (ins ib.w r))).Perm ([w, ia.w, ib.w] ++ r) :=
    (perm_ins w _).trans (((perm_ins ia.w _).trans ((perm_ins ib.w r).cons ia.w)).cons w)
  have hcut1 : Nat.lor (Nat.lor (nsep0 w) (ncuts false r)) (nsep0 ia.w) = ncuts false (ins w (ins ia.w r)) := by
    rw [ncuts_perm false hp1]; simp only [List.cons_append, List.nil_append, ncuts_cons, lor_eq]
    have h0 : nsep false w = nsep0 w := rfl; have h1 : nsep false ia.w = nsep0 ia.w := rfl
    rw [h0, h1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_lor]; cases (nsep0 w).testBit k <;> cases (ncuts false r).testBit k <;> cases (nsep0 ia.w).testBit k <;> rfl
  have hcut2 : Nat.lor (Nat.lor (nsep0 w) (ncuts false r)) (nsep0 ib.w) = ncuts false (ins w (ins ib.w r)) := by
    rw [ncuts_perm false hp2]; simp only [List.cons_append, List.nil_append, ncuts_cons, lor_eq]
    have h0 : nsep false w = nsep0 w := rfl; have h1 : nsep false ib.w = nsep0 ib.w := rfl
    rw [h0, h1]; apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_lor]; cases (nsep0 w).testBit k <;> cases (ncuts false r).testBit k <;> cases (nsep0 ib.w).testBit k <;> rfl
  have hcut3 : Nat.lor (ncuts false ws) (nsep0 w) = ncuts false (ins w (ins ia.w (ins ib.w r))) := by
    rw [ncuts_perm false hws_perm, ncuts_perm false hp3]
    simp only [List.cons_append, List.nil_append, ncuts_cons, lor_eq]
    have h0 : nsep false w = nsep0 w := rfl
    rw [h0, Nat.or_comm]
  unfold bOneNT kidsBOne
  dsimp only
  simp only [brec, frc_eq, withSep_eq, lor_nsep0_nsepA, hia.1, hia.2.1, hia.2.2, hib.1, hib.2.1, hib.2.2,
    revWNT_eq, mapWNT_eq, hpreW, hmidW, mkItemsNT_mapW, insK_eq, call_eq, orB_eq]
  cases okOrd2 prev ia.w ib.w w
  · simp
  · cases isFresh w ws
    · simp
    · simp only [Bool.true_and, ↓reduceIte, List.any_append]
      have hd0 : (if restBad = true then false else disjPairFast ((nsep0 w, nsepA w) :: rSeps)) = disjPair (ins w r) :=
        hbad_disj [w] (ins w r) (by simp) hp0
      have hd1 : (if restBad = true then false else disjPairFast ((nsep0 w, nsepA w) :: (nsep0 ia.w, nsepA ia.w) :: rSeps)) = disjPair (ins w (ins ia.w r)) :=
        hbad_disj [w, ia.w] (ins w (ins ia.w r)) (by simp) hp1
      have hd2 : (if restBad = true then false else disjPairFast ((nsep0 w, nsepA w) :: (nsep0 ib.w, nsepA ib.w) :: rSeps)) = disjPair (ins w (ins ib.w r)) :=
        hbad_disj [w, ib.w] (ins w (ins ib.w r)) (by simp) hp2
      have hd3 : (if restBad = true then false else disjPairFast ((nsep0 w, nsepA w) :: (nsep0 ia.w, nsepA ia.w) :: (nsep0 ib.w, nsepA ib.w) :: rSeps)) = disjPair (ins w (ins ia.w (ins ib.w r))) :=
        hbad_disj [w, ia.w, ib.w] (ins w (ins ia.w (ins ib.w r))) (by simp) hp3
      dsimp only [r, rOf, restBad, rSeps] at hd0 hd1 hd2 hd3 hcut1 hcut2 hcut3 ⊢
      have hsep1_w : nsep true w = nsep1 w := rfl
      have hsep1_a : nsep true ia.w = nsep1 ia.w := rfl
      have hsep1_b : nsep true ib.w = nsep1 ib.w := rfl
      simp only [hd0, hd1, hd2, hd3, hcut1, hcut2, hcut3, hsep1_w, hsep1_a, hsep1_b, if_keepChkP_any]
      have hbr2 : ∀ (c1 c2 : Bool), (if c1 = true then c2 else false) = (c1 && c2) := by
        intro c1 c2; cases c1 <;> cases c2 <;> rfl
      simp only [hbr2]
      rw [four_and_or]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_assoc]

lemma innerNT_eq {U1 : ℕ} (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (hU1 : ∀ r, U1.testBit r = true → r < P ∧ cnt1 r (ws.map sepPair) = 1)
    (pre : List ItemNT) (preW : List ℕ) (ia : ItemNT)
    (hpreW : pre.map ItemNT.w = preW)
    (hpreSep : pre.map (fun e => (e.s0, e.sA)) = preW.map sepPair)
    (hia : ia.s0 = nsep0 ia.w ∧ ia.sA = nsepA ia.w ∧ ia.s1 = nsep1 ia.w) :
    ∀ (restW : List ℕ) (mid : List ItemNT) (midW : List ℕ),
      mid.map ItemNT.w = midW →
      mid.map (fun e => (e.s0, e.sA)) = midW.map sepPair →
      ws.Perm (ia.w :: (preW.reverse ++ (midW.reverse ++ restW))) →
      innerNT maxNext sz prev (ncuts false ws) next ws ia pre
        (ncuts false preW) (ncuts true preW) (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
        (mkItemsNT U1 restW) mid (ncuts false midW) (ncuts true midW)
        (midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) =
      (innerKids true maxNext sz prev ws ia.w (nsep true ia.w) preW (ncuts true preW)
        restW midW (ncuts true midW)).any (fun p => next p.1 p.2) := by
  intro restW; induction restW with
  | nil => intro _ _ _ _ _; rfl
  | cons b postW ih =>
    intro mid midW hmidW hmidSep hperm
    let ib := ItemNT.mk b (nsep0 b) (nsepA b) (nsep1 b) (isBadW U1 (nsep0 b) (nsepA b))
      (ncuts false postW) (ncuts true postW) (postW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
    have hbase0 : Nat.lor (Nat.lor (ncuts false preW) (ncuts false midW)) (ncuts false postW) =
        ncuts false (rOf preW midW postW) := by
      simp only [rOf, ncuts_append, ncuts_perm false (List.reverse_perm _), lor_eq, Nat.or_assoc]
    have hbase1 : Nat.lor (Nat.lor (ncuts true preW) (ncuts true midW)) (ncuts true postW) =
        ncuts true (rOf preW midW postW) := by
      simp only [rOf, ncuts_append, ncuts_perm true (List.reverse_perm _), lor_eq, Nat.or_assoc]
    have hperm_ab : ws.Perm (ia.w :: b :: rOf preW midW postW) := by
      have p1 : (preW.reverse ++ (midW.reverse ++ (b :: postW))).Perm (b :: rOf preW midW postW) := by
        simpa [rOf, List.append_assoc] using (List.perm_middle (l₁ := preW.reverse ++ midW.reverse) (a := b) (l₂ := postW))
      exact hperm.trans (p1.cons ia.w)
    have hperm_next : ws.Perm (ia.w :: (preW.reverse ++ ((b :: midW).reverse ++ postW))) := by
      simpa [List.reverse_cons, List.append_assoc] using hperm
    have hih := ih (ib :: mid) (b :: midW) (by simp [ib, hmidW]) (by simp [ib, sepPair, hmidSep]) hperm_next
    have hmid0' : Nat.lor (ncuts false midW) (nsep0 b) = ncuts false (b :: midW) := by
      rw [ncuts_cons, lor_eq, Nat.or_comm]; rfl
    have hmid1' : Nat.lor (ncuts true midW) (nsep1 b) = ncuts true (b :: midW) := by
      rw [ncuts_cons, lor_eq, Nat.or_comm]; rfl
    have hmb' : orB (midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (isBadW U1 (nsep0 b) (nsepA b)) =
        (b :: midW).any (fun x => isBadW U1 (nsep0 x) (nsepA x)) := by
      simp [orB_eq, Bool.or_comm]
    change frc (Nat.lor (Nat.lor (ncuts false preW) (ncuts false midW)) (ncuts false postW)) (fun base0 =>
      frc (Nat.lor (Nat.lor (ncuts true preW) (ncuts true midW)) (ncuts true postW)) (fun base1 =>
      Bool.rec
        (Bool.rec
          (innerNT maxNext sz prev (ncuts false ws) next ws ia pre
            (ncuts false preW) (ncuts true preW) (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
            (mkItemsNT U1 postW) (ib :: mid) (Nat.lor (ncuts false midW) (nsep0 b))
            (Nat.lor (ncuts true midW) (nsep1 b))
            (orB (midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (isBadW U1 (nsep0 b) (nsepA b))))
          true
          (bOneNT maxNext sz prev (ncuts false ws) next ws ia ib base0 base1
            (orB (orB (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))) (postW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))))
            pre mid (mkItemsNT U1 postW) (Nat.lor ia.w b)))
        true
        (bOneNT maxNext sz prev (ncuts false ws) next ws ia ib base0 base1
          (orB (orB (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (midW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))) (postW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))))
          pre mid (mkItemsNT U1 postW) (Nat.land ia.w b)))) = _
    simp only [frc_eq, brec, hbase0, hbase1, hmid0', hmid1', hmb', orB_eq]
    rw [hih, bOneNT_eq maxNext sz prev next ws hU1 pre mid preW midW postW ia ib (Nat.land ia.w b) (Or.inl rfl) hpreW hmidW hpreSep hmidSep hia ⟨rfl, rfl, rfl⟩ hperm_ab,
        bOneNT_eq maxNext sz prev next ws hU1 pre mid preW midW postW ia ib (Nat.lor ia.w b) (Or.inr rfl) hpreW hmidW hpreSep hmidSep hia ⟨rfl, rfl, rfl⟩ hperm_ab]
    simp only [innerKids, List.any_append, hbase1]
    have hnb : nsep true b = nsep1 b := rfl
    have hmc : Nat.lor (ncuts true midW) (nsep true b) = ncuts true (b :: midW) := by rw [hnb, hmid1']
    rw [hmc]
    cases (kidsBOne true maxNext sz prev ws ia.w b (nsep true ia.w) (nsep true b) (ncuts true (rOf preW midW postW)) (rOf preW midW postW) (Nat.land ia.w b)).any (fun p => next p.1 p.2) <;>
    cases (kidsBOne true maxNext sz prev ws ia.w b (nsep true ia.w) (nsep true b) (ncuts true (rOf preW midW postW)) (rOf preW midW postW) (Nat.lor ia.w b)).any (fun p => next p.1 p.2) <;> simp

lemma outerNT_eq {U1 : ℕ} (maxNext sz prev : ℕ) (next : ℕ → List ℕ → Bool) (ws : List ℕ)
    (hU1 : ∀ r, U1.testBit r = true → r < P ∧ cnt1 r (ws.map sepPair) = 1) :
    ∀ (restW : List ℕ) (pre : List ItemNT) (preW : List ℕ),
      pre.map ItemNT.w = preW →
      pre.map (fun e => (e.s0, e.sA)) = preW.map sepPair →
      ws.Perm (preW.reverse ++ restW) →
      outerNT maxNext sz prev (ncuts false ws) next ws (mkItemsNT U1 restW) pre
        (ncuts false preW) (ncuts true preW) (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) =
      (outerKids true maxNext sz prev ws restW preW (ncuts true preW)).any (fun p => next p.1 p.2) := by
  intro restW; induction restW with
  | nil => intro _ _ _ _ _; rfl
  | cons a tailW ih =>
    intro pre preW hpreW hpreSep hperm
    let ia := ItemNT.mk a (nsep0 a) (nsepA a) (nsep1 a) (isBadW U1 (nsep0 a) (nsepA a))
      (ncuts false tailW) (ncuts true tailW) (tailW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
    have hperm_a : ws.Perm (a :: (preW.reverse ++ ([] ++ tailW))) := by
      simpa using hperm.trans List.perm_middle
    have hperm_next : ws.Perm ((a :: preW).reverse ++ tailW) := by
      simpa [List.reverse_cons, List.append_assoc] using hperm
    have hpre0' : Nat.lor (ncuts false preW) (nsep0 a) = ncuts false (a :: preW) := by
      rw [ncuts_cons, lor_eq, Nat.or_comm]; rfl
    have hpre1' : Nat.lor (ncuts true preW) (nsep1 a) = ncuts true (a :: preW) := by
      rw [ncuts_cons, lor_eq, Nat.or_comm]; rfl
    have hpb' : orB (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (isBadW U1 (nsep0 a) (nsepA a)) =
        (a :: preW).any (fun x => isBadW U1 (nsep0 x) (nsepA x)) := by
      simp [orB_eq, Bool.or_comm]
    change Bool.rec (motive := fun _ => Bool)
      (outerNT maxNext sz prev (ncuts false ws) next ws (mkItemsNT U1 tailW) (ia :: pre)
        (Nat.lor (ncuts false preW) (nsep0 a)) (Nat.lor (ncuts true preW) (nsep1 a))
        (orB (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x))) (isBadW U1 (nsep0 a) (nsepA a))))
      true
      (innerNT maxNext sz prev (ncuts false ws) next ws ia pre
        (ncuts false preW) (ncuts true preW) (preW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
        (mkItemsNT U1 tailW) [] 0 0 false) = _
    simp only [brec, hpre0', hpre1', hpb']
    have hinner := innerNT_eq maxNext sz prev next ws hU1 pre preW ia hpreW hpreSep ⟨rfl, rfl, rfl⟩ tailW [] [] rfl rfl hperm_a
    simp only [ncuts_nil, List.any_nil] at hinner
    rw [ih (ia :: pre) (a :: preW) (by simp [ia, hpreW]) (by simp [ia, sepPair, hpreSep]) hperm_next, hinner]
    simp only [outerKids, List.any_append]
    have hna : nsep true a = nsep1 a := rfl
    have hpc : Nat.lor (ncuts true preW) (nsep true a) = ncuts true (a :: preW) := by rw [hna, hpre1']
    rw [hpc]
    cases (innerKids true maxNext sz prev ws a (nsep true a) preW (ncuts true preW) tailW [] 0).any (fun p => next p.1 p.2) <;> simp

lemma uOne1N_eq {U1 : ℕ} (maxNext sz prev : ℕ) (nextM : ℕ → List ℕ → Bool) (ws : List ℕ)
    (pre : List ItemNT) (preW postW : List ℕ) (ia : ItemNT)
    (hpreW : pre.map ItemNT.w = preW)
    (hia : ia.sA = nsepA ia.w) :
    uOne1N maxNext sz prev (ncuts false ws) nextM ws ia
      (ncuts false (preW.reverse ++ postW)) pre (mkItemsNT U1 postW) =
      (kidsU1NOne maxNext sz prev ws ia.w (ncuts false (preW.reverse ++ postW)) (ncuts false ws) (preW.reverse ++ postW)).any
        (fun p => nextM p.1 p.2) := by
  unfold uOne1N kidsU1NOne
  dsimp only
  simp only [brec, frc_eq, hia, revWNT_eq, mapWNT_eq, hpreW, mkItemsNT_mapW, insK_eq, call_eq, orB_eq]
  cases okOrd1 prev ia.w (nneg ia.w)
  · simp
  · cases isFresh (nneg ia.w) ws
    · simp
    · simp only [Bool.true_and, ↓reduceIte, List.any_append, nsep0_nneg]
      have hbr2 : ∀ (c1 c2 : Bool), (if c1 = true then c2 else false) = (c1 && c2) := by
        intro c1 c2; cases c1 <;> cases c2 <;> rfl
      have hsing : ∀ (c : Bool) (w : ℕ) (l : List ℕ),
          (if c = true then [(w, l)] else []).any (fun p => nextM p.1 p.2) = (c && nextM w l) := by
        intro c w l; cases c <;> simp
      simp only [hsing, hbr2]
      rw [two_and_or]

lemma uAux1N_eq {U1 : ℕ} (maxNext sz prev : ℕ) (nextM : ℕ → List ℕ → Bool) (ws : List ℕ) :
    ∀ (restW : List ℕ) (pre : List ItemNT) (preW : List ℕ),
      pre.map ItemNT.w = preW →
      uAux1N maxNext sz prev (ncuts false ws) nextM ws (mkItemsNT U1 restW) pre (ncuts false preW) =
      (uKids1N maxNext sz prev (ncuts false ws) ws restW preW (ncuts false preW)).any (fun p => nextM p.1 p.2) := by
  intro restW; induction restW with
  | nil => intro _ _ _; rfl
  | cons a postW ih =>
    intro pre preW hpreW
    let ia := ItemNT.mk a (nsep0 a) (nsepA a) (nsep1 a) (isBadW U1 (nsep0 a) (nsepA a))
      (ncuts false postW) (ncuts true postW) (postW.any (fun x => isBadW U1 (nsep0 x) (nsepA x)))
    have hbase0 : Nat.lor (ncuts false preW) (ncuts false postW) = ncuts false (preW.reverse ++ postW) := by
      simp only [ncuts_append, ncuts_perm false (List.reverse_perm _), lor_eq]
    have hpre0' : Nat.lor (ncuts false preW) (nsep0 a) = ncuts false (a :: preW) := by
      rw [ncuts_cons, lor_eq, Nat.or_comm]; rfl
    change frc (Nat.lor (ncuts false preW) (ncuts false postW)) (fun base0 =>
      Bool.rec (motive := fun _ => Bool)
        (uAux1N maxNext sz prev (ncuts false ws) nextM ws (mkItemsNT U1 postW) (ia :: pre)
          (Nat.lor (ncuts false preW) (nsep0 a)))
        true
        (uOne1N maxNext sz prev (ncuts false ws) nextM ws ia base0 pre (mkItemsNT U1 postW))) = _
    simp only [frc_eq, brec, hbase0, hpre0']
    rw [ih (ia :: pre) (a :: preW) (by simp [ia, hpreW]),
        uOne1N_eq (U1 := U1) maxNext sz prev nextM ws pre preW postW ia hpreW rfl]
    simp only [uKids1N, List.any_append, hbase0]
    rw [hpre0']
    cases (kidsU1NOne maxNext sz prev ws a (ncuts false (preW.reverse ++ postW)) (ncuts false ws) (preW.reverse ++ postW)).any (fun p => nextM p.1 p.2) <;> simp

theorem stepM_eq (k1 : ℕ) (nextM : ℕ → List ℕ → Bool) (prev : ℕ) (ws : List ℕ) :
    stepM k1 nextM prev ws = ((ws == [M60]) || (kidsM k1 prev ws).any (fun p => nextM p.1 p.2)) := by
  dsimp only [stepM, kidsM]
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, prepTightGo_eq, ← okLcaGo_eq, ← okBipGo_eq]
  have hokl : okLcaGo ws 0 0 [] = okLca ws := rfl
  have hokb : okBipGo ws 0 0 [] = okBip ws := rfl
  rw [hokl, hokb]
  simp only [outerM_eq]
  cases Nat.beq (ncuts false ws) M60
  · simp
  · cases hcap : Nat.beq (len ws) (Nat.succ (Nat.succ k1))
    · cases Nat.beq (len ws) (Nat.succ k1) <;> cases okBip ws <;> simp
    · have hsl : Nat.beq (len ws) (Nat.succ k1) = false :=
        Bool.eq_false_iff.mpr (fun h => by rw [Nat.beq_eq] at h hcap; omega)
      simp only [hsl, Bool.not_false, ↓reduceIte]
      cases okLca ws <;> simp

theorem step1N_eq (k1 : ℕ) (nextM next1N : ℕ → List ℕ → Bool) (prev : ℕ) (ws : List ℕ) :
    step1N k1 nextM next1N prev ws =
      ((ws == [M60]) || (kids1N k1 prev ws).any (fun t => if t.1 then next1N t.2.1 t.2.2 else nextM t.2.1 t.2.2)) := by
  dsimp only [step1N, kids1N]
  rw [orB_eq, isGoal_eq]
  congr 1
  simp only [brec, prepTightGo_eq, ← okLcaGo_eq]
  have hokl : okLcaGo ws 0 0 [] = okLca ws := rfl
  rw [hokl]
  cases hcap : Nat.beq (len ws) (Nat.succ (Nat.succ k1))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨z1, z2, heq, hz1, hz2⟩ := prepSepNT_spec ws 0 0 0 (fun _ => 0) _ (by simp) (by simp)
    rw [heq]; simp only [lor_eq, Nat.zero_or, frc_eq, prepItemsNT_eq, orB_eq]
    have hz1_eq : z1 = ncuts true ws := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [hz1 r, testBit_ncuts]; simp only [Nat.zero_add, cnt1]
      cases h : ws.any (fun w => (nsep true w).testBit r)
      · simp only [decide_eq_false_iff_not, Nat.not_le, Nat.lt_one_iff]
        rw [List.countP_eq_zero]; intro p hp
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
        have h' := List.any_eq_false.mp h w hw
        dsimp only [sepPair]; rw [lor_nsep0_nsepA]
        exact h'
      · simp only [decide_eq_true_eq]
        obtain ⟨w, hw, hwb⟩ := List.any_eq_true.mp h
        have hpos : 0 < (ws.map sepPair).countP (fun p => (Nat.lor p.1 p.2).testBit r) :=
          List.countP_pos_iff.mpr ⟨sepPair w, List.mem_map_of_mem hw, by dsimp only [sepPair]; rw [lor_nsep0_nsepA]; exact hwb⟩
        omega
    rw [hz1_eq]
    cases h1 : Nat.beq (ncuts true ws) M60
    · simp
    · simp only [↓reduceIte, List.any_append, List.any_map]
      have hU1 : ∀ r, (Nat.land z1 (Nat.xor M60 z2)).testBit r = true → r < P ∧ cnt1 r (ws.map sepPair) = 1 := by
        intro r hr
        rw [land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, testBit_M60, hz1 r, hz2 r] at hr
        simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hr
        have hlt : r < P := by
          by_contra hnl
          have h0 : cnt1 r (ws.map sepPair) = 0 := by
            unfold cnt1; rw [List.countP_eq_zero]; intro p hp
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp hp
            simp only [sepPair, lor_nsep0_nsepA]
            have hf : (nsep1 w).testBit r = false := by rw [testBit_nsep1]; simp [hnl]
            simp [hf]
          omega
        have hlt2 : ¬ 2 ≤ cnt1 r (ws.map sepPair) := by intro h2; simp [hlt, h2] at hr
        exact ⟨hlt, by omega⟩
      have hU1' : ∀ r, (Nat.land (ncuts true ws) (Nat.xor M60 z2)).testBit r = true → r < P ∧ cnt1 r (ws.map sepPair) = 1 :=
        hz1_eq ▸ hU1
      have h1o := outerNT_eq (Nat.succ k1) (len ws) prev next1N ws hU1' ws [] [] rfl rfl (by simp)
      have h2u := uAux1N_eq (U1 := Nat.land (ncuts true ws) (Nat.xor M60 z2)) (Nat.succ k1) (len ws) prev nextM ws ws [] [] rfl
      simp only [ncuts_nil, List.any_nil] at h1o h2u
      rw [h1o, h2u]; rfl
  · simp only [↓reduceIte, outerM_eq]
    cases Nat.beq (ncuts false ws) M60 <;> cases okLca ws <;> simp [List.any_map]
    rfl

theorem expand1N_refute (k : ℕ) (L : List (List ℕ))
    (h1 : L.all (fun ws => !(ws == [M60])) = true)
    (h2 : (expand1N (k + 1) L).all (fun t => !(if t.1 then nopt1N (k + 1) t.2.1 t.2.2 else noptM (k + 1) t.2.1 t.2.2)) = true) :
    L.all (fun ws => !nopt1N (k + 2) 0 ws) = true := by
  rw [List.all_eq_true]; intro ws hws
  change !step1N (k + 1) (noptM (k + 1)) (nopt1N (k + 1)) 0 ws = true
  rw [step1N_eq]
  have hng : (ws == [M60]) = false := by simpa using List.all_eq_true.mp h1 ws hws
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kids1N (k + 1) 0 ws).any (fun t => if t.1 then nopt1N (k + 1) t.2.1 t.2.2 else noptM (k + 1) t.2.1 t.2.2)
  · rfl
  · exfalso
    obtain ⟨t, ht, hnt⟩ := List.any_eq_true.mp h
    have hm : t ∈ expand1N (k + 1) L := List.mem_flatMap.mpr ⟨ws, hws, ht⟩
    have := List.all_eq_true.mp h2 t hm
    simp [hnt] at this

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

lemma disjPair_of_live {k : ℕ} {ws : List ℕ} (hn : ws.Nodup)
    (h : live bopP uopP M60 k ws.toFinset) (hc : ws.length = k) : disjPair ws = true := by
  unfold disjPair
  rw [disjPairFast_iff (goodPairs_map_sepPair ws)]
  obtain ⟨R, S, hR, hS, hdisj, hcov⟩ := live_slack1_split k ws.toFinset h (by rw [List.toFinset_card_of_nodup hn, hc])
  exact disjExists_of_split ws hn R S 0 hR hS hdisj (fun r hr => Or.inr (hcov r hr)) (by simp)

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
  (∀ r1 r2, r1 < P → r2 < P → rows2P.getD r1 ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD r2 ((0 : Fin 6), (0 : Fin 6)) → w.testBit r1 = w.testBit r2) ∧
  (∀ r1 r2, r1 < P → r2 < P → rows2P.getD (P + r1) ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + r2) ((0 : Fin 6), (0 : Fin 6)) → w.testBit (P + r1) = w.testBit (P + r2))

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
      rows2P.getD r1 ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD r2 ((0 : Fin 6), (0 : Fin 6)) →
      rows2P.getD (P + r3) ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + r4) ((0 : Fin 6), (0 : Fin 6)) →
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
            rows2P.getD q1 ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD q2 ((0 : Fin 6), (0 : Fin 6)) →
            rows2P.getD (P + q3) ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + q4) ((0 : Fin 6), (0 : Fin 6)) →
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
            rows2P.getD q1 ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD q2 ((0 : Fin 6), (0 : Fin 6)) →
            rows2P.getD (P + q3) ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + q4) ((0 : Fin 6), (0 : Fin 6)) →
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
    rows2P.getD r1 ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD r2 ((0 : Fin 6), (0 : Fin 6)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hT_masks_eq ▸ hm)
  have hall := List.all_eq_true.mp hT_spec p hp
  have h1' := List.all_eq_true.mp hall r1 (List.mem_range.mpr h1)
  have h2' := List.all_eq_true.mp hall r2 (List.mem_range.mpr h2)
  simp only [hb1, hb2, Bool.not_true, Bool.false_or, beq_iff_eq] at h1' h2'
  exact h1'.trans h2'.symm

lemma hF_masks_same {m : ℕ} (hm : m ∈ F_MASKS) {r1 r2 : ℕ} (h1 : r1 < P) (h2 : r2 < P)
    (hb1 : m.testBit r1 = true) (hb2 : m.testBit r2 = true) :
    rows2P.getD (P + r1) ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + r2) ((0 : Fin 6), (0 : Fin 6)) := by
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

def lcaConflictProp (s : Finset ℕ) (w1 w2 : ℕ) : Prop :=
  ∃ r1 r2 r3 r4, r1 < P ∧ r2 < P ∧ r3 < P ∧ r4 < P ∧
    rows2P.getD r1 ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD r2 ((0 : Fin 6), (0 : Fin 6)) ∧
    rows2P.getD (P + r3) ((0 : Fin 6), (0 : Fin 6)) = rows2P.getD (P + r4) ((0 : Fin 6), (0 : Fin 6)) ∧
    (nsep0 w1).testBit r1 = true ∧ (∀ u ∈ s, u ≠ w1 → (nsep0 u).testBit r1 = false) ∧
    (nsep0 w2).testBit r2 = true ∧ (∀ u ∈ s, u ≠ w2 → (nsep0 u).testBit r2 = false) ∧
    (nsep0 w1).testBit r3 = true ∧ (∀ u ∈ s, u ≠ w1 → (nsep0 u).testBit r3 = false) ∧
    (nsep0 w2).testBit r4 = true ∧ (∀ u ∈ s, u ≠ w2 → (nsep0 u).testBit r4 = false)

lemma lcaConflictProp_symm {s : Finset ℕ} {w1 w2 : ℕ} (h : lcaConflictProp s w1 w2) :
    lcaConflictProp s w2 w1 := by
  obtain ⟨r1, r2, r3, r4, h1, h2, h3, h4, ht, hf, a1, b1, a2, b2, a3, b3, a4, b4⟩ := h
  exact ⟨r2, r1, r4, r3, h2, h1, h4, h3, ht.symm, hf.symm, a2, b2, a1, b1, a4, b4, a3, b3⟩

lemma bipartite_of_liveM_slack1 :
    ∀ k (s : Finset ℕ), live bopP (fun _ => ∅) M60 k s → s.card = k → (∀ w ∈ s, consistent w) →
      ∃ col : ℕ → Bool, ∀ w1 ∈ s, ∀ w2 ∈ s, w1 ≠ w2 → lcaConflictProp s w1 w2 → col w1 ≠ col w2 := by
  intro k; induction k with
  | zero =>
    intro s h hc _
    change s = {M60} at h; simp [h] at hc
  | succ k ih =>
    intro s h hcard hcons
    have huop_empty : ∀ a z, z ∈ (fun _ : ℕ => (∅ : Finset ℕ)) a → False := by
      intro a z hz; simp at hz
    have hz_cov_mono : ∀ {m : ℕ} {z : ℕ} {rest : Finset ℕ},
        live bopP (fun _ => ∅) M60 m (insert z rest) → ∀ r < P,
        (∀ u ∈ rest, (nsep0 u).testBit r = false) → (nsep0 z).testBit r = true := by
      intro m z rest ht r hr hrest0
      have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
      obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false) hgd
        (bopP_mon r) (fun a u hu => False.elim (huop_empty a u hu)) ht
      rcases Finset.mem_insert.mp hw with rfl | hwr
      · rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
      · have h0 := hrest0 w hwr; rw [testBit_nsep0] at h0; simp [hr, hd.1, hd.2] at h0
    have hz_no_mono : ∀ {a b z : ℕ}, z ∈ bopP a b → ∀ r < P,
        (nsep0 a).testBit r = false → (nsep0 b).testBit r = false → (nsep0 z).testBit r = false := by
      intro a b z hz r hr ha0 hb0
      cases hzb : (nsep0 z).testBit r
      · rfl
      · exfalso; rw [testBit_nsep0] at hzb
        simp only [hr, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true'] at hzb
        rcases bopP_mon r a b z hz hzb with h1 | h2
        · rw [testBit_nsep0] at ha0; simp [hr, h1.1, h1.2] at ha0
        · rw [testBit_nsep0] at hb0; simp [hr, h2.1, h2.2] at hb0
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, tail⟩ | ⟨a, _, z, hz, _⟩
    · refine ⟨fun _ => false, fun w1 hw1 w2 hw2 hne hconf => ?_⟩
      obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht, hf, a1, b1, a2, b2, a3, b3, a4, b4⟩ := hconf
      exact False.elim (lca_no_conflict k s (live_mono_uop (by simp) skip) hcard hcons w1 hw1 w2 hw2 hne r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht hf a1 b1 a2 b2 a3 b3 a4 b4)
    · subst hs
      have hzr : z ∉ rest := fun hm => hout (by simp [hm])
      have ht_le := live_card tail; rw [Finset.card_insert_of_notMem hzr] at ht_le
      have hcons' : ∀ w ∈ insert z rest, consistent w := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwr
        · exact consistent_bopP (hcons a ha) (hcons b hb) hz
        · exact hcons w (by simp [hwr])
      by_cases ha_r : a ∈ rest
      · have hb_nr : b ∉ rest := by
          intro hb_r
          have hseq : insert a (insert b rest) = rest := by
            rw [Finset.insert_eq_of_mem hb_r, Finset.insert_eq_of_mem ha_r]
          rw [hseq] at hcard; omega
        have hseq : insert a (insert b rest) = insert b rest := by
          rw [Finset.insert_comm, Finset.insert_eq_of_mem ha_r]
        have hrc : rest.card = k := by rw [hseq, Finset.card_insert_of_notMem hb_nr] at hcard; omega
        have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨fun w => decide (w = a), fun w1 hw1 w2 hw2 hne hconf hcol => ?_⟩
        by_cases h1a : w1 = a
        · have h2a : w2 = a := by simp [h1a] at hcol; exact hcol
          exact hne (h1a.trans h2a.symm)
        · have h2a : w2 ≠ a := by intro h2; simp [h1a, h2] at hcol
          obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩ := hconf
          have htr_b : ∀ x y, x = b → y ∈ rest → y ≠ a →
              lcaConflictProp (insert a (insert b rest)) x y → False := by
            intro x y hxb hyr hya hc
            obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hqt, hqf, hx1, hx1o, hy2, hy2o, hx3, hx3o, hy4, hy4o⟩ := hc
            subst x
            have hzy : z ≠ y := fun h => hzr (h ▸ hyr)
            have hby : b ≠ y := fun h => hb_nr (h ▸ hyr)
            have hz1 : (nsep0 z).testBit q1 = true := hz_cov_mono tail q1 hq1 (fun u hu => hx1o u (by simp [hu]) (fun he => hb_nr (he ▸ hu)))
            have hz3 : (nsep0 z).testBit q3 = true := hz_cov_mono tail q3 hq3 (fun u hu => hx3o u (by simp [hu]) (fun he => hb_nr (he ▸ hu)))
            have hz2 : (nsep0 z).testBit q2 = false := hz_no_mono hz q2 hq2 (hy2o a ha hya.symm) (hy2o b hb hby)
            have hz4 : (nsep0 z).testBit q4 = false := hz_no_mono hz q4 hq4 (hy4o a ha hya.symm) (hy4o b hb hby)
            exact lca_no_conflict k (insert z rest) (live_mono_uop (by simp) tail) ht_eq hcons' z (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hyr) hzy
              q1 q2 q3 q4 hq1 hq2 hq3 hq4 hqt hqf hz1
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx1o u (by simp [hur]) (fun he => hb_nr (he ▸ hur)))
              hy2
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz2; exact hy2o u (by simp [hur]) hun)
              hz3
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx3o u (by simp [hur]) (fun he => hb_nr (he ▸ hur)))
              hy4
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz4; exact hy4o u (by simp [hur]) hun)
          simp only [Finset.mem_insert] at hw1 hw2
          rcases hw1 with hw1a | hw1b | hw1r <;> rcases hw2 with hw2a | hw2b | hw2r
          · exact h1a hw1a
          · exact h1a hw1a
          · exact h1a hw1a
          · exact h2a hw2a
          · exact hne (hw1b.trans hw2b.symm)
          · exact htr_b w1 w2 hw1b hw2r h2a ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩
          · exact h2a hw2a
          · exact htr_b w2 w1 hw2b hw1r h1a (lcaConflictProp_symm ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩)
          · have h1b : b ≠ w1 := fun h => hb_nr (h ▸ hw1r)
            have h2b : b ≠ w2 := fun h => hb_nr (h ▸ hw2r)
            exact lca_no_conflict k (insert z rest) (live_mono_uop (by simp) tail) ht_eq hcons' w1 (Finset.mem_insert_of_mem hw1r) w2 (Finset.mem_insert_of_mem hw2r) hne
              r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r1 hr1 (h1o a ha (Ne.symm h1a)) (h1o b hb h1b); exact h1o u (by simp [hur]) hun)
              h2u
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r2 hr2 (h2o a ha h2a.symm) (h2o b hb h2b); exact h2o u (by simp [hur]) hun)
              h3u
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r3 hr3 (h3o a ha (Ne.symm h1a)) (h3o b hb h1b); exact h3o u (by simp [hur]) hun)
              h4u
              (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r4 hr4 (h4o a ha h2a.symm) (h4o b hb h2b); exact h4o u (by simp [hur]) hun)
      · by_cases hb_r : b ∈ rest
        · have hseq : insert a (insert b rest) = insert a rest := by rw [Finset.insert_eq_of_mem hb_r]
          have hrc : rest.card = k := by rw [hseq, Finset.card_insert_of_notMem ha_r] at hcard; omega
          have ht_eq : (insert z rest).card = k + 1 := by rw [Finset.card_insert_of_notMem hzr]; omega
          refine ⟨fun w => decide (w = b), fun w1 hw1 w2 hw2 hne hconf hcol => ?_⟩
          by_cases h1b : w1 = b
          · have h2b : w2 = b := by simp [h1b] at hcol; exact hcol
            exact hne (h1b.trans h2b.symm)
          · have h2b : w2 ≠ b := by intro h2; simp [h1b, h2] at hcol
            obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩ := hconf
            have htr_a : ∀ x y, x = a → y ∈ rest → y ≠ b →
                lcaConflictProp (insert a (insert b rest)) x y → False := by
              intro x y hxa hyr hyb hc
              obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hqt, hqf, hx1, hx1o, hy2, hy2o, hx3, hx3o, hy4, hy4o⟩ := hc
              subst x
              have hzy : z ≠ y := fun h => hzr (h ▸ hyr)
              have hay : a ≠ y := fun h => ha_r (h ▸ hyr)
              have hz1 : (nsep0 z).testBit q1 = true := hz_cov_mono tail q1 hq1 (fun u hu => hx1o u (by simp [hu]) (fun he => ha_r (he ▸ hu)))
              have hz3 : (nsep0 z).testBit q3 = true := hz_cov_mono tail q3 hq3 (fun u hu => hx3o u (by simp [hu]) (fun he => ha_r (he ▸ hu)))
              have hz2 : (nsep0 z).testBit q2 = false := hz_no_mono hz q2 hq2 (hy2o a ha hay) (hy2o b hb hyb.symm)
              have hz4 : (nsep0 z).testBit q4 = false := hz_no_mono hz q4 hq4 (hy4o a ha hay) (hy4o b hb hyb.symm)
              exact lca_no_conflict k (insert z rest) (live_mono_uop (by simp) tail) ht_eq hcons' z (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hyr) hzy
                q1 q2 q3 q4 hq1 hq2 hq3 hq4 hqt hqf hz1
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx1o u (by simp [hur]) (fun he => ha_r (he ▸ hur)))
                hy2
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz2; exact hy2o u (by simp [hur]) hun)
                hz3
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx3o u (by simp [hur]) (fun he => ha_r (he ▸ hur)))
                hy4
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz4; exact hy4o u (by simp [hur]) hun)
            simp only [Finset.mem_insert] at hw1 hw2
            rcases hw1 with hw1a | hw1b | hw1r <;> rcases hw2 with hw2a | hw2b | hw2r
            · exact hne (hw1a.trans hw2a.symm)
            · exact h2b hw2b
            · exact htr_a w1 w2 hw1a hw2r h2b ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩
            · exact h1b hw1b
            · exact h1b hw1b
            · exact h1b hw1b
            · exact htr_a w2 w1 hw2a hw1r h1b (lcaConflictProp_symm ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩)
            · exact h2b hw2b
            · have h1a : a ≠ w1 := fun h => ha_r (h ▸ hw1r)
              have h2a : a ≠ w2 := fun h => ha_r (h ▸ hw2r)
              exact lca_no_conflict k (insert z rest) (live_mono_uop (by simp) tail) ht_eq hcons' w1 (Finset.mem_insert_of_mem hw1r) w2 (Finset.mem_insert_of_mem hw2r) hne
                r1 r2 r3 r4 hr1 hr2 hr3 hr4 ht12 hf34 h1u
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r1 hr1 (h1o a ha h1a) (h1o b hb (Ne.symm h1b)); exact h1o u (by simp [hur]) hun)
                h2u
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r2 hr2 (h2o a ha h2a) (h2o b hb h2b.symm); exact h2o u (by simp [hur]) hun)
                h3u
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r3 hr3 (h3o a ha h1a) (h3o b hb (Ne.symm h1b)); exact h3o u (by simp [hur]) hun)
                h4u
                (fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r4 hr4 (h4o a ha h2a) (h4o b hb h2b.symm); exact h4o u (by simp [hur]) hun)
        · have hsc : (insert a (insert b rest)).card = rest.card + 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hab, ha_r]), Finset.card_insert_of_notMem hb_r]
          have ht_eq : (insert z rest).card = k := by rw [Finset.card_insert_of_notMem hzr]; omega
          obtain ⟨col', hcol'⟩ := ih (insert z rest) tail ht_eq hcons'
          refine ⟨fun w => if w = a ∨ w = b then col' z else col' w, fun w1 hw1 w2 hw2 hne hconf hcol => ?_⟩
          have pair_ab : ∀ x y, x ∈ insert a (insert b rest) → y ∈ insert a (insert b rest) →
              ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
              lcaConflictProp (insert a (insert b rest)) x y → False := by
            intro x y hx hy hxy hc
            obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hqt, hqf, hx1, hx1o, hy2, hy2o, hx3, hx3o, hy4, hy4o⟩ := hc
            have hxne : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hab; exact hab.symm
            have hzxy : z ∈ bopP x y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hz; exact bopP_comm y x ▸ hz
            have hnry : ∀ u ∈ rest, u ≠ y := by rintro u hu rfl; rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact hb_r hu; exact ha_r hu
            have hz2 : (nsep0 z).testBit q2 = true := hz_cov_mono tail q2 hq2 (fun u hu => hy2o u (by simp [hu]) (hnry u hu))
            have hz4 : (nsep0 z).testBit q4 = true := hz_cov_mono tail q4 hq4 (fun u hu => hy4o u (by simp [hu]) (hnry u hu))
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
          have one_ab : ∀ x y, (x = a ∨ x = b) → y ∈ rest → col' z = col' y →
              lcaConflictProp (insert a (insert b rest)) x y → False := by
            intro x y hx hy heq_c hc
            obtain ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hqt, hqf, _, hx1o, hy2, hy2o, _, hx3o, hy4, hy4o⟩ := hc
            have hnrx : ∀ u ∈ rest, u ≠ x := by rintro u hu rfl; rcases hx with rfl | rfl; exact ha_r hu; exact hb_r hu
            have hya : a ≠ y := fun h => ha_r (h ▸ hy)
            have hyb : b ≠ y := fun h => hb_r (h ▸ hy)
            have hzy : z ≠ y := fun h => hzr (h ▸ hy)
            have hz1 : (nsep0 z).testBit q1 = true := hz_cov_mono tail q1 hq1 (fun u hu => hx1o u (by simp [hu]) (hnrx u hu))
            have hz3 : (nsep0 z).testBit q3 = true := hz_cov_mono tail q3 hq3 (fun u hu => hx3o u (by simp [hu]) (hnrx u hu))
            have hz2 : (nsep0 z).testBit q2 = false := hz_no_mono hz q2 hq2 (hy2o a ha hya) (hy2o b hb hyb)
            have hz4 : (nsep0 z).testBit q4 = false := hz_no_mono hz q4 hq4 (hy4o a ha hya) (hy4o b hb hyb)
            exact hcol' z (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) hzy
              ⟨q1, q2, q3, q4, hq1, hq2, hq3, hq4, hqt, hqf, hz1,
               fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx1o u (by simp [hur]) (hnrx u hur),
               hy2, fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz2; exact hy2o u (by simp [hur]) hun,
               hz3, fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact absurd rfl hun; exact hx3o u (by simp [hur]) (hnrx u hur),
               hy4, fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz4; exact hy4o u (by simp [hur]) hun⟩
              heq_c
          simp only [Finset.mem_insert] at hw1 hw2
          rcases hw1 with hw1a | hw1b | hw1r <;> rcases hw2 with hw2a | hw2b | hw2r
          · exact hne (hw1a.trans hw2a.symm)
          · exact pair_ab w1 w2 (hw1a ▸ ha) (hw2b ▸ hb) (Or.inl ⟨hw1a, hw2b⟩) hconf
          · have h2nab : ¬ (w2 = a ∨ w2 = b) := by rintro (rfl | rfl); exact ha_r hw2r; exact hb_r hw2r
            simp only [hw1a, true_or, ↓reduceIte, h2nab] at hcol
            exact one_ab w1 w2 (Or.inl hw1a) hw2r hcol hconf
          · exact pair_ab w1 w2 (hw1b ▸ hb) (hw2a ▸ ha) (Or.inr ⟨hw1b, hw2a⟩) hconf
          · exact hne (hw1b.trans hw2b.symm)
          · have h2nab : ¬ (w2 = a ∨ w2 = b) := by rintro (rfl | rfl); exact ha_r hw2r; exact hb_r hw2r
            simp only [hw1b, or_true, ↓reduceIte, h2nab] at hcol
            exact one_ab w1 w2 (Or.inr hw1b) hw2r hcol hconf
          · have h1nab : ¬ (w1 = a ∨ w1 = b) := by rintro (rfl | rfl); exact ha_r hw1r; exact hb_r hw1r
            simp only [hw2a, true_or, ↓reduceIte, h1nab] at hcol
            exact one_ab w2 w1 (Or.inl hw2a) hw1r hcol.symm (lcaConflictProp_symm hconf)
          · have h1nab : ¬ (w1 = a ∨ w1 = b) := by rintro (rfl | rfl); exact ha_r hw1r; exact hb_r hw1r
            simp only [hw2b, or_true, ↓reduceIte, h1nab] at hcol
            exact one_ab w2 w1 (Or.inr hw2b) hw1r hcol.symm (lcaConflictProp_symm hconf)
          · have h1a : a ≠ w1 := fun h => ha_r (h ▸ hw1r)
            have h1b : b ≠ w1 := fun h => hb_r (h ▸ hw1r)
            have h2a : a ≠ w2 := fun h => ha_r (h ▸ hw2r)
            have h2b : b ≠ w2 := fun h => hb_r (h ▸ hw2r)
            have h1nab : ¬ (w1 = a ∨ w1 = b) := by rintro (rfl | rfl); exact h1a rfl; exact h1b rfl
            have h2nab : ¬ (w2 = a ∨ w2 = b) := by rintro (rfl | rfl); exact h2a rfl; exact h2b rfl
            simp only [h1nab, h2nab, ↓reduceIte] at hcol
            obtain ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u, h1o, h2u, h2o, h3u, h3o, h4u, h4o⟩ := hconf
            exact hcol' w1 (Finset.mem_insert_of_mem hw1r) w2 (Finset.mem_insert_of_mem hw2r) hne
              ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4, ht12, hf34, h1u,
               fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r1 hr1 (h1o a ha h1a) (h1o b hb h1b); exact h1o u (by simp [hur]) hun,
               h2u, fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r2 hr2 (h2o a ha h2a) (h2o b hb h2b); exact h2o u (by simp [hur]) hun,
               h3u, fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r3 hr3 (h3o a ha h1a) (h3o b hb h1b); exact h3o u (by simp [hur]) hun,
               h4u, fun u hu hun => by rcases Finset.mem_insert.mp hu with rfl | hur; exact hz_no_mono hz r4 hr4 (h4o a ha h2a) (h4o b hb h2b); exact h4o u (by simp [hur]) hun⟩
              hcol
    · exact False.elim (huop_empty a z hz)

lemma testBit_adjRow (i : ℕ) (p : ℕ × ℕ) : ∀ (ms : List (ℕ × ℕ)) (j u : ℕ),
    (adjRow i p ms j (2 ^ j)).testBit u = true →
    ∃ t, t < ms.length ∧ u = j + t ∧ i ≠ j + t ∧ hasConf p (ms.getD t (0, 0)) = true := by
  intro ms; induction ms with
  | nil => intro j u h; simp [adjRow] at h
  | cons q rest ih =>
    intro j u h
    change (frcT (adjRow i p rest (Nat.succ j) (Nat.mul 2 (2 ^ j))) (fun r =>
      Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) r (Nat.lor (2 ^ j) r) (hasConf p q)) r (Nat.beq i j))).testBit u = true at h
    have hpow : Nat.mul 2 (2 ^ j) = 2 ^ (Nat.succ j) := by change 2 * 2 ^ j = 2 ^ (j + 1); rw [Nat.pow_succ]; omega
    simp only [frcT_eq, hpow, brec] at h
    by_cases hij : Nat.beq i j = true
    · simp only [hij, ↓reduceIte] at h
      obtain ⟨t, ht, hu, hne, hc⟩ := ih (Nat.succ j) u h
      exact ⟨t + 1, by simp; omega, by omega, by omega, by simpa using hc⟩
    · simp only [hij, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hcf : hasConf p q = true
      · simp only [hcf, ↓reduceIte, lor_eq, Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true] at h
        rcases h with heq | hr
        · have hju : j = u := by simpa using heq
          exact ⟨0, by simp, by omega, fun he => hij (Nat.beq_eq.mpr (by omega)), by simpa using hcf⟩
        · obtain ⟨t, ht, hu, hne, hc⟩ := ih (Nat.succ j) u hr
          exact ⟨t + 1, by simp; omega, by omega, by omega, by simpa using hc⟩
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨t, ht, hu, hne, hc⟩ := ih (Nat.succ j) u h
        exact ⟨t + 1, by simp; omega, by omega, by omega, by simpa using hc⟩

lemma buildAdj_getD (all : List (ℕ × ℕ)) : ∀ (ms : List (ℕ × ℕ)) (i t : ℕ),
    t < ms.length → (buildAdj ms all i).getD t 0 = adjRow (i + t) (ms.getD t (0, 0)) all 0 1 := by
  intro ms; induction ms with
  | nil => intro _ _ ht; simp at ht
  | cons p rest ih =>
    intro i t ht
    cases t with
    | zero => simp [buildAdj, frcT_eq]
    | succ t =>
      simp only [List.length_cons] at ht
      change (frcT (adjRow i p all 0 1) (fun r => r :: buildAdj rest all (Nat.succ i))).getD (t + 1) 0 = _
      simp only [frcT_eq]
      change (buildAdj rest all (Nat.succ i)).getD t 0 = _
      rw [ih (Nat.succ i) t (by omega)]
      have heq : Nat.succ i + t = i + (t + 1) := by omega
      rw [heq]; rfl

lemma buildAdj_len (all : List (ℕ × ℕ)) : ∀ (ms : List (ℕ × ℕ)) (i : ℕ),
    (buildAdj ms all i).length = ms.length := by
  intro ms; induction ms with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro i
    change (frcT (adjRow i p all 0 1) (fun r => r :: buildAdj rest all (Nat.succ i))).length = _
    simp only [frcT_eq, List.length_cons, ih]

lemma nbsGo_col (col : ℕ → Bool) (b : Bool) : ∀ (rem : List ℕ) (S idx : ℕ),
    (∀ t u, t < rem.length → (rem.getD t 0).testBit u = true → col (idx + t) ≠ col u) →
    (∀ j, S.testBit j = true → col j = b) →
    ∀ u, (nbsGo rem S (2 ^ idx)).testBit u = true → col u = !b := by
  intro rem; induction rem with
  | nil => intro _ _ _ _ u hu; simp [nbsGo] at hu
  | cons a rest ih =>
    intro S idx hadj hS u hu
    change (frcT (nbsGo rest S (Nat.mul 2 (2 ^ idx))) (fun r =>
      Bool.rec (motive := fun _ => ℕ) (Nat.lor a r) r (Nat.beq (Nat.land S (2 ^ idx)) 0))).testBit u = true at hu
    have hpow : Nat.mul 2 (2 ^ idx) = 2 ^ (idx + 1) := by change 2 * 2 ^ idx = 2 ^ (idx + 1); rw [Nat.pow_succ]; omega
    simp only [frcT_eq, hpow, brec] at hu
    have hrest_adj : ∀ t u, t < rest.length → (rest.getD t 0).testBit u = true → col ((idx + 1) + t) ≠ col u := by
      intro t u ht htu
      have := hadj (t + 1) u (by simp; omega) (by simpa using htu)
      have heq : idx + (t + 1) = (idx + 1) + t := by omega
      rwa [heq] at this
    by_cases h0 : Nat.beq (Nat.land S (2 ^ idx)) 0 = true
    · simp only [h0, ↓reduceIte] at hu
      exact ih S (idx + 1) hrest_adj hS u hu
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hu
      rcases hu with hau | hru
      · have hSi : S.testBit idx = true := by
          have hne : Nat.land S (2 ^ idx) ≠ 0 := fun h => h0 (Nat.beq_eq.mpr h)
          obtain ⟨r, hr⟩ := exists_testBit_of_ne_zero hne
          rw [land_eq, Nat.testBit_land, Nat.testBit_two_pow, Bool.and_eq_true] at hr
          have hir : idx = r := by simpa using hr.2
          exact hir ▸ hr.1
        have hci : col idx = b := hS idx hSi
        have hne_c : col idx ≠ col u := by
          have := hadj 0 u (by simp) (by simpa using hau)
          simpa using this
        cases hb : b <;> cases hcu : col u <;> simp_all
      · exact ih S (idx + 1) hrest_adj hS u hru

lemma bipComp_true (adj : List ℕ) (col : ℕ → Bool)
    (hadj : ∀ i u, i < adj.length → (adj.getD i 0).testBit u = true → col i ≠ col u)
    (b : Bool) (k : ℕ → Bool) (hk : ∀ v, k v = true) :
    ∀ steps c0 c1,
      (∀ j, c0.testBit j = true → col j = b) →
      (∀ j, c1.testBit j = true → col j = !b) →
      bipComp adj k steps c0 c1 = true := by
  intro steps; induction steps with
  | zero => intro c0 c1 _ _; exact hk _
  | succ steps ih =>
    intro c0 c1 hc0 hc1
    unfold bipComp; simp only [frc_eq, brec]
    have hadj0 : ∀ t u, t < adj.length → (adj.getD t 0).testBit u = true → col (0 + t) ≠ col u := by
      simpa using hadj
    have hc0' : ∀ j, (Nat.lor c0 (nbsGo adj c1 1)).testBit j = true → col j = b := by
      intro j hj; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hc0 j h
      · have := nbsGo_col col (!b) adj c1 0 hadj0 hc1 j h; simpa using this
    have hc1' : ∀ j, (Nat.lor c1 (nbsGo adj c0 1)).testBit j = true → col j = !b := by
      intro j hj; rw [lor_eq, Nat.testBit_lor, Bool.or_eq_true] at hj
      rcases hj with h | h
      · exact hc1 j h
      · exact nbsGo_col col b adj c0 0 hadj0 hc0 j h
    have hdisj : Nat.land (Nat.lor c0 (nbsGo adj c1 1)) (Nat.lor c1 (nbsGo adj c0 1)) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [land_eq, Nat.testBit_land, Nat.zero_testBit]
      cases h1 : (Nat.lor c0 (nbsGo adj c1 1)).testBit j
      · rfl
      · cases h2 : (Nat.lor c1 (nbsGo adj c0 1)).testBit j
        · rfl
        · exfalso; have e1 := hc0' j h1; have e2 := hc1' j h2
          cases hb : b <;> simp_all
    simp only [Nat.beq_eq.mpr hdisj, ↓reduceIte]
    split_ifs <;> first | exact hk _ | exact ih _ _ hc0' hc1'

lemma bipLoop_true (adj : List ℕ) (m : ℕ) (col : ℕ → Bool)
    (hadj : ∀ i u, i < adj.length → (adj.getD i 0).testBit u = true → col i ≠ col u) :
    ∀ rem idx vis, bipLoop adj m rem (2 ^ idx) vis = true := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro idx vis
    change Bool.rec
      (Bool.rec
        (bipLoop adj m rest (Nat.mul 2 (2 ^ idx)) vis)
        (bipComp adj (fun comp => bipLoop adj m rest (Nat.mul 2 (2 ^ idx)) (Nat.lor vis comp)) m (2 ^ idx) 0)
        (Nat.beq (Nat.land vis (2 ^ idx)) 0))
      (bipLoop adj m rest (Nat.mul 2 (2 ^ idx)) vis)
      (Nat.beq a 0) = true
    have hpow : Nat.mul 2 (2 ^ idx) = 2 ^ (idx + 1) := by change 2 * 2 ^ idx = 2 ^ (idx + 1); rw [Nat.pow_succ]; omega
    simp only [hpow, brec]
    split_ifs
    · exact ih (idx + 1) vis
    · exact bipComp_true adj col hadj (col idx) _ (fun v => ih (idx + 1) (Nat.lor vis v)) m (2 ^ idx) 0
        (fun j hj => by rw [Nat.testBit_two_pow] at hj; have hij : idx = j := (by simpa using hj); subst hij; rfl)
        (fun j hj => by simp at hj)
    · exact ih (idx + 1) vis

def lcaWires (U : ℕ) (ws : List ℕ) : List ℕ :=
  ws.filter (fun w => !Nat.beq (Nat.land (nsep0 w) U) 0)

lemma lcaMasks_eq (U : ℕ) (ws : List ℕ) :
    lcaMasks U (ws.map nsep0) =
      (lcaWires U ws).map (fun w => (maskOf T_MASKS (Nat.land (nsep0 w) U), maskOf F_MASKS (Nat.land (nsep0 w) U))) := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    change frcT (Nat.land (nsep0 w) U) (fun u =>
      Bool.rec (motive := fun _ => List (ℕ × ℕ)) (frcT (maskOf T_MASKS u) (fun tm => frcT (maskOf F_MASKS u) (fun fm => (tm, fm) :: lcaMasks U (tl.map nsep0))))
        (lcaMasks U (tl.map nsep0)) (Nat.beq u 0)) = _
    simp only [frcT_eq, brec, ih, lcaWires, List.filter_cons]
    cases Nat.beq (Nat.land (nsep0 w) U) 0 <;> simp

lemma okBipGo_soundM {k : ℕ} {s : Finset ℕ}
    (hlive : live bopP (fun _ => ∅) M60 k s) (hcard : s.card = k) (hcons : ∀ w ∈ s, consistent w) :
    ∀ (ws seen : List ℕ) (z1 z2 : ℕ),
      (ws ++ seen).Nodup → (ws ++ seen).toFinset = s →
      (∀ r, z1.testBit r = true ↔ ∃ w ∈ seen, (nsep0 w).testBit r = true) →
      (∀ r, (∃ w1 ∈ seen, ∃ w2 ∈ seen, w1 ≠ w2 ∧ (nsep0 w1).testBit r = true ∧ (nsep0 w2).testBit r = true) → z2.testBit r = true) →
      okBipGo ws z1 z2 (seen.map nsep0) = true := by
  intro ws; induction ws with
  | nil =>
    intro seen z1 z2 hnd hfs hz1 hz2
    simp only [List.nil_append] at hnd hfs
    change frc (Nat.land z1 (Nat.xor M60 z2)) (fun U => Bool.rec (okBipCheck U (seen.map nsep0)) true (Nat.beq U 0)) = true
    simp only [frc_eq, brec]
    by_cases hU0 : Nat.beq (Nat.land z1 (Nat.xor M60 z2)) 0 = true
    · simp only [hU0, ↓reduceIte]
    · simp only [hU0, Bool.false_eq_true, ↓reduceIte]
      let U := Nat.land z1 (Nat.xor M60 z2)
      obtain ⟨colW, hcolW⟩ := bipartite_of_liveM_slack1 k s hlive hcard hcons
      unfold okBipCheck
      let wsU := lcaWires U seen
      have hwsU_nd : wsU.Nodup := hnd.filter _
      have hms_eq : lcaMasks U (seen.map nsep0) =
          wsU.map (fun w => (maskOf T_MASKS (Nat.land (nsep0 w) U), maskOf F_MASKS (Nat.land (nsep0 w) U))) :=
        lcaMasks_eq U seen
      rw [hms_eq]
      let ms := wsU.map (fun w => (maskOf T_MASKS (Nat.land (nsep0 w) U), maskOf F_MASKS (Nat.land (nsep0 w) U)))
      let adj := buildAdj ms ms 0
      have hadj : ∀ i j, i < adj.length → (adj.getD i 0).testBit j = true → colW (wsU.getD i 0) ≠ colW (wsU.getD j 0) := by
        intro i j hi hbit
        have hi_ms : i < ms.length := by rwa [buildAdj_len] at hi
        rw [buildAdj_getD ms ms 0 i hi_ms, Nat.zero_add] at hbit
        obtain ⟨j', hj', rfl, hne_ij, hcf⟩ := testBit_adjRow i (ms.getD i (0, 0)) ms 0 j hbit
        simp only [Nat.zero_add] at hne_ij hj'
        have hi_w : i < wsU.length := by simpa [ms] using hi_ms
        have hj_w : j' < wsU.length := by simpa [ms] using hj'
        let w1 := wsU.getD i 0
        let w2 := wsU.getD j' 0
        have hw1_m : w1 ∈ wsU := by
          simp only [w1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_w, Option.getD_some]
          exact List.getElem_mem hi_w
        have hw2_m : w2 ∈ wsU := by
          simp only [w2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_w, Option.getD_some]
          exact List.getElem_mem hj_w
        have hw1_s : w1 ∈ s := hfs ▸ List.mem_toFinset.mpr (List.mem_filter.mp hw1_m).1
        have hw2_s : w2 ∈ s := hfs ▸ List.mem_toFinset.mpr (List.mem_filter.mp hw2_m).1
        have hne_w : w1 ≠ w2 := by
          intro heq
          have he1 : w1 = wsU[i] := by simp [w1, List.getD_eq_getElem?_getD, hi_w]
          have he2 : w2 = wsU[j'] := by simp [w2, List.getD_eq_getElem?_getD, hj_w]
          rw [he1, he2] at heq
          exact hne_ij ((List.Nodup.getElem_inj_iff hwsU_nd).mp heq)
        have hget_ms : ∀ t (ht : t < wsU.length),
            ms.getD t (0, 0) = (maskOf T_MASKS (Nat.land (nsep0 (wsU.getD t 0)) U), maskOf F_MASKS (Nat.land (nsep0 (wsU.getD t 0)) U)) := by
          intro t ht
          have hlt_m : t < ms.length := by simpa [ms] using ht
          simp only [ms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]
        rw [hget_ms i hi_w, hget_ms j' hj_w] at hcf
        unfold hasConf at hcf; simp only [brec] at hcf
        have htm : Nat.land (maskOf T_MASKS (Nat.land (nsep0 w1) U)) (maskOf T_MASKS (Nat.land (nsep0 w2) U)) ≠ 0 := by
          intro h0; dsimp only [w1, w2] at h0; rw [Nat.beq_eq.mpr h0] at hcf; simp at hcf
        have hfm : Nat.land (maskOf F_MASKS (Nat.land (nsep0 w1) U)) (maskOf F_MASKS (Nat.land (nsep0 w2) U)) ≠ 0 := by
          intro h0; dsimp only [w1, w2] at h0; rw [Nat.beq_eq.mpr h0] at hcf; simp at hcf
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
            simp only [U, land_eq, xor_eq, Nat.testBit_land, Nat.testBit_xor, Bool.and_eq_true, bne_iff_ne] at hUr; exact hUr
          have hlt : r < P := by rw [testBit_nsep0] at hwr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hwr; exact hwr.1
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
        obtain ⟨hr1, h1o⟩ := hU_info hbr1.1.2 hw1_s hbr1.1.1
        obtain ⟨hr2, h2o⟩ := hU_info hbr2.1.2 hw2_s hbr2.1.1
        obtain ⟨hr3, h3o⟩ := hU_info hbr3.1.2 hw1_s hbr3.1.1
        obtain ⟨hr4, h4o⟩ := hU_info hbr4.1.2 hw2_s hbr4.1.1
        simp only [Nat.zero_add]; exact hcolW w1 hw1_s w2 hw2_s hne_w
          ⟨r1, r2, r3, r4, hr1, hr2, hr3, hr4,
           hT_masks_same hmt hr1 hr2 hbr1.2 hbr2.2, hF_masks_same hmf hr3 hr4 hbr3.2 hbr4.2,
           hbr1.1.1, h1o, hbr2.1.1, h2o, hbr3.1.1, h3o, hbr4.1.1, h4o⟩
      exact bipLoop_true adj (len adj) (fun i => colW (wsU.getD i 0)) hadj adj 0 0
  | cons w rest ih =>
    intro seen z1 z2 hnd hfs hz1 hz2
    change frc (nsep0 w) (fun sw => frc (Nat.lor z2 (Nat.land z1 sw)) (fun z2' =>
      frc (Nat.lor z1 sw) (fun z1' => okBipGo rest z1' z2' (sw :: seen.map nsep0)))) = true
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

lemma okBip_of_liveM {k : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ w ∈ ws, consistent w)
    (h : live bopP (fun _ => ∅) M60 k ws.toFinset) (hc : ws.length = k) : okBip ws = true := by
  exact okBipGo_soundM h (by rw [List.toFinset_card_of_nodup hn, hc])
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

lemma ncuts0_of_liveM {k : ℕ} {ws : List ℕ} (h : live bopP (fun _ => ∅) M60 k ws.toFinset) :
    ncuts false ws = M60 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, testBit_M60]
  by_cases hr : r < P
  · simp only [hr, decide_true, List.any_eq_true]
    have hgd : M60.testBit r = true ∧ M60.testBit (P + r) = false := by rw [testBit_M60, testBit_M60]; simp [hr]
    obtain ⟨w, hw, hd⟩ := live_separates (fun w => w.testBit r = true ∧ w.testBit (P + r) = false)
      hgd (bopP_mon r) (by simp) h
    refine ⟨w, List.mem_toFinset.mp hw, ?_⟩
    change (nsep0 w).testBit r = true; rw [testBit_nsep0]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (nsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, _, hw⟩ := List.any_eq_true.mp h1
      change (nsep0 w).testBit r = true at hw; rw [testBit_nsep0] at hw; simp [hr] at hw

lemma reach1M_complete {ws : List ℕ} (hn : ws.Nodup) (h : live bopP (fun _ => ∅) M60 1 ws.toFinset) :
    reach1M ws = true := by
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, rest, hs, htail⟩ | ⟨_, _, _, hz, _⟩
  · have := singleton_list hn h0; subst this; simp [reach1M]
  · change insert z rest = {M60} at htail
    have hzm : z = M60 := by
      have : z ∈ ({M60} : Finset ℕ) := htail ▸ Finset.mem_insert_self z rest
      simpa using this
    subst hzm
    have hrest_e : rest = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]; intro hxr
      have hx_in : x ∈ ({M60} : Finset ℕ) := htail ▸ Finset.mem_insert_of_mem hxr
      have hxm : x = M60 := by simpa using hx_in
      subst hxm; exact hout (by rw [hs]; simp [hxr])
    subst hrest_e
    have hlen : ws.length = 2 := by
      rw [← List.toFinset_card_of_nodup hn, hs, Finset.card_insert_of_notMem (by simp [hab]),
          Finset.card_insert_of_notMem (by simp), Finset.card_empty]
    match ws, hlen, hn, hs with
    | [x, y], _, hn', hs' =>
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        have hx : x ∈ insert a (insert b (∅ : Finset ℕ)) := by rw [← hs']; simp
        have hy : y ∈ insert a (insert b (∅ : Finset ℕ)) := by rw [← hs']; simp
        have hne : x ≠ y := by have := (List.nodup_cons.mp hn').1; simpa using this
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne
      have hzop := (Finset.mem_filter.mp hz).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzop
      simp only [reach1M, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzop with h1 | h1
        · exact Or.inl h1.symm
        · exact Or.inr h1.symm
      · rcases hzop with h1 | h1
        · exact Or.inl (Nat.and_comm _ _ ▸ h1.symm)
        · exact Or.inr (Nat.or_comm _ _ ▸ h1.symm)
  · simp at hz

lemma mem_innerKids_app (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) (a sa : ℕ) (pre : List ℕ) (preCut : ℕ) :
    ∀ l1 mid midCut b post p,
      p ∈ kidsBOne d maxNext sz prev ws a b sa (nsep d b)
          (Nat.lor (Nat.lor preCut (Nat.lor midCut (ncuts d l1))) (ncuts d post))
          (rOf pre (l1.reverse ++ mid) post) (Nat.land a b) ∨
      p ∈ kidsBOne d maxNext sz prev ws a b sa (nsep d b)
          (Nat.lor (Nat.lor preCut (Nat.lor midCut (ncuts d l1))) (ncuts d post))
          (rOf pre (l1.reverse ++ mid) post) (Nat.lor a b) →
      p ∈ innerKids d maxNext sz prev ws a sa pre preCut (l1 ++ b :: post) mid midCut := by
  intro l1; induction l1 with
  | nil =>
    intro mid midCut b post p hp
    simp only [List.nil_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hp ⊢
    simp only [innerKids, List.mem_append]; left; exact hp
  | cons x xs ih =>
    intro mid midCut b post p hp
    simp only [List.cons_append, innerKids, List.mem_append]
    right
    apply ih (x :: mid) (Nat.lor midCut (nsep d x)) b post p
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hp

lemma mem_outerKids_app (d : Bool) (maxNext sz prev : ℕ) (ws : List ℕ) :
    ∀ l0 pre preCut a l1 b post p,
      p ∈ kidsBOne d maxNext sz prev ws a b (nsep d a) (nsep d b)
          (Nat.lor (Nat.lor (Nat.lor preCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
          (rOf (l0.reverse ++ pre) l1.reverse post) (Nat.land a b) ∨
      p ∈ kidsBOne d maxNext sz prev ws a b (nsep d a) (nsep d b)
          (Nat.lor (Nat.lor (Nat.lor preCut (ncuts d l0)) (ncuts d l1)) (ncuts d post))
          (rOf (l0.reverse ++ pre) l1.reverse post) (Nat.lor a b) →
      p ∈ outerKids d maxNext sz prev ws (l0 ++ a :: (l1 ++ b :: post)) pre preCut := by
  intro l0; induction l0 with
  | nil =>
    intro pre preCut a l1 b post p hp
    simp only [List.nil_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hp ⊢
    simp only [outerKids, List.mem_append]; left
    apply mem_innerKids_app d maxNext sz prev ws a (nsep d a) pre preCut l1 [] 0 b post p
    simpa [lor_eq, Nat.zero_or] using hp
  | cons x xs ih =>
    intro pre preCut a l1 b post p hp
    simp only [List.cons_append, outerKids, List.mem_append]
    right
    apply ih (x :: pre) (Nat.lor preCut (nsep d x)) a l1 b post p
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hp

lemma mem_uKids1N_app (maxNext sz prev ws0 : ℕ) (ws : List ℕ) :
    ∀ l0 pre pre0 a post p,
      p ∈ kidsU1NOne maxNext sz prev ws a (Nat.lor (Nat.lor pre0 (ncuts false l0)) (ncuts false post)) ws0
          ((l0.reverse ++ pre).reverse ++ post) →
      p ∈ uKids1N maxNext sz prev ws0 ws (l0 ++ a :: post) pre pre0 := by
  intro l0; induction l0 with
  | nil =>
    intro pre pre0 a post p hp
    simp only [List.nil_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hp ⊢
    simp only [uKids1N, List.mem_append]; left; exact hp
  | cons x xs ih =>
    intro pre pre0 a post p hp
    simp only [List.cons_append, uKids1N, List.mem_append]
    right
    apply ih (x :: pre) (Nat.lor pre0 (nsep0 x)) a post p
    have hn : nsep false x = nsep0 x := rfl
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, hn, lor_eq, Nat.or_assoc] using hp

lemma stepM_kidsM {k prev : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ w ∈ ws, consistent w)
    (h : liveCanon bopP (fun _ => ∅) M60 (k + 2) prev ws.toFinset) (hne : ws ≠ [M60]) :
    ∃ p ∈ kidsM (k + 1) prev ws, p.2.Nodup ∧ (∀ w ∈ p.2, consistent w) ∧
      liveCanon bopP (fun _ => ∅) M60 (k + 1) p.1 p.2.toFinset := by
  have hlive : live bopP (fun _ => ∅) M60 (k + 2) ws.toFinset := liveCanon_to_live h
  rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, hord, rest, hs, tail⟩ | ⟨_, _, _, hz, _⟩
  · exact absurd (singleton_list hn h0) hne
  · have hlive_t : live bopP (fun _ => ∅) M60 (k + 1) (insert z rest) := liveCanon_to_live tail
    have hz_ne : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
    have hfr : isFresh z ws = true := isFresh_true hz_ne.1 hz_ne.2 (fun hm => hout (List.mem_toFinset.mpr hm))
    have htcard := live_card hlive_t
    have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
    rw [Finset.card_insert_of_notMem hzr] at htcard
    have hcons_z : consistent z := consistent_bopP (hcons a (List.mem_toFinset.mp ha)) (hcons b (List.mem_toFinset.mp hb)) hz
    have go : ∀ {a b : ℕ} {l0 l1 post : List ℕ},
        ws = l0 ++ (a :: (l1 ++ (b :: post))) →
        ws.toFinset = insert a (insert b rest) →
        z ∈ bopP a b →
        okOrd2 prev a b z = true →
        ∃ p ∈ outerKids false (k + 2) ws.length prev ws ws [] 0,
          p.2.Nodup ∧ (∀ w ∈ p.2, consistent w) ∧ liveCanon bopP (fun _ => ∅) M60 (k + 1) p.1 p.2.toFinset := by
      intro a b l0 l1 post hws hset hz' hord'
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
      have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false l1)) (ncuts false post) = ncuts false r := by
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
        · have hfs : r.toFinset = rest := by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
          have hrcard : rest.card = r.length := by rw [← hfs, List.toFinset_card_of_nodup hr_nd]
          exact ⟨r, hr_nd, hfs, Or.inl ⟨rfl, by omega⟩⟩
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
      have hcanon_c : liveCanon bopP (fun _ => ∅) M60 (k + 1) z c.toFinset := hfc ▸ tail
      have hcut : ncuts false c = M60 := ncuts0_of_liveM (hfc ▸ hlive_t)
      have hbin : (z, c) ∈ kidsBOne false (k + 2) ws.length prev ws a b (nsep false a) (nsep false b) (ncuts false r) r z := by
        unfold kidsBOne
        simp only [hord', hfr, Bool.true_and, Bool.false_and, ↓reduceIte, List.mem_append, keepChkP, keepChk]
        rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · have hq : nsep false z ||| ncuts false r = M60 := by simpa [c, ncuts_ins] using hcut
          left; left; left
          have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep false z) (ncuts false r)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, c, List.map_cons, List.map_nil, List.mem_singleton]
        · have hq : (nsep false z ||| ncuts false r) ||| nsep false a = M60 := by
            have hc' : nsep false z ||| (nsep false a ||| ncuts false r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep false z).testBit i <;> cases (ncuts false r).testBit i <;> cases (nsep false a).testBit i <;> rfl
          left; left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep false z) (ncuts false r)) (nsep false a)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, c, List.map_cons, List.map_nil, List.mem_singleton]
        · have hq : (nsep false z ||| ncuts false r) ||| nsep false b = M60 := by
            have hc' : nsep false z ||| (nsep false b ||| ncuts false r) = M60 := by simpa [c, ncuts_ins] using hcut
            rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
            simp only [Nat.testBit_lor]; cases (nsep false z).testBit i <;> cases (ncuts false r).testBit i <;> cases (nsep false b).testBit i <;> rfl
          left; right
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep false z) (ncuts false r)) (nsep false b)) M60) = true := by
            simp [Nat.ble_eq, hle, hq]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, c, List.map_cons, List.map_nil, List.mem_singleton]
        · right
          have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, c, List.map_cons, List.map_nil, List.mem_singleton]
      have hmem : (z, c) ∈ outerKids false (k + 2) ws.length prev ws ws [] 0 := by
        have htmp : (z, c) ∈ outerKids false (k + 2) ws.length prev ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
          apply mem_outerKids_app false (k + 2) ws.length prev ws l0 [] 0 a l1 b post (z, c)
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
    have h0 := ncuts0_of_liveM hlive
    have hokl : (!(Nat.beq ws.length (Nat.succ (Nat.succ (k + 1)))) || okLca ws) = true := by
      cases hcap : Nat.beq ws.length (Nat.succ (Nat.succ (k + 1)))
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        exact okLca_of_live hn hcons (live_mono_uop (by simp) hlive) (Nat.beq_eq.mp hcap)
    have hokb : (!(Nat.beq ws.length (Nat.succ (k + 1))) || okBip ws) = true := by
      cases hsl : Nat.beq ws.length (Nat.succ (k + 1))
      · simp
      · simp only [Bool.not_true, Bool.false_or]
        exact okBip_of_liveM hn hcons hlive (Nat.beq_eq.mp hsl)
    dsimp only [kidsM]; simp only [len_eq, h0, hokl, hokb, Nat.beq_refl, Bool.true_and, ↓reduceIte]
    obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    · exact go hws hs hz hord_ab
    · exact go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hord_ba
  · simp at hz

theorem noptM_complete : ∀ k prev (ws : List ℕ), ws.Nodup → (∀ w ∈ ws, consistent w) →
    liveCanon bopP (fun _ => ∅) M60 k prev ws.toFinset → noptM k prev ws = true := by
  intro k; induction k with
  | zero => intro _ ws hn _ h; simp [noptM, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun _ ws hn _ h => reach1M_complete hn (liveCanon_to_live h)
    | succ k =>
      intro prev ws hn hcons h
      change stepM (k + 1) (noptM (k + 1)) prev ws = true
      rw [stepM_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨p, hp, hnc, hcc, hlc⟩ := stepM_kidsM hn hcons h hg
        exact ⟨p, hp, ih p.1 p.2 hnc hcc hlc⟩

lemma step1N_kids1N {k prev : ℕ} {ws : List ℕ} (hn : ws.Nodup) (hcons : ∀ w ∈ ws, consistent w)
    (h : live1Canon bopP uopP M60 (k + 2) true prev ws.toFinset) (hne : ws ≠ [M60]) :
    ∃ t ∈ kids1N (k + 1) prev ws, t.2.2.Nodup ∧ (∀ w ∈ t.2.2, consistent w) ∧
      (if t.1 then live1Canon bopP uopP M60 (k + 1) true t.2.1 t.2.2.toFinset
       else liveCanon bopP (fun _ => ∅) M60 (k + 1) t.2.1 t.2.2.toFinset) := by
  have hlive1 := live1Canon_to_live1 h
  have hlive := live1_to_live hlive1
  by_cases hcap : ws.length = k + 3
  · have hmono : liveCanon bopP (fun _ => ∅) M60 (k + 2) prev ws.toFinset :=
      live1Canon_tight_mono h (by rw [List.toFinset_card_of_nodup hn, hcap])
    obtain ⟨p, hp, hnc, hcc, hlc⟩ := stepM_kidsM hn hcons hmono hne
    have h0 := ncuts0_of_liveM (liveCanon_to_live hmono)
    have hokl := okLca_of_live hn hcons hlive hcap
    have hcap_b : Nat.beq ws.length (Nat.succ (Nat.succ (k + 1))) = true := Nat.beq_eq.mpr hcap
    dsimp only [kids1N]
    simp only [len_eq, hcap_b, h0, hokl, Nat.beq_refl, Bool.true_and, ↓reduceIte]
    dsimp only [kidsM] at hp
    simp only [len_eq, h0, hokl] at hp
    split_ifs at hp with hcond
    · exact ⟨(false, p.1, p.2), List.mem_map_of_mem hp, hnc, hcc, hlc⟩
    · simp at hp
  · have hne_cap : Nat.beq ws.length (Nat.succ (Nat.succ (k + 1))) = false :=
      Bool.eq_false_iff.mpr (fun he => hcap (by have := Nat.beq_eq.mp he; omega))
    have hcut1 := ncuts1_of_live hlive
    dsimp only [kids1N]
    simp only [len_eq, hne_cap, Bool.false_eq_true, ↓reduceIte, hcut1, Nat.beq_refl]
    rcases h with h0 | ⟨a, ha, b, hb, hab, z, hz, hout, hord, rest, hs, tail⟩ | ⟨_, a, ha, z, hz, hout, hord, rest, hs, tail⟩
    · exact absurd (singleton_list hn h0) hne
    · have hlive_t := live1_to_live (live1Canon_to_live1 tail)
      have hz_ne : z ≠ 0 ∧ z ≠ M2 := (Finset.mem_filter.mp hz).2
      have hfr : isFresh z ws = true := isFresh_true hz_ne.1 hz_ne.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have htcard := live_card hlive_t
      have hzr : z ∉ rest := fun hm => hout (by rw [hs]; simp [hm])
      rw [Finset.card_insert_of_notMem hzr] at htcard
      have hcons_z : consistent z := consistent_bopP (hcons a (List.mem_toFinset.mp ha)) (hcons b (List.mem_toFinset.mp hb)) hz
      have go : ∀ {a b : ℕ} {l0 l1 post : List ℕ},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          ws.toFinset = insert a (insert b rest) →
          z ∈ bopP a b →
          okOrd2 prev a b z = true →
          ∃ p ∈ outerKids true (k + 2) ws.length prev ws ws [] 0,
            p.2.Nodup ∧ (∀ w ∈ p.2, consistent w) ∧ live1Canon bopP uopP M60 (k + 1) true p.1 p.2.toFinset := by
        intro a b l0 l1 post hws hset hz' hord'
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
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true l1)) (ncuts true post) = ncuts true r := by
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
          · have hfs : r.toFinset = rest := by ext v; simp [henne]; by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
            have hrcard : rest.card = r.length := by rw [← hfs, List.toFinset_card_of_nodup hr_nd]
            exact ⟨r, hr_nd, hfs, Or.inl ⟨rfl, by omega⟩⟩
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
        have hcanon_c : live1Canon bopP uopP M60 (k + 1) true z c.toFinset := hfc ▸ tail
        have hlive_c : live bopP uopP M60 (k + 1) c.toFinset := live1_to_live (live1Canon_to_live1 hcanon_c)
        have hcut : ncuts true c = M60 := ncuts1_of_live hlive_c
        have hmem_chk : ∀ chkT chkS : Bool,
            (chkT = true → c.length = k + 2) → (chkS = true → c.length = k + 1) →
            (z, c) ∈ keepChkP z chkT chkS c := by
          intro chkT chkS hT hS; unfold keepChkP keepChk; cases chkT
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases chkS
            · simp
            · have hd := disjPair_of_live hnc hlive_c (hS rfl); simp [hd]
          · have h0 := ncuts0_of_live hnc hlive_c (Or.inr (hT rfl)); simp [h0]
        have hbin : (z, c) ∈ kidsBOne true (k + 2) ws.length prev ws a b (nsep true a) (nsep true b) (ncuts true r) r z := by
          unfold kidsBOne
          simp only [hord', hfr, Bool.true_and, ↓reduceIte, List.mem_append]
          rcases hform with ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩ | ⟨rfl, hle⟩
          · have hq : nsep true z ||| ncuts true r = M60 := by simpa [c, ncuts_ins] using hcut
            left; left; left
            have hcond : (Nat.ble (Nat.sub ws.length 1) (k + 2) && Nat.beq (Nat.lor (nsep true z) (ncuts true r)) M60) = true := by
              simp [Nat.ble_eq, hle, hq]
            simp only [hcond, ↓reduceIte]
            exact hmem_chk false (Nat.beq ws.length (k + 2)) (by simp) (fun h => by
              have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          · have hq : (nsep true z ||| ncuts true r) ||| nsep true a = M60 := by
              have hc' : nsep true z ||| (nsep true a ||| ncuts true r) = M60 := by simpa [c, ncuts_ins] using hcut
              rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
              simp only [Nat.testBit_lor]; cases (nsep true z).testBit i <;> cases (ncuts true r).testBit i <;> cases (nsep true a).testBit i <;> rfl
            left; left; right
            have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep true z) (ncuts true r)) (nsep true a)) M60) = true := by
              simp [Nat.ble_eq, hle, hq]
            simp only [hcond, ↓reduceIte]
            exact hmem_chk (Nat.beq ws.length (k + 2)) (Nat.beq (Nat.succ ws.length) (k + 2))
              (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
              (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          · have hq : (nsep true z ||| ncuts true r) ||| nsep true b = M60 := by
              have hc' : nsep true z ||| (nsep true b ||| ncuts true r) = M60 := by simpa [c, ncuts_ins] using hcut
              rw [← hc']; apply Nat.eq_of_testBit_eq; intro i
              simp only [Nat.testBit_lor]; cases (nsep true z).testBit i <;> cases (ncuts true r).testBit i <;> cases (nsep true b).testBit i <;> rfl
            left; right
            have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (Nat.lor (nsep true z) (ncuts true r)) (nsep true b)) M60) = true := by
              simp [Nat.ble_eq, hle, hq]
            simp only [hcond, ↓reduceIte]
            exact hmem_chk (Nat.beq ws.length (k + 2)) (Nat.beq (Nat.succ ws.length) (k + 2))
              (fun h => by have heq : ws.length = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
              (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
          · right
            have hcond : Nat.ble (Nat.succ ws.length) (k + 2) = true := Nat.ble_eq.mpr hle
            simp only [hcond, ↓reduceIte]
            exact hmem_chk (Nat.beq (Nat.succ ws.length) (k + 2)) (Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 2))
              (fun h => by have heq : ws.length + 1 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
              (fun h => by have heq : ws.length + 2 = k + 2 := Nat.beq_eq.mp h; simp [c, ins_length]; omega)
        have hmem : (z, c) ∈ outerKids true (k + 2) ws.length prev ws ws [] 0 := by
          have htmp : (z, c) ∈ outerKids true (k + 2) ws.length prev ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_outerKids_app true (k + 2) ws.length prev ws l0 [] 0 a l1 b post (z, c)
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
      obtain ⟨l0, l1, post, hws | hws⟩ := split_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      · obtain ⟨p, hp, hnc, hcc, hlc⟩ := go hws hs hz hord_ab
        exact ⟨(true, p.1, p.2), List.mem_append_left _ (List.mem_map_of_mem hp), hnc, hcc, hlc⟩
      · obtain ⟨p, hp, hnc, hcc, hlc⟩ := go hws (by rw [hs, Finset.insert_comm]) (bopP_comm a b ▸ hz) hord_ba
        exact ⟨(true, p.1, p.2), List.mem_append_left _ (List.mem_map_of_mem hp), hnc, hcc, hlc⟩
    · have hmono_t : liveCanon bopP (fun _ => ∅) M60 (k + 1) z (insert z rest) := live1Canon_false_to_mono tail
      have hlive_t : live bopP (fun _ => ∅) M60 (k + 1) (insert z rest) := liveCanon_to_live hmono_t
      have hnt : NT = true := rfl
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
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by simp [r, ncuts_append]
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
      have hcanon_c : liveCanon bopP (fun _ => ∅) M60 (k + 1) (M2 ^^^ a) c.toFinset := hfc ▸ hmono_t
      have hcut0 : ncuts false c = M60 := ncuts0_of_liveM (hfc ▸ hlive_t)
      have hun : (M2 ^^^ a, c) ∈ kidsU1NOne (k + 2) ws.length prev ws a (ncuts false r) (ncuts false ws) r := by
        unfold kidsU1NOne; rw [nneg, xor_eq]
        simp only [hord_u, hfr, Bool.true_and, ↓reduceIte, List.mem_append]
        rcases hform with rfl | ⟨hkeep, rfl⟩
        · have hq : nsep0 (M2 ^^^ a) ||| ncuts false r = M60 := by simpa [c, ncuts_ins, nsep] using hcut0
          left
          have hcond : (Nat.ble ws.length (k + 2) && Nat.beq (Nat.lor (nsep0 (M2 ^^^ a)) (ncuts false r)) M60) = true := by
            simp [Nat.ble_eq, hws_le, hq]
          simp only [hcond, ↓reduceIte, c, List.mem_singleton]
        · have hq : ncuts false ws ||| nsep0 (M2 ^^^ a) = M60 := by
            rw [ncuts_perm false hperm, ncuts_cons]
            have hc' : nsep0 (M2 ^^^ a) ||| (nsep false a ||| ncuts false r) = M60 := by simpa [c, ncuts_ins, nsep] using hcut0
            rw [← hc', Nat.or_comm]
          right
          have hcond : (Nat.ble (Nat.succ ws.length) (k + 2) && Nat.beq (Nat.lor (ncuts false ws) (nsep0 (M2 ^^^ a))) M60) = true := by
            simp [Nat.ble_eq, hkeep, hq]
          simp only [hcond, ↓reduceIte, c, List.mem_singleton]
      have hmem_un : (M2 ^^^ a, c) ∈ uKids1N (k + 2) ws.length prev (ncuts false ws) ws ws [] 0 := by
        have htmp : (M2 ^^^ a, c) ∈ uKids1N (k + 2) ws.length prev (ncuts false ws) ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_uKids1N_app (k + 2) ws.length prev (ncuts false ws) ws l0 [] 0 a post (M2 ^^^ a, c)
          rw [hbase_cut]; simpa [r] using hun
        rwa [← hws] at htmp
      exact ⟨(false, M2 ^^^ a, c), List.mem_append_right _ (List.mem_map_of_mem hmem_un), hnc, hcons_c, hcanon_c⟩

theorem nopt1N_complete : ∀ k prev (ws : List ℕ), ws.Nodup → (∀ w ∈ ws, consistent w) →
    live1Canon bopP uopP M60 k true prev ws.toFinset → nopt1N k prev ws = true := by
  intro k; induction k with
  | zero => intro _ ws hn _ h; simp [nopt1N, isGoal_eq, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact fun _ ws hn _ h => reach1_complete hn (live1_to_live (live1Canon_to_live1 h))
    | succ k =>
      intro prev ws hn hcons h
      change step1N (k + 1) (noptM (k + 1)) (nopt1N (k + 1)) prev ws = true
      rw [step1N_eq, Bool.or_eq_true]
      by_cases hg : ws = [M60]
      · left; simp [hg]
      · right; rw [List.any_eq_true]
        obtain ⟨t, ht, hnc, hcc, hlc⟩ := step1N_kids1N hn hcons h hg
        refine ⟨t, ht, ?_⟩
        cases hb : t.1
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hlc ⊢
          exact noptM_complete (k + 1) t.2.1 t.2.2 hnc hcc hlc
        · simp only [hb, ↓reduceIte] at hlc ⊢
          exact ih t.2.1 t.2.2 hnc hcc hlc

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

def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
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
  have hget : ∀ r, r < 2 * P → X2P.getD r [] = oneRow (rows2P.getD r ((0 : Fin 6), (0 : Fin 6))) := by
    intro r hr
    have hlt : r < rows2P.length := hrows2P_len.symm ▸ hr
    simp only [X2P, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  refine ⟨fun r1 r2 h1 h2 heq => ?_, fun r1 r2 h1 h2 heq => ?_⟩
  · rw [beh_testBit, beh_testBit, hget r1 (by omega), hget r2 (by omega), heq]
  · rw [beh_testBit, beh_testBit, hget (P + r1) (by omega), hget (P + r2) (by omega), heq]

def matA : Fin 6 → Fin 6 → Bool := fun (i j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)
def INP2P : List ℕ := [0xfc00003f00000fc00003f00000fc00003f00000fc00003f00000fc00003f00000000000000000000000000000000000000000000000000000000000000000,0x1f000007c00001f000007c00001f000007c00001f000007c00001f000007c000000000000000000000000000000000000000000000000000000000003ffffff,0x60000018000006000001800000600000180000060000018000006000001800000000000000000000000000000000003fffffffffffffffffffffffffc000000,0x7800001e000007800001e000007800001e000007800001e000007800001e00000000000000000000003ffffffffffffc00000000000000000000000000000000,0x4410401104100441040110410044104011041004410401104100441040110410ffffffc00000000000000000000000000000000ffffffc0000000000000000000,0x7800001e000007800001e000007800001e000007800001e000007800001e00000000003ffffffffffffc000000000000000000000000000000000000000000000,0x80810420204108081042020410808104202041080810420204108081042020410000000000000ffffffc00000000000000000000000000000000ffffffc000000,0x1092208424882109220842488210922084248821092208424882109220842488200000000000000000000000000000000000000000000000000000000000000000,0x2104410841104210441084110421044108411042104410841104210441084110400000000000000000000000000ffffffc00000000000000000000000000000000,0x422082108820842208210882084220821088208422082108820842208210882080000000000000000000000000000000000000000000003ffffff0000000000000,0x800008200002080000820000208000082000020800008200002080000820000200000003ffffff0000003ffffff0000003ffffff00000000000000000003ffffff,0xf800003e00000f800003e00000f800003e00000f800003e00000f800003e00000ffffffc0000000000000000000000000000000000000000000000000000000000]
def BEH2P_VALS : List ℕ := [0xfc00003f00000fc00003f00000fc00003f00000fc00003f00000fc00003f00000000000000000000000000000000000000000000000000000000000000000,0x1f000007c00001f000007c00001f000007c00001f000007c00001f000007c000000000000000000000000000000000000000000000000000000000003ffffff,0x60000018000006000001800000600000180000060000018000006000001800000000000000000000000000000000003fffffffffffffffffffffffffc000000,0x7800001e000007800001e000007800001e000007800001e000007800001e00000000000000000000003ffffffffffffc00000000000000000000000000000000,0x7800001e000007800001e000007800001e000007800001e000007800001e00000000003ffffffffffffc000000000000000000000000000000000000000000000,0xf800003e00000f800003e00000f800003e00000f800003e00000f800003e00000ffffffc0000000000000000000000000000000000000000000000000000000000,0x80810420204108081042020410808104202041080810420204108081042020410000000000000ffffffc00000000000000000000000000000000ffffffc000000,0x1092208424882109220842488210922084248821092208424882109220842488200000000000000000000000000000000000000000000000000000000000000000,0x2104410841104210441084110421044108411042104410841104210441084110400000000000000000000000000ffffffc00000000000000000000000000000000,0x422082108820842208210882084220821088208422082108820842208210882080000000000000000000000000000000000000000000003ffffff0000000000000,0x4410401104100441040110410044104011041004410401104100441040110410ffffffc00000000000000000000000000000000ffffffc0000000000000000000,0x800008200002080000820000208000082000020800008200002080000820000200000003ffffff0000003ffffff0000003ffffff00000000000000000003ffffff]
def okRoot (l : List ℕ) : Bool :=
  !l.isEmpty && Nat.ble l.length (10 + 1) &&
    Nat.beq (ncuts (!Nat.beq l.length (10 + 1)) l) M60 &&
    (if Nat.beq l.length (10 + 1) then okLca l else true) &&
    (if Nat.beq l.length 10 then disjPair l else true)
set_option maxRecDepth 100000 in
def ROOTS : List (List ℕ) := INP2P.sublists.filter okRoot

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hX2P_len : X2P.length = 2 * P := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hX2P_wlen : ∀ w ∈ X2P, w.length = 12 := by decide +kernel
lemma hINP2P_nd : INP2P.Nodup := by decide +kernel
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hBEH2P_eq : (List.range 12).map (fun i => beh X2P i) = BEH2P_VALS := by decide +kernel
lemma hINP2P_cov_v : BEH2P_VALS.all (fun x => Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by decide +kernel
lemma hINP2P_cov : (List.range 12).all (fun i =>
    let x := beh X2P i
    Nat.beq x 0 || Nat.beq x M2 || INP2P.contains x) = true := by
  rw [List.all_eq_true]; intro i hi
  have hm : beh X2P i ∈ BEH2P_VALS := hBEH2P_eq ▸ List.mem_map.mpr ⟨i, hi, rfl⟩
  exact List.all_eq_true.mp hINP2P_cov_v (beh X2P i) hm
lemma hINP2P_sub_v : INP2P.all (fun w => BEH2P_VALS.contains w) = true := by decide +kernel
lemma hINP2P_cons : ∀ w ∈ INP2P, consistent w := by
  intro w hw
  have hm : w ∈ (List.range 12).map (fun i => beh X2P i) :=
    hBEH2P_eq.symm ▸ List.contains_iff_mem.mp (List.all_eq_true.mp hINP2P_sub_v w hw)
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact beh_X2P_consistent i
set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (rows2P.map (fun p => matA p.1 p.2)) = M60 := by decide +kernel

set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in
lemma roots_ok : ROOTS.all (fun l => !nopt1N 10 0 l) = true := by decide +kernel
lemma roots_no_live : ∀ l ∈ ROOTS, l.Nodup → (∀ w ∈ l, consistent w) → ¬ live1Canon bopP uopP M60 10 true 0 l.toFinset := by
  intro l hl hnd hcons hcanon; have h1 := nopt1N_complete 10 0 l hnd hcons hcanon
  have h2 := List.all_eq_true.mp roots_ok l hl; rw [h1] at h2; exact Bool.noConfusion h2

def notGates (gs : List Gate) : ℕ :=
  (gs.filter fun g => @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not)).length

theorem to_build1P (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g) :
    ∀ (b : Bool), notGates gs ≤ b.toNat →
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = 2 * P →
      (∀ i, inAvail av (beh W i)) → ∀ o, beh (stepAll gs W) o = M60 →
      build1 bopP uopP M60 gs.length b av := by
  induction gs with
  | nil =>
    intro b _ L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 hM60_proper.1
    · exact absurd h1 hM60_proper.2
    · exact hmem
  | cons g gs ih =>
    intro b hnot L W av hl hN hinv o ho
    have hgb := hg g (by simp)
    have hgs : ∀ g' ∈ gs, okGateN g' := fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = 2 * P := by simp [hN]
    rw [List.length_cons]
    by_cases hgn : g.op = GateOp.not
    · have hdec : @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not) = true :=
        @decide_eq_true (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not) hgn
      have hnot' : notGates gs + 1 ≤ b.toNat := by
        unfold notGates at hnot ⊢; rw [List.filter_cons, hdec] at hnot; simpa using hnot
      have hbt : b = true := by
        cases b
        · simp at hnot'
        · rfl
      subst hbt
      have hnot_tl : notGates gs ≤ false.toNat := by
        simp only [Bool.toNat_true, Bool.toNat_false] at hnot' ⊢; omega
      obtain ⟨z, hz, hbz⟩ := gate_stepP hl hN av hinv g hgb
      rcases hz with hin | ⟨a, ha, c, hc, hac, hz⟩ | ⟨a, ha, hz⟩
      · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w g)) i) := by
          intro i; by_cases hi : i = L
          · subst hi; rw [hbz]; exact hin
          · rw [beh_old hl g hi]; exact hinv i
        exact Or.inl (build1_mono_b (ih hgs false hnot_tl (L + 1) _ av hl' hN' hinv' o ho))
      · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
          intro i; by_cases hi : i = L
          · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [beh_old hl g hi]
            rcases hinv i with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, build1_mono_b (ih hgs false hnot_tl (L + 1) _ (insert z av) hl' hN' hinv' o ho)⟩)
      · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w g)) i) := by
          intro i; by_cases hi : i = L
          · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [beh_old hl g hi]
            rcases hinv i with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        exact Or.inr (Or.inr ⟨rfl, a, ha, z, hz, ih hgs false hnot_tl (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hdec : @decide (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not) = false :=
        @decide_eq_false (g.op = GateOp.not) (lineDegreeGateOpDecEq g.op GateOp.not) hgn
      have hnot_tl : notGates gs ≤ b.toNat := by
        unfold notGates at hnot ⊢; rw [List.filter_cons, hdec] at hnot; simpa using hnot

      obtain ⟨op, inputs⟩ := g
      simp only at hgn
      obtain ⟨hop, hlen, _⟩ := hgb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      simp only at hlen
      have hi := beh_lt2P hN
      have hmk : ∀ r, 2 * P ≤ r → M2.testBit r = false := fun r hr => by rw [testBit_M2]; simp; omega
      have hmk' : ∀ r, r < 2 * P → M2.testBit r = true := fun r hr => by rw [testBit_M2]; simp; omega
      have hstep_bi : ∃ z, (inAvail av z ∨ (∃ a ∈ av, ∃ c ∈ av, a ≠ c ∧ z ∈ bopP a c)) ∧
          beh (W.map (fun w => step w ⟨op, inputs⟩)) L = z := by
        match inputs, hlen with
        | [], _ =>
          rcases hop with rfl | rfl | rfl
          · refine ⟨M2, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
            intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
          · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
            intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
          · exact absurd rfl hgn
        | [i], _ =>
          rcases hop with rfl | rfl | rfl
          · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
            intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
          · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
            intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
          · exact absurd rfl hgn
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
                      · exact Or.inr ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩
            · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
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
                      · exact Or.inr ⟨_, him, _, hjm, he, by unfold bopP; exact Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩
            · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
          · exact absurd rfl hgn
        | _ :: _ :: _ :: _, h => simp at h
      obtain ⟨z, hz, hbz⟩ := hstep_bi
      rcases hz with hin | ⟨a, ha, c, hc, hac, hz⟩
      · have hinv' : ∀ i, inAvail av (beh (W.map (fun w => step w ⟨op, inputs⟩)) i) := by
          intro i; by_cases hi : i = L
          · subst hi; rw [hbz]; exact hin
          · rw [beh_old hl ⟨op, inputs⟩ hi]; exact hinv i
        exact Or.inl (ih hgs b hnot_tl (L + 1) _ av hl' hN' hinv' o ho)
      · have hinv' : ∀ i, inAvail (insert z av) (beh (W.map (fun w => step w ⟨op, inputs⟩)) i) := by
          intro i; by_cases hi : i = L
          · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [beh_old hl ⟨op, inputs⟩ hi]
            rcases hinv i with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        exact Or.inr (Or.inl ⟨a, ha, c, hc, hac, z, hz, ih hgs b hnot_tl (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hnot : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 10)
    (hrep : PEqualNP.Represents.Represents matA C) : False := by
  have hinv : ∀ i, inAvail INP2P.toFinset (beh X2P i) := by
    intro i; by_cases h : i < 12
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
  have hb := build1_mono_k (to_build1P C.gates hF true hnot 12 X2P INP2P.toFinset hX2P_wlen hX2P_len hinv C.output hfin) hs
  obtain ⟨S0, hS0, hcanon⟩ := build1_to_live1Canon hb
  let l := INP2P.filter (fun x => decide (x ∈ S0))
  have hl_sub : l ∈ INP2P.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : l.Nodup := hINP2P_nd.filter _
  have hl_cons : ∀ w ∈ l, consistent w := fun w hw => hINP2P_cons w (List.mem_filter.mp hw).1
  have hl_fs : l.toFinset = S0 := by
    ext x; simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (hS0 h), h⟩⟩
  have hcanon' : live1Canon bopP uopP M60 10 true 0 l.toFinset := hl_fs ▸ hcanon
  have hlive' : live bopP uopP M60 10 l.toFinset := live1_to_live (live1Canon_to_live1 hcanon')
  have hcard : l.length ≤ 10 + 1 := by rw [← List.toFinset_card_of_nodup hl_nd]; exact live_card hlive'
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso; have h1 := ncuts1_of_live hlive'; rw [hl, ncuts_nil] at h1; exact hM60_proper.1 h1.symm
    · rfl
  have hok : okRoot l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    refine ⟨⟨⟨hcard, ?_⟩, ?_⟩, ?_⟩
    · cases hlen : Nat.beq l.length (10 + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hlive'
      · simp only [Bool.not_true]; exact ncuts0_of_live hl_nd hlive' (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · exact okLca_of_live hl_nd hl_cons hlive' h
      · rfl
    · split_ifs with h
      · exact disjPair_of_live hl_nd hlive' h
      · rfl
  have hl_root : l ∈ ROOTS := List.mem_filter.mpr ⟨hl_sub, hok⟩
  exact roots_no_live l hl_root hl_nd hl_cons hcanon'

end CircP

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [21, 20]⟩], 22⟩

theorem wit_basis : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem wit_back : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by
  have all : ∀ k : Fin wit.gates.length,
      (PEqualNP.MetaComplexity.NestedCover.gateAt wit k.val).inputs.all
        (fun i => decide (i < 12 + k.val)) = true := by decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (all ⟨j, hj⟩) i hi)

theorem wit_not : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

theorem wit_size : wit.size ≤ 11 := by decide

set_option maxRecDepth 65536 in
theorem wit_rep : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) wit := by
  decide +kernel

theorem no_smaller : ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C →
  11 ≤ C.size := by
  intro C hG _hrb hnot hR
  exact Nat.succ_le_of_lt (Nat.lt_of_not_le fun hs =>
    PEqualNP.Outside.V_meta_124950__k11.refute_core C (fun g hg => ⟨(hG g hg).1, (hG g hg).2, by simp [PEqualNP.Outside.V_meta_124950__k11.NT]⟩) hnot hs hR)

end PEqualNP.Outside.V_meta_124950__k11

theorem PEqualNP.Outside.V_meta_124950__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17743190016 (6 * i.val + j.val)) C →
  11 ≤ C.size) :=
  ⟨⟨PEqualNP.Outside.V_meta_124950__k11.wit, PEqualNP.Outside.V_meta_124950__k11.wit_basis, PEqualNP.Outside.V_meta_124950__k11.wit_back, PEqualNP.Outside.V_meta_124950__k11.wit_not, PEqualNP.Outside.V_meta_124950__k11.wit_size, PEqualNP.Outside.V_meta_124950__k11.wit_rep⟩,
   PEqualNP.Outside.V_meta_124950__k11.no_smaller⟩
