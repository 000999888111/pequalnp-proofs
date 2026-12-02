import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => build k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k nu (insert z av)) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av, ∃ z ∈ uop a, build k nu' (insert z av))

def reachAv : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, 0, av0, av => av ⊆ av0
  | 0, _ + 1, _, _ => False
  | u + 1, nu, av0, av => reachAv u nu av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u nu (insert z av0) av) ∨
      (∃ nu', nu = nu' + 1 ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAv u nu' (insert z av0) av)

def stepOk (isU : Bool) (A : Finset α) (z : α) : Prop :=
  if isU then (∃ a, A = {a} ∧ z ∈ uop a) else (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b)

def liveStep (s : Finset α) (isU : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s' isU, liveStep bop uop s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ liveTrace nu' zs s') else liveTrace nu zs s'

variable {bop uop goal}

theorem build_mono {k n nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : k ≤ n) :
    build bop uop goal n nu av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_mono_u {k nu mu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) (hle : nu ≤ mu) :
    build bop uop goal k mu av := by
  induction k generalizing nu mu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact Or.inr (Or.inr ⟨mu', rfl, a, ha, z, hz, ih tail (by omega)⟩)

theorem build_cap_k {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    build bop uop goal k k av := by
  induction k generalizing nu av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨_, _, a, ha, z, hz, tail⟩
    · exact Or.inl (build_mono_u (ih skip) (Nat.le_succ k))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, build_mono_u (ih tail) (Nat.le_succ k)⟩)
    · exact Or.inr (Or.inr ⟨k, rfl, a, ha, z, hz, ih tail⟩)

theorem build_subset {k nu : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u nu : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u nu av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u nu av0 av2 := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact hsub.trans h
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', hnu, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u nu_u m nu_m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u nu_u av0 av) (hb : build bop uop goal m nu_m av) :
    build bop uop goal (u + m) (nu_u + nu_m) av0 := by
  induction u generalizing nu_u av0 with
  | zero =>
    cases nu_u with
    | zero => simpa using build_subset hb hr
    | succ _ => exact False.elim hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · rw [Nat.succ_add]
      exact Or.inr (Or.inr ⟨nu' + nu_m, rfl, a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av) :
    reachAv bop uop (u + 1) nu av0 av := Or.inl h

theorem reachAv_snoc_bop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) nu av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', hnu, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu', hnu, x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u nu : ℕ} {av0 av : Finset α} (h : reachAv bop uop u nu av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) (nu + 1) av0 (insert z av) := by
  induction u generalizing nu av0 with
  | zero =>
    cases nu with
    | zero => exact Or.inr (Or.inr ⟨0, rfl, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
    | succ _ => exact False.elim h
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨nu', rfl, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨nu' + 1, rfl, x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u nu : ℕ} {av0 s s' : Finset α} {isU : Bool} {z : α}
    (hr : reachAv bop uop u nu av0 s) (hs : liveStep bop uop s isU z s') :
    reachAv bop uop (u + 1) (nu + if isU then 1 else 0) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU
  · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · simp only [stepOk, ↓reduceIte] at hok
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem liveTrace_mono_u {nu mu : ℕ} {zs : List α} {s : Finset α}
    (h : liveTrace bop uop goal nu zs s) (hle : nu ≤ mu) :
    liveTrace bop uop goal mu zs s := by
  induction zs generalizing nu mu s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, hst, htl⟩
    cases isU
    · exact ⟨s', false, hst, ih htl hle⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      obtain ⟨mu', rfl⟩ : ∃ mu', mu = mu' + 1 := ⟨mu - 1, by omega⟩
      exact ⟨s', true, hst, ⟨mu', rfl, ih htl' (by omega)⟩⟩

theorem compress_trace {k nu : ℕ} {av : Finset α} (h : build bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨nu', rfl, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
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
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, false,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTrace_mono_u htr (Nat.le_succ nu')⟩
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
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest, true,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, nu', rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    build bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset (ih htl) hsub⟩)
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      exact Or.inr (Or.inr ⟨nu', rfl, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset (ih htl') hsub⟩)

theorem liveTrace_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht : (insert z rest).card ≤ zs.length + 1 := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨nu', _, htl'⟩; exact ih htl'
    rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, _⟩
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ : ∃ w ∈ insert z rest, D w := by
      cases isU
      · exact ih htl
      · rcases htl with ⟨_, _, htl'⟩; exact ih htl'
    rcases Finset.mem_insert.mp hw with rfl | hw
    · cases isU
      · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
        rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · simp only [stepOk, ↓reduceIte] at hok
        rcases hok with ⟨a, rfl, hz⟩
        exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_zero_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hok with ⟨a, b, _, rfl, hz⟩
        rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · rcases htl with ⟨_, h0, _⟩; simp at h0

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTrace bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, _, rfl, hz⟩
      have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, _⟩
      rcases htl with ⟨_, _, htl'⟩
      have ht := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at ht
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (isU : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s' isU, liveStepPor bop uop ls s isU z s' ∧
      if isU then (∃ nu', nu = nu' + 1 ∧ livePor nu' z zs s') else livePor nu z zs s'

variable {bop uop goal}

theorem livePor_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal nu ls zs s) :
    liveTrace bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', isU, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    cases isU
    · exact ⟨s', false, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    · rcases htl with ⟨nu', rfl, htl'⟩
      exact ⟨s', true, ⟨A, rest, hok, hz, hs, hs'⟩, nu', rfl, ih htl'⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 u1 z1 s1) (h2 : liveStep bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 u2 z2 sm ∧ liveStep bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → ℕ → Finset ℕ → ℕ → Finset ℕ → Prop
  | [], nu0, s0, nu1, s => nu1 = nu0 ∧ s = s0
  | z :: zs, nu0, s0, nu2, s2 => ∃ sm isU nu1, liveStep bop uop s0 isU z sm ∧
      (if isU then nu0 = nu1 + 1 else nu1 = nu0) ∧ traceReach bop uop zs nu1 sm nu2 s2

lemma traceReach_append {p q : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : traceReach bop uop q nu1 s1 nu2 s2) :
    traceReach bop uop (p ++ q) nu0 s0 nu2 s2 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    exact ⟨sm, isU, nu', hs, hnu, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {nu0 nu1 nu2 : ℕ} {s0 s1 s2 : Finset ℕ} {isU : Bool} {z : ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveStep bop uop s1 isU z s2)
    (hnu : if isU then nu1 = nu2 + 1 else nu2 = nu1) :
    traceReach bop uop (p ++ [z]) nu0 s0 nu2 s2 :=
  traceReach_append h1 ⟨s2, isU, nu2, h2, hnu, rfl, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {nu0 nu1 : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p nu0 s0 nu1 s1) (h2 : liveTrace bop uop goal nu1 q s1) :
    liveTrace bop uop goal nu0 (p ++ q) s0 := by
  induction p generalizing nu0 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, isU, nu', hs, hnu, htr⟩
    cases isU
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu; subst hnu
      exact ⟨sm, false, hs, ih htr⟩
    · simp only [↓reduceIte] at hnu
      exact ⟨sm, true, hs, nu', hnu, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {nu0 nu1 : ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p nu0 s0 nu1 s) :
    ∃ nu_u : ℕ, nu_u + nu1 = nu0 ∧ reachAv bop uop p.length nu_u av0 s := by
  have h0 : reachAv bop uop 0 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u nu_u nua : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u nu_u av0 s1 → traceReach bop uop p nua s1 nu1 s2 →
      ∃ nu_v : ℕ, nu_v + nu1 = nu_u + nua ∧ reachAv bop uop (u + p.length) nu_v av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u nu_u nua s1 s2 hr ⟨rfl, rfl⟩
      exact ⟨nu_u, rfl, by simpa using hr⟩
    | cons z p ih =>
      intro u nu_u nua s1 s2 hr ⟨sm, isU, nub, hst, hnu, htr⟩
      have hr' := liveStep_reachAv hr hst
      obtain ⟨nu_v, heq, hres⟩ := ih (u + 1) (nu_u + if isU then 1 else 0) nub sm s2 hr' htr
      refine ⟨nu_v, ?_, by simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres⟩
      cases isU <;> simp at hnu heq ⊢ <;> omega
  obtain ⟨nu_u, heq, hres⟩ := go p 0 0 nu0 s0 s h0 h
  exact ⟨nu_u, by omega, by simpa using hres⟩

lemma suffix_por_of_min {t nu0 : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu0 zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal nu0 ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (nu : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx nu0 s0 nu s →
      liveTrace bop uop goal nu sfx s →
      livePor bop uop goal nu (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx nu s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx nu s heq_full hlen hreach htr
    rcases htr with ⟨s_next, u2, hst2, htl⟩
    obtain ⟨nu_tl, hnu2, htr_tl⟩ : ∃ nu_tl : ℕ, (if u2 then nu = nu_tl + 1 else nu_tl = nu) ∧ liveTrace bop uop goal nu_tl sfx s_next := by
      cases u2
      · exact ⟨nu, rfl, htl⟩
      · rcases htl with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ nu_p s_prev u1, traceReach bop uop prev_rev.reverse nu0 s0 nu_p s_prev ∧
            liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
          rw [hp] at hreach
          have go : ∀ L (nu_cur : ℕ) (s_cur : Finset ℕ),
              traceReach bop uop (L ++ [z1]) nu_cur s_cur nu s →
              ∃ nu_p s_prev u1, traceReach bop uop L nu_cur s_cur nu_p s_prev ∧
                liveStep bop uop s_prev u1 z1 s ∧ (if u1 then nu_p = nu + 1 else nu = nu_p) := by
            intro L; induction L with
            | nil =>
              intro nu_cur s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, u1, nu1, hs1, hnu1, hsm⟩
              rcases hsm with ⟨rfl, rfl⟩
              exact ⟨nu_cur, s_cur, u1, ⟨rfl, rfl⟩, hs1, by cases u1 <;> simp at hnu1 ⊢ <;> omega⟩
            | cons u us ihp =>
              intro nu_cur s_cur hr
              rcases hr with ⟨sm, uu, nuu, hsu, hnuu, htr_u⟩
              obtain ⟨nu_p, s_prev, u1, htr_p, hst1, hnu1⟩ := ihp nuu sm htr_u
              exact ⟨nu_p, s_prev, u1, ⟨sm, uu, nuu, hsu, hnuu, htr_p⟩, hst1, hnu1⟩
          exact go prev_rev.reverse nu0 s0 hreach
        obtain ⟨nu_p, s_prev, u1, hr_prev, hst1, hnu1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · obtain ⟨nu_u, hnu_u, hr_av0⟩ := traceReach_reachAv hs0 hr_prev
          have hr_av := reachAv_subset_right hr_av0 hs'sub
          have htr_short : liveTrace bop uop goal nu_p (z1 :: sfx) s' := by
            cases u1
            · rw [← hnu1]; refine ⟨s_next, false, hst_short, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
            · refine ⟨s_next, true, hst_short, nu, hnu1, liveTrace_mono_u htr_tl (by cases u2 <;> simp at hnu2 <;> omega)⟩
          have hb_tl : build bop uop goal (1 + sfx.length) nu_p s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu0 av0 := by
            simpa [hnu_u] using reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have hnu_swap : ∃ nu_m, (if u2 then nu_p = nu_m + 1 else nu_m = nu_p) ∧ (if u1 then nu_m = nu_tl + 1 else nu_tl = nu_m) := by
            cases u1 <;> cases u2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu1 hnu2 ⊢
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl, by omega, rfl⟩
            · exact ⟨nu_p, rfl, by omega⟩
            · exact ⟨nu_tl + 1, by omega, rfl⟩
          obtain ⟨nu_m, hnu_a, hnu_b⟩ := hnu_swap
          have htr_sub : liveTrace bop uop goal nu_p (z2 :: z1 :: sfx) s_prev := by
            cases u2 <;> cases u1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnu_a hnu_b ⊢
            · exact ⟨sm, false, hst_a, s_next, false, hst_b, hnu_a ▸ hnu_b ▸ htr_tl⟩
            · exact ⟨sm, false, hst_a, s_next, true, hst_b, nu_tl, hnu_a ▸ hnu_b, htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, false, hst_b, hnu_b ▸ htr_tl⟩
            · exact ⟨sm, true, hst_a, nu_m, hnu_a, s_next, true, hst_b, nu_tl, hnu_b, htr_tl⟩
          have htr_ys : liveTrace bop uop goal nu0 ys s0 :=
            traceReach_to_liveTrace hr_prev htr_sub
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) nu0 s0 nu_tl s_next :=
      traceReach_snoc hreach hst2 (by cases u2 <;> simp at hnu2 ⊢ <;> omega)
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) nu_tl s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnu2; subst hnu2
      exact ⟨s_next, false, hpor2, htl_por⟩
    · simp only [↓reduceIte] at hnu2
      exact ⟨s_next, true, hpor2, nu_tl, hnu2, htl_por⟩

theorem exists_min_por {k nu : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] nu s rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m nu_m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧ nu_m ≤ nu ∧
        build (bopM M') (uopM M') (target &&& M') m nu_m av := by
  intro nu zs; induction zs generalizing nu with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, 0, by simp [hfc], Nat.zero_le _, ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', num', ?_, hnum', hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, hnum', hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, num', by simp only [List.length_cons]; omega, hnum',
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, htl'⟩
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
        exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) av htl' hinv'
          exact ⟨m', num', by simp only [List.length_cons]; omega, Nat.le_trans hnum' (Nat.le_succ _), hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', num', hm', hnum', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl' hinv'
          exact ⟨m' + 1, num' + 1, by simp only [List.length_cons]; omega, Nat.succ_le_succ hnum',
            Or.inr (Or.inr ⟨num', rfl, a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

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

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (allowU : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (allowU : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) allowU))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target))))))
               allowU)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz nextB ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz nextU ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def stepF0 (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz nextB ws ws [] 0)
          (Nat.beq (ncuts false ws) m60))


namespace ReadOnce605
structure Witness where
  a : Nat
  b : Nat
  p : Nat
  n : Nat
  m1 : Nat
  q1 : Nat
  m2 : Nat
  q2 : Nat

def onlyWire (ws : List W) (a p n : Nat) : Bool :=
  ws.all fun w => Nat.beq w.tt a || !(w.tt.testBit p && !w.tt.testBit n)

def validate (t : Nat) (ws : List W) (w : Witness) : Bool :=
  !(Nat.beq w.a w.b) && t.testBit w.p && !t.testBit w.n &&
  !t.testBit w.m1 && t.testBit w.q1 && !t.testBit w.m2 && t.testBit w.q2 &&
  onlyWire ws w.a w.p w.m1 && onlyWire ws w.a w.q1 w.n &&
  onlyWire ws w.b w.p w.m2 && onlyWire ws w.b w.q2 w.n

structure Layout where
  width : Nat
  low : Nat
  high : Nat
  col : Nat
  rowLut : Nat
  colLut : Nat
  height : Nat

def atlas (m : Nat) : Layout := if Nat.beq m 11451115 then ⟨6,0x3f,0x820820820820820,0x41041041041041,0x5d344d30b183040,0x5523c91c5,10⟩ else if Nat.beq m 784001966 then ⟨9,0x1ff,0x4020100804020100804020100,0x40201008040201008040201,0x1b6974d138d2c80c1,0x1d65550f247142,11⟩ else if Nat.beq m 50175937454 then ⟨12,0xfff,0x800800800800800800800800,0x1001001001001001001001,0x6da5d32c80c1,0x8e181f759554247142,8⟩ else if Nat.beq m 50176125824 then ⟨11,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1b6974d138d2c8,0x238607dd65550f247,9⟩ else if Nat.beq m 46182349547 then ⟨10,0x3ff,0x8020080200802008020080200,0x40100401004010040100401,0x5d344d30b183040,0x8e17de5523c91c5,10⟩ else if Nat.beq m 51254397935 then ⟨11,0x7ff,0x4008010020040080100200400,0x10020040080100200400801,0x1b6982c8183040,0x238607de759247142,9⟩ else if Nat.beq m 65447120700 then ⟨15,0x7fff,0x4000800100020004000800100020004000,0x1000200040008001000200040008001,0x1b69745038b203,0x238a181d7165543ca245102,9⟩ else if Nat.beq m 67628691328 then ⟨15,0x7fff,0x20004000800100020004000800100020004000,0x8001000200040008001000200040008001,0x6da5d345038d2c8,0x238a181f75c6565543ca247,10⟩ else if Nat.beq m 67628687422 then ⟨15,0x7fff,0x20004000800100020004000800100020004000,0x8001000200040008001000200040008001,0x6da5d345038d0c1,0x238a181f75c6565543c5102,10⟩ else if Nat.beq m 67628691390 then ⟨18,0x3ffff,0x800020000800020000800020000800020000800020000800020000,0x40001000040001000040001000040001000040001000040001,0x6da5d345038d2c80c1,0x8e28607dd71959550f2891c5102,12⟩ else ⟨0,0,0,0,0,0,0⟩

structure Mark where
  tt : Nat
  mask : Nat
  rows : Nat
  cols : Nat

def rowCol (c : Layout) (q : Nat) : Nat :=
  stT (Nat.lor q (q >>> c.width)) fun a =>
  stT (Nat.lor a (a >>> (2*c.width))) fun b =>
  stT (Nat.lor b (b >>> (4*c.width))) fun d =>
  Nat.land (if Nat.ble c.height 8 then d else Nat.lor d (d >>> (8*c.width))) c.low

def cellAt (lut i : Nat) : Nat := (lut >>> (6*i)) &&& 63

def witnessBetween (c : Layout) (a b : Mark) : Option Witness :=
  stT (Nat.land a.rows b.rows) fun r =>
  if r == 0 then none else
    stT (Nat.land a.cols b.cols) fun col =>
    if col == 0 then none else
      stT (r.log2 / c.width) fun i =>
      stT col.log2 fun j =>
      stT (c.col <<< j) fun lone =>
      let cm := c.low
      let fromP := fun m => cellAt c.colLut (((m >>> (i*c.width)) &&& cm).log2)
      let fromN := fun m => cellAt c.rowLut (((m &&& lone).log2) / c.width)
      some ⟨a.tt,b.tt,cellAt c.rowLut i,cellAt c.colLut j,fromP a.mask,fromN a.mask,fromP b.mask,fromN b.mask⟩

def clashes (c : Layout) (a : Mark) : List Mark → Option Witness
  | [] => none
  | b::rest => match witnessBetween c a b with
    | some v => some v
    | none => clashes c a rest

def scan (c : Layout) (once : Nat) : List W → List Mark → Option Witness
  | [], _ => none
  | w::ws, seen =>
    stT (Nat.land w.s0 once) fun v =>
    if v == 0 then scan c once ws seen else
      let low := c.high-c.col
      stT (Nat.land c.high (Nat.lor v (Nat.add (Nat.land v low) low))) fun rows =>
      stT (rowCol c v) fun cs =>
      let a : Mark := ⟨w.tt,v,rows,cs⟩
      match clashes c a seen with
      | some hit => some hit
      | none => scan c once ws (a::seen)

def singles (ws : List W) : Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun a both => Nat.xor a both)
    (fun w _ k a both => stT (Nat.lor a w.s0) fun u => stT (Nat.lor both (Nat.land a w.s0)) fun d => k u d) ws

def hint (m : Nat) (ws : List W) : Option Witness :=
  let c := atlas m
  if c.width == 0 then none else stT (singles ws 0 0) fun one => scan c one ws []

def block (m t k : Nat) (ws : List W) : Bool :=
  Nat.ble 5 k && Nat.beq (lenW ws) (Nat.succ k) &&
    (match hint m ws with | none => false | some v => validate t ws v)


end ReadOnce605
def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
        (fun nu _ _ ws => reach1W (!Nat.beq nu 0) target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List W → Bool)
            (fun nu _ _ ws => reach2W (!Nat.beq nu 0) cell target ngoal ws)
            (fun k2 _ nu ls pz ws =>
              if ReadOnce605.block cell target (k2 + 3) ws then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if ReadOnce605.block cell target (k + 3) ws then false else
      Bool.rec (motive := fun _ => Bool)
        (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) ls pz ws)
        (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) ls pz ws)
        (Nat.beq nu 0)) := rfl

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsLB (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsLU (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then []
  else kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

def kidsL0 (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq (ncuts false st0.ws) m60 then
    kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
  else []

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB nextU : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk nextB nextU st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsLB cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws) ||
        (kidsLU cell m60 guard nk st0).any (fun s => nextU s.ls s.pz s.ws)) := by
  unfold stepF kidsLB kidsLU
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq, Bool.or_assoc]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem stepF0_eq (cell target m60 guard : ℕ) (nk : ℕ) (nextB : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF0 cell target m60 guard nk nextB st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL0 cell m60 guard nk st0).any (fun s => nextB s.ls s.pz s.ws)) := by
  unfold stepF0 kidsL0
  simp only [st_eq, orB_eq, brec, bOuter_eq]
  congr 1
  cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k nu : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (hB : ((L.flatMap (if Nat.beq nu 0 then kidsL0 cell m60 guard (k + 2) else kidsLB cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) nu s.ls s.pz s.ws)) = true)
    (hU : (if Nat.beq nu 0 then true else (L.flatMap (kidsLU cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) s.ls s.pz s.ws)) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) nu s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [quad_step]
  by_cases hcut : ReadOnce605.block cell target (k + 3) s.ws = true
  · simp [hcut]
  rw [if_neg hcut]
  cases hnu : Nat.beq nu 0
  · simp only [Bool.not_eq_true']
    rw [stepF_eq, hng, Bool.false_or]
    cases hb : (kidsLB cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) nu c.ls c.pz c.ws)
    · cases hu : (kidsLU cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws)
      · rfl
      · exfalso
        obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hu
        simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hU
        have hm : c ∈ L.flatMap (kidsLU cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
        have hce := List.all_eq_true.mp hU c hm
        change (!noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1) c.ls c.pz c.ws) = true at hce
        rw [show Nat.sub nu 1 = nu - 1 from rfl] at hnc hce
        simp [hnc] at hce
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp hb
      simp only [hnu, Bool.false_eq_true, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsLB cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      simp [hnc] at this
  · simp only [Bool.not_eq_true']
    rw [stepF0_eq, hng, Bool.false_or]
    cases h : (kidsL0 cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) 0 c.ls c.pz c.ws)
    · rfl
    · exfalso
      obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
      simp only [hnu, ↓reduceIte] at hB
      have hm : c ∈ L.flatMap (kidsL0 cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
      have := List.all_eq_true.mp hB c hm
      have hnu0 : nu = 0 := Nat.beq_eq.mp hnu
      simp [hnu0, hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live_zero {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_zero_separates (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ {nu : ℕ} (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro nu zs; induction zs generalizing nu with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', _, htl'⟩
      have htcard := liveTrace_card htl'; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl' ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W (!Nat.beq nu 0) target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', isU, ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have htl' : insert z rest = {target} := by
      cases isU
      · exact htl
      · rcases htl with ⟨_, _, htl'⟩; exact htl'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl'
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl')
    subst hzg
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a, rfl, hz⟩
      rcases htl with ⟨nu', rfl, _⟩
      have hnu_pos : Nat.beq (nu' + 1) 0 = false := rfl
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hnu_pos, hx, hae]

lemma reach2W_complete {M target : ℕ} {nu : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W (!Nat.beq nu 0) M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, u1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, htl1⟩
      obtain ⟨nu1, hnu1, s2, u2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl2⟩ :
          ∃ nu1, (if u1 then nu = nu1 + 1 else nu1 = nu) ∧
            ∃ s2 u2, liveStep (bopM M) (uopM M) (insert z1 rest1) u2 z2 s2 ∧
              (if u2 then ∃ nu2, nu1 = nu2 + 1 ∧ s2 = {target} else s2 = {target}) := by
        cases u1
        · rcases htl1 with ⟨s2, u2, hs2, htl2⟩
          cases u2
          · exact ⟨nu, rfl, s2, false, hs2, htl2⟩
          · rcases htl2 with ⟨nu2, rfl, htl2'⟩; exact ⟨nu2 + 1, rfl, s2, true, hs2, nu2, rfl, htl2'⟩
        · rcases htl1 with ⟨nu1, rfl, s2, u2, hs2, htl2⟩
          exact ⟨nu1, rfl, s2, u2, hs2, htl2⟩
      have htl : insert z2 rest2 = {target} := by
        cases u2
        · exact htl2
        · rcases htl2 with ⟨_, _, htl'⟩; exact htl'
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            rcases htl2 with ⟨nu2, hnu2, _⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu2, hnu1.symm.trans hnu2⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, hz1⟩
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu1, hnu1⟩
            have hnu_pos : Nat.beq (nup + 1) 0 = false := rfl
            rw [hnu_pos]
            simp only [Bool.not_false, Bool.or_eq_true, Nat.beq_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · simp only [stepOk, ↓reduceIte] at hok2
            rcases hok2 with ⟨u, rfl, _⟩
            exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · simp only [stepOk, ↓reduceIte] at hok1
          rcases hok1 with ⟨a, rfl, _⟩
          exfalso
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · simp only [stepOk, ↓reduceIte] at hok2
              rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (nuL nu k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u nu_u : ℕ, ∃ av : Finset ℕ,
      nu_u + nu ≤ nuL ∧
      reachAv (bopM M_l) (uopM M_l) u nu_u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, num, hm_le, hnum_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := build_mono_u (reachAv_build hr_av hb_m) (by omega : nu_u + num ≤ nuL)
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL nu k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes nuL nu (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, nu_u, av, hnu_le, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, nu_u, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hnu_le, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, nu_u, av, hnu_le, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {nuL nu k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes nuL (nu + 1) (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes nuL nu k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' nu_u' : ℕ, ∃ av' : Finset ℕ,
        nu_u' + nu ≤ nuL ∧
        reachAv (bopM M_l) (uopM M_l) u' nu_u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, nu_u, av, hnu_le, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, nu_u, av, by omega, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, nu_u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, nu_u, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', nu_u', av', hnu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', nu_u', av', hnu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', nu_u', av', hnu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nuL : ℕ}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1))
    {nu k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes nuL nu (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ isU : Bool, ∃ nu' : ℕ, ∃ c ∈
      (if Nat.beq nu 0 then kidsL0 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else if isU then kidsLU M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩
       else kidsLB M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩),
      (if isU then nu = nu' + 1 else nu' = nu) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes nuL nu' (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target nu' c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', isU, ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    obtain ⟨nu', hnu_eq, htl_por'⟩ : ∃ nu', (if isU then nu = nu' + 1 else nu' = nu) ∧
        livePor (bopM M) (uopM M) target nu' z zs' (insert z rest) := by
      cases isU
      · exact ⟨nu, rfl, htl_por⟩
      · rcases htl_por with ⟨nu', rfl, htl'⟩; exact ⟨nu', rfl, htl'⟩
    have htl_tr := livePor_to_trace htl_por'
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hnu_eq
      subst nu'
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes nuL nu (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target nu c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes nuL nu (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por'⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      cases hnu0 : Nat.beq nu 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold kidsLB; simp only [lenW_eq]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · exfalso
          have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
            exact ⟨false, nu, c, hc, rfl, rest_ex⟩
      · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
        unfold kidsL0; simp only [lenW_eq]
        have hcut_w : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_live_zero hp hwf (hnu0' ▸ htr))
        simp only [hcut_w, ↓reduceIte]
        have hcut_c : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun _ _ hwfc hfc =>
          ncuts0_of_live_zero hp hwfc (hnu0' ▸ (hfc ▸ htl_tr))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_c
          exact ⟨false, nu, c, hc, rfl, rest_ex⟩
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a_tt, rfl, hz⟩
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm (by simp only [↓reduceIte] at hnu_eq; subst hnu_eq; exact hinv) hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      have hnu_pos : Nat.beq nu 0 = false := by
        obtain ⟨nup, rfl⟩ : ∃ nup, nu = nup + 1 := ⟨nu', by simp at hnu_eq; exact hnu_eq⟩
        rfl
      have hmem_lu : ⟨z, cpz, cws⟩ ∈ kidsLU M m60 gd (k + 2) ⟨ls, pz, ws⟩ := by
        unfold kidsLU; simp only [lenW_eq]
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]; exact hmem_un
      simp only [hnu_pos, Bool.false_eq_true, ↓reduceIte]
      exact ⟨true, nu', ⟨z, cpz, cws⟩, hmem_lu, by simp at hnu_eq; exact hnu_eq, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por'⟩


namespace ReadOnce605
abbrev Pos (t : Nat) := {p : Nat // t.testBit p = true}
abbrev Neg (t : Nat) := {n : Nat // t.testBit n = false}
structure Coloring (t : Nat) (s : Finset Nat) where
  f : Pos t → Neg t → Nat
  inside : ∀ p n, f p n ∈ s
  pos : ∀ p n, (f p n).testBit p.val = true
  neg : ∀ p n, (f p n).testBit n.val = false
  rect : ∀ p n q m, f p n = f q m → f p m = f p n

theorem splitColor {s : Finset Nat} {t a b z : Nat} {rest : Finset Nat}
    (hs : s = insert a (insert b rest)) (ha : a ∉ rest) (hb : b ∉ rest)
    (c : Coloring t (insert z rest))
    (κ : Pos t → Neg t → Nat) (choice : ∀ p n, κ p n = a ∨ κ p n = b)
    (rectangle : ∀ p n q m, κ p n = κ q m → κ p m = κ p n)
    (bits : ∀ p n, c.f p n = z → (κ p n).testBit p.val = true ∧ (κ p n).testBit n.val = false) :
    Nonempty (Coloring t s) := by
  let g (p : Pos t) (n : Neg t) := if c.f p n = z then κ p n else c.f p n
  have hg (p : Pos t) (n : Neg t) (hz : c.f p n ≠ z) : c.f p n ∈ rest :=
    (Finset.mem_insert.mp (c.inside p n)).resolve_left hz
  have hnot (p : Pos t) (n : Neg t) : κ p n ∉ rest := by
    rcases choice p n with h | h <;> simpa only [h] using (by first | exact ha | exact hb)
  refine ⟨⟨g, ?_, ?_, ?_, ?_⟩⟩
  · intro p n; rw [hs]; dsimp [g]; split_ifs with h
    · rcases choice p n with v | v <;> simp [v]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hg p n h))
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).1
    · exact c.pos p n
  · intro p n; dsimp [g]; split_ifs with h
    · exact (bits p n h).2
    · exact c.neg p n
  · intro p n q m eq
    by_cases u : c.f p n = z <;> by_cases v : c.f q m = z
    · have same := c.rect p n q m (u.trans v.symm)
      simpa only [g, u, same, ite_true] using rectangle p n q m (by simpa only [g,u,v,ite_true] using eq)
    · have h : κ p n = c.f q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot p n (h ▸ hg q m v))
    · have h : c.f p n = κ q m := by simpa only [g,u,v,ite_true,ite_false] using eq
      exact False.elim (hnot q m (h ▸ hg p n u))
    · have h : c.f p n = c.f q m := by simpa only [g,u,v,ite_false] using eq
      have cross := c.rect p n q m h
      simp only [g, cross, u, ite_false]

theorem tightColor {M t nu : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTrace (bopM M) (uopM M) t nu zs s) (hc : s.card = zs.length+1) :
    Nonempty (Coloring t s) := by
  induction zs generalizing nu s with
  | nil =>
    change s = {t} at h
    exact ⟨⟨fun _ _ => t, fun _ _ => by simp [h], fun p _ => p.property, fun _ n => n.property, fun _ _ _ _ _ => rfl⟩⟩
  | cons z zs ih =>
    rcases h with ⟨_, isU, ⟨A, rest, hok, hout, hs, rfl⟩, tail⟩
    have hz : z ∉ rest := fun h => hout (hs ▸ Finset.mem_union_right _ h)
    have hu := Finset.card_union_le A rest
    cases isU
    · simp only [stepOk, Bool.false_eq_true, ↓reduceIte] at hok
      rcases hok with ⟨a,b,hab,rfl,op⟩
      have ht := liveTrace_card tail; rw [Finset.card_insert_of_notMem hz] at ht
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      have hup := Finset.card_insert_le a ({b} : Finset Nat)
      simp only [Finset.card_singleton] at hup
      have hc' : (insert z rest).card = zs.length+1 := by
        rw [Finset.card_insert_of_notMem hz]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      have hsize : s.card = rest.card+2 := by rw [Finset.card_insert_of_notMem hz] at hc'; simp only [List.length_cons] at hc; omega
      have ha : a ∉ rest := by
        intro hh; have h : a ∈ insert b rest := Finset.mem_insert_of_mem hh
        rw [hs',Finset.insert_eq_of_mem h] at hsize
        have := Finset.card_insert_le b rest; omega
      have hb : b ∉ rest := by
        intro hh; rw [hs',Finset.insert_eq_of_mem hh] at hsize
        have := Finset.card_insert_le a rest; omega
      obtain ⟨c⟩ := ih tail hc'
      have hop := (Finset.mem_filter.mp op).1
      rcases Finset.mem_insert.mp hop with e | e
      · subst z
        apply splitColor hs' ha hb c (fun _ n => if a.testBit n.val then b else a)
        · intro p n; cases a.testBit n.val <;> simp
        · intro p n q m e; exact e.symm
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_and] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
      · have ee := Finset.mem_singleton.mp e; subst z
        apply splitColor hs' ha hb c (fun p _ => if a.testBit p.val then a else b)
        · intro p n; cases a.testBit p.val <;> simp
        · intro p n q m e; rfl
        · intro p n e
          have hp := c.pos p n; have hn := c.neg p n
          rw [e,Nat.testBit_or] at hp hn
          cases ap : a.testBit p.val <;> cases an : a.testBit n.val <;> simp_all
    · simp only [stepOk, ↓reduceIte] at hok
      rcases hok with ⟨a,rfl,_⟩
      rcases tail with ⟨_,_,tail'⟩
      have ht := liveTrace_card tail'; rw [Finset.card_insert_of_notMem hz] at ht
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
theorem noWitness {t : Nat} {ws : List W} {v : Witness} (h : validate t ws v = true)
    (c : Coloring t (ws.map W.tt).toFinset) : False := by
  simp only [validate, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hab,hp⟩,hn⟩,hm1⟩,hq1⟩,hm2⟩,hq2⟩,u1⟩,u2⟩,v1⟩,v2⟩ := h
  have owner {a : Nat} (p : Pos t) (n : Neg t) (one : onlyWire ws a p.val n.val = true) : c.f p n = a := by
    obtain ⟨w,hw,hh⟩ := List.mem_map.mp (List.mem_toFinset.mp (c.inside p n))
    have hv := List.all_eq_true.mp one w hw
    rw [hh] at hv
    simpa only [c.pos, c.neg, Bool.not_false, Bool.true_and, Bool.not_true, Bool.or_false, Nat.beq_eq] using hv
  let p : Pos t := ⟨v.p,hp⟩
  let n : Neg t := ⟨v.n,hn⟩
  let m1 : Neg t := ⟨v.m1,hm1⟩
  let q1 : Pos t := ⟨v.q1,hq1⟩
  let m2 : Neg t := ⟨v.m2,hm2⟩
  let q2 : Pos t := ⟨v.q2,hq2⟩
  have A := (c.rect p m1 q1 n ((owner p m1 u1).trans (owner q1 n u2).symm)).trans (owner p m1 u1)
  have B := (c.rect p m2 q2 n ((owner p m2 v1).trans (owner q2 n v2).symm)).trans (owner p m2 v1)
  have ne : v.a ≠ v.b := by intro e; simp [e] at hab
  exact ne (A.symm.trans B)


theorem block_sound {M t k nu ls : Nat} {ws : List W} {zs : List Nat}
    (hn : (ws.map W.tt).Nodup) (hl : zs.length ≤ k)
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ block M t k ws = true := by
  intro h
  simp only [block,Bool.and_eq_true] at h
  obtain ⟨⟨_,hsize⟩,hbad⟩ := h
  have hcard : (ws.map W.tt).toFinset.card = k+1 := by
    rw [List.toFinset_card_of_nodup hn,List.length_map]
    simpa only [lenW_eq,Nat.beq_eq] using hsize
  have trace := livePor_to_trace tr
  have hc := liveTrace_card trace
  have hlen : (ws.map W.tt).toFinset.card = zs.length+1 := by omega
  obtain ⟨c⟩ := tightColor trace hlen
  cases e : hint M ws with
  | none => simp [e] at hbad
  | some v => exact noWitness (by simpa [e] using hbad) c

end ReadOnce605

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {nuL : ℕ}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nuL (avM_fn p.1)) :
    ∀ (k nu ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes nuL nu k pz ws →
      livePor (bopM M) (uopM M) target nu ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nu ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nu ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nu ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nu ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro nu ls pz zs ws hnd hwf hinv hpor hle
        rw [quad_step, if_neg (ReadOnce605.block_sound hnd hle hpor)]
        change Bool.rec (motive := fun _ => Bool)
          (stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ls pz ws)
          (stepF0 M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ls pz ws)
          (Nat.beq nu 0) = true
        cases hnu0 : Nat.beq nu 0
        · dsimp only
          have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) nu)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) (Nat.sub nu 1)) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, Bool.false_eq_true, ↓reduceIte] at hc
            cases isU
            · simp only [Bool.false_eq_true, ↓reduceIte] at hc hnu_eq
              subst nu'
              left; right; rw [List.any_eq_true]
              exact ⟨c, hc, ih nu c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · simp only [↓reduceIte] at hc hnu_eq
              have hnu'_sub : Nat.sub nu 1 = nu' := by rw [hnu_eq]; rfl
              right; rw [List.any_eq_true]
              exact ⟨c, hc, hnu'_sub ▸ ih nu' c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
        · have hnu0' : nu = 0 := Nat.beq_eq.mp hnu0
          dsimp only
          have hst := stepF0_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) 0) ⟨ls, pz, ws⟩
          rw [hst]; simp only [Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · obtain ⟨isU, nu', c, hc, hnu_eq, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
              step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            simp only [hnu0, ↓reduceIte] at hc
            have hnotU : isU = false := by
              cases isU
              · rfl
              · simp at hnu_eq; omega
            subst hnotU
            have hnu'0 : nu' = 0 := by simp at hnu_eq; omega
            subst hnu'0
            right; rw [List.any_eq_true]
            exact ⟨c, hc, ih 0 c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 227244363

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu (avM M)

lemma subRefute_cap_k {M k nu : ℕ} (h : SubRefute M k k) : SubRefute M k nu :=
  fun hb => h (build_cap_k hb)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute M K nu := by
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK30⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu (avM p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_por hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avM, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target nu 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega) hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv avM lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avM (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInv_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K nu 0 (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K nu 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

end CircP
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605

set_option maxRecDepth 100000 in
structure Job where
  cell : Nat
  target : Nat
  neg : Nat
  pairs : Nat
  guard : Nat
  init : Nat
  budget : Nat
  lanes : List (Nat × Nat)

set_option maxRecDepth 100000 in
def Job.inputs (p : Job) := mkInpw p.cell p.target p.lanes
set_option maxRecDepth 100000 in
def Job.roots (p : Job) : List St :=
  (p.inputs.sublists.filter (okRoot p.pairs p.guard p.init p.budget)).map
    (fun l => ⟨0,p.init - sumC l,l⟩)
set_option maxRecDepth 100000 in
def Job.valid (p : Job) := checkNode p.cell p.target p.neg p.pairs p.guard p.init p.budget p.lanes p.inputs
set_option maxRecDepth 100000 in
def Job.reject (p : Job) (s : St) := !noptF p.cell p.target p.neg p.pairs p.guard p.budget 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def Job.clear (p : Job) := p.roots.all p.reject

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Job.cert (p : Job) (hv : p.valid = true)
    (sub : ∀ a ∈ p.lanes, SubRefute a.1 (a.2 - 1) 1)
    (hr : p.clear = true) : SubRefute p.cell p.budget 1 :=
  prove_submat hv sub hr

end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Sym605
def idx (i j r : Nat) := if r = i then j else if r = j then i else r
def sw (i j a : Nat) := if a.testBit i = a.testBit j then a else a ^^^ ((2^i) ||| (2^j))
set_option maxHeartbeats 1000000 in
theorem bit_sw (i j a r : Nat) : (sw i j a).testBit r = a.testBit (idx i j r) := by
  by_cases h : i = j
  · subst j
    simp [sw,idx]; split <;> simp_all
  by_cases hi : r = i
  · subst r
    simp only [sw,idx,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  by_cases hj : r = j
  · subst r
    simp only [sw,idx,if_neg hi,if_pos rfl]
    split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,beq_iff_eq]
    all_goals cases h1 : a.testBit i <;> cases h2 : a.testBit j <;> simp_all
  simp [sw,idx,hi,hj]
  split <;> simp_all [Nat.testBit_xor,Nat.testBit_lor,Nat.testBit_two_pow,Ne.symm]
def applySw : List (Nat × Nat) → Nat → Nat
  | [],a => a
  | (i,j)::ps,a => applySw ps (sw i j a)
def loc : List (Nat × Nat) → Nat → Nat
  | [],r => r
  | (i,j)::ps,r => idx i j (loc ps r)
set_option maxHeartbeats 1000000 in
theorem bit_apply (ps : List (Nat × Nat)) (a r : Nat) :
    (applySw ps a).testBit r = a.testBit (loc ps r) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [applySw,loc,ih,bit_sw]
set_option maxHeartbeats 1000000 in
theorem sw_inj (i j : Nat) : Function.Injective (sw i j) := by
  intro a b eq
  apply Nat.eq_of_testBit_eq
  intro r
  have ht := congrArg (fun z : Nat => z.testBit (idx i j r)) eq
  simp only [bit_sw] at ht
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp_all [idx]
set_option maxHeartbeats 1000000 in
theorem inj (ps : List (Nat × Nat)) : Function.Injective (applySw ps) := by
  induction ps with
  | nil => exact fun _ _ h => h
  | cons p _ ih => exact (ih.comp (sw_inj p.1 p.2))
set_option maxHeartbeats 1000000 in
theorem zero (ps) : applySw ps 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply]
set_option maxHeartbeats 1000000 in
theorem andW (ps) (a b : Nat) : applySw ps (a &&& b) = applySw ps a &&& applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_land]
set_option maxHeartbeats 1000000 in
theorem orW (ps) (a b : Nat) : applySw ps (a ||| b) = applySw ps a ||| applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_lor]
set_option maxHeartbeats 1000000 in
theorem xorW (ps) (a b : Nat) : applySw ps (a ^^^ b) = applySw ps a ^^^ applySw ps b := by
  apply Nat.eq_of_testBit_eq; intro r; simp [bit_apply,Nat.testBit_xor]
set_option maxHeartbeats 1000000 in
theorem bmap (ps) {M a b z : Nat} (hz : z ∈ bopM M a b) :
    applySw ps z ∈ bopM (applySw ps M) (applySw ps a) (applySw ps b) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1.elim (fun e => Or.inl (e ▸ andW ps a b)) (fun e => Or.inr (e ▸ orW ps a b)),
    fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem umap (ps) {M a z : Nat} (hz : z ∈ uopM M a) :
    applySw ps z ∈ uopM (applySw ps M) (applySw ps a) := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz ⊢
  exact ⟨hz.1 ▸ xorW ps M a, fun e => hz.2.1 ((inj ps) (e.trans (zero ps).symm)), fun e => hz.2.2 ((inj ps) e)⟩
set_option maxHeartbeats 1000000 in
theorem mapBuild (ps) {M t k nu : Nat} {av : Finset Nat}
    (hb : build (bopM M) (uopM M) t k nu av) :
    build (bopM (applySw ps M)) (uopM (applySw ps M)) (applySw ps t) k nu (av.image (applySw ps)) := by
  induction k generalizing nu av with
  | zero => exact Finset.mem_image_of_mem _ hb
  | succ k ih =>
    rcases hb with h | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨n,hn,a,ha,z,hz,tail⟩
    · exact Or.inl (ih h)
    · exact Or.inr (Or.inl ⟨_,Finset.mem_image_of_mem _ ha,_,Finset.mem_image_of_mem _ hb,
        fun e => hab (inj ps e),_,bmap ps hz,by simpa only [Finset.image_insert] using ih tail⟩)
    · exact Or.inr (Or.inr ⟨_,hn,_,Finset.mem_image_of_mem _ ha,_,umap ps hz,
        by simpa only [Finset.image_insert] using ih tail⟩)
set_option maxHeartbeats 1000000 in
theorem transfer (ps : List (Nat × Nat)) {A B k nu : Nat}
    (hm : applySw ps A = B) (ht : applySw ps (TARGET_FULL &&& A) = TARGET_FULL &&& B)
    (hav : (avM A).image (applySw ps) ⊆ avM B) (hb : SubRefute B k nu) : SubRefute A k nu := by
  intro h
  have hh := mapBuild ps h
  rw [hm,ht] at hh
  exact hb (build_subset hh hav)
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Sym605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
set_option maxRecDepth 100000 in
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

set_option maxRecDepth 100000 in
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

set_option maxRecDepth 100000 in
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

set_option maxRecDepth 100000 in
def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

set_option maxRecDepth 100000 in
def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (uCount gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    have huc_le : uCount gs ≤ uCount (g :: gs) := by
      unfold uCount; simp only [List.filter_cons]; split_ifs <;> simp
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact build_mono_u (Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact build_mono_u (Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)) huc_le
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have huc_eq : uCount (g :: gs) = uCount gs + 1 := by
        unfold uCount; rw [List.filter_cons]; simp [hnot, isNotOp]
      exact Or.inr (Or.inr ⟨uCount gs, huc_eq, a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX_len : X_FULL.length = NM := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hGOAL_eq : enc (allCells.map (fun p => (227244363 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem refute_core (main_refute : SubRefute CELL_FULL 13 1) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (227244363 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono_u (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs) hnot
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

set_option maxRecDepth 100000 in
def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 9]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [8, 13]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [11, 0]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [13, 15]⟩,
    ⟨.and, [4, 14]⟩,
    ⟨.or, [2, 17]⟩,
    ⟨.and, [16, 19]⟩,
    ⟨.or, [20, 22]⟩,
    ⟨.and, [18, 21]⟩,
    ⟨.or, [23, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperFan : PEqualNP.MetaComplexity.FanInTwo upperCircuit := by
  intro g hg
  simp only [upperCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 upperCircuit := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperNot : PEqualNP.NotBracket.notCount upperCircuit ≤ 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperSize : upperCircuit.size ≤ 14 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upperRep : PEqualNP.Represents.Represents
    (fun (i j : Fin 6) => Nat.testBit 227244363 (6 * i.val + j.val)) upperCircuit := by
  decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finish_from_certificate (hfull : SubRefute CELL_FULL 13 1) : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 227244363 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 227244363 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨upperCircuit, upperFan, upperBack, upperNot, upperSize, upperRep⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : PEqualNP.Outside.V_meta_124605__k14.PorTransfer.uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold PEqualNP.Outside.V_meta_124605__k14.PorTransfer.uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [PEqualNP.Outside.V_meta_124605__k14.PorTransfer.isNotOp]
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124605__k14.PorTransfer.refute_core hfull C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr

end PEqualNP.Outside.V_meta_124605__k14.PorTransfer
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
def jG116508k5 : Job := ⟨0x1c71c,0x14108,0x8614,0xfffff,0x0,0x0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG116508k5 : SubRefute 0x1c71c 5 1 := jG116508k5.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG58254k5 : Job := ⟨0xe38e,0x610a,0x8284,0xfffff,0x0,0x0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG58254k5 : SubRefute 0xe38e 5 1 := jG58254k5.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG108186k4 : Job := ⟨0x1a69a,0x1200a,0x8690,0xfffff,0x0,0x0,4,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG108186k4 : SubRefute 0x1a69a 4 1 := jG108186k4.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG9177315k5 : Job := ⟨0x8c08e3,0x880843,0x400a0,0x3ffff,0x0,0x0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG9177315k5 : SubRefute 0x8c08e3 5 1 := jG9177315k5.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG3670926k5 : SubRefute 3670926 5 1 := Sym605.transfer [(1,14),(2,15),(3,16),(4,1),(7,2),(8,3),(9,4),(10,7),(9,17),(10,18),(8,19),(9,20),(10,21)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
theorem subG9963942k5 : SubRefute 9963942 5 1 := Sym605.transfer [(1,8),(2,9),(3,4),(3,5),(3,7),(3,2),(1,3),(1,10),(1,11),(13,16),(14,17),(15,18),(13,19),(14,20),(15,21),(13,14),(13,15),(13,22),(13,23)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG11012778k5 : SubRefute 11012778 5 1 := Sym605.transfer [(2,4),(2,5),(8,10),(8,11),(13,16),(14,17),(15,18),(13,19),(14,20),(15,21),(14,22),(14,23)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG11537196k5 : SubRefute 11537196 5 1 := Sym605.transfer [(2,4),(2,5),(8,16),(9,15),(10,11),(10,14),(10,17),(9,18),(8,19),(10,20),(9,21),(8,22),(8,23)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG12061614k7 : Job := ⟨0xb80bae,0x88090a,0x3002a4,0xfffffffff,0x820820,0x861861,7,[(0x38038e,6),(0x9809a6,6),(0xa80aaa,6),(0xb00b2c,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG12061614k7 : SubRefute 0xb80bae 7 1 := jG12061614k7.cert (by decide +kernel) (ball_cons subG3670926k5 (ball_cons subG9963942k5 (ball_cons subG11012778k5 (ball_cons subG11537196k5 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG10119590k6 : Job := ⟨0x9a69a6,0x8a6902,0x1000a4,0xffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG10119590k6 : SubRefute 0x9a69a6 6 1 := jG10119590k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG120669k6 : Job := ⟨0x1d75d,0x15149,0x8614,0x7ffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG120669k6 : SubRefute 0x1d75d 6 1 := jG120669k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG14945913k6 : Job := ⟨0xe40e79,0x800849,0x640630,0x7ffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG14945913k6 : SubRefute 0xe40e79 6 1 := jG14945913k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG6657625k5 : Job := ⟨0x659659,0x11049,0x648610,0x7ffffffff,0x0,0x0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG6657625k5 : SubRefute 0x659659 5 1 := jG6657625k5.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG233016k5 : SubRefute 233016 5 1 := Sym605.transfer [(2,5),(8,11),(14,17)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG939757112k6 : Job := ⟨0x38038e38,0x8030808,0x30008630,0x7ffffffff,0x20,0x20,6,[(0x38e38,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG939757112k6 : SubRefute 0x38038e38 6 1 := jG939757112k6.cert (by decide +kernel) (ball_cons subG233016k5 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG13372659k6 : Job := ⟨0xcc0cf3,0x880843,0x4404b0,0xfffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG13372659k6 : SubRefute 0xcc0cf3 6 1 := jG13372659k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG191406k6 : Job := ⟨0x2ebae,0x2690a,0x82a4,0x7ffffffff,0x20,0x20,6,[(0xe38e,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG191406k6 : SubRefute 0x2ebae 6 1 := jG191406k6.cert (by decide +kernel) (ball_cons subG58254k5 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG10226151k6 : Job := ⟨0x9c09e7,0x880943,0x1400a4,0x7ffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG10226151k6 : SubRefute 0x9c09e7 6 1 := jG10226151k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG124830k6 : Job := ⟨0x1e79e,0x1610a,0x8694,0xfffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG124830k6 : SubRefute 0x1e79e 6 1 := jG124830k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG771754926k7 : SubRefute 771754926 7 1 := Sym605.transfer [(1,3),(2,5),(7,9),(8,11),(19,22),(20,24),(21,25),(19,26),(23,27),(20,28),(19,23),(20,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG654313959k6 : SubRefute 654313959 6 1 := Sym605.transfer [(1,3),(4,5),(6,12),(7,15),(8,14),(9,7),(10,11),(10,16),(6,13),(6,17),(8,18),(9,19),(10,20),(6,21),(8,22),(9,23),(10,24),(6,25),(8,26),(9,27),(10,6),(10,9),(10,28),(10,29)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG120669k6
set_option maxRecDepth 100000 in
theorem subG721423083k6 : SubRefute 721423083 6 1 := Sym605.transfer [(0,12),(1,16),(2,1),(3,14),(4,5),(4,15),(6,0),(7,4),(8,7),(9,2),(10,11),(10,3),(6,13),(6,17),(10,18),(8,19),(9,20),(6,21),(10,22),(8,23),(9,24),(6,25),(10,26),(8,27),(9,6),(9,10),(9,28),(9,29)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG120669k6
set_option maxRecDepth 100000 in
theorem subG251659215k6 : SubRefute 251659215 6 1 := Sym605.transfer [(0,13),(2,7),(3,19),(4,0),(5,3),(6,14),(9,20),(10,4),(11,6),(12,9),(11,12),(17,18),(17,21),(5,22),(11,24),(17,25),(5,26),(23,27),(11,17),(11,5)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
theorem subG754977645k6 : SubRefute 754977645 6 1 := Sym605.transfer [(0,14),(1,0),(2,20),(3,8),(4,3),(5,2),(6,13),(7,4),(7,19),(9,7),(10,6),(11,1),(12,9),(11,12),(17,18),(17,21),(11,22),(5,24),(17,25),(11,26),(23,27),(5,17),(5,28),(11,23),(5,29)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
def jG788532207k8 : Job := ⟨0x2f000bef,0xd00094b,0x220002a4,0x3fffffffffffff,0x20820820,0x21861860,8,[(0x2e000bae,8),(0x270009e7,7),(0x2b000aeb,7),(0xf0003cf,7),(0x2d000b6d,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG788532207k8 : SubRefute 0x2f000bef 8 1 := jG788532207k8.cert (by decide +kernel) (ball_cons subG771754926k7 (ball_cons subG654313959k6 (ball_cons subG721423083k6 (ball_cons subG251659215k6 (ball_cons subG754977645k6 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG6030807k6 : SubRefute 6030807 6 1 := Sym605.transfer [(0,6),(1,11),(2,9),(3,1),(4,10),(5,2),(7,5),(8,3),(19,23),(20,21),(20,19)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
def jG8128479k7 : Job := ⟨0x7c07df,0x8014b,0x740694,0x3fffffffffffff,0x20,0x20,7,[(0x5c05d7,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG8128479k7 : SubRefute 0x7c07df 7 1 := jG8128479k7.cert (by decide +kernel) (ball_cons subG6030807k6 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG187433664k5 : SubRefute 187433664 5 1 := Sym605.transfer [(2,5),(3,6),(4,7),(2,11),(3,8),(4,9),(3,12),(4,10),(4,13),(2,17),(3,18),(4,19),(14,20),(15,21),(16,22),(2,23),(3,2),(4,3),(14,24),(15,4),(16,25),(15,26),(16,15),(16,27)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG528222144k6 : Job := ⟨0x1f7c07c0,0xd080140,0x12740680,0x3fffffffffffff,0x20,0x20,6,[(0xb2c02c0,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG528222144k6 : SubRefute 0x1f7c07c0 6 1 := jG528222144k6.cert (by decide +kernel) (ball_cons subG187433664k5 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG60144455224k6 : Job := ⟨0xe00e38e38,0x830808,0xe00608630,0x3ffffffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG60144455224k6 : SubRefute 0xe00e38e38 6 1 := jG60144455224k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG62415k6 : SubRefute 62415 6 1 := Sym605.transfer [(0,13),(1,19),(2,7),(3,1),(4,0),(5,3),(6,14),(2,20),(9,2),(10,4),(11,6),(12,17),(10,23),(15,5),(16,9),(12,10),(18,12),(21,18),(22,21)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
def jG195567k7 : Job := ⟨0x2fbef,0x2794b,0x82a4,0x3ffffffffffff,0x820,0x820,7,[(0xf3cf,7),(0x2ebae,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG195567k7 : SubRefute 0x2fbef 7 1 := jG195567k7.cert (by decide +kernel) (ball_cons subG62415k6 (ball_cons subG191406k6 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG128991k7 : Job := ⟨0x1f7df,0x1714b,0x8694,0x3fffffffffffff,0x0,0x0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG128991k7 : SubRefute 0x1f7df 7 1 := jG128991k7.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG783810606k7 : SubRefute 783810606 7 1 := Sym605.transfer [(1,19),(2,20),(3,23),(5,21),(7,10),(8,12),(9,13),(7,14),(11,15),(8,16),(9,17),(7,18),(11,22),(8,24),(9,25),(7,26),(11,27),(8,28),(9,7),(9,8),(9,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG783813504k7 : SubRefute 783813504 7 1 := Sym605.transfer [(1,4),(2,6),(3,10),(1,12),(5,13),(2,14),(7,21),(8,23),(9,20),(3,15),(11,19),(1,16),(5,17),(2,18),(3,22),(1,24),(5,25),(2,26),(11,3),(9,5),(7,2),(11,27),(8,1),(8,28),(7,11),(7,8),(7,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG238551950k7 : SubRefute 238551950 7 1 := Sym605.transfer [(2,7),(3,19),(5,6),(5,10),(9,20),(5,12),(11,13),(5,14),(11,15),(5,16),(11,17),(5,18),(11,22),(5,24),(11,25),(23,26),(5,27),(11,5),(23,11)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG647498150k7 : SubRefute 647498150 7 1 := Sym605.transfer [(1,8),(3,4),(3,6),(5,20),(3,10),(9,12),(3,13),(11,19),(9,14),(3,15),(9,16),(3,17),(9,18),(3,22),(9,24),(21,25),(3,26),(9,27),(21,9),(21,28),(21,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG715655850k7 : SubRefute 715655850 7 1 := Sym605.transfer [(1,19),(2,4),(3,1),(2,6),(5,7),(2,10),(5,20),(8,12),(9,2),(9,13),(11,8),(11,14),(9,15),(11,16),(9,17),(11,18),(9,22),(11,24),(3,23),(5,25),(21,5),(9,26),(3,11),(3,27),(9,28),(9,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG749734700k7 : SubRefute 749734700 7 1 := Sym605.transfer [(1,4),(2,20),(3,8),(1,6),(5,2),(1,10),(7,12),(3,19),(9,7),(1,13),(11,1),(9,14),(11,15),(9,16),(11,17),(9,18),(11,22),(9,24),(3,25),(5,21),(5,9),(11,26),(23,3),(5,27),(23,28),(11,23),(5,11),(5,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
def jG783813550k9 : Job := ⟨0x2eb80bae,0xc88090a,0x223002a4,0xffffffffffffffff,0x820820820820,0x861861861861,9,[(0xb80bae,8),(0x2e000bae,8),(0x2eb8002e,8),(0x2eb80b80,8),(0xe38038e,8),(0x269809a6,8),(0x2aa80aaa,8),(0x2cb00b2c,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG783813550k9 : SubRefute 0x2eb80bae 9 1 := jG783813550k9.cert (by decide +kernel) (ball_cons subG12061614k7 (ball_cons subG771754926k7 (ball_cons subG783810606k7 (ball_cons subG783813504k7 (ball_cons subG238551950k7 (ball_cons subG647498150k7 (ball_cons subG715655850k7 (ball_cons subG749734700k7 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG119275527k5 : SubRefute 119275527 5 1 := Sym605.transfer [(0,13),(1,14),(2,15),(3,0),(7,10),(8,11),(9,12),(7,16),(8,17),(9,18),(3,19),(1,20),(2,21),(7,22),(8,23),(9,7),(3,8),(1,9),(2,24),(1,25),(3,26),(2,1)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG1835463k5 : SubRefute 1835463 5 1 := Sym605.transfer [(0,13),(1,14),(2,15),(3,0),(6,1),(7,2),(8,3),(9,6),(8,16),(9,17),(7,18),(8,19),(9,20)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
def jG255591375k8 : Job := ⟨0xf3c03cf,0xd08014b,0x2340284,0x7fffffffffffffff,0x20820820,0x228a2860,8,[(0xe38038e,8),(0xf0003cf,7),(0x71c0007,6),(0xb2c02c0,6),(0x1c01c7,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG255591375k8 : SubRefute 0xf3c03cf 8 1 := jG255591375k8.cert (by decide +kernel) (ball_cons subG238551950k7 (ball_cons subG251659215k6 (ball_cons subG119275527k5 (ball_cons subG187433664k5 (ball_cons subG1835463k5 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG738200364k5 : SubRefute 738200364 5 1 := Sym605.transfer [(1,4),(2,7),(3,8),(1,5),(1,9),(2,10),(3,1),(3,2),(3,11),(13,16),(14,17),(15,18),(13,19),(14,20),(15,21),(13,22),(14,23),(15,24),(13,25),(14,26),(15,27),(13,28),(14,13),(15,14),(15,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG738377772k5 : SubRefute 738377772 5 1 := Sym605.transfer [(1,4),(2,7),(3,8),(1,5),(1,9),(2,10),(3,11),(1,12),(2,16),(3,17),(1,18),(13,19),(14,1),(15,2),(15,20),(14,21),(13,22),(15,23),(14,24),(13,25),(15,26),(14,27),(13,28),(15,13),(15,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG469876764k5 : SubRefute 469876764 5 1 := Sym605.transfer [(1,4),(2,7),(3,8),(1,9),(2,10),(3,11),(1,12),(2,16),(3,17),(1,18),(13,19),(14,1),(15,2),(15,3),(15,20),(14,21),(13,22),(15,23),(14,24),(13,25),(15,26),(14,27),(13,28),(15,13)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG939757056k5 : SubRefute 939757056 5 1 := Sym605.transfer [(2,5),(3,6),(4,7),(2,11),(3,12),(4,13),(8,17),(2,8),(3,18),(4,19),(14,20),(2,14),(3,21),(4,22),(2,23),(3,24),(4,25),(2,26),(3,27),(4,28),(2,29)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG1006882620k8 : Job := ⟨0x3c03cf3c,0xc034908,0x30008634,0xffffffffffffffff,0x820820820,0x8a28a28a2,8,[(0x2c000b2c,6),(0x38e38,6),(0x2c02c02c,6),(0x1c01c01c,6),(0x1c71c,6),(0x38038e00,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG1006882620k8 : SubRefute 0x3c03cf3c 8 1 := jG1006882620k8.cert (by decide +kernel) (ball_cons subG738200364k5 (ball_cons subG233016k5 (ball_cons subG738377772k5 (ball_cons subG469876764k5 (ball_cons subG116508k5 (ball_cons subG939757056k5 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG749912108k7 : SubRefute 749912108 7 1 := Sym605.transfer [(1,4),(2,20),(3,8),(1,6),(5,2),(1,10),(7,12),(3,13),(9,14),(1,15),(11,16),(7,17),(3,18),(9,19),(1,7),(11,22),(3,24),(9,25),(5,21),(5,9),(11,26),(23,3),(23,27),(5,28),(11,23),(5,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG14909496k5 : SubRefute 14909496 5 1 := Sym605.transfer [(2,5),(8,11),(9,12),(10,13),(8,17),(9,18),(10,19),(14,20),(8,14),(9,21),(10,22),(8,23)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
theorem subG954433536k5 : SubRefute 954433536 5 1 := Sym605.transfer [(2,5),(3,6),(4,7),(2,11),(3,12),(4,13),(8,17),(9,18),(10,19),(2,20),(3,21),(4,22),(14,23),(8,14),(9,24),(10,25),(2,26),(3,9),(4,10),(3,27),(4,28),(2,29)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG1022607420k8 : Job := ⟨0x3cf3c03c,0xc834008,0x30708034,0x7fffffffffffffff,0x820820,0x8a28a0,8,[(0x2cb2c02c,8),(0xe38038,6),(0x1c01c01c,6),(0x38e38000,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG1022607420k8 : SubRefute 0x3cf3c03c 8 1 := jG1022607420k8.cert (by decide +kernel) (ball_cons subG749912108k7 (ball_cons subG14909496k5 (ball_cons subG469876764k5 (ball_cons subG954433536k5 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG29444015835k5 : Job := ⟨0x6db0006db,0x900004b,0x6d2000690,0xfffffffffffffff,0x0,0x0,5,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG29444015835k5 : SubRefute 0x6db0006db 5 1 := jG29444015835k5.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG3408717k4 : SubRefute 3408717 4 1 := Sym605.transfer [(0,1),(2,4),(6,13),(7,6),(8,16),(9,15),(10,8),(7,14),(7,17),(9,18),(10,19),(7,20),(9,7),(10,21),(9,10)] (B := 108186) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG108186k4
set_option maxRecDepth 100000 in
def jG7722845k7 : Job := ⟨0x75d75d,0x15149,0x748614,0x7fffffffffffffff,0x20820,0x22861,7,[(0x659659,6),(0x1c71c,6),(0x34034d,5)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG7722845k7 : SubRefute 0x75d75d 7 1 := jG7722845k7.cert (by decide +kernel) (ball_cons subG6657625k5 (ball_cons subG116508k5 (ball_cons subG3408717k4 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG869010675k7 : Job := ⟨0x33cc0cf3,0x1880843,0x324404b0,0x7fffffffffffffff,0x20,0x20,7,[(0xcc0cf3,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG869010675k7 : SubRefute 0x33cc0cf3 7 1 := jG869010675k7.cert (by decide +kernel) (ball_cons subG13372659k6 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG596379840k5 : SubRefute 596379840 5 1 := Sym605.transfer [(1,4),(2,5),(3,6),(1,10),(2,11),(3,14),(7,15),(8,12),(9,16),(1,17),(2,13),(8,18),(2,19),(3,20),(7,21),(9,22),(1,23),(8,2),(8,3),(8,24),(7,25),(9,26),(7,9),(7,27),(7,28),(7,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG637536678k5 : SubRefute 637536678 5 1 := Sym605.transfer [(1,3),(4,5),(7,15),(8,14),(9,7),(10,11),(10,16),(8,17),(9,18),(10,19),(8,20),(9,21),(10,22),(8,23),(9,24),(10,25),(8,26),(9,27),(10,9),(10,28),(10,29)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
theorem subG596377635k5 : SubRefute 596377635 5 1 := Sym605.transfer [(0,14),(1,13),(2,0),(3,4),(3,5),(3,15),(7,10),(8,11),(9,12),(7,16),(8,17),(9,18),(1,19),(2,20),(3,21),(7,22),(8,23),(9,2),(9,24),(3,25),(7,26),(8,3),(9,8),(9,7),(9,27),(9,28),(9,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG630456357k5 : SubRefute 630456357 5 1 := Sym605.transfer [(0,8),(1,0),(2,10),(3,1),(4,5),(4,9),(3,11),(4,12),(2,13),(3,17),(4,18),(2,19),(14,20),(15,21),(16,22),(3,23),(4,2),(4,24),(14,4),(15,25),(16,26),(15,27),(15,28),(15,29)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG664537575k8 : Job := ⟨0x279c09e7,0x5880943,0x221400a4,0x7fffffffffffffff,0x820820820,0x8a28a28a2,8,[(0x238c08c0,6),(0x260009a6,6),(0x238c0023,6),(0x1c01c7,6),(0x9809a6,6),(0x25940025,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG664537575k8 : SubRefute 0x279c09e7 8 1 := jG664537575k8.cert (by decide +kernel) (ball_cons subG596379840k5 (ball_cons subG637536678k5 (ball_cons subG596377635k5 (ball_cons subG1835463k5 (ball_cons subG9963942k5 (ball_cons subG630456357k5 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG664535079k7 : SubRefute 664535079 7 1 := Sym605.transfer [(0,23),(1,19),(2,20),(3,0),(5,21),(7,10),(8,12),(9,13),(7,14),(11,15),(8,16),(9,17),(7,18),(11,22),(8,24),(9,25),(7,5),(7,26),(11,27),(8,11),(9,7),(9,8),(9,28),(9,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
set_option maxRecDepth 100000 in
theorem subG630607909k6 : SubRefute 630607909 6 1 := Sym605.transfer [(0,16),(2,10),(3,5),(4,7),(3,4),(6,11),(3,13),(8,17),(9,18),(2,19),(6,20),(3,21),(14,6),(15,22),(0,23),(8,0),(9,15),(2,24),(14,9),(3,25),(14,26),(8,3),(2,14),(8,27),(2,8),(2,28),(2,29)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG120669k6
set_option maxRecDepth 100000 in
theorem subG647651366k6 : SubRefute 647651366 6 1 := Sym605.transfer [(0,1),(0,16),(2,4),(3,5),(2,7),(3,10),(6,11),(2,13),(8,17),(9,18),(3,19),(6,20),(12,21),(2,12),(14,0),(15,22),(14,23),(8,6),(9,24),(3,14),(8,2),(8,25),(15,26),(3,8),(9,27),(3,15),(9,28),(9,29)] (B := 120669) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG120669k6
set_option maxRecDepth 100000 in
theorem subG119304199k6 : SubRefute 119304199 6 1 := Sym605.transfer [(0,23),(1,19),(2,20),(3,0),(4,3),(5,4),(7,9),(8,10),(7,12),(8,15),(11,16),(7,17),(8,18),(11,21),(7,22),(8,5),(11,24),(7,25),(8,26)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
theorem subG596520995k6 : SubRefute 596520995 6 1 := Sym605.transfer [(0,19),(1,23),(2,0),(5,20),(7,9),(8,10),(7,12),(8,15),(11,16),(7,13),(7,17),(14,18),(8,21),(11,22),(7,14),(2,11),(5,24),(8,25),(2,26),(1,8),(5,1),(2,27),(2,28),(2,29)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
def jG664694823k8 : Job := ⟨0x279e7027,0x58a7003,0x22140024,0xfffffffffffffff,0x20820820,0x21861860,8,[(0x279c0027,8),(0x25965025,7),(0x269a6026,7),(0x71c7007,7),(0x238e3023,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG664694823k8 : SubRefute 0x279e7027 8 1 := jG664694823k8.cert (by decide +kernel) (ball_cons subG664535079k7 (ball_cons subG630607909k6 (ball_cons subG647651366k6 (ball_cons subG119304199k6 (ball_cons subG596520995k6 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG178923k6 : SubRefute 178923 6 1 := Sym605.transfer [(0,13),(1,19),(2,0),(3,1),(4,3),(5,7),(6,14),(5,20),(8,4),(9,2),(10,6),(11,8),(12,17),(9,23),(10,9),(15,5),(16,10),(12,11),(18,12),(18,15),(18,16),(21,18),(22,21)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
theorem subG11448363k6 : SubRefute 11448363 6 1 := Sym605.transfer [(0,19),(1,13),(2,0),(3,1),(4,3),(5,7),(6,4),(5,6),(8,9),(8,10),(8,12),(11,15),(8,23),(5,17),(14,16),(11,5),(14,18),(14,20),(2,14),(2,21)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
theorem subG174762k5 : SubRefute 174762 5 1 := Sym605.transfer [(2,4),(2,5),(8,10),(8,11),(14,16),(14,17)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG10750569k5 : SubRefute 10750569 5 1 := Sym605.transfer [(0,1),(2,4),(2,5),(6,13),(7,6),(8,10),(9,15),(8,11),(8,14),(7,16),(8,17),(9,18),(7,19),(8,20),(9,7),(9,21),(8,22),(8,23)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG10915881k5 : SubRefute 10915881 5 1 := Sym605.transfer [(0,1),(2,4),(2,5),(7,10),(8,11),(9,12),(7,16),(8,17),(9,13),(9,18),(14,19),(7,20),(8,14),(9,7),(8,21),(9,22),(8,9),(8,23)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nbc6ec51f8f4b
set_option maxRecDepth 100000 in
def job : Job := ⟨0xaebaeb,0x8a384b,0x2482a0,0xfffffffffffffff,0x20820820820,0x228a28a2861,8,[(0x2baeb,7),(0xaeb02b,7),(0x2aaaa,6),(0xa40a69,6),(0xa69029,6),(0xa80aaa,6),(0x8c08e3,6)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x2b,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xac0,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0x1000040,0x0,0x1000040⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0x2b000,0xffffc0000000,0x208208208208208,0xdf7dc0000000,0x208df7dc8208208,0x1040040000,0x0,0x1040040000⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0xac0000,0xfff000000000000,0xc30c30c30c30c30,0x3cf000000000000,0x3cfc30c30c30c30,0x1001,0x0,0x1001⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0x41041,0xfc0fc003f,0x410410410410410,0xbc0bc002f,0x410410bd0bd042f,0x40001000,0x0,0x40001000⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x82082,0x3f03f000000fc0,0x82082082082082,0x3d03d000000f40,0xbd0bd082082f42,0x1040000,0x0,0x1040000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x208208,0x3f000,0xb2cb2cb2cb2cb2c,0x13000,0xb2cb2cb2cb13b2c,0x1000000000,0x0,0x1000000000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x820820,0xfc0fc003f000000,0x41041041041041,0xf80f8003e000000,0xf81f8107e041041,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x20820821821,[w0,w1,w2,w4,w5,w6]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x21860860820,[w0,w1,w3,w4,w5,w6]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x20821820860,[w0,w2,w3,w4,w5,w6]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x20820820820,[w1,w2,w3,w4,w5,w6]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x20820820820,[w0,w1,w2,w3,w4,w5,w6]⟩
set_option maxRecDepth 100000 in
def s5 : St := ⟨0,0x21820821821,[w0,w1,w2,w4,w5,w7]⟩
set_option maxRecDepth 100000 in
def s6 : St := ⟨0,0x22860860820,[w0,w1,w3,w4,w5,w7]⟩
set_option maxRecDepth 100000 in
def s7 : St := ⟨0,0x21821820860,[w0,w2,w3,w4,w5,w7]⟩
set_option maxRecDepth 100000 in
def s8 : St := ⟨0,0x21820820820,[w1,w2,w3,w4,w5,w7]⟩
set_option maxRecDepth 100000 in
def s9 : St := ⟨0,0x21820820820,[w0,w1,w2,w3,w4,w5,w7]⟩
set_option maxRecDepth 100000 in
def s10 : St := ⟨0,0x20821861821,[w0,w1,w2,w4,w6,w7]⟩
set_option maxRecDepth 100000 in
def s11 : St := ⟨0,0x218618a0820,[w0,w1,w3,w4,w6,w7]⟩
set_option maxRecDepth 100000 in
def s12 : St := ⟨0,0x20822860860,[w0,w2,w3,w4,w6,w7]⟩
set_option maxRecDepth 100000 in
def s13 : St := ⟨0,0x20821860820,[w1,w2,w3,w4,w6,w7]⟩
set_option maxRecDepth 100000 in
def s14 : St := ⟨0,0x20821860820,[w0,w1,w2,w3,w4,w6,w7]⟩
set_option maxRecDepth 100000 in
def s15 : St := ⟨0,0x20860822821,[w0,w1,w2,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s16 : St := ⟨0,0x218a0861820,[w0,w1,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s17 : St := ⟨0,0x20861821860,[w0,w2,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s18 : St := ⟨0,0x20860821820,[w1,w2,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s19 : St := ⟨0,0x20860821820,[w0,w1,w2,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s20 : St := ⟨0,0x20820821821,[w0,w1,w2,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s21 : St := ⟨0,0x21860860820,[w0,w1,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s22 : St := ⟨0,0x20821820860,[w0,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s23 : St := ⟨0,0x20820820820,[w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s24 : St := ⟨0,0x20820820820,[w0,w1,w2,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24] := by rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h6 : job.reject s6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h7 : job.reject s7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h8 : job.reject s8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h9 : job.reject s9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h10 : job.reject s10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h11 : job.reject s11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h12 : job.reject s12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h13 : job.reject s13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h14 : job.reject s14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h15 : job.reject s15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h16 : job.reject s16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h17 : job.reject s17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h18 : job.reject s18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h19 : job.reject s19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h20 : job.reject s20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h21 : job.reject s21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h22 : job.reject s22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h23 : job.reject s23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h24 : job.reject s24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 (cell h6 (cell h7 (cell h8 (cell h9 (cell h10 (cell h11 (cell h12 (cell h13 (cell h14 (cell h15 (cell h16 (cell h17 (cell h18 (cell h19 (cell h20 (cell h21 (cell h22 (cell h23 (cell h24 rfl)))))))))))))))))))))))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nbc6ec51f8f4b
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG11451115k8 : SubRefute 11451115 8 1 := Nbc6ec51f8f4b.job.cert Nbc6ec51f8f4b.valid (ball_cons subG178923k6 (ball_cons subG11448363k6 (ball_cons subG174762k5 (ball_cons subG10750569k5 (ball_cons subG10915881k5 (ball_cons subG11012778k5 (ball_cons subG9177315k5 ball_nil))))))) Nbc6ec51f8f4b.result
set_option maxRecDepth 100000 in
theorem subG721596459k6 : SubRefute 721596459 6 1 := Sym605.transfer [(0,17),(1,23),(2,0),(3,11),(4,3),(6,4),(7,6),(8,9),(8,10),(8,12),(7,15),(8,13),(8,19),(14,16),(14,18),(2,1),(14,21),(8,22),(20,24),(14,25),(8,26),(2,27),(20,14),(8,28),(2,8),(2,29)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
theorem subG732692523k6 : SubRefute 732692523 6 1 := Sym605.transfer [(0,14),(1,13),(2,0),(3,17),(5,15),(7,10),(8,12),(9,16),(7,18),(11,19),(8,20),(1,21),(2,22),(5,23),(9,24),(3,25),(7,2),(11,1),(8,26),(11,5),(7,27),(11,3),(9,8),(11,7),(9,28),(9,29)] (B := 191406) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG191406k6
set_option maxRecDepth 100000 in
theorem subG732868608k6 : SubRefute 732868608 6 1 := Sym605.transfer [(1,4),(2,6),(3,10),(1,12),(5,16),(2,18),(7,19),(8,20),(9,21),(3,22),(11,23),(1,13),(1,14),(1,24),(5,25),(2,7),(2,8),(2,26),(3,27),(5,2),(5,28),(5,29)] (B := 191406) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG191406k6
set_option maxRecDepth 100000 in
theorem subG187478027k6 : SubRefute 187478027 6 1 := Sym605.transfer [(0,17),(1,13),(2,0),(3,14),(4,3),(5,4),(7,9),(8,10),(7,12),(8,15),(11,16),(7,23),(1,19),(5,18),(8,20),(11,21),(2,22),(8,24),(11,2),(11,25),(7,26),(8,11),(8,7),(8,27)] (B := 10119590) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10119590k6
set_option maxRecDepth 100000 in
theorem subG698781737k6 : SubRefute 698781737 6 1 := Sym605.transfer [(0,14),(1,0),(2,4),(3,8),(2,6),(5,2),(5,10),(7,12),(3,16),(9,18),(5,19),(11,20),(7,13),(7,21),(1,22),(15,7),(3,23),(17,1),(9,15),(5,24),(11,25),(17,26),(5,17),(11,27),(5,28),(5,29)] (B := 191406) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG191406k6
set_option maxRecDepth 100000 in
theorem subG715825194k6 : SubRefute 715825194 6 1 := Sym605.transfer [(1,13),(2,4),(3,1),(2,6),(5,7),(2,10),(5,12),(8,16),(9,18),(2,19),(11,20),(5,21),(3,14),(3,22),(15,2),(8,23),(17,8),(9,24),(15,17),(11,25),(3,26),(15,11),(9,27),(3,28),(9,3),(9,29)] (B := 191406) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG191406k6
set_option maxRecDepth 100000 in
theorem subG704815146k5 : SubRefute 704815146 5 1 := Sym605.transfer [(1,13),(2,4),(3,14),(2,5),(2,15),(7,10),(8,11),(9,12),(7,16),(8,17),(9,18),(3,19),(7,20),(8,3),(9,21),(8,22),(7,23),(9,24),(8,25),(7,26),(9,27),(8,7),(8,28),(9,8),(9,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG715653162k5 : SubRefute 715653162 5 1 := Sym605.transfer [(1,13),(2,4),(3,14),(2,5),(2,15),(7,10),(8,11),(9,12),(7,16),(8,17),(9,18),(1,19),(3,20),(2,21),(7,22),(8,23),(9,24),(3,25),(7,26),(8,3),(9,27),(8,7),(8,28),(9,8),(9,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG187478016k5 : SubRefute 187478016 5 1 := Sym605.transfer [(1,4),(2,5),(3,6),(1,10),(2,11),(3,12),(7,16),(8,17),(9,18),(1,19),(2,20),(3,13),(3,14),(3,21),(7,22),(8,23),(9,7),(1,8),(2,24),(3,9),(3,25),(1,26),(2,1),(3,2),(3,27)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG698781696k5 : SubRefute 698781696 5 1 := Sym605.transfer [(1,4),(2,5),(3,6),(1,10),(2,11),(3,12),(7,16),(8,17),(9,18),(1,19),(2,20),(3,13),(3,21),(14,22),(7,23),(8,14),(9,7),(1,24),(2,25),(3,9),(8,26),(3,8),(2,27),(3,28),(2,3),(2,29)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
def jG732868651k8 : Job := ⟨0x2baeb02b,0x98a300b,0x22248020,0xfffffffffffffff,0x820820820820820820820,0x8a28a28a2861861861861,8,[(0xaeb02b,7),(0x2b02b02b,7),(0x2bac002b,7),(0x2baeb000,7),(0xb2cb00b,7),(0x238e3023,7),(0x29a69029,7),(0x2aaaa02a,7),(0xa69029,6),(0x2a02a02a,6),(0x238c0023,6),(0x2aa8002a,6),(0xb2cb000,6),(0x29a69000,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG732868651k8 : SubRefute 0x2baeb02b 8 1 := jG732868651k8.cert (by decide +kernel) (ball_cons subG11448363k6 (ball_cons subG721596459k6 (ball_cons subG732692523k6 (ball_cons subG732868608k6 (ball_cons subG187478027k6 (ball_cons subG596520995k6 (ball_cons subG698781737k6 (ball_cons subG715825194k6 (ball_cons subG10915881k5 (ball_cons subG704815146k5 (ball_cons subG596377635k5 (ball_cons subG715653162k5 (ball_cons subG187478016k5 (ball_cons subG698781696k5 ball_nil)))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG3994575k7 : Job := ⟨0x3cf3cf,0x8714b,0x348284,0x7fffffffffffffff,0x0,0x0,7,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG3994575k7 : SubRefute 0x3cf3cf 7 1 := jG3994575k7.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
def jG10385895k7 : Job := ⟨0x9e79e7,0x8a7943,0x1400a4,0x7fffffffffffff,0x20,0x20,7,[(0x9c09e7,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG10385895k7 : SubRefute 0x9e79e7 7 1 := jG10385895k7.cert (by decide +kernel) (ball_cons subG10226151k6 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG16110120975k6 : Job := ⟨0x3c03cf00f,0x8700b,0x3c0348004,0x7fffffffffffffff,0x0,0x0,6,[]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG16110120975k6 : SubRefute 0x3c03cf00f 6 1 := jG16110120975k6.cert (by decide +kernel) ball_nil (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG3461133k4 : SubRefute 3461133 4 1 := Sym605.transfer [(0,1),(2,4),(7,8),(7,11),(9,12),(10,14),(7,17),(9,13),(9,18),(10,16),(10,19),(7,20),(9,7),(10,21),(9,10)] (B := 108186) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG108186k4
set_option maxRecDepth 100000 in
theorem subG426086400k4 : SubRefute 426086400 4 1 := Sym605.transfer [(1,2),(1,5),(3,6),(4,8),(1,11),(3,12),(7,14),(4,17),(9,18),(10,19),(1,20),(3,1),(13,21),(7,22),(15,4),(16,3),(15,23),(9,7),(10,24),(16,25),(13,10),(15,26),(16,27),(15,28)] (B := 108186) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG108186k4
set_option maxRecDepth 100000 in
def jG494260253k7 : Job := ⟨0x1d75d01d,0xd015009,0x10748014,0xffffffffffffffff,0x20820,0x228a1,7,[(0x1c01c01c,6),(0x34d00d,5),(0x19659000,5)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG494260253k7 : SubRefute 0x1d75d01d 7 1 := jG494260253k7.cert (by decide +kernel) (ball_cons subG469876764k5 (ball_cons subG3461133k4 (ball_cons subG426086400k4 ball_nil))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG12250030k8 : SubRefute 12250030 8 1 := Sym605.transfer [(0,4),(2,7),(3,19),(0,5),(0,25),(6,10),(9,20),(6,11),(6,26),(13,0),(14,6),(15,18),(16,13),(17,24),(15,14),(22,15),(23,27),(17,16)] (B := 255591375) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG255591375k8
set_option maxRecDepth 100000 in
theorem subG784001920k8 : SubRefute 784001920 8 1 := Sym605.transfer [(0,4),(1,5),(2,10),(3,11),(0,12),(1,13),(6,14),(7,9),(8,3),(7,21),(2,15),(8,27),(0,16),(1,6),(1,0),(2,18),(1,17),(1,24),(2,22),(19,8),(20,2),(7,20),(7,23),(7,26),(1,28),(25,7),(25,1),(25,29)] (B := 255591375) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG255591375k8
set_option maxRecDepth 100000 in
theorem subG647653798k8 : SubRefute 647653798 8 1 := Sym605.transfer [(0,4),(2,7),(3,10),(0,12),(5,25),(6,13),(9,14),(3,15),(11,26),(0,16),(6,0),(9,6),(3,17),(9,18),(3,24),(9,19),(9,3),(20,9),(21,20),(22,21),(23,27)] (B := 788532207) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG788532207k8
set_option maxRecDepth 100000 in
theorem subG704817834k7 : SubRefute 704817834 7 1 := Sym605.transfer [(1,19),(2,4),(3,1),(2,6),(5,7),(2,10),(5,20),(8,12),(9,2),(9,13),(11,8),(11,14),(9,23),(11,15),(11,5),(17,11),(18,17),(3,18),(3,22),(21,24),(3,25),(9,26),(21,27),(3,21),(9,28),(9,29)] (B := 12061614) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12061614k7
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N7baf99b26e3b
set_option maxRecDepth 100000 in
def job : Job := ⟨0x2ebaebae,0xc8a690a,0x223082a4,0x7ffffffffffffffffffffffff,0x820820820820820820820,0x8a28a28a28a28a2861860,10,[(0x2eb80bae,10),(0xbaebae,9),(0x2ebaeb80,9),(0x269a69a6,9),(0xb80bae,8),(0x2e000bae,8),(0x2a02aaaa,8),(0x2eb8002e,8),(0x2eb80b80,8),(0xe38038e,8),(0x2aa80aaa,8),(0x2cb00b2c,8),(0x2cb2c02c,8),(0x269809a6,8)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x2e,0x3ffff,0xc06030180c06030180c0603,0x3f9fc,0xc06030180c06030180ff9fc,0x1000000001000,0x0,0x1000000001000⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xb80,0xffffc0000,0x30180c06030180c06030180c,0xf9fcc0000,0x30180c06030180cf9fcc180c,0x1000000040000000000,0x0,0x1000000040000000000⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0x2e000,0x7ffffff000000000,0x402010080402010080402010,0x7bfdfef000000000,0x402010087bfdfef080402010,0x40041041040041000001,0x0,0x40041041040041000001⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0xb80000,0x1ffff8000000000000000,0x180c06030180c06030180c060,0x19fcf8000000000000000,0x180c19fcf980c06030180c060,0x1040000000,0x0,0x1040000000⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0x2e000000,0x7fffe00000000000000000000,0x6030180c06030180c06030180,0x1fcfe00000000000000000000,0x1fcff80c06030180c06030180,0x1000040,0x0,0x1000040⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x2082082,0xff80001ff0000001ff,0x2110884422110884422110884,0xbd800017b00000017b,0x2110884bda11097b42211097b,0x1040000000000000000,0x0,0x1040000000000000000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x4104104,0x3fe0000003fe00007fc0000,0x844221108844221108844221,0x3bc0000003bc00007780000,0x87bc2110887bc2110f784221,0x1000001000000000,0x0,0x1000001000000000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x8208208,0x7fc000000000000000003fe00,0x160b0582c160b0582c160b058,0x69c0000000000000000034e00,0x69cb0582c160b0582c1634e58,0x40000000000000040000,0x0,0x40000000000000040000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x20820820,0x1ff007fc0000ff8000000,0x40a05028140a05028140a0502,0xfd003f400007e8000000,0x40a04fd813f605027ec0a0502,0x40000000000000,0x0,0x40000000000000⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x8608618a1860861820820,[w0,w1,w3,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x8a0861861860861860820,[w0,w1,w3,w4,w5,w6,w8]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x860862861861861820820,[w0,w1,w3,w4,w5,w7,w8]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x8618a1861860861820820,[w0,w1,w3,w4,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x860861861860861820820,[w0,w1,w3,w4,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
def B4 := ([s4] : List St).flatMap (kidsLB 784001966 633825300114114700748351602687 9824920946709367261104160 9)
set_option maxRecDepth 100000 in
def fB4 (s : St) := !noptF 784001966 210397450 573604516 633825300114114700748351602687 9824920946709367261104160 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U4 := ([s4] : List St).flatMap (kidsLU 784001966 633825300114114700748351602687 9824920946709367261104160 9)
set_option maxRecDepth 100000 in
def fU4 (s : St) := !noptF 784001966 210397450 573604516 633825300114114700748351602687 9824920946709367261104160 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 7).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a7 : (((B4.drop 7).take 7).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a14 : (((B4.drop 14).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 7 cB4a0
  apply all_next _ _ 7 7 cB4a7
  apply all_next _ _ 14 1 cB4a14
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 15 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 1).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 1 cU4a0
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 1 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 784001966 210397450 573604516 633825300114114700748351602687 9824920946709367261104160 7 1 [s4] (by decide +kernel) hB4 hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N7baf99b26e3b
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG784001966k10 : SubRefute 784001966 10 1 := N7baf99b26e3b.job.cert N7baf99b26e3b.valid (ball_cons subG783813550k9 (ball_cons subG12250030k8 (ball_cons subG784001920k8 (ball_cons subG647653798k8 (ball_cons subG12061614k7 (ball_cons subG771754926k7 (ball_cons subG704817834k7 (ball_cons subG783810606k7 (ball_cons subG783813504k7 (ball_cons subG238551950k7 (ball_cons subG715655850k7 (ball_cons subG749734700k7 (ball_cons subG749912108k7 (ball_cons subG647498150k7 ball_nil)))))))))))))) N7baf99b26e3b.result
set_option maxRecDepth 100000 in
theorem subG15267267470k6 : SubRefute 15267267470 6 1 := Sym605.transfer [(0,1),(0,23),(2,5),(3,11),(4,2),(4,7),(6,8),(4,21),(6,3),(10,12),(6,13),(10,14),(6,15),(10,16),(6,17),(10,19),(6,20),(18,24),(10,25),(6,26),(4,27),(22,28),(0,29),(18,30),(10,18),(6,0),(4,6),(22,31),(4,32),(10,33)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG15270936590k6 : SubRefute 15270936590 6 1 := Sym605.transfer [(0,1),(2,18),(3,6),(4,2),(5,7),(3,8),(5,12),(3,13),(9,14),(10,15),(11,16),(5,17),(3,19),(9,20),(10,24),(11,25),(5,26),(4,27),(9,21),(22,28),(23,29),(10,30),(11,5),(11,23),(4,11),(22,31),(4,32),(10,33),(22,4)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG40812153254k6 : SubRefute 40812153254 6 1 := Sym605.transfer [(0,1),(0,3),(2,21),(0,2),(4,7),(5,9),(6,8),(4,5),(6,23),(4,12),(10,13),(4,14),(10,15),(4,16),(10,17),(4,19),(10,20),(18,24),(4,0),(10,18),(4,25),(22,26),(10,27),(4,28),(22,29),(10,30),(4,31),(22,32),(10,33),(10,34),(10,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG41449687424k6 : SubRefute 41449687424 6 1 := Sym605.transfer [(0,1),(0,2),(0,7),(3,8),(4,12),(5,13),(6,14),(0,18),(3,0),(9,15),(10,16),(11,6),(4,17),(5,19),(11,20),(9,24),(10,25),(4,26),(3,27),(5,23),(11,5),(21,28),(22,29),(9,30),(10,21),(4,3),(4,31),(10,32),(22,9),(22,33),(4,22),(10,4),(10,34),(10,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG45108169386k6 : SubRefute 45108169386 6 1 := Sym605.transfer [(0,1),(0,11),(3,23),(4,7),(6,8),(4,9),(6,12),(4,21),(10,13),(0,3),(6,14),(10,15),(6,16),(10,17),(6,19),(10,20),(18,24),(10,25),(4,18),(22,26),(4,27),(10,28),(22,29),(4,30),(10,31),(22,32),(4,33),(22,34),(4,22),(4,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG45812809770k6 : SubRefute 45812809770 6 1 := Sym605.transfer [(0,1),(0,6),(3,0),(4,7),(5,18),(3,8),(4,12),(3,13),(9,14),(10,15),(11,16),(4,17),(3,19),(9,20),(10,24),(11,25),(4,26),(5,27),(3,11),(9,28),(21,5),(22,29),(10,30),(3,9),(4,31),(21,3),(21,32),(22,21),(10,33),(4,10),(22,34),(22,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG47982840620k6 : SubRefute 47982840620 6 1 := Sym605.transfer [(0,1),(0,2),(0,9),(4,7),(5,21),(6,8),(4,12),(6,11),(0,5),(10,13),(6,23),(4,14),(10,15),(4,16),(10,17),(4,19),(10,20),(18,24),(4,25),(10,26),(0,27),(22,28),(6,29),(18,30),(4,31),(10,6),(22,32),(10,18),(10,33),(4,34),(22,10),(22,4),(22,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG47994374912k6 : SubRefute 47994374912 6 1 := Sym605.transfer [(0,1),(0,2),(0,7),(3,8),(4,12),(5,13),(6,14),(0,15),(3,6),(9,18),(10,16),(11,0),(4,17),(5,19),(3,20),(11,24),(10,25),(4,26),(9,27),(5,28),(3,9),(22,29),(23,3),(11,30),(10,31),(4,11),(5,32),(22,5),(4,33),(10,34),(22,10),(4,22),(4,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Ndd862508d937
set_option maxRecDepth 100000 in
def job : Job := ⟨0xbaeb80bae,0xc88090a,0xba23002a4,0xffffffffffffffffffffffff,0x20820820820820,0x238e38e38e38e0,10,[(0x2eb80bae,10),(0x38e00038e,7),(0x38e38000e,7),(0x9809809a6,7),(0x9a6980980,7),(0xa80a80aaa,7),(0xaaaa8002a,7),(0xb2c000b2c,7),(0xb2cb00b00,7)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x2e,0xffffff,0x3003003003003003003003,0xffcffc,0x3003003003003003ffcffc,0x1000001000000,0x0,0x1000001000000⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xb80,0xffffff000000,0xc00c00c00c00c00c00c00c,0xff3ff3000000,0xc00c00c00cff3ff300c00c,0x1000001000,0x0,0x1000001000⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0xb80000,0xffffff000000000000,0x30030030030030030030030,0xfcffcf000000000000,0x30030fcffcf030030030030,0x40000000040,0x0,0x40000000040⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0x2e000000,0xffffff000000000000000000,0xc00c00c00c00c00c00c00c0,0xf3ff3f000000000000000000,0xf3ff3f0c00c00c00c00c00c0,0x40040000,0x0,0x40040000⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0xb80000000,0x0,0xf00f00f00f00f00f00f00f00,0x0,0xf00f00f00f00f00f00f00f00,0x1,0x0,0x1⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x82080082,0xfff000000000fff,0x144144144144144144144144,0xebb000000000ebb,0x144144144ebb144144144ebb,0x1040000000000,0x0,0x1040000000000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x104100104,0xfff000000000fff000000,0x211211211211211211211211,0xdee000000000dee000000,0x211dee211211211dee211211,0x1040000000,0x0,0x1040000000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x208200208,0xfff000000000000000fff000,0x428428428428428428428428,0xbd7000000000000000bd7000,0xbd7428428428428428bd7428,0x1040000,0x0,0x1040000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x820800820,0xfff000fff000000000,0x882882882882882882882882,0x77d00077d000000000,0x88288277d88277d882882882,0x1040,0x0,0x1040⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x218618618628a0,[w0,w1,w2,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x218618628a1860,[w0,w1,w2,w3,w5,w6,w8]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x218628a1861860,[w0,w1,w2,w3,w5,w7,w8]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x228a1861861860,[w0,w1,w2,w3,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x21861861861860,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
def B0 := ([s0] : List St).flatMap (kidsLB 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fB0 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U0 := ([s0] : List St).flatMap (kidsLU 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fU0 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def B1 := ([s1] : List St).flatMap (kidsLB 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fB1 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U1 := ([s1] : List St).flatMap (kidsLU 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fU1 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def B2 := ([s2] : List St).flatMap (kidsLB 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fB2 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U2 := ([s2] : List St).flatMap (kidsLU 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fU2 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def B3 := ([s3] : List St).flatMap (kidsLB 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fB3 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U3 := ([s3] : List St).flatMap (kidsLU 50175937454 79228162514264337593543950335 9150170671482912 9)
set_option maxRecDepth 100000 in
def fU3 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def v9 : W := ⟨0xbae,0xffffffffffff,0xf00f00f00f00f00f00f00f,0xff0ff0ff0ff0,0xf00f00f00fff0ff0ff0ff0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v10 : W := ⟨0xb8002e,0xffffff000000ffffff,0x33033033033033033033033,0xfccfcc000000fccfcc,0x33033fccfcc033033fccfcc,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v11 : W := ⟨0x2e00002e,0xffffff000000000000ffffff,0xc30c30c30c30c30c30c30c3,0xf3cf3c000000000000f3cf3c,0xf3cf3c0c30c30c30c3f3cf3c,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v12 : W := ⟨0x820800ae,0xfff000000ffffff,0x147147147147147147147147,0xeb8000000eb8eb8,0x147147147eb8147147eb8eb8,0x1000000000000,0x0,0x1000000000000⟩
set_option maxRecDepth 100000 in
def v13 : W := ⟨0x10410012e,0xfff000000000fffffffff,0x213213213213213213213213,0xdec000000000decdecdec,0x213dec213213213decdecdec,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v14 : W := ⟨0x20820022e,0xfff000000000000000ffffff,0x42b42b42b42b42b42b42b42b,0xbd4000000000000000bd4bd4,0xbd442b42b42b42b42bbd4bd4,0x1000000,0x0,0x1000000⟩
set_option maxRecDepth 100000 in
def v15 : W := ⟨0x82080082e,0xfff000fff000ffffff,0x883883883883883883883883,0x77c00077c00077c77c,0x88388377c88377c88377c77c,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v16 : W := ⟨0xb80b80,0xffffffffffff000000,0x3c03c03c03c03c03c03c03c,0xfc3fc3fc3fc3000000,0x3c03cfc3fc3fc3fc303c03c,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v17 : W := ⟨0x2e000b80,0xffffff000000ffffff000000,0xcc0cc0cc0cc0cc0cc0cc0cc,0xf33f33000000f33f33000000,0xf33f330cc0ccf33f330cc0cc,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v18 : W := ⟨0x82080b82,0xfffffffff000fff,0x14c14c14c14c14c14c14c14c,0xeb3eb3eb3000eb3,0x14c14c14ceb3eb3eb314ceb3,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v19 : W := ⟨0x104100b84,0xfff000000ffffff000000,0x21d21d21d21d21d21d21d21d,0xde2000000de2de2000000,0x21dde221d21dde2de221d21d,0x1000000000,0x0,0x1000000000⟩
set_option maxRecDepth 100000 in
def v20 : W := ⟨0x208200b88,0xfff000000000fffffffff000,0x42c42c42c42c42c42c42c42c,0xbd3000000000bd3bd3bd3000,0xbd342c42c42cbd3bd3bd342c,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v21 : W := ⟨0x820800ba0,0xfff000ffffff000000,0x88e88e88e88e88e88e88e88e,0x771000771771000000,0x88e88e77188e77177188e88e,0x1000,0x0,0x1000⟩
set_option maxRecDepth 100000 in
def v22 : W := ⟨0x2eb80000,0xffffffffffff000000000000,0xf00f00f00f00f00f00f00f0,0xf0ff0ff0ff0f000000000000,0xf0ff0ff0ff0f0f00f00f00f0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v23 : W := ⟨0x82b80082,0xffffff000000000fff,0x174174174174174174174174,0xe8be8b000000000e8b,0x174174e8be8b174174174e8b,0x40000000000,0x0,0x40000000000⟩
set_option maxRecDepth 100000 in
def v24 : W := ⟨0x104b80104,0xfffffffff000fff000000,0x231231231231231231231231,0xdcedcedce000dce000000,0x231dcedcedce231dce231231,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v25 : W := ⟨0x208b80208,0xfff000ffffff000000fff000,0x438438438438438438438438,0xbc7000bc7bc7000000bc7000,0xbc7438bc7bc7438438bc7438,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v26 : W := ⟨0x820b80820,0xfffffffff000000000,0x8b28b28b28b28b28b28b28b2,0x74d74d74d000000000,0x8b28b274d74d74d8b28b28b2,0x40,0x0,0x40⟩
set_option maxRecDepth 100000 in
def v27 : W := ⟨0xae080082,0xffffff000fff000000000fff,0x1c41c41c41c41c41c41c41c4,0xe3be3b000e3b000000000e3b,0xe3be3b1c4e3b1c41c41c4e3b,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v28 : W := ⟨0x12e100104,0xffffff000000000fff000000,0x2d12d12d12d12d12d12d12d1,0xd2ed2e000000000d2e000000,0xd2ed2e2d12d12d1d2e2d12d1,0x40000000,0x0,0x40000000⟩
set_option maxRecDepth 100000 in
def v29 : W := ⟨0x22e200208,0xffffff000000000000fff000,0x4e84e84e84e84e84e84e84e8,0xb17b17000000000000b17000,0xb17b174e84e84e84e8b174e8,0x40000,0x0,0x40000⟩
set_option maxRecDepth 100000 in
def v30 : W := ⟨0x82e800820,0xfffffffff000fff000000000,0x8c28c28c28c28c28c28c28c2,0x73d73d73d00073d000000000,0x73d73d73d8c273d8c28c28c2,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v31 : W := ⟨0x186180186,0xfff000fff000fff000fff,0x355355355355355355355355,0xcaa000caa000caa000caa,0x355caa355caa355caa355caa,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v32 : W := ⟨0x28a28028a,0xfff000000fff000000ffffff,0x56c56c56c56c56c56c56c56c,0xa93000000a93000000a93a93,0xa9356c56ca9356c56ca93a93,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v33 : W := ⟨0x8a28808a2,0xfffffffff000000fff,0x9c69c69c69c69c69c69c69c6,0x639639639000000639,0x9c69c66396396399c69c6639,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v34 : W := ⟨0x30c30030c,0xffffff000000000ffffff000,0x639639639639639639639639,0x9c69c60000000009c69c6000,0x9c69c66396396399c69c6639,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v35 : W := ⟨0x924900924,0xffffff000ffffff000000,0xa93a93a93a93a93a93a93a93,0x56c56c00056c56c000000,0xa9356c56ca9356c56ca93a93,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v36 : W := ⟨0xa28a00a28,0xfff000fff000fff000fff000,0xcaacaacaacaacaacaacaacaa,0x355000355000355000355000,0x355caa355caa355caa355caa,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def B4 : List St := [⟨0xbae,0x20861860861860,[v9,w0,w2,w3,w5,w6,w7,w8]⟩,⟨0xbae,0x21860861860860,[v9,w1,w2,w3,w5,w6,w7,w8]⟩,⟨0xbae,0x20860860860860,[v9,w0,w1,w2,w3,w5,w6,w7,w8]⟩,⟨0xb8002e,0x20861860861860,[v10,w0,w1,w3,w5,w6,w7,w8]⟩,⟨0xb8002e,0x21821861861820,[v10,w2,w1,w3,w5,w6,w7,w8]⟩,⟨0xb8002e,0x20821860861820,[v10,w0,w2,w1,w3,w5,w6,w7,w8]⟩,⟨0x2e00002e,0x20861860861860,[v11,w0,w1,w2,w5,w6,w7,w8]⟩,⟨0x2e00002e,0x21861821821860,[v11,w3,w1,w2,w5,w6,w7,w8]⟩,⟨0x2e00002e,0x20861820821860,[v11,w0,w3,w1,w2,w5,w6,w7,w8]⟩,⟨0x820800ae,0x20861860861860,[v12,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0x10410012e,0x21861861861860,[v13,w1,w2,w3,w5,w7,w8]⟩,⟨0x10410012e,0x20861860861860,[v13,w0,w1,w2,w3,w5,w7,w8]⟩,⟨0x10410012e,0x21860821861860,[v13,w6,w1,w2,w3,w5,w7,w8]⟩,⟨0x10410012e,0x20860820861860,[v13,w0,w6,w1,w2,w3,w5,w7,w8]⟩,⟨0x20820022e,0x20861860861860,[v14,w0,w1,w2,w3,w5,w6,w8]⟩,⟨0x82080082e,0x21861861861860,[v15,w1,w2,w3,w5,w6,w7]⟩,⟨0x82080082e,0x20861860861860,[v15,w0,w1,w2,w3,w5,w6,w7]⟩,⟨0x82080082e,0x21861861860820,[v15,w8,w1,w2,w3,w5,w6,w7]⟩,⟨0x82080082e,0x20861860860820,[v15,w0,w8,w1,w2,w3,w5,w6,w7]⟩,⟨0xb80b80,0x21860861860860,[v16,w1,w0,w3,w5,w6,w7,w8]⟩,⟨0xb80b80,0x21821861861820,[v16,w2,w0,w3,w5,w6,w7,w8]⟩,⟨0xb80b80,0x21820861860820,[v16,w1,w2,w0,w3,w5,w6,w7,w8]⟩,⟨0x2e000b80,0x21860861860860,[v17,w1,w0,w2,w5,w6,w7,w8]⟩,⟨0x2e000b80,0x21861821821860,[v17,w3,w0,w2,w5,w6,w7,w8]⟩,⟨0x2e000b80,0x21860821820860,[v17,w1,w3,w0,w2,w5,w6,w7,w8]⟩,⟨0x82080b82,0x21861861861860,[v18,w0,w2,w3,w6,w7,w8]⟩,⟨0x82080b82,0x21860861860860,[v18,w1,w0,w2,w3,w6,w7,w8]⟩,⟨0x82080b82,0x20821861861860,[v18,w5,w0,w2,w3,w6,w7,w8]⟩,⟨0x82080b82,0x20820861860860,[v18,w1,w5,w0,w2,w3,w6,w7,w8]⟩,⟨0x104100b84,0x21860861860860,[v19,w1,w0,w2,w3,w5,w7,w8]⟩,⟨0x208200b88,0x21861861861860,[v20,w0,w2,w3,w5,w6,w8]⟩,⟨0x208200b88,0x21860861860860,[v20,w1,w0,w2,w3,w5,w6,w8]⟩,⟨0x208200b88,0x21861860821860,[v20,w7,w0,w2,w3,w5,w6,w8]⟩,⟨0x208200b88,0x21860860820860,[v20,w1,w7,w0,w2,w3,w5,w6,w8]⟩,⟨0x820800ba0,0x21860861860860,[v21,w1,w0,w2,w3,w5,w6,w7]⟩,⟨0x2eb80000,0x21821861861820,[v22,w2,w0,w1,w5,w6,w7,w8]⟩,⟨0x2eb80000,0x21861821821860,[v22,w3,w0,w1,w5,w6,w7,w8]⟩,⟨0x2eb80000,0x21821821821820,[v22,w2,w3,w0,w1,w5,w6,w7,w8]⟩,⟨0x82b80082,0x21821861861820,[v23,w2,w0,w1,w3,w6,w7,w8]⟩,⟨0x104b80104,0x21861861861860,[v24,w0,w1,w3,w5,w7,w8]⟩,⟨0x104b80104,0x21821861861820,[v24,w2,w0,w1,w3,w5,w7,w8]⟩,⟨0x104b80104,0x21860821861860,[v24,w6,w0,w1,w3,w5,w7,w8]⟩,⟨0x104b80104,0x21820821861820,[v24,w2,w6,w0,w1,w3,w5,w7,w8]⟩,⟨0x208b80208,0x21861861861860,[v25,w0,w1,w3,w5,w6,w8]⟩,⟨0x208b80208,0x21821861861820,[v25,w2,w0,w1,w3,w5,w6,w8]⟩,⟨0x208b80208,0x21861860821860,[v25,w7,w0,w1,w3,w5,w6,w8]⟩,⟨0x208b80208,0x21821860821820,[v25,w2,w7,w0,w1,w3,w5,w6,w8]⟩,⟨0x820b80820,0x21821861861820,[v26,w2,w0,w1,w3,w5,w6,w7]⟩,⟨0xae080082,0x21861861861860,[v27,w0,w1,w2,w6,w7,w8]⟩,⟨0xae080082,0x21861821821860,[v27,w3,w0,w1,w2,w6,w7,w8]⟩,⟨0xae080082,0x20821861861860,[v27,w5,w0,w1,w2,w6,w7,w8]⟩,⟨0xae080082,0x20821821821860,[v27,w3,w5,w0,w1,w2,w6,w7,w8]⟩,⟨0x12e100104,0x21861821821860,[v28,w3,w0,w1,w2,w5,w7,w8]⟩,⟨0x22e200208,0x21861821821860,[v29,w3,w0,w1,w2,w5,w6,w8]⟩,⟨0x82e800820,0x21861861861860,[v30,w0,w1,w2,w5,w6,w7]⟩,⟨0x82e800820,0x21861821821860,[v30,w3,w0,w1,w2,w5,w6,w7]⟩,⟨0x82e800820,0x21861861860820,[v30,w8,w0,w1,w2,w5,w6,w7]⟩,⟨0x82e800820,0x21861821820820,[v30,w3,w8,w0,w1,w2,w5,w6,w7]⟩,⟨0x186180186,0x20821861861860,[v31,w5,w0,w1,w2,w3,w7,w8]⟩,⟨0x186180186,0x21860821861860,[v31,w6,w0,w1,w2,w3,w7,w8]⟩,⟨0x186180186,0x20820821861860,[v31,w5,w6,w0,w1,w2,w3,w7,w8]⟩,⟨0x28a28028a,0x20821861861860,[v32,w5,w0,w1,w2,w3,w6,w8]⟩,⟨0x28a28028a,0x21861860821860,[v32,w7,w0,w1,w2,w3,w6,w8]⟩,⟨0x28a28028a,0x20821860821860,[v32,w5,w7,w0,w1,w2,w3,w6,w8]⟩,⟨0x8a28808a2,0x20821861861860,[v33,w5,w0,w1,w2,w3,w6,w7]⟩,⟨0x8a28808a2,0x21861861860820,[v33,w8,w0,w1,w2,w3,w6,w7]⟩,⟨0x8a28808a2,0x20821861860820,[v33,w5,w8,w0,w1,w2,w3,w6,w7]⟩,⟨0x30c30030c,0x21860821861860,[v34,w6,w0,w1,w2,w3,w5,w8]⟩,⟨0x30c30030c,0x21861860821860,[v34,w7,w0,w1,w2,w3,w5,w8]⟩,⟨0x30c30030c,0x21860820821860,[v34,w6,w7,w0,w1,w2,w3,w5,w8]⟩,⟨0x924900924,0x21860821861860,[v35,w6,w0,w1,w2,w3,w5,w7]⟩,⟨0x924900924,0x21861861860820,[v35,w8,w0,w1,w2,w3,w5,w7]⟩,⟨0x924900924,0x21860821860820,[v35,w6,w8,w0,w1,w2,w3,w5,w7]⟩,⟨0xa28a00a28,0x21861860821860,[v36,w7,w0,w1,w2,w3,w5,w6]⟩,⟨0xa28a00a28,0x21861861860820,[v36,w8,w0,w1,w2,w3,w5,w6]⟩,⟨0xa28a00a28,0x21861860820820,[v36,w7,w8,w0,w1,w2,w3,w5,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB4 : ([s4] : List St).flatMap (kidsLB 50175937454 79228162514264337593543950335 9150170671482912 9) = B4 := rfl
set_option maxRecDepth 100000 in
def fB4 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def v37 : W := ⟨0xbaeb80b80,0xffffffffffffffffff000000,0xffcffcffcffcffcffcffcffc,0x3003003003003003000000,0x3003003003003003ffcffc,0x0,0x1000001000000,0x1000001000000⟩
set_option maxRecDepth 100000 in
def v38 : W := ⟨0xbaeb8002e,0xffffffffffff000000ffffff,0xff3ff3ff3ff3ff3ff3ff3ff3,0xc00c00c00c00000000c00c,0xc00c00c00cff3ff300c00c,0x0,0x1000001000,0x1000001000⟩
set_option maxRecDepth 100000 in
def v39 : W := ⟨0xbae000bae,0xffffff000000ffffffffffff,0xfcffcffcffcffcffcffcffcf,0x30030000000030030030030,0x30030fcffcf030030030030,0x0,0x40000000040,0x40000000040⟩
set_option maxRecDepth 100000 in
def v40 : W := ⟨0xb80b80bae,0xffffffffffffffffff,0xf3ff3ff3ff3ff3ff3ff3ff3f,0xc00c00c00c00c00c0,0xf3ff3f0c00c00c00c00c00c0,0x0,0x40040000,0x40040000⟩
set_option maxRecDepth 100000 in
def v41 : W := ⟨0xb2cb00b2c,0xfffffffff000fffffffff000,0xebbebbebbebbebbebbebbebb,0x144144144000144144144000,0x144144144ebb144144144ebb,0x0,0x1040000000000,0x1040000000000⟩
set_option maxRecDepth 100000 in
def v42 : W := ⟨0xaaaa80aaa,0xfff000fffffffff000ffffff,0xdeedeedeedeedeedeedeedee,0x211000211211211000211211,0x211dee211211211dee211211,0x0,0x1040000000,0x1040000000⟩
set_option maxRecDepth 100000 in
def v43 : W := ⟨0x9a69809a6,0xfffffffffffffff000fff,0xbd7bd7bd7bd7bd7bd7bd7bd7,0x428428428428428000428,0xbd7428428428428428bd7428,0x0,0x1040000,0x1040000⟩
set_option maxRecDepth 100000 in
def v44 : W := ⟨0x38e38038e,0xffffff000fff000fffffffff,0x77d77d77d77d77d77d77d77d,0x882882000882000882882882,0x88288277d88277d882882882,0x0,0x1040,0x1040⟩
set_option maxRecDepth 100000 in
def U4 : List St := [⟨0xbaeb80b80,0x20861860861860,[v37,w1,w2,w3,w5,w6,w7,w8]⟩,⟨0xbaeb8002e,0x21860861860860,[v38,w0,w2,w3,w5,w6,w7,w8]⟩,⟨0xbae000bae,0x21821861861820,[v39,w0,w1,w3,w5,w6,w7,w8]⟩,⟨0xb80b80bae,0x21861821821860,[v40,w0,w1,w2,w5,w6,w7,w8]⟩,⟨0xb2cb00b2c,0x20821861861860,[v41,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0xaaaa80aaa,0x21860821861860,[v42,w0,w1,w2,w3,w5,w7,w8]⟩,⟨0x9a69809a6,0x21861860821860,[v43,w0,w1,w2,w3,w5,w6,w8]⟩,⟨0x38e38038e,0x21861861860820,[v44,w0,w1,w2,w3,w5,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqU4 : ([s4] : List St).flatMap (kidsLU 50175937454 79228162514264337593543950335 9150170671482912 9) = U4 := rfl
set_option maxRecDepth 100000 in
def fU4 (s : St) := !noptF 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a4 : (((B0.drop 4).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a8 : (((B0.drop 8).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a16 : (((B0.drop 16).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a20 : (((B0.drop 20).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a24 : (((B0.drop 24).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a28 : (((B0.drop 28).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a32 : (((B0.drop 32).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a36 : (((B0.drop 36).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a40 : (((B0.drop 40).take 4).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a44 : (((B0.drop 44).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 4 cB0a0
  apply all_next _ _ 4 4 cB0a4
  apply all_next _ _ 8 4 cB0a8
  apply all_next _ _ 12 4 cB0a12
  apply all_next _ _ 16 4 cB0a16
  apply all_next _ _ 20 4 cB0a20
  apply all_next _ _ 24 4 cB0a24
  apply all_next _ _ 28 4 cB0a28
  apply all_next _ _ 32 4 cB0a32
  apply all_next _ _ 36 4 cB0a36
  apply all_next _ _ 40 4 cB0a40
  apply all_next _ _ 44 1 cB0a44
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 45 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a4 : (((U0.drop 4).take 3).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 4 cU0a0
  apply all_next _ _ 4 3 cU0a4
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 7 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a4 : (((B1.drop 4).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a8 : (((B1.drop 8).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a12 : (((B1.drop 12).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a16 : (((B1.drop 16).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a20 : (((B1.drop 20).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a24 : (((B1.drop 24).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a28 : (((B1.drop 28).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a32 : (((B1.drop 32).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a36 : (((B1.drop 36).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a40 : (((B1.drop 40).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a44 : (((B1.drop 44).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 4 cB1a0
  apply all_next _ _ 4 4 cB1a4
  apply all_next _ _ 8 4 cB1a8
  apply all_next _ _ 12 4 cB1a12
  apply all_next _ _ 16 4 cB1a16
  apply all_next _ _ 20 4 cB1a20
  apply all_next _ _ 24 4 cB1a24
  apply all_next _ _ 28 4 cB1a28
  apply all_next _ _ 32 4 cB1a32
  apply all_next _ _ 36 4 cB1a36
  apply all_next _ _ 40 4 cB1a40
  apply all_next _ _ 44 1 cB1a44
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 45 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a4 : (((U1.drop 4).take 3).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  apply all_next _ _ 4 3 cU1a4
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 7 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a0 : (((B2.drop 0).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a4 : (((B2.drop 4).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a8 : (((B2.drop 8).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a12 : (((B2.drop 12).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a16 : (((B2.drop 16).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a20 : (((B2.drop 20).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a24 : (((B2.drop 24).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a28 : (((B2.drop 28).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a32 : (((B2.drop 32).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a36 : (((B2.drop 36).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a40 : (((B2.drop 40).take 4).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB2a44 : (((B2.drop 44).take 1).all fB2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB2 : B2.all fB2 = true := by
  change (B2.drop 0).all fB2 = true
  apply all_next _ _ 0 4 cB2a0
  apply all_next _ _ 4 4 cB2a4
  apply all_next _ _ 8 4 cB2a8
  apply all_next _ _ 12 4 cB2a12
  apply all_next _ _ 16 4 cB2a16
  apply all_next _ _ 20 4 cB2a20
  apply all_next _ _ 24 4 cB2a24
  apply all_next _ _ 28 4 cB2a28
  apply all_next _ _ 32 4 cB2a32
  apply all_next _ _ 36 4 cB2a36
  apply all_next _ _ 40 4 cB2a40
  apply all_next _ _ 44 1 cB2a44
  rw [List.drop_eq_nil_of_le (show B2.length ≤ 45 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a0 : (((U2.drop 0).take 4).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU2a4 : (((U2.drop 4).take 3).all fU2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU2 : U2.all fU2 = true := by
  change (U2.drop 0).all fU2 = true
  apply all_next _ _ 0 4 cU2a0
  apply all_next _ _ 4 3 cU2a4
  rw [List.drop_eq_nil_of_le (show U2.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by
  have e := expand_refute 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 7 1 [s2] (by decide +kernel) hB2 hU2
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a0 : (((B3.drop 0).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a4 : (((B3.drop 4).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a8 : (((B3.drop 8).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a12 : (((B3.drop 12).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a16 : (((B3.drop 16).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a20 : (((B3.drop 20).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a24 : (((B3.drop 24).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a28 : (((B3.drop 28).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a32 : (((B3.drop 32).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a36 : (((B3.drop 36).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a40 : (((B3.drop 40).take 4).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB3a44 : (((B3.drop 44).take 1).all fB3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB3 : B3.all fB3 = true := by
  change (B3.drop 0).all fB3 = true
  apply all_next _ _ 0 4 cB3a0
  apply all_next _ _ 4 4 cB3a4
  apply all_next _ _ 8 4 cB3a8
  apply all_next _ _ 12 4 cB3a12
  apply all_next _ _ 16 4 cB3a16
  apply all_next _ _ 20 4 cB3a20
  apply all_next _ _ 24 4 cB3a24
  apply all_next _ _ 28 4 cB3a28
  apply all_next _ _ 32 4 cB3a32
  apply all_next _ _ 36 4 cB3a36
  apply all_next _ _ 40 4 cB3a40
  apply all_next _ _ 44 1 cB3a44
  rw [List.drop_eq_nil_of_le (show B3.length ≤ 45 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a0 : (((U3.drop 0).take 4).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU3a4 : (((U3.drop 4).take 3).all fU3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU3 : U3.all fU3 = true := by
  change (U3.drop 0).all fU3 = true
  apply all_next _ _ 0 4 cU3a0
  apply all_next _ _ 4 3 cU3a4
  rw [List.drop_eq_nil_of_le (show U3.length ≤ 7 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by
  have e := expand_refute 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 7 1 [s3] (by decide +kernel) hB3 hU3
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a1 : (((B4.drop 1).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a2 : (((B4.drop 2).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a3 : (((B4.drop 3).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a4 : (((B4.drop 4).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a5 : (((B4.drop 5).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a6 : (((B4.drop 6).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a7 : (((B4.drop 7).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a8 : (((B4.drop 8).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a9 : (((B4.drop 9).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a10 : (((B4.drop 10).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a11 : (((B4.drop 11).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a12 : (((B4.drop 12).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a13 : (((B4.drop 13).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a14 : (((B4.drop 14).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a15 : (((B4.drop 15).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a16 : (((B4.drop 16).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a17 : (((B4.drop 17).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a18 : (((B4.drop 18).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a19 : (((B4.drop 19).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a20 : (((B4.drop 20).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a21 : (((B4.drop 21).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a22 : (((B4.drop 22).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a23 : (((B4.drop 23).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a24 : (((B4.drop 24).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a25 : (((B4.drop 25).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a26 : (((B4.drop 26).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a27 : (((B4.drop 27).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a28 : (((B4.drop 28).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a29 : (((B4.drop 29).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a30 : (((B4.drop 30).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a31 : (((B4.drop 31).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a32 : (((B4.drop 32).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a33 : (((B4.drop 33).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a34 : (((B4.drop 34).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a35 : (((B4.drop 35).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a36 : (((B4.drop 36).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a37 : (((B4.drop 37).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a38 : (((B4.drop 38).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a39 : (((B4.drop 39).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a40 : (((B4.drop 40).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a41 : (((B4.drop 41).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a42 : (((B4.drop 42).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a43 : (((B4.drop 43).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a44 : (((B4.drop 44).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a45 : (((B4.drop 45).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a46 : (((B4.drop 46).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a47 : (((B4.drop 47).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a48 : (((B4.drop 48).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a49 : (((B4.drop 49).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a50 : (((B4.drop 50).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a51 : (((B4.drop 51).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a52 : (((B4.drop 52).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a53 : (((B4.drop 53).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a54 : (((B4.drop 54).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a55 : (((B4.drop 55).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a56 : (((B4.drop 56).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a57 : (((B4.drop 57).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a58 : (((B4.drop 58).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a59 : (((B4.drop 59).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a60 : (((B4.drop 60).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a61 : (((B4.drop 61).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a62 : (((B4.drop 62).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a63 : (((B4.drop 63).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a64 : (((B4.drop 64).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a65 : (((B4.drop 65).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a66 : (((B4.drop 66).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a67 : (((B4.drop 67).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a68 : (((B4.drop 68).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a69 : (((B4.drop 69).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a70 : (((B4.drop 70).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a71 : (((B4.drop 71).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a72 : (((B4.drop 72).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a73 : (((B4.drop 73).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a74 : (((B4.drop 74).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a75 : (((B4.drop 75).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 1 cB4a0
  apply all_next _ _ 1 1 cB4a1
  apply all_next _ _ 2 1 cB4a2
  apply all_next _ _ 3 1 cB4a3
  apply all_next _ _ 4 1 cB4a4
  apply all_next _ _ 5 1 cB4a5
  apply all_next _ _ 6 1 cB4a6
  apply all_next _ _ 7 1 cB4a7
  apply all_next _ _ 8 1 cB4a8
  apply all_next _ _ 9 1 cB4a9
  apply all_next _ _ 10 1 cB4a10
  apply all_next _ _ 11 1 cB4a11
  apply all_next _ _ 12 1 cB4a12
  apply all_next _ _ 13 1 cB4a13
  apply all_next _ _ 14 1 cB4a14
  apply all_next _ _ 15 1 cB4a15
  apply all_next _ _ 16 1 cB4a16
  apply all_next _ _ 17 1 cB4a17
  apply all_next _ _ 18 1 cB4a18
  apply all_next _ _ 19 1 cB4a19
  apply all_next _ _ 20 1 cB4a20
  apply all_next _ _ 21 1 cB4a21
  apply all_next _ _ 22 1 cB4a22
  apply all_next _ _ 23 1 cB4a23
  apply all_next _ _ 24 1 cB4a24
  apply all_next _ _ 25 1 cB4a25
  apply all_next _ _ 26 1 cB4a26
  apply all_next _ _ 27 1 cB4a27
  apply all_next _ _ 28 1 cB4a28
  apply all_next _ _ 29 1 cB4a29
  apply all_next _ _ 30 1 cB4a30
  apply all_next _ _ 31 1 cB4a31
  apply all_next _ _ 32 1 cB4a32
  apply all_next _ _ 33 1 cB4a33
  apply all_next _ _ 34 1 cB4a34
  apply all_next _ _ 35 1 cB4a35
  apply all_next _ _ 36 1 cB4a36
  apply all_next _ _ 37 1 cB4a37
  apply all_next _ _ 38 1 cB4a38
  apply all_next _ _ 39 1 cB4a39
  apply all_next _ _ 40 1 cB4a40
  apply all_next _ _ 41 1 cB4a41
  apply all_next _ _ 42 1 cB4a42
  apply all_next _ _ 43 1 cB4a43
  apply all_next _ _ 44 1 cB4a44
  apply all_next _ _ 45 1 cB4a45
  apply all_next _ _ 46 1 cB4a46
  apply all_next _ _ 47 1 cB4a47
  apply all_next _ _ 48 1 cB4a48
  apply all_next _ _ 49 1 cB4a49
  apply all_next _ _ 50 1 cB4a50
  apply all_next _ _ 51 1 cB4a51
  apply all_next _ _ 52 1 cB4a52
  apply all_next _ _ 53 1 cB4a53
  apply all_next _ _ 54 1 cB4a54
  apply all_next _ _ 55 1 cB4a55
  apply all_next _ _ 56 1 cB4a56
  apply all_next _ _ 57 1 cB4a57
  apply all_next _ _ 58 1 cB4a58
  apply all_next _ _ 59 1 cB4a59
  apply all_next _ _ 60 1 cB4a60
  apply all_next _ _ 61 1 cB4a61
  apply all_next _ _ 62 1 cB4a62
  apply all_next _ _ 63 1 cB4a63
  apply all_next _ _ 64 1 cB4a64
  apply all_next _ _ 65 1 cB4a65
  apply all_next _ _ 66 1 cB4a66
  apply all_next _ _ 67 1 cB4a67
  apply all_next _ _ 68 1 cB4a68
  apply all_next _ _ 69 1 cB4a69
  apply all_next _ _ 70 1 cB4a70
  apply all_next _ _ 71 1 cB4a71
  apply all_next _ _ 72 1 cB4a72
  apply all_next _ _ 73 1 cB4a73
  apply all_next _ _ 74 1 cB4a74
  apply all_next _ _ 75 1 cB4a75
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 76 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 4).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a4 : (((U4.drop 4).take 4).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 4 cU4a0
  apply all_next _ _ 4 4 cU4a4
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 8 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 50175937454 210241802 49965695652 79228162514264337593543950335 9150170671482912 7 1 [s4] (by decide +kernel) (eqB4.symm ▸ hB4) (eqU4.symm ▸ hU4)
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Ndd862508d937
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG50175937454k10 : SubRefute 50175937454 10 1 := Ndd862508d937.job.cert Ndd862508d937.valid (ball_cons subG783813550k9 (ball_cons subG15267267470k6 (ball_cons subG15270936590k6 (ball_cons subG40812153254k6 (ball_cons subG41449687424k6 (ball_cons subG45108169386k6 (ball_cons subG45812809770k6 (ball_cons subG47982840620k6 (ball_cons subG47994374912k6 ball_nil))))))))) Ndd862508d937.result
set_option maxRecDepth 100000 in
def jG16510910k9 : Job := ⟨0xfbefbe,0x8b690a,0x7086b4,0xfffffffffffffffffffffffff,0x820820820,0x8e38e2860,9,[(0xbaebae,9),(0xb80bae,8),(0x9a69a6,7),(0x1c71c,6),(0x38e38,6),(0xe38038,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG16510910k9 : SubRefute 0xfbefbe 9 1 := jG16510910k9.cert (by decide +kernel) (ball_cons subG12250030k8 (ball_cons subG12061614k7 (ball_cons subG10119590k6 (ball_cons subG116508k5 (ball_cons subG233016k5 (ball_cons subG14909496k5 ball_nil)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG238608384k5 : SubRefute 238608384 5 1 := Sym605.transfer [(1,4),(2,5),(3,6),(1,10),(2,11),(3,12),(7,16),(8,17),(9,18),(1,19),(2,20),(3,21),(13,14),(7,22),(8,23),(9,24),(1,8),(2,7),(3,9),(2,25),(1,26),(3,27)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG436314138k5 : SubRefute 436314138 5 1 := Sym605.transfer [(1,13),(2,4),(3,14),(2,15),(7,10),(8,11),(9,12),(7,16),(8,17),(9,18),(3,19),(7,3),(8,20),(9,21),(7,22),(8,23),(9,24),(7,25),(8,26),(9,27),(8,28),(9,8)] (B := 58254) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG58254k5
set_option maxRecDepth 100000 in
theorem subG443129856k5 : SubRefute 443129856 5 1 := Sym605.transfer [(2,5),(3,6),(4,7),(2,11),(3,12),(4,13),(8,17),(9,18),(10,19),(2,20),(3,21),(4,14),(4,22),(8,23),(9,24),(10,8),(2,25),(3,9),(4,10),(4,26),(3,27),(4,28)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
set_option maxRecDepth 100000 in
def jG511305630k9 : Job := ⟨0x1e79e79e,0xc09610a,0x12708694,0x7ffffffffffffffffffffffff,0x20820820820,0x238e38e38e1,9,[(0xe38038e,8),(0xe38e,6),(0x1c71c,6),(0xe38e000,6),(0x1a01a01a,6),(0x1a69a000,6),(0x1c01c01c,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG511305630k9 : SubRefute 0x1e79e79e 9 1 := jG511305630k9.cert (by decide +kernel) (ball_cons subG238551950k7 (ball_cons subG58254k5 (ball_cons subG116508k5 (ball_cons subG238608384k5 (ball_cons subG436314138k5 (ball_cons subG443129856k5 (ball_cons subG469876764k5 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG64440487680k5 : SubRefute 64440487680 5 1 := Sym605.transfer [(0,2),(1,5),(0,8),(3,11),(4,12),(1,13),(6,14),(7,15),(0,27),(9,28),(10,25),(3,24),(4,16),(1,17),(6,3),(7,4),(7,1),(7,0),(20,9),(21,10),(22,7),(23,6),(23,20),(26,22),(26,23),(30,32),(31,35),(30,33),(30,34),(30,31)] (B := 29444015835) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG29444015835k5
set_option maxRecDepth 100000 in
def jG64440487740k8 : Job := ⟨0xf00f3cf3c,0x834908,0xf00708634,0x7ffffffffffffffffffffff,0x820820,0x8a28a2,8,[(0xf00f3cf00,6),(0x1c71c,6),(0xb00b2c,6),(0xe38038,6)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG64440487740k8 : SubRefute 0xf00f3cf3c 8 1 := jG64440487740k8.cert (by decide +kernel) (ball_cons subG64440487680k5 (ball_cons subG116508k5 (ball_cons subG11537196k5 (ball_cons subG14909496k5 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG50164067200k7 : SubRefute 50164067200 7 1 := Sym605.transfer [(0,1),(0,5),(2,7),(3,11),(4,13),(0,17),(6,19),(2,10),(8,6),(2,23),(3,8),(12,24),(4,16),(14,12),(4,25),(0,14),(18,26),(3,27),(20,28),(21,29),(22,30),(2,31),(0,32),(18,0),(20,33),(21,2),(22,34),(21,22),(20,21),(20,35)] (B := 7722845) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG7722845k7
set_option maxRecDepth 100000 in
theorem subG47994552320k6 : SubRefute 47994552320 6 1 := Sym605.transfer [(0,1),(0,2),(0,7),(3,8),(4,12),(5,13),(6,14),(0,15),(3,16),(9,17),(10,19),(11,20),(4,24),(5,25),(0,18),(3,26),(9,0),(9,27),(10,28),(11,9),(22,29),(23,3),(4,30),(5,31),(23,11),(10,32),(22,5),(4,33),(22,34),(4,22),(4,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG15270993920k6 : SubRefute 15270993920 6 1 := Sym605.transfer [(0,1),(0,2),(0,7),(3,8),(4,12),(5,13),(6,14),(0,15),(3,16),(9,17),(10,19),(11,20),(4,24),(5,0),(5,18),(3,25),(9,26),(5,27),(10,3),(11,9),(22,28),(23,29),(4,30),(10,5),(10,23),(22,31),(10,32),(4,33),(22,4)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG704817792k5 : SubRefute 704817792 5 1 := Sym605.transfer [(2,5),(3,6),(4,7),(2,11),(3,12),(4,10),(8,13),(4,17),(2,8),(3,18),(2,16),(14,19),(2,20),(4,14),(3,21),(4,22),(2,23),(3,24),(4,25),(2,26),(3,27),(2,28),(2,29)] (B := 116508) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG116508k5
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N1600ebf700c3
set_option maxRecDepth 100000 in
def job : Job := ⟨0xbaebaeb80,0xc8a6900,0xba2308280,0x7ffffffffffffffffffffffff,0x20820820820,0x238a28a1860,9,[(0x2ebaeb80,9),(0x2eb80b80,8),(0xbae02eb80,8),(0x9a6980980,7),(0xb2cb2c000,7),(0x38e38e000,7),(0x2a02aa80,6)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0xb80,0x3fffff,0x300600c0180300600c01803,0x3fe7fc,0x300600c0180300600ffe7fc,0x41000000,0x0,0x41000000⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0x2e000,0x7fffffffc00000,0x40080100200400801002004,0x7fbff7fec00000,0x4008010027fbff7fec02004,0x40040,0x0,0x40040⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0xb80000,0x1fffff80000000000000,0x180300600c0180300600c018,0x1f9ff380000000000000,0x18031f9ff38180300600c018,0x1000001000,0x0,0x1000001000⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0x2e000000,0x7ffffe0000000000000000000,0x600c0180300600c018030060,0x79ff3e0000000000000000000,0x79ff3e180300600c018030060,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0xb80000000,0x0,0x780f01e03c0780f01e03c0780,0x0,0x780f01e03c0780f01e03c0780,0x1000000041,0x0,0x1000000041⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x82082080,0x3ff800001ffc00000,0xa1142284508a1142284508a1,0x3af000001d7800000,0xa1142287af0a1143d78508a1,0x1000000,0x0,0x1000000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x104104100,0xffe00000000ffe000007ff,0x1082104208410821042084108,0xdee00000000dee000006f7,0x108dee42084108dee420846f7,0x1000000000,0x0,0x1000000000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x208208200,0x7ff0000000000000000000000,0x21642c8590b21642c8590b216,0x5e90000000000000000000000,0x5e942c8590b21642c8590b216,0x40000,0x0,0x40000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x820820800,0x1ffc007ff000003ff800,0x4408811022044088110220440,0xefc003bf000001df800,0x440880efe203bf881101dfc40,0x40000000,0x0,0x40000000⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x21860820820,[w0,w1,w2,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x21820860820,[w0,w1,w2,w3,w5,w6,w8]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x22820820820,[w0,w1,w2,w3,w5,w7,w8]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x21821820820,[w0,w1,w2,w3,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x21820820820,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
def B4 := ([s4] : List St).flatMap (kidsLB 50176125824 633825300114114700748351602687 2233928386592 8)
set_option maxRecDepth 100000 in
def fB4 (s : St) := !noptF 50176125824 210397440 49965728384 633825300114114700748351602687 2233928386592 8 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U4 := ([s4] : List St).flatMap (kidsLU 50176125824 633825300114114700748351602687 2233928386592 8)
set_option maxRecDepth 100000 in
def fU4 (s : St) := !noptF 50176125824 210397440 49965728384 633825300114114700748351602687 2233928386592 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 3).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a3 : (((B4.drop 3).take 3).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a6 : (((B4.drop 6).take 3).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a9 : (((B4.drop 9).take 3).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a12 : (((B4.drop 12).take 2).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 3 cB4a0
  apply all_next _ _ 3 3 cB4a3
  apply all_next _ _ 6 3 cB4a6
  apply all_next _ _ 9 3 cB4a9
  apply all_next _ _ 12 2 cB4a12
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 14 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 3).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 3 cU4a0
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 50176125824 210397440 49965728384 633825300114114700748351602687 2233928386592 6 1 [s4] (by decide +kernel) hB4 hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N1600ebf700c3
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG50176125824k9 : SubRefute 50176125824 9 1 := N1600ebf700c3.job.cert N1600ebf700c3.valid (ball_cons subG784001920k8 (ball_cons subG783813504k7 (ball_cons subG50164067200k7 (ball_cons subG41449687424k6 (ball_cons subG47994552320k6 (ball_cons subG15270993920k6 (ball_cons subG704817792k5 ball_nil))))))) N1600ebf700c3.result
set_option maxRecDepth 100000 in
theorem subG32715694110k7 : SubRefute 32715694110 7 1 := Sym605.transfer [(0,2),(0,7),(3,19),(4,25),(5,3),(6,8),(0,9),(6,12),(0,13),(10,14),(11,15),(6,16),(10,6),(11,18),(10,24),(11,20),(5,21),(11,26),(5,27),(22,30),(23,31),(10,32),(4,5),(4,23),(28,29),(28,33),(22,34),(28,22)] (B := 869010675) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG869010675k7
set_option maxRecDepth 100000 in
def jG32715696030k8 : Job := ⟨0x79e01e79e,0xc01610a,0x792008694,0xffffffffffffffffffffffff,0x20,0x20,8,[(0x79e01e01e,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG32715696030k8 : SubRefute 0x79e01e79e 8 1 := jG32715696030k8.cert (by decide +kernel) (ball_cons subG32715694110k7 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG664697319k9 : Job := ⟨0x279e79e7,0x58a7943,0x221400a4,0x7ffffffffffffffffffffff,0x820,0x820,9,[(0x279c09e7,9),(0x279e7027,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG664697319k9 : SubRefute 0x279e79e7 9 1 := jG664697319k9.cert (by decide +kernel) (ball_cons subG664537575k8 (ball_cons subG664694823k8 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG12513327k7 : SubRefute 12513327 7 1 := Sym605.transfer [(0,1),(2,4),(2,5),(6,11),(7,17),(8,18),(9,19),(10,20),(6,21),(12,13),(14,16),(14,22),(7,14),(8,7),(9,6),(8,23)] (B := 128991) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG128991k7
set_option maxRecDepth 100000 in
theorem subG11274987k6 : SubRefute 11274987 6 1 := Sym605.transfer [(0,6),(1,11),(2,3),(2,8),(5,7),(2,9),(19,23),(20,21)] (B := 10226151) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG10226151k6
set_option maxRecDepth 100000 in
theorem subG11799405k6 : SubRefute 11799405 6 1 := Sym605.transfer [(0,1),(2,4),(2,5),(6,13),(7,6),(8,16),(9,15),(10,11),(10,14),(7,17),(10,18),(9,19),(8,20),(7,21),(10,7),(9,22),(8,10),(8,9),(8,23)] (B := 124830) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG124830k6
set_option maxRecDepth 100000 in
def jG12516335k9 : Job := ⟨0xbefbef,0x8a794b,0x3482a4,0xffffffffffffffffffffffff,0x20820820820,0x228a1861860,9,[(0xbaebae,9),(0x3cf3cf,8),(0x9e79e7,8),(0x2fbef,8),(0xbef02f,8),(0xac0aeb,7),(0xb40b6d,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG12516335k9 : SubRefute 0xbefbef 9 1 := jG12516335k9.cert (by decide +kernel) (ball_cons subG12250030k8 (ball_cons subG3994575k7 (ball_cons subG10385895k7 (ball_cons subG195567k7 (ball_cons subG12513327k7 (ball_cons subG11274987k6 (ball_cons subG11799405k6 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG255651855k8 : SubRefute 255651855 8 1 := Sym605.transfer [(0,12),(1,0),(2,18),(3,6),(4,2),(5,4),(3,8),(7,10),(3,14),(9,16),(7,20),(11,22),(1,13),(3,19),(15,7),(9,24),(17,25),(5,15),(5,21),(5,9),(11,26),(23,27),(5,17),(11,23)] (B := 11451115) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG11451115k8
set_option maxRecDepth 100000 in
theorem subG15267323918k6 : SubRefute 15267323918 6 1 := Sym605.transfer [(0,2),(1,0),(1,18),(3,6),(4,3),(5,8),(4,9),(7,12),(5,13),(4,14),(10,15),(11,16),(7,17),(5,1),(4,19),(10,7),(11,20),(10,21),(5,24),(4,25),(11,26),(10,27),(22,28),(23,29),(5,30),(4,5),(11,23),(10,11),(22,31),(10,32),(4,33),(22,4),(10,22)] (B := 13372659) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG13372659k6
set_option maxRecDepth 100000 in
theorem subG7635468295k6 : SubRefute 7635468295 6 1 := Sym605.transfer [(0,6),(1,0),(2,18),(3,1),(4,2),(5,7),(3,8),(5,12),(3,13),(9,14),(10,15),(11,16),(5,17),(3,19),(9,20),(10,24),(11,25),(5,26),(4,9),(4,21),(4,27),(22,28),(23,29),(10,11),(10,5),(10,23),(4,30),(22,31),(10,32),(4,10),(22,4)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG11998638080k6 : SubRefute 11998638080 6 1 := Sym605.transfer [(0,1),(0,2),(0,7),(3,8),(4,12),(5,13),(6,14),(0,15),(3,16),(9,17),(10,19),(11,20),(4,6),(5,0),(4,24),(5,18),(3,25),(9,26),(5,9),(10,3),(11,27),(22,28),(23,29),(4,11),(10,5),(10,30),(4,23),(22,31),(4,32),(22,4),(22,33)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
def jG16361779215k9 : Job := ⟨0x3cf3cf00f,0xd08700b,0x3c2348004,0xfffffffffffffffffffffffff,0x20820820820,0x228a28a28a0,9,[(0xf3cf00f,9),(0x3c03cf00f,7),(0x71c7007,7),(0xb2cb00b,7),(0x38e00e00e,7),(0x1c71c0007,7),(0x2cb2cb000,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG16361779215k9 : SubRefute 0x3cf3cf00f 9 1 := jG16361779215k9.cert (by decide +kernel) (ball_cons subG255651855k8 (ball_cons subG16110120975k6 (ball_cons subG119304199k6 (ball_cons subG187478027k6 (ball_cons subG15267323918k6 (ball_cons subG7635468295k6 (ball_cons subG11998638080k6 ball_nil))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG46182173419k7 : SubRefute 46182173419 7 1 := Sym605.transfer [(1,6),(3,24),(4,3),(5,18),(9,25),(10,9),(11,19),(21,29),(22,21),(4,26),(10,27),(4,30),(10,31),(28,32),(22,33),(28,34),(22,28),(22,35)] (B := 869010675) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG869010675k7
set_option maxRecDepth 100000 in
theorem subG45097331370k6 : SubRefute 45097331370 6 1 := Sym605.transfer [(0,1),(0,11),(3,23),(4,7),(6,8),(4,9),(6,12),(4,21),(10,13),(0,3),(6,14),(10,6),(10,15),(10,18),(17,0),(10,17),(4,24),(22,25),(10,26),(4,27),(22,28),(10,29),(4,30),(22,31),(10,32),(4,33),(22,10),(22,34),(4,22),(4,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG37590141155k6 : SubRefute 37590141155 6 1 := Sym605.transfer [(1,6),(4,8),(5,18),(4,9),(4,12),(10,13),(11,19),(4,14),(10,15),(4,16),(10,17),(4,20),(10,21),(4,24),(10,25),(22,26),(4,27),(10,28),(22,29),(4,30),(10,31),(22,32),(22,33),(22,34),(22,35)] (B := 13372659) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG13372659k6
set_option maxRecDepth 100000 in
theorem subG44034330665k6 : SubRefute 44034330665 6 1 := Sym605.transfer [(0,11),(3,23),(4,7),(6,8),(4,12),(6,13),(9,14),(10,15),(0,16),(4,6),(4,17),(9,19),(10,18),(0,20),(4,0),(10,9),(10,24),(4,25),(22,26),(10,27),(4,28),(22,29),(10,30),(4,31),(22,32),(4,33),(22,34),(4,22),(4,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nf62e50d8c98d
set_option maxRecDepth 100000 in
def job : Job := ⟨0xac0aebaeb,0x8a384b,0xac02482a0,0xfffffffffffffffffffffffff,0x20820820,0x228a2860,9,[(0xaebaeb,9),(0xac0ac0aeb,8),(0xa8002aaaa,7),(0x8c08c08e3,7),(0xa40a69029,7)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x2b,0x3fffffff,0x40100401004010040100401,0x3feffbfe,0x4010040100401007feffbfe,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xac0,0x3ffffc0000000,0x180601806018060180601806,0x3f9fe40000000,0x18060180601bf9fe40601806,0x1000000,0x0,0x1000000⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0x2b000,0xfffffffc000000000000,0x200802008020080200802008,0xfdff7fdc000000000000,0x2008fdff7fdc080200802008,0x40040,0x0,0x40040⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0xac0000,0xfffff00000000000000000000,0xc0300c0300c0300c0300c030,0xf3fcf00000000000000000000,0xf3fcf0c0300c0300c0300c030,0x1000,0x0,0x1000⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0xac0000000,0x0,0xf03c0f03c0f03c0f03c0f03c0,0x0,0xf03c0f03c0f03c0f03c0f03c0,0x1,0x0,0x1⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x40041041,0xffc00ffc00003ff,0x1405014050140501405014050,0xebc00ebc00003af,0x1405014050ebc50ebc50143af,0x1000,0x0,0x1000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x80082082,0x3ff003ff0000000000ffc00,0x2088220882208822088220882,0x37d0037d0000000000df400,0x20b7d20b7d2088220882df482,0x1000000,0x0,0x1000000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x200208208,0x3ff00000,0x4b12c4b12c4b12c4b12c4b12c,0x2d300000,0x4b12c4b12c4b12c4b2d34b12c,0x40000,0x0,0x40000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x800820820,0xffc00ffc00003ff0000000000,0x8060180601806018060180601,0x7f8007f800001fe0000000000,0x7fa017fa01805fe8060180601,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x20820820,[w0,w1,w2,w3,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x20860820,[w0,w1,w2,w3,w5,w6,w8]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x21820820,[w0,w1,w2,w3,w5,w7,w8]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x20821820,[w0,w1,w2,w3,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x20820820,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
def B1 := ([s1] : List St).flatMap (kidsLB 46182349547 1267650600228229401496703205375 545392672 8)
set_option maxRecDepth 100000 in
def fB1 (s : St) := !noptF 46182349547 9058379 46173291168 1267650600228229401496703205375 545392672 8 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U1 := ([s1] : List St).flatMap (kidsLU 46182349547 1267650600228229401496703205375 545392672 8)
set_option maxRecDepth 100000 in
def fU1 (s : St) := !noptF 46182349547 9058379 46173291168 1267650600228229401496703205375 545392672 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a4 : (((B1.drop 4).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a8 : (((B1.drop 8).take 4).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 4 cB1a0
  apply all_next _ _ 4 4 cB1a4
  apply all_next _ _ 8 4 cB1a8
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 12 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 3).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 3 cU1a0
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 46182349547 9058379 46173291168 1267650600228229401496703205375 545392672 6 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nf62e50d8c98d
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG46182349547k9 : SubRefute 46182349547 9 1 := Nf62e50d8c98d.job.cert Nf62e50d8c98d.valid (ball_cons subG11451115k8 (ball_cons subG46182173419k7 (ball_cons subG45097331370k6 (ball_cons subG37590141155k6 (ball_cons subG44034330665k6 ball_nil))))) Nf62e50d8c98d.result
set_option maxRecDepth 100000 in
theorem subG38177341475k6 : SubRefute 38177341475 6 1 := Sym605.transfer [(1,6),(2,1),(3,2),(4,7),(5,18),(3,8),(4,12),(3,13),(9,14),(10,15),(11,16),(4,17),(3,19),(9,20),(10,24),(11,25),(4,26),(3,11),(9,27),(21,28),(22,29),(10,3),(10,9),(4,30),(10,31),(21,32),(22,21),(22,33),(22,34),(22,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG45801971754k6 : SubRefute 45801971754 6 1 := Sym605.transfer [(0,1),(0,6),(3,0),(4,7),(5,18),(3,8),(4,12),(3,13),(9,14),(10,15),(11,16),(4,17),(3,11),(9,19),(10,5),(3,20),(4,23),(10,24),(9,25),(3,26),(21,27),(22,28),(4,29),(10,30),(3,31),(21,3),(22,32),(4,21),(10,33),(4,10),(22,34),(22,35)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
def jG46903767083k9 : Job := ⟨0xaebaeb02b,0x98a300b,0xae2248020,0xfffffffffffffffffffffffff,0x20820820,0x228a28a0,9,[(0x2baeb02b,9),(0xa40a69029,7),(0x8e38c0023,7),(0x2cb2cb000,7),(0xaaa02a02a,7)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG46903767083k9 : SubRefute 0xaebaeb02b 9 1 := jG46903767083k9.cert (by decide +kernel) (ball_cons subG732868651k8 (ball_cons subG44034330665k6 (ball_cons subG38177341475k6 (ball_cons subG11998638080k6 (ball_cons subG45801971754k6 ball_nil))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG16357786575k7 : SubRefute 16357786575 7 1 := Sym605.transfer [(0,12),(1,16),(2,15),(3,14),(4,1),(6,0),(7,4),(8,3),(9,2),(10,6),(11,7),(10,8),(13,9),(13,11),(18,19),(18,23),(20,25),(21,29),(22,30),(18,31),(20,28),(26,27),(20,32),(21,33),(22,18),(20,21)] (B := 494260253) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG494260253k7
set_option maxRecDepth 100000 in
theorem subG42530245095k7 : SubRefute 42530245095 7 1 := Sym605.transfer [(1,3),(4,5),(6,12),(7,15),(8,14),(9,7),(10,11),(10,16),(6,13),(6,17),(8,19),(9,23),(10,24),(6,25),(18,26),(8,27),(20,28),(21,29),(22,30),(9,31),(10,6),(10,9),(18,8),(18,32),(20,33),(21,10),(22,18),(22,20),(22,34),(22,35)] (B := 7722845) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG7722845k7
set_option maxRecDepth 100000 in
theorem subG46892321515k7 : SubRefute 46892321515 7 1 := Sym605.transfer [(0,12),(1,16),(2,1),(3,14),(4,5),(4,15),(6,0),(7,4),(8,7),(9,2),(10,11),(10,3),(6,13),(6,17),(10,19),(8,23),(9,24),(6,25),(18,26),(10,27),(20,28),(21,29),(22,30),(8,31),(9,6),(9,10),(18,32),(9,8),(20,33),(21,9),(22,18),(21,22),(21,34),(21,35)] (B := 7722845) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG7722845k7
set_option maxRecDepth 100000 in
theorem subG49073359725k7 : SubRefute 49073359725 7 1 := Sym605.transfer [(4,5),(6,12),(7,6),(8,14),(9,15),(10,7),(11,16),(10,8),(13,9),(13,11),(18,19),(18,23),(20,25),(21,29),(22,30),(18,31),(20,32),(28,33),(21,28),(22,18),(22,34),(22,35)] (B := 494260253) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG494260253k7
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N7f2cb49e8b71
set_option maxRecDepth 100000 in
def job : Job := ⟨0xbef000bef,0xd00094b,0xbe20002a4,0x7ffffffffffffffffffffffff,0x820820820820820820,0x8a28a28a2861861860,9,[(0x2f000bef,9),(0x3cf0003cf,8),(0x9e70009e7,8),(0xaeb000aeb,8),(0xb6d000b6d,8),(0x2e000bae,8),(0x38e00038e,7),(0xb2c000b2c,7),(0xf0003cf,7),(0x270009e7,7),(0x2b000aeb,7),(0x2d000b6d,7)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x2f,0x1ffffffff,0x300600c0180300600c01803,0x1ff3fe7fc,0x300600c01803007ff3fe7fc,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xbc0,0x3fffffffe00000000,0xc0180300600c0180300600c,0x3f9ff3fe600000000,0xc018033f9ff3fe60300600c,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0x2f000000,0x7fffffffc0000000000000000,0x300600c0180300600c018030,0x7cff9ff3c0000000000000000,0x7cff9ff3c180300600c018030,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0xbc0000000,0x0,0x7c0f81f03e07c0f81f03e07c0,0x0,0x7c0f81f03e07c0f81f03e07c0,0x41041000040000001,0x0,0x41041000040000001⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0x41000041,0x1ffc00000ffe000007ff,0x400801002004008010020040,0x1efc00000f7e000007bf,0x40081efc20040f7e100207bf,0x41040000000,0x0,0x41040000000⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x82000082,0x3ff800,0x941282504a0941282504a094,0x3b5800,0x941282504a094128253b5894,0x40000040001000000,0x0,0x40000040001000000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x104000104,0xffe000007ff00000000000,0x1012024048090120240480901,0xdfc000006fe00000000000,0x101dfc40480efe20240480901,0x1000000000040000,0x0,0x1000000000040000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x208000208,0x7ff00000000000001ffc00000,0x2084108210420841082104208,0x5f7000000000000017dc00000,0x5f7410821042084117dd04208,0x40000000001000,0x0,0x40000000001000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x820000820,0x3ff80000000000000,0x42284508a1142284508a11422,0x1ee80000000000000,0x422845089eec2284508a11422,0x1001000000040,0x0,0x1001000000040⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x861862821820820860,[w0,w1,w2,w4,w5,w6,w7]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x8618a1820820821820,[w0,w1,w2,w4,w5,w6,w8]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x862861820820860820,[w0,w1,w2,w4,w5,w7,w8]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x8a1861860821820820,[w0,w1,w2,w4,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x861861861860820820,[w0,w1,w2,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s5 : St := ⟨0,0x861861820820820820,[w0,w1,w2,w4,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
set_option maxRecDepth 100000 in
def B5 := ([s5] : List St).flatMap (kidsLB 51254397935 633825300114114700748351602687 2398662340505216616480 8)
set_option maxRecDepth 100000 in
def fB5 (s : St) := !noptF 51254397935 218106187 51036291748 633825300114114700748351602687 2398662340505216616480 8 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U5 := ([s5] : List St).flatMap (kidsLU 51254397935 633825300114114700748351602687 2398662340505216616480 8)
set_option maxRecDepth 100000 in
def fU5 (s : St) := !noptF 51254397935 218106187 51036291748 633825300114114700748351602687 2398662340505216616480 8 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a3 : (((B5.drop 3).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a6 : (((B5.drop 6).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a9 : (((B5.drop 9).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a12 : (((B5.drop 12).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a15 : (((B5.drop 15).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a18 : (((B5.drop 18).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a21 : (((B5.drop 21).take 3).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 3 cB5a0
  apply all_next _ _ 3 3 cB5a3
  apply all_next _ _ 6 3 cB5a6
  apply all_next _ _ 9 3 cB5a9
  apply all_next _ _ 12 3 cB5a12
  apply all_next _ _ 15 3 cB5a15
  apply all_next _ _ 18 3 cB5a18
  apply all_next _ _ 21 3 cB5a21
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 24 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU5a0 : (((U5.drop 0).take 4).all fU5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU5a4 : (((U5.drop 4).take 2).all fU5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : U5.all fU5 = true := by
  change (U5.drop 0).all fU5 = true
  apply all_next _ _ 0 4 cU5a0
  apply all_next _ _ 4 2 cU5a4
  rw [List.drop_eq_nil_of_le (show U5.length ≤ 6 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 51254397935 218106187 51036291748 633825300114114700748351602687 2398662340505216616480 6 1 [s5] (by decide +kernel) hB5 hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N7f2cb49e8b71
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG51254397935k9 : SubRefute 51254397935 9 1 := N7f2cb49e8b71.job.cert N7f2cb49e8b71.valid (ball_cons subG788532207k8 (ball_cons subG16357786575k7 (ball_cons subG42530245095k7 (ball_cons subG46892321515k7 (ball_cons subG49073359725k7 (ball_cons subG771754926k7 (ball_cons subG15267267470k6 (ball_cons subG47982840620k6 (ball_cons subG251659215k6 (ball_cons subG654313959k6 (ball_cons subG721423083k6 (ball_cons subG754977645k6 ball_nil)))))))))))) N7f2cb49e8b71.result
set_option maxRecDepth 100000 in
theorem subG30534649628k7 : SubRefute 30534649628 7 1 := Sym605.transfer [(0,5),(1,11),(3,8),(4,20),(0,12),(6,13),(7,14),(10,21),(1,15),(0,16),(6,17),(7,1),(0,19),(6,23),(18,24),(0,25),(4,26),(10,27),(22,28),(6,29),(18,30),(0,31),(4,0),(10,6),(22,18),(10,32),(22,33),(4,34),(10,4),(22,10)] (B := 8128479) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG8128479k7
set_option maxRecDepth 100000 in
theorem subG65431392000k7 : SubRefute 65431392000 7 1 := Sym605.transfer [(0,1),(0,5),(2,7),(3,11),(4,13),(0,17),(6,19),(2,23),(8,6),(3,8),(12,24),(4,25),(14,12),(0,14),(18,26),(3,27),(20,28),(21,29),(22,30),(2,31),(0,32),(4,33),(18,0),(20,4),(21,2),(22,34),(21,35),(20,21)] (B := 7722845) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG7722845k7
set_option maxRecDepth 100000 in
theorem subG47256357676k6 : SubRefute 47256357676 6 1 := Sym605.transfer [(2,7),(3,19),(4,2),(5,25),(6,3),(8,6),(9,18),(10,5),(11,24),(12,11),(13,12),(14,8),(15,20),(16,13),(17,26),(9,14),(9,15),(22,16),(23,27),(22,17),(10,23),(22,29),(10,30),(28,31),(22,32),(10,33),(28,34),(22,10),(28,35)] (B := 528222144) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG528222144k6
set_option maxRecDepth 100000 in
theorem subG61083979264k6 : SubRefute 61083979264 6 1 := Sym605.transfer [(3,6),(4,7),(5,8),(3,12),(4,13),(5,14),(3,18),(4,19),(5,20),(3,24),(4,25),(5,26),(3,27),(4,28),(5,29)] (B := 60144455224) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG60144455224k6
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nafc9759a4ec9
set_option maxRecDepth 100000 in
def job : Job := ⟨0xf3cf3cf3c,0xc834908,0xf30708634,0x7fffffffffffffffffffffffffffffffff,0x820820820820820,0x8e38e38e28a1861,10,[(0x3c03cf3c,9),(0x3cf3c03c,9),(0xf00f3cf3c,9),(0x71c01c71c,8),(0xf3c03cf00,8),(0x38038e38,7),(0xb2c000b2c,7),(0xb2cb2c000,7),(0xb00b2cb2c,7),(0xe38e38e00,7)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x3c,0x7fff,0x7000e001c0038007000e001c0038007,0x7ff8,0x7000e001c0038007000e001c003fff8,0x40040001000000,0x0,0x40040001000000⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xf00,0x1fffffff8000,0x180030006000c00180030006000c0018,0x1ff9fff38000,0x180030006000c00180031ff9fff38018,0x40000000040,0x0,0x40000000040⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0x3c000,0x3ffffffffffe00000000000,0x20004000800100020004000800100020,0x3fefffdfffbe00000000000,0x2000400083fefffdfffbe00800100020,0x1000000000,0x0,0x1000000000⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0xf00000,0x1fffc0000000000000000000000,0x1c0038007000e001c0038007000e001c0,0x1f8fc0000000000000000000000,0x1c00381f8fc0e001c0038007000e001c0,0x1041040001,0x0,0x1041040001⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0x3c000000,0x7ffffffe00000000000000000000000000,0x6000c00180030006000c0018003000600,0x79fff3fe00000000000000000000000000,0x79fff3fe180030006000c0018003000600,0x1000000001000,0x0,0x1000000001000⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0xf00000000,0x0,0x7800f001e003c007800f001e003c007800,0x0,0x7800f001e003c007800f001e003c007800,0x40000041,0x0,0x40000041⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x104104104,0xfffe00000000000fffe0003fff8000,0x841108221044208841108221044208841,0xef7c00000000000ef7c0003bdf0000,0x841ef7c21044208841ef7c2107bdf0841,0x40000040000000,0x0,0x40000040000000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x208208208,0x7fff000000000000000000000000007fff,0x10a8215042a085410a8215042a085410a8,0x6f57000000000000000000000000006f57,0x6f57215042a085410a8215042a08546f57,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x410410410,0x7fff000000000000000,0x231246248c49189231246248c491892312,0x5ced000000000000000,0x231246248c491895ced46248c491892312,0x1041000000000,0x0,0x1041000000000⟩
set_option maxRecDepth 100000 in
def w9 : W := ⟨0x820820820,0x1fffffff80000001fffc0000000,0x4404880910122024404880910122024404,0xefeddfd80000000efec0000000,0x44048808efeddfdc4048808efee2024404,0x40000,0x0,0x40000⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x861820860860820,[w0,w1,w2,w3,w4,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x862861860820820,[w0,w1,w2,w3,w4,w6,w7,w9]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x861820860820820,[w0,w1,w2,w3,w4,w6,w8,w9]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x8a18208a0820820,[w0,w1,w2,w3,w4,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x861820860820820,[w0,w1,w2,w3,w4,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4] := by rfl
set_option maxRecDepth 100000 in
def v10 : W := ⟨0x3c03c,0x3ffffffffffe00000007fff,0x27004e009c0138027004e009c0138027,0x3fec7fd8ffb000000007fd8,0x27004e009ffec7fd8ffb0009c013ffd8,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v11 : W := ⟨0x10410413c,0xfffe00000000000fffe0003fffffff,0x847108e211c4238847108e211c4238847,0xef7000000000000ef700003bdc77b8,0x847ef70211c4238847ef70211fbdc77b8,0x40000000000000,0x0,0x40000000000000⟩
set_option maxRecDepth 100000 in
def v12 : W := ⟨0x82082083c,0x1fffffff80000001fffc0007fff,0x4407880f101e203c407880f101e203c407,0xefe1dfc00000000efe00003bf8,0x4407880eefe1dfc4407880eefe2203bbf8,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v13 : W := ⟨0x3cf00,0x3ffffffffffffffffff8000,0x38007000e001c0038007000e001c0038,0x3fe3ffc7ff8fff1ffe38000,0x38007000e3fe3ffc7ff8fff1ffe38038,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v14 : W := ⟨0x208208f08,0x7fff0000000000000000001fffffffffff,0x10b8217042e085c10b8217042e085c10b8,0x6f470000000000000000001bd1f7a3ef47,0x6f47217042e085c10b82171bd1f7a3ef47,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v15 : W := ⟨0xf3c000,0x1ffffffffffffffe00000000000,0x1e003c007800f001e003c007800f001e0,0x1f87ff0ffe1ffc3e00000000000,0x1e003c1f87ff0ffe1ffc3e07800f001e0,0x1000000000,0x0,0x1000000000⟩
set_option maxRecDepth 100000 in
def v16 : W := ⟨0x3c03c000,0x7ffffffe0003ffffffffffe00000000000,0x6200c40188031006200c4018803100620,0x79dff3be0003ceff9dff3be00000000000,0x79dff3be1883ceff9dff3be18803100620,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v17 : W := ⟨0x10413c104,0xfffe0003ffffffffffe0003fff8000,0x86110c22184430886110c221844308861,0xef3c0003bcf779eef3c0003bcf0000,0x861ef3c2187bcf779eef3c2187bcf0861,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v18 : W := ⟨0x20823c208,0x7fff00000003ffffffffffe00000007fff,0x10a8215042a085410a8215042a085410a8,0x6f57000000037abef57deae00000006f57,0x6f57215042a37abef57deae42a08546f57,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v19 : W := ⟨0x82083c820,0x1ffffffffffffffffffc0000000,0x4424884910922124424884910922124424,0xef6ddedbbdb77b6ef6c0000000,0x44248848ef6ddedbbdb77b6ef6e2124424,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v20 : W := ⟨0x104f04104,0xfffffffc0000000fffe0003fff8000,0x9c1138227044e089c1138227044e089c1,0xec7dd8f80000000ec7c0003b1f0000,0x9c1ec7dd8f84e089c1ec7c2707b1f09c1,0x40000000,0x0,0x40000000⟩
set_option maxRecDepth 100000 in
def v21 : W := ⟨0x208f08208,0x7fff0001fffc0000000000000000007fff,0x11e823d047a08f411e823d047a08f411e8,0x6e170001b85c0000000000000000006e17,0x6e1723d1b85c8f411e823d047a08f46e17,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v22 : W := ⟨0x83c820820,0x7ffffffffffffff80000001fffc0000000,0x46048c09181230246048c0918123024604,0x39fb73f6e7edcfd80000000e7ec0000000,0x39fb73f6e7edcfdc6048c08e7ee3024604,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v23 : W := ⟨0x30c30c30c,0x7ffffffe00000000000fffe0003fffffff,0x18e931d263a4c7498e931d263a4c7498e9,0x6716ce2c00000000000ce2c000338b6716,0x6716ce2c63a4c7498e9ce2c63a738b6716,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v24 : W := ⟨0x924924924,0xfffffffffff8000fffffffffff8000,0x4c45988b3116622cc45988b3116622cc45,0x6774cee99dd00006774cee99dd0000,0x4c456774cee99dd4c456774cee99dd4c45,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v25 : W := ⟨0xa28a28a28,0x7fff0001fffffff80000001fffc0007fff,0x54aca95952b2a5654aca95952b2a5654ac,0x2b530000ad4d5a980000000ad4c0002b53,0x2b53a958ad4d5a9d4aca958ad4ea562b53,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def B1 : List St := [⟨0x3c03c,0x862860860820820,[v10,w2,w1,w3,w4,w6,w7,w9]⟩,⟨0x10410413c,0x862861860820820,[v11,w1,w2,w3,w4,w7,w9]⟩,⟨0x10410413c,0x822861820820820,[v11,w6,w1,w2,w3,w4,w7,w9]⟩,⟨0x82082083c,0x862861860820820,[v12,w1,w2,w3,w4,w6,w7]⟩,⟨0x3cf00,0x862860860820820,[v13,w2,w0,w3,w4,w6,w7,w9]⟩,⟨0x208208f08,0x862861860820820,[v14,w0,w2,w3,w4,w6,w9]⟩,⟨0x208208f08,0x862861860820820,[v14,w7,w0,w2,w3,w4,w6,w9]⟩,⟨0xf3c000,0x862860860820820,[v15,w2,w0,w1,w4,w6,w7,w9]⟩,⟨0x3c03c000,0x862860860820820,[v16,w2,w0,w1,w3,w6,w7,w9]⟩,⟨0x10413c104,0x862860860820820,[v17,w2,w0,w1,w3,w4,w7,w9]⟩,⟨0x20823c208,0x862861860820820,[v18,w7,w0,w1,w3,w4,w6,w9]⟩,⟨0x20823c208,0x862860860820820,[v18,w2,w7,w0,w1,w3,w4,w6,w9]⟩,⟨0x82083c820,0x862860860820820,[v19,w2,w0,w1,w3,w4,w6,w7]⟩,⟨0x104f04104,0x862861860820820,[v20,w0,w1,w2,w4,w7,w9]⟩,⟨0x104f04104,0x822861820820820,[v20,w6,w0,w1,w2,w4,w7,w9]⟩,⟨0x208f08208,0x862861860820820,[v21,w0,w1,w2,w4,w6,w9]⟩,⟨0x208f08208,0x862861860820820,[v21,w7,w0,w1,w2,w4,w6,w9]⟩,⟨0x83c820820,0x862861860820820,[v22,w0,w1,w2,w3,w6,w7]⟩,⟨0x30c30c30c,0x822861820820820,[v23,w6,w0,w1,w2,w3,w4,w9]⟩,⟨0x30c30c30c,0x862861860820820,[v23,w7,w0,w1,w2,w3,w4,w9]⟩,⟨0x30c30c30c,0x822861820820820,[v23,w6,w7,w0,w1,w2,w3,w4,w9]⟩,⟨0x924924924,0x822861820820820,[v24,w6,w0,w1,w2,w3,w4,w7]⟩,⟨0xa28a28a28,0x862861860820820,[v25,w7,w0,w1,w2,w3,w4,w6]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB1 : ([s1] : List St).flatMap (kidsLB 65447120700 43556142965880123323311949751266331066367 585610922974906400 9) = B1 := rfl
set_option maxRecDepth 100000 in
def fB1 (s : St) := !noptF 65447120700 209930504 65237190196 43556142965880123323311949751266331066367 585610922974906400 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def v26 : W := ⟨0xf3cf00f3c,0x7ffffffffffc00000000001fffffffffff,0x7fdfffbfff7ffefffdfffbfff7ffefffdf,0x20004000800000000000000800100020,0x2000400083fefffdfffbe00800100020,0x0,0x1000000000,0x1000000000⟩
set_option maxRecDepth 100000 in
def v27 : W := ⟨0xe38e38e38,0x7fff0001fffffffffff0001fffc0007fff,0x77beef7ddefbbdf77beef7ddefbbdf77be,0x841000021044208841000021040000841,0x841ef7c21044208841ef7c2107bdf0841,0x0,0x40000040000000,0x40000040000000⟩
set_option maxRecDepth 100000 in
def v28 : W := ⟨0xd34d34d34,0xffffffffffffffffffffffffff8000,0x6f57deafbd5f7abef57deafbd5f7abef57,0x215042a085410a8215042a08540000,0x6f57215042a085410a8215042a08546f57,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def U1 : List St := [⟨0xf3cf00f3c,0x862860860820820,[v26,w0,w1,w3,w4,w6,w7,w9]⟩,⟨0xe38e38e38,0x822861820820820,[v27,w0,w1,w2,w3,w4,w7,w9]⟩,⟨0xd34d34d34,0x862861860820820,[v28,w0,w1,w2,w3,w4,w6,w9]⟩,⟨0xd34d34d34,0x862861860820820,[v28,w7,w0,w1,w2,w3,w4,w6,w9]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqU1 : ([s1] : List St).flatMap (kidsLU 65447120700 43556142965880123323311949751266331066367 585610922974906400 9) = U1 := rfl
set_option maxRecDepth 100000 in
def fU1 (s : St) := !noptF 65447120700 209930504 65237190196 43556142965880123323311949751266331066367 585610922974906400 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def B4 := ([s4] : List St).flatMap (kidsLB 65447120700 43556142965880123323311949751266331066367 585610922974906400 9)
set_option maxRecDepth 100000 in
def fB4 (s : St) := !noptF 65447120700 209930504 65237190196 43556142965880123323311949751266331066367 585610922974906400 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U4 := ([s4] : List St).flatMap (kidsLU 65447120700 43556142965880123323311949751266331066367 585610922974906400 9)
set_option maxRecDepth 100000 in
def fU4 (s : St) := !noptF 65447120700 209930504 65237190196 43556142965880123323311949751266331066367 585610922974906400 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a1 : (((B1.drop 1).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a2 : (((B1.drop 2).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a3 : (((B1.drop 3).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a4 : (((B1.drop 4).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a5 : (((B1.drop 5).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a6 : (((B1.drop 6).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a7 : (((B1.drop 7).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a8 : (((B1.drop 8).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a9 : (((B1.drop 9).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a10 : (((B1.drop 10).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a11 : (((B1.drop 11).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a12 : (((B1.drop 12).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a13 : (((B1.drop 13).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a14 : (((B1.drop 14).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a15 : (((B1.drop 15).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a16 : (((B1.drop 16).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a17 : (((B1.drop 17).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a18 : (((B1.drop 18).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a19 : (((B1.drop 19).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a20 : (((B1.drop 20).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a21 : (((B1.drop 21).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a22 : (((B1.drop 22).take 1).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 1 cB1a0
  apply all_next _ _ 1 1 cB1a1
  apply all_next _ _ 2 1 cB1a2
  apply all_next _ _ 3 1 cB1a3
  apply all_next _ _ 4 1 cB1a4
  apply all_next _ _ 5 1 cB1a5
  apply all_next _ _ 6 1 cB1a6
  apply all_next _ _ 7 1 cB1a7
  apply all_next _ _ 8 1 cB1a8
  apply all_next _ _ 9 1 cB1a9
  apply all_next _ _ 10 1 cB1a10
  apply all_next _ _ 11 1 cB1a11
  apply all_next _ _ 12 1 cB1a12
  apply all_next _ _ 13 1 cB1a13
  apply all_next _ _ 14 1 cB1a14
  apply all_next _ _ 15 1 cB1a15
  apply all_next _ _ 16 1 cB1a16
  apply all_next _ _ 17 1 cB1a17
  apply all_next _ _ 18 1 cB1a18
  apply all_next _ _ 19 1 cB1a19
  apply all_next _ _ 20 1 cB1a20
  apply all_next _ _ 21 1 cB1a21
  apply all_next _ _ 22 1 cB1a22
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 23 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 4 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 65447120700 209930504 65237190196 43556142965880123323311949751266331066367 585610922974906400 7 1 [s1] (by decide +kernel) (eqB1.symm ▸ hB1) (eqU1.symm ▸ hU1)
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a0 : (((B4.drop 0).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a1 : (((B4.drop 1).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a2 : (((B4.drop 2).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a3 : (((B4.drop 3).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a4 : (((B4.drop 4).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a5 : (((B4.drop 5).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a6 : (((B4.drop 6).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a7 : (((B4.drop 7).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a8 : (((B4.drop 8).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a9 : (((B4.drop 9).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a10 : (((B4.drop 10).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a11 : (((B4.drop 11).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a12 : (((B4.drop 12).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a13 : (((B4.drop 13).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a14 : (((B4.drop 14).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a15 : (((B4.drop 15).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a16 : (((B4.drop 16).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB4a17 : (((B4.drop 17).take 1).all fB4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB4 : B4.all fB4 = true := by
  change (B4.drop 0).all fB4 = true
  apply all_next _ _ 0 1 cB4a0
  apply all_next _ _ 1 1 cB4a1
  apply all_next _ _ 2 1 cB4a2
  apply all_next _ _ 3 1 cB4a3
  apply all_next _ _ 4 1 cB4a4
  apply all_next _ _ 5 1 cB4a5
  apply all_next _ _ 6 1 cB4a6
  apply all_next _ _ 7 1 cB4a7
  apply all_next _ _ 8 1 cB4a8
  apply all_next _ _ 9 1 cB4a9
  apply all_next _ _ 10 1 cB4a10
  apply all_next _ _ 11 1 cB4a11
  apply all_next _ _ 12 1 cB4a12
  apply all_next _ _ 13 1 cB4a13
  apply all_next _ _ 14 1 cB4a14
  apply all_next _ _ 15 1 cB4a15
  apply all_next _ _ 16 1 cB4a16
  apply all_next _ _ 17 1 cB4a17
  rw [List.drop_eq_nil_of_le (show B4.length ≤ 18 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU4a0 : (((U4.drop 0).take 3).all fU4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU4 : U4.all fU4 = true := by
  change (U4.drop 0).all fU4 = true
  apply all_next _ _ 0 3 cU4a0
  rw [List.drop_eq_nil_of_le (show U4.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by
  have e := expand_refute 65447120700 209930504 65237190196 43556142965880123323311949751266331066367 585610922974906400 7 1 [s4] (by decide +kernel) hB4 hU4
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 rfl)))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nafc9759a4ec9
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG65447120700k10 : SubRefute 65447120700 10 1 := Nafc9759a4ec9.job.cert Nafc9759a4ec9.valid (ball_cons subG1006882620k8 (ball_cons subG1022607420k8 (ball_cons subG64440487740k8 (ball_cons subG30534649628k7 (ball_cons subG65431392000k7 (ball_cons subG939757112k6 (ball_cons subG47982840620k6 (ball_cons subG47994552320k6 (ball_cons subG47256357676k6 (ball_cons subG61083979264k6 ball_nil)))))))))) Nafc9759a4ec9.result
set_option maxRecDepth 100000 in
theorem subG255652815k9 : SubRefute 255652815 9 1 := Sym605.transfer [(0,13),(2,7),(3,19),(5,10),(6,14),(9,20),(5,16),(11,22),(15,18),(5,24),(17,25),(11,26),(23,27),(5,17)] (B := 12516335) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG12516335k9
set_option maxRecDepth 100000 in
def jG16361780175k10 : Job := ⟨0x3cf3cf3cf,0xd08714b,0x3c2348284,0xffffffffffffffffffffffffffffffffffff,0x820,0x820,10,[(0xf3cf3cf,10),(0x3cf3cf00f,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG16361780175k10 : SubRefute 0x3cf3cf3cf 10 1 := jG16361780175k10.cert (by decide +kernel) (ball_cons subG255652815k9 (ball_cons subG16361779215k9 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG1056444350k10 : SubRefute 1056444350 10 1 := Sym605.transfer [(2,7),(3,19),(4,31),(5,25),(6,4),(9,20),(10,32),(11,26),(12,6),(13,10),(14,12),(15,13),(16,14),(17,15),(18,16),(22,33),(23,27),(24,17),(28,35),(30,18),(30,22),(30,28),(34,30)] (B := 50175937454) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG50175937454k10
set_option maxRecDepth 100000 in
theorem subG1056698240k9 : SubRefute 1056698240 9 1 := Sym605.transfer [(1,6),(2,12),(3,18),(4,24),(5,25),(1,26),(7,20),(8,19),(9,21),(10,22),(11,23),(2,27),(13,14),(3,28),(4,29),(5,2),(5,3),(5,4)] (B := 16510910) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG16510910k9
set_option maxRecDepth 100000 in
theorem subG988520506k8 : SubRefute 988520506 8 1 := Sym605.transfer [(1,26),(2,1),(3,27),(4,28),(5,29),(8,12),(9,13),(10,18),(11,19),(8,20),(9,14),(9,21),(10,22),(11,8),(11,23),(25,2)] (B := 1006882620) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG1006882620k8
set_option maxRecDepth 100000 in
def jG1056698302k11 : Job := ⟨0x3efbefbe,0xc8b690a,0x327086b4,0xfffffffffffffffffffffffffffffffffffffff,0x820820820820,0x8a28a1861820,11,[(0x2ebaebae,11),(0x3ef80fbe,11),(0xfbefbe,10),(0x1e79e79e,10),(0x3efbef80,10),(0x269a69a6,9),(0x3aeba03a,9),(0x3c03cf3c,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG1056698302k11 : SubRefute 0x3efbefbe 11 1 := jG1056698302k11.cert (by decide +kernel) (ball_cons subG784001966k10 (ball_cons subG1056444350k10 (ball_cons subG16510910k9 (ball_cons subG511305630k9 (ball_cons subG1056698240k9 (ball_cons subG647653798k8 (ball_cons subG988520506k8 (ball_cons subG1006882620k8 ball_nil)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG63265549952k8 : SubRefute 63265549952 8 1 := Sym605.transfer [(2,6),(3,7),(4,12),(5,13),(2,18),(3,20),(8,19),(9,21),(10,22),(11,23),(4,24),(5,14),(5,25),(2,26),(3,27),(4,28),(5,2),(5,29),(31,32)] (B := 64440487740) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG64440487740k8
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N7fc35a4482f1
set_option maxRecDepth 100000 in
def job : Job := ⟨0xfbefbef80,0xc8b6900,0xfb2708680,0x3fffffffffffffffffffffffffffffffffffff,0x820820820,0x8e38a1820,10,[(0x3efbef80,10),(0xbaebaeb80,10),(0xebaebae80,9),(0xf3c03cf00,8),(0x9a6980980,7),(0xb2cb00b00,7)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0xf80,0x3fffffff,0x38007000e001c0038007000e001c0038007,0x3ffc7ff8,0x38007000e001c0038007000e001fffc7ff8,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0x3e000,0x3ffffffffffffffc0000000,0x40008001000200040008001000200040008,0x3ffbfff7ffefffdc0000000,0x4000800100023ffbfff7ffefffdc0040008,0x41000000,0x0,0x41000000⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0xf80000,0xfffffffc0000000000000000000000,0x38007000e001c0038007000e001c00380070,0xff1ffe3c0000000000000000000000,0x380070ff1ffe3c038007000e001c00380070,0x40000,0x0,0x40000⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0x3e000000,0x3fffffff000000000000000000000000000000,0x1c0038007000e001c0038007000e001c00380,0x3e3ffc7f000000000000000000000000000000,0x3e3ffc7f07000e001c0038007000e001c00380,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0xf80000000,0x0,0x3e007c00f801f003e007c00f801f003e007c00,0x0,0x3e007c00f801f003e007c00f801f003e007c00,0x1,0x0,0x1⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x82082080,0x1fffc00000000001fffc0000000,0x2408481090212042408481090212042408481,0x1edf800000000001edf80000000,0x24084810903edf824084810903edf82408481,0x40040000,0x0,0x40040000⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x104104100,0x7fff000000000000000fffe00000007fff,0x4080810102020404080810102020404080810,0x77ef000000000000000efde000000077ef,0x40877ef102020404080810efde204040877ef,0x1000,0x0,0x1000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x208208200,0x3fff8000000000000000000000000000000000,0x815102a205440a8815102a205440a8815102a,0x37ea8000000000000000000000000000000000,0x37ea902a205440a8815102a205440a8815102a,0x1000000,0x0,0x1000000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x410410400,0x7fff000000000000000,0x10a22144428885110a22144428885110a22144,0x5ebb000000000000000,0x10a22144428885110a25ebb428885110a22144,0x41000040,0x0,0x41000040⟩
set_option maxRecDepth 100000 in
def w9 : W := ⟨0x820820800,0xfffe0003fff800000000003fff8000,0x21004200840108021004200840108021004200,0x7bfe0001eff800000000001eff8000,0x210042007bff0801effc20084010801effc200,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x861820820,[w0,w1,w2,w3,w5,w6,w7,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0] := by rfl
set_option maxRecDepth 100000 in
def B0 := ([s0] : List St).flatMap (kidsLB 67628691328 1427247692705959881058285969449495136382746623 34905131040 9)
set_option maxRecDepth 100000 in
def fB0 (s : St) := !noptF 67628691328 210462976 67418228352 1427247692705959881058285969449495136382746623 34905131040 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U0 := ([s0] : List St).flatMap (kidsLU 67628691328 1427247692705959881058285969449495136382746623 34905131040 9)
set_option maxRecDepth 100000 in
def fU0 (s : St) := !noptF 67628691328 210462976 67418228352 1427247692705959881058285969449495136382746623 34905131040 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a3 : (((B0.drop 3).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a6 : (((B0.drop 6).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a9 : (((B0.drop 9).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a15 : (((B0.drop 15).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a18 : (((B0.drop 18).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a21 : (((B0.drop 21).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a24 : (((B0.drop 24).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a27 : (((B0.drop 27).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a30 : (((B0.drop 30).take 3).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a33 : (((B0.drop 33).take 2).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 3 cB0a0
  apply all_next _ _ 3 3 cB0a3
  apply all_next _ _ 6 3 cB0a6
  apply all_next _ _ 9 3 cB0a9
  apply all_next _ _ 12 3 cB0a12
  apply all_next _ _ 15 3 cB0a15
  apply all_next _ _ 18 3 cB0a18
  apply all_next _ _ 21 3 cB0a21
  apply all_next _ _ 24 3 cB0a24
  apply all_next _ _ 27 3 cB0a27
  apply all_next _ _ 30 3 cB0a30
  apply all_next _ _ 33 2 cB0a33
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 35 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 4).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a4 : (((U0.drop 4).take 1).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 4 cU0a0
  apply all_next _ _ 4 1 cU0a4
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 5 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 67628691328 210462976 67418228352 1427247692705959881058285969449495136382746623 34905131040 7 1 [s0] (by decide +kernel) hB0 hU0
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 rfl)
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.N7fc35a4482f1
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG67628691328k10 : SubRefute 67628691328 10 1 := N7fc35a4482f1.job.cert N7fc35a4482f1.valid (ball_cons subG1056698240k9 (ball_cons subG50176125824k9 (ball_cons subG63265549952k8 (ball_cons subG65431392000k7 (ball_cons subG41449687424k6 (ball_cons subG47994374912k6 ball_nil)))))) N7fc35a4482f1.result
set_option maxRecDepth 100000 in
theorem subG49404370990k7 : SubRefute 49404370990 7 1 := Sym605.transfer [(0,1),(2,4),(2,5),(6,7),(6,11),(8,13),(9,17),(10,19),(6,23),(12,24),(8,12),(14,16),(14,25),(9,14),(18,26),(10,6),(20,10),(21,9),(22,27),(20,8),(20,28),(21,29),(18,30),(22,31),(20,32),(21,33),(18,34),(22,18),(20,22),(20,35)] (B := 7722845) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG7722845k7
set_option maxRecDepth 100000 in
theorem subG62292467770k7 : SubRefute 62292467770 7 1 := Sym605.transfer [(0,1),(2,5),(6,7),(6,11),(8,13),(9,17),(10,19),(6,23),(12,24),(8,12),(14,25),(9,14),(18,26),(10,6),(20,27),(21,9),(22,10),(22,8),(22,28),(21,29),(18,30),(20,31),(22,32),(21,33),(18,34),(20,18),(22,35),(20,22)] (B := 7722845) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG7722845k7
set_option maxRecDepth 100000 in
theorem subG28353601562k6 : SubRefute 28353601562 6 1 := Sym605.transfer [(0,1),(0,6),(3,0),(4,18),(5,7),(3,8),(5,12),(3,13),(9,14),(10,15),(11,16),(5,17),(3,11),(9,19),(10,5),(3,23),(10,20),(4,24),(9,25),(10,26),(21,27),(22,28),(3,29),(4,30),(10,31),(21,3),(22,21),(22,32),(4,33),(22,34)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
set_option maxRecDepth 100000 in
theorem subG30534647836k6 : SubRefute 30534647836 6 1 := Sym605.transfer [(0,1),(0,2),(0,9),(4,21),(5,7),(6,8),(5,12),(6,13),(0,14),(10,15),(11,16),(5,17),(6,19),(0,11),(10,5),(0,23),(10,20),(18,24),(6,25),(10,26),(4,27),(22,28),(0,29),(18,30),(6,31),(10,6),(4,0),(22,18),(4,32),(22,33),(10,34),(4,10),(22,4)] (B := 14945913) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG14945913k6
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nb447f62243e6
set_option maxRecDepth 100000 in
def job : Job := ⟨0xfbefbe03e,0xc8b600a,0xfb2708034,0x3fffffffffffffffffffffffffffffffffffff,0x20820820820820820820,0x238e38e38e38e38a28a1,10,[(0x3aeba03a,9),(0x2cb2c02c,8),(0xb80bae02e,8),(0xe80eba03a,8),(0x269a6026,7),(0x38e00e00e,7),(0x38e38000e,7),(0x38e38e000,7),(0x69a01a01a,7),(0x71c01c01c,7),(0xaaa02a02a,7),(0xaaaa8002a,7),(0xb2cb2c000,7)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x3e,0x3fffffff,0x38007000e001c0038007000e001c0038007,0x3ffc7ff8,0x38007000e001c0038007000e001fffc7ff8,0x1000000040000000000,0x0,0x1000000040000000000⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0x3e000,0x3ffffffffffffffc0000000,0x40008001000200040008001000200040008,0x3ffbfff7ffefffdc0000000,0x4000800100023ffbfff7ffefffdc0040008,0x40000001000000000,0x0,0x40000001000000000⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0xf80000,0xfffffffc0000000000000000000000,0x38007000e001c0038007000e001c00380070,0xff1ffe3c0000000000000000000000,0x380070ff1ffe3c038007000e001c00380070,0x1041000040000000,0x0,0x1041000040000000⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0x3e000000,0x3fffffff000000000000000000000000000000,0x1c0038007000e001c0038007000e001c00380,0x3e3ffc7f000000000000000000000000000000,0x3e3ffc7f07000e001c0038007000e001c00380,0x41000,0x0,0x41000⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0xf80000000,0x0,0x3e007c00f801f003e007c00f801f003e007c00,0x0,0x3e007c00f801f003e007c00f801f003e007c00,0x1000041,0x0,0x1000041⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0x82082002,0x1fffc00000000001fffc0007fff,0x2400480090012002400480090012002400480,0x1edfc00000000001edfc0007b7f,0x24004800901edfc24004800901edfc2407b7f,0x1000040000000000040,0x0,0x1000040000000000040⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x104104004,0x7fff000000000000000fffe00000000000,0x4088811102220444088811102220444088811,0x77ee000000000000000efdc00000000000,0x408f7ee102220444088811efdc20444088811,0x41001000000040001,0x0,0x41001000000040001⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x208208008,0x3fff800000000000000000000000003fff8000,0x8141028205040a08141028205040a08141028,0x37eb8000000000000000000000000037eb8000,0x37eb9028205040a08141028205040a37eb9028,0x1000000,0x0,0x1000000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x410410010,0x7fff000000000000000,0x10a12142428485090a12142428485090a12142,0x5ebd000000000000000,0x10a12142428485090a15ebd428485090a12142,0x1041000041041001040,0x0,0x1041000041041001040⟩
set_option maxRecDepth 100000 in
def w9 : W := ⟨0x820820020,0xfffe0003fff8000000000000000000,0x21024204840908121024204840908121024204,0x7bf60001efd8000000000000000000,0x210242047bf70811efdc204840908121024204,0x41041040000000,0x0,0x41041040000000⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x20820861861861820820,[w0,w1,w2,w3,w5,w6,w7,w8]⟩
set_option maxRecDepth 100000 in
def s1 : St := ⟨0,0x21861820861862821860,[w0,w1,w2,w3,w5,w6,w7,w9]⟩
set_option maxRecDepth 100000 in
def s2 : St := ⟨0,0x20820820820822820820,[w0,w1,w2,w3,w5,w6,w8,w9]⟩
set_option maxRecDepth 100000 in
def s3 : St := ⟨0,0x20861821820821860821,[w0,w1,w2,w3,w5,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
def s4 : St := ⟨0,0x21820860820821820860,[w0,w1,w2,w3,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
def s5 : St := ⟨0,0x20820820820821820820,[w0,w1,w2,w3,w5,w6,w7,w8,w9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0,s1,s2,s3,s4,s5] := by rfl
set_option maxRecDepth 100000 in
def B1 := ([s1] : List St).flatMap (kidsLB 67628687422 1427247692705959881058285969449495136382746623 153514389792333863454752 9)
set_option maxRecDepth 100000 in
def fB1 (s : St) := !noptF 67628687422 210460682 67418226740 1427247692705959881058285969449495136382746623 153514389792333863454752 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U1 := ([s1] : List St).flatMap (kidsLU 67628687422 1427247692705959881058285969449495136382746623 153514389792333863454752 9)
set_option maxRecDepth 100000 in
def fU1 (s : St) := !noptF 67628687422 210460682 67418226740 1427247692705959881058285969449495136382746623 153514389792333863454752 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def B5 := ([s5] : List St).flatMap (kidsLB 67628687422 1427247692705959881058285969449495136382746623 153514389792333863454752 9)
set_option maxRecDepth 100000 in
def fB5 (s : St) := !noptF 67628687422 210460682 67418226740 1427247692705959881058285969449495136382746623 153514389792333863454752 9 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def U5 := ([s5] : List St).flatMap (kidsLU 67628687422 1427247692705959881058285969449495136382746623 153514389792333863454752 9)
set_option maxRecDepth 100000 in
def fU5 (s : St) := !noptF 67628687422 210460682 67418226740 1427247692705959881058285969449495136382746623 153514389792333863454752 9 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a0 : (((B1.drop 0).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a2 : (((B1.drop 2).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a4 : (((B1.drop 4).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a6 : (((B1.drop 6).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a8 : (((B1.drop 8).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a10 : (((B1.drop 10).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a12 : (((B1.drop 12).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a14 : (((B1.drop 14).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a16 : (((B1.drop 16).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a18 : (((B1.drop 18).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a20 : (((B1.drop 20).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB1a22 : (((B1.drop 22).take 2).all fB1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB1 : B1.all fB1 = true := by
  change (B1.drop 0).all fB1 = true
  apply all_next _ _ 0 2 cB1a0
  apply all_next _ _ 2 2 cB1a2
  apply all_next _ _ 4 2 cB1a4
  apply all_next _ _ 6 2 cB1a6
  apply all_next _ _ 8 2 cB1a8
  apply all_next _ _ 10 2 cB1a10
  apply all_next _ _ 12 2 cB1a12
  apply all_next _ _ 14 2 cB1a14
  apply all_next _ _ 16 2 cB1a16
  apply all_next _ _ 18 2 cB1a18
  apply all_next _ _ 20 2 cB1a20
  apply all_next _ _ 22 2 cB1a22
  rw [List.drop_eq_nil_of_le (show B1.length ≤ 24 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU1a0 : (((U1.drop 0).take 4).all fU1) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU1 : U1.all fU1 = true := by
  change (U1.drop 0).all fU1 = true
  apply all_next _ _ 0 4 cU1a0
  rw [List.drop_eq_nil_of_le (show U1.length ≤ 4 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h1 : job.reject s1 = true := by
  have e := expand_refute 67628687422 210460682 67418226740 1427247692705959881058285969449495136382746623 153514389792333863454752 7 1 [s1] (by decide +kernel) hB1 hU1
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2 : job.reject s2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3 : job.reject s3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4 : job.reject s4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a0 : (((B5.drop 0).take 5).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a5 : (((B5.drop 5).take 5).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB5a10 : (((B5.drop 10).take 2).all fB5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB5 : B5.all fB5 = true := by
  change (B5.drop 0).all fB5 = true
  apply all_next _ _ 0 5 cB5a0
  apply all_next _ _ 5 5 cB5a5
  apply all_next _ _ 10 2 cB5a10
  rw [List.drop_eq_nil_of_le (show B5.length ≤ 12 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU5a0 : (((U5.drop 0).take 1).all fU5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU5 : U5.all fU5 = true := by
  change (U5.drop 0).all fU5 = true
  apply all_next _ _ 0 1 cU5a0
  rw [List.drop_eq_nil_of_le (show U5.length ≤ 1 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h5 : job.reject s5 = true := by
  have e := expand_refute 67628687422 210460682 67418226740 1427247692705959881058285969449495136382746623 153514389792333863454752 7 1 [s5] (by decide +kernel) hB5 hU5
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 (cell h1 (cell h2 (cell h3 (cell h4 (cell h5 rfl))))))
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nb447f62243e6
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG67628687422k10 : SubRefute 67628687422 10 1 := Nb447f62243e6.job.cert Nb447f62243e6.valid (ball_cons subG988520506k8 (ball_cons subG749912108k7 (ball_cons subG49404370990k7 (ball_cons subG62292467770k7 (ball_cons subG647651366k6 (ball_cons subG15267323918k6 (ball_cons subG15270936590k6 (ball_cons subG15270993920k6 (ball_cons subG28353601562k6 (ball_cons subG30534647836k6 (ball_cons subG45801971754k6 (ball_cons subG45812809770k6 (ball_cons subG47994552320k6 ball_nil))))))))))))) Nb447f62243e6.result
set_option maxRecDepth 100000 in
theorem subG800852975k10 : SubRefute 800852975 10 1 := Sym605.transfer [(0,13),(2,7),(3,19),(4,0),(5,25),(6,14),(9,20),(10,4),(11,26),(12,6),(15,16),(15,18),(17,22),(17,24),(23,27)] (B := 784001966) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG784001966k10
set_option maxRecDepth 100000 in
theorem subG788724719k9 : SubRefute 788724719 9 1 := Sym605.transfer [(0,13),(2,7),(3,19),(4,3),(5,25),(6,14),(9,20),(10,4),(11,26),(15,18),(16,9),(17,24),(15,10),(23,27)] (B := 664697319) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG664697319k9
set_option maxRecDepth 100000 in
theorem subG732871360k8 : SubRefute 732871360 8 1 := Sym605.transfer [(0,4),(1,5),(2,10),(3,11),(0,12),(1,13),(6,3),(7,9),(8,14),(7,21),(2,15),(6,27),(1,6),(8,16),(2,18),(8,17),(8,24),(19,8),(20,22),(7,20),(7,23),(7,26),(19,1),(25,7),(25,28),(25,29)] (B := 255591375) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG255591375k8
set_option maxRecDepth 100000 in
theorem subG766955565k8 : SubRefute 766955565 8 1 := Sym605.transfer [(0,6),(1,4),(2,9),(3,8),(1,5),(1,7),(0,10),(1,11),(3,12),(2,13),(0,14),(1,15),(3,0),(2,16),(1,2),(1,17),(19,22),(20,21),(19,23),(25,28),(26,27),(25,29)] (B := 255591375) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG255591375k8
set_option maxRecDepth 100000 in
def jG801045487k11 : Job := ⟨0x2fbefbef,0xd8a794b,0x223482a4,0x3fffffffffffffffffffffffffffffffffffff,0x20820820820820,0x228a28a2861820,11,[(0x2ebaebae,11),(0x2fbc0bef,11),(0x279e79e7,10),(0x2f02fbef,10),(0xaebaeb,9),(0xf3cf00f,9),(0x2baeb02b,9),(0x2baebac0,9),(0x2db6d02d,9)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG801045487k11 : SubRefute 0x2fbefbef 11 1 := jG801045487k11.cert (by decide +kernel) (ball_cons subG784001966k10 (ball_cons subG800852975k10 (ball_cons subG664697319k9 (ball_cons subG788724719k9 (ball_cons subG11451115k8 (ball_cons subG255651855k8 (ball_cons subG732868651k8 (ball_cons subG732871360k8 (ball_cons subG766955565k8 ball_nil))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG49404373934k9 : SubRefute 49404373934 9 1 := Sym605.transfer [(1,26),(2,25),(3,27),(4,1),(5,29),(6,2),(7,20),(8,19),(9,21),(10,3),(11,23),(12,4),(13,14),(16,5),(18,6),(22,10),(24,12),(18,16),(24,18),(28,24),(31,32)] (B := 50176125824) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG50176125824k9
set_option maxRecDepth 100000 in
def jG50478382063k10 : Job := ⟨0xbc0befbef,0x8a794b,0xbc03482a4,0xfffffffffffffffffffffffffffffffffffffff,0x820,0x820,10,[(0xac0aebaeb,10),(0xb80baebae,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG50478382063k10 : SubRefute 0xbc0befbef 10 1 := jG50478382063k10.cert (by decide +kernel) (ball_cons subG46182349547k9 (ball_cons subG49404373934k9 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG51266908207k10 : Job := ⟨0xbefbef02f,0xd8a700b,0xbe2348024,0xfffffffffffffffffffffffffffffffffffffff,0x820,0x820,10,[(0x3cf3cf00f,10),(0xaebaeb02b,10)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG51266908207k10 : SubRefute 0xbefbef02f 10 1 := jG51266908207k10.cert (by decide +kernel) (ball_cons subG16361779215k9 (ball_cons subG46903767083k9 ball_nil)) (by decide +kernel)
set_option maxRecDepth 100000 in
theorem subG63265550010k10 : SubRefute 63265550010 10 1 := Sym605.transfer [(1,26),(2,1),(3,27),(4,28),(5,29),(7,20),(8,7),(9,21),(10,22),(11,23),(13,14),(19,8),(25,2),(31,32)] (B := 65447120700) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG65447120700k10
set_option maxRecDepth 100000 in
theorem subG66588503998k10 : SubRefute 66588503998 10 1 := Sym605.transfer [(1,26),(2,25),(3,27),(4,28),(5,29),(6,1),(7,20),(8,19),(9,21),(10,22),(11,23),(12,2),(13,14),(18,3),(24,4),(12,5),(18,12),(24,18),(31,32)] (B := 67628691328) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG67628691328k10
set_option maxRecDepth 100000 in
theorem subG67612438462k10 : SubRefute 67612438462 10 1 := Sym605.transfer [(1,26),(2,25),(3,27),(4,28),(5,29),(7,20),(8,19),(9,21),(10,22),(11,23),(12,7),(13,14),(18,8),(18,9),(12,10),(18,11),(31,32)] (B := 67628687422) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG67628687422k10
set_option maxRecDepth 100000 in
theorem subG973319866k8 : SubRefute 973319866 8 1 := Sym605.transfer [(1,26),(2,1),(3,27),(4,28),(5,29),(7,20),(8,7),(9,21),(10,22),(11,23),(12,8),(13,14),(13,9),(18,10),(19,11),(25,2)] (B := 1022607420) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG1022607420k8
set_option maxRecDepth 100000 in
theorem subG32723558430k8 : SubRefute 32723558430 8 1 := Sym605.transfer [(1,26),(2,25),(3,27),(4,28),(7,11),(8,12),(9,17),(10,18),(7,19),(8,20),(13,14),(9,21),(10,22),(7,8),(31,32)] (B := 32715696030) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG32715696030k8
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nad86691afb2d
set_option maxRecDepth 100000 in
def job : Job := ⟨0xfbefbefbe,0xc8b690a,0xfb27086b4,0xffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820820820820820820820,0x8e38e38e3861861861860,12,[(0x3efbefbe,12),(0xbaeb80bae,11),(0xebaebaeba,11),(0xf3cf3cf3c,11),(0xf80fbefbe,11),(0xfbe03efbe,11),(0xfbefbe03e,11),(0xfbefbef80,11),(0x269a69a6,9),(0x3a03aeba,9),(0x3cf3c03c,9),(0x79e79e01e,9),(0xebaebae80,9),(0xf00f3cf3c,9)]⟩
set_option maxRecDepth 100000 in
def w0 : W := ⟨0x3e,0xfffffffff,0x1c00070001c00070001c00070001c00070001c00070001c0007,0xfffe3fff8,0x1c00070001c00070001c00070001c00070001c0007fffe3fff8,0x1000000040000000000,0x0,0x1000000040000000000⟩
set_option maxRecDepth 100000 in
def w1 : W := ⟨0xf80,0xfffffffff000000000,0xe00038000e00038000e00038000e00038000e00038000e00038,0xfff1fffc7000000000,0xe00038000e00038000e00038000e00038fff1fffc7000e00038,0x41000001000000000,0x0,0x41000001000000000⟩
set_option maxRecDepth 100000 in
def w2 : W := ⟨0x3e000,0xffffffffffffffffff000000000000000000,0x1000040001000040001000040001000040001000040001000040,0xffeffffbfffeffffbf000000000000000000,0x1000040001000040ffeffffbfffeffffbf001000040001000040,0x40,0x0,0x40⟩
set_option maxRecDepth 100000 in
def w3 : W := ⟨0xf80000,0xfffffffff000000000000000000000000000000000000,0xe00038000e00038000e00038000e00038000e00038000e000380,0xff1fffc7f000000000000000000000000000000000000,0xe000380ff1fffc7f00e00038000e00038000e00038000e000380,0x40000040000000,0x0,0x40000040000000⟩
set_option maxRecDepth 100000 in
def w4 : W := ⟨0x3e000000,0xfffffffff000000000000000000000000000000000000000000000,0x70001c00070001c00070001c00070001c00070001c00070001c00,0xf8fffe3ff000000000000000000000000000000000000000000000,0xf8fffe3ff070001c00070001c00070001c00070001c00070001c00,0x40000000000001000000,0x0,0x40000000000001000000⟩
set_option maxRecDepth 100000 in
def w5 : W := ⟨0xf80000000,0x0,0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,0x0,0xf8003e000f8003e000f8003e000f8003e000f8003e000f8003e000,0x1041000000000001,0x0,0x1041000000000001⟩
set_option maxRecDepth 100000 in
def w6 : W := ⟨0x82082082,0x3ffff00000000000003ffff00000000000003ffff,0x90202408090202408090202408090202408090202408090202408,0x3dbf700000000000003dbf700000000000003dbf7,0x9020240809023dbf709020240809023dbf709020240809023dbf7,0x40001000000000040000,0x0,0x40001000000000040000⟩
set_option maxRecDepth 100000 in
def w7 : W := ⟨0x104104104,0x3ffff000000000000000000ffffc000000003ffff000000000,0x102044081102044081102044081102044081102044081102044081,0x3bf7e000000000000000000efdf8000000003bf7e000000000,0x10207bf7e102044081102044081efdf8408110207bf7e102044081,0x1000040000000001000,0x0,0x1000040000000001000⟩
set_option maxRecDepth 100000 in
def w8 : W := ⟨0x208208208,0xffffc0000000000000000000000000000000000000000ffffc0000,0x205408150205408150205408150205408150205408150205408150,0xdfabc0000000000000000000000000000000000000000dfabc0000,0xdfabc8150205408150205408150205408150205408150dfabc8150,0x1000000000000,0x0,0x1000000000000⟩
set_option maxRecDepth 100000 in
def w9 : W := ⟨0x410410410,0x3ffff000000000000000000000000000,0x428890a22428890a22428890a22428890a22428890a22428890a22,0x2f5dd000000000000000000000000000,0x428890a22428890a224288af5dd428890a22428890a22428890a22,0x1000000000040,0x0,0x1000000000040⟩
set_option maxRecDepth 100000 in
def w10 : W := ⟨0x820820820,0xffffc0000ffffc0000000000000ffffc0000000000000,0x840121004840121004840121004840121004840121004840121004,0x7bfec00007bfec00000000000007bfec0000000000000,0x8401210047bfee10047bfee10048401210047bfee1004840121004,0x40000000000000000,0x0,0x40000000000000000⟩
set_option maxRecDepth 100000 in
def s0 : St := ⟨0,0x861861862820820820820,[w0,w1,w2,w3,w4,w6,w7,w8,w10]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valid : job.valid = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem recover : job.roots = [s0] := by rfl
set_option maxRecDepth 100000 in
def v11 : W := ⟨0x10410413e,0x3ffff000000000000000000ffffc000000003fffffffffffff,0x1021c40871021c40871021c40871021c40871021c40871021c4087,0x3bf78000000000000000000efde0000000003bf78efde3bf78,0x1021fbf781021c40871021c4087efde040871021fbf78efde3bf78,0x1000000000000000000,0x0,0x1000000000000000000⟩
set_option maxRecDepth 100000 in
def v12 : W := ⟨0x82082083e,0xffffc0000ffffc0000000000000ffffc0000fffffffff,0x8401e10078401e10078401e10078401e10078401e10078401e1007,0x7bfe000007bfe000000000000007bfe000007bfe1eff8,0x8401e10077bfe210077bfe210078401e10077bfe210077bfe1eff8,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v13 : W := ⟨0x82082f82,0x3ffff00000000000003fffffffffffff00003ffff,0x90e02438090e02438090e02438090e02438090e02438090e02438,0x3dbc700000000000003dbc7f6f1fdbc700003dbc7,0x90e02438090e3dbc7090e02438090e3dbc7f6f1fdbc7090e3dbc7,0x1000000000000000,0x0,0x1000000000000000⟩
set_option maxRecDepth 100000 in
def v14 : W := ⟨0x208208f88,0xffffc0000000000000000000000000000000fffffffffffffc0000,0x205e08178205e08178205e08178205e08178205e08178205e08178,0xdfa1c0000000000000000000000000000000dfa1f7e87dfa1c0000,0xdfa1c8178205e08178205e08178205e08178dfa1f7e87dfa1c8178,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v15 : W := ⟨0x20823e208,0xffffc0000000000000ffffffffffffffffff000000000ffffc0000,0x205408150205408150205408150205408150205408150205408150,0xdfabc0000000000000dfabf7eafdfabf7eaf000000000dfabc0000,0xdfabc8150205408150dfabf7eafdfabf7eaf205408150dfabc8150,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v16 : W := ⟨0x104f84104,0x3fffffffffffff000000000ffffc000000003ffff000000000,0x10e04438110e04438110e04438110e04438110e04438110e044381,0x3bc7eef1fbbc7e000000000ef1f8000000003bc7e000000000,0x10e07bc7eef1fbbc7e10e044381ef1f8438110e07bc7e10e044381,0x40000000000000,0x0,0x40000000000000⟩
set_option maxRecDepth 100000 in
def v17 : W := ⟨0x208f88208,0xffffc0000fffffffff000000000000000000000000000ffffc0000,0x20f4083d020f4083d020f4083d020f4083d020f4083d020f4083d0,0xdf0bc0000df0bf7c2f000000000000000000000000000df0bc0000,0xdf0bc83d0df0bf7c2f20f4083d020f4083d020f4083d0df0bc83d0,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v18 : W := ⟨0xbe082082,0xfffffffff00003ffff00000000000003ffff00000000000003ffff,0xf0203c080f0203c080f0203c080f0203c080f0203c080f0203c08,0xf0fdfc3f700003c3f700000000000003c3f700000000000003c3f7,0xf0fdfc3f70f023c3f70f0203c080f023c3f70f0203c080f023c3f7,0x40000000000000000000,0x0,0x40000000000000000000⟩
set_option maxRecDepth 100000 in
def v19 : W := ⟨0x83e820820,0xfffffffffffffc0000ffffc0000000000000ffffc0000000000000,0x870121c04870121c04870121c04870121c04870121c04870121c04,0x78fede3fb78fec000078fec000000000000078fec0000000000000,0x78fede3fb78fee1c0478fee1c04870121c0478fee1c04870121c04,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v20 : W := ⟨0x28a28a28a,0xffffc000000003ffff00000000000003ffff000000000fffffffff,0x29560a55829560a55829560a55829560a55829560a55829560a558,0xd6a9c0000000035aa7000000000000035aa7000000000d6a9f5aa7,0xd6a9ca558295635aa729560a558295635aa729560a558d6a9f5aa7,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v21 : W := ⟨0x8a28a28a2,0xfffffffffffffc000000003ffffffffc000000003ffff,0x8d032340c8d032340c8d032340c8d032340c8d032340c8d032340c,0x72fcdcbf372fcc000000001cbf372fcc000000001cbf3,0x8d032340c72fcdcbf372fce340c8d031cbf372fce340c8d031cbf3,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v22 : W := ⟨0x30c30c30c,0xfffffffff000000000000000000ffffc000000003ffffffffc0000,0x30744c1d130744c1d130744c1d130744c1d130744c1d130744c1d1,0xcf8bb3e2e000000000000000000cf8b80000000033e2ecf8b80000,0xcf8bb3e2e30744c1d130744c1d1cf8b8c1d1307473e2ecf8b8c1d1,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v23 : W := ⟨0x924924924,0x3ffffffffc0000ffffc0000ffffc0000fffffffff000000000,0x942165085942165085942165085942165085942165085942165085,0x1af7a6bde800006bde800006bde800006bde9af7a000000000,0x94215af7a6bdea50856bdea50856bdea50856bde9af7a942165085,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def v24 : W := ⟨0xa28a28a28,0xffffc0000ffffc0000ffffc0000000000000ffffc0000ffffc0000,0xa45529154a45529154a45529154a45529154a45529154a45529154,0x5baac00005baac00005baac00000000000005baac00005baac0000,0x5baae91545baae91545baae9154a455291545baae91545baae9154,0x0,0x0,0x0⟩
set_option maxRecDepth 100000 in
def B0 : List St := [⟨0x10410413e,0x861861862820820820820,[v11,w1,w2,w3,w4,w6,w8,w10]⟩,⟨0x82082083e,0x861861862820820820820,[v12,w1,w2,w3,w4,w6,w7,w8]⟩,⟨0x82082083e,0x861821862820820820820,[v12,w10,w1,w2,w3,w4,w6,w7,w8]⟩,⟨0x82082f82,0x861861862820820820820,[v13,w0,w2,w3,w4,w7,w8,w10]⟩,⟨0x208208f88,0x861861862820820820820,[v14,w0,w2,w3,w4,w6,w7,w10]⟩,⟨0x208208f88,0x861861861820820820820,[v14,w8,w0,w2,w3,w4,w6,w7,w10]⟩,⟨0x20823e208,0x861861861820820820820,[v15,w8,w0,w1,w3,w4,w6,w7,w10]⟩,⟨0x104f84104,0x861861862820820820820,[v16,w0,w1,w2,w4,w6,w8,w10]⟩,⟨0x208f88208,0x861861862820820820820,[v17,w0,w1,w2,w4,w6,w7,w10]⟩,⟨0x208f88208,0x861861861820820820820,[v17,w8,w0,w1,w2,w4,w6,w7,w10]⟩,⟨0xbe082082,0x861861862820820820820,[v18,w0,w1,w2,w3,w7,w8,w10]⟩,⟨0x83e820820,0x861861862820820820820,[v19,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0x83e820820,0x861821862820820820820,[v19,w10,w0,w1,w2,w3,w6,w7,w8]⟩,⟨0x28a28a28a,0x861861861820820820820,[v20,w8,w0,w1,w2,w3,w4,w7,w10]⟩,⟨0x8a28a28a2,0x861821862820820820820,[v21,w10,w0,w1,w2,w3,w4,w7,w8]⟩,⟨0x30c30c30c,0x861861861820820820820,[v22,w8,w0,w1,w2,w3,w4,w6,w10]⟩,⟨0x924924924,0x861821862820820820820,[v23,w10,w0,w1,w2,w3,w4,w6,w8]⟩,⟨0xa28a28a28,0x861861861820820820820,[v24,w8,w0,w1,w2,w3,w4,w6,w7]⟩,⟨0xa28a28a28,0x861821862820820820820,[v24,w10,w0,w1,w2,w3,w4,w6,w7]⟩,⟨0xa28a28a28,0x861821861820820820820,[v24,w8,w10,w0,w1,w2,w3,w4,w6,w7]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqB0 : ([s0] : List St).flatMap (kidsLB 67628691390 105312291668557186697918027683670432318895095400549111254310977535 9824920946709367261104160 11) = B0 := rfl
set_option maxRecDepth 100000 in
def fB0 (s : St) := !noptF 67628691390 210462986 67418228404 105312291668557186697918027683670432318895095400549111254310977535 9824920946709367261104160 11 1 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
def v25 : W := ⟨0xdb6db6db6,0x3ffffffffffffffffffffffffffffffffffffffff00003ffff,0xdfabf7eafdfabf7eafdfabf7eafdfabf7eafdfabf7eafdfabf7eaf,0x8150205408150205408150205408150205408150000008150,0xdfabc8150205408150205408150205408150205408150dfabc8150,0x0,0x1000000000000,0x1000000000000⟩
set_option maxRecDepth 100000 in
def v26 : W := ⟨0x79e79e79e,0xfffffffff00003ffff00003fffffffffffff00003fffffffffffff,0x7bfedeffb7bfedeffb7bfedeffb7bfedeffb7bfedeffb7bfedeffb,0x840121004000021004000021004840121004000021004840121004,0x8401210047bfee10047bfee10048401210047bfee1004840121004,0x0,0x40000000000000000,0x40000000000000000⟩
set_option maxRecDepth 100000 in
def U0 : List St := [⟨0xdb6db6db6,0x861861861820820820820,[v25,w0,w1,w2,w3,w4,w6,w7,w10]⟩,⟨0xdb6db6db6,0x861861860820820820820,[v25,w8,w0,w1,w2,w3,w4,w6,w7,w10]⟩,⟨0x79e79e79e,0x861821862820820820820,[v26,w0,w1,w2,w3,w4,w6,w7,w8]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eqU0 : ([s0] : List St).flatMap (kidsLU 67628691390 105312291668557186697918027683670432318895095400549111254310977535 9824920946709367261104160 11) = U0 := rfl
set_option maxRecDepth 100000 in
def fU0 (s : St) := !noptF 67628691390 210462986 67418228404 105312291668557186697918027683670432318895095400549111254310977535 9824920946709367261104160 11 0 s.ls s.pz s.ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a0 : (((B0.drop 0).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a1 : (((B0.drop 1).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a2 : (((B0.drop 2).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a3 : (((B0.drop 3).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a4 : (((B0.drop 4).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a5 : (((B0.drop 5).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a6 : (((B0.drop 6).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a7 : (((B0.drop 7).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a8 : (((B0.drop 8).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a9 : (((B0.drop 9).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a10 : (((B0.drop 10).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a11 : (((B0.drop 11).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a12 : (((B0.drop 12).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a13 : (((B0.drop 13).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a14 : (((B0.drop 14).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a15 : (((B0.drop 15).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a16 : (((B0.drop 16).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a17 : (((B0.drop 17).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a18 : (((B0.drop 18).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cB0a19 : (((B0.drop 19).take 1).all fB0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hB0 : B0.all fB0 = true := by
  change (B0.drop 0).all fB0 = true
  apply all_next _ _ 0 1 cB0a0
  apply all_next _ _ 1 1 cB0a1
  apply all_next _ _ 2 1 cB0a2
  apply all_next _ _ 3 1 cB0a3
  apply all_next _ _ 4 1 cB0a4
  apply all_next _ _ 5 1 cB0a5
  apply all_next _ _ 6 1 cB0a6
  apply all_next _ _ 7 1 cB0a7
  apply all_next _ _ 8 1 cB0a8
  apply all_next _ _ 9 1 cB0a9
  apply all_next _ _ 10 1 cB0a10
  apply all_next _ _ 11 1 cB0a11
  apply all_next _ _ 12 1 cB0a12
  apply all_next _ _ 13 1 cB0a13
  apply all_next _ _ 14 1 cB0a14
  apply all_next _ _ 15 1 cB0a15
  apply all_next _ _ 16 1 cB0a16
  apply all_next _ _ 17 1 cB0a17
  apply all_next _ _ 18 1 cB0a18
  apply all_next _ _ 19 1 cB0a19
  rw [List.drop_eq_nil_of_le (show B0.length ≤ 20 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cU0a0 : (((U0.drop 0).take 3).all fU0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hU0 : U0.all fU0 = true := by
  change (U0.drop 0).all fU0 = true
  apply all_next _ _ 0 3 cU0a0
  rw [List.drop_eq_nil_of_le (show U0.length ≤ 3 by decide +kernel)]
  rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h0 : job.reject s0 = true := by
  have e := expand_refute 67628691390 210462986 67418228404 105312291668557186697918027683670432318895095400549111254310977535 9824920946709367261104160 9 1 [s0] (by decide +kernel) (eqB0.symm ▸ hB0) (eqU0.symm ▸ hU0)
  simpa only [Job.reject, job, Nat.reduceAdd, List.all_cons, List.all_nil, Bool.and_true] using e
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cell {s : St} {r : List St} (a : job.reject s = true) (b : r.all job.reject = true) : (s::r).all job.reject = true := by simp only [List.all_cons,a,b,Bool.true_and]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem result : job.clear = true := (congrArg (fun l : List St => l.all job.reject) recover).trans (cell h0 rfl)
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605.Nad86691afb2d
namespace PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
set_option maxRecDepth 100000 in
theorem subG67628691390k12 : SubRefute 67628691390 12 1 := Nad86691afb2d.job.cert Nad86691afb2d.valid (ball_cons subG1056698302k11 (ball_cons subG50175937454k10 (ball_cons subG63265550010k10 (ball_cons subG65447120700k10 (ball_cons subG66588503998k10 (ball_cons subG67612438462k10 (ball_cons subG67628687422k10 (ball_cons subG67628691328k10 (ball_cons subG647653798k8 (ball_cons subG973319866k8 (ball_cons subG1022607420k8 (ball_cons subG32723558430k8 (ball_cons subG63265549952k8 (ball_cons subG64440487740k8 ball_nil)))))))))))))) Nad86691afb2d.result
set_option maxRecDepth 100000 in
theorem subG46903769792k9 : SubRefute 46903769792 9 1 := Sym605.transfer [(6,8),(12,14),(18,20),(24,26),(30,32)] (B := 50176125824) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG50176125824k9
set_option maxRecDepth 100000 in
theorem subG721599211k8 : SubRefute 721599211 8 1 := Sym605.transfer [(0,12),(1,0),(2,3),(2,24),(5,18),(6,17),(7,5),(8,6),(9,29),(10,7),(11,23),(1,13),(14,8),(15,25),(16,9),(14,19),(14,11),(20,15),(21,16),(22,21),(14,22),(2,14),(20,2),(26,27)] (B := 664694823) (by decide +kernel) (by decide +kernel) (by decide +kernel) subG664694823k8
set_option maxRecDepth 100000 in
def jG51266911215k12 : Job := ⟨0xbefbefbef,0xd8a794b,0xbe23482a4,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x20820820820820820,0x248e38e28a1861860,12,[(0x2fbefbef,12),(0xbaeb80bae,11),(0x3cf3cf3cf,11),(0xbc0befbef,11),(0xbefbef02f,11),(0xaebaebac0,10),(0xbef000bef,10),(0x279e7027,9),(0x2b02baeb,9),(0x2db6d02d,9),(0x9e70009e7,8)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG51266911215k12 : SubRefute 0xbefbefbef 12 1 := jG51266911215k12.cert (by decide +kernel) (ball_cons subG801045487k11 (ball_cons subG50175937454k10 (ball_cons subG16361780175k10 (ball_cons subG50478382063k10 (ball_cons subG51266908207k10 (ball_cons subG46903769792k9 (ball_cons subG51254397935k9 (ball_cons subG664694823k8 (ball_cons subG721599211k8 (ball_cons subG766955565k8 (ball_cons subG42530245095k7 ball_nil))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
def jG68719476735k13 : Job := ⟨0xfffffffff,0xd8b794b,0xff27486b4,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0x820,0x820,13,[(0xfbefbefbe,13),(0xbefbefbef,13)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem subG68719476735k13 : SubRefute 0xfffffffff 13 1 := jG68719476735k13.cert (by decide +kernel) (ball_cons subG67628691390k12 (ball_cons subG51266911215k12 ball_nil)) (by decide +kernel)
end PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605

open PEqualNP.Outside.V_meta_124605__k14.PorTransfer
open PEqualNP.Outside.V_meta_124605__k14.PorTransfer.Grid605
theorem PEqualNP.Outside.V_meta_124605__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 227244363 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 227244363 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := finish_from_certificate subG68719476735k13
