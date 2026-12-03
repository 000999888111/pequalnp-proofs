import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125326__k14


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
              Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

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
  cases hnu : Nat.beq nu 0
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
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
  · change Bool.not (Bool.rec (motive := fun _ => Bool)
      (stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) nu) (noptF cell target ngoal m60 guard (k + 2) (Nat.sub nu 1)) s.ls s.pz s.ws)
      (stepF0 cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2) 0) s.ls s.pz s.ws)
      (Nat.beq nu 0)) = true
    rw [hnu]; simp only [Bool.not_eq_true']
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
def TARGET_FULL : ℕ := 6075089166

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]

def avM (raw : List ℕ) (M : ℕ) : Finset ℕ := (raw.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (raw : List ℕ) (M k nu : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k nu ((avM raw) M)

lemma subRefute_cap_k {raw : List ℕ} {M k nu : ℕ} (h : SubRefute raw M k k) : SubRefute raw M k nu :=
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

def mkInpw (raw : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (raw.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (raw : List ℕ) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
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
  raw.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (raw.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

theorem prove_submat {raw : List ℕ} {M target ngoal m60 guard binit K nu : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode raw M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute raw p.1 (p.2 - 1) nu)
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K nu s.ls s.pz s.ws) = true) :
    SubRefute raw M K nu := by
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
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) nu ((avM raw) p.1) := by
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
  have hinv_l : LaneInv (avM raw) lanes nu nu K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, (avM raw) (lanes.getD idx (0, 0)).1, by omega, Finset.Subset.refl _, ?_, by omega⟩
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

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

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

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false

def uCount (gs : List Gate) : ℕ :=
  (gs.filter fun (g : Gate) => isNotOp g.op).length

theorem uCount_le_length (gs : List Gate) : uCount gs ≤ gs.length :=
  List.length_filter_le _ gs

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

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (6075089166 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel


end CircP
end PEqualNP.Outside.V_meta_125326__k14

namespace PEqualNP.Outside.V_meta_125326__k14

def stock (bank : Nat) : List Nat :=
  (INP_ALL.zipIdx.filter (fun q => bank.testBit q.2)).map Prod.fst

abbrev available (m b : Nat) := avM (stock b) m
abbrev impossible (m b k : Nat) := SubRefute (stock b) m k 13

theorem projectCase {m b p c k : Nat}
    (sub : p &&& m = p)
    (agree : (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p)
    (proper : TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (coverage : ∀ w ∈ available m b, inAvailM p (available p c) (w &&& p))
    (child : impossible p c k) : impossible m b k := by
  intro h
  obtain ⟨zs, len, s, hs, path⟩ := exists_min_por h
  obtain ⟨n, u, hn, hu, built⟩ := liveTrace_proj_submat sub (agree ▸ proper.1) (agree ▸ proper.2) zs s
    (available p c) (livePor_to_trace path) (fun w hw => coverage w (hs hw))
  rw [agree] at built
  exact child (build_mono (build_mono_u built hu) (by omega))

theorem splitCase {m b p c k : Nat}
    (sub : p &&& m = p)
    (agree : (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p)
    (proper : TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (coverage : ∀ w ∈ available m b, inAvailM p (available p c) (w &&& p))
    (flat : ∀ w ∈ available m b, w ∉ available m c → isFlatOn p w = true)
    (used : impossible p c k) (omitted : impossible m c (k+1)) :
    impossible m b (k+1) := by
  intro h
  obtain ⟨zs, len, s, hs, path⟩ := exists_min_por h
  have tr := livePor_to_trace path
  by_cases incl : s ⊆ available m c
  · exact omitted (build_mono (build_subset (liveTrace_to_build tr) incl) len)
  · obtain ⟨w, hw, absent⟩ := Finset.not_subset.mp incl
    have pos : 0 < (s.filter (fun x => isFlatOn p x = true)).card :=
      Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, flat w (hs hw) absent⟩⟩
    obtain ⟨n, u, hn, hu, built⟩ := liveTrace_proj_submat sub (agree ▸ proper.1) (agree ▸ proper.2) zs s
      (available p c) tr (fun x hx => coverage x (hs hx))
    rw [agree] at built
    exact used (build_mono (build_mono_u built hu) (by omega))

theorem absentCase {m b k i j : Nat}
    (mask : m.testBit i = m.testBit j)
    (goal : (TARGET_FULL &&& m).testBit i ≠ (TARGET_FULL &&& m).testBit j)
    (inputs : ∀ w ∈ available m b, w.testBit i = w.testBit j) : impossible m b k := by
  intro h
  obtain ⟨zs, _, s, hs, path⟩ := exists_min_por h
  obtain ⟨w, hw, diff⟩ := liveTrace_separates (fun v : Nat => v.testBit i ≠ v.testBit j) goal
    (by
      intro a b z hz hd
      by_contra! same
      rcases (Finset.mem_insert.mp (Finset.mem_filter.mp hz).1) with rfl | other
      · exact hd (by simp only [Nat.testBit_and, same.1, same.2])
      · obtain rfl := Finset.mem_singleton.mp other
        exact hd (by simp only [Nat.testBit_or, same.1, same.2]))
    (by
      intro a z hz hd ha
      obtain rfl := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      exact hd (by simp only [Nat.testBit_xor, mask, ha]))
    (livePor_to_trace path)
  exact diff (inputs w (hs hw))

theorem bankCase {m b c k : Nat} (inc : available m b ⊆ available m c)
    (child : impossible m c k) : impossible m b k :=
  fun h => child (build_subset h inc)

end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
def paramsSep (m t : Nat) := 2 ^ (mkPairs m t (List.range NM)).length - 1

def certData (m b k : Nat) (ls : List (Nat × Nat)) :=
  let t := TARGET_FULL &&& m
  checkNode (stock b) m t (m ^^^ t) (paramsSep m t) (packedGuard ls.length) (packedBInit k ls)
    k ls (mkInpw (stock b) m t ls)

def certEval (m b k : Nat) (ls : List (Nat × Nat)) :=
  let t := TARGET_FULL &&& m
  let sep := paramsSep m t
  let guard := packedGuard ls.length
  let init := packedBInit k ls
  let raw := mkInpw (stock b) m t ls
  let states := (raw.sublists.filter (okRoot sep guard init k)).map (fun l => (⟨0,init - sumC l,l⟩ : St))
  states.all (fun s => !noptF m t (m ^^^ t) sep guard k 13 s.ls s.pz s.ws)

theorem certBound {m b k : Nat} {ls : List (Nat × Nat)}
    (children : ∀ p ∈ ls, impossible p.1 b (p.2 - 1))
    (dataOk : certData m b k ls = true)
    (rootsOk : certEval m b k ls = true) : impossible m b k :=
  prove_submat dataOk children rootsOk

theorem stockProjection {m b p : Nat} (sub : p &&& m = p) :
    ∀ w ∈ available m b, inAvailM p (available p b) (w &&& p) := by
  intro w hw
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)
  have he : a &&& m &&& p = a &&& p := by
    rw [Nat.and_assoc, Nat.and_comm m p, sub]
  rw [he]
  by_cases h0 : a &&& p = 0
  · exact Or.inl h0
  by_cases h1 : a &&& p = p
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩), h0, h1⟩))

theorem certRestrict {m b p k : Nat}
    (chk : p &&& m = p ∧ (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p ∧
      TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (sub : impossible p b k) : impossible m b k :=
  projectCase chk.1 chk.2.1 chk.2.2 (stockProjection chk.1) sub

end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
inductive ReplayTree where
  | d
  | s (count : Nat) (head tail : ReplayTree)
  | e (binary unary : ReplayTree)

def noStates (m t z sep guard k nu : Nat) (ss : List St) : Bool :=
  ss.all (fun s => !noptF m t z sep guard k nu s.ls s.pz s.ws)

def Replay (m t z sep guard : Nat) : ReplayTree → Nat → Nat → List St → Prop
  | .d, k, nu, ss => noStates m t z sep guard k nu ss = true
  | .s n a b, k, nu, ss => Replay m t z sep guard a k nu (ss.take n) ∧ Replay m t z sep guard b k nu (ss.drop n)
  | .e a u, k+3, nu, ss => ss.all (fun s => !isGoalW t s.ws) = true ∧
    Replay m t z sep guard a (k+2) nu (ss.flatMap ((if Nat.beq nu 0 then kidsL0 else kidsLB) m sep guard (k+2))) ∧
    (if Nat.beq nu 0 then True else Replay m t z sep guard u (k+2) (nu-1) (ss.flatMap (kidsLU m sep guard (k+2))))
  | .e _ _, _, _, _ => False

theorem replaySound {m t z sep guard : Nat} (tree : ReplayTree) (k nu : Nat) (ss : List St)
    (ok : Replay m t z sep guard tree k nu ss) : noStates m t z sep guard k nu ss = true := by
  induction tree generalizing ss k nu with
  | d => exact ok
  | s n _ _ ia ib =>
    exact all_first ss _ n (ia k nu (ss.take n) ok.1) (ib k nu (ss.drop n) ok.2)
  | e a u ih iu =>
    match k with
    | 0 | 1 | 2 => exact False.elim ok
    | k+3 =>
      apply expand_refute m t z sep guard k nu ss ok.1
      · have hb := ih (k+2) nu _ ok.2.1
        cases h : Nat.beq nu 0 <;> simpa only [h, Bool.false_eq_true, ite_false, ite_true, noStates] using hb
      · have hu := ok.2.2
        cases h : Nat.beq nu 0
        · simp only [h, Bool.false_eq_true, if_false] at hu ⊢
          exact iu (k+2) (nu-1) _ hu
        · simp [h]
def compactW (tt lo hi a b : Nat) : W := ⟨tt,lo,hi,lo &&& (lo ^^^ hi),lo ^^^ hi,a,b,a ||| b⟩

def initialStates (w : List W) (sep guard init k : Nat) : List St :=
  (w.sublists.filter (okRoot sep guard init k)).map (fun l => ⟨0,init - sumC l,l⟩)
end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
def word60 (xs : List Nat) := xs.foldr (fun a b => a ||| (b <<< 60)) 0
def positions (xs : List Nat) := xs.foldl (fun w i => w ||| (1 <<< i)) 0
def rootCode (ws : List W) (init code : Nat) : St :=
  let chosen := (ws.zipIdx.filter (fun q => code.testBit q.2)).map Prod.fst
  ⟨0,init - sumC chosen,chosen⟩
end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x0 : impossible 11448363 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x1 : impossible 11814088715 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x2 : impossible 45108338730 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x3 : impossible 46171074603 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x4L : List (Nat × Nat) := [(11448363,7),(11814088715,7),(45108338730,7),(46171074603,7)]
def h4095x4W : List W := [compactW 43 1048575 3381001479785475 0 0,compactW 176128 1099510579200 13524005919141900 0 0,compactW 11272192 1124800395214848 126224055245324400 262144 0,compactW 46170898432 1151795604700004352 1009792441962595200 1 0,compactW 1074008065 1151795604700004352 23667010358498325 4096 0,compactW 2148016130 1124800395215871 153272067083608200 0 0,compactW 8592064520 1073740800 324576142059405600 0 0,compactW 34368258080 1098437885952 651406285105334850 64 0]
def h4095x4T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x4D : checkNode (stock 4095) 46182346795 1074429962 45107916833 1152921504606846975 8521760 8788065 8 h4095x4L h4095x4W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x4R : noStates 46182346795 1074429962 45107916833 1152921504606846975 8521760 8 13 (initialStates h4095x4W 1152921504606846975 8521760 8788065 8) = true := by
  rw [show initialStates h4095x4W 1152921504606846975 8521760 8788065 8 = [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255].map (rootCode h4095x4W 8788065) from rfl]
  apply replaySound h4095x4T
  simp only [h4095x4T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x4 : impossible 46182346795 4095 8 :=
  prove_submat h4095x4D (ball_cons h4095x0 (ball_cons h4095x1 (ball_cons h4095x2 (ball_cons h4095x3 ball_nil)))) h4095x4R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x5 : impossible 11182122 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x6 : impossible 715825152 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x7 : impossible 170434560 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x8 : impossible 570564642 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x9 : impossible 715825194 4095 6 :=
  certBound (ls := [(11182122,6),(715825152,5),(170434560,4),(570564642,4)]) (ball_cons h4095x5 (ball_cons h4095x6 (ball_cons h4095x7 (ball_cons h4095x8 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x10 : impossible 732868608 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x11 : impossible 732868651 4095 7 :=
  certBound (ls := [(11448363,7),(715825194,7),(732868608,6)]) (ball_cons h4095x0 (ball_cons h4095x9 (ball_cons h4095x10 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x12 : impossible 38168309795 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x13 : impossible 11811205131 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x14 : impossible 11995754507 4095 5 :=
  certRestrict (by decide +kernel) h4095x13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x15 : impossible 46892494891 4095 7 :=
  certBound (ls := [(38168309795,7),(46171074603,7),(11995754507,6)]) (ball_cons h4095x12 (ball_cons h4095x3 (ball_cons h4095x14 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x16 : impossible 38168166435 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x17 : impossible 38177341475 4095 5 :=
  certRestrict (by decide +kernel) h4095x16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x18 : impossible 44711280681 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x19 : impossible 44722028585 4095 5 :=
  certRestrict (by decide +kernel) h4095x18

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x20 : impossible 46892318763 4095 5 :=
  certRestrict (by decide +kernel) h4095x16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x21 : impossible 11998593024 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x22 : impossible 46903590912 4095 5 :=
  certRestrict (by decide +kernel) h4095x21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x23 : impossible 11814043659 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x24 : impossible 46903590955 4095 7 :=
  certBound (ls := [(38177341475,6),(44722028585,6),(46892318763,6),(46903590912,6),(11814043659,6)]) (ball_cons h4095x17 (ball_cons h4095x19 (ball_cons h4095x20 (ball_cons h4095x22 (ball_cons h4095x23 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x25 : impossible 11998638091 4095 7 :=
  certBound (ls := [(11814088715,7),(11995754507,6)]) (ball_cons h4095x1 (ball_cons h4095x14 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x26 : impossible 45812981802 4095 7 :=
  certBound (ls := [(715825194,7),(45108338730,7)]) (ball_cons h4095x9 (ball_cons h4095x2 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x27 : impossible 44722196521 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x28 : impossible 11998638080 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x29 : impossible 46903767083 4095 9 :=
  certBound (ls := [(46182346795,9),(732868651,8),(46892494891,8),(46903590955,8),(11998638091,8),(45812981802,8),(44722196521,7),(11998638080,7),(38168309795,7)]) (ball_cons h4095x4 (ball_cons h4095x11 (ball_cons h4095x15 (ball_cons h4095x24 (ball_cons h4095x25 (ball_cons h4095x26 (ball_cons h4095x27 (ball_cons h4095x28 (ball_cons h4095x12 ball_nil))))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x30 : impossible 13958696973 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x31 : impossible 39728599077 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x32 : impossible 44023582761 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x33 : impossible 47244820524 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x34 : impossible 48318566445 4095 7 :=
  certBound (ls := [(13958696973,6),(39728599077,6),(44023582761,6),(47244820524,6)]) (ball_cons h4095x30 (ball_cons h4095x31 (ball_cons h4095x32 (ball_cons h4095x33 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x35 : impossible 11980845 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x36 : impossible 13962104845 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x37 : impossible 13962104832 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x38 : impossible 39738298368 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x39 : impossible 48318566400 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x40 : impossible 11714560 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x41 : impossible 47256354816 4095 3 :=
  certRestrict (by decide +kernel) h4095x40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x42 : impossible 48330362880 4095 6 :=
  certBound (ls := [(13962104832,6),(39738298368,6),(48318566400,5),(47256354816,4)]) (ball_cons h4095x37 (ball_cons h4095x38 (ball_cons h4095x39 (ball_cons h4095x41 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x43 : impossible 44034330665 4095 5 :=
  certRestrict (by decide +kernel) h4095x32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x44 : impossible 11714604 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x45 : impossible 48330362925 4095 8 :=
  certBound (ls := [(48318566445,8),(11980845,7),(13962104845,7),(48330362880,7),(44034330665,6),(11714604,6),(39738298368,6)]) (ball_cons h4095x34 (ball_cons h4095x35 (ball_cons h4095x36 (ball_cons h4095x42 (ball_cons h4095x43 (ball_cons h4095x44 (ball_cons h4095x38 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x46 : impossible 14176747533 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x47 : impossible 40349204517 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x48 : impossible 47982837804 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x49 : impossible 49073356845 4095 7 :=
  certBound (ls := [(14176747533,6),(40349204517,6),(44711280681,6),(47982837804,6)]) (ball_cons h4095x46 (ball_cons h4095x47 (ball_cons h4095x18 (ball_cons h4095x48 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x50 : impossible 766771245 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x51 : impossible 14180155405 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x52 : impossible 14180155392 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x53 : impossible 40358903808 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x54 : impossible 49073356800 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x55 : impossible 749731840 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x56 : impossible 47994372096 4095 3 :=
  certRestrict (by decide +kernel) h4095x55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x57 : impossible 49085153280 4095 6 :=
  certBound (ls := [(14180155392,6),(40358903808,6),(49073356800,5),(47994372096,4)]) (ball_cons h4095x52 (ball_cons h4095x53 (ball_cons h4095x54 (ball_cons h4095x56 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x58 : impossible 749731884 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x59 : impossible 49085153325 4095 8 :=
  certBound (ls := [(49073356845,8),(766771245,7),(14180155405,7),(49085153280,7),(44722028585,6),(749731884,6),(40358903808,6)]) (ball_cons h4095x49 (ball_cons h4095x50 (ball_cons h4095x51 (ball_cons h4095x57 (ball_cons h4095x19 (ball_cons h4095x58 (ball_cons h4095x53 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x60 : impossible 49073541165 4095 7 :=
  certRestrict (by decide +kernel) h4095x34

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x61 : impossible 13089423360 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x62 : impossible 9814708224 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x63 : impossible 14176800768 4095 3 :=
  certRestrict (by decide +kernel) h4095x62

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x64 : impossible 14180208640 4095 6 :=
  certBound (ls := [(13962104832,6),(14180155392,6),(13089423360,5),(14176800768,4)]) (ball_cons h4095x37 (ball_cons h4095x52 (ball_cons h4095x61 (ball_cons h4095x63 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x65 : impossible 39268270080 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x66 : impossible 35987263488 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x67 : impossible 40349356032 4095 3 :=
  certRestrict (by decide +kernel) h4095x66

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x68 : impossible 40359055360 4095 6 :=
  certBound (ls := [(39738298368,6),(40358903808,6),(39268270080,5),(40349356032,4)]) (ball_cons h4095x38 (ball_cons h4095x53 (ball_cons h4095x65 (ball_cons h4095x67 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x69 : impossible 44722196480 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x70 : impossible 749912064 4095 3 :=
  certRestrict (by decide +kernel) h4095x40

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x71 : impossible 49085337600 4095 7 :=
  certBound (ls := [(14180208640,7),(40359055360,7),(48330362880,7),(49085153280,7),(44722196480,5),(749912064,4)]) (ball_cons h4095x64 (ball_cons h4095x68 (ball_cons h4095x42 (ball_cons h4095x57 (ball_cons h4095x69 (ball_cons h4095x70 ball_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x72 : impossible 14180208653 4095 7 :=
  certBound (ls := [(13962104845,7),(14180208640,7)]) (ball_cons h4095x36 (ball_cons h4095x64 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x73 : impossible 738377772 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x74 : impossible 204521484 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x75 : impossible 749912108 4095 6 :=
  certBound (ls := [(11714604,6),(749731884,6),(738377772,5),(204521484,5)]) (ball_cons h4095x44 (ball_cons h4095x58 (ball_cons h4095x73 (ball_cons h4095x74 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x76 : impossible 39258832932 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x77 : impossible 40349356069 4095 6 :=
  certBound (ls := [(39728599077,6),(40349204517,6),(39258832932,5),(40349356032,4)]) (ball_cons h4095x31 (ball_cons h4095x47 (ball_cons h4095x76 (ball_cons h4095x67 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x78 : impossible 49085337645 4095 9 :=
  certBound (ls := [(48330362925,9),(49085153325,9),(49073541165,8),(49085337600,8),(14180208653,8),(749912108,7),(40349356069,7)]) (ball_cons h4095x45 (ball_cons h4095x59 (ball_cons h4095x60 (ball_cons h4095x71 (ball_cons h4095x72 (ball_cons h4095x75 (ball_cons h4095x77 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x79 : impossible 50478379055 4095 9 :=
  certBound (ls := [(46182346795,9),(48330362925,9)]) (ball_cons h4095x4 (ball_cons h4095x45 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x80 : impossible 238608384 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x81 : impossible 15036112896 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x82 : impossible 15267323904 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x83 : impossible 15270936576 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x84 : impossible 15270993920 4095 7 :=
  certBound (ls := [(238608384,6),(15036112896,6),(15267323904,6),(15270936576,6)]) (ball_cons h4095x80 (ball_cons h4095x81 (ball_cons h4095x82 (ball_cons h4095x83 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x85 : impossible 7635468288 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x86 : impossible 16361717760 4095 7 :=
  certBound (ls := [(7635468288,6),(11998593024,6),(14180155392,6),(15270936576,6)]) (ball_cons h4095x85 (ball_cons h4095x21 (ball_cons h4095x52 (ball_cons h4095x83 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x87 : impossible 7635496960 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x88 : impossible 16361779200 4095 8 :=
  certBound (ls := [(15270993920,8),(16361717760,8),(7635496960,7),(11998638080,7),(14180208640,7)]) (ball_cons h4095x84 (ball_cons h4095x86 (ball_cons h4095x87 (ball_cons h4095x28 (ball_cons h4095x64 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x89 : impossible 647651328 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x90 : impossible 40812306432 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x91 : impossible 41439879168 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x92 : impossible 41449684992 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x93 : impossible 41449840640 4095 7 :=
  certBound (ls := [(647651328,6),(40812306432,6),(41439879168,6),(41449684992,6)]) (ball_cons h4095x89 (ball_cons h4095x90 (ball_cons h4095x91 (ball_cons h4095x92 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x94 : impossible 38177341440 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x95 : impossible 42540466176 4095 7 :=
  certBound (ls := [(7635468288,6),(38177341440,6),(40358903808,6),(41449684992,6)]) (ball_cons h4095x85 (ball_cons h4095x94 (ball_cons h4095x53 (ball_cons h4095x92 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x96 : impossible 38177484800 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x97 : impossible 42540625920 4095 8 :=
  certBound (ls := [(41449840640,8),(42540466176,8),(7635496960,7),(38177484800,7),(40359055360,7)]) (ball_cons h4095x93 (ball_cons h4095x95 (ball_cons h4095x87 (ball_cons h4095x96 (ball_cons h4095x68 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x98 : impossible 50176122880 4095 7 :=
  certRestrict (by decide +kernel) h4095x84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x99 : impossible 255651840 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x100 : impossible 783998976 4095 6 :=
  certBound (ls := [(238608384,6),(647651328,6),(715825152,5)]) (ball_cons h4095x80 (ball_cons h4095x89 (ball_cons h4095x6 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x101 : impossible 801042432 4095 7 :=
  certBound (ls := [(255651840,7),(783998976,7)]) (ball_cons h4095x99 (ball_cons h4095x100 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x102 : impossible 16110120960 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x103 : impossible 50478379008 4095 7 :=
  certBound (ls := [(16110120960,7),(48330362880,7)]) (ball_cons h4095x102 (ball_cons h4095x42 ball_nil)) (by decide +kernel) (by decide +kernel)

def h4095x104L : List (Nat × Nat) := [(16361779200,9),(42540625920,9),(49085337600,8),(50176122880,8),(801042432,8),(50478379008,8)]
def h4095x104n0 : Nat := word60 [252324784593975303,1879966144]
def h4095x104n1 : Nat := word60 [865676772144955448,15039729153]
def h4095x104n2 : Nat := word60 [1152903912420802560,131071]
def h4095x104n3 : Nat := word60 [3379349793669312,51564785670]
def h4095x104n4 : Nat := word60 [0,549755682816]
def h4095x104n5 : Nat := word60 [31540598074246912,481271332920]
def h4095x104n6 : Nat := word60 [0,268304384]
def h4095x104n7 : Nat := word60 [325544030123477065,19605361218]
def h4095x104n8 : Nat := word60 [76598595323171074,69290180744]
def h4095x104n9 : Nat := word60 [17583596109824,549487378432]
def h4095x104n10 : Nat := word60 [146438491059003524,35450790148]
def h4095x104n11 : Nat := word60 [1116892707587885055,63]
def h4095x104n12 : Nat := word60 [585753964236014096,141803160592]
def h4095x104n13 : Nat := word60 [4192256,131008]
def h4095x104n14 : Nat := word60 [18586423865181216,283606321185]
def h4095x104n15 : Nat := word60 [1152921504606846975,549755813887]
def h4095x104W : List W := [compactW 192512 4194303 h4095x104n0 0 0,compactW 12320768 17592181850112 h4095x104n1 0 0,compactW 788529152 h4095x104n2 h4095x104n3 1073741824 0,compactW 50465865728 h4095x104n4 h4095x104n5 16777216 0,compactW 1090785280 h4095x104n6 h4095x104n7 262144 0,compactW 2181570560 36011213418659840 h4095x104n8 4096 0,compactW 4363141120 h4095x104n9 h4095x104n10 0 0,compactW 8726282240 h4095x104n11 h4095x104n12 64 0,compactW 34905128960 h4095x104n13 h4095x104n14 1 0]
def h4095x104T : ReplayTree := (.s 3 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x104D : checkNode (stock 4095) 51266908160 6075088896 45191819264 h4095x104n15 34905131040 35995916320 9 h4095x104L h4095x104W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x104R : noStates 51266908160 6075088896 45191819264 h4095x104n15 34905131040 9 13 (initialStates h4095x104W h4095x104n15 34905131040 35995916320 9) = true := by
  rw [show initialStates h4095x104W h4095x104n15 34905131040 35995916320 9 = [119, 123, 125, 126, 127].map (rootCode h4095x104W 35995916320) from rfl]
  apply replaySound h4095x104T
  simp only [h4095x104T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x104 : impossible 51266908160 4095 9 :=
  prove_submat h4095x104D (ball_cons h4095x88 (ball_cons h4095x97 (ball_cons h4095x71 (ball_cons h4095x98 (ball_cons h4095x101 (ball_cons h4095x103 ball_nil)))))) h4095x104R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x105 : impossible 3727374 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x106 : impossible 188462 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x107 : impossible 12247086 4095 6 :=
  certBound (ls := [(11182122,6),(11714604,6),(3727374,5),(188462,5)]) (ball_cons h4095x5 (ball_cons h4095x44 (ball_cons h4095x105 (ball_cons h4095x106 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x108 : impossible 204472332 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x109 : impossible 238551054 4095 3 :=
  certRestrict (by decide +kernel) h4095x108

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x110 : impossible 2662410 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x111 : impossible 238608398 4095 6 :=
  certBound (ls := [(238608384,6),(3727374,5),(204521484,5),(238551054,4),(2662410,4)]) (ball_cons h4095x80 (ball_cons h4095x105 (ball_cons h4095x74 (ball_cons h4095x109 (ball_cons h4095x110 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x112 : impossible 637689894 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x113 : impossible 647495718 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x114 : impossible 647651366 4095 6 :=
  certBound (ls := [(637689894,6),(647651328,6),(647495718,5)]) (ball_cons h4095x112 (ball_cons h4095x89 (ball_cons h4095x113 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x115 : impossible 172074 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x116 : impossible 738197548 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x117 : impossible 771940398 4095 6 :=
  certBound (ls := [(637689894,6),(738377772,5),(172074,4),(738197548,4)]) (ball_cons h4095x112 (ball_cons h4095x73 (ball_cons h4095x115 (ball_cons h4095x116 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x118 : impossible 783810560 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x119 : impossible 238551040 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x120 : impossible 783810606 4095 6 :=
  certBound (ls := [(749731884,6),(647495718,5),(783810560,5),(238551040,4)]) (ball_cons h4095x58 (ball_cons h4095x113 (ball_cons h4095x118 (ball_cons h4095x119 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x121 : impossible 783999022 4095 8 :=
  certBound (ls := [(12247086,7),(238608398,7),(647651366,7),(715825194,7),(749912108,7),(771940398,7),(783810606,7),(783998976,7)]) (ball_cons h4095x107 (ball_cons h4095x111 (ball_cons h4095x114 (ball_cons h4095x9 (ball_cons h4095x75 (ball_cons h4095x117 (ball_cons h4095x120 (ball_cons h4095x100 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x122 : impossible 15036112910 4095 6 :=
  certBound (ls := [(15036112896,6),(3727374,5)]) (ball_cons h4095x81 (ball_cons h4095x105 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x123 : impossible 49392312366 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x124L : List (Nat × Nat) := [(12247086,7),(15036112910,7),(45108338730,7),(49392312366,7)]
def h4095x124n0 : Nat := word60 [1080863910568919040,15]
def h4095x124n1 : Nat := word60 [63297651233317088,14]
def h4095x124n2 : Nat := word60 [1152640029630201600,15]
def h4095x124n3 : Nat := word60 [113031520059494801,9]
def h4095x124n4 : Nat := word60 [1152921504606846975,15]
def h4095x124W : List W := [compactW 46 16777215 72340172838076673 0 0,compactW 188416 1099494850560 434041037028460038 0 0,compactW 12058624 72056494526300160 1736164148113840152 262144 0,compactW 49392123904 h4095x124n0 h4095x124n1 1 0,compactW 2148016130 280375465083135 2459565876494606882 0 0,compactW 4296032260 h4095x124n2 289360691352306692 4096 0,compactW 8592064520 4294901760 5208492444341520456 0 0,compactW 34368258080 1095216660480 h4095x124n3 64 0]
def h4095x124T : ReplayTree := (.s 14 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x124D : checkNode (stock 4095) 49404370990 4296704014 45107666976 h4095x124n4 8521760 8788065 8 h4095x124L h4095x124W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x124R : noStates 49404370990 4296704014 45107666976 h4095x124n4 8521760 8 13 (initialStates h4095x124W h4095x124n4 8521760 8788065 8) = true := by
  rw [show initialStates h4095x124W h4095x124n4 8521760 8788065 8 = [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255].map (rootCode h4095x124W 8788065) from rfl]
  apply replaySound h4095x124T
  simp only [h4095x124T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x124 : impossible 49404370990 4095 8 :=
  prove_submat h4095x124D (ball_cons h4095x107 (ball_cons h4095x122 (ball_cons h4095x2 (ball_cons h4095x123 ball_nil)))) h4095x124R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x125 : impossible 7633661959 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x126 : impossible 15267266574 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x127 : impossible 15267323918 4095 6 :=
  certBound (ls := [(15267323904,6),(15267266574,5)]) (ball_cons h4095x82 (ball_cons h4095x126 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x128 : impossible 16106188815 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x129 : impossible 7633633287 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x130 : impossible 16357785615 4095 6 :=
  certBound (ls := [(7633633287,6),(14176747533,6),(15267266574,5)]) (ball_cons h4095x129 (ball_cons h4095x46 (ball_cons h4095x126 ball_nil))) (by decide +kernel) (by decide +kernel)

def h4095x131L : List (Nat × Nat) := [(7633661959,7),(15267323918,7),(16106188815,7),(16357785615,7)]
def h4095x131n0 : Nat := word60 [1152640029630136320,15]
def h4095x131n1 : Nat := word60 [54255129628557504,12]
def h4095x131n2 : Nat := word60 [1080863910568984320,15]
def h4095x131n3 : Nat := word60 [1152921504606846975,15]
def h4095x131W : List W := [compactW 15 16777215 72340172838076673 0 0,compactW 61440 4278190080 1012762419733073422 262144 0,compactW 251658240 281470681743360 3472328296227680304 4096 0,compactW 16106127360 h4095x131n0 h4095x131n1 0 0,compactW 1090523137 71776119061217280 1374463283923456787 64 0,compactW 2181046274 1095216660735 4919131752989213764 0 0,compactW 4362092548 h4095x131n2 2893606913523066920 0 0,compactW 8724185096 280379759984640 9259542123273814144 1 0]
def h4095x131T : ReplayTree := (.s 15 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x131D : checkNode (stock 4095) 16357847055 5536514062 10821332993 h4095x131n3 8521760 8788065 8 h4095x131L h4095x131W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x131R : noStates 16357847055 5536514062 10821332993 h4095x131n3 8521760 8 13 (initialStates h4095x131W h4095x131n3 8521760 8788065 8) = true := by
  rw [show initialStates h4095x131W h4095x131n3 8521760 8788065 8 = [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255].map (rootCode h4095x131W 8788065) from rfl]
  apply replaySound h4095x131T
  simp only [h4095x131T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x131 : impossible 16357847055 4095 8 :=
  prove_submat h4095x131D (ball_cons h4095x125 (ball_cons h4095x127 (ball_cons h4095x128 (ball_cons h4095x130 ball_nil)))) h4095x131R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x132 : impossible 40802344998 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x133 : impossible 41439723558 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x134 : impossible 41439879206 4095 7 :=
  certBound (ls := [(637689894,6),(40802344998,6),(41439723558,6),(41439879168,6)]) (ball_cons h4095x112 (ball_cons h4095x132 (ball_cons h4095x133 (ball_cons h4095x91 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x135 : impossible 42530242599 4095 7 :=
  certBound (ls := [(7633633287,6),(38168166435,6),(40349204517,6),(41439723558,6)]) (ball_cons h4095x129 (ball_cons h4095x16 (ball_cons h4095x47 (ball_cons h4095x133 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x136 : impossible 42530402343 4095 8 :=
  certBound (ls := [(41439879206,8),(42530242599,8),(7633661959,7),(38168309795,7),(40349356069,7)]) (ball_cons h4095x134 (ball_cons h4095x135 (ball_cons h4095x125 (ball_cons h4095x12 (ball_cons h4095x77 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x137 : impossible 6543114246 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x138 : impossible 15270936590 4095 6 :=
  certBound (ls := [(15270936576,6),(15267266574,5),(204472332,4),(6543114246,4)]) (ball_cons h4095x83 (ball_cons h4095x126 (ball_cons h4095x108 (ball_cons h4095x137 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x139 : impossible 7518027783 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x140 : impossible 16110059535 4095 6 :=
  certBound (ls := [(11814043659,6),(7518027783,5)]) (ball_cons h4095x23 (ball_cons h4095x139 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x141 : impossible 16361717775 4095 8 :=
  certBound (ls := [(16361717760,8),(14180155405,7),(15270936590,7),(16110059535,7),(16357785615,7),(7633633287,6)]) (ball_cons h4095x86 (ball_cons h4095x51 (ball_cons h4095x138 (ball_cons h4095x140 (ball_cons h4095x130 (ball_cons h4095x129 ball_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x142 : impossible 654471207 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x143 : impossible 664694823 4095 7 :=
  certBound (ls := [(647651366,7),(654471207,7)]) (ball_cons h4095x114 (ball_cons h4095x142 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x144 : impossible 766955565 4095 7 :=
  certBound (ls := [(11980845,7),(749912108,7)]) (ball_cons h4095x35 (ball_cons h4095x75 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x145 : impossible 42540466215 4095 7 :=
  certRestrict (by decide +kernel) h4095x135

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x146 : impossible 12513327 4095 7 :=
  certBound (ls := [(11448363,7),(12247086,7)]) (ball_cons h4095x0 (ball_cons h4095x107 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x147 : impossible 788721711 4095 7 :=
  certBound (ls := [(654471207,7),(771940398,7)]) (ball_cons h4095x142 (ball_cons h4095x117 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x148 : impossible 800849967 4095 7 :=
  certBound (ls := [(766771245,7),(783810606,7)]) (ball_cons h4095x50 (ball_cons h4095x120 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x149 : impossible 41449840678 4095 7 :=
  certRestrict (by decide +kernel) h4095x134

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x150 : impossible 41876090919 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x151 : impossible 41886314535 4095 6 :=
  certRestrict (by decide +kernel) h4095x150

def h4095x152L : List (Nat × Nat) := [(46903767083,10),(49085337645,10),(50478379055,10),(51266908160,10),(783999022,9),(46182346795,9),(48330362925,9),(49404370990,9),(16357847055,9),(42530402343,9),(16361717775,9),(49085153325,9),(42540625920,9),(664694823,8),(766955565,8),(46892494891,8),(49073541165,8),(42540466215,8),(50176122880,8),(12513327,8),(788721711,8),(800849967,8),(801042432,8),(50478379008,8),(11998638091,8),(41449840678,8),(48318566445,8),(41439879206,8),(16361717760,8),(42540466176,8),(15270993920,8),(41449840640,8),(41886314535,7)]
def h4095x152n0 : Nat := word60 [13512448350904323,432398347228938336,25168896]
def h4095x152n1 : Nat := positions [18,72,108,132,138,168,174,180,186]
def h4095x152n2 : Nat := word60 [1152920954851033088,31]
def h4095x152n3 : Nat := word60 [126116184608440348,576953393649550208,234909699]
def h4095x152n4 : Nat := positions [60,66,102,126,168,174]
def h4095x152n5 : Nat := word60 [0,2147483616]
def h4095x152n6 : Nat := word60 [1008929476867522784,3941130769013760,1879277596]
def h4095x152n7 : Nat := positions [48,54,90,96,120,156,162]
def h4095x152n8 : Nat := word60 [0,1152921502459363328,1023]
def h4095x152n9 : Nat := word60 [422264010965760,13512448350904323,6443237472]
def h4095x152n10 : Nat := positions [12,30,36,42,114,138,156,192]
def h4095x152n11 : Nat := word60 [0,0,68719475712]
def h4095x152n12 : Nat := word60 [3941130769013760,126116184608440348,60136883072]
def h4095x152n13 : Nat := positions [24,78,84,114,120,126,132]
def h4095x152n14 : Nat := word60 [0,0,8387584]
def h4095x152n15 : Nat := word60 [166794284331475237,725731080179819681,2458162212]
def h4095x152n16 : Nat := positions [24,42,108,150,162,180,186]
def h4095x152n17 : Nat := word60 [8191,17590038822880]
def h4095x152n18 : Nat := word60 [36596214283699208,18157352471527684,8658100353]
def h4095x152n19 : Nat := positions [6,36,66,84,96,156]
def h4095x152n20 : Nat := word60 [67100672,2147221504,68711088128]
def h4095x152n21 : Nat := word60 [72347900545466896,9289808241246722,4429725762]
def h4095x152n22 : Nat := positions [0,30,90,144]
def h4095x152n23 : Nat := word60 [4503599560261632,144097595889811456]
def h4095x152n24 : Nat := word60 [289391602181867584,37159232964986888,17718903048]
def h4095x152n25 : Nat := positions [54,72,78,102,150,162,174,186,192]
def h4095x152n26 : Nat := word60 [1148417904979476480,1008806316530991135,1023]
def h4095x152n27 : Nat := word60 [587791503264338050,362584030749266000,35454585360]
def h4095x152n28 : Nat := positions [48,60,144,168,180]
def h4095x152n29 : Nat := word60 [1152921504606846975,1152921504606846975,68719476735]
def h4095x152n30 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,133152]
def h4095x152n31 : Nat := word60 [622211605660571745,640511947003799714,640511947003803875,149731]
def h4095x152W : List W := [compactW 47 549755813887 h4095x152n0 h4095x152n1 0,compactW 192512 h4095x152n2 h4095x152n3 h4095x152n4 0,compactW 12320768 h4095x152n5 h4095x152n6 h4095x152n7 0,compactW 788529152 h4095x152n8 h4095x152n9 h4095x152n10 0,compactW 50465865728 h4095x152n11 h4095x152n12 h4095x152n13 0,compactW 1090785281 h4095x152n14 h4095x152n15 h4095x152n16 0,compactW 2181570562 h4095x152n17 h4095x152n18 h4095x152n19 0,compactW 4363141124 h4095x152n20 h4095x152n21 h4095x152n22 0,compactW 8726282248 h4095x152n23 h4095x152n24 h4095x152n25 0,compactW 34905128992 h4095x152n26 h4095x152n27 h4095x152n28 0]
def h4095x152T : ReplayTree := (.s 29 (.s 20 (.s 13 .d .d) (.s 3 .d .d)) (.s 5 (.s 3 .d .d) (.s 1 .d (.e (.s 7 (.s 5 .d (.s 1 .d .d)) (.s 2 .d (.s 8 .d .d))) .d))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x152D : checkNode (stock 4095) 51266908207 6075088910 45191819297 h4095x152n29 h4095x152n30 h4095x152n31 11 h4095x152L h4095x152W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x152R : noStates 51266908207 6075088910 45191819297 h4095x152n29 h4095x152n30 11 13 (initialStates h4095x152W h4095x152n29 h4095x152n30 h4095x152n31 11) = true := by
  rw [show initialStates h4095x152W h4095x152n29 h4095x152n30 h4095x152n31 11 = [495, 503, 507, 509, 510, 511, 751, 759, 763, 765, 766, 767, 879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 1007, 1015, 1019, 1021, 1022, 1023].map (rootCode h4095x152W h4095x152n31) from rfl]
  apply replaySound h4095x152T
  simp only [h4095x152T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x152 : impossible 51266908207 4095 11 :=
  prove_submat h4095x152D (ball_cons h4095x29 (ball_cons h4095x78 (ball_cons h4095x79 (ball_cons h4095x104 (ball_cons h4095x121 (ball_cons h4095x4 (ball_cons h4095x45 (ball_cons h4095x124 (ball_cons h4095x131 (ball_cons h4095x136 (ball_cons h4095x141 (ball_cons h4095x59 (ball_cons h4095x97 (ball_cons h4095x143 (ball_cons h4095x144 (ball_cons h4095x15 (ball_cons h4095x60 (ball_cons h4095x145 (ball_cons h4095x98 (ball_cons h4095x146 (ball_cons h4095x147 (ball_cons h4095x148 (ball_cons h4095x101 (ball_cons h4095x103 (ball_cons h4095x25 (ball_cons h4095x149 (ball_cons h4095x34 (ball_cons h4095x134 (ball_cons h4095x86 (ball_cons h4095x95 (ball_cons h4095x84 (ball_cons h4095x93 (ball_cons h4095x151 ball_nil))))))))))))))))))))))))))))))))) h4095x152R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x153 : impossible 191406 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x154 : impossible 3728256 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x155 : impossible 3728270 4095 6 :=
  certBound (ls := [(3728256,6),(3727374,5)]) (ball_cons h4095x154 (ball_cons h4095x105 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x156 : impossible 11184810 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h4095x157L : List (Nat × Nat) := [(191406,7),(3728270,7),(11184810,7),(12247086,7)]
def h4095x157n0 : Nat := word60 [1152640029630136320,15]
def h4095x157n1 : Nat := word60 [54255129628557504,12]
def h4095x157n2 : Nat := word60 [1080863914847174400,15]
def h4095x157n3 : Nat := word60 [1152921504606846975,15]
def h4095x157W : List W := [compactW 46 16777215 72340172838076673 0 0,compactW 2944 4278190080 1012762419733073422 262144 0,compactW 188416 281470681743360 3472328296227680304 0 0,compactW 12058624 h4095x157n0 h4095x157n1 1 0,compactW 532610 71776119061217535 1302123111085380114 0 0,compactW 1065220 h4095x157n2 2314885530818453536 4096 0,compactW 2130440 1095233372160 4919131752989213764 0 0,compactW 8521760 280375465082880 9910603678816504201 64 0]
def h4095x157T : ReplayTree := (.s 11 .d (.s 13 .d .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x157D : checkNode (stock 4095) 12250030 1736974 10513056 h4095x157n3 8521760 8788065 8 h4095x157L h4095x157W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x157R : noStates 12250030 1736974 10513056 h4095x157n3 8521760 8 13 (initialStates h4095x157W h4095x157n3 8521760 8788065 8) = true := by
  rw [show initialStates h4095x157W h4095x157n3 8521760 8788065 8 = [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255].map (rootCode h4095x157W 8788065) from rfl]
  apply replaySound h4095x157T
  simp only [h4095x157T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x157 : impossible 12250030 4095 8 :=
  prove_submat h4095x157D (ball_cons h4095x153 (ball_cons h4095x155 (ball_cons h4095x156 (ball_cons h4095x107 ball_nil)))) h4095x157R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x158 : impossible 187245 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x159 : impossible 13958697805 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x160 : impossible 13958697792 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x161 : impossible 39728601408 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x162 : impossible 183040 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x163 : impossible 47244823296 4095 3 :=
  certRestrict (by decide +kernel) h4095x162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x164 : impossible 48318569280 4095 6 :=
  certBound (ls := [(13958697792,6),(39728601408,6),(48318566400,5),(47244823296,4)]) (ball_cons h4095x160 (ball_cons h4095x161 (ball_cons h4095x39 (ball_cons h4095x163 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x165 : impossible 44023585385 4095 5 :=
  certRestrict (by decide +kernel) h4095x32

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x166 : impossible 183084 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x167 : impossible 48318569325 4095 8 :=
  certBound (ls := [(48318566445,8),(187245,7),(13958697805,7),(48318569280,7),(44023585385,6),(183084,6),(39728601408,6)]) (ball_cons h4095x34 (ball_cons h4095x158 (ball_cons h4095x159 (ball_cons h4095x164 (ball_cons h4095x165 (ball_cons h4095x166 (ball_cons h4095x161 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x168 : impossible 50478382063 4095 10 :=
  certBound (ls := [(50478379055,10),(12250030,9),(48318569325,9)]) (ball_cons h4095x79 (ball_cons h4095x157 (ball_cons h4095x167 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x169 : impossible 234939264 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x170 : impossible 234881934 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x171 : impossible 234939278 4095 6 :=
  certBound (ls := [(234939264,6),(234881934,5)]) (ball_cons h4095x169 (ball_cons h4095x170 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x172 : impossible 62415 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x173 : impossible 251720655 4095 7 :=
  certBound (ls := [(234939278,7),(62415,6)]) (ball_cons h4095x171 (ball_cons h4095x172 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x174 : impossible 7633633728 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x175 : impossible 14176748352 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x176 : impossible 16357785600 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x177 : impossible 234881920 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x178 : impossible 15267267456 4095 3 :=
  certRestrict (by decide +kernel) h4095x177

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x179 : impossible 16357786560 4095 6 :=
  certBound (ls := [(7633633728,6),(14176748352,6),(16357785600,5),(15267267456,4)]) (ball_cons h4095x174 (ball_cons h4095x175 (ball_cons h4095x176 (ball_cons h4095x178 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x180 : impossible 16357786575 4095 7 :=
  certBound (ls := [(16357785615,7),(16357786560,7)]) (ball_cons h4095x130 (ball_cons h4095x179 ball_nil)) (by decide +kernel) (by decide +kernel)

def h4095x181L : List (Nat × Nat) := [(16357847055,9),(251720655,8),(16357786575,8)]
def h4095x181n0 : Nat := word60 [36046397799139329,268566592]
def h4095x181n1 : Nat := word60 [504649569187950606,3759932288]
def h4095x181n2 : Nat := word60 [578432039683063920,30079458307]
def h4095x181n3 : Nat := word60 [1116892707587883008,131071]
def h4095x181n4 : Nat := word60 [6758699587338624,103129571340]
def h4095x181n5 : Nat := word60 [0,549755682816]
def h4095x181n6 : Nat := word60 [27034798349354496,412518285360]
def h4095x181n7 : Nat := word60 [0,268304384]
def h4095x181n8 : Nat := word60 [687134458046093459,39479289028]
def h4095x181n9 : Nat := word60 [1116892707587885055,63]
def h4095x181n10 : Nat := word60 [153760415611953700,147174492433]
def h4095x181n11 : Nat := word60 [17583600302080,549487378432]
def h4095x181n12 : Nat := word60 [5632249656115520,85941309450]
def h4095x181n13 : Nat := word60 [36011213418659840,131008]
def h4095x181n14 : Nat := word60 [306394381292684296,277160722976]
def h4095x181n15 : Nat := word60 [1152921504606846975,549755813887]
def h4095x181W : List W := [compactW 15 8589934591 h4095x181n0 0 0,compactW 960 17583596109824 h4095x181n1 1 0,compactW 61440 36011204832919552 h4095x181n2 4096 0,compactW 251658240 h4095x181n3 h4095x181n4 0 0,compactW 16106127360 h4095x181n5 h4095x181n6 64 0,compactW 1090523201 h4095x181n7 h4095x181n8 0 0,compactW 2181046402 h4095x181n9 h4095x181n10 0 0,compactW 4362092804 h4095x181n11 h4095x181n12 0 0,compactW 8724185608 h4095x181n13 h4095x181n14 0 0]
def h4095x181T : ReplayTree := (.s 2 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x181D : checkNode (stock 4095) 16357848015 5536514318 10821333697 h4095x181n15 133152 137312 9 h4095x181L h4095x181W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x181R : noStates 16357848015 5536514318 10821333697 h4095x181n15 133152 9 13 (initialStates h4095x181W h4095x181n15 133152 137312 9) = true := by
  rw [show initialStates h4095x181W h4095x181n15 133152 137312 9 = [253, 381, 445, 477, 509].map (rootCode h4095x181W 137312) from rfl]
  apply replaySound h4095x181T
  simp only [h4095x181T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x181 : impossible 16357848015 4095 9 :=
  prove_submat h4095x181D (ball_cons h4095x131 (ball_cons h4095x173 (ball_cons h4095x180 ball_nil))) h4095x181R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x182 : impossible 654313959 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x183 : impossible 7633633735 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x184 : impossible 40349206848 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x185 : impossible 42530242560 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x186 : impossible 637536640 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x187 : impossible 41439725952 4095 3 :=
  certRestrict (by decide +kernel) h4095x186

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x188 : impossible 42530245056 4095 6 :=
  certBound (ls := [(7633633728,6),(40349206848,6),(42530242560,5),(41439725952,4)]) (ball_cons h4095x174 (ball_cons h4095x184 (ball_cons h4095x185 (ball_cons h4095x187 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x189 : impossible 38168168675 4095 5 :=
  certRestrict (by decide +kernel) h4095x16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x190 : impossible 637536678 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x191 : impossible 42530245095 4095 8 :=
  certBound (ls := [(42530242599,8),(654313959,7),(7633633735,7),(42530245056,7),(38168168675,6),(637536678,6),(40349206848,6)]) (ball_cons h4095x135 (ball_cons h4095x182 (ball_cons h4095x183 (ball_cons h4095x188 (ball_cons h4095x189 (ball_cons h4095x190 (ball_cons h4095x184 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x192 : impossible 42530404839 4095 9 :=
  certBound (ls := [(42530245095,9),(42530402343,9)]) (ball_cons h4095x191 (ball_cons h4095x136 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x193 : impossible 51254590447 4095 10 :=
  certBound (ls := [(16357848015,10),(42530404839,10)]) (ball_cons h4095x181 (ball_cons h4095x192 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x194 : impossible 255591360 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x195 : impossible 7635468736 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x196 : impossible 11998593728 4095 5 :=
  certRestrict (by decide +kernel) h4095x21

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x197 : impossible 238551936 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x198 : impossible 16361718720 4095 8 :=
  certBound (ls := [(16361717760,8),(255591360,7),(7635468736,7),(16357786560,7),(11998593728,6),(238551936,6),(14176748352,6)]) (ball_cons h4095x86 (ball_cons h4095x194 (ball_cons h4095x195 (ball_cons h4095x179 (ball_cons h4095x196 (ball_cons h4095x197 (ball_cons h4095x175 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x199 : impossible 16361718735 4095 9 :=
  certBound (ls := [(16361717775,9),(16361718720,9)]) (ball_cons h4095x141 (ball_cons h4095x198 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x200 : impossible 51266715695 4095 9 :=
  certBound (ls := [(16361717775,9),(49085153325,9)]) (ball_cons h4095x141 (ball_cons h4095x59 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x201 : impossible 51266718703 4095 10 :=
  certBound (ls := [(16361718735,10),(51266715695,10),(42530245095,9)]) (ball_cons h4095x199 (ball_cons h4095x200 (ball_cons h4095x191 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x202 : impossible 16361780160 4095 9 :=
  certBound (ls := [(16361718720,9),(16361779200,9)]) (ball_cons h4095x198 (ball_cons h4095x88 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x203 : impossible 664537536 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x204 : impossible 38177343680 4095 5 :=
  certRestrict (by decide +kernel) h4095x94

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x205 : impossible 647498112 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x206 : impossible 42540468672 4095 8 :=
  certBound (ls := [(42540466176,8),(664537536,7),(7635468736,7),(42530245056,7),(38177343680,6),(647498112,6),(40349206848,6)]) (ball_cons h4095x95 (ball_cons h4095x203 (ball_cons h4095x195 (ball_cons h4095x188 (ball_cons h4095x204 (ball_cons h4095x205 (ball_cons h4095x184 ball_nil))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x207 : impossible 42540628416 4095 9 :=
  certBound (ls := [(42540468672,9),(42540625920,9)]) (ball_cons h4095x206 (ball_cons h4095x97 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x208 : impossible 238609280 4095 7 :=
  certBound (ls := [(3728256,6),(234939264,6),(238551936,6),(238608384,6)]) (ball_cons h4095x154 (ball_cons h4095x169 (ball_cons h4095x197 (ball_cons h4095x80 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x209 : impossible 801045440 4095 8 :=
  certBound (ls := [(238609280,8)]) (ball_cons h4095x208 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x210 : impossible 3994560 4095 5 :=
  certRestrict (by decide +kernel) h4095x154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x211 : impossible 7518056896 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x212 : impossible 13962105664 4095 5 :=
  certRestrict (by decide +kernel) h4095x160

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x213 : impossible 15036113792 4095 5 :=
  certRestrict (by decide +kernel) h4095x154

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x214 : impossible 16110121920 4095 7 :=
  certBound (ls := [(16110120960,7),(3994560,6),(7518056896,6),(13962105664,6),(15036113792,6)]) (ball_cons h4095x102 (ball_cons h4095x210 (ball_cons h4095x211 (ball_cons h4095x212 (ball_cons h4095x213 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x215 : impossible 10119552 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x216 : impossible 12247040 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x217 : impossible 11717376 4095 3 :=
  certRestrict (by decide +kernel) h4095x162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x218 : impossible 12249984 4095 6 :=
  certBound (ls := [(3728256,6),(10119552,6),(12247040,5),(11717376,4)]) (ball_cons h4095x154 (ball_cons h4095x215 (ball_cons h4095x216 (ball_cons h4095x217 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x219 : impossible 50478382016 4095 8 :=
  certBound (ls := [(16110121920,8),(50478379008,8),(12249984,7)]) (ball_cons h4095x214 (ball_cons h4095x103 (ball_cons h4095x218 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x220 : impossible 13086278400 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x221 : impossible 14176801600 4095 6 :=
  certBound (ls := [(13958697792,6),(14176748352,6),(13086278400,5),(14176800768,4)]) (ball_cons h4095x160 (ball_cons h4095x175 (ball_cons h4095x220 (ball_cons h4095x63 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x222 : impossible 15267324800 4095 6 :=
  certBound (ls := [(234939264,6),(15267323904,6),(13086278400,5),(15267267456,4)]) (ball_cons h4095x169 (ball_cons h4095x82 (ball_cons h4095x220 (ball_cons h4095x178 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x223 : impossible 16357848000 4095 7 :=
  certBound (ls := [(14176801600,7),(15267324800,7)]) (ball_cons h4095x221 (ball_cons h4095x222 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x224 : impossible 39258835200 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x225 : impossible 40349358400 4095 6 :=
  certBound (ls := [(39728601408,6),(40349206848,6),(39258835200,5),(40349356032,4)]) (ball_cons h4095x161 (ball_cons h4095x184 (ball_cons h4095x224 (ball_cons h4095x67 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x226 : impossible 738200320 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x227 : impossible 47982840576 4095 3 :=
  certRestrict (by decide +kernel) h4095x226

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x228 : impossible 49073359680 4095 6 :=
  certBound (ls := [(14176748352,6),(40349206848,6),(49073356800,5),(47982840576,4)]) (ball_cons h4095x175 (ball_cons h4095x184 (ball_cons h4095x54 (ball_cons h4095x227 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x229 : impossible 44711451200 4095 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x230 : impossible 738380544 4095 3 :=
  certRestrict (by decide +kernel) h4095x162

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x231 : impossible 49073544000 4095 7 :=
  certBound (ls := [(14176801600,7),(40349358400,7),(48318569280,7),(49073359680,7),(44711451200,5),(738380544,4)]) (ball_cons h4095x221 (ball_cons h4095x225 (ball_cons h4095x164 (ball_cons h4095x228 (ball_cons h4095x229 (ball_cons h4095x230 ball_nil)))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x232 : impossible 51254590400 4095 8 :=
  certBound (ls := [(16357848000,8),(49073544000,8)]) (ball_cons h4095x223 (ball_cons h4095x231 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x233 : impossible 51266718656 4095 8 :=
  certRestrict (by decide +kernel) h4095x198

def h4095x234L : List (Nat × Nat) := [(16361780160,10),(42540628416,10),(51266908160,10),(801045440,9),(50478382016,9),(51254590400,9),(51266718656,9)]
def h4095x234n0 : Nat := word60 [527781687951375,527781687951375,491535]
def h4095x234n1 : Nat := word60 [3940769936703600,3940769936703600,3670128]
def h4095x234n2 : Nat := word60 [1152886320234758144,32767]
def h4095x234n3 : Nat := word60 [31526159493628800,31526159493628800,29361024]
def h4095x234n4 : Nat := word60 [0,1152921504606814208]
def h4095x234n5 : Nat := word60 [108089689692441600,108089689692441600,100666368]
def h4095x234n6 : Nat := word60 [0,0,1073741823]
def h4095x234n7 : Nat := word60 [1008837103796121600,1008837103796121600,939552768]
def h4095x234n8 : Nat := word60 [0,0,32767]
def h4095x234n9 : Nat := word60 [41131786214343825,41131786214343825,38306961]
def h4095x234n10 : Nat := word60 [1152886320234758144,1073709056]
def h4095x234n11 : Nat := word60 [145315891415945250,145315891415945250,135335970]
def h4095x234n12 : Nat := word60 [32767,32767,1073709056]
def h4095x234n13 : Nat := word60 [74311661663553600,74311661663553600,69208128]
def h4095x234n14 : Nat := word60 [1073709056,35183298347008]
def h4095x234n15 : Nat := word60 [297387388437668100,297387388437668100,276963588]
def h4095x234n16 : Nat := word60 [35183298347008,1152886320234758144]
def h4095x234n17 : Nat := word60 [594774776875336200,594774776875336200,553927176]
def h4095x234n18 : Nat := word60 [1152921504606846975,1152921504606846975,1073741823]
def h4095x234W : List W := [compactW 3008 32767 h4095x234n0 4096 0,compactW 192512 35184372056064 h4095x234n1 68719476736 0,compactW 12320768 h4095x234n2 h4095x234n3 1073741824 0,compactW 788529152 h4095x234n4 h4095x234n5 16777216 0,compactW 50465865728 h4095x234n6 h4095x234n7 262144 0,compactW 1090785344 h4095x234n8 h4095x234n9 0 0,compactW 2181570688 h4095x234n10 h4095x234n11 0 0,compactW 4363141376 h4095x234n12 h4095x234n13 0 0,compactW 8726282752 h4095x234n14 h4095x234n15 64 0,compactW 34905131008 h4095x234n16 h4095x234n17 1 0]
def h4095x234T : ReplayTree := (.e (.s 3 .d (.s 12 .d .d)) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x234D : checkNode (stock 4095) 51266911168 6075089152 45191822016 h4095x234n18 2233928386592 2303738644512 10 h4095x234L h4095x234W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x234R : noStates 51266911168 6075089152 45191822016 h4095x234n18 2233928386592 10 13 (initialStates h4095x234W h4095x234n18 2233928386592 2303738644512 10) = true := by
  rw [show initialStates h4095x234W h4095x234n18 2233928386592 2303738644512 10 = [254].map (rootCode h4095x234W 2303738644512) from rfl]
  apply replaySound h4095x234T
  simp only [h4095x234T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x234 : impossible 51266911168 4095 10 :=
  prove_submat h4095x234D (ball_cons h4095x202 (ball_cons h4095x207 (ball_cons h4095x104 (ball_cons h4095x209 (ball_cons h4095x219 (ball_cons h4095x232 (ball_cons h4095x233 ball_nil))))))) h4095x234R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x235 : impossible 100663686 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x236 : impossible 201327372 4095 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x237 : impossible 238551950 4095 6 :=
  certBound (ls := [(238551936,6),(234881934,5),(238551054,4),(100663686,4),(201327372,4)]) (ball_cons h4095x197 (ball_cons h4095x170 (ball_cons h4095x109 (ball_cons h4095x235 (ball_cons h4095x236 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x238 : impossible 238609294 4095 8 :=
  certBound (ls := [(238609280,8),(3728270,7),(234939278,7),(238551950,7),(238608398,7)]) (ball_cons h4095x208 (ball_cons h4095x155 (ball_cons h4095x171 (ball_cons h4095x237 (ball_cons h4095x111 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x239 : impossible 3994575 4095 7 :=
  certBound (ls := [(3728270,7),(62415,6)]) (ball_cons h4095x155 (ball_cons h4095x172 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x240 : impossible 251659215 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x241 : impossible 255591375 4095 7 :=
  certBound (ls := [(238551950,7),(255591360,7),(251659215,6)]) (ball_cons h4095x237 (ball_cons h4095x194 (ball_cons h4095x240 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x242 : impossible 3993615 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x243 : impossible 255651855 4095 7 :=
  certBound (ls := [(238608398,7),(255651840,7),(3993615,6)]) (ball_cons h4095x111 (ball_cons h4095x99 (ball_cons h4095x242 ball_nil))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x244 : impossible 255652800 4095 7 :=
  certRestrict (by decide +kernel) h4095x208

def h4095x245L : List (Nat × Nat) := [(238609294,9),(3994575,8),(251720655,8),(255591375,8),(255651855,8),(255652800,8)]
def h4095x245n0 : Nat := word60 [36046397799139329,268566592]
def h4095x245n1 : Nat := word60 [504649569187950606,3759932288]
def h4095x245n2 : Nat := word60 [578432039683063920,30079458307]
def h4095x245n3 : Nat := word60 [1116892707587883008,131071]
def h4095x245n4 : Nat := word60 [6758699587338624,103129571340]
def h4095x245n5 : Nat := word60 [0,549755682816]
def h4095x245n6 : Nat := word60 [27034798349354496,412518285360]
def h4095x245n7 : Nat := word60 [696146057495878291,176985384148]
def h4095x245n8 : Nat := word60 [1116892707587885055,268304447]
def h4095x245n9 : Nat := word60 [144748816162168868,9668397313]
def h4095x245n10 : Nat := word60 [17583600302080,131008]
def h4095x245n11 : Nat := word60 [19149648830792768,292200452130]
def h4095x245n12 : Nat := word60 [36011213418659840,549487378432]
def h4095x245n13 : Nat := word60 [292876982118007048,70901580296]
def h4095x245n14 : Nat := word60 [1152921504606846975,549755813887]
def h4095x245W : List W := [compactW 15 8589934591 h4095x245n0 1073741824 0,compactW 960 17583596109824 h4095x245n1 16777216 0,compactW 61440 36011204832919552 h4095x245n2 262144 0,compactW 3932160 h4095x245n3 h4095x245n4 4096 0,compactW 251658240 h4095x245n5 h4095x245n6 64 0,compactW 17043521 0 h4095x245n7 1 0,compactW 34087042 h4095x245n8 h4095x245n9 0 0,compactW 68174084 h4095x245n10 h4095x245n11 0 0,compactW 136348168 h4095x245n12 h4095x245n13 0 0]
def h4095x245T : ReplayTree := (.s 5 .d (.e (.s 15 .d .d) .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x245D : checkNode (stock 4095) 255652815 169378062 86274753 h4095x245n14 34905131040 35995916384 9 h4095x245L h4095x245W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x245R : noStates 255652815 169378062 86274753 h4095x245n14 34905131040 9 13 (initialStates h4095x245W h4095x245n14 34905131040 35995916384 9) = true := by
  rw [show initialStates h4095x245W h4095x245n14 34905131040 35995916384 9 = [463, 471, 475, 477, 478, 479].map (rootCode h4095x245W 35995916384) from rfl]
  apply replaySound h4095x245T
  simp only [h4095x245T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x245 : impossible 255652815 4095 9 :=
  prove_submat h4095x245D (ball_cons h4095x238 (ball_cons h4095x239 (ball_cons h4095x173 (ball_cons h4095x241 (ball_cons h4095x243 (ball_cons h4095x244 ball_nil)))))) h4095x245R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x246 : impossible 16361780175 4095 10 :=
  certBound (ls := [(255652815,10),(16357848015,10)]) (ball_cons h4095x245 (ball_cons h4095x181 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x247 : impossible 715827882 4095 7 :=
  certBound (ls := [(11184810,7),(715825194,7)]) (ball_cons h4095x156 (ball_cons h4095x9 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x248 : impossible 11451115 4095 6 :=
  certRestrict (by decide +kernel) h4095x156

def h4095x249L : List (Nat × Nat) := [(732868651,8),(715827882,8),(11451115,7)]
def h4095x249n0 : Nat := word60 [844631138906115,50343939]
def h4095x249n1 : Nat := word60 [16892622778122300,1006878780]
def h4095x249n2 : Nat := word60 [54056392889991360,3222012096]
def h4095x249n3 : Nat := word60 [504526333639919360,30072112896]
def h4095x249n4 : Nat := word60 [0,68719476735]
def h4095x249n5 : Nat := positions [11,23,35,47,59,71,83,95]
def h4095x249n6 : Nat := word60 [668103230874736965,39822055749]
def h4095x249n7 : Nat := word60 [1152640029630140415,4095]
def h4095x249n8 : Nat := word60 [38289944963743880,2282258568]
def h4095x249n9 : Nat := word60 [68719472640,16773120]
def h4095x249n10 : Nat := word60 [148655080447476240,8860533264]
def h4095x249n11 : Nat := word60 [281406257233920,68702699520]
def h4095x249n12 : Nat := word60 [297873248320889890,17754629154]
def h4095x249n13 : Nat := word60 [1152921504606846975,68719476735]
def h4095x249W : List W := [compactW 43 16777215 h4095x249n0 0 0,compactW 2752 0 h4095x249n1 1 0,compactW 176128 281474959933440 h4095x249n2 0 0,compactW 11272192 1152640029630136320 h4095x249n3 0 0,compactW 721420288 h4095x249n4 h4095x249n5 4096 0,compactW 17043521 0 h4095x249n6 64 0,compactW 34087042 h4095x249n7 h4095x249n8 0 0,compactW 136348168 h4095x249n9 h4095x249n10 0 0,compactW 545392672 h4095x249n11 h4095x249n12 0 0]
def h4095x249T : ReplayTree := (.e (.s 19 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x249D : checkNode (stock 4095) 732871403 705331210 27540193 h4095x249n13 133152 137248 8 h4095x249L h4095x249W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x249R : noStates 732871403 705331210 27540193 h4095x249n13 133152 8 13 (initialStates h4095x249W h4095x249n13 133152 137248 8) = true := by
  rw [show initialStates h4095x249W h4095x249n13 133152 137248 8 = [477].map (rootCode h4095x249W 137248) from rfl]
  apply replaySound h4095x249T
  simp only [h4095x249T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x249 : impossible 732871403 4095 8 :=
  prove_submat h4095x249D (ball_cons h4095x11 (ball_cons h4095x247 (ball_cons h4095x248 ball_nil))) h4095x249R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x250 : impossible 46182349547 4095 8 :=
  certRestrict (by decide +kernel) h4095x4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x251 : impossible 46171077355 4095 6 :=
  certRestrict (by decide +kernel) h4095x3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x252 : impossible 46892321515 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x253 : impossible 46892497600 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x254 : impossible 38168312035 4095 6 :=
  certRestrict (by decide +kernel) h4095x12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x255 : impossible 46892497643 4095 8 :=
  certBound (ls := [(46892494891,8),(46171077355,7),(46892321515,7),(46892497600,7),(38168312035,7)]) (ball_cons h4095x15 (ball_cons h4095x251 (ball_cons h4095x252 (ball_cons h4095x253 (ball_cons h4095x254 ball_nil))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x256 : impossible 38177343715 4095 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x257 : impossible 732695275 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x258 : impossible 11814044363 4095 5 :=
  certRestrict (by decide +kernel) h4095x23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x259 : impossible 44711283305 4095 5 :=
  certRestrict (by decide +kernel) h4095x18

def h4095x260L : List (Nat × Nat) := [(46903590955,8),(46892321515,7),(38177343715,7),(732695275,6),(11814044363,6),(11998593728,6),(44711283305,6)]
def h4095x260n0 : Nat := word60 [13512448350904323,786528]
def h4095x260n1 : Nat := word60 [270248967018086460,15730560]
def h4095x260n2 : Nat := word60 [864937449128198592,117454849]
def h4095x260n3 : Nat := word60 [1152920954851033088,262143]
def h4095x260n4 : Nat := positions [9,22,35,48,61,74,87]
def h4095x260n5 : Nat := word60 [0,2147221504]
def h4095x260n6 : Nat := word60 [3941130769013760,1879277596]
def h4095x260n7 : Nat := word60 [311067821411443269,152324258]
def h4095x260n8 : Nat := word60 [36596214283699208,270565636]
def h4095x260n9 : Nat := word60 [1148417905046577152,31]
def h4095x260n10 : Nat := word60 [649723558205982864,574689800]
def h4095x260n11 : Nat := word60 [0,262112]
def h4095x260n12 : Nat := word60 [155533910705721634,1149903953]
def h4095x260n13 : Nat := word60 [1152921504606846975,2147483647]
def h4095x260W : List W := [compactW 43 67108863 h4095x260n0 1073741824 0,compactW 2752 0 h4095x260n1 1 0,compactW 11272192 549688705024 h4095x260n2 68719476800 0,compactW 721420288 h4095x260n3 h4095x260n4 16777216 0,compactW 46170898432 h4095x260n5 h4095x260n6 262144 0,compactW 1090781249 h4095x260n5 h4095x260n7 0 0,compactW 2181562498 4503599560269823 h4095x260n8 68719476736 0,compactW 8726249992 h4095x260n9 h4095x260n10 4096 0,compactW 34904999968 h4095x260n11 h4095x260n12 1090519040 0]
def h4095x260T : ReplayTree := .d
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x260D : checkNode (stock 4095) 46903593707 1778909194 45124684513 h4095x260n13 2233928386592 2373548906592 8 h4095x260L h4095x260W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x260R : noStates 46903593707 1778909194 45124684513 h4095x260n13 2233928386592 8 13 (initialStates h4095x260W h4095x260n13 2233928386592 2373548906592 8) = true := by
  rw [show initialStates h4095x260W h4095x260n13 2233928386592 2373548906592 8 = [253, 381, 445, 477, 509].map (rootCode h4095x260W 2373548906592) from rfl]
  apply replaySound h4095x260T
  simp only [h4095x260T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x260 : impossible 46903593707 4095 8 :=
  prove_submat h4095x260D (ball_cons h4095x24 (ball_cons h4095x252 (ball_cons h4095x256 (ball_cons h4095x257 (ball_cons h4095x258 (ball_cons h4095x196 (ball_cons h4095x259 ball_nil))))))) h4095x260R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x261 : impossible 38177484835 4095 6 :=
  certRestrict (by decide +kernel) h4095x12

def h4095x262L : List (Nat × Nat) := [(46903767083,10),(732871403,9),(46182349547,9),(46892497643,9),(46903593707,9),(46182346795,9),(732868651,8),(46903590955,8),(715827882,8),(45812981802,8),(11451115,7),(46171077355,7),(46892497600,7),(38177343715,7),(38177484835,7),(44722196521,7),(11184810,7),(11814088715,7),(45108338730,7),(38168309795,7),(38177484800,7),(732695275,6),(732868608,6),(11814044363,6),(46892318763,6),(38168168675,6),(44711283305,6),(46903590912,6),(44722028585,6),(11998593728,6),(11182122,6),(11811205131,6),(44023582761,6)]
def h4095x262n0 : Nat := word60 [105556337590275,105556337590275,3]
def h4095x262n1 : Nat := positions [72,120,132,162,174]
def h4095x262n2 : Nat := word60 [2111126751805500,2111126751805500,60]
def h4095x262n3 : Nat := word60 [18018866349211649,18300272623222784,285873040003073,4161]
def h4095x262n4 : Nat := word60 [6755605605777600,6755605605777600,192]
def h4095x262n5 : Nat := word60 [4398063288320,262144,18300341342961728]
def h4095x262n6 : Nat := word60 [0,32767]
def h4095x262n7 : Nat := word60 [63052318987257600,63052318987257600,1792]
def h4095x262n8 : Nat := positions [18,66,72,114,144,150,156,186,192]
def h4095x262n9 : Nat := word60 [0,1152921504606814208]
def h4095x262n10 : Nat := positions [11,26,41,56,71,86,101,116,131]
def h4095x262n11 : Nat := word60 [1073745920,285941742698561,262144,4161]
def h4095x262n12 : Nat := word60 [0,0,32767]
def h4095x262n13 : Nat := word60 [1008837103796121600,1008837103796121600,28672]
def h4095x262n14 : Nat := positions [6,36,48,60,96,126,132,180]
def h4095x262n15 : Nat := word60 [83495063033907525,83495063033907525,2373]
def h4095x262n16 : Nat := positions [48,54,96,108,180]
def h4095x262n17 : Nat := word60 [32767,1073741823]
def h4095x262n18 : Nat := word60 [148904806894014600,148904806894014600,4232]
def h4095x262n19 : Nat := positions [90,156,168,192]
def h4095x262n20 : Nat := word60 [35184372056064,35183298347008]
def h4095x262n21 : Nat := word60 [306817087929066000,306817087929066000,8720]
def h4095x262n22 : Nat := positions [78,84,114,120,150]
def h4095x262n23 : Nat := word60 [1152886320234758144,1152886320234758144]
def h4095x262n24 : Nat := word60 [613704546749858850,613704546749858850,17442]
def h4095x262n25 : Nat := positions [102,138,174,186]
def h4095x262n26 : Nat := word60 [1152921504606846975,1152921504606846975,32767]
def h4095x262n27 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,133152]
def h4095x262n28 : Nat := word60 [622211604570052704,640511947003803875,658812288346769699,149796]
def h4095x262W : List W := [compactW 43 1073741823 h4095x262n0 h4095x262n1 0,compactW 2752 0 h4095x262n2 h4095x262n3 0,compactW 176128 1152921503533105152 h4095x262n4 h4095x262n5 0,compactW 11272192 h4095x262n6 h4095x262n7 h4095x262n8 0,compactW 721420288 h4095x262n9 h4095x262n10 h4095x262n11 0,compactW 46170898432 h4095x262n12 h4095x262n13 h4095x262n14 0,compactW 1090785345 h4095x262n12 h4095x262n15 h4095x262n16 0,compactW 2181570690 h4095x262n17 h4095x262n18 h4095x262n19 0,compactW 8726282760 h4095x262n20 h4095x262n21 h4095x262n22 0,compactW 34905131040 h4095x262n23 h4095x262n24 h4095x262n25 0]
def h4095x262T : ReplayTree := (.s 3 (.s 1 .d .d) (.s 1 .d (.e (.s 11 (.s 3 .d .d) (.s 3 .d .d)) .d)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x262D : checkNode (stock 4095) 46903769835 1779073034 45124696801 h4095x262n26 h4095x262n27 h4095x262n28 10 h4095x262L h4095x262W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x262R : noStates 46903769835 1779073034 45124696801 h4095x262n26 h4095x262n27 10 13 (initialStates h4095x262W h4095x262n26 h4095x262n27 h4095x262n28 10) = true := by
  rw [show initialStates h4095x262W h4095x262n26 h4095x262n27 h4095x262n28 10 = [509, 765, 893, 957, 1021].map (rootCode h4095x262W h4095x262n28) from rfl]
  apply replaySound h4095x262T
  simp only [h4095x262T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x262 : impossible 46903769835 4095 10 :=
  prove_submat h4095x262D (ball_cons h4095x29 (ball_cons h4095x249 (ball_cons h4095x250 (ball_cons h4095x255 (ball_cons h4095x260 (ball_cons h4095x4 (ball_cons h4095x11 (ball_cons h4095x24 (ball_cons h4095x247 (ball_cons h4095x26 (ball_cons h4095x248 (ball_cons h4095x251 (ball_cons h4095x253 (ball_cons h4095x256 (ball_cons h4095x261 (ball_cons h4095x27 (ball_cons h4095x156 (ball_cons h4095x1 (ball_cons h4095x2 (ball_cons h4095x12 (ball_cons h4095x96 (ball_cons h4095x257 (ball_cons h4095x10 (ball_cons h4095x258 (ball_cons h4095x20 (ball_cons h4095x189 (ball_cons h4095x259 (ball_cons h4095x22 (ball_cons h4095x19 (ball_cons h4095x196 (ball_cons h4095x5 (ball_cons h4095x13 (ball_cons h4095x32 ball_nil))))))))))))))))))))))))))))))))) h4095x262R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x263 : impossible 801042479 4095 9 :=
  certBound (ls := [(783999022,9),(255651855,8),(664694823,8),(732868651,8),(766955565,8),(12513327,8),(788721711,8),(800849967,8),(801042432,8)]) (ball_cons h4095x121 (ball_cons h4095x243 (ball_cons h4095x143 (ball_cons h4095x11 (ball_cons h4095x144 (ball_cons h4095x146 (ball_cons h4095x147 (ball_cons h4095x148 (ball_cons h4095x101 ball_nil))))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x264 : impossible 51254587439 4095 9 :=
  certBound (ls := [(16357847055,9),(42530402343,9)]) (ball_cons h4095x131 (ball_cons h4095x136 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x265 : impossible 7635496967 4095 6 :=
  certRestrict (by decide +kernel) h4095x125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x266 : impossible 40359055397 4095 6 :=
  certRestrict (by decide +kernel) h4095x77

def h4095x267L : List (Nat × Nat) := [(42530402343,9),(42540625920,9),(664694823,8),(42540466215,8),(41449840678,8),(41886314535,7),(7635496967,7),(38177484835,7),(40359055397,7)]
def h4095x267n0 : Nat := word60 [108139193397417987,805699776]
def h4095x267n1 : Nat := word60 [1009299138375901212,7519864576]
def h4095x267n2 : Nat := word60 [1689674896834656,25782392835]
def h4095x267n3 : Nat := word60 [1116892707587883008,131071]
def h4095x267n4 : Nat := word60 [6758699587338624,103129571340]
def h4095x267n5 : Nat := word60 [0,549755682816]
def h4095x267n6 : Nat := word60 [27034798349354496,412518285360]
def h4095x267n7 : Nat := word60 [0,268304384]
def h4095x267n8 : Nat := word60 [183048113823754405,44313487685]
def h4095x267n9 : Nat := word60 [1116910291183994879,63]
def h4095x267n10 : Nat := word60 [297382781842899464,139654627856]
def h4095x267n11 : Nat := word60 [36011204837111808,549487378432]
def h4095x267n12 : Nat := word60 [581248164511121680,73050113032]
def h4095x267n13 : Nat := word60 [8585740288,131008]
def h4095x267n14 : Nat := word60 [91242444429071426,292737585314]
def h4095x267n15 : Nat := word60 [1152921504606846975,549755813887]
def h4095x267W : List W := [compactW 39 4194303 h4095x267n0 64 0,compactW 159744 8585740288 h4095x267n1 262144 0,compactW 10223616 36028788429029376 h4095x267n2 1 0,compactW 654311424 h4095x267n3 h4095x267n4 1073741824 0,compactW 41875931136 h4095x267n5 h4095x267n6 4096 0,compactW 1090785281 h4095x267n7 h4095x267n8 16777216 0,compactW 2181570562 h4095x267n9 h4095x267n10 281474976710656 0,compactW 4363141124 h4095x267n11 h4095x267n12 4398046511104 0,compactW 34905128992 h4095x267n13 h4095x267n14 68719476736 0]
def h4095x267T : ReplayTree := (.s 2 .d (.s 2 .d .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x267D : checkNode (stock 4095) 42540625959 5940838406 36599787553 h4095x267n15 9150170671482912 9722056321407008 9 h4095x267L h4095x267W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x267R : noStates 42540625959 5940838406 36599787553 h4095x267n15 9150170671482912 9 13 (initialStates h4095x267W h4095x267n15 9150170671482912 9722056321407008 9) = true := by
  rw [show initialStates h4095x267W h4095x267n15 9150170671482912 9722056321407008 9 = [250, 378, 442, 474, 506].map (rootCode h4095x267W 9722056321407008) from rfl]
  apply replaySound h4095x267T
  simp only [h4095x267T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x267 : impossible 42540625959 4095 9 :=
  prove_submat h4095x267D (ball_cons h4095x136 (ball_cons h4095x97 (ball_cons h4095x143 (ball_cons h4095x145 (ball_cons h4095x149 (ball_cons h4095x151 (ball_cons h4095x265 (ball_cons h4095x261 (ball_cons h4095x266 ball_nil))))))))) h4095x267R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x268 : impossible 50176122926 4095 9 :=
  certBound (ls := [(783999022,9),(49404370990,9)]) (ball_cons h4095x121 (ball_cons h4095x124 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x269 : impossible 158118 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x270 : impossible 637692288 4095 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x271 : impossible 637692326 4095 7 :=
  certBound (ls := [(158118,6),(637536678,6),(637689894,6),(637692288,6)]) (ball_cons h4095x269 (ball_cons h4095x190 (ball_cons h4095x112 (ball_cons h4095x270 ball_nil)))) (by decide +kernel) (by decide +kernel)

def h4095x272L : List (Nat × Nat) := [(51266908207,12),(50478382063,11),(51254590447,11),(51266718703,11),(51266911168,11),(16361780175,11),(46903769835,11),(801042479,10),(255652815,10),(50478379055,10),(51254587439,10),(16357848015,10),(42540625959,10),(46903767083,10),(50176122926,10),(732871403,9),(50478382016,9),(46892497643,9),(51266718656,9),(12250030,9),(48318569325,9),(49404370990,9),(42530245095,9),(42530402343,9),(16361717775,9),(16361718720,9),(42540468672,9),(238609294,9),(251720655,8),(664694823,8),(732868651,8),(255652800,8),(16110121920,8),(46892494891,8),(49073541165,8),(16357848000,8),(49073544000,8),(42540466215,8),(46903590955,8),(50176122880,8),(788721711,8),(800849967,8),(801042432,8),(715827882,8),(50478379008,8),(14180208653,8),(41449840678,8),(45812981802,8),(637692326,8),(48318566445,8),(42530242599,8),(16361717760,8),(41449840640,8),(11451115,7)]
def h4095x272n0 : Nat := word60 [6755450981056515,576473946543620864,3377725490528257,50332032]
def h4095x272n1 : Nat := positions [24,96,108,150,156,186,192,210,216,234,252,264,306,312]
def h4095x272n2 : Nat := word60 [1150669704793161728,255]
def h4095x272n3 : Nat := word60 [135109019621130300,263884803947520,67554509810565150,1006640640]
def h4095x272n4 : Nat := word60 [18018796555993089,17043457,18014398526521408,18300271549743105,18018866365993025,4161]
def h4095x272n5 : Nat := word60 [0,4398046510848]
def h4095x272n6 : Nat := word60 [1008814013171106240,1970339869474816,504407006585553120,7516250112]
def h4095x272n7 : Nat := positions [18,108,132,144,150,156,222,228,246,300,306]
def h4095x272n8 : Nat := word60 [0,1152917106560335872,65535]
def h4095x272n9 : Nat := word60 [61573120921088,15762718955798535,576491538863884032,60130000899]
def h4095x272n10 : Nat := positions [12,60,66,102,120,132,138,168,198,204,210,216,240,288,294,300]
def h4095x272n11 : Nat := word60 [0,0,1152921504606781440,127]
def h4095x272n12 : Nat := word60 [211107843158016,54043607848452120,105553921579008,206160003084]
def h4095x272n13 : Nat := positions [6,54,96,114,120,126,192,264,294,318]
def h4095x272n14 : Nat := word60 [0,0,0,2199023255424]
def h4095x272n15 : Nat := word60 [1970339869474816,504407006585553120,985169934737408,1924160028784]
def h4095x272n16 : Nat := positions [42,48,90,114,162,168,174,180,186,240,246,252,258,288,318]
def h4095x272n17 : Nat := word60 [0,0,0,16777088]
def h4095x272n18 : Nat := word60 [155454538005484101,597030572771132681,654188021306165538,78467637892]
def h4095x272n19 : Nat := positions [84,114,126,162,234,258,276,282,288,312]
def h4095x272n20 : Nat := word60 [131071,576456354256912384,8589869056]
def h4095x272n21 : Nat := word60 [306528588265439368,72656282686883872,153264294132719684,277161722896]
def h4095x272n22 : Nat := positions [120,204,216,270,294]
def h4095x272n23 : Nat := word60 [1150669721972899840,576460752303423743,65535,2199006478336]
def h4095x272n24 : Nat := word60 [576605888945594624,37154980395810832,288302944472797312,141735002120]
def h4095x272n25 : Nat := positions [36,78,90,102,180,198,228,258,282,318]
def h4095x272n26 : Nat := word60 [2251782633816064,33554176,1125891316908032]
def h4095x272n27 : Nat := word60 [36609618467652624,148690290864296002,18304809233826312,567208445985]
def h4095x272n28 : Nat := positions [72,132,138,156,174,222,276,288,300,312]
def h4095x272n29 : Nat := word60 [0,4398012956672,1151795604700004352,127]
def h4095x272n30 : Nat := word60 [77722870922676258,297389377888723588,38861435461338129,1134450446658]
def h4095x272n31 : Nat := positions [30,48,66,144,150,162,168,186,192,210,270,306]
def h4095x272n32 : Nat := word60 [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]
def h4095x272n33 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,8521760]
def h4095x272n34 : Nat := word60 [622211535850575968,640511946986760354,658807820489996515,658812288346769700,658812288346769700,9849124]
def h4095x272W : List W := [compactW 47 2251799813685247 h4095x272n0 h4095x272n1 0,compactW 3008 h4095x272n2 h4095x272n3 h4095x272n4 0,compactW 192512 h4095x272n5 h4095x272n6 h4095x272n7 0,compactW 12320768 h4095x272n8 h4095x272n9 h4095x272n10 0,compactW 788529152 h4095x272n11 h4095x272n12 h4095x272n13 0,compactW 50465865728 h4095x272n14 h4095x272n15 h4095x272n16 0,compactW 1090785345 h4095x272n17 h4095x272n18 h4095x272n19 0,compactW 2181570690 h4095x272n20 h4095x272n21 h4095x272n22 0,compactW 4363141380 h4095x272n23 h4095x272n24 h4095x272n25 0,compactW 8726282760 h4095x272n26 h4095x272n27 h4095x272n28 0,compactW 34905131040 h4095x272n29 h4095x272n30 h4095x272n31 0]
def h4095x272T : ReplayTree := (.s 3 (.s 2 .d .d) (.s 1 (.e (.s 1 .d (.s 1 (.e (.s 5 .d .d) .d) .d)) .d) (.s 1 .d (.e (.s 4 (.s 3 .d (.e (.s 5 .d .d) .d)) (.s 5 .d .d)) .d))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x272D : checkNode (stock 4095) 51266911215 6075089166 45191822049 h4095x272n32 h4095x272n33 h4095x272n34 12 h4095x272L h4095x272W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x272R : noStates 51266911215 6075089166 45191822049 h4095x272n32 h4095x272n33 12 13 (initialStates h4095x272W h4095x272n32 h4095x272n33 h4095x272n34 12) = true := by
  rw [show initialStates h4095x272W h4095x272n32 h4095x272n33 h4095x272n34 12 = [1021, 1533, 1789, 1917, 1981, 2045].map (rootCode h4095x272W h4095x272n34) from rfl]
  apply replaySound h4095x272T
  simp only [h4095x272T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h4095x272 : impossible 51266911215 4095 12 :=
  prove_submat h4095x272D (ball_cons h4095x152 (ball_cons h4095x168 (ball_cons h4095x193 (ball_cons h4095x201 (ball_cons h4095x234 (ball_cons h4095x246 (ball_cons h4095x262 (ball_cons h4095x263 (ball_cons h4095x245 (ball_cons h4095x79 (ball_cons h4095x264 (ball_cons h4095x181 (ball_cons h4095x267 (ball_cons h4095x29 (ball_cons h4095x268 (ball_cons h4095x249 (ball_cons h4095x219 (ball_cons h4095x255 (ball_cons h4095x233 (ball_cons h4095x157 (ball_cons h4095x167 (ball_cons h4095x124 (ball_cons h4095x191 (ball_cons h4095x136 (ball_cons h4095x141 (ball_cons h4095x198 (ball_cons h4095x206 (ball_cons h4095x238 (ball_cons h4095x173 (ball_cons h4095x143 (ball_cons h4095x11 (ball_cons h4095x244 (ball_cons h4095x214 (ball_cons h4095x15 (ball_cons h4095x60 (ball_cons h4095x223 (ball_cons h4095x231 (ball_cons h4095x145 (ball_cons h4095x24 (ball_cons h4095x98 (ball_cons h4095x147 (ball_cons h4095x148 (ball_cons h4095x101 (ball_cons h4095x247 (ball_cons h4095x103 (ball_cons h4095x72 (ball_cons h4095x149 (ball_cons h4095x26 (ball_cons h4095x271 (ball_cons h4095x34 (ball_cons h4095x135 (ball_cons h4095x86 (ball_cons h4095x93 (ball_cons h4095x248 ball_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))) h4095x272R
end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x0 : impossible 511303680 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x1 : impossible 7987230 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x2 : impossible 511303710 3005 7 :=
  certBound (ls := [(511303680,7),(7987230,6)]) (ball_cons h3005x0 (ball_cons h3005x1 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x3 : impossible 906190902 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x4 : impossible 920346678 3005 7 :=
  certBound (ls := [(906190902,7)]) (ball_cons h3005x3 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x5 : impossible 15441978 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x6 : impossible 443129882 3005 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x7 : impossible 988520506 3005 7 :=
  certBound (ls := [(15441978,7),(443129882,5)]) (ball_cons h3005x5 (ball_cons h3005x6 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x8 : impossible 15974460 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x9 : impossible 1022607420 3005 7 :=
  certBound (ls := [(15974460,7)]) (ball_cons h3005x8 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x10 : impossible 16506942 3005 7 :=
  certBound (ls := [(15441978,7)]) (ball_cons h3005x5 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x11 : impossible 1040441406 3005 7 :=
  certBound (ls := [(906190902,7)]) (ball_cons h3005x3 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x12 : impossible 1022361660 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x13 : impossible 1056440382 3005 7 :=
  certBound (ls := [(1022361660,7)]) (ball_cons h3005x12 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x14 : impossible 1056694272 3005 7 :=
  certBound (ls := [(511303680,7)]) (ball_cons h3005x0 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x15 : impossible 1056694334 3005 9 :=
  certBound (ls := [(511303710,8),(920346678,8),(988520506,8),(1022607420,8),(16506942,8),(1040441406,8),(1056440382,8),(1056694272,8)]) (ball_cons h3005x2 (ball_cons h3005x4 (ball_cons h3005x7 (ball_cons h3005x9 (ball_cons h3005x10 (ball_cons h3005x11 (ball_cons h3005x13 (ball_cons h3005x14 ball_nil)))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x16 : impossible 32212377630 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x17 : impossible 32220241950 3005 7 :=
  certBound (ls := [(32212377630,7)]) (ball_cons h3005x16 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x18 : impossible 32715694110 3005 7 :=
  certBound (ls := [(32212377630,7)]) (ball_cons h3005x16 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x19 : impossible 32723435520 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x20 : impossible 23997186070 3005 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x21 : impossible 32723435550 3005 7 :=
  certBound (ls := [(32723435520,7),(23997186070,5)]) (ball_cons h3005x19 (ball_cons h3005x20 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x22 : impossible 238608384 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x23 : impossible 15036112896 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x24 : impossible 15267323904 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x25 : impossible 15270936576 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x26 : impossible 15270993920 3005 7 :=
  certBound (ls := [(238608384,6),(15036112896,6),(15267323904,6),(15270936576,6)]) (ball_cons h3005x22 (ball_cons h3005x23 (ball_cons h3005x24 (ball_cons h3005x25 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x27 : impossible 32723558400 3005 7 :=
  certRestrict (by decide +kernel) h3005x26

def h3005x28L : List (Nat × Nat) := [(511303710,8),(32220241950,8),(32715694110,8),(32723435550,8),(32723558400,8)]
def h3005x28n0 : Nat := word60 [36046397799139329,268566592]
def h3005x28n1 : Nat := word60 [504649569187950606,3759932288]
def h3005x28n2 : Nat := word60 [1152903912420802560,63]
def h3005x28n3 : Nat := word60 [577305589751840816,12891196417]
def h3005x28n4 : Nat := word60 [0,268435392]
def h3005x28n5 : Nat := word60 [3379349793669312,51564785670]
def h3005x28n6 : Nat := word60 [0,549487378432]
def h3005x28n7 : Nat := word60 [31540598074246912,481271332920]
def h3005x28n8 : Nat := word60 [36011204832921599,131008]
def h3005x28n9 : Nat := word60 [76598595323171074,69290180744]
def h3005x28n10 : Nat := word60 [1116892707592075264,549487378495]
def h3005x28n11 : Nat := word60 [145312041127780420,18262528258]
def h3005x28n12 : Nat := word60 [17592181850112,268304384]
def h3005x28n13 : Nat := word60 [585753964236014096,141803160592]
def h3005x28n14 : Nat := word60 [1152921504606846975,549755813887]
def h3005x28W : List W := [compactW 30 8589934591 h3005x28n0 16777216 0,compactW 122880 17583596109824 h3005x28n1 262144 0,compactW 7864320 h3005x28n2 h3005x28n3 4096 0,compactW 503316480 h3005x28n4 h3005x28n5 64 0,compactW 32212254720 h3005x28n6 h3005x28n7 1 0,compactW 2181570562 h3005x28n8 h3005x28n9 0 0,compactW 4363141124 h3005x28n10 h3005x28n11 0 0,compactW 8726282248 h3005x28n12 h3005x28n13 0 0]
def h3005x28T : ReplayTree := (.s 5 .d (.e (.s 13 .d .d) .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x28D : checkNode (stock 3005) 32723558430 4464345102 28259213328 h3005x28n14 545392672 562436193 9 h3005x28L h3005x28W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x28R : noStates 32723558430 4464345102 28259213328 h3005x28n14 545392672 9 13 (initialStates h3005x28W h3005x28n14 545392672 562436193 9) = true := by
  rw [show initialStates h3005x28W h3005x28n14 545392672 562436193 9 = [239, 247, 251, 253, 254, 255].map (rootCode h3005x28W 562436193) from rfl]
  apply replaySound h3005x28T
  simp only [h3005x28T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x28 : impossible 32723558430 3005 9 :=
  prove_submat h3005x28D (ball_cons h3005x2 (ball_cons h3005x17 (ball_cons h3005x18 (ball_cons h3005x21 (ball_cons h3005x27 ball_nil))))) h3005x28R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x29 : impossible 637689894 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x30 : impossible 40802344998 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x31 : impossible 41439723558 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x32 : impossible 41439879168 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x33 : impossible 41439879206 3005 7 :=
  certBound (ls := [(637689894,6),(40802344998,6),(41439723558,6),(41439879168,6)]) (ball_cons h3005x29 (ball_cons h3005x30 (ball_cons h3005x31 (ball_cons h3005x32 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x34 : impossible 58888249398 3005 7 :=
  certRestrict (by decide +kernel) h3005x33

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x35 : impossible 64424755260 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x36 : impossible 65431388220 3005 7 :=
  certBound (ls := [(64424755260,7)]) (ball_cons h3005x35 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x37 : impossible 66572247102 3005 7 :=
  certBound (ls := [(32212377630,7)]) (ball_cons h3005x16 ball_nil) (by decide +kernel) (by decide +kernel)

def h3005x38L : List (Nat × Nat) := [(32715694110,8),(58888249398,8),(65431388220,8),(1040441406,8),(66572247102,8)]
def h3005x38n0 : Nat := word60 [108139193397417987,805699776]
def h3005x38n1 : Nat := word60 [1009299138375901212,7519864576]
def h3005x38n2 : Nat := word60 [1116892707587883008,268435455]
def h3005x38n3 : Nat := word60 [1689674896834656,25782392835]
def h3005x38n4 : Nat := word60 [0,549487378432]
def h3005x38n5 : Nat := word60 [33793497936693120,515647856700]
def h3005x38n6 : Nat := word60 [1116892707587885055,63]
def h3005x38n7 : Nat := word60 [146438491059003524,35450790148]
def h3005x38n8 : Nat := word60 [4192256,549487378432]
def h3005x38n9 : Nat := word60 [288934407358726184,10742663681]
def h3005x38n10 : Nat := word60 [17592181850112,131008]
def h3005x38n11 : Nat := word60 [4505799724892416,68753047560]
def h3005x38n12 : Nat := word60 [36011204832919552,268304384]
def h3005x38n13 : Nat := word60 [90115994497848322,275549323424]
def h3005x38n14 : Nat := word60 [1152921504606846975,549755813887]
def h3005x38W : List W := [compactW 62 8589934591 h3005x38n0 0 0,compactW 253952 36028788429029376 h3005x38n1 0 0,compactW 1040187392 h3005x38n2 h3005x38n3 16777216 0,compactW 66571993088 h3005x38n4 h3005x38n5 262144 0,compactW 2181046274 h3005x38n6 h3005x38n7 4096 0,compactW 4362092548 h3005x38n8 h3005x38n9 0 0,compactW 8724185096 h3005x38n10 h3005x38n11 64 0,compactW 34896740384 h3005x38n12 h3005x38n13 1 0]
def h3005x38T : ReplayTree := (.s 4 .d (.e (.s 13 .d .d) .d))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x38D : checkNode (stock 3005) 67612434494 4999774222 62612660272 h3005x38n14 545392672 562436193 9 h3005x38L h3005x38W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x38R : noStates 67612434494 4999774222 62612660272 h3005x38n14 545392672 9 13 (initialStates h3005x38W h3005x38n14 545392672 562436193 9) = true := by
  rw [show initialStates h3005x38W h3005x38n14 545392672 562436193 9 = [247, 251, 253, 254, 255].map (rootCode h3005x38W 562436193) from rfl]
  apply replaySound h3005x38T
  simp only [h3005x38T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x38 : impossible 67612434494 3005 9 :=
  prove_submat h3005x38D (ball_cons h3005x18 (ball_cons h3005x34 (ball_cons h3005x36 (ball_cons h3005x11 (ball_cons h3005x37 ball_nil))))) h3005x38R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x39 : impossible 58888028214 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x40 : impossible 58902183990 3005 6 :=
  certBound (ls := [(58888028214,7)]) (ball_cons h3005x39 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x41 : impossible 67612180542 3005 7 :=
  certBound (ls := [(58888028214,7)]) (ball_cons h3005x39 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x42 : impossible 67628433408 3005 7 :=
  certBound (ls := [(32723435520,7)]) (ball_cons h3005x19 ball_nil) (by decide +kernel) (by decide +kernel)

def h3005x43L : List (Nat × Nat) := [(32723435550,8),(58902183990,7),(67612180542,8),(67628433408,8),(1022361660,7)]
def h3005x43n0 : Nat := word60 [108139193397417987,805699776]
def h3005x43n1 : Nat := word60 [1009299138375901212,7519864576]
def h3005x43n2 : Nat := word60 [1116892707587883008,268435455]
def h3005x43n3 : Nat := word60 [1689674896834656,25782392835]
def h3005x43n4 : Nat := word60 [0,549487378432]
def h3005x43n5 : Nat := word60 [33793497936693120,515647856700]
def h3005x43n6 : Nat := word60 [1116910291183994879,63]
def h3005x43n7 : Nat := word60 [2252899862446208,34376523780]
def h3005x43n8 : Nat := word60 [36011204837111808,549487378432]
def h3005x43n9 : Nat := word60 [563224965611552,8594130945]
def h3005x43n10 : Nat := word60 [8585740288,131008]
def h3005x43n11 : Nat := word60 [148691390921449732,69827313928]
def h3005x43n12 : Nat := word60 [0,268304384]
def h3005x43n13 : Nat := word60 [666858359284077586,279846388896]
def h3005x43n14 : Nat := word60 [1152921504606846975,549755813887]
def h3005x43W : List W := [compactW 62 8589934591 h3005x43n0 262144 0,compactW 16252928 36028788429029376 h3005x43n1 4096 0,compactW 1040187392 h3005x43n2 h3005x43n3 0 0,compactW 66571993088 h3005x43n4 h3005x43n5 16777216 0,compactW 2181562370 h3005x43n6 h3005x43n7 16777216 0,compactW 4363124740 h3005x43n8 h3005x43n9 0 0,compactW 8726249480 h3005x43n10 h3005x43n11 64 0,compactW 34904997920 h3005x43n12 h3005x43n13 1 0]
def h3005x43B : Nat := 579213473
def h3005x43T : ReplayTree := (.s 2 .d (.s 2 .d (.e .d .d)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x43D : checkNode (stock 3005) 67628433470 5001183246 62627250224 h3005x43n14 545392672 h3005x43B 9 h3005x43L h3005x43W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x43R : noStates 67628433470 5001183246 62627250224 h3005x43n14 545392672 9 13 (initialStates h3005x43W h3005x43n14 545392672 h3005x43B 9) = true := by
  rw [show initialStates h3005x43W h3005x43n14 545392672 h3005x43B 9 = [247, 251, 253, 254, 255].map (rootCode h3005x43W h3005x43B) from rfl]
  apply replaySound h3005x43T
  simp only [h3005x43T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x43 : impossible 67628433470 3005 9 :=
  prove_submat h3005x43D (ball_cons h3005x21 (ball_cons h3005x40 (ball_cons h3005x41 (ball_cons h3005x42 (ball_cons h3005x12 ball_nil))))) h3005x43R

def h3005x44L : List (Nat × Nat) := [(15441978,7)]
def h3005x44n0 : Nat := word60 [844631138906115,50343939]
def h3005x44n1 : Nat := word60 [3378524555624460,201375756]
def h3005x44n2 : Nat := word60 [31532895852494960,1879507056]
def h3005x44n3 : Nat := word60 [0,68719476735]
def h3005x44n4 : Nat := positions [7,19,31,43,55,67,79,91]
def h3005x44n5 : Nat := word60 [1081127857799827200,64440241920]
def h3005x44n6 : Nat := word60 [1152640029630140415,4095]
def h3005x44n7 : Nat := word60 [73201365371863300,4363141380]
def h3005x44n8 : Nat := word60 [68719472640,16773120]
def h3005x44n9 : Nat := word60 [148655080447476240,8860533264]
def h3005x44n10 : Nat := word60 [281406257233920,68702699520]
def h3005x44n11 : Nat := word60 [595183409215842370,35475695682]
def h3005x44n12 : Nat := word60 [1152921504606846975,68719476735]
def h3005x44W : List W := [compactW 58 16777215 h3005x44n0 0 0,compactW 237568 281474959933440 h3005x44n1 0 0,compactW 15204352 1152640029630136320 h3005x44n2 0 0,compactW 973078528 h3005x44n3 h3005x44n4 1 0,compactW 62277025792 0 h3005x44n5 1 0,compactW 2181570562 h3005x44n6 h3005x44n7 0 0,compactW 8726282248 h3005x44n8 h3005x44n9 0 0,compactW 34905128992 h3005x44n10 h3005x44n11 0 0]
def h3005x44T : ReplayTree := (.s 1 (.e (.s 19 .d .d) .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x44D : checkNode (stock 3005) 63265546298 705331210 62560215088 h3005x44n12 32 33 8 h3005x44L h3005x44W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x44R : noStates 63265546298 705331210 62560215088 h3005x44n12 32 8 13 (initialStates h3005x44W h3005x44n12 32 33 8) = true := by
  rw [show initialStates h3005x44W h3005x44n12 32 33 8 = [239, 247].map (rootCode h3005x44W 33) from rfl]
  apply replaySound h3005x44T
  simp only [h3005x44T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x44 : impossible 63265546298 3005 8 :=
  prove_submat h3005x44D (ball_cons h3005x5 ball_nil) h3005x44R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x45 : impossible 11182122 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x46 : impossible 11714604 3005 5 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x47 : impossible 3727374 3005 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x48 : impossible 188462 3005 4 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x49 : impossible 12247086 3005 6 :=
  certBound (ls := [(11182122,6),(11714604,6),(3727374,5),(188462,5)]) (ball_cons h3005x45 (ball_cons h3005x46 (ball_cons h3005x47 (ball_cons h3005x48 ball_nil)))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x50 : impossible 15036112910 3005 6 :=
  certBound (ls := [(15036112896,6),(3727374,5)]) (ball_cons h3005x23 (ball_cons h3005x47 ball_nil)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x51 : impossible 45108338730 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x52 : impossible 49392312366 3005 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h3005x53L : List (Nat × Nat) := [(12247086,7),(15036112910,7),(45108338730,7),(49392312366,7)]
def h3005x53n0 : Nat := word60 [1080863910568919040,15]
def h3005x53n1 : Nat := word60 [63297651233317088,14]
def h3005x53n2 : Nat := word60 [1152640029630201600,15]
def h3005x53n3 : Nat := word60 [113031520059494801,9]
def h3005x53n4 : Nat := word60 [1152921504606846975,15]
def h3005x53W : List W := [compactW 46 16777215 72340172838076673 0 0,compactW 188416 1099494850560 434041037028460038 0 0,compactW 12058624 72056494526300160 1736164148113840152 262144 0,compactW 49392123904 h3005x53n0 h3005x53n1 1 0,compactW 2148016130 280375465083135 2459565876494606882 0 0,compactW 4296032260 h3005x53n2 289360691352306692 4096 0,compactW 8592064520 4294901760 5208492444341520456 0 0,compactW 34368258080 1095216660480 h3005x53n3 64 0]
def h3005x53T : ReplayTree := (.s 15 .d .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x53D : checkNode (stock 3005) 49404370990 4296704014 45107666976 h3005x53n4 8521760 8788065 8 h3005x53L h3005x53W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x53R : noStates 49404370990 4296704014 45107666976 h3005x53n4 8521760 8 13 (initialStates h3005x53W h3005x53n4 8521760 8788065 8) = true := by
  rw [show initialStates h3005x53W h3005x53n4 8521760 8788065 8 = [119, 123, 125, 126, 127, 183, 187, 189, 190, 191, 215, 219, 221, 222, 223, 231, 235, 237, 238, 239, 247, 251, 253, 254, 255].map (rootCode h3005x53W 8788065) from rfl]
  apply replaySound h3005x53T
  simp only [h3005x53T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x53 : impossible 49404370990 3005 8 :=
  prove_submat h3005x53D (ball_cons h3005x49 (ball_cons h3005x50 (ball_cons h3005x51 (ball_cons h3005x52 ball_nil)))) h3005x53R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x54 : impossible 66588500030 3005 8 :=
  certRestrict (by decide +kernel) h3005x53

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x55 : impossible 67628687360 3005 8 :=
  certBound (ls := [(32723558400,8)]) (ball_cons h3005x27 ball_nil) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x56 : impossible 155686 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x57 : impossible 172074 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x58 : impossible 180268 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x59 : impossible 3727360 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x60 : impossible 637534246 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x61 : impossible 238551040 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x62 : impossible 13086277632 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x63 : impossible 39258832896 3005 3 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h3005x64L : List (Nat × Nat) := [(1056694334,10),(32723558430,10),(67612434494,10),(67628433470,10),(63265546298,9),(66588500030,9),(67628687360,9),(920346678,8),(1022607420,8),(49404370990,9),(511303710,8),(988520506,8),(32220241950,8),(32715694110,8),(58888249398,8),(65431388220,8),(32723435550,8),(58902183990,7),(16506942,8),(1040441406,8),(1056440382,8),(1056694272,8),(66572247102,8),(67612180542,8),(67628433408,8),(41439879206,8),(15270993920,8),(15441978,7),(15974460,7),(906190902,7),(1022361660,7),(511303680,7),(32212377630,7),(49392312366,7),(64424755260,7),(15036112910,7),(45108338730,7),(58888028214,7),(32723435520,7),(7987230,6),(443129882,5),(23997186070,5),(11182122,6),(11714604,6),(238608384,6),(40802344998,6),(15036112896,6),(41439723558,6),(15267323904,6),(41439879168,6),(15270936576,6),(3727374,5),(188462,5),(155686,4),(172074,4),(180268,4),(3727360,4),(637534246,4),(238551040,4),(13086277632,4),(39258832896,4)]
def h3005x64n0 : Nat := word60 [216185977058672643,13511623566167040,3145920]
def h3005x64n1 : Nat := positions [36,126,144,156,186,228,264,276,288,294,300,336,348,354,360]
def h3005x64n2 : Nat := word60 [1152917106560335872,1023]
def h3005x64n3 : Nat := word60 [864814281274097692,126108486617559041,29361920]
def h3005x64n4 : Nat := positions [18,96,102,120,138,144,180,222,228,246,282,300,342,348]
def h3005x64n5 : Nat := word60 [0,274877905920]
def h3005x64n6 : Nat := word60 [985222551699680,1008867892940472334,234895360]
def h3005x64n7 : Nat := word60 [4096,18014399600263168,18014399583490048,4398063554560,18300272606445568,18018797646778368,1]
def h3005x64n8 : Nat := word60 [0,1152921229728940032,1048575]
def h3005x64n9 : Nat := word60 [3377905891541760,211119118221360,805355523]
def h3005x64n10 : Nat := word60 [18014399583223808,281474976714752,285873023225856,18014468319744000,69793484800,69810262080]
def h3005x64n11 : Nat := word60 [0,0,17178820608]
def h3005x64n12 : Nat := word60 [67558117830835200,4222382364427200,16107110460]
def h3005x64n13 : Nat := word60 [285873023221761,18295873486192705,18300271532703809,18014398509482049,17043457,285942833483840]
def h3005x64n14 : Nat := word60 [16383,4503324766239744]
def h3005x64n15 : Nat := word60 [292751843933619204,18296990245851200,1078001924]
def h3005x64n16 : Nat := positions [48,90,168,180,204,258,330,354,360]
def h3005x64n17 : Nat := word60 [268419072,274861129728,17178820608]
def h3005x64n18 : Nat := word60 [577621907453640968,36101369215852560,276840961]
def h3005x64n19 : Nat := positions [24,66,162,216,240,252,324]
def h3005x64n20 : Nat := word60 [72057593769492480,1148417904979476480,63]
def h3005x64n21 : Nat := word60 [9148495122925600,144686969021038722,2181171208]
def h3005x64n22 : Nat := positions [42,84,102,150,174,222,246,270,282,294,318,342,360]
def h3005x64n23 : Nat := word60 [1080863910568919040,1023,1048512]
def h3005x64n24 : Nat := word60 [180717965197484162,587755625128266248,8726782112]
def h3005x64n25 : Nat := word60 [64,68719742977,68719476736,18295874559938624,281543712964673,18295942205669441]
def h3005x64n26 : Nat := word60 [1152921504606846975,1152921504606846975,17179869183]
def h3005x64n27 : Nat := word60 [585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,585610922974906400,32]
def h3005x64n28 : Nat := word60 [622497478683793505,640516345050314979,658812218536507619,676826686856251684,677112629689735590,713713312375663013,39]
def h3005x64W : List W := [compactW 62 4398046511103 h3005x64n0 h3005x64n1 0,compactW 253952 h3005x64n2 h3005x64n3 h3005x64n4 0,compactW 16252928 h3005x64n5 h3005x64n6 h3005x64n7 0,compactW 1040187392 h3005x64n8 h3005x64n9 h3005x64n10 0,compactW 66571993088 h3005x64n11 h3005x64n12 h3005x64n13 0,compactW 2181570562 h3005x64n14 h3005x64n15 h3005x64n16 0,compactW 4363141124 h3005x64n17 h3005x64n18 h3005x64n19 0,compactW 8726282248 h3005x64n20 h3005x64n21 h3005x64n22 0,compactW 34905128992 h3005x64n23 h3005x64n24 h3005x64n25 0]
def h3005x64T : ReplayTree := (.s 3 (.s 1 (.e (.s 11 (.s 3 (.s 1 .d (.s 1 .d .d)) (.s 1 .d (.s 3 .d .d))) (.s 4 (.s 1 (.e (.s 8 .d (.s 8 .d .d)) .d) (.s 1 (.e (.s 5 .d (.s 8 .d .d)) .d) .d)) (.s 9 (.s 4 .d .d) (.s 7 .d .d)))) .d) (.s 1 (.e (.s 11 (.s 4 .d .d) (.s 8 .d .d)) .d) (.e (.s 14 (.s 7 (.s 4 .d .d) (.s 5 .d .d)) (.s 9 (.s 4 .d .d) (.s 3 .d (.s 6 .d .d)))) .d))) (.s 1 (.e (.s 12 (.s 1 .d .d) (.s 5 .d (.s 10 .d .d))) .d) (.s 1 (.e (.s 9 (.s 4 .d .d) (.s 6 .d .d)) .d) (.e (.s 18 (.s 8 (.s 4 (.s 1 .d (.s 1 (.e (.s 18 (.s 13 (.s 12 .d .d) (.s 3 .d .d)) (.s 4 (.s 1 .d .d) (.s 2 .d .d))) .d) .d)) (.s 1 (.e (.s 6 .d (.s 2 .d .d)) .d) (.s 2 .d (.e (.s 14 (.s 10 .d .d) (.s 3 .d .d)) .d)))) (.s 6 (.s 1 .d (.s 1 (.e (.s 8 .d (.s 5 .d .d)) .d) .d)) (.s 2 (.s 1 (.e (.s 2 (.s 1 .d .d) (.s 6 .d (.s 7 .d .d))) .d) (.e (.s 13 (.s 7 .d .d) (.s 5 .d (.s 5 .d .d))) .d)) (.s 1 (.e (.s 14 (.s 9 .d .d) (.s 1 (.e (.s 11 .d .d) .d) .d)) .d) (.e (.s 15 (.s 4 (.s 3 .d .d) (.s 1 .d (.s 4 .d .d))) (.s 3 (.s 2 .d .d) (.s 3 .d (.s 7 .d .d)))) .d))))) (.s 11 (.s 6 (.s 1 (.e (.s 9 (.s 7 .d .d) (.s 6 .d (.s 2 .d .d))) .d) (.s 4 .d .d)) (.s 3 (.s 1 .d .d) (.s 1 .d (.e (.s 5 (.s 1 (.e (.s 12 .d .d) .d) (.s 1 (.e (.s 9 .d (.s 7 .d .d)) .d) .d)) (.s 9 (.s 7 .d .d) (.s 7 .d .d))) .d)))) (.s 9 (.s 1 (.e (.s 1 .d .d) .d) (.s 1 (.e (.s 1 (.e (.s 10 .d .d) .d) (.s 7 .d .d)) .d) .d)) (.s 4 (.s 3 .d (.e (.s 16 .d .d) .d)) (.s 6 .d .d))))) .d))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x64D : checkNode (stock 3005) 67628687422 5001347086 62627340336 h3005x64n26 h3005x64n27 h3005x64n28 11 h3005x64L h3005x64W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x64R : noStates 67628687422 5001347086 62627340336 h3005x64n26 h3005x64n27 11 13 (initialStates h3005x64W h3005x64n26 h3005x64n27 h3005x64n28 11) = true := by
  rw [show initialStates h3005x64W h3005x64n26 h3005x64n27 h3005x64n28 11 = [495, 503, 507, 509, 510, 511].map (rootCode h3005x64W h3005x64n28) from rfl]
  apply replaySound h3005x64T
  simp only [h3005x64T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h3005x64 : impossible 67628687422 3005 11 :=
  prove_submat h3005x64D (ball_cons h3005x15 (ball_cons h3005x28 (ball_cons h3005x38 (ball_cons h3005x43 (ball_cons h3005x44 (ball_cons h3005x54 (ball_cons h3005x55 (ball_cons h3005x4 (ball_cons h3005x9 (ball_cons h3005x53 (ball_cons h3005x2 (ball_cons h3005x7 (ball_cons h3005x17 (ball_cons h3005x18 (ball_cons h3005x34 (ball_cons h3005x36 (ball_cons h3005x21 (ball_cons h3005x40 (ball_cons h3005x10 (ball_cons h3005x11 (ball_cons h3005x13 (ball_cons h3005x14 (ball_cons h3005x37 (ball_cons h3005x41 (ball_cons h3005x42 (ball_cons h3005x33 (ball_cons h3005x26 (ball_cons h3005x5 (ball_cons h3005x8 (ball_cons h3005x3 (ball_cons h3005x12 (ball_cons h3005x0 (ball_cons h3005x16 (ball_cons h3005x52 (ball_cons h3005x35 (ball_cons h3005x50 (ball_cons h3005x51 (ball_cons h3005x39 (ball_cons h3005x19 (ball_cons h3005x1 (ball_cons h3005x6 (ball_cons h3005x20 (ball_cons h3005x45 (ball_cons h3005x46 (ball_cons h3005x22 (ball_cons h3005x30 (ball_cons h3005x23 (ball_cons h3005x31 (ball_cons h3005x24 (ball_cons h3005x32 (ball_cons h3005x25 (ball_cons h3005x47 (ball_cons h3005x48 (ball_cons h3005x56 (ball_cons h3005x57 (ball_cons h3005x58 (ball_cons h3005x59 (ball_cons h3005x60 (ball_cons h3005x61 (ball_cons h3005x62 (ball_cons h3005x63 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) h3005x64R
end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x0 : impossible 7989150 2973 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x1 : impossible 257982 2973 7 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x2 : impossible 11184810 2973 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x3 : impossible 15445690 2973 6 :=
  certRestrict (by decide +kernel) h2973x2

def h2973x4L : List (Nat × Nat) := [(7989150,8),(257982,8),(15445690,7)]
def h2973x4n0 : Nat := word60 [844631138906115,50343939]
def h2973x4n1 : Nat := word60 [1152640029630136320,4095]
def h2973x4n2 : Nat := word60 [126131583409979840,7518028224]
def h2973x4n3 : Nat := word60 [0,68719472640]
def h2973x4n4 : Nat := word60 [1009052667279838720,60144225792]
def h2973x4n5 : Nat := word60 [4095,16773120]
def h2973x4n6 : Nat := word60 [19144972481871940,1141129284]
def h2973x4n7 : Nat := word60 [281406274007040,68702699520]
def h2973x4n8 : Nat := positions [7,19,31,43,55,67,79,91]
def h2973x4n9 : Nat := word60 [146402730743726600,8726282760]
def h2973x4n10 : Nat := word60 [0,4095]
def h2973x4n11 : Nat := word60 [586174010400843810,34938693666]
def h2973x4n12 : Nat := word60 [1152921504606846975,68719476735]
def h2973x4W : List W := [compactW 62 68719476735 h2973x4n0 0 0,compactW 253952 h2973x4n1 h2973x4n2 0 0,compactW 16252928 h2973x4n3 h2973x4n4 64 0,compactW 532610 h2973x4n5 h2973x4n6 0 0,compactW 1065220 h2973x4n7 h2973x4n8 4096 0,compactW 2130440 1152640098332835840 h2973x4n9 0 0,compactW 8521760 h2973x4n10 h2973x4n11 1 0]
def h2973x4T : ReplayTree := (.e (.s 9 .d (.s 15 .d .d)) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x4D : checkNode (stock 2973) 16510910 1736974 14773936 h2973x4n12 133152 141409 9 h2973x4L h2973x4W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x4R : noStates 16510910 1736974 14773936 h2973x4n12 133152 9 13 (initialStates h2973x4W h2973x4n12 133152 141409 9) = true := by
  rw [show initialStates h2973x4W h2973x4n12 133152 141409 9 = [127].map (rootCode h2973x4W 141409) from rfl]
  apply replaySound h2973x4T
  simp only [h2973x4T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x4 : impossible 16510910 2973 9 :=
  prove_submat h2973x4D (ball_cons h2973x0 (ball_cons h2973x1 (ball_cons h2973x3 ball_nil))) h2973x4R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x5 : impossible 503441310 2973 8 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x6 : impossible 1040445374 2973 9 :=
  certBound (ls := [(503441310,9)]) (ball_cons h2973x5 ball_nil) (by decide +kernel) (by decide +kernel)

def h2973x7L : List (Nat × Nat) := []
def h2973x7n0 : Nat := word60 [108139193397417987,805699776]
def h2973x7n1 : Nat := word60 [1152903912420802560,63]
def h2973x7n2 : Nat := word60 [7885149518561728,120317833230]
def h2973x7n3 : Nat := word60 [0,549755813824]
def h2973x7n4 : Nat := word60 [27034798349354496,412518285360]
def h2973x7n5 : Nat := word60 [36011204832921599,131008]
def h2973x7n6 : Nat := positions [2,13,24,35,46,57,68,79,90]
def h2973x7n7 : Nat := word60 [1116910291188185088,63]
def h2973x7n8 : Nat := positions [9,20,31,42,53,64,75,86,97]
def h2973x7n9 : Nat := word60 [8585740288,268304384]
def h2973x7n10 : Nat := word60 [289497632324337736,19336794626]
def h2973x7n11 : Nat := word60 [0,549487378432]
def h2973x7n12 : Nat := word60 [77161820288782626,77884311689]
def h2973x7n13 : Nat := word60 [1152921504606846975,549755813887]
def h2973x7W : List W := [compactW 62 8589934591 h2973x7n0 0 0,compactW 16252928 h2973x7n1 h2973x7n2 0 0,compactW 1040187392 h2973x7n3 h2973x7n4 0 0,compactW 34078850 h2973x7n5 h2973x7n6 0 0,compactW 68157700 h2973x7n7 h2973x7n8 0 0,compactW 136315400 h2973x7n9 h2973x7n10 0 0,compactW 545261600 h2973x7n11 h2973x7n12 0 0]
def h2973x7T : ReplayTree := (.e (.s 18 .d .d) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x7D : checkNode (stock 2973) 1056444350 706216206 350228144 h2973x7n13 0 0 9 h2973x7L h2973x7W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x7R : noStates 1056444350 706216206 350228144 h2973x7n13 0 9 13 (initialStates h2973x7W h2973x7n13 0 0 9) = true := by
  rw [show initialStates h2973x7W h2973x7n13 0 0 9 = [127].map (rootCode h2973x7W 0) from rfl]
  apply replaySound h2973x7T
  simp only [h2973x7T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x7 : impossible 1056444350 2973 9 :=
  prove_submat h2973x7D ball_nil h2973x7R

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x8 : impossible 124830 2973 6 :=
  certBound (ls := []) ball_nil (by decide +kernel) (by decide +kernel)

def h2973x9L : List (Nat × Nat) := [(16510910,10),(1040445374,10),(1056444350,10),(503441310,9),(257982,8),(15445690,7),(124830,7),(11184810,7)]
def h2973x9n0 : Nat := word60 [216185977058672643,13511623566167040,3145920]
def h2973x9n1 : Nat := word60 [1080863910568919040,16777215]
def h2973x9n2 : Nat := word60 [1970445103399360,864814281274097692,469790721]
def h2973x9n3 : Nat := word60 [0,4503599610593280]
def h2973x9n4 : Nat := word60 [15763560827194880,985222551699680,3758325774]
def h2973x9n5 : Nat := word60 [0,1148417904979476480,17179869183]
def h2973x9n6 : Nat := word60 [54046494264668160,3377905891541760,12885688368]
def h2973x9n7 : Nat := word60 [16383,1148418179840606208,63]
def h2973x9n8 : Nat := word60 [288529461569192004,306263467499786244,71307520]
def h2973x9n9 : Nat := word60 [72053196259835904,4503324749463552]
def h2973x9n10 : Nat := word60 [18578482403479680,577621907453640968,4429455376]
def h2973x9n11 : Nat := word60 [1080868308346994688,1023,1048512]
def h2973x9n12 : Nat := word60 [578747876084154888,36171742255259680,545292802]
def h2973x9n13 : Nat := word60 [0,16776192,17178820608]
def h2973x9n14 : Nat := word60 [153272479828707362,153694718065150082,2183268488]
def h2973x9n15 : Nat := word60 [1152921504606846975,1152921504606846975,17179869183]
def h2973x9W : List W := [compactW 62 4398046511103 h2973x9n0 0 0,compactW 253952 h2973x9n1 h2973x9n2 4096 0,compactW 16252928 h2973x9n3 h2973x9n4 68736516160 0,compactW 1040187392 h2973x9n5 h2973x9n6 4467856506881 0,compactW 34087042 h2973x9n7 h2973x9n8 0 0,compactW 68174084 h2973x9n9 h2973x9n10 4399120252928 0,compactW 136348168 h2973x9n11 h2973x9n12 0 0,compactW 545392672 h2973x9n13 h2973x9n14 68719738880 0]
def h2973x9T : ReplayTree := (.e (.s 12 (.s 6 (.s 1 .d (.s 2 .d .d)) (.s 2 .d (.s 1 (.e .d .d) .d))) (.s 3 (.s 1 (.e (.s 11 .d (.s 7 .d .d)) .d) (.s 1 .d .d)) (.s 3 .d (.s 4 .d .d)))) .d)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x9D : checkNode (stock 2973) 1056698302 706380046 350318256 h2973x9n15 142971416741920 160842826520673 11 h2973x9L h2973x9W = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x9R : noStates 1056698302 706380046 350318256 h2973x9n15 142971416741920 11 13 (initialStates h2973x9W h2973x9n15 142971416741920 160842826520673 11) = true := by
  rw [show initialStates h2973x9W h2973x9n15 142971416741920 160842826520673 11 = [255].map (rootCode h2973x9W 160842826520673) from rfl]
  apply replaySound h2973x9T
  simp only [h2973x9T, Replay, (show Nat.beq 1 0 = false from rfl), (show Nat.beq 2 0 = false from rfl), (show Nat.beq 3 0 = false from rfl), (show Nat.beq 4 0 = false from rfl), (show Nat.beq 5 0 = false from rfl), (show Nat.beq 6 0 = false from rfl), (show Nat.beq 7 0 = false from rfl), (show Nat.beq 8 0 = false from rfl), (show Nat.beq 9 0 = false from rfl), (show Nat.beq 10 0 = false from rfl), (show Nat.beq 11 0 = false from rfl), (show Nat.beq 12 0 = false from rfl), (show Nat.beq 13 0 = false from rfl), (show Nat.beq 0 0 = true from rfl), Bool.false_eq_true, ite_true, ite_false, Nat.reduceSub, and_true, true_and]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem h2973x9 : impossible 1056698302 2973 11 :=
  prove_submat h2973x9D (ball_cons h2973x4 (ball_cons h2973x6 (ball_cons h2973x7 (ball_cons h2973x5 (ball_cons h2973x1 (ball_cons h2973x3 (ball_cons h2973x8 (ball_cons h2973x2 ball_nil)))))))) h2973x9R
end PEqualNP.Outside.V_meta_125326__k14

namespace PEqualNP.Outside.V_meta_125326__k14
open PEqualNP.CircuitLowerBounds

def candidate : Circuit :=
  ⟨[⟨.and, [3, 7]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [17, 16]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.not, [17]⟩, ⟨.and, [15, 21]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [18, 24]⟩], 25⟩

theorem upper : ∃ C : Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6075089166 (6 * i.val + j.val)) C := by
  refine ⟨candidate, ?_, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, candidate]
  · decide
  · decide +kernel

end PEqualNP.Outside.V_meta_125326__k14
namespace PEqualNP.Outside.V_meta_125326__k14
open PEqualNP.CircuitLowerBounds
theorem pairCase {m b p c d e k : Nat}
    (sub : p &&& m = p)
    (agree : (TARGET_FULL &&& m) &&& p = TARGET_FULL &&& p)
    (proper : TARGET_FULL &&& p ≠ 0 ∧ TARGET_FULL &&& p ≠ p)
    (coverage : ∀ w ∈ available m b, inAvailM p (available p e) (w &&& p))
    (flatA : ∀ w ∈ available m b, w ∉ available m c → isFlatOn p w = true)
    (flatB : ∀ w ∈ available m b, w ∉ available m d → isFlatOn p w = true)
    (distinct : ∀ w ∈ available m b, w ∈ available m c ∨ w ∈ available m d)
    (noA : impossible m c (k+2)) (noB : impossible m d (k+2))
    (child : impossible p e k) : impossible m b (k+2) := by
  intro h
  obtain ⟨zs, len, s, hs, path⟩ := exists_min_por h
  have tr := livePor_to_trace path
  have used (i : Nat) (no : impossible m i (k+2)) : ∃ w ∈ s, w ∉ available m i := by
    apply Finset.not_subset.mp
    intro inc
    exact no (build_mono (build_subset (liveTrace_to_build tr) inc) len)
  obtain ⟨a, ha, ma⟩ := used c noA
  obtain ⟨b', hb, mb⟩ := used d noB
  have ne : a ≠ b' := by
    rintro rfl
    exact (distinct a (hs ha)).elim ma mb
  have count : 1 < (s.filter (fun x => isFlatOn p x = true)).card :=
    Finset.one_lt_card.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, flatA a (hs ha) ma⟩,
      b', Finset.mem_filter.mpr ⟨hb, flatB b' (hs hb) mb⟩, ne⟩
  obtain ⟨n, u, hn, hu, built⟩ := liveTrace_proj_submat sub (agree ▸ proper.1) (agree ▸ proper.2) zs s
    (available p e) tr (fun x hx => coverage x (hs hx))
  rw [agree] at built
  exact child (build_mono (build_mono_u built hu) (by omega))

theorem assembled
    (col : impossible 51266911215 4095 12)
    (core : impossible 67628687422 3005 11)
    (corner : impossible 1056698302 2973 11) : impossible 68719476735 4095 13 := by
  have missingCol : impossible 68719476735 3005 13 :=
    absentCase (i := 30) (j := 34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have missingRow : impossible 68719476735 3037 13 :=
    absentCase (i := 6) (j := 30) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have lastRow : impossible 68719476735 3069 13 := by
    apply pairCase (p := 1056698302) (c := 3005) (d := 3037) (e := 2973) (k := 11)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold inAvailM
      decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact missingCol
    · exact missingRow
    · exact corner
  have missingCoreCol : impossible 68719472703 3005 12 :=
    absentCase (i := 30) (j := 34) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have row : impossible 68719472703 3069 12 := by
    apply splitCase (p := 67628687422) (c := 3005) (k := 11)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold inAvailM
      decide +kernel
    · decide +kernel
    · exact core
    · exact missingCoreCol
  have rowSplit : impossible 68719476735 3071 13 := by
    apply splitCase (p := 68719472703) (c := 3069) (k := 12)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold inAvailM
      decide +kernel
    · decide +kernel
    · exact row
    · exact lastRow
  have allInputs : impossible 68719476735 4095 13 := by
    apply splitCase (p := 51266911215) (c := 3071) (k := 12)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · unfold inAvailM
      decide +kernel
    · decide +kernel
    · exact bankCase (by decide +kernel) col
    · exact rowSplit
  exact allInputs

theorem refute_core (main_refute : impossible CELL_FULL 4095 13) (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6075089166 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM INP_ALL CELL_FULL) (beh X_FULL i) := by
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
  have hb := build_cap_k (build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs)
  rw [← hTARGET_proper.2.2] at hb
  have eq : stock 4095 = INP_ALL := by decide +kernel
  unfold impossible SubRefute at main_refute
  rw [eq] at main_refute
  exact main_refute hb

end PEqualNP.Outside.V_meta_125326__k14

theorem PEqualNP.Outside.V_meta_125326__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6075089166 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6075089166 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨PEqualNP.Outside.V_meta_125326__k14.upper, ?_⟩
  intro C legal _ represents
  by_contra! h
  exact PEqualNP.Outside.V_meta_125326__k14.refute_core (PEqualNP.Outside.V_meta_125326__k14.assembled PEqualNP.Outside.V_meta_125326__k14.h4095x272 PEqualNP.Outside.V_meta_125326__k14.h3005x64 PEqualNP.Outside.V_meta_125326__k14.h2973x9) C
    (fun g hg => ⟨(legal g hg).1,(legal g hg).2⟩) (by omega) represents
