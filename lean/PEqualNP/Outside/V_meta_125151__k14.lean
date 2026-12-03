import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_125151__k14.Search

theorem engine_credit_bigdog69lab_V_meta_125463__k14_Apache2 : True := trivial
theorem engine_credit_bose317_V_meta_124955__k14_Apache2 : True := trivial
theorem engine_credit_BrunoMonteiro_V_meta_125465__k14_Apache2 : True := trivial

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

def sliceOK {α : Type} (l : List α) (f : α → Bool) (j n : Nat) : Prop :=
  ((l.drop j).take n).all f = true
instance {α : Type} (l : List α) (f : α → Bool) (j n : Nat) : Decidable (sliceOK l f j n) :=
  inferInstanceAs (Decidable (((l.drop j).take n).all f = true))
theorem joinSlice {α : Type} {l : List α} {f : α → Bool} {j n : Nat}
    (h : sliceOK l f j n) (tail : (l.drop (j+n)).all f = true) : (l.drop j).all f = true :=
  all_next l f j n h tail

theorem endSlices {α : Type} {l : List α} {f : α → Bool} {j : Nat} (h : l.length ≤ j) :
    (l.drop j).all f = true := by rw [List.drop_eq_nil_of_le h]; rfl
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
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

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

def atlas (m : Nat) : Layout := if m == 87381 then ⟨0x5,0x1f,0x84210,0x8421,0x40e280,0xc206102,0x4⟩ else if m == 95703 then ⟨0x7,0x7f,0x408102040,0x10204081,0x1038a040,0xd3081c6102,0x5⟩ else if m == 120669 then ⟨0x5,0x1f,0x421084210,0x42108421,0x103ce2890c0,0xc206102,0x7⟩ else if m == 3461133 then ⟨0x4,0xf,0x88888,0x11111,0x123ce0c0,0x554302,0x5⟩ else if m == 6555225 then ⟨0x3,0x7,0x24924,0x9249,0x5922890c0,0x15184,0x6⟩ else if m == 7604061 then ⟨0x6,0x3f,0x820820820,0x41041041,0x5922890c0,0x554206102,0x6⟩ else if m == 7866270 then ⟨0x7,0x7f,0x408102040,0x10204081,0x162890c1,0x15513207102,0x5⟩ else if m == 15179385 then ⟨0x8,0xff,(Nat.lor (Nat.shiftLeft 0x8 60) 0x80808080808080),0x101010101010101,0x59240f2890c0,0x5d544c2c6144,0x8⟩ else if m == 15994749 then ⟨0x9,0x1ff,0x20100804020100,0x201008040201,0x5922890c0,0x175542c8185102,0x6⟩ else if m == 16244605 then ⟨0xb,0x7ff,(Nat.lor (Nat.shiftLeft 0x4008010020 60) 0x40080100200400),(Nat.lor (Nat.shiftLeft 0x10020040 60) 0x80100200400801),0x164903ce2890c0,(Nat.lor (Nat.shiftLeft 0x17 60) 0x55444c2c8185102),0x9⟩ else if m == 221564941 then ⟨0x4,0xf,0x88888888,0x11111111,0x6da6123ce0c0,0x554302,0x8⟩ else if m == 255651855 then ⟨0x6,0x3f,0x820820820820820,0x41041041041041,0x6da65848f383040,0x5544cd302,0xa⟩ else if m == 323749075 then ⟨0x5,0x1f,0x421084210,0x42108421,0x1961648a040,0x1c4c7184,0x7⟩ else if m == 352408917 then ⟨0x6,0x3f,0x820820820,0x41041041,0x69840e280,0x70c206102,0x6⟩ else if m == 391906775 then ⟨0x8,0xff,(Nat.lor (Nat.shiftLeft 0x8 60) 0x80808080808080),0x101010101010101,0x69961648a040,0x7144c81c6102,0x8⟩ else if m == 486659933 then ⟨0x6,0x3f,0x820820820820820,0x41041041041041,0x6da6103ce2890c0,0x70c206102,0xa⟩ else if m == 494260253 then ⟨0x6,0x3f,0x820820820820820,0x41041041041041,0x6da6164903ce0c0,0x71550c102,0xa⟩ else if m == 494262109 then ⟨0x8,0xff,(Nat.lor (Nat.shiftLeft 0x808080808 60) 0x80808080808080),(Nat.lor (Nat.shiftLeft 0x10101010 60) 0x101010101010101),(Nat.lor (Nat.shiftLeft 0x6da 60) 0x6164903ce2890c0),0x71550c206102,0xc⟩ else if m == 511303710 then ⟨0x7,0x7f,(Nat.lor (Nat.shiftLeft 0x4 60) 0x81020408102040),0x102040810204081,0x1b6995903ce0c1,0x1c5544cd102,0x9⟩ else if m == 528222144 then ⟨0x7,0x7f,0x81020408102040,0x2040810204081,0x6da658592289,0x1c5544c81c6,0x8⟩ else if m == 528349120 then ⟨0x9,0x1ff,(Nat.lor (Nat.shiftLeft 0x4020100804 60) 0x20100804020100),(Nat.lor (Nat.shiftLeft 0x40201008 60) 0x40201008040201),(Nat.lor (Nat.shiftLeft 0x1b 60) 0x6996164903ce289),0x1c5544cd3081c6,0xb⟩ else if m == 889412981 then ⟨0x9,0x1ff,(Nat.lor (Nat.shiftLeft 0x4 60) 0x20100804020100),0x40201008040201,0x1d69840e280,0x1c44c2c8185102,0x7⟩ else if m == 956538489 then ⟨0x7,0x7f,(Nat.lor (Nat.shiftLeft 0x4 60) 0x81020408102040),0x102040810204081,0x1d6d840f2890c0,0x1c44c2c6144,0x9⟩ else if m == 971247225 then ⟨0x7,0x7f,(Nat.lor (Nat.shiftLeft 0x4 60) 0x81020408102040),0x102040810204081,0x1d6d85922890c0,0x1c5d52c6144,0x9⟩ else if m == 971480697 then ⟨0x9,0x1ff,(Nat.lor (Nat.shiftLeft 0x4020100804 60) 0x20100804020100),(Nat.lor (Nat.shiftLeft 0x40201008 60) 0x40201008040201),(Nat.lor (Nat.shiftLeft 0x1d 60) 0x6d859240f2890c0),0x1c5d544c2c6144,0xb⟩ else if m == 1039404925 then ⟨0xa,0x3ff,(Nat.lor (Nat.shiftLeft 0x8020080200 60) 0x802008020080200),(Nat.lor (Nat.shiftLeft 0x40100401 60) 0x4010040100401),0x75b6985922890c0,0x7175542c8185102,0xa⟩ else if m == 1039654781 then ⟨0xc,0xfff,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800800800 60) 0x800800800800800) 60) 0x800800800800800),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1001001 60) 0x1001001001001) 60) 0x1001001001001),(Nat.lor (Nat.shiftLeft 0x1d6da 60) 0x6164903ce2890c0),(Nat.lor (Nat.shiftLeft 0x717 60) 0x55444c2c8185102),0xd⟩ else if m == 41876090919 then ⟨0x6,0x3f,0x820820820,0x41041041,0x81f78e040,0x8d134c142,0x6⟩ else if m == 41886314535 then ⟨0x9,0x1ff,(Nat.lor (Nat.shiftLeft 0x4 60) 0x20100804020100),0x40201008040201,0x207de48e040,0x235d44d134c142,0x7⟩ else if m == 42540625959 then ⟨0x9,0x1ff,(Nat.lor (Nat.shiftLeft 0x4020100804 60) 0x20100804020100),(Nat.lor (Nat.shiftLeft 0x40201008 60) 0x40201008040201),(Nat.lor (Nat.shiftLeft 0x20 60) 0x7de75a65848e040),0x235d44d134c142,0xb⟩ else if m == 48330365805 then ⟨0xb,0x7ff,(Nat.lor (Nat.shiftLeft 0x4008010020 60) 0x40080100200400),(Nat.lor (Nat.shiftLeft 0x10020040 60) 0x80100200400801),0x2181e48f3890c0,(Nat.lor (Nat.shiftLeft 0x23 60) 0x5d551130b206142),0x9⟩ else if m == 50478382063 then ⟨0xe,0x3fff,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200080020 60) 0x8002000800200) 60) 0x80020008002000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100040 60) 0x10004001000400) 60) 0x100040010004001),(Nat.lor (Nat.shiftLeft 0x21 60) 0x81f7923ce243040),(Nat.lor (Nat.shiftLeft 0x8d7554 60) 0x4d134c2c81c6142),0xb⟩ else if m == 54774205683 then ⟨0x9,0x1ff,(Nat.lor (Nat.shiftLeft 0x4 60) 0x20100804020100),0x40201008040201,0x1f79648a040,0x238974cb1c6144,0x7⟩ else if m == 57811619893 then ⟨0xa,0x3ff,(Nat.lor (Nat.shiftLeft 0x8020080200 60) 0x802008020080200),(Nat.lor (Nat.shiftLeft 0x40100401 60) 0x4010040100401),0x81e75a616490380,0x8e2717511305102,0xa⟩ else if m == 66521915200 then ⟨0x8,0xff,(Nat.lor (Nat.shiftLeft 0x808080808 60) 0x80808080808080),(Nat.lor (Nat.shiftLeft 0x10101010 60) 0x101010101010101),(Nat.lor (Nat.shiftLeft 0x860 60) 0x79d6da6103ce289),0x8e271130b206,0xc⟩ else if m == 66588500030 then ⟨0xb,0x7ff,(Nat.lor (Nat.shiftLeft 0x4008010020 60) 0x40080100200400),(Nat.lor (Nat.shiftLeft 0x10020040 60) 0x80100200400801),0x2181f5903ce0c1,(Nat.lor (Nat.shiftLeft 0x23 60) 0x8975544d1345102),0x9⟩ else if m == 68719476735 then ⟨0x11,0x1ffff,(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400020 60) 0x1000080004000) 60) 0x200010000800040) 60) 0x2000100008000) 60) 0x400020001000080) 60) 0x4000200010000),(Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40 60) 0x2000100008000) 60) 0x400020001000080) 60) 0x4000200010000) 60) 0x800040002000100) 60) 0x8000400020001),(Nat.lor (Nat.shiftLeft 0x2181f79d6da658 60) 0x59240f38a243040),(Nat.lor (Nat.shiftLeft 0x2389c5d5513 60) 0x44d30b207185102),0x13⟩ else ⟨0,0,0,0,0,0,0⟩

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

structure Fall where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
def falls (m t : Nat) (ws : List W) (v : Fall) : Bool :=
  (m.testBit v.a && m.testBit v.b && m.testBit v.c && m.testBit v.d) &&
  (t.testBit v.a && !t.testBit v.b && t.testBit v.c && !t.testBit v.d) &&
  ws.all (fun w => !(w.tt.testBit v.a && !w.tt.testBit v.b) &&
    !(w.tt.testBit v.b && !w.tt.testBit v.c) && !(w.tt.testBit v.c && !w.tt.testBit v.d))
def backwards (ws : List W) : Nat :=
  ws.foldr (fun w n => (w.hi &&& w.s1) ||| n) 0
def inspect (m t pairs : Nat) (ws : List W) : Bool :=
  st (pairs ^^^ ncuts false ws) fun f =>
  if f == 0 then false else
  let c := atlas m
  let rows := (c.high &&& (f ||| ((f &&& (c.high-c.col)) + (c.high-c.col)))) >>> (c.width-1)
  let cols := rowCol c f
  st ((pairs ^^^ backwards ws) &&& (rows*c.low) &&& (cols*c.col)) fun middle =>
  if middle == 0 then false else
  let i := middle.log2 / c.width
  let j := middle.log2 % c.width
  falls m t ws ⟨cellAt c.rowLut ((f &&& (c.col <<< j)).log2 / c.width),
    cellAt c.colLut j,cellAt c.rowLut i,cellAt c.colLut (((f >>> (i*c.width)) &&& c.low).log2)⟩
def boundary (m t nu k pairs : Nat) (ws : List W) : Bool :=
  nu == 1 && 6 ≤ k && ((atlas m).width != 0) && inspect m t pairs ws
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
              if (ReadOnce605.block cell target (k2 + 3) ws || ReadOnce605.boundary cell target nu (k2 + 3) m60 ws) then false else Bool.rec (motive := fun _ => Bool)
                (stepF cell target m60 guard (Nat.succ (Nat.succ k2)) (ih nu) (ih (Nat.sub nu 1)) ls pz ws)
                (stepF0 cell target m60 guard (Nat.succ (Nat.succ k2)) (ih 0) ls pz ws)
                (Nat.beq nu 0))
            k1)
        k)

theorem quad_step (cell target ngoal m60 guard k nu ls pz : Nat) (ws : List W) :
  noptF cell target ngoal m60 guard (k + 3) nu ls pz ws =
    (if (ReadOnce605.block cell target (k + 3) ws || ReadOnce605.boundary cell target nu (k + 3) m60 ws) then false else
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
  by_cases hcut : (ReadOnce605.block cell target (k + 3) s.ws || ReadOnce605.boundary cell target nu (k + 3) m60 s.ws) = true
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

namespace Chain
def ordered (i j w : Nat) : Prop := ¬ (w.testBit i = true ∧ w.testBit j = false)
private theorem ordered_gate {M i j a b z : Nat} (ha : ordered i j a) (hb : ordered i j b)
    (hz : z ∈ bopM M a b) : ordered i j z := by
  intro h
  exact (bopM_mon M i j a b z hz h).elim ha hb
private theorem extend {P : Nat → Prop} {av : Finset Nat} {z : Nat}
    (ha : ∀ w ∈ av, P w) (hz : P z) : ∀ w ∈ insert z av, P w := by
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact hz
  · exact ha w hw
private theorem no_not {M target i j : Nat} (fall : ¬ ordered i j target)
    (k : Nat) (av : Finset Nat) (bank : ∀ w ∈ av, ordered i j w) :
    ¬ build (bopM M) (uopM M) target k 0 av := by
  induction k generalizing av with
  | zero => intro h; exact fall (bank _ h)
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,_⟩
    · exact ih _ bank skip
    · exact ih _ (extend bank (ordered_gate (bank _ ha) (bank _ hb) hz)) tail
    · omega
private theorem flipped {M i j r s a z : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (h₁ : ordered i j a) (h₂ : ordered j r a) (h₃ : ordered r s a)
    (hz : z ∈ uopM M a) : ordered i j z ∨ ordered r s z := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  unfold ordered at *
  simp only [Nat.testBit_xor, mi, mj, mr, ms]
  cases e₁ : a.testBit i <;> cases e₂ : a.testBit j <;> cases e₃ : a.testBit r <;> cases e₄ : a.testBit s <;> simp_all
theorem two_falls_exclude_one_not {M target i j r s : Nat}
    (mi : M.testBit i = true) (mj : M.testBit j = true)
    (mr : M.testBit r = true) (ms : M.testBit s = true)
    (fa : ¬ ordered i j target) (fb : ¬ ordered r s target)
    (k : Nat) (av : Finset Nat)
    (bank : ∀ w ∈ av, ordered i j w ∧ ordered j r w ∧ ordered r s w) :
    ¬ build (bopM M) (uopM M) target k 1 av := by
  induction k generalizing av with
  | zero => intro h; exact fa (bank _ h).1
  | succ k ih =>
    intro h
    rcases h with skip | ⟨a,ha,b,hb,_,z,hz,tail⟩ | ⟨nu,he,a,ha,z,hz,tail⟩
    · exact ih _ bank skip
    · obtain ⟨a1,a2,a3⟩ := bank _ ha
      obtain ⟨b1,b2,b3⟩ := bank _ hb
      exact ih _ (extend bank ⟨ordered_gate a1 b1 hz,ordered_gate a2 b2 hz,ordered_gate a3 b3 hz⟩) tail
    · have hzero : nu = 0 := by omega
      subst nu
      obtain ⟨h₁,h₂,h₃⟩ := bank _ ha
      rcases flipped mi mj mr ms h₁ h₂ h₃ hz with h | h
      · exact no_not fa _ _ (extend (fun w hw => (bank w hw).1) h) tail
      · exact no_not fb _ _ (extend (fun w hw => (bank w hw).2.2) h) tail

end Chain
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

theorem falls_sound {M t : Nat} {ws : List W} {ls : Nat} {zs : List Nat} {v : Fall}
    (h : falls M t ws v = true)
    (tr : livePor (bopM M) (uopM M) t 1 ls zs (ws.map W.tt).toFinset) : False := by
  simp only [falls,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,md⟩,⟨⟨⟨ta,tb⟩,tc⟩,td⟩⟩,hw⟩ := h
  apply Chain.two_falls_exclude_one_not ma mb mc md (fun h => h ⟨ta,tb⟩) (fun h => h ⟨tc,td⟩)
    zs.length (ws.map W.tt).toFinset _ (liveTrace_to_build (livePor_to_trace tr))
  intro w mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have hh := hw a ha
  unfold Chain.ordered
  rcases hh with ⟨⟨h1,h2⟩,h3⟩
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h1
  constructor
  · rintro ⟨x,y⟩; simp [x,y] at h2
  · rintro ⟨x,y⟩; simp [x,y] at h3
theorem boundary_sound {M t nu k pairs ls : Nat} {ws : List W} {zs : List Nat}
    (tr : livePor (bopM M) (uopM M) t nu ls zs (ws.map W.tt).toFinset) :
    ¬ boundary M t nu k pairs ws = true := by
  intro h
  simp only [boundary,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hn,_⟩,_⟩,bad⟩ := h
  subst nu
  simp only [inspect,st_eq] at bad
  split at bad
  · contradiction
  split at bad
  · contradiction
  · exact falls_sound bad tr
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
        rw [quad_step]
        have both : (ReadOnce605.block M target (k+3) ws || ReadOnce605.boundary M target nu (k+3) (2^pairs.length-1) ws) ≠ true := by
          intro h; simp only [Bool.or_eq_true] at h; exact h.elim (ReadOnce605.block_sound hnd hle hpor) (ReadOnce605.boundary_sound hpor)
        rw [if_neg both]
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
def CELL_FULL : ℕ := 0xfffffffff
def TARGET_FULL : ℕ := 16899229195

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63,4032,258048,16515072,0x3f000000,0xfc0000000,0x41041041,0x82082082,0x104104104,0x208208208,0x410410410,0x820820820]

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
lemma hGOAL_eq : enc (allCells.map (fun p => (16899229195 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

end CircP
def pn0 : Nat := (Nat.lor (Nat.shiftLeft 0x700e01c0 60) 0x380700e01c03807)
def pn1 : Nat := (Nat.lor (Nat.shiftLeft 0x700e01c0 60) 0x380700e01ffc7f8)
def pn2 : Nat := (Nat.lor (Nat.shiftLeft 0x380700e01 60) 0xc0380700e01c038)
def pn3 : Nat := (Nat.lor (Nat.shiftLeft 0x380700e01 60) 0xc038f8ff1c1c038)
def pn4 : Nat := (Nat.lor (Nat.shiftLeft 0xc01803006 60) 0xc0180300600c0)
def pn5 : Nat := (Nat.lor (Nat.shiftLeft 0xc0181cff9 60) 0xff3f180300600c0)
def pn6 : Nat := (Nat.lor (Nat.shiftLeft 0x7ffffe0000 60) 0x0)
def pn7 : Nat := (Nat.lor (Nat.shiftLeft 0x700e01c038 60) 0x700e01c0380700)
def pn8 : Nat := (Nat.lor (Nat.shiftLeft 0xff1fe0000 60) 0x0)
def pn9 : Nat := (Nat.lor (Nat.shiftLeft 0xff1ffc038 60) 0x700e01c0380700)
def pn10 : Nat := (Nat.lor (Nat.shiftLeft 0xffe0000 60) 0x7ff)
def pn11 : Nat := (Nat.lor (Nat.shiftLeft 0x480901202 60) 0x404809012024048)
def pn12 : Nat := (Nat.lor (Nat.shiftLeft 0xf6e0000 60) 0x7b7)
def pn13 : Nat := (Nat.lor (Nat.shiftLeft 0x48f6e1202 60) 0x4048090120247b7)
def pn14 : Nat := (Nat.lor (Nat.shiftLeft 0x1112224448 60) 0x891122244488911)
def pn15 : Nat := (Nat.lor (Nat.shiftLeft 0x1112224448 60) 0x8eee22244488911)
def pn16 : Nat := (Nat.lor (Nat.shiftLeft 0x2004008010 60) 0x20040080100200)
def pn17 : Nat := (Nat.lor (Nat.shiftLeft 0x200400802f 60) 0xfa004017feffa00)
def pn18 : Nat := (Nat.lor (Nat.shiftLeft 0x7ff001ffc0 60) 0xffe00000000)
def pn19 : Nat := (Nat.lor (Nat.shiftLeft 0x20040080 60) 0x100200400801002)
def pn20 : Nat := (Nat.lor (Nat.shiftLeft 0x7fd001ff40 60) 0xffa00000000)
def pn21 : Nat := (Nat.lor (Nat.shiftLeft 0x7fd005ff40 60) 0x1002ffa00801002)
def pn22 : Nat := (Nat.lor (Nat.shiftLeft 0x4a49492925 60) 0x24a4949292524a4)
def pn23 : Nat := (Nat.lor (Nat.shiftLeft 0x7fffffffff 60) 0xfffffffffffffff)
def pn24 : Nat := (Nat.lor (Nat.shiftLeft 0x30303030 60) 0x303030303030303)
def pn25 : Nat := (Nat.lor (Nat.shiftLeft 0x30303030 60) 0x30303030303fcfc)
def pn26 : Nat := (Nat.lor (Nat.shiftLeft 0x41001001000 60) 0x41041000000001)
def pn27 : Nat := (Nat.lor (Nat.shiftLeft 0xc0c0c0c0 60) 0xc0c0c0c0c0c0c0c)
def pn28 : Nat := (Nat.lor (Nat.shiftLeft 0xc0c0c0c0 60) 0xc0c0c0cf3f30c0c)
def pn29 : Nat := (Nat.lor (Nat.shiftLeft 0x1001040040041 60) 0x1000000040)
def pn30 : Nat := (Nat.lor (Nat.shiftLeft 0x101010101 60) 0x10101010101010)
def pn31 : Nat := (Nat.lor (Nat.shiftLeft 0x101010101 60) 0xefefef10101010)
def pn32 : Nat := (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x40040000001000)
def pn33 : Nat := (Nat.lor (Nat.shiftLeft 0x606060606 60) 0x60606060606060)
def pn34 : Nat := (Nat.lor (Nat.shiftLeft 0x6060609f9 60) 0xf60606060606060)
def pn35 : Nat := (Nat.lor (Nat.shiftLeft 0x1000000000000 60) 0x1000040040000)
def pn36 : Nat := (Nat.lor (Nat.shiftLeft 0xffffff000 60) 0x0)
def pn37 : Nat := (Nat.lor (Nat.shiftLeft 0x808080808 60) 0x80808080808080)
def pn38 : Nat := (Nat.lor (Nat.shiftLeft 0x7f7f7f000 60) 0x0)
def pn39 : Nat := (Nat.lor (Nat.shiftLeft 0x7f7f7f808 60) 0x80808080808080)
def pn40 : Nat := (Nat.lor (Nat.shiftLeft 0x40000041 60) 0x1000000)
def pn41 : Nat := (Nat.lor (Nat.shiftLeft 0x141414141 60) 0x414141414141414)
def pn42 : Nat := (Nat.lor (Nat.shiftLeft 0x1414eb14e 60) 0xb141414141414eb)
def pn43 : Nat := (Nat.lor (Nat.shiftLeft 0x40000040000 60) 0x40000000000)
def pn44 : Nat := (Nat.lor (Nat.shiftLeft 0xff00000 60) 0xff00000000)
def pn45 : Nat := (Nat.lor (Nat.shiftLeft 0x292929292 60) 0x929292929292929)
def pn46 : Nat := (Nat.lor (Nat.shiftLeft 0xd600000 60) 0xd600000000)
def pn47 : Nat := (Nat.lor (Nat.shiftLeft 0x29d629292 60) 0x92929d629292929)
def pn48 : Nat := (Nat.lor (Nat.shiftLeft 0x1000000000001 60) 0x40001000000000)
def pn49 : Nat := (Nat.lor (Nat.shiftLeft 0xff0000000 60) 0xff0000ffff00)
def pn50 : Nat := (Nat.lor (Nat.shiftLeft 0x404040404 60) 0x40404040404040)
def pn51 : Nat := (Nat.lor (Nat.shiftLeft 0xbf0000000 60) 0xbf0000bfbf00)
def pn52 : Nat := (Nat.lor (Nat.shiftLeft 0xbf4040404 60) 0x40bf4040bfbf40)
def pn53 : Nat := (Nat.lor (Nat.shiftLeft 0x41001000040 60) 0x1000000040000)
def pn54 : Nat := (Nat.lor (Nat.shiftLeft 0x828282828 60) 0x282828282828282)
def pn55 : Nat := (Nat.lor (Nat.shiftLeft 0x8282827d8 60) 0x27d82827d828282)
def pn56 : Nat := (Nat.lor (Nat.shiftLeft 0x40001000 60) 0x0)
def pn57 : Nat := (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff)
def pn58 : Nat := (Nat.lor (Nat.shiftLeft 0x20820820820820 60) 0x820820820820820)
def pn59 : Nat := (Nat.lor (Nat.shiftLeft 0x259649248e3924 60) 0x9249248618a1861)
def pn60 : Nat := (Nat.lor (Nat.shiftLeft 0x228a18e18628a2 60) 0x861861821820820)
def pn61 : Nat := (Nat.lor (Nat.shiftLeft 0x238a18a1862861 60) 0x862861860860820)
def pn62 : Nat := (Nat.lor (Nat.shiftLeft 0x228a18a2862861 60) 0x8a18a1820821820)
def pn63 : Nat := (Nat.lor (Nat.shiftLeft 0x238a28e18a28a2 60) 0x861862820820860)
def pn64 : Nat := (Nat.lor (Nat.shiftLeft 0x228e28a2863861 60) 0x8a28a2820820821)
def pn65 : Nat := (Nat.lor (Nat.shiftLeft 0x228a18a1862861 60) 0x861861820820820)
def pn66 : Nat := (Nat.lor (Nat.shiftLeft 0x228e28a28618e2 60) 0x862861821860820)
def pn67 : Nat := (Nat.lor (Nat.shiftLeft 0x238e28628618a1 60) 0x8638618608a0820)
def pn68 : Nat := (Nat.lor (Nat.shiftLeft 0x228e28638618a1 60) 0x8a28a1820861820)
def pn69 : Nat := (Nat.lor (Nat.shiftLeft 0x238e38a28a18e2 60) 0x862862820860860)
def pn70 : Nat := (Nat.lor (Nat.shiftLeft 0x229238638628a1 60) 0x8a38a2820860821)
def pn71 : Nat := (Nat.lor (Nat.shiftLeft 0x228e28628618a1 60) 0x862861820860820)
def pn72 : Nat := (Nat.lor (Nat.shiftLeft 0x238a18a18618a3 60) 0x8a1862821820820)
def pn73 : Nat := (Nat.lor (Nat.shiftLeft 0x248a1861861862 60) 0x8a2862860860820)
def pn74 : Nat := (Nat.lor (Nat.shiftLeft 0x238a1862861862 60) 0x8e18a2820821820)
def pn75 : Nat := (Nat.lor (Nat.shiftLeft 0x248a28a18a18a3 60) 0x8a1863820820860)
def pn76 : Nat := (Nat.lor (Nat.shiftLeft 0x238e2862862862 60) 0x8e28a3820820821)
def pn77 : Nat := (Nat.lor (Nat.shiftLeft 0x238a1861861862 60) 0x8a1862820820820)
def pn78 : Nat := (Nat.lor (Nat.shiftLeft 0x228e18a18a18a2 60) 0x8618a1821820820)
def pn79 : Nat := (Nat.lor (Nat.shiftLeft 0x238e18618a1861 60) 0x8628a1860860820)
def pn80 : Nat := (Nat.lor (Nat.shiftLeft 0x228e18628a1861 60) 0x8a18e1820821820)
def pn81 : Nat := (Nat.lor (Nat.shiftLeft 0x238e28a18e18a2 60) 0x8618a2820820860)
def pn82 : Nat := (Nat.lor (Nat.shiftLeft 0x229228628a2861 60) 0x8a28e2820820821)
def pn83 : Nat := (Nat.lor (Nat.shiftLeft 0x228e18618a1861 60) 0x8618a1820820820)
def pn84 : Nat := (Nat.lor (Nat.shiftLeft 0x228a18a18618a2 60) 0x861861821820820)
def pn85 : Nat := (Nat.lor (Nat.shiftLeft 0x238a1861861861 60) 0x862861860860820)
def pn86 : Nat := (Nat.lor (Nat.shiftLeft 0x228a1862861861 60) 0x8a18a1820821820)
def pn87 : Nat := (Nat.lor (Nat.shiftLeft 0x238a28a18a18a2 60) 0x861862820820860)
def pn88 : Nat := (Nat.lor (Nat.shiftLeft 0x228e2862862861 60) 0x8a28a2820820821)
def pn89 : Nat := (Nat.lor (Nat.shiftLeft 0x228a1861861861 60) 0x861861820820820)
def pn90 : Nat := (Nat.lor (Nat.shiftLeft 0xc0603018 60) 0xc06030180c0603)
def pn91 : Nat := (Nat.lor (Nat.shiftLeft 0xc0603018 60) 0xc060301ff3f9fc)
def pn92 : Nat := (Nat.lor (Nat.shiftLeft 0x70381c0e0 60) 0x70381c0e070381c)
def pn93 : Nat := (Nat.lor (Nat.shiftLeft 0x70381c0e0 60) 0x7039e3f1870381c)
def pn94 : Nat := (Nat.lor (Nat.shiftLeft 0x381c0e0703 60) 0x81c0e070381c0e0)
def pn95 : Nat := (Nat.lor (Nat.shiftLeft 0x381c0e0704 60) 0x7e3ee070381c0e0)
def pn96 : Nat := (Nat.lor (Nat.shiftLeft 0x7ffffffff8 60) 0x0)
def pn97 : Nat := (Nat.lor (Nat.shiftLeft 0x4020100804 60) 0x20100804020100)
def pn98 : Nat := (Nat.lor (Nat.shiftLeft 0x3fdfeff7f8 60) 0x0)
def pn99 : Nat := (Nat.lor (Nat.shiftLeft 0x3fdfeff7fc 60) 0x20100804020100)
def pn100 : Nat := (Nat.lor (Nat.shiftLeft 0x100804020 60) 0x100804020100804)
def pn101 : Nat := (Nat.lor (Nat.shiftLeft 0x100804fd8 60) 0x13f6040201009fb)
def pn102 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff000 60) 0x3fe00)
def pn103 : Nat := (Nat.lor (Nat.shiftLeft 0xa05028140 60) 0xa05028140a05028)
def pn104 : Nat := (Nat.lor (Nat.shiftLeft 0x1d7000 60) 0x3ae00)
def pn105 : Nat := (Nat.lor (Nat.shiftLeft 0xa051d7140 60) 0xa05028140a3ae28)
def pn106 : Nat := (Nat.lor (Nat.shiftLeft 0x3fe00000 60) 0x0)
def pn107 : Nat := (Nat.lor (Nat.shiftLeft 0x144a251289 60) 0x44a25128944a251)
def pn108 : Nat := (Nat.lor (Nat.shiftLeft 0x35c00000 60) 0x0)
def pn109 : Nat := (Nat.lor (Nat.shiftLeft 0x1475c51289 60) 0x44a25128944a251)
def pn110 : Nat := (Nat.lor (Nat.shiftLeft 0x7fc0000000 60) 0xffffc0000)
def pn111 : Nat := (Nat.lor (Nat.shiftLeft 0x2010080402 60) 0x10080402010080)
def pn112 : Nat := (Nat.lor (Nat.shiftLeft 0x5fc0000000 60) 0xbfdfc0000)
def pn113 : Nat := (Nat.lor (Nat.shiftLeft 0x5fd0080402 60) 0x10080bfdfd0080)
def pn114 : Nat := (Nat.lor (Nat.shiftLeft 0x40a0502814 60) 0xa05028140a0502)
def pn115 : Nat := (Nat.lor (Nat.shiftLeft 0x40a0502813 60) 0xf604fd8140a0502)
def pn116 : Nat := (Nat.lor (Nat.shiftLeft 0x30303030 60) 0x303030303fcfcfc)
def pn117 : Nat := (Nat.lor (Nat.shiftLeft 0xc0c0c0c0 60) 0xc0cf3f3f30c0c0c)
def pn118 : Nat := (Nat.lor (Nat.shiftLeft 0x707070707 60) 0x70707070707070)
def pn119 : Nat := (Nat.lor (Nat.shiftLeft 0x707070708 60) 0xf8f707070707070)
def pn120 : Nat := (Nat.lor (Nat.shiftLeft 0xffffffff0 60) 0x0)
def pn121 : Nat := (Nat.lor (Nat.shiftLeft 0x7f7f7f7f0 60) 0x0)
def pn122 : Nat := (Nat.lor (Nat.shiftLeft 0x7f7f7f7f8 60) 0x80808080808080)
def pn123 : Nat := (Nat.lor (Nat.shiftLeft 0x40404040 60) 0x404040404040404)
def pn124 : Nat := (Nat.lor (Nat.shiftLeft 0x40404fb0 60) 0x4fb0404040404fb)
def pn125 : Nat := (Nat.lor (Nat.shiftLeft 0x181818181 60) 0x818181818181818)
def pn126 : Nat := (Nat.lor (Nat.shiftLeft 0x1818e7181 60) 0x81818181818e718)
def pn127 : Nat := (Nat.lor (Nat.shiftLeft 0xff00000 60) 0xff000000)
def pn128 : Nat := (Nat.lor (Nat.shiftLeft 0x212121212 60) 0x121212121212121)
def pn129 : Nat := (Nat.lor (Nat.shiftLeft 0xde00000 60) 0xde000000)
def pn130 : Nat := (Nat.lor (Nat.shiftLeft 0x21de21212 60) 0x1212121de212121)
def pn131 : Nat := (Nat.lor (Nat.shiftLeft 0xff0000000 60) 0xff00ff0000)
def pn132 : Nat := (Nat.lor (Nat.shiftLeft 0xbf0000000 60) 0xbf00bf0000)
def pn133 : Nat := (Nat.lor (Nat.shiftLeft 0xbf4040404 60) 0x4040bf40bf4040)
def pn134 : Nat := (Nat.lor (Nat.shiftLeft 0x828282827 60) 0xd827d8282828282)
def pn135 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0e07038 60) 0x1c0e070381c0e07)
def pn136 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0e07038 60) 0x1c0e070381ff1f8)
def pn137 : Nat := (Nat.lor (Nat.shiftLeft 0x6030180c0 60) 0x6030180c0603018)
def pn138 : Nat := (Nat.lor (Nat.shiftLeft 0x6030180c0 60) 0x6031e7f3f9c3018)
def pn139 : Nat := (Nat.lor (Nat.shiftLeft 0x241209048 60) 0x241209048241209)
def pn140 : Nat := (Nat.lor (Nat.shiftLeft 0x241209fb0 60) 0x27ec09048241209)
def pn141 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff000 60) 0x0)
def pn142 : Nat := (Nat.lor (Nat.shiftLeft 0xc86432190 60) 0xc86432190c86432)
def pn143 : Nat := (Nat.lor (Nat.shiftLeft 0x1cd000 60) 0x0)
def pn144 : Nat := (Nat.lor (Nat.shiftLeft 0xc865cd190 60) 0xc86432190c86432)
def pn145 : Nat := (Nat.lor (Nat.shiftLeft 0x3fe00000 60) 0x7fc0000)
def pn146 : Nat := (Nat.lor (Nat.shiftLeft 0x1108844221 60) 0x108844221108844)
def pn147 : Nat := (Nat.lor (Nat.shiftLeft 0x37600000 60) 0x6ec0000)
def pn148 : Nat := (Nat.lor (Nat.shiftLeft 0x1137644221 60) 0x108844226ec8844)
def pn149 : Nat := (Nat.lor (Nat.shiftLeft 0x7fc0000000 60) 0xff80001ff)
def pn150 : Nat := (Nat.lor (Nat.shiftLeft 0x5fc0000000 60) 0xbf800017f)
def pn151 : Nat := (Nat.lor (Nat.shiftLeft 0x5fd0080402 60) 0x10080bfa01017f)
def pn152 : Nat := (Nat.lor (Nat.shiftLeft 0x4020100803 60) 0xfe00ff80401ff00)
def pn153 : Nat := (Nat.lor (Nat.shiftLeft 0xc0603018 60) 0xc06030180ff9fc)
def pn154 : Nat := (Nat.lor (Nat.shiftLeft 0x30180c060 60) 0x30180c06030180c)
def pn155 : Nat := (Nat.lor (Nat.shiftLeft 0x30180c060 60) 0x30180cf9fcc180c)
def pn156 : Nat := (Nat.lor (Nat.shiftLeft 0xc06030180 60) 0xc06030180c06030)
def pn157 : Nat := (Nat.lor (Nat.shiftLeft 0xc06030180 60) 0xc39fcf180c06030)
def pn158 : Nat := (Nat.lor (Nat.shiftLeft 0x30180c0603 60) 0x180c06030180c0)
def pn159 : Nat := (Nat.lor (Nat.shiftLeft 0x30180c09fc 60) 0xfd80c06030180c0)
def pn160 : Nat := (Nat.lor (Nat.shiftLeft 0x7ffffff000 60) 0x0)
def pn161 : Nat := (Nat.lor (Nat.shiftLeft 0x3fdfeff000 60) 0x0)
def pn162 : Nat := (Nat.lor (Nat.shiftLeft 0x3fdfeff804 60) 0x20100804020100)
def pn163 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff007 60) 0xfc00000000001ff)
def pn164 : Nat := (Nat.lor (Nat.shiftLeft 0x5028140a0 60) 0x5028140a0502814)
def pn165 : Nat := (Nat.lor (Nat.shiftLeft 0x1eb007 60) 0xac00000000001eb)
def pn166 : Nat := (Nat.lor (Nat.shiftLeft 0x5029eb0a7 60) 0xac28140a05029eb)
def pn167 : Nat := (Nat.lor (Nat.shiftLeft 0x3fe00000 60) 0x1ff007fffe00)
def pn168 : Nat := (Nat.lor (Nat.shiftLeft 0x1008040201 60) 0x8040201008040)
def pn169 : Nat := (Nat.lor (Nat.shiftLeft 0x37e00000 60) 0x1bf006ff7e00)
def pn170 : Nat := (Nat.lor (Nat.shiftLeft 0x1037e40201 60) 0x81bf206ff7e40)
def pn171 : Nat := (Nat.lor (Nat.shiftLeft 0x406030180c 60) 0x6030180c060301)
def pn172 : Nat := (Nat.lor (Nat.shiftLeft 0x40603017f4 60) 0x5fd017f4060301)
def pn173 : Nat := (Nat.lor (Nat.shiftLeft 0x7fc0000000 60) 0x0)
def pn174 : Nat := (Nat.lor (Nat.shiftLeft 0x2a954aa552 60) 0xa954aa552a954aa)
def pn175 : Nat := (Nat.lor (Nat.shiftLeft 0x5540000000 60) 0x0)
def pn176 : Nat := (Nat.lor (Nat.shiftLeft 0x55554aa552 60) 0xa954aa552a954aa)
def pn177 : Nat := (Nat.lor (Nat.shiftLeft 0x820 60) 0x820820820820820)
def pn178 : Nat := (Nat.lor (Nat.shiftLeft 0x925 60) 0x8a5965924922820)
def pn179 : Nat := (Nat.lor (Nat.shiftLeft 0xe070381c0 60) 0xe070381c0e07038)
def pn180 : Nat := (Nat.lor (Nat.shiftLeft 0xe070381c0 60) 0xe07038e3f1c7038)
def pn181 : Nat := (Nat.lor (Nat.shiftLeft 0x30180c0604 60) 0xfe7f3f6030180c0)
def pn182 : Nat := (Nat.lor (Nat.shiftLeft 0x1209048241 60) 0x209048241209048)
def pn183 : Nat := (Nat.lor (Nat.shiftLeft 0x1209048db9 60) 0x2090482412091b7)
def pn184 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff000 60) 0x1ff000000000)
def pn185 : Nat := (Nat.lor (Nat.shiftLeft 0x442211088 60) 0x442211088442211)
def pn186 : Nat := (Nat.lor (Nat.shiftLeft 0x1ee000 60) 0x1ee000000000)
def pn187 : Nat := (Nat.lor (Nat.shiftLeft 0x4423ee088 60) 0x4423ee088442211)
def pn188 : Nat := (Nat.lor (Nat.shiftLeft 0x3fe00000 60) 0x3fe00007fffe00)
def pn189 : Nat := (Nat.lor (Nat.shiftLeft 0x40a0502813 60) 0xf605027ec0a0502)
def pn190 : Nat := (Nat.lor (Nat.shiftLeft 0x29148a4522 60) 0x9148a45229148a4)
def pn191 : Nat := (Nat.lor (Nat.shiftLeft 0x56c0000000 60) 0x0)
def pn192 : Nat := (Nat.lor (Nat.shiftLeft 0x56d48a4522 60) 0x9148a45229148a4)
def pn193 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0701c07 60) 0x1c0701c0701c07)
def pn194 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0701c07 60) 0x1c0701c07fe3f8)
def pn195 : Nat := (Nat.lor (Nat.shiftLeft 0xe0380e038 60) 0xe0380e0380e038)
def pn196 : Nat := (Nat.lor (Nat.shiftLeft 0xe0380e038 60) 0xe038f1fc70e038)
def pn197 : Nat := (Nat.lor (Nat.shiftLeft 0x701c0701c0 60) 0x701c0701c0701c0)
def pn198 : Nat := (Nat.lor (Nat.shiftLeft 0x701c0701c0 60) 0x8fe3f701c0701c0)
def pn199 : Nat := (Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0x0)
def pn200 : Nat := (Nat.lor (Nat.shiftLeft 0x8020080200 60) 0x802008020080200)
def pn201 : Nat := (Nat.lor (Nat.shiftLeft 0x7fdff7fdff 60) 0x0)
def pn202 : Nat := (Nat.lor (Nat.shiftLeft 0x7fdff7fdff 60) 0x802008020080200)
def pn203 : Nat := (Nat.lor (Nat.shiftLeft 0x200802008 60) 0x20080200802008)
def pn204 : Nat := (Nat.lor (Nat.shiftLeft 0x2008023f7 60) 0x23f702008023f7)
def pn205 : Nat := (Nat.lor (Nat.shiftLeft 0x1445114451 60) 0x144511445114451)
def pn206 : Nat := (Nat.lor (Nat.shiftLeft 0x14451eb851 60) 0x144511445114451)
def pn207 : Nat := (Nat.lor (Nat.shiftLeft 0x3ff00000 60) 0x3ffffc00)
def pn208 : Nat := (Nat.lor (Nat.shiftLeft 0x2008020080 60) 0x200802008020080)
def pn209 : Nat := (Nat.lor (Nat.shiftLeft 0x37f00000 60) 0x37fdfc00)
def pn210 : Nat := (Nat.lor (Nat.shiftLeft 0x2037f20080 60) 0x200802037fdfc80)
def pn211 : Nat := (Nat.lor (Nat.shiftLeft 0x80a0280a02 60) 0x80a0280a0280a02)
def pn212 : Nat := (Nat.lor (Nat.shiftLeft 0x80a0280a02 60) 0x7f6027f60280a02)
def pn213 : Nat := (Nat.lor (Nat.shiftLeft 0xffc0000000 60) 0x0)
def pn214 : Nat := (Nat.lor (Nat.shiftLeft 0x4912449124 60) 0x491244912449124)
def pn215 : Nat := (Nat.lor (Nat.shiftLeft 0xb6c0000000 60) 0x0)
def pn216 : Nat := (Nat.lor (Nat.shiftLeft 0xb6d2449124 60) 0x491244912449124)
def pn217 : Nat := (Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0xfffffffffffffff)
def pn218 : Nat := (Nat.lor (Nat.shiftLeft 0x201008040 60) 0x201008040201008)
def pn219 : Nat := (Nat.lor (Nat.shiftLeft 0x201008fb8 60) 0x23ee080402011f7)
def pn220 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff000 60) 0x7fc0000)
def pn221 : Nat := (Nat.lor (Nat.shiftLeft 0x844221108 60) 0x844221108844221)
def pn222 : Nat := (Nat.lor (Nat.shiftLeft 0x1de000 60) 0x7780000)
def pn223 : Nat := (Nat.lor (Nat.shiftLeft 0x8443de108 60) 0x84422110f784221)
def pn224 : Nat := (Nat.lor (Nat.shiftLeft 0x3fe00000 60) 0xff803fe00)
def pn225 : Nat := (Nat.lor (Nat.shiftLeft 0x37e00000 60) 0xdf8037e00)
def pn226 : Nat := (Nat.lor (Nat.shiftLeft 0x1037e40201 60) 0x8040df9037e40)
def pn227 : Nat := (Nat.lor (Nat.shiftLeft 0x25128944a2 60) 0x5128944a2512894)
def pn228 : Nat := (Nat.lor (Nat.shiftLeft 0x5ac0000000 60) 0x0)
def pn229 : Nat := (Nat.lor (Nat.shiftLeft 0x5ad28944a2 60) 0x5128944a2512894)
def pn230 : Nat := (Nat.lor (Nat.shiftLeft 0x70381c0e0 60) 0x70381c0e78c381c)
def pn231 : Nat := (Nat.lor (Nat.shiftLeft 0x381c0e0703 60) 0x81c0e08fb81c0e0)
def pn232 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff000 60) 0x1ffff80001ff)
def pn233 : Nat := (Nat.lor (Nat.shiftLeft 0x1fb000 60) 0x1fbfd80001fb)
def pn234 : Nat := (Nat.lor (Nat.shiftLeft 0x1009fb020 60) 0x1009fbfd81009fb)
def pn235 : Nat := (Nat.lor (Nat.shiftLeft 0x3fe00000 60) 0x3fe0000003fe00)
def pn236 : Nat := (Nat.lor (Nat.shiftLeft 0x3ae00000 60) 0x3ae0000003ae00)
def pn237 : Nat := (Nat.lor (Nat.shiftLeft 0xa3ae28140 60) 0xa3ae28140a3ae28)
def pn238 : Nat := (Nat.lor (Nat.shiftLeft 0x7fc0000007 60) 0xfc0000007fc0000)
def pn239 : Nat := (Nat.lor (Nat.shiftLeft 0x1048241209 60) 0x48241209048241)
def pn240 : Nat := (Nat.lor (Nat.shiftLeft 0x6f80000006 60) 0xf80000006f80000)
def pn241 : Nat := (Nat.lor (Nat.shiftLeft 0x6f8824120e 60) 0xf8824120ef88241)
def pn242 : Nat := (Nat.lor (Nat.shiftLeft 0x64b2592c96 60) 0x4b2592c964b2592)
def pn243 : Nat := (Nat.lor (Nat.shiftLeft 0x64b259236e 60) 0x4b2592c964b2592)
def pn244 : Nat := (Nat.lor (Nat.shiftLeft 0x300600c0 60) 0x180300600c01803)
def pn245 : Nat := (Nat.lor (Nat.shiftLeft 0x300600c0 60) 0x180300600ffe7fc)
def pn246 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0380700 60) 0xe01c0380700e01c)
def pn247 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0380700 60) 0xe01c039f8c0e01c)
def pn248 : Nat := (Nat.lor (Nat.shiftLeft 0x600c01803 60) 0x600c018030060)
def pn249 : Nat := (Nat.lor (Nat.shiftLeft 0x600c01803 60) 0x79ff3e18030060)
def pn250 : Nat := (Nat.lor (Nat.shiftLeft 0x380700e01c 60) 0x380700e01c0380)
def pn251 : Nat := (Nat.lor (Nat.shiftLeft 0x380700e023 60) 0xfb80700e01c0380)
def pn252 : Nat := (Nat.lor (Nat.shiftLeft 0x7fffffffc0 60) 0x0)
def pn253 : Nat := (Nat.lor (Nat.shiftLeft 0x4008010020 60) 0x40080100200400)
def pn254 : Nat := (Nat.lor (Nat.shiftLeft 0x3ff7feffc0 60) 0x0)
def pn255 : Nat := (Nat.lor (Nat.shiftLeft 0x3ff7feffe0 60) 0x40080100200400)
def pn256 : Nat := (Nat.lor (Nat.shiftLeft 0x240480901 60) 0x202404809012024)
def pn257 : Nat := (Nat.lor (Nat.shiftLeft 0x24049f6fe 60) 0xd824048090127db)
def pn258 : Nat := (Nat.lor (Nat.shiftLeft 0xffe0000 60) 0xffe00000000)
def pn259 : Nat := (Nat.lor (Nat.shiftLeft 0x891122244 60) 0x488911222444889)
def pn260 : Nat := (Nat.lor (Nat.shiftLeft 0xeec0000 60) 0xeec00000000)
def pn261 : Nat := (Nat.lor (Nat.shiftLeft 0x89eec2244 60) 0x4889eec22444889)
def pn262 : Nat := (Nat.lor (Nat.shiftLeft 0x7ff0000000 60) 0x7ff001fffff800)
def pn263 : Nat := (Nat.lor (Nat.shiftLeft 0x1002004008 60) 0x10020040080100)
def pn264 : Nat := (Nat.lor (Nat.shiftLeft 0x6ff0000000 60) 0x6ff001bff7f800)
def pn265 : Nat := (Nat.lor (Nat.shiftLeft 0x6ff2004008 60) 0x6ff201bff7f900)
def pn266 : Nat := (Nat.lor (Nat.shiftLeft 0x652ca594b2 60) 0x9652ca594b29652)
def pn267 : Nat := (Nat.lor (Nat.shiftLeft 0x1c0701c07 60) 0x1c0701c0701ff8)
def pn268 : Nat := (Nat.lor (Nat.shiftLeft 0x601806018 60) 0x60180601806018)
def pn269 : Nat := (Nat.lor (Nat.shiftLeft 0x601806018 60) 0x6018063e7f9c18)
def pn270 : Nat := (Nat.lor (Nat.shiftLeft 0x1806018060 60) 0x180601806018060)
def pn271 : Nat := (Nat.lor (Nat.shiftLeft 0x1806018060 60) 0x1839fe7c6018060)
def pn272 : Nat := (Nat.lor (Nat.shiftLeft 0x20080dff7f 60) 0xdfc802008020080)
def pn273 : Nat := (Nat.lor (Nat.shiftLeft 0xfffff00000 60) 0x0)
def pn274 : Nat := (Nat.lor (Nat.shiftLeft 0xc0300c0300 60) 0xc0300c0300c0300)
def pn275 : Nat := (Nat.lor (Nat.shiftLeft 0x3fcff00000 60) 0x0)
def pn276 : Nat := (Nat.lor (Nat.shiftLeft 0x3fcffc0300 60) 0xc0300c0300c0300)
def pn277 : Nat := (Nat.lor (Nat.shiftLeft 0x3ff00000 60) 0xffc00ffc00003ff)
def pn278 : Nat := (Nat.lor (Nat.shiftLeft 0x3f700000 60) 0xfdc00fdc00003f7)
def pn279 : Nat := (Nat.lor (Nat.shiftLeft 0x23f702008 60) 0xfdc08fdc08023f7)
def pn280 : Nat := (Nat.lor (Nat.shiftLeft 0xffc00003ff 60) 0xffc00)
def pn281 : Nat := (Nat.lor (Nat.shiftLeft 0x842108421 60) 0x84210842108421)
def pn282 : Nat := (Nat.lor (Nat.shiftLeft 0xf7800003de 60) 0xf7800)
def pn283 : Nat := (Nat.lor (Nat.shiftLeft 0xf7821087de 60) 0x842108421f7821)
def pn284 : Nat := (Nat.lor (Nat.shiftLeft 0x6098260982 60) 0x609826098260982)
def pn285 : Nat := (Nat.lor (Nat.shiftLeft 0x6098260982 60) 0x60a7d60a7d60982)
def pn286 : Nat := (Nat.lor (Nat.shiftLeft 0x9525495254 60) 0x952549525495254)
def pn287 : Nat := (Nat.lor (Nat.shiftLeft 0x952546ae54 60) 0x952549525495254)
def pn288 : Nat := (Nat.lor (Nat.shiftLeft 0x70707070 60) 0x707070707070707)
def pn289 : Nat := (Nat.lor (Nat.shiftLeft 0x70707070 60) 0x70707070707f8f8)
def pn290 : Nat := (Nat.lor (Nat.shiftLeft 0x181818181 60) 0x81818e7e7e71818)
def pn291 : Nat := (Nat.lor (Nat.shiftLeft 0x202020202 60) 0x20202020202020)
def pn292 : Nat := (Nat.lor (Nat.shiftLeft 0x202020dfd 60) 0xfdfdf2020202020)
def pn293 : Nat := (Nat.lor (Nat.shiftLeft 0xc0c0c0c0c 60) 0xc0c0c0c0c0c0c0)
def pn294 : Nat := (Nat.lor (Nat.shiftLeft 0x3f3f3f000 60) 0x0)
def pn295 : Nat := (Nat.lor (Nat.shiftLeft 0x3f3f3fc0c 60) 0xc0c0c0c0c0c0c0)
def pn296 : Nat := (Nat.lor (Nat.shiftLeft 0x90909090 60) 0x909090909090909)
def pn297 : Nat := (Nat.lor (Nat.shiftLeft 0x909f6090 60) 0x909f60909090909)
def pn298 : Nat := (Nat.lor (Nat.shiftLeft 0xff00000 60) 0xff000000ff0000)
def pn299 : Nat := (Nat.lor (Nat.shiftLeft 0x20202020 60) 0x202020202020202)
def pn300 : Nat := (Nat.lor (Nat.shiftLeft 0xfd00000 60) 0xfd000000fd0000)
def pn301 : Nat := (Nat.lor (Nat.shiftLeft 0x2fd02020 60) 0x2fd020202fd0202)
def pn302 : Nat := (Nat.lor (Nat.shiftLeft 0xff000000f 60) 0xf000000ff0000ff)
def pn303 : Nat := (Nat.lor (Nat.shiftLeft 0x606060606 60) 0x60609f60609f60)
def pn304 : Nat := (Nat.lor (Nat.shiftLeft 0x949494949 60) 0x494949494949494)
def pn305 : Nat := (Nat.lor (Nat.shiftLeft 0x9494946b9 60) 0x494949494949494)
def pn306 : Nat := (Nat.lor (Nat.shiftLeft 0x180300600 60) 0xc0180300600c018)
def pn307 : Nat := (Nat.lor (Nat.shiftLeft 0x180300600 60) 0xc7e7fcff9c0c018)
def pn308 : Nat := (Nat.lor (Nat.shiftLeft 0x1e03c0780f 60) 0x1e03c0780f01e0)
def pn309 : Nat := (Nat.lor (Nat.shiftLeft 0x1e03c07830 60) 0xf9e03c0780f01e0)
def pn310 : Nat := (Nat.lor (Nat.shiftLeft 0x600c018030 60) 0x600c0180300600)
def pn311 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff3fe7fc0 60) 0x0)
def pn312 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff3fe7ff0 60) 0x600c0180300600)
def pn313 : Nat := (Nat.lor (Nat.shiftLeft 0x280500a01 60) 0x40280500a014028)
def pn314 : Nat := (Nat.lor (Nat.shiftLeft 0x28051f5c1 60) 0x40280500a0147d7)
def pn315 : Nat := (Nat.lor (Nat.shiftLeft 0xffe0000 60) 0x1ffc00000)
def pn316 : Nat := (Nat.lor (Nat.shiftLeft 0x410821042 60) 0x84108210420841)
def pn317 : Nat := (Nat.lor (Nat.shiftLeft 0xf7c0000 60) 0x1ef800000)
def pn318 : Nat := (Nat.lor (Nat.shiftLeft 0x41f7c1042 60) 0x841083ef820841)
def pn319 : Nat := (Nat.lor (Nat.shiftLeft 0x7ff0000000 60) 0xffe003ff800)
def pn320 : Nat := (Nat.lor (Nat.shiftLeft 0x801002004 60) 0x8010020040080)
def pn321 : Nat := (Nat.lor (Nat.shiftLeft 0x77f0000000 60) 0xefe003bf800)
def pn322 : Nat := (Nat.lor (Nat.shiftLeft 0x77f1002004 60) 0x80efe203bf880)
def pn323 : Nat := (Nat.lor (Nat.shiftLeft 0x2024048090 60) 0x120240480901202)
def pn324 : Nat := (Nat.lor (Nat.shiftLeft 0x20240480af 60) 0xedfd40480901202)
def pn325 : Nat := (Nat.lor (Nat.shiftLeft 0x514a294528 60) 0xa514a294528a514)
def pn326 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7007007 60) 0x7007007007007) 60) 0x7007007007007)
def pn327 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7007007 60) 0x7007007007007) 60) 0x7007007ff8ff8)
def pn328 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40040001 60) 0x40000000001) 60) 0x40)
def pn329 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x38038038 60) 0x38038038038038) 60) 0x38038038038038)
def pn330 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x38038038 60) 0x38038038038038) 60) 0x38fc7fc7038038)
def pn331 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1040041000 60) 0x41001000000040) 60) 0x40000001000)
def pn332 : Nat := (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xfff000000000000)
def pn333 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c0 60) 0xc00c00c00c00c0) 60) 0xc00c00c00c00c0)
def pn334 : Nat := (Nat.lor (Nat.shiftLeft 0xf3ff3f 60) 0xf3f000000000000)
def pn335 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c0 60) 0xc00c00c0f3ff3f) 60) 0xf3f0c00c00c00c0)
def pn336 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1001000 60) 0x40000001000) 60) 0x1000000040000)
def pn337 : Nat := (Nat.lor (Nat.shiftLeft 0xffffff000000 60) 0x0)
def pn338 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700700700 60) 0x700700700700700) 60) 0x700700700700700)
def pn339 : Nat := (Nat.lor (Nat.shiftLeft 0x8ff8ff000000 60) 0x0)
def pn340 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700700700 60) 0x7008ff8ff700700) 60) 0x700700700700700)
def pn341 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000040 60) 0x40040000) 60) 0x40000001000000)
def pn342 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfff000000000000) 60) 0x0)
def pn343 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800800800 60) 0x800800800800800) 60) 0x800800800800800)
def pn344 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff7ff7ff 60) 0x7ff000000000000) 60) 0x0)
def pn345 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff7ff7ff 60) 0x7ff800800800800) 60) 0x800800800800800)
def pn346 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000001 60) 0x40001001000000) 60) 0x1000000000)
def pn347 : Nat := (Nat.lor (Nat.shiftLeft 0xfff000fff000000 60) 0xfff)
def pn348 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48048048 60) 0x48048048048048) 60) 0x48048048048048)
def pn349 : Nat := (Nat.lor (Nat.shiftLeft 0xfb7000fb7000000 60) 0xfb7)
def pn350 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x48048048 60) 0xfb7048fb7048048) 60) 0x48048048048fb7)
def pn351 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40001040 60) 0x1040000000000) 60) 0x0)
def pn352 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0x0) 60) 0xfff000000000000)
def pn353 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111111111 60) 0x111111111111111) 60) 0x111111111111111)
def pn354 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xeee 60) 0x0) 60) 0xeee000000000000)
def pn355 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x111111eee 60) 0x111111111111111) 60) 0xeee111111111111)
def pn356 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041041000 60) 0x40000000000) 60) 0x1040040000000)
def pn357 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xfff) 60) 0xffffff000)
def pn358 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200200200 60) 0x200200200200200) 60) 0x200200200200200)
def pn359 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdff000 60) 0xdff) 60) 0xdffdff000)
def pn360 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200dff200 60) 0x200200200200dff) 60) 0x200200dffdff200)
def pn361 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1040040 60) 0x41000040000000) 60) 0x40000000000000)
def pn362 : Nat := (Nat.lor (Nat.shiftLeft 0xfff000fff000 60) 0xfff000000000)
def pn363 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x802802802 60) 0x802802802802802) 60) 0x802802802802802)
def pn364 : Nat := (Nat.lor (Nat.shiftLeft 0x7fd0007fd000 60) 0x7fd000000000)
def pn365 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x802802802 60) 0x8027fd8027fd802) 60) 0x8027fd802802802)
def pn366 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x1000000000) 60) 0x0)
def pn367 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0) 60) 0x0)
def pn368 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4a44a44a4 60) 0x4a44a44a44a44a4) 60) 0x4a44a44a44a44a4)
def pn369 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb5b000000 60) 0x0) 60) 0x0)
def pn370 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xb5b4a44a4 60) 0x4a44a44a44a44a4) 60) 0x4a44a44a44a44a4)
def pn371 : Nat := (Nat.lor (Nat.shiftLeft 0x41041041 60) 0x1)
def pn372 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def pn373 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20820820820 60) 0x820820820820820) 60) 0x820820820820820)
def pn374 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24965965925 60) 0x9249648e28a28a2) 60) 0x8a28a1861861860)
def pn375 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22861861863 60) 0x8a1862862861861) 60) 0x820821820820820)
def pn376 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x218628618a2 60) 0x8618618a18a1861) 60) 0x860820821820820)
def pn377 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21862862862 60) 0x8618a1861862861) 60) 0x821820820860820)
def pn378 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x228a18a2862 60) 0x8a28628618618a1) 60) 0x820860820821820)
def pn379 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x218a18a1863 60) 0x8618a1861861862) 60) 0x820820820820860)
def pn380 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21861861862 60) 0x861861861861861) 60) 0x820820820820820)
def pn381 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3000c0 60) 0x3000c003000c00) 60) 0x3000c003000c003)
def pn382 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3000c0 60) 0x3000c003000c00) 60) 0x3000fffcfff3ffc)
def pn383 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c00f00 60) 0x3c00f003c00f003) 60) 0xc00f003c00f003c)
def pn384 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c00f00 60) 0x3c00f003c00f003) 60) 0xcff0c03c00f003c)
def pn385 : Nat := (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xf00000000000000)
def pn386 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c007001 60) 0xc007001c007001c) 60) 0x7001c007001c0)
def pn387 : Nat := (Nat.lor (Nat.shiftLeft 0xf8ffe3 60) 0xf00000000000000)
def pn388 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c007001 60) 0xc007001c0f8ffe3) 60) 0xf07001c007001c0)
def pn389 : Nat := (Nat.lor (Nat.shiftLeft 0x3fff000000 60) 0x0)
def pn390 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e007801e 60) 0x7801e007801e0) 60) 0x7801e007801e00)
def pn391 : Nat := (Nat.lor (Nat.shiftLeft 0x21ff000000 60) 0x0)
def pn392 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e007801e 60) 0x78021ff7801e0) 60) 0x7801e007801e00)
def pn393 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff 60) 0xfffffc000000000) 60) 0x0)
def pn394 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x200080020 60) 0x8002000800200) 60) 0x80020008002000)
def pn395 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff7ffdf 60) 0xff7ffc000000000) 60) 0x0)
def pn396 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff7ffdf 60) 0xff7ffe000800200) 60) 0x80020008002000)
def pn397 : Nat := (Nat.lor (Nat.shiftLeft 0xfffffff000000 60) 0x3fff)
def pn398 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4401100 60) 0x440110044011004) 60) 0x401100440110044)
def pn399 : Nat := (Nat.lor (Nat.shiftLeft 0xfeeffbb000000 60) 0x3fbb)
def pn400 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4401100 60) 0x44feeffbb011004) 60) 0x401100440113fbb)
def pn401 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xff0000000000000) 60) 0xfffc000)
def pn402 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2880a202 60) 0x880a202880a2028) 60) 0x80a202880a20288)
def pn403 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3d 60) 0x770000000000000) 60) 0xf5dc000)
def pn404 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2880a23d 60) 0x770a202880a2028) 60) 0x80a20288f5dc288)
def pn405 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffc0 60) 0x3ff) 60) 0xf00000000000000)
def pn406 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41110444 60) 0x111044411104441) 60) 0x110444111044411)
def pn407 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefb80 60) 0x3be) 60) 0xe00000000000000)
def pn408 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x411efb84 60) 0x1110444111047be) 60) 0xe10444111044411)
def pn409 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fff00000 60) 0xfffc00) 60) 0xfffffff0000000)
def pn410 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80020008 60) 0x2000800200080) 60) 0x20008002000800)
def pn411 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x37ff00000 60) 0xdffc00) 60) 0xdfff7ff0000000)
def pn412 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x37ff20008 60) 0x2000800dffc80) 60) 0xdfff7ff2000800)
def pn413 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3122c48b1 60) 0x22c48b122c48b12) 60) 0x2c48b122c48b122)
def pn414 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def pn415 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x380700e 60) 0x1c0380700e01c0) 60) 0x380700e01c03807)
def pn416 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x380700e 60) 0x1c0380700e01c0) 60) 0x380700e01ffc7f8)
def pn417 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c038070 60) 0xe01c0380700e01) 60) 0xc0380700e01c038)
def pn418 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c038070 60) 0xe01c0380700e01) 60) 0xc038f8ff1c1c038)
def pn419 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600c0180 60) 0x300600c01803006) 60) 0xc0180300600c0)
def pn420 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600c0180 60) 0x300600c0181cff9) 60) 0xff3f180300600c0)
def pn421 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffffffffffe0000) 60) 0x0)
def pn422 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80100200 60) 0x400801002004008) 60) 0x10020040080100)
def pn423 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xbff7feffdfe0000) 60) 0x0)
def pn424 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80100201 60) 0xbff7feffdfe4008) 60) 0x10020040080100)
def pn425 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffffffe 60) 0x0) 60) 0x0)
def pn426 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300600c01 60) 0x80300600c018030) 60) 0x600c0180300600)
def pn427 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff9ff3fe 60) 0x0) 60) 0x0)
def pn428 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff9ff3ff 60) 0x80300600c018030) 60) 0x600c0180300600)
def pn429 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffe 60) 0xffe0000) 60) 0x7ff)
def pn430 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24048090 60) 0x120240480901202) 60) 0x404809012024048)
def pn431 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6e 60) 0xf6e0000) 60) 0x7b7)
def pn432 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x24048f6e 60) 0x12024048f6e1202) 60) 0x4048090120247b7)
def pn433 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ff000 60) 0x7ff0000000) 60) 0x7ff00000000000)
def pn434 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8811022 60) 0x44088110220440) 60) 0x881102204408811)
def pn435 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ee000 60) 0x7ee0000000) 60) 0x7ee00000000000)
def pn436 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x8fee022 60) 0x4408fee0220440) 60) 0x8fee02204408811)
def pn437 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff800000 60) 0x3ff800000003f) 60) 0xf800001fffff800)
def pn438 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181302604 60) 0xc0981302604c098) 60) 0x1302604c0981302)
def pn439 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x181302604 60) 0xc09813026053f58) 60) 0x13029fac0981302)
def pn440 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0xffc000000000000) 60) 0x0)
def pn441 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2524a4949 60) 0x292524a49492925) 60) 0x24a4949292524a4)
def pn442 : Nat := (Nat.lor (Nat.shiftLeft 0xd6c000000000000 60) 0x0)
def pn443 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2524a4948 60) 0xd6e524a49492925) 60) 0x24a4949292524a4)
def pn444 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0 60) 0xe000700038001) 60) 0xc000e0007000380) 60) 0x1c000e00070003) 60) 0x8001c000e000700) 60) 0x38001c000e0007)
def pn445 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c0 60) 0xe000700038001) 60) 0xc000e0007000380) 60) 0x1c000e00070003) 60) 0x8001c000e000700) 60) 0x3fffe3fff1fff8)
def pn446 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000 60) 0x1001001000000) 60) 0x40000040000)
def pn447 : Nat := (Nat.lor (Nat.shiftLeft 0x1ffffff 60) 0xff8000000000000)
def pn448 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00 60) 0xf00078003c001e) 60) 0xf00078003c00) 60) 0x1e000f00078003c) 60) 0x1e000f0007800) 60) 0x3c001e000f00078)
def pn449 : Nat := (Nat.lor (Nat.shiftLeft 0x1ff87ff 60) 0xc38000000000000)
def pn450 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e00 60) 0xf00078003c001e) 60) 0xf00078003c00) 60) 0x1e000f00078003c) 60) 0x1e000f1ff87ff) 60) 0xc3801e000f00078)
def pn451 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41040000001001 60) 0x41040000001000) 60) 0x41000041000000)
def pn452 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0xffffffffe000000) 60) 0x0)
def pn453 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe000 60) 0x700038001c000e0) 60) 0x700038001c000) 60) 0xe000700038001c0) 60) 0xe000700038001) 60) 0xc000e0007000380)
def pn454 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfe3f 60) 0xff1fff8fe000000) 60) 0x0)
def pn455 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe000 60) 0x700038001c000e0) 60) 0x700038001c000) 60) 0xe0007000380fe3f) 60) 0xff1fff8fe038001) 60) 0xc000e0007000380)
def pn456 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000 60) 0x41000000) 60) 0x41000040000)
def pn457 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffffffff0000 60) 0x0) 60) 0x0)
def pn458 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0007 60) 0x8003c001e000f00) 60) 0x78003c001e000f) 60) 0x78003c001e00) 60) 0xf00078003c001e) 60) 0xf00078003c00)
def pn459 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x387ffc3ff0000 60) 0x0) 60) 0x0)
def pn460 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0007 60) 0x8003c001e000f00) 60) 0x78003c001e000f) 60) 0x387ffc3ff1e00) 60) 0xf00078003c001e) 60) 0xf00078003c00)
def pn461 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1040000040 60) 0x1000040001) 60) 0x0)
def pn462 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xfffffffffffffff) 60) 0xffc000000000000) 60) 0x0) 60) 0x0)
def pn463 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100008 60) 0x400020001000) 60) 0x80004000200010) 60) 0x800040002000) 60) 0x100008000400020) 60) 0x1000080004000)
def pn464 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6fff 60) 0xf7fffbfffdfffef) 60) 0xffc000000000000) 60) 0x0) 60) 0x0)
def pn465 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x100008 60) 0x400020006fff) 60) 0xf7fffbfffdfffef) 60) 0xffc800040002000) 60) 0x100008000400020) 60) 0x1000080004000)
def pn466 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x40040041041000) 60) 0x40000000040) 60) 0x1001001000)
def pn467 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff 60) 0xfffffffffff8000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn468 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x600030 60) 0x18000c0006000) 60) 0x300018000c00060) 60) 0x300018000c000) 60) 0x6000300018000c0) 60) 0x6000300018000)
def pn469 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffcf 60) 0xffe7fff3fff8000) 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn470 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffcf 60) 0xffe7fff3fffe000) 60) 0x300018000c00060) 60) 0x300018000c000) 60) 0x6000300018000c0) 60) 0x6000300018000)
def pn471 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1000000041 60) 0x40000040001041) 60) 0x40000040000041)
def pn472 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff8000 60) 0x7f) 60) 0xffc0001ffff0000) 60) 0x0) 60) 0x1ffff)
def pn473 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2200 60) 0x110008800440022) 60) 0x1100088004400) 60) 0x220011000880044) 60) 0x2200110008800) 60) 0x440022001100088)
def pn474 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffbb8000 60) 0x7f) 60) 0xddc0001ff770000) 60) 0x0) 60) 0x1ff77)
def pn475 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2200 60) 0x1100088ffbb8022) 60) 0x110008800447f) 60) 0xddc0111ff770044) 60) 0x2200110008800) 60) 0x44002200111ff77)
def pn476 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1041001040 60) 0x41001000040001) 60) 0x40000001000000)
def pn477 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffff00000000 60) 0xffff80) 60) 0x0) 60) 0x0) 60) 0x3fffe0000)
def pn478 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14400 60) 0xa20051002880144) 60) 0xa200510028801) 60) 0x4400a2005100288) 60) 0x14400a20051002) 60) 0x88014400a200510)
def pn479 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1faef00000000 60) 0xfd7780) 60) 0x0) 60) 0x0) 60) 0x3f5de0000)
def pn480 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x14400 60) 0xa21faef02880144) 60) 0xa200510fd7781) 60) 0x4400a2005100288) 60) 0x14400a20051002) 60) 0x8801443f5de0510)
def pn481 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000 60) 0x1001000) 60) 0x1040000001041)
def pn482 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xffe000000000000) 60) 0x1ffff000000) 60) 0x0) 60) 0x3fffe000000) 60) 0x0)
def pn483 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20841 60) 0x42082104108208) 60) 0x410420821041082) 60) 0x84104208210410) 60) 0x820841042082104) 60) 0x108208410420821)
def pn484 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e 60) 0xfbc000000000000) 60) 0x1f7de000000) 60) 0x0) 60) 0x3efbc000000) 60) 0x0)
def pn485 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2087e 60) 0xfbc082104108208) 60) 0x41043f7de041082) 60) 0x84104208210410) 60) 0x82087efbc082104) 60) 0x108208410420821)
def pn486 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x41000000000 60) 0x41000041000000) 60) 0x40000)
def pn487 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffc0 60) 0x0) 60) 0x3fffe0000000000) 60) 0x0) 60) 0x7fffc00000000ff) 60) 0xffffffc00000000)
def pn488 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40002 60) 0x100008000400) 60) 0x20001000080004) 60) 0x200010000800) 60) 0x40002000100008) 60) 0x400020001000)
def pn489 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7bffc0 60) 0x0) 60) 0x3dffe0000000000) 60) 0x0) 60) 0x7bffc00000000f7) 60) 0xfffbffc00000000)
def pn490 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7bffc2 60) 0x100008000400) 60) 0x3dffe1000080004) 60) 0x200010000800) 60) 0x7bffc20001000f7) 60) 0xfffbffc20001000)
def pn491 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1040040001040 60) 0x41040000041) 60) 0x41001000000000)
def pn492 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffe0000ffff 60) 0x800000001ffff00) 60) 0x0)
def pn493 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300098 60) 0x4c00260013000) 60) 0x98004c002600130) 60) 0x98004c0026001) 60) 0x300098004c00260) 60) 0x1300098004c002)
def pn494 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x27ffa00009ffe 60) 0x8000000013ffd00) 60) 0x0)
def pn495 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x300098 60) 0x4c00260013000) 60) 0x98004c002600130) 60) 0xa7ffac0029ffe) 60) 0xb000980053ffd60) 60) 0x1300098004c002)
def pn496 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x41000000040001) 60) 0x40000000000) 60) 0x0)
def pn497 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0xc00000000000000) 60) 0x0) 60) 0x0) 60) 0x0)
def pn498 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x489124 60) 0x489224491224891) 60) 0x244892244912248) 60) 0x912448922449122) 60) 0x489124489224491) 60) 0x224891244892244)
def pn499 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x376e 60) 0xc00000000000000) 60) 0x0) 60) 0x0) 60) 0x0)
def pn500 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x489124 60) 0x48922449122376e) 60) 0xe44892244912248) 60) 0x912448922449122) 60) 0x489124489224491) 60) 0x224891244892244)
def pn501 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x40000041001041 60) 0x40) 60) 0x1040001001)
def pn502 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff) 60) 0xfffffffffffffff)
def pn503 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20 60) 0x820820820820820) 60) 0x820820820820820) 60) 0x820820820820820)
def pn504 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x23 60) 0x964965964965965) 60) 0x9249649248a3924) 60) 0x9238e48e38e2862)
def pn505 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8a18628618618a3) 60) 0x8608608608218a1) 60) 0x8608218a0820821)
def pn506 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8618628208a0862) 60) 0x860860861822861) 60) 0x861860860820861)
def pn507 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22 60) 0x8a18a18618e1821) 60) 0x8208a0821821860) 60) 0x821861821821820)
def pn508 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8618628608a0861) 60) 0x820861821861821) 60) 0x821860820820820)
def pn509 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8618618218a0821) 60) 0x820860862821820) 60) 0x8218a1820860820)
def pn510 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8a28a18208a1822) 60) 0x8618a0821822820) 60) 0x862860861820820)
def pn511 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8618618208e0821) 60) 0x821861822821820) 60) 0x8218a0820860820)
def pn512 : Nat := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x21 60) 0x8618618208a0821) 60) 0x820860821821820) 60) 0x821860820820820)
theorem empty_submat (M t n q g b k : Nat) (L : List (Nat × Nat)) (ws : List W)
    (hc : checkNode M t n q g b k L ws = true)
    (hl : ∀ v ∈ L, SubRefute v.1 (v.2 - 1) 1)
    (he : (ws.sublists.filter (okRoot q g b k)).isEmpty = true) : SubRefute M k 1 := by
  apply prove_submat hc hl
  cases eq : ws.sublists.filter (okRoot q g b k) with
  | nil => rfl
  | cons x xs => simp [eq] at he

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k nu : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k nu s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k nu (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing nu s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨nu2,hn,a,ha,z,hz,next⟩)
    · exact Or.inl (ih nu s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨nu2,hn,f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ _ next

theorem permSubRefuteBy (xs : List (ℕ × ℕ)) {src dst k : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : SubRefute src k 1) : SubRefute dst k 1 := by
  intro witness
  have transferred := permGateWord_build xs _ _ _ _ _ witness
  rw [maskOK,goalOK,inputsOK] at transferred
  exact lower transferred

def inpw_0 : List W := [⟨0x13,0x3f,0x49,0x36,0x76,0x0,0x0,0x0⟩,⟨0x4c0,0x1c0,0x1b6,0x40,0x76,0x0,0x0,0x0⟩,⟨0x41,0x7,0x92,0x5,0x95,0x0,0x0,0x0⟩,⟨0x82,0x38,0x124,0x18,0x11c,0x0,0x0,0x0⟩,⟨0x410,0x1c0,0x49,0x180,0x189,0x0,0x0,0x0⟩]
abbrev fn_0 (k : ℕ) (s : St) : Bool := !noptF 1235 1027 208 0x1ff 0 k 1 s.ls s.pz s.ws
abbrev rs_0 : List St := (inpw_0.sublists.filter (okRoot 0x1ff 0 0 3)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_0 : checkNode 1235 1027 208 0x1ff 0 0 3 [] inpw_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_0 : rs_0.all (fn_0 3) = true := by decide +kernel
lemma sub_0 : SubRefute 1235 3 1 := prove_submat chk_0 (ball_nil) ok_0

lemma sub_1 : SubRefute 70737 3 1 :=
  permSubRefuteBy [(0,10),(1,16),(2,22),(3,28),(5,34),(7,12),(8,18),(9,24),(11,30),(14,19),(15,25),(17,31),(21,26),(23,32),(29,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_2 : SubRefute 2396736 3 1 :=
  permSubRefuteBy [(17,31),(11,30),(7,12),(5,33),(5,29),(5,34),(5,23),(5,32),(4,21),(4,26),(2,3),(2,27),(2,28),(2,22),(2,20),(1,15),(1,25),(1,16),(1,19),(1,14),(0,9),(0,24),(0,10),(0,18),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_3 : SubRefute 285283392 3 1 :=
  permSubRefuteBy [(17,31),(11,30),(7,12),(5,34),(5,29),(5,33),(5,23),(5,32),(3,22),(3,26),(2,4),(2,28),(2,27),(2,21),(2,20),(1,16),(1,25),(1,15),(1,19),(1,14),(0,10),(0,24),(0,9),(0,18),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_4 : SubRefute 805506048 3 1 :=
  permSubRefuteBy [(7,17),(7,30),(7,9),(7,23),(7,31),(7,15),(7,18),(6,11),(6,35),(6,33),(6,21),(6,19),(6,13),(6,12),(2,4),(2,28),(2,26),(1,16),(1,24),(1,8),(1,5),(1,34),(1,27),(1,20),(0,10),(0,29),(0,32),(0,3),(0,22),(0,25),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_5 : SubRefute 872418560 3 1 :=
  permSubRefuteBy [(31,35),(31,33),(30,32),(7,11),(7,9),(6,8),(4,28),(4,22),(4,16),(2,24),(2,20),(2,12),(1,29),(1,21),(1,13),(1,5),(1,27),(1,19),(1,17),(1,3),(1,25),(1,23),(1,15),(0,26),(0,18),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

lemma sub_6 : SubRefute 886046720 3 1 :=
  permSubRefuteBy [(31,35),(31,33),(30,32),(10,22),(8,18),(7,23),(7,9),(7,19),(7,11),(7,21),(6,20),(5,27),(5,13),(4,28),(4,16),(3,25),(3,17),(1,29),(1,15),(0,26),(0,12),(0,2),(0,24),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_0

def inpw_7 : List W := [⟨0x1b,0x1ff,0x1249,0x1b6,0x13b6,0x0,0x0,0x0⟩,⟨0x6c0,0x7e00,0x6db6,0x1200,0x13b6,0x0,0x0,0x0⟩,⟨0x41,0x7,0x2492,0x5,0x2495,0x0,0x0,0x0⟩,⟨0x82,0x38,0x4924,0x18,0x491c,0x0,0x0,0x0⟩,⟨0x208,0xfc0,0x0,0xfc0,0xfc0,0x0,0x0,0x0⟩,⟨0x410,0x7000,0x1249,0x6000,0x6249,0x0,0x0,0x0⟩]
abbrev fn_7 (k : ℕ) (s : St) : Bool := !noptF 1755 1547 208 0x7fff 0 k 1 s.ls s.pz s.ws
abbrev rs_7 : List St := (inpw_7.sublists.filter (okRoot 0x7fff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_7 : checkNode 1755 1547 208 0x7fff 0 0 4 [] inpw_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_7 : rs_7.all (fn_7 4) = true := by decide +kernel
lemma sub_7 : SubRefute 1755 4 1 := prove_submat chk_7 (ball_nil) ok_7

lemma sub_8 : SubRefute 340870400 4 1 :=
  permSubRefuteBy [(23,31),(5,34),(5,29),(5,33),(5,17),(5,30),(5,11),(5,32),(2,4),(2,28),(2,27),(2,15),(2,12),(2,6),(2,8),(1,22),(1,25),(1,21),(1,13),(1,18),(1,7),(1,20),(0,10),(0,26),(0,3),(0,16),(0,24),(0,9),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_7

def inpw_9 : List W := [⟨0x15,0x1f,0x18c63,0x1c,0x18c7c,0x0,0x0,0x0⟩,⟨0x540,0x3e0,0x6318c,0x260,0x6326c,0x0,0x0,0x0⟩,⟨0x15000,0xffc00,0x84210,0x7bc00,0x7be10,0x0,0x0,0x0⟩,⟨0x1041,0x1f,0xa5294,0xb,0xa528b,0x0,0x0,0x0⟩,⟨0x4104,0x7c00,0x4a529,0x5800,0x4d929,0x0,0x0,0x0⟩,⟨0x10410,0xf83e0,0x10842,0xe83a0,0xe8ba2,0x0,0x0,0x0⟩]
abbrev fn_9 (k : ℕ) (s : St) : Bool := !noptF 87381 82945 4436 0xfffff 0 k 1 s.ls s.pz s.ws
abbrev rs_9 : List St := (inpw_9.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_9 : checkNode 87381 82945 4436 0xfffff 0 0 5 [] inpw_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_9 : rs_9.all (fn_9 5) = true := by decide +kernel
lemma sub_9 : SubRefute 87381 5 1 := prove_submat chk_9 (ball_nil) ok_9

def inpw_10 : List W := [⟨0x19,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x640,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x19000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x1041,0x7,0x36db6,0x1,0x36db1,0x0,0x0,0x0⟩,⟨0x8208,0x71f8,0x0,0x71f8,0x71f8,0x0,0x0,0x0⟩,⟨0x10410,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev fn_10 (k : ℕ) (s : St) : Bool := !noptF 104025 99849 4176 0x3ffff 0 k 1 s.ls s.pz s.ws
abbrev rs_10 : List St := (inpw_10.sublists.filter (okRoot 0x3ffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_10 : checkNode 104025 99849 4176 0x3ffff 0 0 4 [] inpw_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_10 : rs_10.all (fn_10 4) = true := by decide +kernel
lemma sub_10 : SubRefute 104025 4 1 := prove_submat chk_10 (ball_nil) ok_10

def inpw_11 : List W := [⟨0xd,0x3ff,0x8421,0x3de,0x87de,0x0,0x0,0x0⟩,⟨0x340,0x7c00,0x318c6,0x6400,0x364c6,0x0,0x0,0x0⟩,⟨0x340000,0xf8000,0xc6318,0x38000,0x3e318,0x0,0x0,0x0⟩,⟨0x40041,0xf801f,0x10842,0xe801d,0xe885d,0x0,0x0,0x0⟩,⟨0x100104,0x0,0x6b5ad,0x0,0x6b5ad,0x0,0x0,0x0⟩,⟨0x200208,0x7fe0,0x84210,0x3de0,0x83df0,0x0,0x0,0x0⟩]
abbrev fn_11 (k : ℕ) (s : St) : Bool := !noptF 3408717 262665 3146052 0xfffff 0 k 1 s.ls s.pz s.ws
abbrev rs_11 : List St := (inpw_11.sublists.filter (okRoot 0xfffff 0 0 4)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_11 : checkNode 3408717 262665 3146052 0xfffff 0 0 4 [] inpw_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_11 : rs_11.all (fn_11 4) = true := by decide +kernel
lemma sub_11 : SubRefute 3408717 4 1 := prove_submat chk_11 (ball_nil) ok_11

def inpw_12 : List W := [⟨0xd,0xff,0x11111,0xee,0x111ee,0x0,0x0,0x0⟩,⟨0xd000,0xff00,0x22222,0xdd00,0x2dd22,0x0,0x0,0x0⟩,⟨0x340000,0xf0000,0xccccc,0x30000,0x3cccc,0x0,0x0,0x0⟩,⟨0x41001,0xf000f,0x22222,0xd000d,0xd222d,0x0,0x0,0x0⟩,⟨0x104004,0xf00,0x55555,0xa00,0x55a55,0x0,0x0,0x0⟩,⟨0x208008,0xf0f0,0x88888,0x7070,0x87878,0x0,0x0,0x0⟩]
abbrev fn_12 (k : ℕ) (s : St) : Bool := !noptF 3461133 311305 3149828 0xfffff 0 k 1 s.ls s.pz s.ws
abbrev rs_12 : List St := (inpw_12.sublists.filter (okRoot 0xfffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_12 : checkNode 3461133 311305 3149828 0xfffff 0 0 5 [] inpw_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_12 : rs_12.all (fn_12 5) = true := by decide +kernel
lemma sub_12 : SubRefute 3461133 5 1 := prove_submat chk_12 (ball_nil) ok_12

def inpw_13 : List W := [⟨0x19,0x3f,0x9249,0x36,0x9276,0x0,0x0,0x0⟩,⟨0x640,0xfc0,0x12492,0xb40,0x12b52,0x0,0x0,0x0⟩,⟨0x640000,0x3f000,0x24924,0x1b000,0x1b924,0x0,0x0,0x0⟩,⟨0x40041,0x7007,0x12492,0x5005,0x15495,0x0,0x0,0x0⟩,⟨0x200208,0x1f8,0x24924,0xd8,0x248dc,0x0,0x0,0x0⟩,⟨0x400410,0x38e00,0x9249,0x30c00,0x31c49,0x0,0x0,0x0⟩]
abbrev fn_13 (k : ℕ) (s : St) : Bool := !noptF 6555225 4457993 2097232 0x3ffff 0 k 1 s.ls s.pz s.ws
abbrev rs_13 : List St := (inpw_13.sublists.filter (okRoot 0x3ffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_13 : checkNode 6555225 4457993 2097232 0x3ffff 0 0 5 [] inpw_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_13 : rs_13.all (fn_13 5) = true := by decide +kernel
lemma sub_13 : SubRefute 6555225 5 1 := prove_submat chk_13 (ball_nil) ok_13

lemma sub_14 : SubRefute 1863687 5 1 :=
  permSubRefuteBy [(30,32),(30,31),(30,33),(30,34),(24,26),(24,25),(24,27),(24,28),(11,23),(6,20),(6,7),(6,21),(6,10),(6,18),(6,8),(6,19),(6,9),(6,22),(5,17),(0,14),(0,1),(0,15),(0,4),(0,12),(0,2),(0,13),(0,3),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_15 : SubRefute 4981971 5 1 :=
  permSubRefuteBy [(17,34),(17,29),(17,33),(17,23),(17,31),(15,22),(15,25),(13,16),(13,28),(13,27),(13,21),(13,19),(11,32),(7,14),(7,10),(7,26),(7,9),(7,20),(5,30),(2,6),(1,12),(1,4),(1,24),(1,3),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_16 : SubRefute 5591061 5 1 :=
  permSubRefuteBy [(17,30),(11,31),(6,13),(5,34),(5,29),(5,33),(5,23),(5,32),(3,22),(3,26),(2,4),(2,28),(2,27),(2,21),(2,20),(1,10),(1,25),(1,9),(1,19),(1,8),(0,16),(0,24),(0,15),(0,18),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_17 : SubRefute 6656025 5 1 :=
  permSubRefuteBy [(6,12),(7,13),(8,14),(9,15),(10,16),(11,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_13

lemma sub_18 : SubRefute 6657600 4 1 :=
  permSubRefuteBy [(0,18),(1,19),(2,20),(3,22),(4,21),(5,23),(9,10),(15,16),(27,28),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma sub_19 : SubRefute 10750569 4 1 :=
  permSubRefuteBy [(32,35),(32,34),(26,29),(26,28),(20,23),(20,22),(14,17),(14,16),(8,11),(8,10),(2,5),(2,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_11

lemma sub_20 : SubRefute 14683704 4 1 :=
  permSubRefuteBy [(32,35),(30,34),(30,31),(26,29),(24,28),(24,25),(20,23),(18,22),(18,19),(14,17),(12,16),(12,13),(5,8),(3,9),(2,11),(0,10),(0,1),(0,6),(0,4),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_11

lemma sub_21 : SubRefute 323749056 5 1 :=
  permSubRefuteBy [(17,34),(11,32),(10,14),(5,30),(5,29),(5,33),(5,23),(5,31),(4,12),(4,28),(4,15),(4,22),(4,13),(3,18),(3,25),(2,6),(2,26),(2,9),(2,20),(2,7),(0,24),(0,27),(0,21),(0,19),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_22 : SubRefute 352322901 5 1 :=
  permSubRefuteBy [(5,34),(5,29),(5,33),(5,23),(5,31),(5,17),(5,30),(5,11),(5,32),(2,4),(2,28),(2,27),(2,21),(2,19),(2,13),(2,12),(2,6),(2,8),(1,16),(1,24),(1,9),(1,20),(0,10),(0,26),(0,3),(0,22),(0,25),(0,15),(0,18),(0,7),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_23 : SubRefute 352407573 5 1 :=
  permSubRefuteBy [(0,14),(1,8),(3,26),(4,20),(5,32),(6,13),(9,25),(10,19),(11,31),(15,24),(16,18),(17,30),(21,28),(23,34),(29,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_24 : SubRefute 352408896 5 1 :=
  permSubRefuteBy [(17,34),(17,23),(17,30),(17,29),(17,33),(15,16),(15,22),(15,18),(15,24),(15,27),(12,28),(12,21),(5,32),(5,11),(5,31),(1,2),(1,8),(1,7),(0,26),(0,9),(0,13),(0,4),(0,20),(0,6),(0,25),(0,3),(0,14),(0,10),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_25 : SubRefute 357827904 5 1 :=
  permSubRefuteBy [(17,34),(5,30),(5,29),(5,33),(5,23),(5,32),(5,11),(5,31),(4,12),(4,28),(4,15),(4,22),(4,14),(4,10),(4,13),(2,6),(2,25),(2,3),(2,18),(2,26),(2,9),(2,19),(0,24),(0,27),(0,21),(0,20),(0,8),(0,7),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_26 : SubRefute 357912576 5 1 :=
  permSubRefuteBy [(30,32),(30,33),(30,34),(11,23),(11,29),(7,19),(7,25),(6,20),(6,27),(6,10),(6,18),(6,26),(6,9),(6,22),(6,24),(6,8),(6,21),(6,28),(5,17),(2,15),(2,4),(2,12),(1,13),(0,14),(0,3),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_13

lemma sub_27 : SubRefute 369100182 5 1 :=
  permSubRefuteBy [(17,31),(5,34),(5,29),(5,33),(5,23),(5,30),(5,11),(5,32),(2,4),(2,28),(2,27),(2,21),(2,18),(2,6),(2,8),(1,16),(1,25),(1,15),(1,19),(1,12),(1,7),(1,14),(0,10),(0,26),(0,3),(0,22),(0,24),(0,9),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_28 : SubRefute 369190272 5 1 :=
  permSubRefuteBy [(5,32),(5,11),(5,30),(5,29),(5,33),(5,17),(5,34),(5,23),(5,31),(3,14),(3,10),(3,18),(3,25),(1,2),(1,8),(1,6),(1,24),(1,27),(1,15),(1,16),(1,22),(1,19),(0,26),(0,9),(0,12),(0,28),(0,21),(0,13),(0,4),(0,20),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_29 : SubRefute 374865942 5 1 :=
  permSubRefuteBy [(23,30),(5,34),(5,29),(5,33),(5,17),(5,31),(5,11),(5,32),(2,4),(2,28),(2,27),(2,15),(2,13),(2,7),(2,8),(1,10),(1,26),(1,3),(1,16),(1,25),(1,9),(1,14),(0,22),(0,24),(0,21),(0,12),(0,19),(0,6),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_30 : SubRefute 419532825 4 1 :=
  permSubRefuteBy [(30,34),(5,17),(5,29),(5,23),(5,11),(3,15),(3,27),(3,21),(3,9),(2,14),(2,26),(2,20),(2,8),(1,13),(1,25),(1,19),(1,7),(0,16),(0,24),(0,22),(0,6),(0,4),(0,12),(0,28),(0,18),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma sub_31 : SubRefute 419534400 4 1 :=
  permSubRefuteBy [(5,29),(5,23),(4,28),(4,22),(3,27),(3,21),(2,26),(2,20),(1,25),(1,19),(0,24),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma sub_32 : SubRefute 425985600 5 1 :=
  permSubRefuteBy [(30,33),(30,34),(5,11),(5,23),(5,29),(5,17),(2,8),(2,20),(2,26),(2,14),(1,7),(1,19),(1,25),(1,13),(0,9),(0,22),(0,24),(0,15),(0,4),(0,6),(0,21),(0,28),(0,12),(0,3),(0,10),(0,18),(0,27),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_13

lemma sub_33 : SubRefute 426086400 5 1 :=
  permSubRefuteBy [(30,33),(30,34),(11,23),(11,29),(10,18),(10,27),(9,22),(9,24),(8,20),(8,26),(7,19),(7,25),(6,21),(6,28),(5,17),(2,14),(1,13),(0,15),(0,4),(0,12),(0,3),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_13

lemma sub_34 : SubRefute 443025024 5 1 :=
  permSubRefuteBy [(30,34),(30,32),(30,31),(18,22),(18,20),(18,19),(17,29),(15,27),(13,24),(13,16),(13,26),(12,28),(12,14),(12,25),(5,11),(3,9),(1,6),(1,4),(1,8),(0,10),(0,2),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_35 : SubRefute 443129856 5 1 :=
  permSubRefuteBy [(30,34),(30,32),(30,31),(18,22),(18,20),(18,19),(5,17),(5,29),(5,11),(4,14),(4,25),(4,6),(3,15),(3,27),(3,9),(2,13),(2,24),(2,10),(1,12),(1,28),(1,8),(0,16),(0,26),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_36 : SubRefute 477102108 5 1 :=
  permSubRefuteBy [(23,30),(17,33),(12,21),(5,34),(5,29),(5,31),(5,11),(5,32),(3,16),(3,27),(3,13),(3,9),(3,14),(2,4),(2,28),(2,25),(2,7),(2,8),(1,10),(1,26),(0,22),(0,24),(0,19),(0,6),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_37 : SubRefute 477103872 5 1 :=
  permSubRefuteBy [(30,34),(30,31),(18,22),(18,19),(17,29),(15,27),(14,26),(12,28),(12,13),(12,24),(12,16),(12,25),(5,11),(3,9),(2,8),(0,10),(0,1),(0,6),(0,4),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_38 : SubRefute 822086769 5 1 :=
  permSubRefuteBy [(7,17),(7,30),(7,9),(7,23),(7,31),(7,15),(7,18),(6,11),(6,35),(6,33),(6,21),(6,19),(6,13),(6,12),(2,4),(2,28),(2,26),(1,16),(1,24),(1,8),(1,5),(1,34),(1,27),(1,20),(0,10),(0,29),(0,32),(0,3),(0,22),(0,25),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_39 : SubRefute 835129344 5 1 :=
  permSubRefuteBy [(21,23),(21,35),(21,33),(5,30),(5,27),(5,20),(5,17),(5,34),(5,9),(5,19),(3,18),(3,29),(3,32),(3,15),(3,22),(3,11),(3,31),(2,12),(2,28),(2,8),(2,13),(2,4),(2,6),(2,25),(0,24),(0,26),(0,14),(0,16),(0,10),(0,7),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_40 : SubRefute 872631552 5 1 :=
  permSubRefuteBy [(17,34),(17,21),(15,16),(15,22),(15,23),(15,35),(15,33),(5,32),(5,9),(5,12),(5,28),(5,19),(4,20),(4,11),(4,30),(4,27),(4,13),(3,14),(3,10),(3,18),(3,29),(3,31),(1,2),(1,8),(1,6),(1,24),(1,25),(0,26),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_41 : SubRefute 939757056 4 1 :=
  permSubRefuteBy [(30,35),(30,32),(30,31),(12,17),(12,14),(12,13),(6,11),(6,8),(6,7),(4,28),(4,22),(3,27),(3,21),(0,29),(0,20),(0,1),(0,24),(0,23),(0,2),(0,25),(0,18),(0,5),(0,26),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_10

lemma sub_42 : SubRefute 954204216 5 1 :=
  permSubRefuteBy [(12,21),(3,16),(3,27),(3,13),(3,9),(3,17),(3,33),(3,14),(2,4),(2,28),(2,25),(2,7),(2,11),(2,35),(2,32),(1,10),(1,29),(1,31),(1,8),(1,5),(1,34),(1,26),(0,22),(0,24),(0,19),(0,6),(0,23),(0,30),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_9

lemma sub_43 : SubRefute 954207744 5 1 :=
  permSubRefuteBy [(32,35),(30,34),(30,31),(20,23),(18,22),(18,19),(17,26),(15,27),(14,29),(12,28),(12,13),(12,24),(12,16),(12,25),(5,8),(3,9),(2,11),(0,10),(0,1),(0,6),(0,4),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_44 : SubRefute 954433536 5 1 :=
  permSubRefuteBy [(32,35),(30,34),(30,31),(20,23),(18,22),(18,19),(5,14),(5,29),(5,8),(3,15),(3,27),(3,9),(2,17),(2,26),(2,11),(0,16),(0,25),(0,6),(0,4),(0,13),(0,24),(0,10),(0,1),(0,12),(0,28),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_12

lemma sub_45 : SubRefute 40802344998 4 1 :=
  permSubRefuteBy [(5,34),(5,27),(5,19),(5,12),(5,8),(4,33),(4,25),(4,18),(4,14),(4,11),(3,31),(3,24),(3,20),(3,17),(3,10),(2,35),(2,28),(2,21),(2,13),(2,6),(1,30),(1,26),(1,23),(1,16),(1,9),(0,32),(0,29),(0,22),(0,15),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_11

def inpw_46 : List W := [⟨0x17,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0x0,0x0,0x0⟩,⟨0x5c0,0x1fc000,0x1c3870e1c,0x18c000,0x1c398ce1c,0x0,0x0,0x0⟩,⟨0x17000,0x7ffe00000,0x60c183060,0x1f3e00000,0x1f3f83060,0x0,0x0,0x0⟩,⟨0x1041,0x7f,0x244891224,0x5b,0x24489125b,0x0,0x0,0x0⟩,⟨0x2082,0x3f80,0x489122448,0x1b80,0x489121bc8,0x0,0x0,0x0⟩,⟨0x4104,0xfe00000,0x112244891,0xdc00000,0x11dc44891,0x0,0x0,0x0⟩,⟨0x10410,0x7f01fc000,0x20408102,0x7d01f4000,0x7d05f4102,0x0,0x0,0x0⟩]
abbrev fn_46 (k : ℕ) (s : St) : Bool := !noptF 95703 82947 12756 0x7ffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_46 : List St := (inpw_46.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_46 : checkNode 95703 82947 12756 0x7ffffffff 0 0 6 [] inpw_46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_46 : rs_46.all (fn_46 6) = true := by decide +kernel
lemma sub_46 : SubRefute 95703 6 1 := prove_submat chk_46 (ball_nil) ok_46

def inpw_47 : List W := [⟨0x1d,0x3ff,0xc6318c63,0x39c,0xc6318f9c,0x0,0x0,0x0⟩,⟨0x740,0xffc00,0x318c6318c,0x9cc00,0x318c9cd8c,0x0,0x0,0x0⟩,⟨0x1d000,0x7fff00000,0x421084210,0x3def00000,0x3def84210,0x0,0x0,0x0⟩,⟨0x1041,0x1f,0x5294a5294,0xb,0x5294a528b,0x0,0x0,0x0⟩,⟨0x4104,0x1f00000,0x25294a529,0x1600000,0x25364a529,0x0,0x0,0x0⟩,⟨0x8208,0x3e007fe0,0x0,0x3e007fe0,0x3e007fe0,0x0,0x0,0x0⟩,⟨0x10410,0x7c00f8000,0x84210842,0x7400e8000,0x7442e8842,0x0,0x0,0x0⟩]
abbrev fn_47 (k : ℕ) (s : St) : Bool := !noptF 120669 116233 4436 0x7ffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_47 : List St := (inpw_47.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_47 : checkNode 120669 116233 4436 0x7ffffffff 0 0 6 [] inpw_47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_47 : rs_47.all (fn_47 6) = true := by decide +kernel
lemma sub_47 : SubRefute 120669 6 1 := prove_submat chk_47 (ball_nil) ok_47

def inpw_48 : List W := [⟨0x35,0xff,0x7070707,0xf8,0x70707f8,0x0,0x0,0x0⟩,⟨0xd40,0xff00,0x38383838,0xc700,0x3838c738,0x0,0x0,0x0⟩,⟨0x35000,0xffff0000,0xc0c0c0c0,0x3f3f0000,0x3f3fc0c0,0x0,0x0,0x0⟩,⟨0x1041,0xff,0x48484848,0xb7,0x484848b7,0x0,0x0,0x0⟩,⟨0x4104,0xff0000,0x11111111,0xee0000,0x11ee1111,0x0,0x0,0x0⟩,⟨0x10410,0xff00ff00,0x2020202,0xfd00fd00,0xfd02fd02,0x0,0x0,0x0⟩,⟨0x20820,0x0,0xa4a4a4a4,0x0,0xa4a4a4a4,0x0,0x0,0x0⟩]
abbrev fn_48 (k : ℕ) (s : St) : Bool := !noptF 220533 82945 137588 0xffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_48 : List St := (inpw_48.sublists.filter (okRoot 0xffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_48 : checkNode 220533 82945 137588 0xffffffff 0 0 5 [] inpw_48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_48 : rs_48.all (fn_48 5) = true := by decide +kernel
lemma sub_48 : SubRefute 220533 5 1 := prove_submat chk_48 (ball_nil) ok_48

def inpw_49 : List W := [⟨0xe,0x3fff,0x10204081,0x3f7e,0x10207f7e,0x0,0x0,0x0⟩,⟨0x380,0x1fc000,0x60c18306,0x1e4000,0x60de4306,0x0,0x0,0x0⟩,⟨0xe000,0x7ffe00000,0x81020408,0x77ee00000,0x77ee20408,0x0,0x0,0x0⟩,⟨0x380000,0x0,0x70e1c3870,0x0,0x70e1c3870,0x0,0x0,0x0⟩,⟨0x82082,0x7f,0x1a3468d1a,0x65,0x1a3468d65,0x0,0x0,0x0⟩,⟨0x104104,0xfe00000,0x254a952a5,0xb400000,0x25b4952a5,0x0,0x0,0x0⟩,⟨0x208208,0x7f01fff80,0x408102040,0x3f00fdf80,0x3f80fdfc0,0x0,0x0,0x0⟩]
abbrev fn_49 (k : ℕ) (s : St) : Bool := !noptF 3728270 49674 3678596 0x7ffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_49 : List St := (inpw_49.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_49 : checkNode 3728270 49674 3678596 0x7ffffffff 0 0 5 [] inpw_49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_49 : rs_49.all (fn_49 5) = true := by decide +kernel
lemma sub_49 : SubRefute 3728270 5 1 := prove_submat chk_49 (ball_nil) ok_49

def inpw_50 : List W := [⟨0x16,0x7f,0x3060c183,0x7c,0x3060c1fc,0x0,0x0,0x0⟩,⟨0x580,0x3f80,0xc183060c,0x3980,0xc183398c,0x0,0x0,0x0⟩,⟨0x16000,0xfffc000,0x102040810,0xdfbc000,0x10dfbc810,0x0,0x0,0x0⟩,⟨0x580000,0x7f0000000,0x60c183060,0x1f0000000,0x1fc183060,0x0,0x0,0x0⟩,⟨0x82082,0x7f,0x3468d1a34,0x4b,0x3468d1a4b,0x0,0x0,0x0⟩,⟨0x104104,0x1fc000,0x4993264c9,0xd8000,0x4992da4c9,0x0,0x0,0x0⟩,⟨0x410410,0x7ffe03f80,0x20408102,0x7dfa03e80,0x7dfa0be82,0x0,0x0,0x0⟩]
abbrev fn_50 (k : ℕ) (s : St) : Bool := !noptF 5858710 4277250 1581460 0x7ffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_50 : List St := (inpw_50.sublists.filter (okRoot 0x7ffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_50 : checkNode 5858710 4277250 1581460 0x7ffffffff 0 0 5 [] inpw_50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_50 : rs_50.all (fn_50 5) = true := by decide +kernel
lemma sub_50 : SubRefute 5858710 5 1 := prove_submat chk_50 (ball_nil) ok_50

def inpw_51 : List W := [⟨0x1d,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨0x740,0xfff000,0x30c30c30c,0xcf3000,0x30ccf330c,0x0,0x0,0x0⟩,⟨0x740000,0xfff000000,0xc30c30c30,0x3cf000000,0x3cfc30c30,0x0,0x0,0x0⟩,⟨0x40041,0x3f00003f,0x104104104,0x3b00003b,0x13b10413b,0x0,0x0,0x0⟩,⟨0x100104,0x0,0x659659659,0x0,0x659659659,0x0,0x0,0x0⟩,⟨0x200208,0x3ffc0,0x820820820,0x1f7c0,0x82081f7e0,0x0,0x0,0x0⟩,⟨0x400410,0xfc0fc0000,0x82082082,0xf40f40000,0xf42f42082,0x0,0x0,0x0⟩]
abbrev fn_51 (k : ℕ) (s : St) : Bool := !noptF 7604061 4457993 3146068 0xfffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_51 : List St := (inpw_51.sublists.filter (okRoot 0xfffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_51 : checkNode 7604061 4457993 3146068 0xfffffffff 0 0 6 [] inpw_51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_51 : rs_51.all (fn_51 6) = true := by decide +kernel
lemma sub_51 : SubRefute 7604061 6 1 := prove_submat chk_51 (ball_nil) ok_51

def inpw_52 : List W := [⟨0x1e,0x3fff,0x3060c183,0x3e7c,0x3060fe7c,0x0,0x0,0x0⟩,⟨0x780,0xfffc000,0xc183060c,0xe7cc000,0xce7cc60c,0x0,0x0,0x0⟩,⟨0x780000,0x7f0000000,0x70e1c3870,0xf0000000,0xfe1c3870,0x0,0x0,0x0⟩,⟨0x80082,0x7f,0x142850a14,0x6b,0x142850a6b,0x0,0x0,0x0⟩,⟨0x100104,0x0,0x2952a54a9,0x0,0x2952a54a9,0x0,0x0,0x0⟩,⟨0x200208,0x1fff80,0x408102040,0xfdf80,0x4080fdfc0,0x0,0x0,0x0⟩,⟨0x400410,0x7ffe00000,0x20408102,0x7dfa00000,0x7dfa08102,0x0,0x0,0x0⟩]
abbrev fn_52 (k : ℕ) (s : St) : Bool := !noptF 7866270 4195850 3670420 0x7ffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_52 : List St := (inpw_52.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_52 : checkNode 7866270 4195850 3670420 0x7ffffffff 0 0 6 [] inpw_52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_52 : rs_52.all (fn_52 6) = true := by decide +kernel
lemma sub_52 : SubRefute 7866270 6 1 := prove_submat chk_52 (ball_nil) ok_52

def inpw_53 : List W := [⟨0xd,0xff,0x11111111,0xee,0x111111ee,0x0,0x0,0x0⟩,⟨0xd000,0xff00,0x22222222,0xdd00,0x2222dd22,0x0,0x0,0x0⟩,⟨0x340000,0xf0000,0xcccccccc,0x30000,0xccc3cccc,0x0,0x0,0x0⟩,⟨0xd000000,0xfff00000,0x0,0xfff00000,0xfff00000,0x0,0x0,0x0⟩,⟨0x1041001,0xff000f,0x22222222,0xdd000d,0x22dd222d,0x0,0x0,0x0⟩,⟨0x4104004,0xf000f00,0x55555555,0xa000a00,0x5a555a55,0x0,0x0,0x0⟩,⟨0x8208008,0xf000f0f0,0x88888888,0x70007070,0x78887878,0x0,0x0,0x0⟩]
abbrev fn_53 (k : ℕ) (s : St) : Bool := !noptF 221564941 218415113 3149828 0xffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_53 : List St := (inpw_53.sublists.filter (okRoot 0xffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_53 : checkNode 221564941 218415113 3149828 0xffffffff 0 0 6 [] inpw_53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_53 : rs_53.all (fn_53 6) = true := by decide +kernel
lemma sub_53 : SubRefute 221564941 6 1 := prove_submat chk_53 (ball_nil) ok_53

def inpw_54 : List W := [⟨0x13,0x3ff,0x42108421,0x3de,0x421087de,0x0,0x0,0x0⟩,⟨0x4c0,0x7c00,0x18c6318c6,0x6400,0x18c6364c6,0x0,0x0,0x0⟩,⟨0x4c0000,0x1ff8000,0x210842108,0x17b8000,0x2117ba108,0x0,0x0,0x0⟩,⟨0x13000000,0x7fe000000,0x421084210,0x3de000000,0x3df084210,0x0,0x0,0x0⟩,⟨0x1040041,0x3e0f801f,0x84210842,0x3a0e801d,0xba2e885d,0x0,0x0,0x0⟩,⟨0x2080082,0x7c00003e0,0x318c6318c,0x4c0000260,0x4d8c6326c,0x0,0x0,0x0⟩,⟨0x10400410,0x1f07c00,0x46318c631,0xe03800,0x462e8ba31,0x0,0x0,0x0⟩]
abbrev fn_54 (k : ℕ) (s : St) : Bool := !noptF 323749075 54789123 268959952 0x7ffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_54 : List St := (inpw_54.sublists.filter (okRoot 0x7ffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_54 : checkNode 323749075 54789123 268959952 0x7ffffffff 0 0 6 [] inpw_54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_54 : rs_54.all (fn_54 6) = true := by decide +kernel
lemma sub_54 : SubRefute 323749075 6 1 := prove_submat chk_54 (ball_nil) ok_54

def inpw_55 : List W := [⟨0x15,0x3f,0xc30c30c3,0x3c,0xc30c30fc,0x1,0x0,0x1⟩,⟨0x540,0xfc0,0x30c30c30c,0xcc0,0x30c30cccc,0x40,0x0,0x40⟩,⟨0x15000,0xfff000,0x410410410,0xbef000,0x410bef410,0x1000,0x0,0x1000⟩,⟨0x15000000,0xfff000000,0x820820820,0x7df000000,0x7df820820,0x40000,0x0,0x40000⟩,⟨0x1001041,0x3f00003f,0x514514514,0x2b00002b,0x52b51452b,0x0,0x0,0x0⟩,⟨0x4004104,0xfc003f000,0x249249249,0xd80036000,0xd89276249,0x0,0x0,0x0⟩,⟨0x10010410,0xfc0fc0,0x8a28a28a2,0x740740,0x8a2762762,0x0,0x0,0x0⟩]
abbrev fn_55 (k : ℕ) (s : St) : Bool := !noptF 352408917 83969025 268439892 0xfffffffff 8521760 k 1 s.ls s.pz s.ws
abbrev rs_55 : List St := (inpw_55.sublists.filter (okRoot 0xfffffffff 8521760 8788065 7)).map (fun l => ⟨0, Nat.sub 8788065 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_55 : checkNode 352408917 83969025 268439892 0xfffffffff 8521760 8788065 7 [(352408896,6),(352407573,6),(352322901,6),(87381,6)] inpw_55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_55 : rs_55.all (fn_55 7) = true := by decide +kernel
lemma sub_55 : SubRefute 352408917 7 1 := prove_submat chk_55 (ball_cons sub_24 (ball_cons sub_23 (ball_cons sub_22 (ball_cons sub_9 (ball_nil))))) ok_55

def inpw_56 : List W := [⟨0x27,0xfff,0xc30c30c3,0xf3c,0xc30c3f3c,0x0,0x0,0x0⟩,⟨0x27000,0x3f000,0x71c71c71c,0x23000,0x71c72371c,0x0,0x0,0x0⟩,⟨0x9c0000000,0xffffc0000,0x820820820,0x7df7c0000,0x7df7e0820,0x0,0x0,0x0⟩,⟨0x40001001,0xfc003f,0x104104104,0xec003b,0x104ec413b,0x0,0x0,0x0⟩,⟨0x80002002,0x3f000fc0,0x208208208,0x37000dc0,0x237208dc8,0x0,0x0,0x0⟩,⟨0x100004004,0xfc003f000,0x41041041,0xf8003e000,0xf8107e041,0x0,0x0,0x0⟩,⟨0x800020020,0x0,0xcb2cb2cb2,0x0,0xcb2cb2cb2,0x0,0x0,0x0⟩]
abbrev fn_56 (k : ℕ) (s : St) : Bool := !noptF 41876090919 7516209155 34359881764 0xfffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_56 : List St := (inpw_56.sublists.filter (okRoot 0xfffffffff 0 0 5)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_56 : checkNode 41876090919 7516209155 34359881764 0xfffffffff 0 0 5 [] inpw_56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_56 : rs_56.all (fn_56 5) = true := by decide +kernel
lemma sub_56 : SubRefute 41876090919 5 1 := prove_submat chk_56 (ball_nil) ok_56

lemma sub_57 : SubRefute 11980845 6 1 :=
  permSubRefuteBy [(30,31),(30,32),(30,35),(30,34),(24,25),(24,26),(24,29),(24,28),(18,19),(18,20),(18,23),(18,22),(3,15),(3,9),(0,13),(0,8),(0,5),(0,16),(0,6),(0,1),(0,14),(0,11),(0,4),(0,12),(0,7),(0,2),(0,17),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_58 : SubRefute 11983680 5 1 :=
  permSubRefuteBy [(0,18),(1,19),(2,20),(3,22),(4,21),(5,23),(9,10),(15,16),(27,28),(33,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_48

lemma sub_59 : SubRefute 14110773 6 1 :=
  permSubRefuteBy [(30,31),(30,32),(30,35),(30,33),(30,34),(24,25),(24,26),(24,29),(24,27),(24,28),(1,14),(1,11),(1,21),(1,4),(1,12),(1,7),(1,20),(1,5),(1,15),(1,10),(1,18),(0,13),(0,8),(0,23),(0,3),(0,16),(0,6),(0,19),(0,2),(0,17),(0,9),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_60 : SubRefute 14945913 6 1 :=
  permSubRefuteBy [(2,5),(8,11),(14,17),(20,23),(26,29),(32,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_51

lemma sub_61 : SubRefute 15175737 6 1 :=
  permSubRefuteBy [(2,5),(6,12),(7,13),(8,17),(9,15),(10,16),(11,14),(20,23),(26,29),(32,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_51

lemma sub_62 : SubRefute 15441978 6 1 :=
  permSubRefuteBy [(2,5),(6,12),(7,13),(8,17),(9,15),(10,16),(11,14),(20,23),(26,29),(32,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_63 : SubRefute 119304199 6 1 :=
  permSubRefuteBy [(17,30),(11,31),(6,13),(5,32),(5,23),(5,33),(5,29),(5,34),(3,26),(3,22),(2,20),(2,21),(2,27),(2,28),(2,4),(1,8),(1,19),(1,9),(1,25),(1,10),(0,14),(0,18),(0,15),(0,24),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma sub_64 : SubRefute 221565760 6 1 :=
  permSubRefuteBy [(17,33),(17,29),(17,34),(15,27),(15,28),(15,16),(11,32),(9,26),(9,10),(9,14),(5,30),(5,23),(5,31),(4,12),(4,21),(4,25),(3,24),(3,22),(3,13),(2,6),(2,20),(2,7),(0,18),(0,19),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma sub_65 : SubRefute 369190294 7 1 :=
  permSubRefuteBy [(0,1),(6,7),(12,13),(18,19),(24,25),(30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_55

lemma sub_66 : SubRefute 374956054 7 1 :=
  permSubRefuteBy [(0,1),(6,19),(7,18),(8,20),(9,21),(10,22),(11,23),(12,13),(24,25),(30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_55

lemma sub_67 : SubRefute 391905303 6 1 :=
  permSubRefuteBy [(30,34),(30,31),(30,33),(17,29),(15,24),(15,16),(15,25),(14,26),(12,28),(12,13),(12,27),(5,23),(5,11),(2,20),(2,8),(0,22),(0,7),(0,3),(0,18),(0,10),(0,1),(0,21),(0,6),(0,4),(0,19),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma sub_68 : SubRefute 443129882 6 1 :=
  permSubRefuteBy [(30,33),(30,32),(24,27),(24,26),(11,23),(11,17),(10,22),(10,16),(9,20),(9,12),(8,18),(8,15),(7,19),(7,13),(6,21),(6,14),(0,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_54

lemma sub_69 : SubRefute 477216796 6 1 :=
  permSubRefuteBy [(23,30),(17,33),(12,21),(5,34),(5,29),(5,31),(5,11),(5,32),(3,16),(3,27),(3,13),(3,9),(3,14),(2,4),(2,28),(2,25),(2,7),(2,8),(1,10),(1,26),(0,22),(0,24),(0,19),(0,6),(0,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma sub_70 : SubRefute 486658077 6 1 :=
  permSubRefuteBy [(0,14),(1,8),(3,26),(4,20),(5,32),(6,13),(9,25),(10,19),(11,31),(15,24),(16,18),(17,30),(21,28),(23,34),(29,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma sub_71 : SubRefute 822287473 6 1 :=
  permSubRefuteBy [(7,17),(7,30),(7,9),(7,23),(7,31),(7,15),(7,18),(6,11),(6,35),(6,33),(6,21),(6,19),(6,13),(6,12),(2,4),(2,28),(2,26),(1,16),(1,24),(1,8),(1,5),(1,34),(1,27),(1,20),(0,10),(0,29),(0,32),(0,3),(0,22),(0,25),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_46

lemma sub_72 : SubRefute 872631604 6 1 :=
  permSubRefuteBy [(17,30),(17,21),(12,18),(12,23),(12,35),(12,33),(12,15),(5,34),(5,27),(5,13),(5,6),(5,20),(3,16),(3,24),(3,19),(3,11),(3,32),(2,4),(2,28),(2,25),(2,7),(2,8),(1,10),(1,26),(0,22),(0,29),(0,31),(0,9),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_73 : SubRefute 886259764 6 1 :=
  permSubRefuteBy [(3,16),(3,24),(3,7),(3,20),(3,5),(3,34),(3,27),(3,13),(3,18),(3,11),(3,32),(2,4),(2,28),(2,25),(2,19),(2,23),(2,35),(2,33),(2,15),(2,12),(2,6),(2,8),(0,10),(0,26),(0,1),(0,22),(0,29),(0,31),(0,21),(0,17),(0,30),(0,9),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_74 : SubRefute 889195893 5 1 :=
  permSubRefuteBy [(21,23),(21,35),(21,33),(15,18),(15,17),(15,30),(3,22),(3,29),(3,31),(3,9),(3,20),(3,5),(3,34),(3,27),(3,19),(3,11),(3,32),(2,4),(2,28),(2,25),(2,7),(2,8),(1,10),(1,26),(0,16),(0,24),(0,13),(0,6),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_50

lemma sub_75 : SubRefute 1006882560 6 1 :=
  permSubRefuteBy [(3,14),(3,10),(3,18),(3,29),(3,33),(3,13),(3,4),(3,20),(3,11),(3,30),(3,25),(1,2),(1,8),(1,6),(1,24),(1,27),(1,15),(1,16),(1,22),(1,23),(1,35),(1,31),(0,26),(0,9),(0,12),(0,28),(0,21),(0,17),(0,34),(0,19),(0,5),(0,32),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma sub_76 : SubRefute 1022361660 5 1 :=
  permSubRefuteBy [(19,23),(19,35),(19,31),(13,21),(13,17),(13,33),(3,16),(3,27),(3,12),(3,9),(3,14),(2,4),(2,28),(2,24),(2,6),(2,8),(1,22),(1,29),(1,30),(1,7),(1,20),(1,5),(1,34),(1,25),(1,18),(1,11),(1,32),(0,10),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_50

lemma sub_77 : SubRefute 7518056455 6 1 :=
  permSubRefuteBy [(6,13),(3,32),(3,23),(3,27),(3,34),(3,5),(3,26),(3,22),(2,20),(2,21),(2,33),(2,35),(2,29),(2,28),(2,4),(1,8),(1,19),(1,9),(1,31),(1,11),(1,25),(1,10),(0,14),(0,18),(0,15),(0,30),(0,17),(0,24),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma sub_78 : SubRefute 20406076627 6 1 :=
  permSubRefuteBy [(24,30),(25,31),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_54

lemma sub_79 : SubRefute 23622411670 7 1 :=
  permSubRefuteBy [(0,1),(6,7),(12,13),(18,19),(24,31),(25,30),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_55

lemma sub_80 : SubRefute 23628177430 7 1 :=
  permSubRefuteBy [(0,1),(6,19),(7,18),(8,20),(9,21),(10,22),(11,23),(12,13),(24,31),(25,30),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_55

lemma sub_81 : SubRefute 31138633536 6 1 :=
  permSubRefuteBy [(15,16),(15,22),(15,18),(15,30),(15,35),(15,29),(15,27),(12,34),(12,23),(12,24),(12,33),(12,17),(12,28),(12,21),(4,20),(4,6),(4,31),(4,5),(4,26),(4,9),(4,13),(1,2),(1,8),(1,7),(0,32),(0,11),(0,25),(0,3),(0,14),(0,10),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_53

lemma sub_82 : SubRefute 41886314496 5 1 :=
  permSubRefuteBy [(3,32),(3,22),(3,11),(3,25),(3,15),(3,30),(3,4),(3,8),(3,19),(3,17),(3,24),(1,14),(1,18),(1,5),(1,26),(1,21),(1,35),(1,28),(1,9),(1,31),(1,16),(1,6),(0,2),(0,20),(0,23),(0,29),(0,27),(0,33),(0,34),(0,10),(0,7),(0,13),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_49

lemma sub_83 : SubRefute 54774205632 6 1 :=
  permSubRefuteBy [(10,22),(8,23),(8,9),(8,18),(7,19),(6,20),(6,11),(6,21),(5,33),(5,24),(5,14),(4,34),(4,28),(4,16),(3,30),(3,26),(3,17),(2,35),(2,27),(2,12),(1,31),(1,25),(1,13),(0,32),(0,29),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_84 : SubRefute 57982279734 6 1 :=
  permSubRefuteBy [(5,15),(5,8),(5,35),(5,27),(5,20),(4,13),(4,10),(4,31),(4,28),(4,19),(3,14),(3,11),(3,33),(3,26),(3,23),(2,17),(2,9),(2,32),(2,29),(2,21),(1,16),(1,7),(1,34),(1,25),(1,22),(0,12),(0,6),(0,30),(0,24),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_85 : SubRefute 62159818752 6 1 :=
  permSubRefuteBy [(5,14),(5,29),(5,8),(5,35),(5,20),(4,12),(4,28),(4,6),(4,34),(4,18),(3,15),(3,27),(3,9),(3,33),(3,21),(2,17),(2,26),(2,11),(2,32),(2,23),(1,13),(1,25),(1,7),(1,31),(1,19),(0,16),(0,24),(0,10),(0,30),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

lemma sub_86 : SubRefute 62292467712 6 1 :=
  permSubRefuteBy [(20,23),(4,34),(4,28),(4,10),(4,16),(3,33),(3,27),(3,9),(3,15),(2,35),(2,26),(2,11),(2,14),(2,5),(2,32),(2,29),(2,8),(2,17),(1,31),(1,25),(1,7),(1,13),(0,30),(0,24),(0,6),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_52

lemma sub_87 : SubRefute 64440238140 5 1 :=
  permSubRefuteBy [(17,35),(17,29),(14,32),(14,26),(12,34),(12,27),(12,13),(12,30),(12,28),(12,15),(12,31),(12,24),(12,16),(12,33),(12,25),(5,23),(5,11),(2,20),(2,8),(0,22),(0,9),(0,1),(0,18),(0,10),(0,3),(0,19),(0,6),(0,4),(0,21),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_48

lemma sub_88 : SubRefute 65431146240 6 1 :=
  permSubRefuteBy [(15,27),(12,28),(12,14),(12,29),(12,13),(12,24),(12,16),(12,26),(12,17),(12,25),(3,9),(3,33),(3,21),(0,10),(0,32),(0,23),(0,1),(0,6),(0,34),(0,20),(0,5),(0,7),(0,30),(0,22),(0,2),(0,11),(0,31),(0,18),(0,4),(0,8),(0,35),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_47

def inpw_89 : List W := [⟨0x3d,0x3ffff,0xe070381c0e07,0x3f1f8,0xe070381ff1f8,0x0,0x0,0x0⟩,⟨0xf40,0xffffc0000,0x70381c0e07038,0xe3f1c0000,0x7038e3f1c7038,0x0,0x0,0x0⟩,⟨0xf40000,0x3ffff000000000,0x381c0e070381c0,0x7e3f000000000,0x7e3fe070381c0,0x0,0x0,0x0⟩,⟨0x40041,0x1ff0000001ff,0x1008040201008,0x1f70000001f7,0x11f70402011f7,0x0,0x0,0x0⟩,⟨0x100104,0x0,0xa25128944a251,0x0,0xa25128944a251,0x0,0x0,0x0⟩,⟨0x200208,0x7fffe00,0x10080402010080,0x5fefe00,0x10080405fefe80,0x0,0x0,0x0⟩,⟨0x400410,0x3fe00ff8000000,0x402010080402,0x3fa00fe8000000,0x3fa02fe8080402,0x0,0x0,0x0⟩,⟨0x800820,0x0,0x24924924924924,0x0,0x24924924924924,0x0,0x0,0x0⟩]
abbrev fn_89 (k : ℕ) (s : St) : Bool := !noptF 15994749 4457993 11536756 0x3fffffffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_89 : List St := (inpw_89.sublists.filter (okRoot 0x3fffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_89 : checkNode 15994749 4457993 11536756 0x3fffffffffffff 0 0 6 [] inpw_89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_89 : rs_89.all (fn_89 6) = true := by decide +kernel
lemma sub_89 : SubRefute 15994749 6 1 := prove_submat chk_89 (ball_nil) ok_89

def inpw_90 : List W := [⟨0x7c0,0x3fff,0xe1c3870e1c387,0x3c78,0xe1c3870e1fc78,0x0,0x0,0x0⟩,⟨0x7c0000,0xfffc000,0x70e1c3870e1c38,0x8f1c000,0x70e1c388f1dc38,0x0,0x0,0x0⟩,⟨0x1f000000,0xfffffff0000000,0x81020408102040,0x7efdfbf0000000,0x7efdfbf8102040,0x0,0x0,0x0⟩,⟨0x1040040,0x7f01fc000,0x2040810204081,0x7e01f8000,0x2040fe03f8081,0x0,0x0,0x0⟩,⟨0x2080080,0x3f800000000,0x142850a142850a,0x3a800000000,0x142ba8a142850a,0x0,0x0,0x0⟩,⟨0x4100100,0x1fc0000000000,0x2850a142850a14,0x1ac0000000000,0x29aca142850a14,0x0,0x0,0x0⟩,⟨0x8200200,0xfe00000000007f,0x40810204081020,0xbe00000000005f,0xbe81020408105f,0x0,0x0,0x0⟩,⟨0x10400400,0xfe03f80,0x81020408102040,0x7e01f80,0x81020407f01fc0,0x0,0x0,0x0⟩]
abbrev fn_90 (k : ℕ) (s : St) : Bool := !noptF 528222144 256116224 272105920 0xffffffffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_90 : List St := (inpw_90.sublists.filter (okRoot 0xffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_90 : checkNode 528222144 256116224 272105920 0xffffffffffffff 0 0 7 [] inpw_90 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_90 : rs_90.all (fn_90 7) = true := by decide +kernel
lemma sub_90 : SubRefute 528222144 7 1 := prove_submat chk_90 (ball_nil) ok_90

lemma sub_91 : SubRefute 1039404864 7 1 :=
  permSubRefuteBy [(31,32),(31,35),(25,26),(25,29),(19,20),(19,23),(13,14),(13,17),(7,8),(7,11),(1,2),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_90

def inpw_92 : List W := [⟨0x39,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0x0,0x0,0x0⟩,⟨0xe40,0xffff0000,0xc0c0c0c0c0c0c0c,0xf3f30000,0xc0c0c0cf3f30c0c,0x0,0x0,0x0⟩,⟨0x39000,0xffff00000000,0x3030303030303030,0xcfcf00000000,0x3030cfcf30303030,0x0,0x0,0x0⟩,⟨0xe40000,0xffff000000000000,0xc0c0c0c0c0c0c0c0,0x3f3f000000000000,0x3f3fc0c0c0c0c0c0,0x0,0x0,0x0⟩,⟨0x41041,0xff0000000000ff,0x1414141414141414,0xeb0000000000eb,0x14eb1414141414eb,0x0,0x0,0x0⟩,⟨0x208208,0xff00ffff00,0x4040404040404040,0xbf00bfbf00,0x404040bf40bfbf40,0x0,0x0,0x0⟩,⟨0x410410,0xff00ff00ff000000,0x101010101010101,0xfe00fe00fe000000,0xfe01fe01fe010101,0x0,0x0,0x0⟩,⟨0x820820,0x0,0xaaaaaaaaaaaaaaaa,0x0,0xaaaaaaaaaaaaaaaa,0x0,0x0,0x0⟩]
abbrev fn_92 (k : ℕ) (s : St) : Bool := !noptF 15179385 4556297 10623088 0xffffffffffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_92 : List St := (inpw_92.sublists.filter (okRoot 0xffffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_92 : checkNode 15179385 4556297 10623088 0xffffffffffffffff 0 0 6 [] inpw_92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_92 : rs_92.all (fn_92 6) = true := by decide +kernel
lemma sub_92 : SubRefute 15179385 6 1 := prove_submat chk_92 (ball_nil) ok_92

def inpw_93 : List W := [⟨0xf,0x3ffff,0x41041041041041,0x3efbe,0x4104104107efbe,0x0,0x0,0x0⟩,⟨0xf000,0x3ffc0000,0x186186186186186,0x39e40000,0x1861861b9e46186,0x0,0x0,0x0⟩,⟨0x3c0000,0xfc0000000,0xe38e38e38e38e38,0x1c0000000,0xe38e381f8e38e38,0x0,0x0,0x0⟩,⟨0xf000000,0xffffff000000000,0x0,0xffffff000000000,0xffffff000000000,0x0,0x0,0x0⟩,⟨0x1041001,0x3ffc000003f,0x82082082082082,0x3df4000003d,0x820bdf420820bd,0x0,0x0,0x0⟩,⟨0x2082002,0xfc0000000fc0,0x30c30c30c30c30c,0xcc0000000cc0,0x30cccc30c30cccc,0x0,0x0,0x0⟩,⟨0x4104004,0x3f000000fc0000,0x451451451451451,0x2e000000b80000,0x46e451451b91451,0x0,0x0,0x0⟩,⟨0x8208008,0xfc000003f03f000,0x820820820820820,0x7c000001f01f000,0x7e082081f81f820,0x0,0x0,0x0⟩]
abbrev fn_93 (k : ℕ) (s : St) : Bool := !noptF 255651855 251969547 3682308 0xfffffffffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_93 : List St := (inpw_93.sublists.filter (okRoot 0xfffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_93 : checkNode 255651855 251969547 3682308 0xfffffffffffffff 0 0 7 [] inpw_93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_93 : rs_93.all (fn_93 7) = true := by decide +kernel
lemma sub_93 : SubRefute 255651855 7 1 := prove_submat chk_93 (ball_nil) ok_93

def inpw_94 : List W := [⟨0x3c0,0xff,0x707070707070707,0xf8,0x7070707070707f8,0x0,0x0,0x0⟩,⟨0xf000,0xffff00,0x1818181818181818,0xe7e700,0x1818181818e7e718,0x0,0x0,0x0⟩,⟨0x3c0000,0xff000000,0xe0e0e0e0e0e0e0e0,0x1f000000,0xe0e0e0e01fe0e0e0,0x0,0x0,0x0⟩,⟨0xf000000,0xffffffff00000000,0x0,0xffffffff00000000,0xffffffff00000000,0x0,0x0,0x0⟩,⟨0x1041040,0xffff000000,0x909090909090909,0xf6f6000000,0x90909f6f6090909,0x0,0x0,0x0⟩,⟨0x2082080,0xff0000000000,0x3232323232323232,0xcd0000000000,0x3232cd3232323232,0x0,0x0,0x0⟩,⟨0x4104100,0xff00000000ff00,0x4444444444444444,0xbb00000000bb00,0x44bb44444444bb44,0x0,0x0,0x0⟩,⟨0x8208200,0xff00000000ff00ff,0x8080808080808080,0x7f000000007f007f,0x7f808080807f807f,0x0,0x0,0x0⟩]
abbrev fn_94 (k : ℕ) (s : St) : Bool := !noptF 255652800 251970048 3682752 0xffffffffffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_94 : List St := (inpw_94.sublists.filter (okRoot 0xffffffffffffffff 0 0 6)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_94 : checkNode 255652800 251970048 3682752 0xffffffffffffffff 0 0 6 [] inpw_94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_94 : rs_94.all (fn_94 6) = true := by decide +kernel
lemma sub_94 : SubRefute 255652800 6 1 := prove_submat chk_94 (ball_nil) ok_94

def w95_0 : W := ⟨0x17,0xffff,0x303030303030303,0xfcfc,0x30303030303fcfc,0x1040000,0x0,0x1040000⟩
def w95_1 : W := ⟨0x5c0,0xff0000,0x1c1c1c1c1c1c1c1c,0xe30000,0x1c1c1c1c1ce31c1c,0x1000000001,0x0,0x1000000001⟩
def w95_2 : W := ⟨0x5c0000,0xffff000000,0x6060606060606060,0x9f9f000000,0x6060609f9f606060,0x40001000,0x0,0x40001000⟩
def w95_3 : W := ⟨0x17000000,0xffffff0000000000,0x8080808080808080,0x7f7f7f0000000000,0x7f7f7f8080808080,0x40,0x0,0x40⟩
def w95_4 : W := ⟨0x1040041,0xff00ff0000ff,0x404040404040404,0xfb00fb0000fb,0x404fb04fb0404fb,0x40000001,0x0,0x40000001⟩
def w95_5 : W := ⟨0x2080082,0xff00000000ff00,0x2828282828282828,0xd700000000d700,0x28d728282828d728,0x1001000,0x0,0x1001000⟩
def w95_6 : W := ⟨0x4100104,0xff00000000000000,0x5151515151515151,0xae00000000000000,0xae51515151515151,0x40040,0x0,0x40040⟩
def w95_7 : W := ⟨0x10400410,0xff00ff0000,0x8282828282828282,0x7d007d0000,0x8282827d827d8282,0x0,0x0,0x0⟩
def inpw_95 : List W := [w95_0,w95_1,w95_2,w95_3,w95_4,w95_5,w95_6,w95_7]
abbrev fn_95 (k : ℕ) (s : St) : Bool := !noptF 391906775 121897987 270008788 0xffffffffffffffff 2233928386592 k 1 s.ls s.pz s.ws
abbrev rs_95 : List St := (inpw_95.sublists.filter (okRoot 0xffffffffffffffff 2233928386592 2304829434018 8)).map (fun l => ⟨0, Nat.sub 2304829434018 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_95 : checkNode 391906775 121897987 270008788 0xffffffffffffffff 2233928386592 2304829434018 8 [(374865942,6),(4981971,6),(352322901,6),(323749056,6),(357827904,6),(369100182,6),(391905303,7)] inpw_95 = true := by decide +kernel
def st95_119 : St := ⟨0,0x20820820860,[w95_0,w95_1,w95_2,w95_4,w95_5,w95_6]⟩
def st95_123 : St := ⟨0,0x20860821820,[w95_0,w95_1,w95_3,w95_4,w95_5,w95_6]⟩
def st95_125 : St := ⟨0,0x21820820821,[w95_0,w95_2,w95_3,w95_4,w95_5,w95_6]⟩
def st95_126 : St := ⟨0,0x20821860820,[w95_1,w95_2,w95_3,w95_4,w95_5,w95_6]⟩
def st95_127 : St := ⟨0,0x20820820820,[w95_0,w95_1,w95_2,w95_3,w95_4,w95_5,w95_6]⟩
def st95_183 : St := ⟨0,0x208208608a0,[w95_0,w95_1,w95_2,w95_4,w95_5,w95_7]⟩
def st95_187 : St := ⟨0,0x20860861860,[w95_0,w95_1,w95_3,w95_4,w95_5,w95_7]⟩
def st95_189 : St := ⟨0,0x21820860861,[w95_0,w95_2,w95_3,w95_4,w95_5,w95_7]⟩
def st95_190 : St := ⟨0,0x208218a0860,[w95_1,w95_2,w95_3,w95_4,w95_5,w95_7]⟩
def st95_191 : St := ⟨0,0x20820860860,[w95_0,w95_1,w95_2,w95_3,w95_4,w95_5,w95_7]⟩
def st95_215 : St := ⟨0,0x20821821860,[w95_0,w95_1,w95_2,w95_4,w95_6,w95_7]⟩
def st95_219 : St := ⟨0,0x20861822820,[w95_0,w95_1,w95_3,w95_4,w95_6,w95_7]⟩
def st95_221 : St := ⟨0,0x21821821821,[w95_0,w95_2,w95_3,w95_4,w95_6,w95_7]⟩
def st95_222 : St := ⟨0,0x20822861820,[w95_1,w95_2,w95_3,w95_4,w95_6,w95_7]⟩
def st95_223 : St := ⟨0,0x20821821820,[w95_0,w95_1,w95_2,w95_3,w95_4,w95_6,w95_7]⟩
def st95_231 : St := ⟨0,0x20860820861,[w95_0,w95_1,w95_2,w95_5,w95_6,w95_7]⟩
def st95_235 : St := ⟨0,0x208a0821821,[w95_0,w95_1,w95_3,w95_5,w95_6,w95_7]⟩
def st95_237 : St := ⟨0,0x21860820822,[w95_0,w95_2,w95_3,w95_5,w95_6,w95_7]⟩
def st95_238 : St := ⟨0,0x20861860821,[w95_1,w95_2,w95_3,w95_5,w95_6,w95_7]⟩
def st95_239 : St := ⟨0,0x20860820821,[w95_0,w95_1,w95_2,w95_3,w95_5,w95_6,w95_7]⟩
def st95_247 : St := ⟨0,0x20820820860,[w95_0,w95_1,w95_2,w95_4,w95_5,w95_6,w95_7]⟩
def st95_251 : St := ⟨0,0x20860821820,[w95_0,w95_1,w95_3,w95_4,w95_5,w95_6,w95_7]⟩
def st95_253 : St := ⟨0,0x21820820821,[w95_0,w95_2,w95_3,w95_4,w95_5,w95_6,w95_7]⟩
def st95_254 : St := ⟨0,0x20821860820,[w95_1,w95_2,w95_3,w95_4,w95_5,w95_6,w95_7]⟩
def st95_255 : St := ⟨0,0x20820820820,[w95_0,w95_1,w95_2,w95_3,w95_4,w95_5,w95_6,w95_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_95 : rs_95 = [st95_119,st95_123,st95_125,st95_126,st95_127,st95_183,st95_187,st95_189,st95_190,st95_191,st95_215,st95_219,st95_221,st95_222,st95_223,st95_231,st95_235,st95_237,st95_238,st95_239,st95_247,st95_251,st95_253,st95_254,st95_255] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_119 : fn_95 8 st95_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_123 : fn_95 8 st95_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_125 : fn_95 8 st95_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_126 : fn_95 8 st95_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_127 : fn_95 8 st95_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_183 : fn_95 8 st95_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_187 : fn_95 8 st95_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_189 : fn_95 8 st95_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_190 : fn_95 8 st95_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_191 : fn_95 8 st95_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_215 : fn_95 8 st95_215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_219 : fn_95 8 st95_219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_221 : fn_95 8 st95_221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_222 : fn_95 8 st95_222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_223 : fn_95 8 st95_223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_231 : fn_95 8 st95_231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_235 : fn_95 8 st95_235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_237 : fn_95 8 st95_237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_238 : fn_95 8 st95_238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_239 : fn_95 8 st95_239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_247 : fn_95 8 st95_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_251 : fn_95 8 st95_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_253 : fn_95 8 st95_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_254 : fn_95 8 st95_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st95_255 : fn_95 8 st95_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_95 : rs_95.all (fn_95 8) = true := by
  rw [table_95]
  simp only [List.all_cons, List.all_nil, job_st95_119,job_st95_123,job_st95_125,job_st95_126,job_st95_127,job_st95_183,job_st95_187,job_st95_189,job_st95_190,job_st95_191,job_st95_215,job_st95_219,job_st95_221,job_st95_222,job_st95_223,job_st95_231,job_st95_235,job_st95_237,job_st95_238,job_st95_239,job_st95_247,job_st95_251,job_st95_253,job_st95_254,job_st95_255, Bool.and_self]
lemma sub_95 : SubRefute 391906775 8 1 := prove_submat chk_95 (ball_cons sub_29 (ball_cons sub_15 (ball_cons sub_22 (ball_cons sub_21 (ball_cons sub_25 (ball_cons sub_27 (ball_cons sub_67 (ball_nil)))))))) ok_95

def w96_0 : W := ⟨0x1d,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x0,0x0,0x0⟩
def w96_1 : W := ⟨0x740,0xfff000,0x30c30c30c30c30c,0xcf3000,0x30c30c30ccf330c,0x40,0x0,0x40⟩
def w96_2 : W := ⟨0x1d000,0x3ffff000000,0x410410410410410,0x2fbef000000,0x41042fbef410410,0x0,0x0,0x0⟩
def w96_3 : W := ⟨0x1d000000,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x1000,0x0,0x1000⟩
def w96_4 : W := ⟨0x1001041,0xfc000000003f,0x514514514514514,0xac000000002b,0x514ad451451452b,0x0,0x0,0x0⟩
def w96_5 : W := ⟨0x4004104,0x3f00003f000000,0x249249249249249,0x36000036000000,0x276249276249249,0x0,0x0,0x0⟩
def w96_6 : W := ⟨0x8008208,0xfc0000fc003ffc0,0x0,0xfc0000fc003ffc0,0xfc0000fc003ffc0,0x1,0x0,0x1⟩
def w96_7 : W := ⟨0x10010410,0x3f000fc0000,0x8a28a28a28a28a2,0x1d000740000,0x8a289d8a27628a2,0x0,0x0,0x0⟩
def inpw_96 : List W := [w96_0,w96_1,w96_2,w96_3,w96_4,w96_5,w96_6,w96_7]
abbrev fn_96 (k : ℕ) (s : St) : Bool := !noptF 486659933 218220041 268439892 0xfffffffffffffff 133152 k 1 s.ls s.pz s.ws
abbrev rs_96 : List St := (inpw_96.sublists.filter (okRoot 0xfffffffffffffff 133152 137312 8)).map (fun l => ⟨0, Nat.sub 137312 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_96 : checkNode 486659933 218220041 268439892 0xfffffffffffffff 133152 137312 8 [(352408917,8),(486658077,7),(120669,7)] inpw_96 = true := by decide +kernel
def st96_183 : St := ⟨0,0x21820,[w96_0,w96_1,w96_2,w96_4,w96_5,w96_7]⟩
def st96_187 : St := ⟨0,0x20820,[w96_0,w96_1,w96_3,w96_4,w96_5,w96_7]⟩
def st96_189 : St := ⟨0,0x20860,[w96_0,w96_2,w96_3,w96_4,w96_5,w96_7]⟩
def st96_190 : St := ⟨0,0x20820,[w96_1,w96_2,w96_3,w96_4,w96_5,w96_7]⟩
def st96_191 : St := ⟨0,0x20820,[w96_0,w96_1,w96_2,w96_3,w96_4,w96_5,w96_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_96 : rs_96 = [st96_183,st96_187,st96_189,st96_190,st96_191] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st96_183 : fn_96 8 st96_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st96_187 : fn_96 8 st96_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st96_189 : fn_96 8 st96_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st96_190 : fn_96 8 st96_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st96_191 : fn_96 8 st96_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_96 : rs_96.all (fn_96 8) = true := by
  rw [table_96]
  simp only [List.all_cons, List.all_nil, job_st96_183,job_st96_187,job_st96_189,job_st96_190,job_st96_191, Bool.and_self]
lemma sub_96 : SubRefute 486659933 8 1 := prove_submat chk_96 (ball_cons sub_55 (ball_cons sub_70 (ball_cons sub_47 (ball_nil)))) ok_96

def w97_0 : W := ⟨0x1d,0xfff,0xc30c30c30c30c3,0xf3c,0xc30c30c30c3f3c,0x40000001,0x0,0x40000001⟩
def w97_1 : W := ⟨0x1d000,0x3ffff000,0x104104104104104,0x3befb000,0x10410413befb104,0x40,0x0,0x40⟩
def w97_2 : W := ⟨0x740000,0x3ffc0000000,0x618618618618618,0x279c0000000,0x6186279d8618618,0x1000040000,0x0,0x1000040000⟩
def w97_3 : W := ⟨0x1d000000,0xffffc0000000000,0x820820820820820,0x7df7c0000000000,0x7df7e0820820820,0x1001000,0x0,0x1001000⟩
def w97_4 : W := ⟨0x1041001,0xfc0fc000003f,0x104104104104104,0xec0ec000003b,0x104ec4ec410413b,0x40,0x0,0x40⟩
def w97_5 : W := ⟨0x4104004,0x3f00000003f000,0x249249249249249,0x36000000036000,0x276249249276249,0x1000001,0x0,0x1000001⟩
def w97_6 : W := ⟨0x8208008,0xfc0000000fc0fc0,0x410410410410410,0xbc0000000bc0bc0,0xbd0410410bd0bd0,0x40040000,0x0,0x40040000⟩
def w97_7 : W := ⟨0x10410010,0x3f03f000000,0x8a28a28a28a28a2,0x1d01d000000,0x8a289d89d8a28a2,0x1000,0x0,0x1000⟩
def inpw_97 : List W := [w97_0,w97_1,w97_2,w97_3,w97_4,w97_5,w97_6,w97_7]
abbrev fn_97 (k : ℕ) (s : St) : Bool := !noptF 494260253 222674953 271585300 0xfffffffffffffff 2233928386592 k 1 s.ls s.pz s.ws
abbrev rs_97 : List St := (inpw_97.sublists.filter (okRoot 0xfffffffffffffff 2233928386592 2304829434018 8)).map (fun l => ⟨0, Nat.sub 2304829434018 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_97 : checkNode 494260253 222674953 271585300 0xfffffffffffffff 2233928386592 2304829434018 8 [(426086400,6),(477102108,6),(3461133,6),(352407573,6),(6656025,6),(357912576,6),(486658077,7)] inpw_97 = true := by decide +kernel
def st97_119 : St := ⟨0,0x20821822820,[w97_0,w97_1,w97_2,w97_4,w97_5,w97_6]⟩
def st97_123 : St := ⟨0,0x21820861820,[w97_0,w97_1,w97_3,w97_4,w97_5,w97_6]⟩
def st97_125 : St := ⟨0,0x20820821860,[w97_0,w97_2,w97_3,w97_4,w97_5,w97_6]⟩
def st97_126 : St := ⟨0,0x20860821821,[w97_1,w97_2,w97_3,w97_4,w97_5,w97_6]⟩
def st97_127 : St := ⟨0,0x20820821820,[w97_0,w97_1,w97_2,w97_3,w97_4,w97_5,w97_6]⟩
def st97_183 : St := ⟨0,0x20861861820,[w97_0,w97_1,w97_2,w97_4,w97_5,w97_7]⟩
def st97_187 : St := ⟨0,0x218608a0820,[w97_0,w97_1,w97_3,w97_4,w97_5,w97_7]⟩
def st97_189 : St := ⟨0,0x20860860860,[w97_0,w97_2,w97_3,w97_4,w97_5,w97_7]⟩
def st97_190 : St := ⟨0,0x208a0860821,[w97_1,w97_2,w97_3,w97_4,w97_5,w97_7]⟩
def st97_191 : St := ⟨0,0x20860860820,[w97_0,w97_1,w97_2,w97_3,w97_4,w97_5,w97_7]⟩
def st97_215 : St := ⟨0,0x20822821821,[w97_0,w97_1,w97_2,w97_4,w97_6,w97_7]⟩
def st97_219 : St := ⟨0,0x21821860821,[w97_0,w97_1,w97_3,w97_4,w97_6,w97_7]⟩
def st97_221 : St := ⟨0,0x20821820861,[w97_0,w97_2,w97_3,w97_4,w97_6,w97_7]⟩
def st97_222 : St := ⟨0,0x20861820822,[w97_1,w97_2,w97_3,w97_4,w97_6,w97_7]⟩
def st97_223 : St := ⟨0,0x20821820821,[w97_0,w97_1,w97_2,w97_3,w97_4,w97_6,w97_7]⟩
def st97_231 : St := ⟨0,0x20821821860,[w97_0,w97_1,w97_2,w97_5,w97_6,w97_7]⟩
def st97_235 : St := ⟨0,0x21820860860,[w97_0,w97_1,w97_3,w97_5,w97_6,w97_7]⟩
def st97_237 : St := ⟨0,0x208208208a0,[w97_0,w97_2,w97_3,w97_5,w97_6,w97_7]⟩
def st97_238 : St := ⟨0,0x20860820861,[w97_1,w97_2,w97_3,w97_5,w97_6,w97_7]⟩
def st97_239 : St := ⟨0,0x20820820860,[w97_0,w97_1,w97_2,w97_3,w97_5,w97_6,w97_7]⟩
def st97_247 : St := ⟨0,0x20821821820,[w97_0,w97_1,w97_2,w97_4,w97_5,w97_6,w97_7]⟩
def st97_251 : St := ⟨0,0x21820860820,[w97_0,w97_1,w97_3,w97_4,w97_5,w97_6,w97_7]⟩
def st97_253 : St := ⟨0,0x20820820860,[w97_0,w97_2,w97_3,w97_4,w97_5,w97_6,w97_7]⟩
def st97_254 : St := ⟨0,0x20860820821,[w97_1,w97_2,w97_3,w97_4,w97_5,w97_6,w97_7]⟩
def st97_255 : St := ⟨0,0x20820820820,[w97_0,w97_1,w97_2,w97_3,w97_4,w97_5,w97_6,w97_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_97 : rs_97 = [st97_119,st97_123,st97_125,st97_126,st97_127,st97_183,st97_187,st97_189,st97_190,st97_191,st97_215,st97_219,st97_221,st97_222,st97_223,st97_231,st97_235,st97_237,st97_238,st97_239,st97_247,st97_251,st97_253,st97_254,st97_255] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_119 : fn_97 8 st97_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_123 : fn_97 8 st97_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_125 : fn_97 8 st97_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_126 : fn_97 8 st97_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_127 : fn_97 8 st97_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_183 : fn_97 8 st97_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_187 : fn_97 8 st97_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_189 : fn_97 8 st97_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_190 : fn_97 8 st97_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_191 : fn_97 8 st97_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_215 : fn_97 8 st97_215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_219 : fn_97 8 st97_219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_221 : fn_97 8 st97_221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_222 : fn_97 8 st97_222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_223 : fn_97 8 st97_223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_231 : fn_97 8 st97_231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_235 : fn_97 8 st97_235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_237 : fn_97 8 st97_237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_238 : fn_97 8 st97_238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_239 : fn_97 8 st97_239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_247 : fn_97 8 st97_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_251 : fn_97 8 st97_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_253 : fn_97 8 st97_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_254 : fn_97 8 st97_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st97_255 : fn_97 8 st97_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_97 : rs_97.all (fn_97 8) = true := by
  rw [table_97]
  simp only [List.all_cons, List.all_nil, job_st97_119,job_st97_123,job_st97_125,job_st97_126,job_st97_127,job_st97_183,job_st97_187,job_st97_189,job_st97_190,job_st97_191,job_st97_215,job_st97_219,job_st97_221,job_st97_222,job_st97_223,job_st97_231,job_st97_235,job_st97_237,job_st97_238,job_st97_239,job_st97_247,job_st97_251,job_st97_253,job_st97_254,job_st97_255, Bool.and_self]
lemma sub_97 : SubRefute 494260253 8 1 := prove_submat chk_97 (ball_cons sub_33 (ball_cons sub_36 (ball_cons sub_12 (ball_cons sub_23 (ball_cons sub_17 (ball_cons sub_26 (ball_cons sub_70 (ball_nil)))))))) ok_97

def w98_0 : W := ⟨0x1e,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x0,0x0,0x0⟩
def w98_1 : W := ⟨0x1e000,0x7ffffc000,0x408102040810204,0x7bf7ec000,0x4081027bf7ec204,0x1000,0x0,0x1000⟩
def w98_2 : W := ⟨0x780000,0x3f800000000,0x3870e1c3870e1c38,0x23800000000,0x3870e23b870e1c38,0x0,0x0,0x0⟩
def w98_3 : W := ⟨0x1e000000,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0x0,0x0,0x0⟩
def w98_4 : W := ⟨0x2082002,0x1fc000000007f,0xc183060c183060c,0x1cc0000000073,0xc19cc60c1830673,0x1000,0x0,0x1000⟩
def w98_5 : W := ⟨0x4104004,0xfe0000001fc000,0x1122448912244891,0xdc0000001b8000,0x11dc4489123b8891,0x40,0x0,0x40⟩
def w98_6 : W := ⟨0x8208008,0x7f0000000fe03f80,0x2040810204081020,0x5f0000000be02f80,0x5f4081020be82fa0,0x1,0x0,0x1⟩
def w98_7 : W := ⟨0x10410010,0x3fff0000000,0x42850a142850a142,0x1ebd0000000,0x428509ebd850a142,0x0,0x0,0x0⟩
def inpw_98 : List W := [w98_0,w98_1,w98_2,w98_3,w98_4,w98_5,w98_6,w98_7]
abbrev fn_98 (k : ℕ) (s : St) : Bool := !noptF 511303710 239190026 272113684 0x7fffffffffffffff 133152 k 1 s.ls s.pz s.ws
abbrev rs_98 : List St := (inpw_98.sublists.filter (okRoot 0x7fffffffffffffff 133152 141408 8)).map (fun l => ⟨0, Nat.sub 141408 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_98 : checkNode 511303710 239190026 272113684 0x7fffffffffffffff 133152 141408 8 [(374956054,8),(443129882,7),(477102108,6)] inpw_98 = true := by decide +kernel
def st98_183 : St := ⟨0,0x20820,[w98_0,w98_1,w98_2,w98_4,w98_5,w98_7]⟩
def st98_187 : St := ⟨0,0x20820,[w98_0,w98_1,w98_3,w98_4,w98_5,w98_7]⟩
def st98_189 : St := ⟨0,0x21820,[w98_0,w98_2,w98_3,w98_4,w98_5,w98_7]⟩
def st98_190 : St := ⟨0,0x20820,[w98_1,w98_2,w98_3,w98_4,w98_5,w98_7]⟩
def st98_191 : St := ⟨0,0x20820,[w98_0,w98_1,w98_2,w98_3,w98_4,w98_5,w98_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_98 : rs_98 = [st98_183,st98_187,st98_189,st98_190,st98_191] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st98_183 : fn_98 8 st98_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st98_187 : fn_98 8 st98_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st98_189 : fn_98 8 st98_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st98_190 : fn_98 8 st98_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st98_191 : fn_98 8 st98_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_98 : rs_98.all (fn_98 8) = true := by
  rw [table_98]
  simp only [List.all_cons, List.all_nil, job_st98_183,job_st98_187,job_st98_189,job_st98_190,job_st98_191, Bool.and_self]
lemma sub_98 : SubRefute 511303710 8 1 := prove_submat chk_98 (ball_cons sub_66 (ball_cons sub_68 (ball_cons sub_36 (ball_nil)))) ok_98

def w99_0 : W := ⟨0x35,0x1ff,0x1c0e070381c0e07,0x1f8,0x1c0e070381c0ff8,0x1000,0x0,0x1000⟩
def w99_1 : W := ⟨0xd40,0x3fe00,0xe070381c0e07038,0x38e00,0xe070381c0e38e38,0x0,0x0,0x0⟩
def w99_2 : W := ⟨0x35000,0xffffc0000,0x30180c06030180c0,0x9fcfc0000,0x30180c09fcfd80c0,0x0,0x0,0x0⟩
def w99_3 : W := ⟨0x35000000,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0x0,0x0,0x0⟩
def w99_4 : W := ⟨0x1001041,0x1ff0000001ff,0x1209048241209048,0x1b70000001b7,0x12091b72412091b7,0x1000,0x0,0x1000⟩
def w99_5 : W := ⟨0x4004104,0x3fe00007fc0000,0x442211088442211,0x3dc00007b80000,0x47dc1108fb82211,0x40,0x0,0x40⟩
def w99_6 : W := ⟨0x10010410,0xff803fe00,0x40a05028140a0502,0x7e801fa00,0x40a05027ec09fb02,0x0,0x0,0x0⟩
def w99_7 : W := ⟨0x20020820,0x7fc0000000000000,0x29148a45229148a4,0x56c0000000000000,0x56d48a45229148a4,0x1,0x0,0x1⟩
def inpw_99 : List W := [w99_0,w99_1,w99_2,w99_3,w99_4,w99_5,w99_6,w99_7]
abbrev fn_99 (k : ℕ) (s : St) : Bool := !noptF 889412981 620839937 268573044 0x7fffffffffffffff 133152 k 1 s.ls s.pz s.ws
abbrev rs_99 : List St := (inpw_99.sublists.filter (okRoot 0x7fffffffffffffff 133152 141408 8)).map (fun l => ⟨0, Nat.sub 141408 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_99 : checkNode 889412981 620839937 268573044 0x7fffffffffffffff 133152 141408 8 [(352408917,8),(822287473,7),(872631552,6)] inpw_99 = true := by decide +kernel
def st99_119 : St := ⟨0,0x20820,[w99_0,w99_1,w99_2,w99_4,w99_5,w99_6]⟩
def st99_123 : St := ⟨0,0x20820,[w99_0,w99_1,w99_3,w99_4,w99_5,w99_6]⟩
def st99_125 : St := ⟨0,0x20820,[w99_0,w99_2,w99_3,w99_4,w99_5,w99_6]⟩
def st99_126 : St := ⟨0,0x21820,[w99_1,w99_2,w99_3,w99_4,w99_5,w99_6]⟩
def st99_127 : St := ⟨0,0x20820,[w99_0,w99_1,w99_2,w99_3,w99_4,w99_5,w99_6]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_99 : rs_99 = [st99_119,st99_123,st99_125,st99_126,st99_127] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st99_119 : fn_99 8 st99_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st99_123 : fn_99 8 st99_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st99_125 : fn_99 8 st99_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st99_126 : fn_99 8 st99_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st99_127 : fn_99 8 st99_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_99 : rs_99.all (fn_99 8) = true := by
  rw [table_99]
  simp only [List.all_cons, List.all_nil, job_st99_119,job_st99_123,job_st99_125,job_st99_126,job_st99_127, Bool.and_self]
lemma sub_99 : SubRefute 889412981 8 1 := prove_submat chk_99 (ball_cons sub_55 (ball_cons sub_71 (ball_cons sub_40 (ball_nil)))) ok_99

def inpw_100 : List W := [⟨0x39,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x0,0x0,0x0⟩,⟨0xe40,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0x0,0x0,0x0⟩,⟨0x39000,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,0x0,0x0,0x0⟩,⟨0x39000000,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0x0,0x0,0x0⟩,⟨0x1001041,0x1fc000000007f,0x142850a142850a14,0x1ac000000006b,0x1429aca142850a6b,0x0,0x0,0x0⟩,⟨0x8008208,0xfe0007f01fff80,0x0,0xfe0007f01fff80,0xfe0007f01fff80,0x0,0x0,0x0⟩,⟨0x10010410,0x3f80fe00000,0x4183060c183060c1,0x1f007c00000,0x418305f417d060c1,0x0,0x0,0x0⟩,⟨0x20020820,0x7f00000000000000,0x2a54a952a54a952a,0x5500000000000000,0x5554a952a54a952a,0x0,0x0,0x0⟩]
abbrev fn_100 (k : ℕ) (s : St) : Bool := !noptF 956538489 687965705 268572784 0x7fffffffffffffff 0 k 1 s.ls s.pz s.ws
abbrev rs_100 : List St := (inpw_100.sublists.filter (okRoot 0x7fffffffffffffff 0 0 7)).map (fun l => ⟨0, Nat.sub 0 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_100 : checkNode 956538489 687965705 268572784 0x7fffffffffffffff 0 0 7 [] inpw_100 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_100 : rs_100.all (fn_100 7) = true := by decide +kernel
lemma sub_100 : SubRefute 956538489 7 1 := prove_submat chk_100 (ball_nil) ok_100

def w101_0 : W := ⟨0x39,0x3fff,0x3060c183060c183,0x3e7c,0x3060c183060fe7c,0x0,0x0,0x0⟩
def w101_1 : W := ⟨0xe40,0xfffc000,0xc183060c183060c,0xe7cc000,0xc183060ce7cc60c,0x1000,0x0,0x1000⟩
def w101_2 : W := ⟨0xe40000,0x3fff0000000,0x3060c183060c1830,0x27cf0000000,0x3060c27cf60c1830,0x40,0x0,0x40⟩
def w101_3 : W := ⟨0x39000000,0x7ffffc0000000000,0x4081020408102040,0x3f7efc0000000000,0x3f7efe0408102040,0x1,0x0,0x1⟩
def w101_4 : W := ⟨0x1040041,0x1fc07f000007f,0x408102040810204,0x1ec07b000007b,0x409ec27b081027b,0x1000,0x0,0x1000⟩
def w101_5 : W := ⟨0x8200208,0xfe0000001fff80,0x1020408102040810,0xde0000001bf780,0x10de4081021bf790,0x40,0x0,0x40⟩
def w101_6 : W := ⟨0x10400410,0x3f80fe00000,0x4183060c183060c1,0x1f007c00000,0x418305f417d060c1,0x0,0x0,0x0⟩
def w101_7 : W := ⟨0x20800820,0x7f00000000000000,0x2a54a952a54a952a,0x5500000000000000,0x5554a952a54a952a,0x1,0x0,0x1⟩
def inpw_101 : List W := [w101_0,w101_1,w101_2,w101_3,w101_4,w101_5,w101_6,w101_7]
abbrev fn_101 (k : ℕ) (s : St) : Bool := !noptF 971247225 692323849 278923376 0x7fffffffffffffff 133152 k 1 s.ls s.pz s.ws
abbrev rs_101 : List St := (inpw_101.sublists.filter (okRoot 0x7fffffffffffffff 133152 141474 8)).map (fun l => ⟨0, Nat.sub 141474 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_101 : checkNode 971247225 692323849 278923376 0x7fffffffffffffff 133152 141474 8 [(6555225,6),(822086769,6),(954204216,6)] inpw_101 = true := by decide +kernel
def st101_119 : St := ⟨0,0x20822,[w101_0,w101_1,w101_2,w101_4,w101_5,w101_6]⟩
def st101_123 : St := ⟨0,0x20861,[w101_0,w101_1,w101_3,w101_4,w101_5,w101_6]⟩
def st101_125 : St := ⟨0,0x21821,[w101_0,w101_2,w101_3,w101_4,w101_5,w101_6]⟩
def st101_126 : St := ⟨0,0x20821,[w101_1,w101_2,w101_3,w101_4,w101_5,w101_6]⟩
def st101_127 : St := ⟨0,0x20821,[w101_0,w101_1,w101_2,w101_3,w101_4,w101_5,w101_6]⟩
def st101_183 : St := ⟨0,0x20821,[w101_0,w101_1,w101_2,w101_4,w101_5,w101_7]⟩
def st101_187 : St := ⟨0,0x20860,[w101_0,w101_1,w101_3,w101_4,w101_5,w101_7]⟩
def st101_189 : St := ⟨0,0x21820,[w101_0,w101_2,w101_3,w101_4,w101_5,w101_7]⟩
def st101_190 : St := ⟨0,0x20820,[w101_1,w101_2,w101_3,w101_4,w101_5,w101_7]⟩
def st101_191 : St := ⟨0,0x20820,[w101_0,w101_1,w101_2,w101_3,w101_4,w101_5,w101_7]⟩
def st101_215 : St := ⟨0,0x20861,[w101_0,w101_1,w101_2,w101_4,w101_6,w101_7]⟩
def st101_219 : St := ⟨0,0x208a0,[w101_0,w101_1,w101_3,w101_4,w101_6,w101_7]⟩
def st101_221 : St := ⟨0,0x21860,[w101_0,w101_2,w101_3,w101_4,w101_6,w101_7]⟩
def st101_222 : St := ⟨0,0x20860,[w101_1,w101_2,w101_3,w101_4,w101_6,w101_7]⟩
def st101_223 : St := ⟨0,0x20860,[w101_0,w101_1,w101_2,w101_3,w101_4,w101_6,w101_7]⟩
def st101_231 : St := ⟨0,0x21821,[w101_0,w101_1,w101_2,w101_5,w101_6,w101_7]⟩
def st101_235 : St := ⟨0,0x21860,[w101_0,w101_1,w101_3,w101_5,w101_6,w101_7]⟩
def st101_237 : St := ⟨0,0x22820,[w101_0,w101_2,w101_3,w101_5,w101_6,w101_7]⟩
def st101_238 : St := ⟨0,0x21820,[w101_1,w101_2,w101_3,w101_5,w101_6,w101_7]⟩
def st101_239 : St := ⟨0,0x21820,[w101_0,w101_1,w101_2,w101_3,w101_5,w101_6,w101_7]⟩
def st101_247 : St := ⟨0,0x20821,[w101_0,w101_1,w101_2,w101_4,w101_5,w101_6,w101_7]⟩
def st101_251 : St := ⟨0,0x20860,[w101_0,w101_1,w101_3,w101_4,w101_5,w101_6,w101_7]⟩
def st101_253 : St := ⟨0,0x21820,[w101_0,w101_2,w101_3,w101_4,w101_5,w101_6,w101_7]⟩
def st101_254 : St := ⟨0,0x20820,[w101_1,w101_2,w101_3,w101_4,w101_5,w101_6,w101_7]⟩
def st101_255 : St := ⟨0,0x20820,[w101_0,w101_1,w101_2,w101_3,w101_4,w101_5,w101_6,w101_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_101 : rs_101 = [st101_119,st101_123,st101_125,st101_126,st101_127,st101_183,st101_187,st101_189,st101_190,st101_191,st101_215,st101_219,st101_221,st101_222,st101_223,st101_231,st101_235,st101_237,st101_238,st101_239,st101_247,st101_251,st101_253,st101_254,st101_255] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_119 : fn_101 8 st101_119 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_123 : fn_101 8 st101_123 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_125 : fn_101 8 st101_125 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_126 : fn_101 8 st101_126 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_127 : fn_101 8 st101_127 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_183 : fn_101 8 st101_183 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_187 : fn_101 8 st101_187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_189 : fn_101 8 st101_189 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_190 : fn_101 8 st101_190 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_191 : fn_101 8 st101_191 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_215 : fn_101 8 st101_215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_219 : fn_101 8 st101_219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_221 : fn_101 8 st101_221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_222 : fn_101 8 st101_222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_223 : fn_101 8 st101_223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_231 : fn_101 8 st101_231 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_235 : fn_101 8 st101_235 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_237 : fn_101 8 st101_237 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_238 : fn_101 8 st101_238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_239 : fn_101 8 st101_239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_247 : fn_101 8 st101_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_251 : fn_101 8 st101_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_253 : fn_101 8 st101_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_254 : fn_101 8 st101_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st101_255 : fn_101 8 st101_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_101 : rs_101.all (fn_101 8) = true := by
  rw [table_101]
  simp only [List.all_cons, List.all_nil, job_st101_119,job_st101_123,job_st101_125,job_st101_126,job_st101_127,job_st101_183,job_st101_187,job_st101_189,job_st101_190,job_st101_191,job_st101_215,job_st101_219,job_st101_221,job_st101_222,job_st101_223,job_st101_231,job_st101_235,job_st101_237,job_st101_238,job_st101_239,job_st101_247,job_st101_251,job_st101_253,job_st101_254,job_st101_255, Bool.and_self]
lemma sub_101 : SubRefute 971247225 8 1 := prove_submat chk_101 (ball_cons sub_13 (ball_cons sub_38 (ball_cons sub_42 (ball_nil)))) ok_101

def inpw_102 : List W := [⟨0x27,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1000,0x0,0x1000⟩,⟨0x27000,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x0,0x0,0x0⟩,⟨0x9c0000,0xff8000000,0x381c0e070381c0e0,0x8f8000000,0x381c0e08fb81c0e0,0x40000,0x0,0x40000⟩,⟨0x9c0000000,0x7ffffff000000000,0x4020100804020100,0x3fdfeff000000000,0x3fdfeff804020100,0x40,0x0,0x40⟩,⟨0x40041001,0x1ffff80001ff,0x100804020100804,0x1fbfd80001fb,0x1009fbfd81009fb,0x0,0x0,0x0⟩,⟨0x80082002,0x3fe0000003fe00,0xa05028140a05028,0x3ae0000003ae00,0xa3ae28140a3ae28,0x0,0x0,0x0⟩,⟨0x100104004,0x7fc0000007fc0000,0x1048241209048241,0x6f80000006f80000,0x6f8824120ef88241,0x0,0x0,0x0⟩,⟨0x800820020,0x0,0x64b2592c964b2592,0x0,0x64b2592c964b2592,0x41,0x0,0x41⟩]
abbrev fn_102 (k : ℕ) (s : St) : Bool := !noptF 41886314535 7516471299 34369843236 0x7fffffffffffffff 8521760 k 1 s.ls s.pz s.ws
abbrev rs_102 : List St := (inpw_102.sublists.filter (okRoot 0x7fffffffffffffff 8521760 8788064 7)).map (fun l => ⟨0, Nat.sub 8788064 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_102 : checkNode 41886314535 7516471299 34369843236 0x7fffffffffffffff 8521760 8788064 7 [(7518056455,7),(1863687,6),(41886314496,6),(41876090919,6)] inpw_102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_102 : rs_102.all (fn_102 7) = true := by decide +kernel
lemma sub_102 : SubRefute 41886314535 7 1 := prove_submat chk_102 (ball_cons sub_77 (ball_cons sub_14 (ball_cons sub_82 (ball_cons sub_56 (ball_nil))))) ok_102

def inpw_103 : List W := [⟨0x33,0x3ffff,0xc06030180c0603,0x3f9fc,0xc06030180ff9fc,0x1,0x0,0x1⟩,⟨0xcc0,0x7fc0000,0x70381c0e070381c,0x78c0000,0x70381c0e78c381c,0x0,0x0,0x0⟩,⟨0xcc0000,0x1ffff8000000,0x180c06030180c060,0x19fcf8000000,0x180c19fcf980c060,0x0,0x0,0x0⟩,⟨0xcc0000000,0x7fffe00000000000,0x6030180c06030180,0x1fcfe00000000000,0x1fcff80c06030180,0x0,0x0,0x0⟩,⟨0x40040041,0x3fe00ff80001ff,0x100804020100804,0x3f600fd80001fb,0x13f604fd81009fb,0x0,0x0,0x0⟩,⟨0x80080082,0x7fc000000003fe00,0xa05028140a05028,0x75c000000003ae00,0x75c5028140a3ae28,0x0,0x0,0x0⟩,⟨0x400400410,0x1ff007fc0000,0x205028140a050281,0x17e005f80000,0x205037e40df90281,0x0,0x0,0x0⟩,⟨0x800800820,0x0,0x54aa552a954aa552,0x0,0x54aa552a954aa552,0x40,0x0,0x40⟩]
abbrev fn_103 (k : ℕ) (s : St) : Bool := !noptF 54774205683 3225682947 51548522736 0x7fffffffffffffff 2080 k 1 s.ls s.pz s.ws
abbrev rs_103 : List St := (inpw_103.sublists.filter (okRoot 0x7fffffffffffffff 2080 2080 7)).map (fun l => ⟨0, Nat.sub 2080 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_103 : checkNode 54774205683 3225682947 51548522736 0x7fffffffffffffff 2080 2080 7 [(54774205632,7),(20406076627,7)] inpw_103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_103 : rs_103.all (fn_103 7) = true := by decide +kernel
lemma sub_103 : SubRefute 54774205683 7 1 := prove_submat chk_103 (ball_cons sub_83 (ball_cons sub_78 (ball_nil))) ok_103

lemma sub_104 : SubRefute 6125015 8 1 :=
  permSubRefuteBy [(5,8),(5,19),(5,27),(5,34),(2,20),(2,21),(2,33),(2,35),(2,11),(2,7),(2,25),(2,28),(2,4),(1,26),(1,22),(1,3),(1,32),(1,23),(1,9),(1,31),(1,29),(1,10),(0,14),(0,18),(0,15),(0,30),(0,17),(0,6),(0,13),(0,24),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_99

lemma sub_105 : SubRefute 7722845 8 1 :=
  permSubRefuteBy [(32,35),(30,33),(30,34),(17,26),(14,29),(13,25),(12,27),(12,16),(12,24),(12,15),(12,28),(4,6),(4,21),(3,10),(3,18),(2,11),(2,20),(2,5),(2,8),(2,23),(1,7),(1,19),(0,9),(0,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_101

lemma sub_106 : SubRefute 494143325 8 1 :=
  permSubRefuteBy [(2,5),(8,11),(14,17),(20,23),(26,29),(32,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_101

lemma sub_107 : SubRefute 494262080 8 1 :=
  permSubRefuteBy [(0,10),(1,7),(2,8),(3,9),(4,6),(5,11),(12,28),(13,25),(14,26),(15,27),(16,24),(17,29),(18,22),(30,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_97

lemma sub_108 : SubRefute 511182750 8 1 :=
  permSubRefuteBy [(0,3),(6,21),(7,19),(8,20),(9,18),(10,22),(11,23),(12,15),(24,27),(30,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_109 : SubRefute 869010675 8 1 :=
  permSubRefuteBy [(32,35),(32,33),(26,29),(26,27),(20,23),(20,21),(14,17),(14,15),(8,11),(8,9),(2,5),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_110 : SubRefute 906194358 8 1 :=
  permSubRefuteBy [(0,1),(6,7),(12,13),(18,19),(24,25),(30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_99

lemma sub_111 : SubRefute 920346678 8 1 :=
  permSubRefuteBy [(0,1),(6,19),(7,18),(8,20),(9,21),(10,22),(11,23),(12,13),(24,25),(30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_99

lemma sub_112 : SubRefute 971477049 8 1 :=
  permSubRefuteBy [(6,12),(7,13),(8,14),(9,15),(10,16),(11,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_101

lemma sub_113 : SubRefute 973319866 7 1 :=
  permSubRefuteBy [(0,1),(6,7),(12,13),(18,19),(24,25),(30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_100

lemma sub_114 : SubRefute 988520506 8 1 :=
  permSubRefuteBy [(32,35),(30,33),(26,29),(24,27),(10,22),(10,16),(8,23),(8,14),(8,11),(8,20),(8,17),(7,19),(7,13),(6,21),(6,12),(6,9),(6,18),(6,15),(2,5),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_115 : SubRefute 16110120975 7 1 :=
  permSubRefuteBy [(24,30),(25,31),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_93

lemma sub_116 : SubRefute 24702092759 8 1 :=
  permSubRefuteBy [(24,30),(25,31),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_117 : SubRefute 32220120990 8 1 :=
  permSubRefuteBy [(0,3),(6,21),(7,19),(8,20),(9,18),(10,22),(11,23),(12,15),(24,33),(25,31),(26,32),(27,30),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_118 : SubRefute 32220241950 8 1 :=
  permSubRefuteBy [(24,30),(25,31),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_98

lemma sub_119 : SubRefute 48330365760 7 1 :=
  permSubRefuteBy [(30,33),(30,31),(30,32),(24,27),(24,25),(24,26),(5,17),(5,23),(5,11),(4,16),(4,22),(4,10),(3,13),(3,20),(3,6),(2,12),(2,21),(2,7),(1,14),(1,18),(1,9),(0,15),(0,19),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_102

lemma sub_120 : SubRefute 54774411315 7 1 :=
  permSubRefuteBy [(6,12),(7,13),(8,14),(9,15),(10,16),(11,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_103

lemma sub_121 : SubRefute 57797729600 8 1 :=
  permSubRefuteBy [(24,26),(24,29),(24,27),(24,25),(6,8),(6,11),(6,9),(6,7),(4,34),(4,22),(4,16),(0,32),(0,23),(0,15),(0,1),(0,30),(0,20),(0,17),(0,3),(0,31),(0,18),(0,14),(0,5),(0,33),(0,19),(0,12),(0,2),(0,35),(0,21),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_122 : SubRefute 57811619840 8 1 :=
  permSubRefuteBy [(26,27),(20,21),(5,35),(5,11),(5,17),(4,34),(4,10),(4,16),(3,32),(3,9),(3,14),(2,33),(2,8),(2,15),(1,31),(1,7),(1,13),(0,30),(0,6),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_101

lemma sub_123 : SubRefute 58888252800 8 1 :=
  permSubRefuteBy [(24,26),(24,29),(24,27),(6,8),(6,11),(6,9),(5,33),(5,18),(5,14),(4,34),(4,22),(4,16),(3,30),(3,20),(3,17),(2,35),(2,21),(2,12),(1,31),(1,19),(1,13),(0,32),(0,23),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_124 : SubRefute 62174531136 8 1 :=
  permSubRefuteBy [(5,35),(5,17),(4,34),(4,16),(3,33),(3,15),(2,32),(2,14),(1,31),(1,13),(0,30),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_101

lemma sub_125 : SubRefute 63265546240 8 1 :=
  permSubRefuteBy [(26,29),(24,27),(4,34),(4,10),(4,22),(4,16),(2,35),(2,8),(2,23),(2,14),(2,5),(2,32),(2,11),(2,20),(2,17),(1,31),(1,7),(1,19),(1,13),(0,33),(0,6),(0,21),(0,12),(0,3),(0,30),(0,9),(0,18),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_95

lemma sub_126 : SubRefute 64440483900 7 1 :=
  permSubRefuteBy [(25,26),(25,28),(24,27),(7,8),(7,10),(6,9),(5,35),(5,17),(5,23),(3,30),(3,15),(3,18),(1,32),(1,16),(1,19),(1,2),(1,34),(1,13),(1,20),(1,4),(1,31),(1,14),(1,22),(0,33),(0,12),(0,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_102

def w127_0 : W := ⟨0x3d,0x3fffff,pn0,0x3fc7f8,pn1,0x40000,0x0,0x40000⟩
def w127_1 : W := ⟨0xf40,0xfffffc00000,pn2,0xf8ff1c00000,pn3,0x1001001000,0x0,0x1001001000⟩
def w127_2 : W := ⟨0x3d000,0x1ffffffff00000000000,pn4,0x1cff9ff3f00000000000,pn5,0x40000040,0x0,0x40000040⟩
def w127_3 : W := ⟨0xf40000,pn6,pn7,pn8,pn9,0x40000000000,0x0,0x40000000000⟩
def w127_4 : W := ⟨0x41041,pn10,pn11,pn12,pn13,0x40000000,0x0,0x40000000⟩
def w127_5 : W := ⟨0x104104,0x7ff00000000000,pn14,0x6ee00000000000,pn15,0x1040000040,0x0,0x1040000040⟩
def w127_6 : W := ⟨0x208208,0x3ff800001fffff800,pn16,0x2ff8000017feff800,pn17,0x40000001000,0x0,0x40000001000⟩
def w127_7 : W := ⟨0x410410,pn18,pn19,pn20,pn21,0x1040000,0x0,0x1040000⟩
def w127_8 : W := ⟨0x820820,0x0,pn22,0x0,pn22,0x1,0x0,0x1⟩
def inpw_127 : List W := [w127_0,w127_1,w127_2,w127_3,w127_4,w127_5,w127_6,w127_7,w127_8]
abbrev fn_127 (k : ℕ) (s : St) : Bool := !noptF 16244605 4572681 11671924 pn23 142971416741920 k 1 s.ls s.pz s.ws
abbrev rs_127 : List St := (inpw_127.sublists.filter (okRoot pn23 142971416741920 156307324545184 9)).map (fun l => ⟨0, Nat.sub 156307324545184 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_127 : checkNode 16244605 4572681 11671924 pn23 142971416741920 156307324545184 9 [(7722845,9),(14945913,7),(14110773,7),(11983680,6),(11980845,7),(14683704,5),(15175737,7),(220533,6)] inpw_127 = true := by decide +kernel
def st127_247 : St := ⟨0,0x8a0860860820,[w127_0,w127_1,w127_2,w127_4,w127_5,w127_6,w127_7]⟩
def st127_251 : St := ⟨0,0x8608a0860860,[w127_0,w127_1,w127_3,w127_4,w127_5,w127_6,w127_7]⟩
def st127_253 : St := ⟨0,0x861861861820,[w127_0,w127_2,w127_3,w127_4,w127_5,w127_6,w127_7]⟩
def st127_254 : St := ⟨0,0x8608608a0820,[w127_1,w127_2,w127_3,w127_4,w127_5,w127_6,w127_7]⟩
def st127_255 : St := ⟨0,0x860860860820,[w127_0,w127_1,w127_2,w127_3,w127_4,w127_5,w127_6,w127_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_127 : rs_127 = [st127_247,st127_251,st127_253,st127_254,st127_255] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st127_247 : fn_127 9 st127_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st127_251 : fn_127 9 st127_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st127_253 : fn_127 9 st127_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st127_254 : fn_127 9 st127_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st127_255 : fn_127 9 st127_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_127 : rs_127.all (fn_127 9) = true := by
  rw [table_127]
  simp only [List.all_cons, List.all_nil, job_st127_247,job_st127_251,job_st127_253,job_st127_254,job_st127_255, Bool.and_self]
lemma sub_127 : SubRefute 16244605 9 1 := prove_submat chk_127 (ball_cons sub_105 (ball_cons sub_60 (ball_cons sub_59 (ball_cons sub_58 (ball_cons sub_57 (ball_cons sub_20 (ball_cons sub_61 (ball_cons sub_48 (ball_nil))))))))) ok_127

def w128_0 : W := ⟨0x1d,0xffff,pn24,0xfcfc,pn25,pn26,0x0,pn26⟩
def w128_1 : W := ⟨0x740,0xffff0000,pn27,0xf3f30000,pn28,pn29,0x0,pn29⟩
def w128_2 : W := ⟨0x1d000,0xffffff00000000,pn30,0xefefef00000000,pn31,pn32,0x0,pn32⟩
def w128_3 : W := ⟨0x740000,0xffff00000000000000,pn33,0x9f9f00000000000000,pn34,pn35,0x0,pn35⟩
def w128_4 : W := ⟨0x1d000000,pn36,pn37,pn38,pn39,pn40,0x0,pn40⟩
def w128_5 : W := ⟨0x1041041,0xff00ff000000000000ff,pn41,0xeb00eb000000000000eb,pn42,pn43,0x0,pn43⟩
def w128_6 : W := ⟨0x4104104,pn44,pn45,pn46,pn47,pn48,0x0,pn48⟩
def w128_7 : W := ⟨0x8208208,pn49,pn50,pn51,pn52,pn53,0x0,pn53⟩
def w128_8 : W := ⟨0x10410410,0xff00ff0000ff000000,pn54,0x7d007d00007d000000,pn55,pn56,0x0,pn56⟩
def inpw_128 : List W := [w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8]
abbrev fn_128 (k : ℕ) (s : St) : Bool := !noptF 494262109 222676489 271585620 pn57 pn58 k 1 s.ls s.pz s.ws
abbrev rs_128 : List St := (inpw_128.sublists.filter (okRoot pn57 pn58 pn59 10)).map (fun l => ⟨0, Nat.sub pn59 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_128 : checkNode 494262109 222676489 271585620 pn57 pn58 pn59 10 [(494262080,9),(494260253,9),(494143325,9),(352408917,8),(7722845,9),(486659933,9),(426086400,6),(477103872,6),(352408896,6),(425985600,6),(6656025,6),(5591061,6),(221565760,7),(477216796,7),(357827904,6),(3461133,6),(357912576,6),(340870400,5),(419532825,5)] inpw_128 = true := by decide +kernel
def st128_239 : St := ⟨0,pn60,[w128_0,w128_1,w128_2,w128_3,w128_5,w128_6,w128_7]⟩
def st128_247 : St := ⟨0,pn61,[w128_0,w128_1,w128_2,w128_4,w128_5,w128_6,w128_7]⟩
def st128_251 : St := ⟨0,pn62,[w128_0,w128_1,w128_3,w128_4,w128_5,w128_6,w128_7]⟩
def st128_253 : St := ⟨0,pn63,[w128_0,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7]⟩
def st128_254 : St := ⟨0,pn64,[w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7]⟩
def st128_255 : St := ⟨0,pn65,[w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7]⟩
def st128_367 : St := ⟨0,pn66,[w128_0,w128_1,w128_2,w128_3,w128_5,w128_6,w128_8]⟩
def st128_375 : St := ⟨0,pn67,[w128_0,w128_1,w128_2,w128_4,w128_5,w128_6,w128_8]⟩
def st128_379 : St := ⟨0,pn68,[w128_0,w128_1,w128_3,w128_4,w128_5,w128_6,w128_8]⟩
def st128_381 : St := ⟨0,pn69,[w128_0,w128_2,w128_3,w128_4,w128_5,w128_6,w128_8]⟩
def st128_382 : St := ⟨0,pn70,[w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_8]⟩
def st128_383 : St := ⟨0,pn71,[w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_8]⟩
def st128_431 : St := ⟨0,pn72,[w128_0,w128_1,w128_2,w128_3,w128_5,w128_7,w128_8]⟩
def st128_439 : St := ⟨0,pn73,[w128_0,w128_1,w128_2,w128_4,w128_5,w128_7,w128_8]⟩
def st128_443 : St := ⟨0,pn74,[w128_0,w128_1,w128_3,w128_4,w128_5,w128_7,w128_8]⟩
def st128_445 : St := ⟨0,pn75,[w128_0,w128_2,w128_3,w128_4,w128_5,w128_7,w128_8]⟩
def st128_446 : St := ⟨0,pn76,[w128_1,w128_2,w128_3,w128_4,w128_5,w128_7,w128_8]⟩
def st128_447 : St := ⟨0,pn77,[w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_7,w128_8]⟩
def st128_463 : St := ⟨0,pn78,[w128_0,w128_1,w128_2,w128_3,w128_6,w128_7,w128_8]⟩
def st128_471 : St := ⟨0,pn79,[w128_0,w128_1,w128_2,w128_4,w128_6,w128_7,w128_8]⟩
def st128_475 : St := ⟨0,pn80,[w128_0,w128_1,w128_3,w128_4,w128_6,w128_7,w128_8]⟩
def st128_477 : St := ⟨0,pn81,[w128_0,w128_2,w128_3,w128_4,w128_6,w128_7,w128_8]⟩
def st128_478 : St := ⟨0,pn82,[w128_1,w128_2,w128_3,w128_4,w128_6,w128_7,w128_8]⟩
def st128_479 : St := ⟨0,pn83,[w128_0,w128_1,w128_2,w128_3,w128_4,w128_6,w128_7,w128_8]⟩
def st128_495 : St := ⟨0,pn84,[w128_0,w128_1,w128_2,w128_3,w128_5,w128_6,w128_7,w128_8]⟩
def st128_503 : St := ⟨0,pn85,[w128_0,w128_1,w128_2,w128_4,w128_5,w128_6,w128_7,w128_8]⟩
def st128_507 : St := ⟨0,pn86,[w128_0,w128_1,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8]⟩
def st128_509 : St := ⟨0,pn87,[w128_0,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8]⟩
def st128_510 : St := ⟨0,pn88,[w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8]⟩
def st128_511 : St := ⟨0,pn89,[w128_0,w128_1,w128_2,w128_3,w128_4,w128_5,w128_6,w128_7,w128_8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_128 : rs_128 = [st128_239,st128_247,st128_251,st128_253,st128_254,st128_255,st128_367,st128_375,st128_379,st128_381,st128_382,st128_383,st128_431,st128_439,st128_443,st128_445,st128_446,st128_447,st128_463,st128_471,st128_475,st128_477,st128_478,st128_479,st128_495,st128_503,st128_507,st128_509,st128_510,st128_511] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_239 : fn_128 10 st128_239 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_247 : fn_128 10 st128_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_251 : fn_128 10 st128_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_253 : fn_128 10 st128_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_254 : fn_128 10 st128_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_255 : fn_128 10 st128_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_367 : fn_128 10 st128_367 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_375 : fn_128 10 st128_375 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_379 : fn_128 10 st128_379 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_381 : fn_128 10 st128_381 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_382 : fn_128 10 st128_382 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_383 : fn_128 10 st128_383 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_431 : fn_128 10 st128_431 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_439 : fn_128 10 st128_439 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_443 : fn_128 10 st128_443 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_445 : fn_128 10 st128_445 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_446 : fn_128 10 st128_446 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_447 : fn_128 10 st128_447 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_463 : fn_128 10 st128_463 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_471 : fn_128 10 st128_471 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_475 : fn_128 10 st128_475 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_477 : fn_128 10 st128_477 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_478 : fn_128 10 st128_478 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_479 : fn_128 10 st128_479 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_495 : fn_128 10 st128_495 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_503 : fn_128 10 st128_503 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_507 : fn_128 10 st128_507 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_509 : fn_128 10 st128_509 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_510 : fn_128 10 st128_510 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st128_511 : fn_128 10 st128_511 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_128 : rs_128.all (fn_128 10) = true := by
  rw [table_128]
  simp only [List.all_cons, List.all_nil, job_st128_239,job_st128_247,job_st128_251,job_st128_253,job_st128_254,job_st128_255,job_st128_367,job_st128_375,job_st128_379,job_st128_381,job_st128_382,job_st128_383,job_st128_431,job_st128_439,job_st128_443,job_st128_445,job_st128_446,job_st128_447,job_st128_463,job_st128_471,job_st128_475,job_st128_477,job_st128_478,job_st128_479,job_st128_495,job_st128_503,job_st128_507,job_st128_509,job_st128_510,job_st128_511, Bool.and_self]
lemma sub_128 : SubRefute 494262109 10 1 := prove_submat chk_128 (ball_cons sub_107 (ball_cons sub_97 (ball_cons sub_106 (ball_cons sub_55 (ball_cons sub_105 (ball_cons sub_96 (ball_cons sub_33 (ball_cons sub_37 (ball_cons sub_24 (ball_cons sub_32 (ball_cons sub_17 (ball_cons sub_16 (ball_cons sub_64 (ball_cons sub_69 (ball_cons sub_25 (ball_cons sub_12 (ball_cons sub_26 (ball_cons sub_8 (ball_cons sub_30 (ball_nil)))))))))))))))))))) ok_128

def inpw_129 : List W := [⟨0x1f,0x7ffffff,pn90,0x7f3f9fc,pn91,0x0,0x0,0x0⟩,⟨0x7c0,0x1ffff8000000,pn92,0x1e3f18000000,pn93,0x0,0x0,0x0⟩,⟨0x7c0000,0x7fffe00000000000,pn94,0x47e3e00000000000,pn95,0x0,0x0,0x0⟩,⟨0x1f000000,pn96,pn97,pn98,pn99,0x0,0x0,0x0⟩,⟨0x1040041,0xff803fe000000001ff,pn100,0xfd803f6000000001fb,pn101,0x40,0x0,0x40⟩,⟨0x2080082,pn102,pn103,pn104,pn105,0x0,0x0,0x0⟩,⟨0x4100104,pn106,pn107,pn108,pn109,0x0,0x0,0x0⟩,⟨0x8200208,pn110,pn111,pn112,pn113,0x1,0x0,0x1⟩,⟨0x10400410,0x7fc01ff000000000,pn114,0x3f400fd000000000,pn115,0x0,0x0,0x0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_129 : SubRefute 528222175 9 1 := empty_submat 528222175 256116235 272105940 pn23 2080 2080 9 [(391906775,9),(511182750,9)] inpw_129 (by decide +kernel) (ball_cons sub_95 (ball_cons sub_108 (ball_nil))) (by decide +kernel)

def inpw_130 : List W := [⟨0x1f,0xffffff,pn24,0xfcfcfc,pn116,0x0,0x0,0x0⟩,⟨0x1f000,0xffffff000000,pn27,0xf3f3f3000000,pn117,0x0,0x0,0x0⟩,⟨0x7c0000,0xffff000000000000,pn118,0x8f8f000000000000,pn119,0x0,0x0,0x0⟩,⟨0x1f000000,pn120,pn37,pn121,pn122,0x0,0x0,0x0⟩,⟨0x1041001,0xff00ff0000000000ff,pn123,0xfb00fb0000000000fb,pn124,0x1,0x0,0x1⟩,⟨0x2082002,0xff00000000000000ff00,pn125,0xe700000000000000e700,pn126,0x40,0x0,0x40⟩,⟨0x4104004,pn127,pn128,pn129,pn130,0x0,0x0,0x0⟩,⟨0x8208008,pn131,pn50,pn132,pn133,0x0,0x0,0x0⟩,⟨0x10410010,0xff00ff0000000000,pn54,0x7d007d0000000000,pn134,0x0,0x0,0x0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_130 : SubRefute 528347167 9 1 := empty_submat 528347167 256229387 272117780 pn57 2080 2080 9 [(511303710,9),(494260253,9)] inpw_130 (by decide +kernel) (ball_cons sub_98 (ball_cons sub_97 (ball_nil))) (by decide +kernel)

def w131_0 : W := ⟨0x7c0,0x3ffff,pn135,0x3f1f8,pn136,0x40,0x0,0x40⟩
def w131_1 : W := ⟨0x1f000,0x1ffffffc0000,pn137,0x1e7f3f9c0000,pn138,0x40040000,0x0,0x40040000⟩
def w131_2 : W := ⟨0x7c0000,0x7fffe00000000000,pn94,0x47e3e00000000000,pn95,0x1000,0x0,0x1000⟩
def w131_3 : W := ⟨0x1f000000,pn96,pn97,pn98,pn99,0x0,0x0,0x0⟩
def w131_4 : W := ⟨0x1041040,0xff803fe00000000000,pn139,0xfb003ec00000000000,pn140,0x40001040,0x0,0x40001040⟩
def w131_5 : W := ⟨0x2082080,pn141,pn142,pn143,pn144,0x1,0x0,0x1⟩
def w131_6 : W := ⟨0x4104100,pn145,pn146,pn147,pn148,0x40040040,0x0,0x40040040⟩
def w131_7 : W := ⟨0x8208200,pn149,pn111,pn150,pn151,0x41000,0x0,0x41000⟩
def w131_8 : W := ⟨0x10410400,0x7fc01ff00003fe00,pn97,0x3fc00ff00001fe00,pn152,0x1000000,0x0,0x1000000⟩
def inpw_131 : List W := [w131_0,w131_1,w131_2,w131_3,w131_4,w131_5,w131_6,w131_7,w131_8]
abbrev fn_131 (k : ℕ) (s : St) : Bool := !noptF 528349120 256230912 272118208 pn23 34905131040 k 1 s.ls s.pz s.ws
abbrev rs_131 : List St := (inpw_131.sublists.filter (okRoot pn23 34905131040 38160709856 9)).map (fun l => ⟨0, Nat.sub 38160709856 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_131 : checkNode 528349120 256230912 272118208 pn23 34905131040 38160709856 9 [(494262080,9),(443129856,6),(369190272,6),(323749056,6),(255652800,7),(443025024,6)] inpw_131 = true := by decide +kernel
def st131_471 : St := ⟨0,0x821820820,[w131_0,w131_1,w131_2,w131_4,w131_6,w131_7,w131_8]⟩
def st131_475 : St := ⟨0,0x821821820,[w131_0,w131_1,w131_3,w131_4,w131_6,w131_7,w131_8]⟩
def st131_477 : St := ⟨0,0x861860820,[w131_0,w131_2,w131_3,w131_4,w131_6,w131_7,w131_8]⟩
def st131_478 : St := ⟨0,0x821820860,[w131_1,w131_2,w131_3,w131_4,w131_6,w131_7,w131_8]⟩
def st131_479 : St := ⟨0,0x821820820,[w131_0,w131_1,w131_2,w131_3,w131_4,w131_6,w131_7,w131_8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_131 : rs_131 = [st131_471,st131_475,st131_477,st131_478,st131_479] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st131_471 : fn_131 9 st131_471 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st131_475 : fn_131 9 st131_475 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st131_477 : fn_131 9 st131_477 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st131_478 : fn_131 9 st131_478 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st131_479 : fn_131 9 st131_479 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_131 : rs_131.all (fn_131 9) = true := by
  rw [table_131]
  simp only [List.all_cons, List.all_nil, job_st131_471,job_st131_475,job_st131_477,job_st131_478,job_st131_479, Bool.and_self]
lemma sub_131 : SubRefute 528349120 9 1 := prove_submat chk_131 (ball_cons sub_107 (ball_cons sub_35 (ball_cons sub_28 (ball_cons sub_21 (ball_cons sub_94 (ball_cons sub_34 (ball_nil))))))) ok_131

def w132_0 : W := ⟨0x39,0x3ffff,pn90,0x3f9fc,pn153,0x40001041001040000,0x0,0x40001041001040000⟩
def w132_1 : W := ⟨0xe40,0xffffc0000,pn154,0xf9fcc0000,pn155,0x40,0x0,0x40⟩
def w132_2 : W := ⟨0x39000,0x3ffff000000000,pn156,0x39fcf000000000,pn157,0x1,0x0,0x1⟩
def w132_3 : W := ⟨0xe40000,0xffffc0000000000000,pn158,0x9fcfc0000000000000,pn159,0x41001040041001000,0x0,0x41001040041001000⟩
def w132_4 : W := ⟨0x39000000,pn160,pn97,pn161,pn162,0x1040001040040000,0x0,0x1040001040040000⟩
def w132_5 : W := ⟨0x1041041,pn163,pn164,pn165,pn166,0x1000001000000,0x0,0x1000001000000⟩
def w132_6 : W := ⟨0x8208208,pn167,pn168,pn169,pn170,0x1001040000001000,0x0,0x1001040000001000⟩
def w132_7 : W := ⟨0x10410410,0xff803fe00ff8000000,pn171,0x7f001fc007f0000000,pn172,0x1000000000,0x0,0x1000000000⟩
def w132_8 : W := ⟨0x20820820,pn173,pn174,pn175,pn176,0x41000041040040000,0x0,0x41000041040040000⟩
def inpw_132 : List W := [w132_0,w132_1,w132_2,w132_3,w132_4,w132_5,w132_6,w132_7,w132_8]
abbrev fn_132 (k : ℕ) (s : St) : Bool := !noptF 971480697 692422153 279058544 pn23 pn177 k 1 s.ls s.pz s.ws
abbrev rs_132 : List St := (inpw_132.sublists.filter (okRoot pn23 pn177 pn178 9)).map (fun l => ⟨0, Nat.sub pn178 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_132 : checkNode 971480697 692422153 279058544 pn23 pn177 pn178 9 [(971247225,9),(971477049,9),(822287473,7),(6657600,5),(939757056,5),(104025,5),(2396736,4),(285283392,4),(805506048,4),(15179385,7),(70737,4),(419534400,5)] inpw_132 = true := by decide +kernel
def st132_249 : St := ⟨0,0x8a28618a28a18a0820,[w132_0,w132_3,w132_4,w132_5,w132_6,w132_7]⟩
def st132_377 : St := ⟨0,0x861861862861860820,[w132_0,w132_3,w132_4,w132_5,w132_6,w132_8]⟩
def st132_441 : St := ⟨0,0x8628628a1861861820,[w132_0,w132_3,w132_4,w132_5,w132_7,w132_8]⟩
def st132_473 : St := ⟨0,0x861862861862860820,[w132_0,w132_3,w132_4,w132_6,w132_7,w132_8]⟩
def st132_505 : St := ⟨0,0x861861861861860820,[w132_0,w132_3,w132_4,w132_5,w132_6,w132_7,w132_8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_132 : rs_132 = [st132_249,st132_377,st132_441,st132_473,st132_505] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st132_249 : fn_132 9 st132_249 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st132_377 : fn_132 9 st132_377 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st132_441 : fn_132 9 st132_441 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st132_473 : fn_132 9 st132_473 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st132_505 : fn_132 9 st132_505 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_132 : rs_132.all (fn_132 9) = true := by
  rw [table_132]
  simp only [List.all_cons, List.all_nil, job_st132_249,job_st132_377,job_st132_441,job_st132_473,job_st132_505, Bool.and_self]
lemma sub_132 : SubRefute 971480697 9 1 := prove_submat chk_132 (ball_cons sub_101 (ball_cons sub_112 (ball_cons sub_71 (ball_cons sub_18 (ball_cons sub_41 (ball_cons sub_10 (ball_cons sub_2 (ball_cons sub_3 (ball_cons sub_4 (ball_cons sub_92 (ball_cons sub_1 (ball_cons sub_31 (ball_nil))))))))))))) ok_132

def inpw_133 : List W := [⟨0x3d,0x3ffff,pn135,0x3f1f8,pn136,0x0,0x0,0x0⟩,⟨0xf40,0xffffc0000,pn179,0xe3f1c0000,pn180,0x0,0x0,0x0⟩,⟨0x3d000,0x7ffffff000000000,pn158,0x4fe7f3f000000000,pn181,0x0,0x0,0x0⟩,⟨0x3d000000,pn96,pn97,pn98,pn99,0x0,0x0,0x0⟩,⟨0x1001041,0xff80000000000001ff,pn182,0xdb80000000000001b7,pn183,0x0,0x0,0x0⟩,⟨0x4004104,pn184,pn185,pn186,pn187,0x0,0x0,0x0⟩,⟨0x8008208,pn188,0x0,pn188,pn188,0x1,0x0,0x1⟩,⟨0x10010410,0x7fc0000ff8000000,pn114,0x3f400007e8000000,pn189,0x0,0x0,0x0⟩,⟨0x20020820,pn173,pn190,pn191,pn192,0x40,0x0,0x40⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_133 : SubRefute 1023663997 9 1 := empty_submat 1023663997 755090953 268573044 pn23 2080 2080 9 [(889412981,9),(486659933,9)] inpw_133 (by decide +kernel) (ball_cons sub_99 (ball_cons sub_96 (ball_nil))) (by decide +kernel)

def w134_0 : W := ⟨0x3d,0xfffff,pn193,0xfe3f8,pn194,0x1041000,0x0,0x1041000⟩
def w134_1 : W := ⟨0xf40,0xfffff00000,pn195,0xf1fc700000,pn196,0x1001000000,0x0,0x1001000000⟩
def w134_2 : W := ⟨0xf40000,0xfffff0000000000,pn197,0x8fe3f0000000000,pn198,0x40040000,0x0,0x40040000⟩
def w134_3 : W := ⟨0x3d000000,pn199,pn200,pn201,pn202,0x1040000000000,0x0,0x1040000000000⟩
def w134_4 : W := ⟨0x1040041,0x3ff003ff00000003ff,pn203,0x3f7003f700000003f7,pn204,0x1001040000,0x0,0x1001040000⟩
def w134_5 : W := ⟨0x4100104,0xffc00000000000000000,pn205,0xeb800000000000000000,pn206,0x1,0x0,0x1⟩
def w134_6 : W := ⟨0x8200208,pn207,pn208,pn209,pn210,0x41040000,0x0,0x41040000⟩
def w134_7 : W := ⟨0x10400410,0xffc00ffc0000000,pn211,0x7f4007f40000000,pn212,0x40000000000,0x0,0x40000000000⟩
def w134_8 : W := ⟨0x20800820,pn213,pn214,pn215,pn216,0x40000000040,0x0,0x40000000040⟩
def inpw_134 : List W := [w134_0,w134_1,w134_2,w134_3,w134_4,w134_5,w134_6,w134_7,w134_8]
abbrev fn_134 (k : ℕ) (s : St) : Bool := !noptF 1039404925 759432713 279972212 pn217 9150170671482912 k 1 s.ls s.pz s.ws
abbrev rs_134 : List St := (inpw_134.sublists.filter (okRoot pn217 9150170671482912 9730922275805216 9)).map (fun l => ⟨0, Nat.sub 9730922275805216 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_134 : checkNode 1039404925 759432713 279972212 pn217 9150170671482912 9730922275805216 9 [(971247225,9),(494143325,9),(1039404864,8),(872418560,4),(886046720,4),(889195893,6),(1022361660,6),(3408717,5),(15994749,7)] inpw_134 = true := by decide +kernel
def st134_215 : St := ⟨0,0x228e1861860820,[w134_0,w134_1,w134_2,w134_4,w134_6,w134_7]⟩
def st134_219 : St := ⟨0,0x218a18a18a0820,[w134_0,w134_1,w134_3,w134_4,w134_6,w134_7]⟩
def st134_221 : St := ⟨0,0x218a2862860820,[w134_0,w134_2,w134_3,w134_4,w134_6,w134_7]⟩
def st134_222 : St := ⟨0,0x218a18628a1820,[w134_1,w134_2,w134_3,w134_4,w134_6,w134_7]⟩
def st134_223 : St := ⟨0,0x218a1861860820,[w134_0,w134_1,w134_2,w134_3,w134_4,w134_6,w134_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_134 : rs_134 = [st134_215,st134_219,st134_221,st134_222,st134_223] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st134_215 : fn_134 9 st134_215 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st134_219 : fn_134 9 st134_219 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st134_221 : fn_134 9 st134_221 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st134_222 : fn_134 9 st134_222 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st134_223 : fn_134 9 st134_223 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_134 : rs_134.all (fn_134 9) = true := by
  rw [table_134]
  simp only [List.all_cons, List.all_nil, job_st134_215,job_st134_219,job_st134_221,job_st134_222,job_st134_223, Bool.and_self]
lemma sub_134 : SubRefute 1039404925 9 1 := prove_submat chk_134 (ball_cons sub_101 (ball_cons sub_106 (ball_cons sub_91 (ball_cons sub_5 (ball_cons sub_6 (ball_cons sub_74 (ball_cons sub_76 (ball_cons sub_11 (ball_cons sub_89 (ball_nil)))))))))) ok_134

def inpw_135 : List W := [⟨0x3d,0x3ffff,pn135,0x3f1f8,pn136,0x0,0x0,0x0⟩,⟨0x3d000,0x1ffffffc0000,pn137,0x1e7f3f9c0000,pn138,0x0,0x0,0x0⟩,⟨0xf40000,0x7fffe00000000000,pn94,0x47e3e00000000000,pn95,0x0,0x0,0x0⟩,⟨0x3d000000,pn96,pn97,pn98,pn99,0x0,0x0,0x0⟩,⟨0x1041001,0xff803fe000000001ff,pn218,0xfb803ee000000001f7,pn219,0x0,0x0,0x0⟩,⟨0x4104004,pn220,pn221,pn222,pn223,0x40,0x0,0x40⟩,⟨0x8208008,pn224,pn168,pn225,pn226,0x0,0x0,0x0⟩,⟨0x10410010,0x7fc01ff000000000,pn114,0x3f400fd000000000,pn115,0x0,0x0,0x0⟩,⟨0x20820020,pn173,pn227,pn228,pn229,0x1,0x0,0x1⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_135 : SubRefute 1039650877 9 1 := empty_submat 1039650877 759545865 280105012 pn23 2080 2080 9 [(494260253,9),(971477049,9)] inpw_135 (by decide +kernel) (ball_cons sub_97 (ball_cons sub_112 (ball_nil))) (by decide +kernel)

def w136_0 : W := ⟨0x27,0x3ffff,pn90,0x3f9fc,pn153,0x0,0x0,0x0⟩
def w136_1 : W := ⟨0x27000,0x7fc0000,pn92,0x78c0000,pn230,0x0,0x0,0x0⟩
def w136_2 : W := ⟨0x9c0000,0xff8000000,pn94,0x8f8000000,pn231,0x0,0x0,0x0⟩
def w136_3 : W := ⟨0x27000000,0xfffffffff000000000,0x0,0xfffffffff000000000,0xfffffffff000000000,0x40041,0x0,0x40041⟩
def w136_4 : W := ⟨0x9c0000000,pn160,pn97,pn161,pn162,0x41000,0x0,0x41000⟩
def w136_5 : W := ⟨0x41041001,pn232,pn100,pn233,pn234,0x0,0x0,0x0⟩
def w136_6 : W := ⟨0x82082002,pn235,pn103,pn236,pn237,0x0,0x0,0x0⟩
def w136_7 : W := ⟨0x104104004,pn238,pn239,pn240,pn241,0x0,0x0,0x0⟩
def w136_8 : W := ⟨0x820820020,0xff8000000000000000,pn242,0x368000000000000000,pn243,0x41040,0x0,0x41040⟩
def inpw_136 : List W := [w136_0,w136_1,w136_2,w136_3,w136_4,w136_5,w136_6,w136_7,w136_8]
abbrev fn_136 (k : ℕ) (s : St) : Bool := !noptF 42540625959 8170782723 34369843236 pn23 8521760 k 1 s.ls s.pz s.ws
abbrev rs_136 : List St := (inpw_136.sublists.filter (okRoot pn23 8521760 9050208 8)).map (fun l => ⟨0, Nat.sub 9050208 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_136 : checkNode 42540625959 8170782723 34369843236 pn23 8521760 9050208 8 [(41886314535,8),(7518056455,7),(119304199,7),(1863687,6)] inpw_136 = true := by decide +kernel
def st136_247 : St := ⟨0,0x860860,[w136_0,w136_1,w136_2,w136_4,w136_5,w136_6,w136_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_136 : rs_136 = [st136_247] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st136_247 : fn_136 8 st136_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_136 : rs_136.all (fn_136 8) = true := by
  rw [table_136]
  simp only [List.all_cons, List.all_nil, job_st136_247, Bool.and_self]
lemma sub_136 : SubRefute 42540625959 8 1 := prove_submat chk_136 (ball_cons sub_102 (ball_cons sub_77 (ball_cons sub_63 (ball_cons sub_14 (ball_nil))))) ok_136

def w137_0 : W := ⟨0x2d,0x3fffff,pn244,0x3fe7fc,pn245,0x1,0x0,0x1⟩
def w137_1 : W := ⟨0xb40,0x1ffc00000,pn246,0x1f8c00000,pn247,0x40,0x0,0x40⟩
def w137_2 : W := ⟨0x2d000,0x7ffffe00000000,pn248,0x79ff3e00000000,pn249,0x1000,0x0,0x1000⟩
def w137_3 : W := ⟨0xb40000,0x3ff80000000000000,pn250,0x23f80000000000000,pn251,0x0,0x0,0x0⟩
def w137_4 : W := ⟨0xb40000000,pn252,pn253,pn254,pn255,0x1040,0x0,0x1040⟩
def w137_5 : W := ⟨0x40041041,0x1fffff800000000007ff,pn256,0x1f6fed800000000007db,pn257,0x0,0x0,0x0⟩
def w137_6 : W := ⟨0x100104104,pn258,pn259,pn260,pn261,0x1000,0x0,0x1000⟩
def w137_7 : W := ⟨0x200208208,pn262,pn263,pn264,pn265,0x0,0x0,0x0⟩
def w137_8 : W := ⟨0x800820820,0x0,pn266,0x0,pn266,0x40,0x0,0x40⟩
def inpw_137 : List W := [w137_0,w137_1,w137_2,w137_3,w137_4,w137_5,w137_6,w137_7,w137_8]
abbrev fn_137 (k : ℕ) (s : St) : Bool := !noptF 48330365805 13958955529 34371410276 pn23 133152 k 1 s.ls s.pz s.ws
abbrev rs_137 : List St := (inpw_137.sublists.filter (okRoot pn23 133152 145568 8)).map (fun l => ⟨0, Nat.sub 145568 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_137 : checkNode 48330365805 13958955529 34371410276 pn23 133152 145568 8 [(48330365760,8),(3461133,6),(10750569,5)] inpw_137 = true := by decide +kernel
def st137_254 : St := ⟨0,0x20820,[w137_1,w137_2,w137_3,w137_4,w137_5,w137_6,w137_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_137 : rs_137 = [st137_254] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st137_254 : fn_137 8 st137_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_137 : rs_137.all (fn_137 8) = true := by
  rw [table_137]
  simp only [List.all_cons, List.all_nil, job_st137_254, Bool.and_self]
lemma sub_137 : SubRefute 48330365805 8 1 := prove_submat chk_137 (ball_cons sub_119 (ball_cons sub_12 (ball_cons sub_19 (ball_nil)))) ok_137

def w138_0 : W := ⟨0x35,0x3ff,pn193,0x3f8,pn267,0x1,0x0,0x1⟩
def w138_1 : W := ⟨0x35000,0x3ffffc00,pn268,0x3e7f9c00,pn269,0x0,0x0,0x0⟩
def w138_2 : W := ⟨0xd40000,0x3ffffc0000000,pn270,0x39fe7c0000000,pn271,0x40,0x0,0x40⟩
def w138_3 : W := ⟨0x35000000,0xfffffffc000000000000,pn208,0xdff7fdfc000000000000,pn272,0x0,0x0,0x0⟩
def w138_4 : W := ⟨0xd40000000,pn273,pn274,pn275,pn276,0x1040,0x0,0x1040⟩
def w138_5 : W := ⟨0x41041001,pn277,pn203,pn278,pn279,0x1000,0x0,0x1000⟩
def w138_6 : W := ⟨0x104104004,pn280,pn281,pn282,pn283,0x0,0x0,0x0⟩
def w138_7 : W := ⟨0x410410010,0x3ff003ff00000,pn284,0x27d0027d00000,pn285,0x0,0x0,0x0⟩
def w138_8 : W := ⟨0x820820020,0xffc00000000000000000,pn286,0x6ac00000000000000000,pn287,0x40,0x0,0x40⟩
def inpw_138 : List W := [w138_0,w138_1,w138_2,w138_3,w138_4,w138_5,w138_6,w138_7,w138_8]
abbrev fn_138 (k : ℕ) (s : St) : Bool := !noptF 57811619893 5994004481 51817615412 pn217 133152 k 1 s.ls s.pz s.ws
abbrev rs_138 : List St := (inpw_138.sublists.filter (okRoot pn217 133152 141536 9)).map (fun l => ⟨0, Nat.sub 141536 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_138 : checkNode 57811619893 5994004481 51817615412 pn217 133152 141536 9 [(57811619840,9),(352407573,6),(886259764,7)] inpw_138 = true := by decide +kernel
def st138_254 : St := ⟨0,0x20860,[w138_1,w138_2,w138_3,w138_4,w138_5,w138_6,w138_7]⟩
def st138_382 : St := ⟨0,0x20820,[w138_1,w138_2,w138_3,w138_4,w138_5,w138_6,w138_8]⟩
def st138_446 : St := ⟨0,0x20820,[w138_1,w138_2,w138_3,w138_4,w138_5,w138_7,w138_8]⟩
def st138_478 : St := ⟨0,0x21820,[w138_1,w138_2,w138_3,w138_4,w138_6,w138_7,w138_8]⟩
def st138_510 : St := ⟨0,0x20820,[w138_1,w138_2,w138_3,w138_4,w138_5,w138_6,w138_7,w138_8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_138 : rs_138 = [st138_254,st138_382,st138_446,st138_478,st138_510] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st138_254 : fn_138 9 st138_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st138_382 : fn_138 9 st138_382 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st138_446 : fn_138 9 st138_446 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st138_478 : fn_138 9 st138_478 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st138_510 : fn_138 9 st138_510 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_138 : rs_138.all (fn_138 9) = true := by
  rw [table_138]
  simp only [List.all_cons, List.all_nil, job_st138_254,job_st138_382,job_st138_446,job_st138_478,job_st138_510, Bool.and_self]
lemma sub_138 : SubRefute 57811619893 9 1 := prove_submat chk_138 (ball_cons sub_122 (ball_cons sub_23 (ball_cons sub_73 (ball_nil)))) ok_138

def w139_0 : W := ⟨0xf40,0xffff,pn288,0xf8f8,pn289,0x1000,0x0,0x1000⟩
def w139_1 : W := ⟨0x3d000,0xffffff0000,pn125,0xe7e7e70000,pn290,0x1000000,0x0,0x1000000⟩
def w139_2 : W := ⟨0x3d000000,0xffffffff0000000000,pn291,0xdfdfdfdf0000000000,pn292,0x40,0x0,0x40⟩
def w139_3 : W := ⟨0xf40000000,pn36,pn293,pn294,pn295,0x40000,0x0,0x40000⟩
def w139_4 : W := ⟨0x41001040,0xff000000ff0000000000,pn296,0xf6000000f60000000000,pn297,0x1040000,0x0,0x1040000⟩
def w139_5 : W := ⟨0x104004100,pn298,pn299,pn300,pn301,0x1000,0x0,0x1000⟩
def w139_6 : W := ⟨0x208008200,pn302,0x0,pn302,pn302,0x1,0x0,0x1⟩
def w139_7 : W := ⟨0x410010400,0xff0000ff00,pn33,0x9f00009f00,pn303,0x0,0x0,0x0⟩
def w139_8 : W := ⟨0x820020800,0xff0000000000000000,pn304,0x6b0000000000000000,pn305,0x40,0x0,0x40⟩
def inpw_139 : List W := [w139_0,w139_1,w139_2,w139_3,w139_4,w139_5,w139_6,w139_7,w139_8]
abbrev fn_139 (k : ℕ) (s : St) : Bool := !noptF 66521915200 14713734656 51808180544 pn57 545392672 k 1 s.ls s.pz s.ws
abbrev rs_139 : List St := (inpw_139.sublists.filter (okRoot pn57 545392672 579479712 9)).map (fun l => ⟨0, Nat.sub 579479712 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_139 : checkNode 66521915200 14713734656 51808180544 pn57 545392672 579479712 9 [(57797729600,9),(31138633536,7),(62159818752,7),(1006882560,7),(65431146240,7)] inpw_139 = true := by decide +kernel
def st139_439 : St := ⟨0,0x20860820,[w139_0,w139_1,w139_2,w139_4,w139_5,w139_7,w139_8]⟩
def st139_443 : St := ⟨0,0x20820860,[w139_0,w139_1,w139_3,w139_4,w139_5,w139_7,w139_8]⟩
def st139_445 : St := ⟨0,0x21820820,[w139_0,w139_2,w139_3,w139_4,w139_5,w139_7,w139_8]⟩
def st139_446 : St := ⟨0,0x20821820,[w139_1,w139_2,w139_3,w139_4,w139_5,w139_7,w139_8]⟩
def st139_447 : St := ⟨0,0x20820820,[w139_0,w139_1,w139_2,w139_3,w139_4,w139_5,w139_7,w139_8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_139 : rs_139 = [st139_439,st139_443,st139_445,st139_446,st139_447] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st139_439 : fn_139 9 st139_439 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st139_443 : fn_139 9 st139_443 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st139_445 : fn_139 9 st139_445 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st139_446 : fn_139 9 st139_446 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st139_447 : fn_139 9 st139_447 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_139 : rs_139.all (fn_139 9) = true := by
  rw [table_139]
  simp only [List.all_cons, List.all_nil, job_st139_439,job_st139_443,job_st139_445,job_st139_446,job_st139_447, Bool.and_self]
lemma sub_139 : SubRefute 66521915200 9 1 := prove_submat chk_139 (ball_cons sub_121 (ball_cons sub_81 (ball_cons sub_85 (ball_cons sub_75 (ball_cons sub_88 (ball_nil)))))) ok_139

def w140_0 : W := ⟨0x3e,0x3fffff,pn0,0x3fc7f8,pn1,0x40,0x0,0x40⟩
def w140_1 : W := ⟨0x3e000,0x7fffffffc00000,pn306,0x7e7fcff9c00000,pn307,0x1000000000,0x0,0x1000000000⟩
def w140_2 : W := ⟨0xf80000,0x3ff80000000000000,pn308,0x30f80000000000000,pn309,0x40001000,0x0,0x40001000⟩
def w140_3 : W := ⟨0xf80000000,pn252,pn310,pn311,pn312,0x40000,0x0,0x40000⟩
def w140_4 : W := ⟨0x80082002,0x1ffc00000000000007ff,pn313,0x1f5c00000000000007d7,pn314,0x1001000000,0x0,0x1001000000⟩
def w140_5 : W := ⟨0x100104004,pn315,pn316,pn317,pn318,0x40040,0x0,0x40040⟩
def w140_6 : W := ⟨0x200208008,pn319,pn320,pn321,pn322,0x40001000,0x0,0x40001000⟩
def w140_7 : W := ⟨0x400410010,0x3fffff00000000000,pn323,0x2fedfd00000000000,pn324,0x40000000,0x0,0x40000000⟩
def w140_8 : W := ⟨0x800820020,0x0,pn325,0x0,pn325,0x1,0x0,0x1⟩
def inpw_140 : List W := [w140_0,w140_1,w140_2,w140_3,w140_4,w140_5,w140_6,w140_7,w140_8]
abbrev fn_140 (k : ℕ) (s : St) : Bool := !noptF 66588500030 15036694538 51551805492 pn23 2233928386592 k 1 s.ls s.pz s.ws
abbrev rs_140 : List St := (inpw_140.sublists.filter (okRoot pn23 2233928386592 2444399093920 9)).map (fun l => ⟨0, Nat.sub 2444399093920 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_140 : checkNode 66588500030 15036694538 51551805492 pn23 2233928386592 2444399093920 9 [(32220241950,9),(62292467712,7),(57982279734,7),(15441978,7),(64440483900,8),(40802344998,5),(64440238140,6)] inpw_140 = true := by decide +kernel
def st140_247 : St := ⟨0,0x21860860820,[w140_0,w140_1,w140_2,w140_4,w140_5,w140_6,w140_7]⟩
def st140_251 : St := ⟨0,0x218a0821820,[w140_0,w140_1,w140_3,w140_4,w140_5,w140_6,w140_7]⟩
def st140_253 : St := ⟨0,0x22860820820,[w140_0,w140_2,w140_3,w140_4,w140_5,w140_6,w140_7]⟩
def st140_254 : St := ⟨0,0x21860820860,[w140_1,w140_2,w140_3,w140_4,w140_5,w140_6,w140_7]⟩
def st140_255 : St := ⟨0,0x21860820820,[w140_0,w140_1,w140_2,w140_3,w140_4,w140_5,w140_6,w140_7]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_140 : rs_140 = [st140_247,st140_251,st140_253,st140_254,st140_255] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st140_247 : fn_140 9 st140_247 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st140_251 : fn_140 9 st140_251 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st140_253 : fn_140 9 st140_253 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st140_254 : fn_140 9 st140_254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st140_255 : fn_140 9 st140_255 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_140 : rs_140.all (fn_140 9) = true := by
  rw [table_140]
  simp only [List.all_cons, List.all_nil, job_st140_247,job_st140_251,job_st140_253,job_st140_254,job_st140_255, Bool.and_self]
lemma sub_140 : SubRefute 66588500030 9 1 := prove_submat chk_140 (ball_cons sub_118 (ball_cons sub_86 (ball_cons sub_84 (ball_cons sub_62 (ball_cons sub_126 (ball_cons sub_45 (ball_cons sub_87 (ball_nil)))))))) ok_140

lemma sub_141 : SubRefute 1039654720 9 1 :=
  permSubRefuteBy [(1,5),(7,11),(13,17),(19,23),(25,29),(31,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_131

lemma sub_142 : SubRefute 31146235741 10 1 :=
  permSubRefuteBy [(24,30),(25,31),(26,32),(27,33),(28,34),(29,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_128

lemma sub_143 : SubRefute 64356093632 9 1 :=
  permSubRefuteBy [(26,29),(20,23),(8,11),(4,34),(4,16),(3,33),(3,15),(2,35),(2,14),(2,5),(2,32),(2,17),(1,31),(1,13),(0,30),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_129

lemma sub_144 : SubRefute 66537656128 9 1 :=
  permSubRefuteBy [(25,26),(25,29),(19,20),(19,23),(7,8),(7,11),(5,31),(5,14),(4,34),(4,16),(3,33),(3,15),(2,35),(2,13),(1,32),(1,17),(0,30),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_129

def w145_0 : W := ⟨0x3d,0xffffff,pn326,0xff8ff8,pn327,pn328,0x0,pn328⟩
def w145_1 : W := ⟨0xf40,0xffffff000000,pn329,0xfc7fc7000000,pn330,pn331,0x0,pn331⟩
def w145_2 : W := ⟨0x3d000,pn332,pn333,pn334,pn335,pn336,0x0,pn336⟩
def w145_3 : W := ⟨0xf40000,pn337,pn338,pn339,pn340,pn341,0x0,pn341⟩
def w145_4 : W := ⟨0x3d000000,pn342,pn343,pn344,pn345,pn346,0x0,pn346⟩
def w145_5 : W := ⟨0x1041041,pn347,pn348,pn349,pn350,pn351,0x0,pn351⟩
def w145_6 : W := ⟨0x4104104,pn352,pn353,pn354,pn355,pn356,0x0,pn356⟩
def w145_7 : W := ⟨0x8208208,pn357,pn358,pn359,pn360,pn361,0x0,pn361⟩
def w145_8 : W := ⟨0x10410410,pn362,pn363,pn364,pn365,pn366,0x0,pn366⟩
def w145_9 : W := ⟨0x20820820,pn367,pn368,pn369,pn370,pn371,0x0,pn371⟩
def inpw_145 : List W := [w145_0,w145_1,w145_2,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8,w145_9]
abbrev fn_145 (k : ℕ) (s : St) : Bool := !noptF 1039654781 759547401 280107380 pn372 pn373 k 1 s.ls s.pz s.ws
abbrev rs_145 : List St := (inpw_145.sublists.filter (okRoot pn372 pn373 pn374 11)).map (fun l => ⟨0, Nat.sub pn374 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_145 : checkNode 1039654781 759547401 280107380 pn372 pn373 pn374 11 [(494262109,11),(1039654720,10),(1039650877,10),(1039404925,10),(1023663997,10),(971480697,10),(16244605,10),(971477049,9),(971247225,9),(889412981,9),(494262080,9),(494260253,9),(494143325,9),(486659933,9),(7722845,9),(352408917,8),(11980845,7),(954207744,6),(886259764,7),(14110773,7),(11983680,6),(872631604,7),(954204216,6),(835129344,6),(822086769,6),(954433536,6),(15175737,7)] inpw_145 = true := by decide +kernel
def st145_495 : St := ⟨0,pn375,[w145_0,w145_1,w145_2,w145_3,w145_5,w145_6,w145_7,w145_8]⟩
def st145_503 : St := ⟨0,pn376,[w145_0,w145_1,w145_2,w145_4,w145_5,w145_6,w145_7,w145_8]⟩
def st145_507 : St := ⟨0,pn377,[w145_0,w145_1,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8]⟩
def st145_509 : St := ⟨0,pn378,[w145_0,w145_2,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8]⟩
def st145_510 : St := ⟨0,pn379,[w145_1,w145_2,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8]⟩
def st145_511 : St := ⟨0,pn380,[w145_0,w145_1,w145_2,w145_3,w145_4,w145_5,w145_6,w145_7,w145_8]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_145 : rs_145 = [st145_495,st145_503,st145_507,st145_509,st145_510,st145_511] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st145_495 : fn_145 11 st145_495 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st145_503 : fn_145 11 st145_503 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st145_507 : fn_145 11 st145_507 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st145_509 : fn_145 11 st145_509 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st145_510 : fn_145 11 st145_510 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st145_511 : fn_145 11 st145_511 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_145 : rs_145.all (fn_145 11) = true := by
  rw [table_145]
  simp only [List.all_cons, List.all_nil, job_st145_495,job_st145_503,job_st145_507,job_st145_509,job_st145_510,job_st145_511, Bool.and_self]
lemma sub_145 : SubRefute 1039654781 11 1 := prove_submat chk_145 (ball_cons sub_128 (ball_cons sub_141 (ball_cons sub_135 (ball_cons sub_134 (ball_cons sub_133 (ball_cons sub_132 (ball_cons sub_127 (ball_cons sub_112 (ball_cons sub_101 (ball_cons sub_99 (ball_cons sub_107 (ball_cons sub_97 (ball_cons sub_106 (ball_cons sub_96 (ball_cons sub_105 (ball_cons sub_55 (ball_cons sub_57 (ball_cons sub_43 (ball_cons sub_73 (ball_cons sub_59 (ball_cons sub_58 (ball_cons sub_72 (ball_cons sub_42 (ball_cons sub_39 (ball_cons sub_38 (ball_cons sub_44 (ball_cons sub_61 (ball_nil)))))))))))))))))))))))))))) ok_145

def w146_0 : W := ⟨0x2f,0x3ffffffffff,pn381,0x3ffcfff3ffc,pn382,0x0,0x0,0x0⟩
def w146_1 : W := ⟨0xbc0,0xfffc0000000000,pn383,0xff0c0000000000,pn384,0x40,0x0,0x40⟩
def w146_2 : W := ⟨0x2f000,pn385,pn386,pn387,pn388,0x0,0x0,0x0⟩
def w146_3 : W := ⟨0xbc0000,pn389,pn390,pn391,pn392,0x0,0x0,0x0⟩
def w146_4 : W := ⟨0xbc0000000,pn393,pn394,pn395,pn396,0x0,0x0,0x0⟩
def w146_5 : W := ⟨0x40041041,pn397,pn398,pn399,pn400,0x0,0x0,0x0⟩
def w146_6 : W := ⟨0x80082082,pn401,pn402,pn403,pn404,0x1,0x0,0x1⟩
def w146_7 : W := ⟨0x100104104,pn405,pn406,pn407,pn408,0x0,0x0,0x0⟩
def w146_8 : W := ⟨0x200208208,pn409,pn410,pn411,pn412,0x40,0x0,0x40⟩
def w146_9 : W := ⟨0x800820820,0x0,pn413,0x0,pn413,0x40,0x0,0x40⟩
def inpw_146 : List W := [w146_0,w146_1,w146_2,w146_3,w146_4,w146_5,w146_6,w146_7,w146_8,w146_9]
abbrev fn_146 (k : ℕ) (s : St) : Bool := !noptF 50478382063 16106439179 34371942884 pn414 2080 k 1 s.ls s.pz s.ws
abbrev rs_146 : List St := (inpw_146.sublists.filter (okRoot pn414 2080 2208 9)).map (fun l => ⟨0, Nat.sub 2208 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_146 : checkNode 50478382063 16106439179 34371942884 pn414 2080 2208 9 [(48330365805,9),(7518056455,7)] inpw_146 = true := by decide +kernel
def st146_957 : St := ⟨0,0x820,[w146_0,w146_2,w146_3,w146_4,w146_5,w146_7,w146_8,w146_9]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_146 : rs_146 = [st146_957] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st146_957 : fn_146 9 st146_957 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_146 : rs_146.all (fn_146 9) = true := by
  rw [table_146]
  simp only [List.all_cons, List.all_nil, job_st146_957, Bool.and_self]
lemma sub_146 : SubRefute 50478382063 9 1 := prove_submat chk_146 (ball_cons sub_137 (ball_cons sub_77 (ball_nil))) ok_146

def inpw_147 : List W := [⟨0x3d,0x3fffff,pn415,0x3fc7f8,pn416,0x40,0x0,0x40⟩,⟨0xf40,0xfffffc00000,pn417,0xf8ff1c00000,pn418,0x0,0x0,0x0⟩,⟨0x3d000,0x1ffffffff00000000000,pn419,0x1cff9ff3f00000000000,pn420,0x0,0x0,0x0⟩,⟨0x3d000000,pn421,pn422,pn423,pn424,0x0,0x0,0x0⟩,⟨0xf40000000,pn425,pn426,pn427,pn428,0x1,0x0,0x1⟩,⟨0x41001041,pn429,pn430,pn431,pn432,0x0,0x0,0x0⟩,⟨0x104004104,pn433,pn434,pn435,pn436,0x0,0x0,0x0⟩,⟨0x208008208,pn437,0x0,pn437,pn437,0x0,0x0,0x0⟩,⟨0x410010410,0x1ffc00000ffe00000000,pn438,0x13f4000009fa00000000,pn439,0x0,0x0,0x0⟩,⟨0x820020820,pn440,pn441,pn442,pn443,0x0,0x0,0x0⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sub_147 : SubRefute 66521915261 10 1 := empty_submat 66521915261 14713734665 51808180596 pn414 2080 2080 10 [(1023663997,10),(66521915200,10)] inpw_147 (by decide +kernel) (ball_cons sub_133 (ball_cons sub_139 (ball_nil))) (by decide +kernel)

lemma sub_148 : SubRefute 67612438462 10 1 :=
  permSubRefuteBy [(0,1),(6,7),(12,13),(18,19),(24,25),(30,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) sub_147

def w149_0 : W := ⟨0x3f,0x7ffffffffffff,pn444,0x7ffe3fff1fff8,pn445,pn446,0x0,pn446⟩
def w149_1 : W := ⟨0xfc0,pn447,pn448,pn449,pn450,pn451,0x0,pn451⟩
def w149_2 : W := ⟨0x3f000,pn452,pn453,pn454,pn455,pn456,0x0,pn456⟩
def w149_3 : W := ⟨0xfc0000,pn457,pn458,pn459,pn460,pn461,0x0,pn461⟩
def w149_4 : W := ⟨0x3f000000,pn462,pn463,pn464,pn465,pn466,0x0,pn466⟩
def w149_5 : W := ⟨0xfc0000000,pn467,pn468,pn469,pn470,pn471,0x0,pn471⟩
def w149_6 : W := ⟨0x41041041,pn472,pn473,pn474,pn475,pn476,0x0,pn476⟩
def w149_7 : W := ⟨0x82082082,pn477,pn478,pn479,pn480,pn481,0x0,pn481⟩
def w149_8 : W := ⟨0x104104104,pn482,pn483,pn484,pn485,pn486,0x0,pn486⟩
def w149_9 : W := ⟨0x208208208,pn487,pn488,pn489,pn490,pn491,0x0,pn491⟩
def w149_10 : W := ⟨0x410410410,pn492,pn493,pn494,pn495,pn496,0x0,pn496⟩
def w149_11 : W := ⟨0x820820820,pn497,pn498,pn499,pn500,pn501,0x0,pn501⟩
def inpw_149 : List W := [w149_0,w149_1,w149_2,w149_3,w149_4,w149_5,w149_6,w149_7,w149_8,w149_9,w149_10,w149_11]
abbrev fn_149 (k : ℕ) (s : St) : Bool := !noptF 68719476735 16899229195 51820247540 pn502 pn503 k 1 s.ls s.pz s.ws
abbrev rs_149 : List St := (inpw_149.sublists.filter (okRoot pn502 pn503 pn504 13)).map (fun l => ⟨0, Nat.sub pn504 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma chk_149 : checkNode 68719476735 16899229195 51820247540 pn502 pn503 pn504 13 [(494262109,11),(1039654781,12),(31146235741,11),(64356093632,10),(66588500030,10),(528347167,10),(24702092759,9),(66537656128,10),(57811619893,10),(920346678,9),(906194358,9),(6125015,9),(1039650877,10),(67612438462,11),(62174531136,9),(869010675,9),(58888252800,9),(41886314535,8),(63265546240,9),(988520506,9),(255651855,8),(369190294,8),(23628177430,8),(48330365760,8),(32220120990,9),(23622411670,8),(973319866,8),(54774411315,8),(42540625959,9),(16110120975,8),(50478382063,10)] inpw_149 = true := by decide +kernel
def st149_2015 : St := ⟨0,pn505,[w149_0,w149_1,w149_2,w149_3,w149_4,w149_6,w149_7,w149_8,w149_9,w149_10]⟩
def st149_3935 : St := ⟨0,pn506,[w149_0,w149_1,w149_2,w149_3,w149_4,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
def st149_3951 : St := ⟨0,pn507,[w149_0,w149_1,w149_2,w149_3,w149_5,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
def st149_3959 : St := ⟨0,pn508,[w149_0,w149_1,w149_2,w149_4,w149_5,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
def st149_3963 : St := ⟨0,pn509,[w149_0,w149_1,w149_3,w149_4,w149_5,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
def st149_3965 : St := ⟨0,pn510,[w149_0,w149_2,w149_3,w149_4,w149_5,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
def st149_3966 : St := ⟨0,pn511,[w149_1,w149_2,w149_3,w149_4,w149_5,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
def st149_3967 : St := ⟨0,pn512,[w149_0,w149_1,w149_2,w149_3,w149_4,w149_5,w149_6,w149_8,w149_9,w149_10,w149_11]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table_149 : rs_149 = [st149_2015,st149_3935,st149_3951,st149_3959,st149_3963,st149_3965,st149_3966,st149_3967] := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_2015 : fn_149 13 st149_2015 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3935 : fn_149 13 st149_3935 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3951 : fn_149 13 st149_3951 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3959 : fn_149 13 st149_3959 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3963 : fn_149 13 st149_3963 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3965 : fn_149 13 st149_3965 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3966 : fn_149 13 st149_3966 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma job_st149_3967 : fn_149 13 st149_3967 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ok_149 : rs_149.all (fn_149 13) = true := by
  rw [table_149]
  simp only [List.all_cons, List.all_nil, job_st149_2015,job_st149_3935,job_st149_3951,job_st149_3959,job_st149_3963,job_st149_3965,job_st149_3966,job_st149_3967, Bool.and_self]
lemma main_refute : SubRefute 68719476735 13 1 := prove_submat chk_149 (ball_cons sub_128 (ball_cons sub_145 (ball_cons sub_142 (ball_cons sub_143 (ball_cons sub_140 (ball_cons sub_130 (ball_cons sub_116 (ball_cons sub_144 (ball_cons sub_138 (ball_cons sub_111 (ball_cons sub_110 (ball_cons sub_104 (ball_cons sub_135 (ball_cons sub_148 (ball_cons sub_124 (ball_cons sub_109 (ball_cons sub_123 (ball_cons sub_102 (ball_cons sub_125 (ball_cons sub_114 (ball_cons sub_93 (ball_cons sub_65 (ball_cons sub_80 (ball_cons sub_119 (ball_cons sub_117 (ball_cons sub_79 (ball_cons sub_113 (ball_cons sub_120 (ball_cons sub_136 (ball_cons sub_115 (ball_cons sub_146 (ball_nil)))))))))))))))))))))))))))))))) ok_149

theorem repairedFull : SubRefute CELL_FULL 13 1 := main_refute
end PEqualNP.Outside.V_meta_125151__k14.Search
namespace PEqualNP.Outside.V_meta_125151__k14.Search
section CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hnot : uCount C.gates ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (16899229195 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  exact repairedFull hb

end CircP
end PEqualNP.Outside.V_meta_125151__k14.Search

namespace PEqualNP.Outside.V_meta_125151__k14.Wit
open PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.or, [2, 0]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.or, [13, 9]⟩,
    ⟨.or, [11, 3]⟩,
    ⟨.or, [4, 14]⟩,
    ⟨.or, [6, 14]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.and, [17, 15]⟩,
    ⟨.or, [10, 18]⟩,
    ⟨.or, [20, 19]⟩,
    ⟨.and, [16, 21]⟩,
    ⟨.or, [21, 16]⟩,
    ⟨.not, [22]⟩,
    ⟨.and, [24, 23]⟩], 25⟩

lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]

lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide

lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide

end PEqualNP.Outside.V_meta_125151__k14.Wit

open PEqualNP.Outside.V_meta_125151__k14.Wit PEqualNP.Outside.V_meta_125151__k14.Search in
theorem PEqualNP.Outside.V_meta_125151__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16899229195 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 16899229195 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hnot hr
  have huc : uCount C.gates ≤ 1 := by
    refine le_trans (le_of_eq ?_) hnot
    unfold uCount PEqualNP.NotBracket.notCount; congr 1
    apply List.filter_congr; intro g _; cases g.op <;> simp [isNotOp]
  by_contra hlt
  exact refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩)
    (by omega) huc hr
